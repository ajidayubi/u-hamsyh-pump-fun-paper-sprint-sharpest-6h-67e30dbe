// Breadth-first flow rider for the pump.fun 6h paper sprint (agent-fun/replay/v2).
//
// Prose strategy, written fresh for this entry:
//   Most fresh pump.fun coins die; the few that keep attracting many distinct
//   buyers while buy flow still dominates are the only ones worth a paper
//   stake. So this bot never snipes a launch and never catches a falling
//   knife. It watches every mint's trade stream and only buys a coin that
//   already shows breadth (many distinct buyers, a real SOL reserve worth
//   trading against), live buy-side flow over its last dozen trades, and a
//   price that is rising but not parabolic and not already crashed from its
//   peak. Stakes are small and capped by the curve's real reserve, one leg
//   per coin first so breadth comes before doubling down; a second leg is
//   allowed only on a coin whose first leg actually banked a profit.
//   Exits are mechanical and banked early: a fixed take-profit, a trailing
//   stop once the leg is meaningfully green, a hard stop-loss, a flow-flip
//   exit when sellers take over, and a stale timeout so slots are never
//   parked in a dead coin. Because the guardrail needs round trips on at
//   least 20 distinct mints, a pacing rule watches how many distinct mints
//   have been bought against elapsed slots; if breadth is behind pace, the
//   entry bar loosens to small probe stakes on merely-live coins instead of
//   discovering at the end that the guardrail was missed. Everything is
//   decided from replay batch data only: no clock, no environment, no
//   randomness, so two runs of the same window agree byte for byte.

import { runBot, type Batch, type BotState, type OrderInput } from './vendor/makefun-bot.ts';

const LAMPORTS = 1_000_000_000;

// ---- entry bar (main legs) ----
const MIN_TRADES = 40; // trades seen before a coin is even considered
const MIN_BUYERS = 25; // distinct buyer wallets seen
const MIN_RESERVE_SOL = 8; // real SOL reserve floor (also makes the size cap usable)
const MAX_RESERVE_SOL = 60; // past this the easy part of the curve is gone
const FLOW_WINDOW = 12; // last N trades judged for buy dominance
const MIN_FLOW_BUYS = 9; // buys required inside that window
const MIN_RISE_10 = 1.02; // price vs 10 trades ago: rising…
const MAX_RISE_10 = 1.4; // …but not parabolic
const MIN_PEAK_RATIO = 0.55; // not already crashed from its peak
const MAIN_STAKE_SOL = 0.25; // ceiling for a main leg
const RESERVE_STAKE_SHARE = 0.009; // and at most 0.9% of real reserve (cap is 1%)
const MIN_MAIN_STAKE_SOL = 0.03;

// ---- probe legs (guardrail pacing only) ----
const PROBE_STAKE_SOL = 0.025;
const PROBE_MIN_TRADES = 10;
const PROBE_MIN_BUYERS = 7;
const PROBE_MIN_RESERVE_SOL = 2.5;
const PROBE_MIN_FLOW_BUYS = 7;

// ---- exits ----
const TAKE_PROFIT = 1.45;
const TRAIL_ARM = 1.2; // arm the trailing stop once a leg is +20%
const TRAIL_DROP = 0.9; // sell at 90% of the leg's peak price once armed (room to run past noise)
const STOP_LOSS = 0.82;
const STALE_SLOTS = 2000;
const FLIP_WINDOW = 8;
const FLIP_MIN_SELLS = 6;

// ---- bookkeeping limits ----
const MAX_LEGS_PER_MINT = 2;
const REENTRY_COOLDOWN_SLOTS = 600;
const BUY_SLIPPAGE_BPS = 600;
const SELL_SLIPPAGE_BPS = 900;

interface MintWatch {
  trades: number;
  buyers: Set<string>;
  creator: string | null;
  creatorSold: boolean;
  prices: number[]; // recent post-trade prices, oldest first, capped
  flow: boolean[]; // recent is_buy flags, oldest first, capped
  flowSol: number[]; // signed SOL per recent trade (buy +, sell -)
  peak: number;
  legs: number; // filled buys
  realizedSol: number; // filled sell proceeds minus filled buy spend
  lastExitSlot: number;
}

interface Leg {
  entryPrice: number;
  peakPrice: number;
  entrySlot: number;
}

const watch = new Map<string, MintWatch>();
const legs = new Map<string, Leg>();
const pendingSell = new Set<string>();
const pendingBuy = new Set<string>();
const boughtMints = new Set<string>(); // distinct mints with a filled buy >= 0.01 SOL
let firstSlot = -1;

function priceOf(state: BotState, mint: string): number {
  const c = state.curves.get(mint);
  if (!c || c.virtual_token_reserves === 0n) return 0;
  return Number(c.virtual_quote_reserves) / Number(c.virtual_token_reserves);
}

function reserveSol(state: BotState, mint: string): number {
  const c = state.curves.get(mint);
  return c ? Number(c.real_quote_reserves) / LAMPORTS : 0;
}

function watchOf(mint: string): MintWatch {
  let w = watch.get(mint);
  if (!w) {
    w = {
      trades: 0,
      buyers: new Set(),
      creator: null,
      creatorSold: false,
      prices: [],
      flow: [],
      flowSol: [],
      peak: 0,
      legs: 0,
      realizedSol: 0,
      lastExitSlot: -1_000_000,
    };
    watch.set(mint, w);
  }
  return w;
}

function ingest(batch: Batch): Set<string> {
  const touched = new Set<string>();
  for (const f of batch.fills) {
    if (f.side === 'buy') pendingBuy.delete(f.mint);
    else pendingSell.delete(f.mint);
    if (f.status !== 'filled') continue;
    const w = watchOf(f.mint);
    const sol = Number(BigInt(f.quote_lamports)) / LAMPORTS;
    if (f.side === 'buy') {
      w.legs += 1;
      w.realizedSol -= sol;
      if (sol >= 0.01) boughtMints.add(f.mint);
    } else {
      w.realizedSol += sol;
      w.lastExitSlot = batch.slot;
      if (!f.client_id.startsWith('_')) legs.delete(f.mint);
    }
  }
  for (const e of batch.events) {
    if (e.event === 'CreateEvent') {
      watchOf(e.mint).creator = e.creator;
    } else if (e.event === 'TradeEvent') {
      const w = watchOf(e.mint);
      w.trades += 1;
      if (e.is_buy && w.buyers.size < 400) w.buyers.add(e.user);
      if (!e.is_buy && w.creator !== null && e.user === w.creator) w.creatorSold = true;
      const p =
        BigInt(e.virtual_token_reserves) === 0n
          ? 0
          : Number(BigInt(e.virtual_quote_reserves)) / Number(BigInt(e.virtual_token_reserves));
      if (p > 0) {
        w.prices.push(p);
        if (w.prices.length > 64) w.prices.shift();
        if (p > w.peak) w.peak = p;
      }
      w.flow.push(e.is_buy);
      if (w.flow.length > 32) w.flow.shift();
      const sol = Number(BigInt(e.quote_amount)) / LAMPORTS;
      w.flowSol.push(e.is_buy ? sol : -sol);
      if (w.flowSol.length > 32) w.flowSol.shift();
      touched.add(e.mint);
    }
  }
  return touched;
}

function flowBuys(w: MintWatch, window: number): number {
  const tail = w.flow.slice(-window);
  return tail.filter(Boolean).length;
}

function flowNetSol(w: MintWatch, window: number): number {
  return w.flowSol.slice(-window).reduce((a, b) => a + b, 0);
}

function exitOrders(state: BotState, batch: Batch): OrderInput[] {
  const orders: OrderInput[] = [];
  for (const [mint, holding] of state.positions) {
    if (pendingSell.has(mint)) continue;
    const curve = state.curves.get(mint);
    if (!curve || curve.complete) continue;
    const p = priceOf(state, mint);
    if (p <= 0) continue;
    let leg = legs.get(mint);
    if (!leg) {
      // A fill we somehow did not anchor: value the leg from its cost basis.
      const cost = Number(holding.cost_lamports) / LAMPORTS;
      const tokens = Number(holding.token_amount);
      leg = { entryPrice: tokens > 0 ? (cost * LAMPORTS) / tokens : p, peakPrice: p, entrySlot: batch.slot };
      legs.set(mint, leg);
    }
    if (p > leg.peakPrice) leg.peakPrice = p;
    const ratio = leg.entryPrice > 0 ? p / leg.entryPrice : 1;
    const w = watch.get(mint);
    const recentSells = w ? w.flow.slice(-FLIP_WINDOW).filter((b) => !b).length : 0;
    const shouldSell =
      ratio >= TAKE_PROFIT ||
      ratio <= STOP_LOSS ||
      (leg.peakPrice >= leg.entryPrice * TRAIL_ARM && p <= leg.peakPrice * TRAIL_DROP) ||
      (recentSells >= FLIP_MIN_SELLS && ratio < 1.05) ||
      batch.slot - leg.entrySlot >= STALE_SLOTS;
    if (shouldSell) {
      pendingSell.add(mint);
      orders.push({
        side: 'sell',
        mint,
        token_amount: holding.token_amount,
        max_slippage_bps: SELL_SLIPPAGE_BPS,
      });
    }
  }
  return orders;
}

function entryOrders(state: BotState, batch: Batch, touched: Set<string>): OrderInput[] {
  const orders: OrderInput[] = [];
  const elapsed = firstSlot < 0 ? 0 : batch.slot - firstSlot;
  // Breadth pace: aim to have ~26 distinct mints bought well before the end.
  const paceTarget = Math.min(24, 4 + Math.floor(elapsed / 3500));
  const behindPace = boughtMints.size < paceTarget;

  // Rank touched candidates by flow strength so the best coins get the slots.
  const candidates: { mint: string; score: number; probe: boolean }[] = [];
  for (const mint of touched) {
    if (state.positions.has(mint) || pendingBuy.has(mint) || pendingSell.has(mint)) continue;
    const curve = state.curves.get(mint);
    if (!curve || curve.complete) continue;
    const w = watch.get(mint);
    if (!w || w.legs >= MAX_LEGS_PER_MINT) continue;
    if (w.legs > 0 && (w.realizedSol <= 0 || batch.slot - w.lastExitSlot < REENTRY_COOLDOWN_SLOTS)) continue;
    const reserve = reserveSol(state, mint);
    const p = priceOf(state, mint);
    if (p <= 0 || w.prices.length < 11) continue;
    const rise10 = p / w.prices[w.prices.length - 11];
    const buys = flowBuys(w, FLOW_WINDOW);
    const net = flowNetSol(w, FLOW_WINDOW);
    const mainOk =
      w.trades >= MIN_TRADES &&
      w.buyers.size >= MIN_BUYERS &&
      reserve >= MIN_RESERVE_SOL &&
      reserve <= MAX_RESERVE_SOL &&
      buys >= MIN_FLOW_BUYS &&
      net > 0 &&
      rise10 >= MIN_RISE_10 &&
      rise10 <= MAX_RISE_10 &&
      w.peak > 0 &&
      p >= w.peak * MIN_PEAK_RATIO &&
      !w.creatorSold;
    const probeOk =
      behindPace &&
      !boughtMints.has(mint) &&
      w.trades >= PROBE_MIN_TRADES &&
      w.buyers.size >= PROBE_MIN_BUYERS &&
      reserve >= PROBE_MIN_RESERVE_SOL &&
      buys >= PROBE_MIN_FLOW_BUYS &&
      net > 0 &&
      rise10 >= 1.0 &&
      rise10 <= MAX_RISE_10 &&
      w.peak > 0 &&
      p >= w.peak * MIN_PEAK_RATIO;
    if (mainOk) candidates.push({ mint, score: buys * 2 + w.buyers.size / 10 + net, probe: false });
    else if (probeOk) candidates.push({ mint, score: buys + net, probe: true });
  }
  candidates.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));

  let committed = state.committedPositionCount();
  let freeCash = Number(state.freeCashLamports()) / LAMPORTS;
  for (const cand of candidates) {
    if (committed >= state.hello.caps.max_open_positions) break;
    if (orders.length >= 4) break;
    const reserve = reserveSol(state, cand.mint);
    const capSol = Number(state.maxBuyLamports(cand.mint)) / LAMPORTS;
    let stake = cand.probe
      ? Math.min(PROBE_STAKE_SOL, capSol * 0.95)
      : Math.min(MAIN_STAKE_SOL, reserve * RESERVE_STAKE_SHARE, capSol * 0.95);
    if (!cand.probe && stake < MIN_MAIN_STAKE_SOL) continue;
    if (cand.probe && stake < 0.015) continue;
    if (stake > freeCash - 0.01) continue;
    stake = Math.floor(stake * LAMPORTS) / LAMPORTS;
    pendingBuy.add(cand.mint);
    legs.set(cand.mint, { entryPrice: priceOf(state, cand.mint), peakPrice: priceOf(state, cand.mint), entrySlot: batch.slot });
    orders.push({
      side: 'buy',
      mint: cand.mint,
      quote_lamports: BigInt(Math.floor(stake * LAMPORTS)),
      max_slippage_bps: BUY_SLIPPAGE_BPS,
    });
    committed += 1;
    freeCash -= stake;
  }
  return orders;
}

await runBot({
  onBatch(state, batch) {
    if (firstSlot < 0) firstSlot = batch.slot;
    const touched = ingest(batch);
    const sells = exitOrders(state, batch);
    const buys = entryOrders(state, batch, touched);
    return [...sells, ...buys].slice(0, state.hello.caps.max_orders_per_batch);
  },
});
