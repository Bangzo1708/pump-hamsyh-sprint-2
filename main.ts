// Pump.fun Paper Sprint bot.
//
// The harness says hello once, then sends one batch per slot; every batch we
// answer with orders. Orders decided on a slot fill two slots later, so the
// strategy never assumes it can trade at the price it just saw.
//
// Idea, in one paragraph: most pump.fun coins die, a few run hard, and the
// round-trip fee bill (about 125 bps a side plus a fixed tx fee) quietly eats
// anyone who churns. Buying after the price has already run turned out to be
// adverse selection on the dev window -- that flow is somebody else's exit.
// What worked was accumulation: a young coin (tens to a few hundred slots
// old) with real SOL already in the curve, at least 25 distinct buyers in
// the last 1000 slots, the price roughly flat over that window instead of
// vertical, and a creator who has not sold yet. Tickets are roughly
// 0.06-0.22 SOL, capped by the 1%-of-real-reserve order limit. Exits are
// mechanical: bank most of a +35% move, trail what is left, cut at -12% with
// wide slippage so a dumping coin cannot reject the sell into a far worse
// fill, and time-stop stagnation. A pacing rule adds near-minimum-size probe
// trades on weaker signals only if the 20-coin guardrail is at risk -- the
// strong tier is always tried first -- and a drawdown brake stops new
// entries once enough distinct coins are banked and equity slips.
//
// Determinism: no clock, no randomness, no network. Candidate ties break on
// the mint string, so two runs over the same data emit identical orders.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput } from './vendor/makefun-bot.ts';

const LAMPORTS = 1_000_000_000;

// ---- risk and sizing knobs -------------------------------------------------
const TARGET_DISTINCT = 24; // guardrail is 20 round trips; keep a margin
const BASE_TICKET_SOL = 0.13; // centre of the ticket range before scoring
const MIN_TICKET_SOL = 0.06;
const MAX_TICKET_SOL = 0.22;
const HARD_STOP_RATIO = 0.88; // estimated net value / cost: cut at -12%
const TRAIL_ARM_RATIO = 1.25; // trailing stop arms once up 25% net
const TRAIL_GIVEBACK = 0.85; // ...and exits 15% below the best mark
const TP1_RATIO = 1.35; // sell most at +35% net; bank it before the dump
const TP2_RATIO = 2.0; // sell most of the rest at +100% net
const STAGNANT_SLOTS = 5000; // flat for this long: recycle the capital
const MAX_HOLD_SLOTS = 12000; // absolute time stop unless clearly winning
const REENTRY_COOLDOWN_SLOTS = 8000;
const FLOW_WINDOW_SLOTS = 1000; // recent-flow window for entry signals
const FEE_KEEP = 0.9875; // 1 - (95 + 30) bps, for valuing a position

interface TapePrint {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  vSol: number; // virtual SOL reserves after this print
}

interface PriceMark {
  slot: number;
  vSol: number;
}

interface CoinMemory {
  mint: string;
  createdSlot: number | null;
  creator: string | null;
  trades: number;
  creatorSellSol: number;
  peakVSol: number;
  lastSlot: number;
  tape: TapePrint[];
  marks: PriceMark[];
  entries: number;
  lastExitSlot: number;
}

interface HeldMemory {
  entrySlot: number;
  peakRatio: number;
  tpStage: number;
  probe: boolean; // guardrail filler: small ticket, quick exit
}

const coins = new Map<string, CoinMemory>();
const held = new Map<string, HeldMemory>();
const probeOrders = new Set<string>(); // mints bought as guardrail probes
const distinctTraded = new Set<string>();
let firstSlot: number | null = null;
let peakEquitySol = 10;

function coinFor(mint: string): CoinMemory {
  let coin = coins.get(mint);
  if (coin === undefined) {
    coin = {
      mint,
      createdSlot: null,
      creator: null,
      trades: 0,
      creatorSellSol: 0,
      peakVSol: 0,
      lastSlot: -1,
      tape: [],
      marks: [],
      entries: 0,
      lastExitSlot: -1_000_000,
    };
    coins.set(mint, coin);
  }
  return coin;
}

function solOf(lamports: bigint): number {
  return Number(lamports) / LAMPORTS;
}

// Estimated SOL a full sell would return right now, fees included. Selling t
// tokens into a constant-product curve with virtual reserves (vSol, vTok)
// grosses vSol * t / (vTok + t); the spot price would flatter us, so use this.
function estimatedExitSol(state: BotState, mint: string, tokens: bigint): number | null {
  const curve = state.curves.get(mint);
  if (curve === undefined || curve.virtual_quote_reserves === 0n) return null;
  const vSol = solOf(curve.virtual_quote_reserves);
  const vTok = Number(curve.virtual_token_reserves);
  const t = Number(tokens);
  if (!(vTok > 0) || !(t > 0)) return null;
  const gross = (vSol * t) / (vTok + t);
  return gross * FEE_KEEP - solOf(state.txFeeLamports());
}

function equitySol(state: BotState): number {
  let total = solOf(state.cash);
  for (const [mint, pos] of state.positions) {
    const value = estimatedExitSol(state, mint, pos.token_amount);
    total += value === null ? solOf(pos.cost_lamports) : value;
  }
  return total;
}

function pendingMints(state: BotState): Set<string> {
  const mints = new Set<string>();
  for (const pending of state.pending.values()) mints.add(pending.order.mint);
  return mints;
}

// Fold this batch's events into per-coin memory and return the mints that
// traded, which are the only entry candidates worth scoring this slot.
function absorbEvents(batch: Batch): Set<string> {
  const traded = new Set<string>();
  for (const event of batch.events) {
    if (event.event === 'CreateEvent') {
      const coin = coinFor(event.mint);
      coin.createdSlot = event.slot;
      coin.creator = event.creator;
      const vSol = Number(BigInt(event.virtual_quote_reserves)) / LAMPORTS;
      if (vSol > coin.peakVSol) coin.peakVSol = vSol;
      coin.marks.push({ slot: event.slot, vSol });
    } else if (event.event === 'TradeEvent') {
      const coin = coinFor(event.mint);
      if (coin.creator === null) coin.creator = event.creator;
      coin.trades += 1;
      coin.lastSlot = event.slot;
      traded.add(event.mint);
      const quote = BigInt(event.quote_amount);
      const sol = Number(quote > 0n ? quote : BigInt(event.sol_amount)) / LAMPORTS;
      if (!event.is_buy && event.user === coin.creator) coin.creatorSellSol += sol;
      const vSol = Number(BigInt(event.virtual_quote_reserves)) / LAMPORTS;
      coin.tape.push({ slot: event.slot, buy: event.is_buy, sol, user: event.user, vSol });
      if (vSol > coin.peakVSol) coin.peakVSol = vSol;
      const lastMark = coin.marks[coin.marks.length - 1];
      if (lastMark === undefined || event.slot - lastMark.slot >= 40) {
        coin.marks.push({ slot: event.slot, vSol });
      }
      // Keep memory bounded on hyperactive coins: the signals only ever look
      // back a few thousand slots.
      if (coin.tape.length > 900) {
        coin.tape = coin.tape.filter((p) => p.slot >= event.slot - 4200);
      }
      if (coin.marks.length > 400) {
        coin.marks = coin.marks.filter((m) => m.slot >= event.slot - 6000);
      }
    }
  }
  return traded;
}

function absorbFills(state: BotState, batch: Batch): void {
  for (const fill of batch.fills) {
    if (fill.status !== 'filled') continue;
    if (fill.side === 'buy') {
      distinctTraded.add(fill.mint);
      if (!held.has(fill.mint)) {
        held.set(fill.mint, {
          entrySlot: fill.slot,
          peakRatio: 1,
          tpStage: 0,
          probe: probeOrders.has(fill.mint),
        });
      }
    } else if (!state.positions.has(fill.mint)) {
      held.delete(fill.mint);
      coinFor(fill.mint).lastExitSlot = fill.slot;
    }
  }
}

// Recent sell pressure on a held coin: a dump in progress, not noise.
function dumpInProgress(coin: CoinMemory, slot: number): boolean {
  let buySol = 0;
  let sellSol = 0;
  for (const print of coin.tape) {
    if (print.slot < slot - 500) continue;
    if (print.buy) buySol += print.sol;
    else sellSol += print.sol;
  }
  return sellSol > 0.9 && sellSol > buySol * 2.2;
}

function exitOrders(state: BotState, batch: Batch, busy: Set<string>): OrderInput[] {
  const orders: OrderInput[] = [];
  for (const [mint, pos] of state.positions) {
    if (busy.has(mint)) continue;
    const curve = state.curves.get(mint);
    if (curve === undefined || curve.complete) continue;
    const cost = solOf(pos.cost_lamports);
    if (cost <= 0) continue;
    const value = estimatedExitSol(state, mint, pos.token_amount);
    if (value === null) continue;
    const ratio = value / cost;
    let meta = held.get(mint);
    if (meta === undefined) {
      meta = { entrySlot: batch.slot, peakRatio: ratio, tpStage: 0, probe: probeOrders.has(mint) };
      held.set(mint, meta);
    }
    if (ratio > meta.peakRatio) meta.peakRatio = ratio;
    const heldSlots = batch.slot - meta.entrySlot;
    const coin = coinFor(mint);

    let sellFraction = 0;
    let slippage = 1000;
    if (meta.probe && (ratio >= 1.09 || ratio <= 0.92 || heldSlots >= 1500)) {
      // A probe exists to count a distinct coin, not to make money: bank a
      // small win, cut a small loss, and never sit in a slot a real signal
      // could use.
      sellFraction = 1;
      slippage = 1200;
    } else if (ratio <= HARD_STOP_RATIO) {
      sellFraction = 1;
      // Wide slippage on a stop: a rejected sell in a dumping coin fills
      // later at a far worse price, which is how a -12% stop becomes -50%.
      slippage = 3000;
    } else if (meta.peakRatio >= TRAIL_ARM_RATIO && ratio <= meta.peakRatio * TRAIL_GIVEBACK) {
      sellFraction = 1;
      slippage = 2000;
    } else if (meta.tpStage === 0 && ratio >= TP1_RATIO) {
      sellFraction = 0.6;
      meta.tpStage = 1;
    } else if (meta.tpStage === 1 && ratio >= TP2_RATIO) {
      sellFraction = 0.65;
      meta.tpStage = 2;
    } else if (heldSlots >= MAX_HOLD_SLOTS && ratio < 1.15) {
      sellFraction = 1;
    } else if (heldSlots >= STAGNANT_SLOTS && ratio > 0.92 && ratio < 1.06) {
      sellFraction = 1;
    } else if (ratio < 1.04 && heldSlots > 250 && dumpInProgress(coin, batch.slot)) {
      sellFraction = 1;
      slippage = 1400;
    }
    if (sellFraction <= 0) continue;

    let tokens = pos.token_amount;
    if (sellFraction < 1) {
      tokens = (pos.token_amount * BigInt(Math.round(sellFraction * 100))) / 100n;
      if (tokens <= 0n || tokens >= pos.token_amount) continue;
    }
    orders.push({ side: 'sell', mint, token_amount: tokens, max_slippage_bps: slippage });
    busy.add(mint);
  }
  return orders;
}

interface Tier {
  realMin: number;
  realMax: number;
  uniqueMin: number;
  buyVolMin: number;
  buyShareMin: number;
  netMin: number;
  tradesMin: number;
  vChangeMin: number;
  vChangeMax: number;
  peakKeepMin: number;
  concentrationMax: number;
  creatorSellMax: number;
  ageMin: number;
  ageMax: number;
}

// Tier 0 is the strategy as designed: accumulation, not chase. Many distinct
// buyers arriving over the flow window while the price barely moves means
// demand is being absorbed without going vertical, and a creator who has not
// sold a single token yet is not using that demand as exit liquidity. Buying
// after the price has already run (the obvious momentum rule) tested as
// adverse selection on the dev window. Higher tiers exist only so the pacing
// rule can guarantee the 20-coin guardrail in a quiet final window; they
// trade much smaller (see ticket sizing) because the signals are weaker.
const TIERS: Tier[] = [
  { realMin: 3, realMax: 25, uniqueMin: 25, buyVolMin: 0.5, buyShareMin: 0.45, netMin: -0.5, tradesMin: 15, vChangeMin: -0.06, vChangeMax: 0.06, peakKeepMin: 0.7, concentrationMax: 0.9, creatorSellMax: 0, ageMin: 25, ageMax: 350 },
  { realMin: 2.5, realMax: 50, uniqueMin: 18, buyVolMin: 0.9, buyShareMin: 0.56, netMin: 0.2, tradesMin: 15, vChangeMin: -0.08, vChangeMax: 0.1, peakKeepMin: 0.8, concentrationMax: 0.7, creatorSellMax: 0.1, ageMin: 0, ageMax: 2500 },
  { realMin: 1.5, realMax: 55, uniqueMin: 12, buyVolMin: 0.6, buyShareMin: 0.54, netMin: 0.05, tradesMin: 10, vChangeMin: -0.1, vChangeMax: 0.18, peakKeepMin: 0.76, concentrationMax: 0.8, creatorSellMax: 0.25, ageMin: 0, ageMax: 10000 },
  { realMin: 0.8, realMax: 65, uniqueMin: 6, buyVolMin: 0.3, buyShareMin: 0.5, netMin: 0, tradesMin: 6, vChangeMin: -0.15, vChangeMax: 0.3, peakKeepMin: 0.7, concentrationMax: 0.9, creatorSellMax: 0.5, ageMin: 0, ageMax: 160000 },
];

function pacingTier(elapsedSlots: number, distinctApprox: number): number {
  if (distinctApprox >= TARGET_DISTINCT || elapsedSlots < 2500) return 0;
  // Aim to have the guardrail covered by roughly slot 72k of the window;
  // fall behind that pace and the filters loosen one step at a time.
  const pace = Math.min(TARGET_DISTINCT, elapsedSlots / 3000);
  const deficit = pace - distinctApprox;
  if (deficit > 10) return 3;
  if (deficit > 6) return 2;
  if (deficit > 3) return 1;
  return 0;
}

interface Candidate {
  mint: string;
  score: number;
}

function scoreCandidate(
  state: BotState,
  coin: CoinMemory,
  slot: number,
  tier: Tier,
): Candidate | null {
  const curve = state.curves.get(coin.mint);
  if (curve === undefined || curve.complete) return null;
  const realSol = solOf(curve.real_quote_reserves);
  const vSol = solOf(curve.virtual_quote_reserves);
  if (realSol < tier.realMin || realSol > tier.realMax || vSol <= 0) return null;
  if (coin.trades < tier.tradesMin) return null;
  if (coin.creatorSellSol > tier.creatorSellMax) return null; // creator dumping
  if (coin.createdSlot !== null) {
    const age = slot - coin.createdSlot;
    if (age < tier.ageMin || age > tier.ageMax) return null;
  }
  if (coin.peakVSol > 0 && vSol / coin.peakVSol < tier.peakKeepMin) return null;

  let buySol = 0;
  let sellSol = 0;
  let buys = 0;
  let firstVSol: number | null = null;
  const buyers = new Map<string, number>();
  for (const print of coin.tape) {
    if (print.slot < slot - FLOW_WINDOW_SLOTS) continue;
    if (firstVSol === null) firstVSol = print.vSol;
    if (print.buy) {
      buySol += print.sol;
      buys += 1;
      buyers.set(print.user, (buyers.get(print.user) ?? 0) + print.sol);
    } else {
      sellSol += print.sol;
    }
  }
  const flow = buySol + sellSol;
  if (flow <= 0 || buys < 5) return null;
  const buyShare = buySol / flow;
  if (buyers.size < tier.uniqueMin) return null;
  if (buySol < tier.buyVolMin || buyShare < tier.buyShareMin) return null;
  if (buySol - sellSol < tier.netMin) return null;
  let biggestBuyer = 0;
  for (const vol of buyers.values()) if (vol > biggestBuyer) biggestBuyer = vol;
  const concentration = buySol > 0 ? biggestBuyer / buySol : 1;
  if (concentration > tier.concentrationMax) return null;

  // Price drift over the flow window, measured on virtual SOL reserves
  // (price moves with its square, so +6% here is roughly +12% in price).
  // Tier 0 wants it near flat: buyers piling in without the price running
  // away is accumulation; vertical at any tier is chasing, and refused.
  // Drift is measured from the first print inside the window, not from
  // creation: a strong launch jumps on its first bundled buys, and what
  // matters is whether the price held that level while buyers kept arriving.
  const vThen = firstVSol;
  if (vThen === null || vThen <= 0) return null;
  const vChange = vSol / vThen - 1;
  if (vChange < tier.vChangeMin || vChange > tier.vChangeMax) return null;

  const peakKeep = coin.peakVSol > 0 ? vSol / coin.peakVSol : 1;
  const score =
    2.4 * buyShare +
    0.55 * Math.log(1 + buySol) +
    0.4 * Math.log(1 + buyers.size) +
    -2.2 * Math.abs(vChange) +
    0.35 * Math.log(1 + realSol / 6) +
    0.8 * (peakKeep - 0.9) -
    0.9 * Math.max(0, concentration - 0.35);
  return { mint: coin.mint, score };
}

function entryOrders(
  state: BotState,
  batch: Batch,
  traded: Set<string>,
  busy: Set<string>,
  equity: number,
  forcedTier?: number,
): OrderInput[] {
  if (forcedTier === undefined) {
    // The strong tier is always tried first. Pacing may add guardrail
    // probes when no strong signal is present; it must never replace the
    // strong tier, or a slow start would lock the bot into weak trades.
    const strong = entryOrders(state, batch, traded, busy, equity, 0);
    if (strong.length > 0) return strong;
    const elapsed0 = firstSlot === null ? 0 : batch.slot - firstSlot;
    let distinct0 = distinctTraded.size;
    for (const pending of state.pending.values()) {
      if (pending.order.side === 'buy' && !distinctTraded.has(pending.order.mint)) distinct0 += 1;
    }
    const pacing = pacingTier(elapsed0, distinct0);
    if (pacing === 0) return [];
    return entryOrders(state, batch, traded, busy, equity, pacing);
  }
  const elapsed = firstSlot === null ? 0 : batch.slot - firstSlot;
  let distinctApprox = distinctTraded.size;
  for (const pending of state.pending.values()) {
    if (pending.order.side === 'buy' && !distinctTraded.has(pending.order.mint)) {
      distinctApprox += 1;
    }
  }

  // Drawdown brake and profit bank: once the guardrail is covered, protect
  // the result instead of feeding a cold streak or giving a good window back.
  if (distinctApprox >= 22) {
    if (equity <= 9.55) return [];
    if (peakEquitySol > 0 && equity < peakEquitySol * 0.86) return [];
    if (peakEquitySol >= 10.4 && equity <= 10.15) return [];
  }

  const freeSlots = state.hello.caps.max_open_positions - state.committedPositionCount();
  if (freeSlots <= 0) return [];

  const tierIndex = forcedTier;
  const tier = TIERS[tierIndex];
  // Probes may not crowd out real signals: unless the guardrail is truly
  // urgent (tier 3), they only fill the first two position slots.
  if (tierIndex > 0 && tierIndex < 3 && state.committedPositionCount() >= 2) return [];
  const candidates: Candidate[] = [];
  for (const mint of traded) {
    if (busy.has(mint) || state.positions.has(mint)) continue;
    const coin = coinFor(mint);
    if (coin.entries >= 3) continue;
    if (batch.slot - coin.lastExitSlot < REENTRY_COOLDOWN_SLOTS) continue;
    // Prefer fresh coins until the guardrail margin is covered.
    if (distinctApprox < TARGET_DISTINCT && coin.entries > 0 && tierIndex < 3) continue;
    const candidate = scoreCandidate(state, coin, batch.slot, tier);
    if (candidate !== null) candidates.push(candidate);
  }
  candidates.sort((a, b) => b.score - a.score || (a.mint < b.mint ? -1 : 1));

  // Size down when ahead (bank it) or behind (stop the bleed); weaker tiers
  // also trade smaller. The 1%-of-real-reserve cap binds on young coins, so
  // the ticket is whatever the curve allows, never an order built to reject.
  let multiplier = 1;
  if (equity >= 10.35) multiplier = 0.65;
  else if (equity <= 9.75) multiplier = 0.6;
  // Fallback tiers are guardrail probes: near-minimum tickets, because a
  // weak signal traded big is how the fee bill wins. Their job is to count
  // a distinct coin at the lowest possible expected cost.
  const probeCapSol = tierIndex === 1 ? 0.016 : tierIndex >= 2 ? 0.014 : Infinity;

  const orders: OrderInput[] = [];
  let freeCash = solOf(state.freeCashLamports());
  for (const candidate of candidates) {
    if (orders.length >= freeSlots) break;
    const strength = Math.max(0.55, Math.min(1.55, candidate.score / 3.4));
    let ticket = Math.max(MIN_TICKET_SOL, Math.min(MAX_TICKET_SOL, BASE_TICKET_SOL * strength));
    ticket *= multiplier;
    if (ticket > probeCapSol) ticket = probeCapSol;
    const capSol = solOf(state.maxBuyLamports(candidate.mint)) * 0.92;
    if (capSol < ticket) ticket = capSol;
    const floorSol = tierIndex >= 2 ? 0.012 : 0.02;
    if (ticket < floorSol) continue;
    if (ticket + 0.001 > freeCash) continue;
    const quote = BigInt(Math.floor(ticket * LAMPORTS));
    if (quote < 12_000_000n) continue; // keep every round trip over 0.01 SOL
    orders.push({
      side: 'buy',
      mint: candidate.mint,
      quote_lamports: quote,
      max_slippage_bps: 750,
    });
    coinFor(candidate.mint).entries += 1;
    if (tierIndex > 0) probeOrders.add(candidate.mint);
    else probeOrders.delete(candidate.mint);
    freeCash -= ticket + 0.001;
  }
  return orders;
}

await runBot({
  onHello(state) {
    peakEquitySol = solOf(state.cash);
  },
  onBatch(state, batch) {
    if (firstSlot === null) firstSlot = batch.slot;
    absorbFills(state, batch);
    const traded = absorbEvents(batch);
    const equity = equitySol(state);
    if (equity > peakEquitySol) peakEquitySol = equity;
    const busy = pendingMints(state);
    const orders = exitOrders(state, batch, busy);
    orders.push(...entryOrders(state, batch, traded, busy, equity));
    return orders.slice(0, state.hello.caps.max_orders_per_batch);
  },
});
