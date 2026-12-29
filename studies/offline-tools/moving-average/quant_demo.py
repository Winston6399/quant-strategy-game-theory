"""Offline educational backtest. Python 3.10+, standard library only.
No networking, broker API, live orders, AI calls, or credentials.
Data must be a consistent price series without corporate actions; see README.
"""
import argparse
import csv
import json
import math
import random
from dataclasses import asdict, dataclass
from datetime import date, timedelta
from pathlib import Path


@dataclass(frozen=True)
class Bar:
    date: str
    open: float
    close: float


@dataclass(frozen=True)
class Config:
    initial_cash: float = 100_000.0
    fast: int = 20
    slow: int = 60
    target_weight: float = 0.30
    lot: int = 100
    fee_rate: float = 0.0003
    min_fee: float = 0.0
    slippage: float = 0.0005
    halt_drawdown: float = 0.10


def validate(c):
    if not (0 < c.fast < c.slow and c.initial_cash > 0 and c.lot > 0):
        raise ValueError('Require 0 < fast < slow, positive cash and lot.')
    if not (0 < c.target_weight <= 1 and 0 < c.halt_drawdown < 1):
        raise ValueError('Invalid target weight / drawdown threshold.')
    if not (0 <= c.fee_rate < 1 and c.min_fee >= 0 and 0 <= c.slippage < 1):
        raise ValueError('Invalid costs.')
    if not all(math.isfinite(x) for x in asdict(c).values()):
        raise ValueError('Non-finite configuration.')


def load_bars(path):
    bars = []
    with Path(path).open(encoding='utf-8-sig', newline='') as f:
        for row in csv.DictReader(f):
            d = date.fromisoformat(row['date']).isoformat()
            op, cl = float(row['open']), float(row['close'])
            if not all(math.isfinite(v) and v > 0 for v in (op, cl)):
                raise ValueError(f'Invalid price: {d}')
            if bars and d <= bars[-1].date:
                raise ValueError('Dates must be unique and strictly increasing.')
            bars.append(Bar(d, op, cl))
    if not bars:
        raise ValueError('Empty data.')
    return bars


def generate_demo(path, count=420):
    """Artificial business-day sequence; not an actual exchange calendar."""
    rng = random.Random(42)
    day, previous, rows = date(2023, 1, 2), 100.0, []
    while len(rows) < count:
        if day.weekday() < 5:
            i = len(rows)
            drift = 0.0012 if i < 160 else (-0.002 if i < 270 else 0.0008)
            op = previous * math.exp(rng.gauss(0, 0.004))
            cl = op * math.exp(drift + rng.gauss(0, 0.010))
            rows.append({'date': day.isoformat(), 'open': round(op, 6), 'close': round(cl, 6)})
            previous = cl
        day += timedelta(days=1)
    write_csv(path, rows, ['date', 'open', 'close'])


def write_csv(path, rows, fields):
    with Path(path).open('w', encoding='utf-8-sig', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def backtest(bars, config=Config()):
    """Close signal -> next available bar's open fill, with adverse slippage.

    Entry-only sizing: target_weight is checked when entering, not a permanent
    daily exposure cap. A close-based drawdown latch schedules a next-open exit.
    Gaps can exceed that threshold. Exits assume full liquidity.
    """
    c = config
    validate(c)
    if len(bars) <= c.slow:
        raise ValueError('Need more bars than the slow moving-average window.')
    cash, qty = c.initial_cash, 0
    peak, halted, pending = c.initial_cash, False, None
    closes, curve, trades, decisions = [], [], [], []
    total_fees = 0.0

    def fee(notional):
        return max(c.min_fee, notional * c.fee_rate)

    for i, bar in enumerate(bars):
        # The decision was made on the previous close, before this open exists.
        if pending is not None:
            action, reason = pending
            if action == 'SELL' and qty:
                fill = bar.open * (1 - c.slippage)
                value = qty * fill
                cost = fee(value)
                cash += value - cost
                trades.append(dict(date=bar.date, side='SELL', qty=qty,
                                   price=fill, fee=cost, reason=reason))
                total_fees += cost
                qty = 0
            elif action == 'BUY' and qty == 0 and not halted:
                fill = bar.open * (1 + c.slippage)
                budget = cash * c.target_weight
                n = int(budget / fill / c.lot) * c.lot
                while n > 0 and (n * fill + fee(n * fill) > min(budget, cash)):
                    n -= c.lot
                if n > 0:
                    cost = fee(n * fill)
                    cash -= n * fill + cost
                    qty = n
                    trades.append(dict(date=bar.date, side='BUY', qty=n,
                                       price=fill, fee=cost, reason=reason))
                    total_fees += cost
            pending = None

        closes.append(bar.close)
        equity = cash + qty * bar.close
        peak = max(peak, equity)
        dd = 1 - equity / peak
        if dd >= c.halt_drawdown:
            halted = True  # Latched: do not automatically resume later.

        fast = slow = None
        action, reason = 'HOLD', 'warmup'
        if halted:
            action, reason = ('SELL' if qty else 'HOLD'), 'drawdown_halt'
        elif len(closes) >= c.slow:
            fast = sum(closes[-c.fast:]) / c.fast
            slow = sum(closes[-c.slow:]) / c.slow
            if fast > slow and qty == 0:
                action, reason = 'BUY', 'fast_above_slow'
            elif fast <= slow and qty:
                action, reason = 'SELL', 'fast_not_above_slow'
            else:
                reason = 'no_position_change'

        if action != 'HOLD':
            pending = (action, reason)
        decisions.append(dict(date=bar.date, action=action, reason=reason,
                              fast=fast, slow=slow, halted=halted))
        curve.append(dict(date=bar.date, cash=cash, qty=qty, close=bar.close,
                          equity=equity, drawdown=dd,
                          exposure=qty * bar.close / equity, halted=halted))
        if cash < -1e-7 or qty < 0 or qty % c.lot:
            raise AssertionError('Cash / inventory invariant failed.')

    elapsed = (date.fromisoformat(bars[-1].date) - date.fromisoformat(bars[0].date)).days
    end = curve[-1]['equity']
    # Simple normalized price reference, no fees; not a matched executable benchmark.
    price_reference = bars[-1].close / bars[0].close - 1
    summary = dict(
        mode='OFFLINE_SYNTHETIC_OR_USER_CSV_BACKTEST',
        initial_cash=c.initial_cash, final_marked_equity=end,
        total_return=end / c.initial_cash - 1,
        calendar_annualized_return=(end / c.initial_cash) ** (365.25 / elapsed) - 1 if elapsed > 0 else None,
        max_close_drawdown=max(r['drawdown'] for r in curve),
        gross_price_reference_return=price_reference,
        total_fees=total_fees, fills=len(trades), halted=halted,
        final_position_qty=qty, pending_unexecuted_decision=pending,
        config=asdict(c),
        limitations=[
            'No actual broker or AI connection.',
            'Full fills at next open plus assumed slippage; no market impact or price limits.',
            'No dividends, splits, taxes, funding interest, suspensions, or exchange calendar.',
            'No end-of-sample liquidation; final value is marked to close.',
            'Daily close drawdown threshold is not a guaranteed loss limit.',
            'Entry allocation only; exposure can drift with prices.',
            'Synthetic results cannot validate investment profitability.',
        ],
    )
    return summary, curve, trades, decisions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv', type=Path)
    parser.add_argument('--out', type=Path, default=Path('demo_result'))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    source = args.csv
    if source is None:
        source = args.out / 'synthetic_prices.csv'
        generate_demo(source)
    bars = load_bars(source)
    summary, curve, trades, decisions = backtest(bars)
    summary['data_source'] = str(source.resolve())
    summary['synthetic_data'] = args.csv is None
    write_csv(args.out / 'equity.csv', curve, list(curve[0]))
    write_csv(args.out / 'trades.csv', trades, ['date', 'side', 'qty', 'price', 'fee', 'reason'])
    write_csv(args.out / 'decisions.csv', decisions, list(decisions[0]))
    (args.out / 'summary.json').write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding='utf-8')
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
