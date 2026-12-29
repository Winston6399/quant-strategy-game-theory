"""Offline fund / benchmark total-return analyzer. Python 3.10+, stdlib only.

Input levels MUST be consistent total-return series, not unadjusted NAVs.
This tool does not fetch prices, trade, predict returns, or call an AI model.
"""
import argparse
import calendar
import csv
import json
import math
from datetime import date
from pathlib import Path
from statistics import mean, stdev


def load_rows(path):
    rows = []
    required = {'date', 'fund_total_return', 'benchmark_total_return'}
    with Path(path).open(encoding='utf-8-sig', newline='') as f:
        reader = csv.DictReader(f)
        if not required.issubset(reader.fieldnames or []):
            raise ValueError('Required columns: ' + ','.join(sorted(required)))
        for raw in reader:
            d = date.fromisoformat(raw['date']).isoformat()
            fund = float(raw['fund_total_return'])
            benchmark = float(raw['benchmark_total_return'])
            if not all(math.isfinite(v) and v > 0 for v in (fund, benchmark)):
                raise ValueError(f'Invalid positive finite level: {d}')
            if rows and d <= rows[-1]['date']:
                raise ValueError('Dates must be unique and strictly increasing.')
            rows.append(dict(date=d, fund=fund, benchmark=benchmark))
    if len(rows) < 3:
        raise ValueError('At least three aligned observations are required.')
    return rows


def drawdown_details(dates, values):
    peak, peak_i = values[0], 0
    maximum, max_peak, trough = 0.0, 0, 0
    for i, v in enumerate(values):
        if v >= peak:
            peak, peak_i = v, i
        dd = 1 - v / peak
        if dd > maximum:
            maximum, max_peak, trough = dd, peak_i, i
    if maximum == 0:
        return dict(max_drawdown=0.0, peak_date=None, trough_date=None,
                    recovery_date=None, observed_peak_to_recovery_or_end_days=0,
                    recovery_is_censored=False)
    recovery = next((i for i in range(trough + 1, len(values))
                     if values[i] >= values[max_peak]), None)
    end_i = len(values) - 1 if recovery is None else recovery
    elapsed = (date.fromisoformat(dates[end_i]) - date.fromisoformat(dates[max_peak])).days
    return dict(max_drawdown=maximum, peak_date=dates[max_peak],
                trough_date=dates[trough],
                recovery_date=None if recovery is None else dates[recovery],
                observed_peak_to_recovery_or_end_days=elapsed,
                recovery_is_censored=recovery is None)


def analyze(rows, periods_per_year=12, rolling_window=12):
    if periods_per_year not in (12, 52, 252) or rolling_window < 1:
        raise ValueError('Invalid frequency / rolling window.')
    dates = [r['date'] for r in rows]
    fund = [r['fund'] / rows[0]['fund'] for r in rows]
    benchmark = [r['benchmark'] / rows[0]['benchmark'] for r in rows]
    fr = [fund[i] / fund[i - 1] - 1 for i in range(1, len(rows))]
    br = [benchmark[i] / benchmark[i - 1] - 1 for i in range(1, len(rows))]
    active = [a - b for a, b in zip(fr, br)]
    relative = [a / b for a, b in zip(fund, benchmark)]
    if not all(math.isfinite(x) for x in fund + benchmark + fr + br + active + relative):
        raise ValueError('Non-finite derived value; check level scale.')
    n = len(fr)
    years = (date.fromisoformat(dates[-1]) - date.fromisoformat(dates[0])).days / 365.25
    enough = n >= periods_per_year and years >= 0.95
    fs, bs, active_std = stdev(fr), stdev(br), stdev(active)
    annual_scale = math.sqrt(periods_per_year)
    rolling = []
    for i in range(rolling_window, len(rows)):
        f = fund[i] / fund[i - rolling_window] - 1
        b = benchmark[i] / benchmark[i - rolling_window] - 1
        rolling.append(dict(start_date=dates[i - rolling_window], end_date=dates[i],
                            fund_return=f, benchmark_return=b,
                            arithmetic_active_return=f - b,
                            geometric_relative_return=(1 + f) / (1 + b) - 1))
    warnings = [
        'Input total-return and frequency declarations are user assertions, not automatically verified.',
        'No missing-date filling or exchange-calendar validation is performed.',
        'Fund NAV expenses already embedded in input must not be subtracted again.',
        'Investor subscription/redemption fees, taxes and cash-flow timing are not modeled.',
        'Drawdown is observed only at the supplied data frequency.',
        'Rolling windows overlap and are not independent trials.',
        'Square-root annualization is a descriptive convention, not a forecast.',
        'No statistical significance, risk-model alpha, or buy/sell conclusion is produced.',
    ]
    if not enough:
        warnings.append('Less than approximately one year: annualized outputs suppressed.')
    summary = dict(
        start_date=dates[0], end_date=dates[-1], observations=len(rows), return_intervals=n,
        periods_per_year_assumed=periods_per_year, calendar_years=years,
        fund_total_return=fund[-1] - 1, benchmark_total_return=benchmark[-1] - 1,
        arithmetic_active_total_return=fund[-1] - benchmark[-1],
        geometric_relative_total_return=relative[-1] - 1,
        mean_active_return_per_period=mean(active),
        active_return_std_per_period=active_std,
        strict_active_win_fraction=sum(x > 1e-12 for x in active) / n,
        active_tie_count=sum(abs(x) <= 1e-12 for x in active),
        active_comparison_tolerance=1e-12,
        fund_calendar_cagr=(fund[-1] ** (1 / years) - 1) if enough else None,
        benchmark_calendar_cagr=(benchmark[-1] ** (1 / years) - 1) if enough else None,
        fund_annualized_volatility=fs * annual_scale if enough else None,
        benchmark_annualized_volatility=bs * annual_scale if enough else None,
        annualized_tracking_error=active_std * annual_scale if enough else None,
        annualized_information_ratio=(mean(active) / active_std * annual_scale)
        if enough and active_std > 1e-15 else None,
        fund_drawdown=drawdown_details(dates, fund),
        benchmark_drawdown=drawdown_details(dates, benchmark),
        relative_drawdown=drawdown_details(dates, relative),
        rolling_window_intervals=rolling_window, rolling_window_count=len(rolling),
        rolling_strict_win_fraction=(sum(r['arithmetic_active_return'] > 1e-12 for r in rolling) / len(rolling))
        if rolling else None,
        warnings=warnings,
    )
    series = [dict(date=dates[i], fund_normalized=fund[i],
                   benchmark_normalized=benchmark[i], relative_level=relative[i],
                   fund_return=None if i == 0 else fr[i - 1],
                   benchmark_return=None if i == 0 else br[i - 1],
                   active_return=None if i == 0 else active[i - 1])
              for i in range(len(rows))]
    return summary, series, rolling


def write_csv(path, rows, fields):
    with Path(path).open('w', encoding='utf-8-sig', newline='') as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        w.writerows(rows)


def make_demo(path):
    # Artificial monthly levels. No actual fund / benchmark performance.
    benchmark_returns = [.03, -.02, .01, .04, -.05, .02, -.01, .025, -.015, .035, -.02, .01] * 2
    active_returns = [-.002, .003, .001, -.004, .002, .001, .003, -.001, .002, -.003, .001, .002] * 2
    f = b = 100.0
    rows = [dict(date='2023-12-31', fund_total_return=f, benchmark_total_return=b)]
    for i, (r, a) in enumerate(zip(benchmark_returns, active_returns)):
        year, month = 2024 + i // 12, i % 12 + 1
        b *= 1 + r
        f *= 1 + r + a
        rows.append(dict(date=date(year, month, calendar.monthrange(year, month)[1]).isoformat(),
                         fund_total_return=round(f, 10), benchmark_total_return=round(b, 10)))
    write_csv(path, rows, ['date', 'fund_total_return', 'benchmark_total_return'])


def write_report(path, s):
    pct = lambda x: '未计算' if x is None else f'{x:.2%}'
    lines = [
        '# 基金与基准分析：离线教学报告', '',
        '**人工数据不能用于判断投资能力。自有数据也需先核实总回报口径与频率。**', '',
        f"区间：{s['start_date']} 至 {s['end_date']}；观察点 {s['observations']} 个。", '',
        '| 指标 | 结果 |', '|---|---:|',
        f"| 基金累计总回报 | {pct(s['fund_total_return'])} |",
        f"| 基准累计总回报 | {pct(s['benchmark_total_return'])} |",
        f"| 累计收益差（百分点口径） | {s['arithmetic_active_total_return'] * 100:.2f} 个百分点 |",
        f"| 相对财富增长 | {pct(s['geometric_relative_total_return'])} |",
        f"| 基金观察频率下最大回撤 | {pct(s['fund_drawdown']['max_drawdown'])} |",
        f"| 基准观察频率下最大回撤 | {pct(s['benchmark_drawdown']['max_drawdown'])} |",
        f"| 相对净值最大回撤 | {pct(s['relative_drawdown']['max_drawdown'])} |",
        f"| 年化跟踪误差（假设频率成立） | {pct(s['annualized_tracking_error'])} |", '',
        '## 应检查的事实', '',
        '- 输入是否已经包含分红再投资；不能用未处理分红的净值代替。',
        '- 基准是否与基金风险和合同目标相匹配。',
        '- 回撤统计只反映输入时点，月中或盘中可能更差。',
        '- 高胜率不等于显著能力；滚动窗口重叠。',
        '- 报告没有考虑个人现金流和个人交易费用。', '',
        '完整数值、假设与限制见 summary.json；本报告没有购买或出售结论。',
    ]
    Path(path).write_text('\n'.join(lines), encoding='utf-8')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument('--demo', action='store_true')
    source.add_argument('--csv', type=Path)
    p.add_argument('--confirmed-total-return', action='store_true')
    p.add_argument('--periods-per-year', type=int, choices=(12, 52, 252))
    p.add_argument('--rolling-window', type=int, default=12)
    p.add_argument('--out', type=Path, default=Path('fund_report'))
    a = p.parse_args()
    if a.csv and (not a.confirmed_total_return or a.periods_per_year is None):
        p.error('For your CSV, confirm total-return basis and supply --periods-per-year.')
    if a.demo and a.periods_per_year not in (None, 12):
        p.error('Demo data is monthly; periods per year must be 12.')
    a.out.mkdir(parents=True, exist_ok=True)
    path = a.csv
    if a.demo:
        path = a.out / 'synthetic_monthly_total_return.csv'
        make_demo(path)
    summary, series, rolling = analyze(load_rows(path), a.periods_per_year or 12, a.rolling_window)
    summary['synthetic_data'] = a.demo
    summary['input_path'] = str(path.resolve())
    (a.out / 'summary.json').write_text(json.dumps(summary, indent=2, ensure_ascii=False, allow_nan=False), encoding='utf-8')
    write_csv(a.out / 'normalized_series.csv', series, list(series[0]))
    write_csv(a.out / 'rolling.csv', rolling, ['start_date', 'end_date', 'fund_return', 'benchmark_return',
                                               'arithmetic_active_return', 'geometric_relative_return'])
    write_report(a.out / 'report.md', summary)
    print('Offline report saved:', (a.out / 'report.md').resolve())
    print('Synthetic data:', a.demo, '| No trading or AI connection.')


if __name__ == '__main__':
    main()
