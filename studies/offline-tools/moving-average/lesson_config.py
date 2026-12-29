"""Configurable offline lesson using artificial prices only. Python 3.10+."""
import argparse
import hashlib
import json
import sys
from pathlib import Path
from quant_demo import Config, backtest, generate_demo, load_bars, validate, write_csv


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=Path('lesson_result'))
    parser.add_argument('--cash', type=float, default=100_000.0)
    parser.add_argument('--weight', type=float, default=0.30)
    parser.add_argument('--fast', type=int, default=20)
    parser.add_argument('--slow', type=int, default=60)
    parser.add_argument('--fee-rate', type=float, default=0.0003)
    parser.add_argument('--slippage', type=float, default=0.0005)
    args = parser.parse_args()
    config = Config(initial_cash=args.cash, target_weight=args.weight,
                    fast=args.fast, slow=args.slow,
                    fee_rate=args.fee_rate, slippage=args.slippage)
    validate(config)
    args.out.mkdir(parents=True, exist_ok=True)
    data_path = args.out / 'synthetic_prices.csv'
    generate_demo(data_path)
    summary, curve, trades, decisions = backtest(load_bars(data_path), config)
    summary['synthetic_data'] = True
    summary['data_source'] = str(data_path.resolve())
    summary['learning_notice'] = 'Artificial prices only; results cannot establish investment profitability.'
    write_csv(args.out / 'equity.csv', curve, list(curve[0]))
    write_csv(args.out / 'trades.csv', trades, ['date', 'side', 'qty', 'price', 'fee', 'reason'])
    write_csv(args.out / 'decisions.csv', decisions, list(decisions[0]))
    (args.out / 'summary.json').write_text(
        json.dumps(summary, ensure_ascii=False, indent=2, allow_nan=False), encoding='utf-8')
    script_dir = Path(__file__).resolve().parent
    manifest = {
        'python_version': sys.version,
        'command_arguments': sys.argv[1:],
        'working_directory': str(Path.cwd()),
        'synthetic_data': True,
        'sha256': {
            name: hashlib.sha256(path.read_bytes()).hexdigest()
            for name, path in {
                'input_data': data_path,
                'strategy_source': script_dir / 'quant_demo.py',
                'lesson_source': Path(__file__).resolve(),
            }.items()
        },
        'config': summary['config'],
    }
    (args.out / 'manifest.json').write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2, allow_nan=False), encoding='utf-8')
    print('Artificial data lesson finished:', args.out.resolve())
    print('Return:', format(summary['total_return'], '.2%'))
    print('Observed close drawdown:', format(summary['max_close_drawdown'], '.2%'))
    print('Fills:', summary['fills'])
    print('No live connection. Artificial results do not validate a strategy.')


if __name__ == '__main__':
    main()
