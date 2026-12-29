# Reproducing the incumbent-retention study

Run commands at the parent repository root, where `requirements.txt`, `benchmark/` and `v2/` reside. The published environment uses Python 3.13.4 with NumPy 2.5.5, pandas 3.1.1 and DuckDB 1.4.3. The scripts use opening-session CNY prices, tax and fee rates from the parent ledger, and the frozen experiment definitions. [Primary design](STUDY_PLAN.md) · [CSI 1000 extension](EXTENSION_PLAN.md) · [Portfolio conventions](PORTFOLIO.md)

## Obtain the inputs

```sh
python -m pip install -r requirements.txt
mkdir -p cache
curl -fL --retry 3 -o cache/cn_data.zip https://huggingface.co/datasets/joshuaxql/qlib_data/resolve/ee0fa6b2299cb5e927d2df491888c84f6c9c027a/cn_data.zip
python data_pipeline/fetch_actions.py cache/actions.csv
python -m v2.data.fetch_terminal_actions cache/terminal_actions.csv
python -m v2.data.build cache/cn_data.zip cache/actions.csv cache/terminal_actions.csv v2/data/generated
python -m v2.data.monthends cache/cn_data.zip cache/actions.csv cache/terminal_actions.csv v2/data/generated
python -m v2.data.build_extension cache/cn_data.zip cache/actions.csv cache/terminal_actions.csv v2/data/extension1000
python -m v2.data.audit v2/data/generated
python -m v2.data.audit v2/data/extension1000
python -m v2.data.event_flags v2/data/generated
python -m v2.data.event_flags v2/data/extension1000
```

Bash examples use `mkdir -p` and `curl`. On Windows PowerShell use `New-Item -ItemType Directory -Force cache` and `curl.exe`. Existing stock archive and distribution files from the parent study can be passed directly. The study builders check their frozen SHA-256 values and apply the issuer-confirmed July 2021 distributions to all universes. A subsequent provider revision may require the archived original input. Each panel's coverage, dates, ranking rules and missing-data handling are documented with the underlying receipts. [Data instructions](data/README.md) · [Issuer corrections](data/CORRECTIONS.md)

Get the ETF's original minute bars, trading calendar and distribution page. Use the same minute file and HTML to produce the monthly reference file and to simulate the continuous-portfolio comparison.

```sh
curl -fL --retry 3 -o cache/510300.parquet https://huggingface.co/datasets/neigezhu/china-etf-1min-ohlcv/resolve/4b7e48c1e8265cc7d25baee55879dd5bbb24f74d/data/etf_1m/SH/510300.parquet
curl -fL --retry 3 -o cache/market_calendar.csv https://huggingface.co/datasets/neigezhu/china-etf-1min-ohlcv/resolve/4b7e48c1e8265cc7d25baee55879dd5bbb24f74d/metadata/market_calendar.csv
curl -fL --retry 3 -o cache/510300.html https://fundf10.eastmoney.com/fhsp_510300.html
python benchmark/fetch_etf.py --bars-file cache/510300.parquet --calendar-file cache/market_calendar.csv --actions-file cache/510300.html --output benchmark/local
```

## Core batch

```sh
python -m v2.reproduce --etf-prices cache/510300.parquet --etf-actions cache/510300.html --out v2/rebuilt-results --reference v2/results
```

The three stock inputs default to the built CSI 300/500 panel, CSI 1000 extension panel and continuous portfolio month-end marks. Supply `--panel`, `--extension`, `--endpoints` and `--etf-panel` to point to alternative local locations for the frozen files. The batch first checks SHA-256 on each uncompressed stock CSV. It refits the locked CSI 300 rule on the specified training observations, computes primary CSI 500 and secondary CSI 300 decision outputs, summarizes implementation costs, and applies the same saved coefficients to CSI 1000. The continuous portfolio uses the newly saved model. Typeset table bodies are generated from these outputs in `OUT/tables/`.

`--reference` compares regenerated aggregate CSV files and the model metadata to a separate original results directory. The report `OUT/core_verification.json` identifies every compared file and its SHA-256. Supplying an empty output directory makes a clean replication. With the frozen Windows environment, core aggregate bytes can be compared exactly. Different operating systems or numerical libraries can produce different CSV line endings or floating-point formatting. The input panel checks use the logical uncompressed CSV content with fixed LF line endings.

## Auditing the run

- The stock data acquisition logs produce 135,053 tracking rows in the primary panel and 198,467 in the CSI 1000 extension. The main panel covers 30,055 CSI 300 and 47,200 CSI 500 eligible security-months. The extension has 73,713 eligible security-months. The opening-price outcome of the December 2025 cohort ends on 5 January 2026 and the continuous portfolio closes on 31 December 2025.
- `model.json` stores training-only transformations and coefficients. `transport_summary.csv` is generated from the saved coefficients. The serialized event ledger can be audited locally for original share counts, order fills, fees, cash and marked wealth. Published aggregate files preserve numeric estimates without requiring distribution of the original prices.
- `calendar_value.csv`, `policy_value.csv` and `forecast_scores.csv` report distinct forecast objectives. The online data retrieval and the deterministic, local analysis are separate steps. [Data licensing and source boundaries](data/README.md)

## Additional checks

After the core batch above, use the same output directory in these commands. The eight later decision months require the data through 1 September 2026 and December 2025 as the warm-up ranking. The 3,863-row additional corporate-action file includes both distributions from the five-day terminal file.

```sh
python -m v2.data.fetch_terminal_actions cache/actions_2026.csv --through 2026-09-01
python -m v2.data.build_time cache/cn_data.zip cache/actions.csv cache/actions_2026.csv v2/data/time2026
python -m v2.data.audit v2/data/time2026 --prior-panels v2/data/generated/panel.csv.gz v2/data/extension1000/panel.csv.gz
python -m v2.data.event_flags v2/data/time2026
python -m v2.verification --out v2/rebuilt-results --flags v2/data/generated/pair_action_flags.csv --later-panel v2/data/time2026/panel.csv.gz
python -m v2.training_uncertainty --out v2/rebuilt-results
python -m v2.spread_check --archive cache/cn_data.zip --out v2/rebuilt-results
python -m v2.boundary --out v2/rebuilt-results
python -m v2.style_benchmark --calendar cache/market_calendar.csv --portfolio-monthly v2/rebuilt-results/portfolio_monthly.csv --out v2/rebuilt-results
```

The matched-fund command retrieves the pinned 510500 minute archive. A local copy of that archive can be supplied with `--bars`. The source, expected digest and fund announcements are recorded with the method. [Style-matched fund](STYLE_BENCHMARK.md) · [Limit-order boundary](BOUNDARY.md) · [Spread sensitivity](SPREAD_CHECK.md) · [Short calendar extension](TIME_EXTENSION.md)

## Locally regenerated files

The public bundle contains source code and aggregate outputs. Raw stock and ETF prices, derived stock panels, security-level order and forecast ledgers, and event records with security valuations can be rebuilt locally. The following paths use `v2/rebuilt-results` for fresh output. Source documents also use `v2/results` for the corresponding original paths.

| Local result | Producing command |
|---|---|
| `forecast_events.csv`, `decision_ledgers.csv.gz`, `transport_events.csv`, `portfolio_trades.csv` | Core batch above |
| `boundary_events.csv` | `python -m v2.boundary --out v2/rebuilt-results` |
| `spread_quotes.csv`, `spread_event_results.csv` | Spread sensitivity command above |
| `style_benchmark_monthly.csv` | Matched-fund command above |
| `v2/data/{generated,extension1000,time2026}/action_discrepancies.csv` | Respective stock panel builder |
| Legacy `results/actual_switches.csv` and `results/rank_pairs.csv` | `python reproduce.py` at the repository root |

## Tests and figure

Run from the parent rank-buffer-study directory. The last two commands are optional and require the locally rebuilt results.

~~~sh
python -m unittest discover -s v2 -t .
python -m pip install matplotlib
python -m v2.paper.figure --results v2/rebuilt-results --output v2/paper/cash_forecast.pdf
~~~
