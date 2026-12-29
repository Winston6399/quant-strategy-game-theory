# Matching the CSI 500 portfolio to a tradable CSI 500 fund

The primary event test compares keeping an incumbent with attempting to replace it. The separate full-account exercise also needs a passive investment from the same index universe. The China Southern CSI 500 ETF (Shanghai 510500) provides that comparison for January 2021 through December 2025. The supplement uses the completed forecast and portfolio paths. It does not enter model selection or the prespecified decision test. [Fund agreement and benchmark in the 2023 annual report, §2.2](https://www.sse.com.cn/disclosure/fund/announcement/c/new/2024-03-30/510500_20240330_LM9Y.pdf#page=5)

## Execution and source checks

The 510500 unadjusted minute archive comes from the same pinned release as the 510300 benchmark. All 1,212 observed sessions matched the published calendar. For every month, the archive contained positive volume for the first session's 15:00 close, second session's 09:30 opening bar, and final session's 15:00 close. The five December closing prices differed from the manager's year-end unit NAVs by −10.77, +0.85, −9.23, −9.80 and −1.98 bp in chronological order. This tests price levels against a separate valuation source at five dates. Individual opening prints remain sourced to the minute archive. [Pinned data release](https://huggingface.co/datasets/neigezhu/china-etf-1min-ohlcv/tree/4b7e48c1e8265cc7d25baee55879dd5bbb24f74d) · [2023 fund report, §3.1](https://www.sse.com.cn/disclosure/fund/announcement/c/new/2024-03-30/510500_20240330_LM9Y.pdf#page=7) · [2025 fund report, §3.1](https://www.sse.com.cn/disclosure/fund/announcement/c/new/2026-03-31/510500_20260331_Q394.pdf#page=7)

| Event | Verified amount and treatment | Fund manager disclosure |
|---|---|---|
| August 26, 2022 closing share split | 1 old share became 1.14539 shares. The manager rounded any fractional entitlement **up** to the next whole share for each holder. The account applies this once to all shares held after the August order. | [Terms](https://www.sse.com.cn/disclosure/fund/announcement/c/new/2022-08-23/510500_20220823_1_aMMa3ZNB.pdf#page=1) · [Completion](https://pdf.dfcfw.com/pdf/H2_AN202208291577764682_1.pdf#page=1) |
| May 2024 distribution | CNY 0.087 per share. Record date May 16, ex-date May 17, cash paid May 22. | [Distribution announcement](https://www.sse.com.cn/disclosure/fund/announcement/c/new/2024-05-10/510500_20240510_LM77.pdf#page=2) |
| January 2025 distribution | CNY 0.091 per share. Record date January 15, ex-date January 16, cash paid January 21. | [Distribution announcement](https://www.sse.com.cn/disclosure/fund/announcement/c/new/2025-01-09/510500_20250109_GIJW.pdf#page=2) |

Section 3.3 of the 2023 and 2025 annual reports accounts for the full five-year cash distribution schedule. Both payments occurred after that month's purchase date and before month end. Each fund account received the cash at full entitlement precision, with no personal income tax charge as provided in the announcements. Cash could first finance a new order the following month. [2023 report](https://www.sse.com.cn/disclosure/fund/announcement/c/new/2024-03-30/510500_20240330_LM9Y.pdf#page=9) · [2025 report](https://www.sse.com.cn/disclosure/fund/announcement/c/new/2026-03-31/510500_20260331_Q394.pdf)

Both ETFs use the same funded order rule. The first session's closing price sets a maximum buy price at 102%, rounded down to CNY 0.001. Orders use 100-share lots and incur one adverse basis point on the second session's opening reference plus 2.5 bp commission subject to a CNY 5 minimum. The cash policy makes its initial purchase and retains the remaining cash. The reinvestment policy tries to buy additional lots from all available cash at each subsequent monthly decision. Fund expenses accrue within the fund. Ending wealth marks the shares at the last close. [Shared execution engine](portfolio.py)

## Results

| Initial CNY | 510300 reinvest CAGR | 510500 cash CAGR | 510500 reinvest CAGR | CSI 500 K10 | CSI 500 K20 | CSI 500 model | Model minus 510500 reinvest, annual log pp (95% interval) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 20,000 | −0.49% | 4.32% | 4.70% | 4.75% | 10.32% | 5.18% | 0.46 (−14.62, 15.45) |
| 100,000 | −0.55% | 4.34% | 4.65% | 5.66% | 10.23% | 5.10% | 0.43 (−14.56, 15.38) |
| 500,000 | −0.53% | 4.37% | 4.65% | 5.73% | 10.43% | 5.31% | 0.63 (−14.35, 15.83) |

The 20,000-yuan model gained 5.54 annualized log percentage points over the reinvesting CSI 300 fund. A 5.09-point difference between the two ETFs accounts arithmetically for most of that gap. Using the reinvesting CSI 500 fund brings the model difference down to 0.46 points. K20 retained a 5.23-point estimated lead over the same fund (95% interval −8.14 to 18.76). The funds differ in index composition, fees and tracking. Neither this comparison nor its uncertainty interval isolates the return to the earnings-yield signal or an optimal retention rule. The interval resamples 60 matched monthly log-return differences in circular six-month blocks, with 4,000 draws. [Stock and 510300 summaries](results/portfolio_summary.csv) · [510500 summaries](results/style_benchmark_summary.csv) · [Paired contrasts](results/style_benchmark_contrasts.csv)

## Reproduction

From the repository root with the study dependencies and the full-account monthly series in place, run

```sh
python -m v2.style_benchmark
```

The command retrieves the pinned minute and calendar archives to a temporary directory, verifies their hashes and writes the monthly paths, summaries, paired contrasts and run manifest to `v2/results`. Use `--bars` and `--calendar` with local copies for offline reproduction. The run manifest also pins the stock-portfolio output being compared. [Script](style_benchmark.py) · Monthly paths (`style_benchmark_monthly.csv`, [local rebuild](REPLICATION.md#locally-regenerated-files)) · [Manifest](results/style_benchmark_run.json)
