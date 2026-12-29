# Monthly signals and opening prices for CSI 300 and CSI 500

The two universes use the same historical trading calendar, trailing earnings definition, exchange-board rule and price source. A security can belong to different indices at different dates. Each security and entry month has one physical row and a separate rank for each eligible index. The last cohort enters in December 2025 and is valued at the first session on 5 January 2026.

## Rebuild

Run from the **parent repository root** on Python 3.13 with the dependencies in the parent `requirements.txt`. The original frozen Qlib archive and Eastmoney action CSV supplied to the v1 stock builder can be reused directly. For a new checkout, the parent data pipeline documents the archive download and provides `python data_pipeline/fetch_actions.py actions.csv`. The additional small download covers the first five calendar days of 2026. [Original stock data inputs](../../data_pipeline/README.md) · [Source snapshot](https://huggingface.co/datasets/joshuaxql/qlib_data/tree/ee0fa6b2299cb5e927d2df491888c84f6c9c027a)

```sh
python -m v2.data.fetch_terminal_actions terminal_actions.csv
python -m v2.data.build cn_data.zip actions.csv terminal_actions.csv v2/data/generated
python -m v2.data.audit v2/data/generated --v1 data_pipeline/generated/stock_panel.csv.gz
python -m v2.data.monthends cn_data.zip actions.csv terminal_actions.csv v2/data/generated
python -m v2.data.event_flags v2/data/generated
```

The audit can also run without `--v1`; this omits only the comparison with the legacy eligible ranks. All three raw input hashes are mandatory for the frozen run. The 2016–2025 action table contains 33,578 records. The terminal window contains two more ex-dates on 5 January 2026. They correspond to CNY 0.12 per share for 601607.SH and CNY 0.19 for 603408.SH. Live changes to the upstream tables require a separately identified replication. Raw inputs are obtained from their upstream distributors. [Eastmoney distribution records](https://data.eastmoney.com/yjfp/)

The CSI 1000 extension writes to a separate output directory. Use the identical three inputs and the same main-board, signal, eligibility and order-price rules. The extension builders and audits do not fit a model.

```sh
python -m v2.data.build_extension cn_data.zip actions.csv terminal_actions.csv v2/data/extension1000
python -m v2.data.audit v2/data/extension1000
python -m v2.data.event_flags v2/data/extension1000
```

The Hugging Face snapshot is labelled MIT by its publisher. Original records originate with TuShare and Eastmoney. Distribution rights for those third-party inputs have not been independently granted to this project. The public replication can distribute fetching/building code, source citations and aggregate audits, with raw snapshots and security panels generated locally. The two manually transcribed factual cash terms in `issuer_actions.csv` cite the issuer documents. [TuShare source](https://tushare.pro) · [Eastmoney distribution database](https://data.eastmoney.com/yjfp/)

The short 2026 extension takes the December 2025 row solely as a ranking warm-up. It then follows the first eight 2026 entry cohorts through the 1 September opening. The archive includes raw daily markets and PIT records through 30 September 2026. The independently frozen Eastmoney window has 3,863 records with ex-dates from 1 January through 1 September 2026 inclusive, SHA-256 `21c309b29f256fa5e67ec2c1e7280f2f48d02132044251313efaa156560066d2`. This longer window includes the two January opening entitlements and is supplied in place of the initial two-record terminal file. The short panel writes to its own directory. It can be audited against all three December warm-up rankings, earnings yields and signal-close prices of the original panels.

```sh
python -m v2.data.fetch_terminal_actions actions_2026.csv --through 2026-09-01
python -m v2.data.build_time cn_data.zip actions.csv actions_2026.csv v2/data/time2026
python -m v2.data.audit v2/data/time2026 --prior-panels v2/data/generated/panel.csv.gz v2/data/extension1000/panel.csv.gz
python -m v2.data.event_flags v2/data/time2026
```

The verified short panel contains 12,525 security-month rows across 1,393 tracked listings, including the warm-up. Its uncompressed CSV SHA-256 is `cdbab1bfea52ed871885680596120446a431f1ccf8456127a3a8fbebfb580b3b`. All three original December 2025 rankings, signal earnings yields and signal closes were reproduced exactly (230, 345 and 558 eligible observations). All 11,132 shared adjacent-month opening marks agree. In the eight validation months the fixed pairing rule produced five CSI 300, six CSI 500 and seven CSI 1000 opportunities. None intersected the 14 flagged corporate-action dates or the one zero-recovery delisting. The eight months were appended retrospectively from the frozen snapshot. Coverage · Signal and pricing checks · Action-exposure checks

## Keys, dates, selection and valuation

| Fields | Definition |
|---|---|
| `symbol,signal_date,d1_date,d2_date,next_d1_date` | Security identifier, previous month's final trading session, current month's first and second sessions, and next month's first session. Entry months span January 2016 through December 2025. |
| `member300,member500,rank300,rank500` | Historical membership at the signal date and unique ranks within each eligible main-board universe. An empty rank means the name cannot enter from that pool. Membership comes from dated index-weight snapshots. Changes can lag index-provider announcements. |
| `earnings_yield,signal_close,signal_status,report_period,latest_disclosure` | Unrounded trailing reported profit divided by signal-date total market cap in the calculation, serialized to twelve significant digits. Signal close is the unadjusted printed close in CNY. Status retains the eligibility reason. The latest contributing announcement date uses YYYYMMDD and the reporting period uses YYYYQQ. |
| `d1_open,d1_close,d2_open,next_d1_open` | Reference prices in yuan per share. For a genuine print the value is the daily unadjusted price, rounded to CNY 0.01 to remove binary storage noise. For a suspended name the mark uses the last available raw close adjusted for announced cash and shares since that print. Theoretical carry marks need not lie on the trade tick. A delisted name uses a zero recovery at the first valuation on or after the recorded delisting date. |
| `{d1,d2,next_d1}_{traded,mark_source,can_buy,can_sell,up_limit,down_limit}` | Traded indicates a raw daily open and close with positive reported daily volume. A valid daily opening print proxies an auction execution. The opening buy (sell) requires an observed upper (lower) bound and a price below (above) it by more than CNY 0.004. Other side or closing-session flags are independent. This rule treats a print at the relevant limit as unfillable. Tick-level queue and depth are unavailable. |
| `d1_close_can_buy,d1_close_can_sell` | Directional daily limit and trading checks at the first session's printed close. |
| `{pre_d1,d1_d2,d2_next}_{factor,cash}` | Share multiplier and **gross** cash in yuan per old share. Each interval is left-open and right-closed. The endpoints are (signal close, D1 open], (D1 open, D2 open], and (D2 open, next D1 open]. An action on D2 belongs to the D1 holder, and one on next D1 belongs to the holder entering from D2. Summer weekends and market holidays are handled by the exchange calendar. |
| `delist_date,exit_price` | Populated when a recorded delisting falls strictly after signal date and on or before next D1. Recovery is zero, including for corporate reorganizations. A security-date can span two adjacent overlapping rows. `terminal_rows.csv` is an audit inventory. A simulated investor is affected only if holding the stock to the relevant exit. |
| `{pre_d1,d1_d2,d2_next}_action_flags` | Number of material unmatched corporate actions detected within the indicated interval. Detection occurs when a valid close and adjustment factor resume after a suspension. Flags are retrospective quality checks. |

Two adjacent monthly rows overlap at the next opening. An investor already carried through the preceding `d2_next` interval has received all next-D1 entitlements. A new calculation starting from the old shares at the prior signal close applies `pre_d1` once. Cash uses ex-date entitlement because the stock source does not supply cash payment dates. For new orders that may depend on unsettled dividends, the strategy layer must specify when those entitlements count as available cash. Recorded zero recovery, unexercised rights, and unsettled dividends are separate assumptions.

For a suspended quote with old close \(P\), accumulated per-old-share cash \(D\), and share multiplier \(F\), the carry price is \((P-D)/F\). Recognizing the same cash/share entitlement in the ledger preserves the pre-event mark until the security trades again. Missing opening prints block execution. With both a trade print and a positive close, corporate actions affect only share count and cash, since the raw traded price is already ex-entitlement. If an issuer leaves an index while suspended, its historical marks remain in the tracking panel.

## Audits

- `coverage.csv` records monthly constituent and eligible counts by pool and contemporaneous membership overlap after the board restriction. `audit.json` also records counts of names migrating between pools over the decade, the inputs, source types, and cross-sectional selection reasons. All codes use the main-board prefixes `60` in Shanghai and `00` in Shenzhen. Status counts use one reason per member-month in priority order: ST, no signal trade, missing market cap, insufficient or stale earnings, nonpositive earnings.
- `action_discrepancies.csv` compares the expected ex-price from the Eastmoney entitlements between adjacent observed trading closes with the exchange ex-price implied by TuShare factors. A difference greater than the larger of CNY 0.025 and 0.1% of the previous close is flagged. The table can capture optional rights, source omissions and other corporate events. It cannot detect an event missing from both sources. It gives the event-review inputs, without using future discrepancies to rerank or drop candidates.
- `validation.json` records the uncompressed CSV content hash, number of linked D1 marks checked across adjacent months, and the optional v1 cross-check. The audit verifies calendar ordering, uniqueness, rank monotonicity and density, availability of all dated signals, non-executability of carried prices, and delisting chronology. Raw daily market features in the snapshot use float32 and historical filings were obtained retrospectively. The source's archived announcement versions are used as supplied.
- `monthend_marks.csv.gz` uses the same symbol-month keys as the main panel. It records the last session of the month and its raw or entitlement-adjusted carried close. It separately aggregates the post-D2 share and cash entitlements through that month's end. `monthend_audit.json` reconciles those entitlements with the next opening on every row. The December 2025 auxiliary month-end valuation is dated 31 December.
- `pair_action_flags.csv` contains audit keys for every constructed pair that meets a factor discrepancy, a source correction, or a zero-recovery exit in an economically relevant window. For incumbents the window runs from signal close (excluded) to next D1 (included). For entrants, events between D1 and D2 can affect the buy limit, and events after the D2 buy affect holding wealth. Each row distinguishes ownership, filled orders, exposure through the buy-limit formula and actual branch exposure under the baseline assumptions. `pair_action_audit.json` counts distinct event–flag intersections by sample. The correction log gives the initial input and the exact sources for revisions. [Correction log](CORRECTIONS.md)
