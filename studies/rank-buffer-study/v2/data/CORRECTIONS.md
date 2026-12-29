# Corporate-action reconciliation

The first CSI 300/500 build had 323 security–date differences between the independently derived theoretical ex-price and the price-adjustment factor that exceeded the documented tolerance. The initial compressed stock panel had SHA-256 `8b1c72278019e7957c372ab1e444dc536b676954ba65f19e3cd185416096c284`; the uncompressed CSV had SHA-256 `9d5f2873b6722d7045a18b37e4adee218438938ea8d7a634ea3e4e9e968c86df`. The published-terms table contained zero records under the two original stock codes below. No record with the corresponding ex-date and approximate dividend amount was present under another code.

Intersecting the complete discrepancy table with **all** constructed opportunity pairs identified two affected CSI 500 validation events. Both occurred in the July 2021 cohort. In each case, the D2 purchase actually filled at each of the three budgets and the ex-date was later than D2. The discrepancy audit checked both directions of the holdings decision and did not select cases by the sign of model returns. All material differences in a held or order-sizing interval are reviewed by the same rule. A documented cash or share omission is repaired from an issuer statement that identifies the terms and date. A discrepancy without adequate independent evidence remains flagged and available for exclusion. The vendor adjustment ratio alone never supplies a dividend or bonus-share amount.

| Candidate | Incumbent | Ex-date | Gross cash per share | Primary source |
|---|---|---|---:|---|
| 000671.SZ | 600782.SH | 2021-07-05 | CNY 0.3806425 | [Issuer's implementation announcement, 2021-123](https://pdf.dfcfw.com/pdf/H2_AN202106251499975801_1.pdf) |
| 000961.SZ | 600376.SH | 2021-07-16 | CNY 0.556 | [Issuer's 2021 interim report, page 190](https://static.cninfo.com.cn/finalpage/2021-08-27/1210874970.PDF#page=190) |

The builder adds these two documented entitlements to the frozen distribution table for every affected security and calendar interval in all constituent pools. No estimate, feature, cohort assignment or training target outside these cash windows changes as a result. A separate `verified_cash_correction` flag preserves the two sensitivity keys after correcting the data. Filters should distinguish unresolved `factor_discrepancy` from verified corrections. The incidence and baseline branch exposures for each new universe are recomputed by `v2.data.event_flags`. The source corrections also feed the continuous portfolio's separate month-end mark and entitlement file. The baseline declines optional rights subscriptions and records terminal recovery of zero. Both assumptions are audited on the held securities.

An exact cell comparison found two affected rows out of 135,053. The main panel changed only `d2_next_cash` and `d2_next_action_flags` in those rows. The monthly auxiliary panel changed only `d2_to_monthend_cash` in the same rows. The corrected main CSV has uncompressed SHA-256 `2802ee0dde1cdd79d00f8d85179ed479de0a6dc7b836edc4b7a2a32a25942efb`. The corrected month-end CSV has uncompressed SHA-256 `626c9240a449fe61f68789040acdad3a36b2e2e0315403b88ca4188146ddef65`.

| Data audit | CSI 300/500 | Separate CSI 1000 extension |
|---|---:|---:|
| Tracked security-month rows | 135,053 | 198,467 |
| Material discrepancies after issuer corrections | 321 | 348 |
| Distinct tracked delistings in valuation windows | 68 | 101 |
| Unresolved discrepancy intersections with constructed incumbent/candidate windows | 0 | 0 |
| Zero-recovery intersections with those windows | 0 | 0 |
| Previously omitted, now corrected cash distributions intersecting those windows | 2 | 0 |

The separate CSI 1000 logical panel hash is `7cf18f872396e5c6c23e4c0fc2382d5bca789ac896f366240dfae289d639704d`. Its 158 constructed opportunities include 73 in the extension's 2021–2025 test window. The inventory covers both involved names for every constructed pair, including opportunities where a particular small account could not take the position.
