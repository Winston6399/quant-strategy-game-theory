# Can the last closing prices locate a one-lot boundary?

The purchase of a first 100-share lot is discrete. Locating its funding threshold at the signal close also requires knowing what cash the old stock will raise on the next session, and what price cap will apply to the new stock on the session after that. A CNY 1 neighborhood around the estimated threshold rarely spanned the executable boundary in these historical simulations. Event records (`boundary_events.csv`, [local rebuild](REPLICATION.md#locally-regenerated-files))

## Design

This post-hoc diagnostic uses the existing 2021–2025 CSI 500 pairs and the previously specified CSI 1000 extension. Each pair supplies an incumbent, an entrant and a common decision date. Let the starting slot have budget \(q=A/10\), and let \(n\) denote a multiple of 100 incumbent shares. Define \(L\) as 102% of the entrant's signal close, rounded down to the nearest cent. Let \(b(L)\) be the cash required for 100 shares at that limit, including the buy commission and transfer fee. Let \(s(n)\) be the loss from selling \(n\) incumbent shares at their signal close under the assumed half-spread, commissions, stamp duty and transfer fee. Both calculations use signal-date fee rates. Predicted funding after sale is \(q-s(n)\), so a candidate crossing is

\[
q^*(n) = b(L)+s(n).
\]

The design fixes the half-width at CNY 1 of slot budget. It retains a crossing only if both \(q^*-1\) and \(q^*+1\) endow the same strictly positive number \(n\) of incumbent shares and predict an order change from exactly zero to exactly 100 entrant shares. When multiple positive-share solutions qualify the smaller is used. All selected pairs had one solution. The two simulated total-account budgets differ by CNY 20. Budgets are continuous counterfactuals, and their distribution differs from the three fixed budget settings of the main study. The median eligible slot threshold was CNY 1,038 in the CSI 500 and CNY 1,136 in the CSI 1000. [Calculation](boundary.py) · [Main pairing rule](study.py)

Only after eligibility and both budgets have been set does the frozen ledger use the D1 sale, D1 closing price and applicable action adjustments to size an order. The D2 opening bar and execution guards then determine whether it fills. Each branch includes any modeled distributions and values holdings at the following month's first open. \(Y\) is hold minus attempted-switch terminal wealth divided by the corresponding initial slot, in bp. We report the high-budget value minus the low-budget value. A second measure computes the high-minus-low difference in CNY first, then divides by the common \(q^*\). That measure is exactly zero whenever the two accounts complete the same trades in this experiment. [Execution engine](engine.py) · [Design of CSI 1000 extension](EXTENSION_PLAN.md)

## Funding and execution

| 2021–2025 pairs or events | CSI 500 | CSI 1000 |
|---|---:|---:|
| All fixed stock pairs | 70 | 73 |
| Removed because neither side could own the incumbent near the cash-only boundary | 33 | 41 |
| Removed because incumbent quantity was unstable around the boundary | 1 | 0 |
| Eligible pairs / represented months | 36 / 27 | 32 / 23 |
| Actual order and fill both zero at both budgets | 23 | 18 |
| Actual order and fill positive at both budgets | 13 | 13 |
| Actual order changed from zero to 100 | 0 | 1 |
| Actual filled shares changed from zero to 100 | 0 | 1 |
| Successful buys at lower / higher budget | 13/36 / 13/36 | 13/32 / 14/32 |
| Median absolute displacement of the threshold in CNY | 10.99 | 12.99 |

All incumbent sales succeeded among the eligible pairs. The actual size of the order can already be determined after D1 by updating the cost of the entrant lot and the proceeds of the incumbent sale. The first component's median absolute change was CNY 7.00 in the CSI 500 and 14.00 in the CSI 1000. Absolute changes attributable to incumbent proceeds had medians of CNY 2.50 and 3.50. The two signed changes add for each event. Their marginal medians need not add. Every funded order then filled at D2 under the specified guards. Thus the dated inputs supplying cash and the limit accounted for the observed missed crossings before the D2 opening print was used. The realized cash thresholds are diagnostics and were withheld from eligibility. Pair-level components and statuses (`boundary_events.csv`, [local rebuild](REPLICATION.md#locally-regenerated-files))

## Paired payoff differences

For each metric we average pairs within a decision month, then give each represented month equal weight. The intervals draw 4,000 circular six-month blocks on the original 60-month calendar, keeping each event's two budgets together and omitting empty months from each draw's mean. The table above gives raw counts. For example, one crossing in 32 eligible CSI 1000 events gives 3.1% on an event basis and 4.3% under month weighting. [Estimates and valid draw counts](results/boundary_summary.csv)

| High-budget minus low-budget estimate | CSI 500, mean (95% block interval) | CSI 1000, mean (95% block interval) |
|---|---:|---:|
| Fraction of months' eligible pairs crossing in fills | 0.0% (0.0, 0.0) | 4.3% (0.0, 15.8) |
| Buy fill probability, low budget | 40.1% (24.4, 57.3) | 41.3% (26.3, 63.3) |
| Buy fill probability, high budget | 40.1% (24.4, 57.3) | 45.7% (31.7, 68.8) |
| Signed change in \(Y\), bp | −0.14 (−0.59, 0.42) | 42.97 (−0.70, 156.38) |
| Absolute change in \(Y\), bp | 1.14 (0.74, 1.54) | 44.03 (0.69, 157.63) |
| Signed CNY payoff change scaled by common \(q^*\), bp | 0.00 (0.00, 0.00) | 43.25 (0.00, 157.06) |
| Absolute CNY payoff change scaled by common \(q^*\), bp | 0.00 (0.00, 0.00) | 43.25 (0.00, 157.06) |

In the CSI 500 the small differences in \(Y\) are entirely attributable to the different denominators. The zero-width interval for observed filled crossings simply reflects zero observed cases available to resample. It gives no upper bound on the population crossing probability. In the CSI 1000 every CNY effect comes from one January 2021 event, switching from 600603.SH to 002761.SZ. Its threshold was CNY 848.75. The updated purchase requirement rose CNY 2.0000 and net sale proceeds rose CNY 1.9970, leaving the actual boundary just CNY 0.0031 above its signal-date estimate. Buying the lot raised hold minus switch terminal wealth by CNY 84.43 relative to leaving the proceeds in cash, because the purchased lot underperformed cash including its buying costs. The event-specific common-budget difference was +994.74 bp. One event supplies little information about how often either payoff sign would occur. Ledger (`boundary_events.csv`, [local rebuild](REPLICATION.md#locally-regenerated-files))

The calculation identifies a mechanical response to a controlled change in simulated capital for these dates and stock pairs. It has no observed household budgets, exogenous capital assignment, or order-book queue. The bandwidth was kept at CNY 1 per side throughout. Concentration of the first stage in a single pair sharply limits return inference. From the repository root, run `python -m v2.boundary` after building the two source panels. [Input hashes and parameters](results/boundary_run.json)
