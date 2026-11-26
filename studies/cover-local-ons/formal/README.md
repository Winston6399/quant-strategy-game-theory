# Lean verification of local portfolio compression

The project uses the Lean 4.24.0 standard distribution. The Lake manifest has no external packages. From this directory run

```sh
lake build
lake env lean Audit.lean
```

The audit prints the foundational axioms of the principal theorems. The algebraic results quantify over a linearly ordered field. Lists encode finite histories, permit repeated returns and retain their weights.

| Result in the paper | Lean declaration | Scope |
| --- | --- | --- |
| Weighted movement after new returns | `movement`, `row_displacement`, `huber_minorant` | Proves the finite-sum bound from the two directional stationarity equations, positivity and leverage masses |
| Leverage masses | `leverage_trace` | Proves the trace equality from the weighted Gram entries and the diagonal of the inverse product |
| Radius after peeling | `survivor_radius` | Converts the final scalar leverage-energy inequality into the half-radius bound |
| Local transfer to a new minimizer | `local_minimizer_stability` | Uses segment convexity, quadratic growth and approximation on the ball. Proves localization and the objective-to-distance bound |
| Positive polynomial quadrature update | `preserve_moment` | Proves exact invariance of a given moment under a nullspace step |
| Propagation to cumulative loss | `chain_error`, `transfer_regret` | Sums the per-level distances and per-round loss errors |
| Availability and cost of background jobs | `parent_schedule`, `work_quota` | Proves the timestamp formula, startup fallback, coverage and sufficient integer work quotas |
| Unknown horizon | `phase_log_budget`, `phase_work_horizon` | Proves the log-budget sum and squared-horizon bound for the restart schedule |
| Exponential size of exact positive quadrature | `Cube.portfolio_moment_barrier` | Proves the node lower bound in the original asset coordinates, for arbitrary synthetic nodes, from equality of all polynomial integrals through the stated degree |
| Strictly positive returns near one | `Cube.pair_bounds`, `Cube.pair_sum`, `Cube.portfolio_locality` | Proves coordinate positivity, pair normalization and the gain interval for every simplex portfolio |

The unrestricted runtime and regret theorem has a paper proof. A full Lean proof still requires the analytic connection from the actual log-determinant objective to stationarity, matrix peeling, Taylor error and the ellipsoid oracle, followed by a verified account of the algorithm's primitive operations. The baseline VB-FTRL regret theorem is cited in the paper. The equal-leverage symmetry argument for the paired example is also on paper.
