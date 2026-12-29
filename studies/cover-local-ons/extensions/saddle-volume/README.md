# Deterministic universal portfolios by compressing a saddle potential

Shifan Zhang · December 2026 · research preprint

The paper gives a deterministic known- and unknown-horizon algorithm for arbitrary sequences of nonnegative, nonzero price relatives. Theorem 1 proves log-wealth regret of order $d\log(1+T)$, worst-round cost $O(d^5\log(1+t))$ in exact real arithmetic and $O(d^3)$ real registers. Theorem 4 gives a positive tolerance for choosing the retained hyperplane. Its Householder construction handles small nonzero directions within that tolerance. Theorem 5 gives a rounded deterministic strategy with polynomial worst-round bit complexity under binary-prefix access to normalized returns. For explicit rational input it also charges the bit length of the current row. The proof has had internal mathematical and computational checks. Independent review remains pending.

## Reading the proof

Theorem 6 gives a nonlinear path-dependent credit for exact tangent retention. The guaranteed improvement over the same deterministic regret ceiling is at least 6.74 times cumulative leverage. The standard positive-tolerance strategy retains the earlier coefficient 6.5. On the 1,194-month numerical replay the nonlinear credit was 0.005273907.

The finite-precision construction also admits an exact rational retained hyperplane. Run `python rational.py --exact-tangent` for the rotating-winner examples, or pass `exact_tangent=True` to `portfolios`. The graph basis spans a hyperplane containing every computed lift. It stretches vector lengths by at most $1+2\delta$ on each round. Section 8 bounds the accumulated distortion. The reference implementation uses the rational reflection variant by default.

Read `main.tex` or the compiled PDF. Lemma 2 controls the second derivative along joint affine lines. Lemma 3 shows why the dimension reduction preserves the one-round volume credit. Equation (9) is the one-round potential inequality. Equation (11) bounds every prefix for a fixed epoch horizon. Section 6 gives the actual stopping criterion, operation count and horizon-free construction. Section 5 bounds the terminal metric and the size of the coefficients directly from a global upper bound on every stored vertex quadratic. See VERTEX-BOUND.md for a derivation in Chinese.

## Reproducing the checks

The finite-precision solver also supports `bordered_oracle=True` in `portfolios` or `State.solve`, and `--bordered-oracle` on the command line. This version computes the gradient from column-replaced determinants on rational data. It takes up to O(d⁵) arithmetic operations per gradient. The default trace evaluation takes O(d³). The exact test suite compares both evaluations in every coordinate and along joint directions, as well as their selected portfolios through a restart.

The Python programs require Python 3 and NumPy; the recorded results used NumPy 2.3.5. Run from this directory.

```sh
python check.py
python rational.py
python rational_checks.py
python ellipsoid.py
python market_replay.py /path/to/10_Industry_Portfolios_CSV.zip
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

`check.py` implements the state, gradient, basis completion, and compression. It compares the full and compressed states at each trade. It uses a Newton root solver and accepts an iterate only when both saddle residuals meet the theoretical threshold. The floating-point Newton implementation is for numerical replays. `ellipsoid.py` separately exercises the paper's central-cut routine. The tolerant_basis routine implements the positive-tolerance construction in Theorem 4. The tolerance tests compare the predicted volume loss and its derivative with direct computations using both metrics.

The historical input is the value-weighted monthly ten-industry file from the [Kenneth R. French Data Library](https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/Data_Library/det_10_ind_port.html). The parser uses all 1,194 observations from July 1926 through December 2025. SHA-256 of the archive used here was `cee051709825e60cc38f2aff01c2dec52265aa7ea4a1fefa023a2c8114a5166e`. The archive can change when the provider revises the data. The replay reports its hash and solves the hindsight benchmark with a first-order concavity gap. Source data are distributed by their provider.

The rational reference uses integer square roots and exact fractions for the saddle tests, stored coefficients, matrix operations and all trading decisions. The portfolios generator yields a rational trade before accepting the next row and handles epoch restarts. It accepts either explicit rational returns or normalized prefix codes. The two small examples exercise the proved stopping rule. Independent rational tests cover the global minima and translated slopes of 216 vertex errors, degenerate normal computations and equality of the two input interfaces across a restart.

## Lean

Lean 4.24.0 and mathlib at tag v4.24.0 (pinned commit in `lakefile.toml`) were used. From a machine with Lean and its package dependencies available:

```sh
lake update
lake exe cache get
lake build
python verify_lean.py
```

The default Lake targets include the local modules in dependency order. The short geometry note explains the change of coordinates and maps the mathematical hypotheses to the Lean statements. [Geometry and formal scope](FORMAL-GEOMETRY.md)

| File | Kernel-checked scope |
|---|---|
| Tangent.lean | Global rational log-loss minorant, scalar saddle completion, leverage payment and signed summation. |
| SaddleProjection.lean | Matrix equality on the retained subspace, derivative at contact, projected residual Gram identity and column contraction. |
| SaddleVolume.lean | A finite-sum frame estimate under normalized contractions, Frobenius symmetrization, cross-term cancellation, curvature assembly, lift constants, completion of the square, one-step accounting and pathwise telescoping. |
| SaddleRates.lean | Explicit rank-one credit, motion coefficient and terminal comparator fee. |
| SaddleLogDet.lean and SaddleDeterminant.lean | Local scalar calculus, Schur elimination and the first two orders of the true log determinant at the identity. |
| SaddleFrame.lean | The dimension-independent frame bound from two finite isometries and a partition of coordinates. |
| SaddleGram.lean and SaddlePencil.lean | Curvature of the actual log determinant for smooth Gram factors, then the rational matrix path in a basis diagonalizing the metric slope. |
| SaddleNormalized.lean | Lower bound along a normalized joint line with the frame estimate discharged, and the complementary pure-dual upper bound. |
| SaddleContact.lean | Agreement of the directional log-volume derivatives at a normalized compression anchor. |
| SaddleLocalization.lean | Integration of the lift curvature, localization using the chord to a feasible endpoint, and the one-round fee conditional on the lift and credit estimates. |
| SaddleCredit.lean | Rank-one determinant identity, credit and its first directional derivative from the entrywise derivative of the old metric, and the leverage cap from the directional barrier bound. |
| SaddleTolerance.lean | Whitened hyperplane determinant from the completeness identity, scalar volume loss, its gradient bound from the paper's derivative estimate, and one-round scalar accounting. |
| SaddleRounding.lean | Global vertex nonnegativity from the actual entry errors and biases, the weighted mixed-derivative bound, the terminal penalty and the prefix loss transfer. |
| SaddleHistory.lean and SaddleTransport.lean | Vertex updates under affine restriction and signed rounding, the exact accumulated error, and comparison with the uncompressed history. |
| SaddleVertex.lean and SaddleMetric.lean | Global vertex ceiling and the directional form of the actual matrix assembled from the stored gradients and inverse metric. |
| SaddleChart.lean and SaddlePositive.lean | Coordinate bounds, invertibility, symmetry and the terminal matrix enclosure along the stored recursion. |
| SaddleLocalSlope.lean | A local bound on the derivatives of the stored dual metric obtained by completing the square at each vertex and testing the chart leverage. |
| SaddleWhiten.lean, SaddleBlockPencil.lean and SaddleMovingMetric.lean | Fixed spectral bases and local transfer of ordinary log-determinant derivatives from rectangular block factors to the physical matrix. |
| SaddleStateLine.lean and SaddleTradingCurvature.lean | Joint and pure-dual curvature from the vertex arrays, also specialized to the actual recursive state. |
| SaddleSmoothMetric.lean, SaddleObjectiveLine.lean and SaddlePhysicalLift.lean | Derivative witnesses, curvature of the full objective, and integration along the computed inverse-metric lift. |
| SaddleDualGap.lean | A global dual quadratic upper model and a bound on the gap between the anchor and the dual supremum from its directional residual. |
| SaddlePhysicalCredit.lean | Leverage and anchor credit for the observed return. Recomputes the augmented block metric and differentiates its log-volume gain in the original coordinates. |
| SaddleMetricSlope.lean | Derivative of the stored metric in a fixed direction, dimension-independent lifted and pure-dual credit bounds, and the scalar rounded payment retaining 13/2 times the leverage. |
| SaddleAffineContact.lean | Exact contact for the value and first derivative of the physical saddle objective after a rectangular affine restriction. Norm and range of the rational graph construction. |
| SaddleBorder.lean | Schur factorization of the three-block determinant, column-replacement log derivative, and an algebraic formula for the joint derivative at any feasible trade. |
| SaddleStopping.lean | From the two finite tests on the bordered oracle to the old-state supremum gap and joint directional bound for every feasible displacement. |
| SaddleExactPayment.lean | Updated return radius, nonlinear leverage payment and its 6.74 lower bound, and the rounded one-step inequality conditional on the anchor, local model and convex chord. |
| SaddleSpectral.lean and SaddleEpoch.lean | Determinant from a directional enclosure, the extrema of the stored objective, smoothing and the multiplicative transfer to actual wealth. |
| SaddleCertificate.lean and SaddleTrading.lean | Finite-epoch true-wealth comparison. The latter uses the matrix computed from the stored coefficients and assumes the one-step saddle payment. |

The end-to-end theorem about the algorithm still requires deriving the local saddle payment from the implemented trading step. The horizon-free schedule, oracle implementation and operation counts also remain outside the kernel proof. The paper gives mathematical arguments for these steps.

## AI assistance

OpenAI Codex assisted with the construction, proof development, writing and verification code. The named author is Shifan Zhang.
