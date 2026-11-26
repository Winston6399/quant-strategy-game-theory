# A shape characterization of completely monotone price impact

[Read the manuscript](main.pdf) · [Main LaTeX source](main.tex) · [作者审读与投稿判断](REVIEW.zh.md)

This research manuscript studies a fixed buy target, signed trades and a quadratic charge for the unfilled inventory. It characterizes which stationary positive-semidefinite impact kernels give nonnegative even differences at every horizon. It includes both finite-grid and continuous-time theorems.

## What the characterization says

On a grid write `b[n]` for the impact cost coefficient at lag `n`, including the instantaneous charge at zero. The following conditions are equivalent:

1. The coefficients are the moments of a finite positive measure on the unit interval.
2. Every optimal schedule at positive inventory risk is a positive mixture of geometric profiles measured from the first and last dates.
3. At every horizon, all even differences of the optimal trades are nonnegative along an unbounded sequence of inventory penalties.

The transform representation gives log-convexity and positive-semidefinite Hankel matrices. A high-risk expansion recovers kernel differences, with an explicit finite-risk bound. In continuous time, a positive instantaneous cost yields a corresponding characterization and an interior recovery estimate for signed trading rates. With zero instantaneous cost and a bounded nonconstant completely monotone kernel, finite initial slope gives endpoint block trades and infinite initial slope gives an absolutely continuous schedule.

The paper also constructs discrete and continuous counterexamples for every prescribed finite order of monotonicity. These answer a different question from finding the precise kernel class that guarantees *only* ordinary convexity. The latter classification remains open here.

## Reproduction

Python 3.8+ and its standard library suffice. From this directory run

```sh
python -B verify.py
python -B verify_mixtures.py
python -B verify_certificates.py
```

| Program | Checks |
|---|---|
| `verify.py` | Original Kuno benchmark, 400 original-model cases, 5,000 even differences, and 72 additional single-kernel weights. |
| `verify_mixtures.py` | Exact mass and stationarity, 288 reproducible mixture cases and 5,040 strict even differences. Includes log-convexity, Hankel matrices, inventory across risk levels, small counterexamples, strictly perturbed finite-order kernels, the two sign changes of the terminal increment, and a finite-risk certificate. |
| `verify_certificates.py` | Recovers every optimal trade from the geometric Green function at three horizons with two rational kernel rates. Verifies the continuous counterexample's integral identity and a strict upper bound for its Neumann-series remainder at orders 2, 4, 8, 16 and 32. |

The mixture grid uses horizons of 3, 4, 5, 8, 12 and 16 trades and 1, 2, 4 or 7 distinct exponential components. Draws are seeded; linear algebra and all sign comparisons use fractions. The continuous sign certificate integrates polynomials in fractions. All unrestricted statements in the paper are proved analytically.

For one original-model instance:

```sh
python verify.py --model transient --horizon 3 --parameter 1/2 --risk 1
```

Compile `main.tex` with pdfLaTeX twice. `continuum.tex` and `blocks.tex` must be in the same directory. References are embedded in the main source. The arXiv-format source archive puts the three Python files together under `anc/`.

This is an unsigned research draft. The three-trade benchmark was supplied by the project initiator. AI assistance contributed to the mathematics, code and writing. Authorship, final scientific responsibility and release decisions remain with the submitting authors.
