# Local history compression for online portfolio selection

## Arbitrary nonzero nonnegative returns

[General-stream paper](unrestricted.pdf) · [LaTeX](unrestricted.tex) · [arXiv source archive](unrestricted-arxiv.tar.gz) · [Lean verification](formal/README.md)

For every fixed `0 < δ < 1`, the paper gives a deterministic algorithm with `O(d log(1+T))` regret and worst-round arithmetic cost `C(δ) d^O(1+1/δ) T^δ polylog(2+d+T)`. It allows full history storage. A single parameter choice yields `exp(O(sqrt(log(1+d) log(1+T)))) polylog(2+T)` for `2 ≤ d ≤ T`. A restart construction extends both guarantees to unknown horizons. A fixed polynomial in `d` and `log(1+T)` on unrestricted streams remains open.

The new manuscript gives the movement inequality, local leverage and positive moment reduction, nested scheduling proof, and a lower bound on the size required by exact local moments. The Lean project checks the latter bound in asset coordinates and several steps of the upper bound. Its README maps theorem names to assumptions.

`hierarchy.py` implements a floating-point numerical prototype with synchronous preparation and delayed availability. `benchmark_block.py` and `benchmark_query_hardness.py` exercise the movement inequality and the arbitrary-query reduction. The worst-round timing guarantee refers to the interruptible real-arithmetic algorithm in the paper.

```sh
pdflatex -halt-on-error unrestricted.tex
pdflatex -halt-on-error unrestricted.tex
cd formal
lake build
lake env lean Audit.lean
```

## Companion paper on sparse and low-rank streams

This repository accompanies an English mathematical research draft. An online investor chooses a portfolio before observing the next vector of nonnegative returns. The comparator is the best constant rebalanced portfolio over the entire sequence, including portfolios on the boundary of the simplex.

[Read the paper](portfolio-compression.pdf) · [LaTeX source](main.tex)

## Results

The same deterministic update has **O(d log(1+T)) regret on every sequence**. Its worst-case cost per round and working memory are polynomial in the number of assets and the logarithm of the horizon under either of two assumptions.

| Return structure | What may change adversarially |
| --- | --- |
| At most a fixed number of positive entries per round | The assets with positive returns, their magnitudes, and their order |
| The whole return matrix has bounded rank | All assets can have positive returns. The return subspace can be unknown to the investor |

The polynomial degrees depend on the sparsity or rank bound. The learner needs neither bound. The proof compares every actual prediction with the exact volumetric FTRL prediction on the same history. For `2 ≤ d ≤ T`, the regret bound is `30(d−1) log(T+16d) + 1` using natural logarithms. Arithmetic, comparisons, square roots and logarithms count as unit-cost operations.

The unrestricted worst-round time bound remains open. The paper proves a separate limitation of uniform history compression. For a family with `d = 2m` and `T = binomial(2m,m)`, a deterministic synopsis answering all cumulative log-loss queries to additive accuracy 0.02 requires at least T bits for sufficiently large m. This bound allows the loss to be specified up to an affine term. It concerns the ability to answer arbitrary queries. Regret only scores the portfolios actually played.

## Reproduce

Tested with Python 3.12.14 and NumPy 2.3.5. In a Python environment, run the following commands from this directory.

```sh
python -m pip install -r requirements.txt
python -B -m unittest discover -v
python -B benchmark_compression.py
python -B benchmark_charts.py
```

The two benchmark scripts use the Python standard library. The test suite also exercises the NumPy solvers. Build the paper with two passes so the equation, theorem and bibliography references resolve.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

## Make a prediction

```python
from pair_vb import StreamingVBPortfolio

market = [(4, 1, 0), (0, 3, 1), (1, 0, 1), (2, 2, 3)]
learner = StreamingVBPortfolio(d=3, horizon=len(market), solver="ellipsoid")
for returns in market:
    weights = learner.predict()  # available before this round's returns
    log_gain = learner.update(returns)
    print(weights, log_gain)
```

Use `learner.diagnostics` immediately after `predict()` to inspect the current portfolio's compressed-objective gap, target, iteration count and stopping reason. For the uniform branch the report is `None`. The default solver is a warm-started quasi-Newton method for experiments. The ellipsoid option follows the proof's central cuts and iteration budget. Both optimizers use binary64. Rounding can affect the gap and stopping decision. Exact rational arithmetic is used to select and reweight representatives. A user-supplied low degree or relaxed target changes the approximation guarantee.

## What the experiments check

In the pair experiment, the theoretical degree is 46. Of 128 different rational return vectors in a single bin, 47 are retained. All 47 polynomial moments agree exactly. At 19 test portfolios, the largest observed absolute differences from a full scan were about 7.11 × 10⁻¹⁵ in cumulative log loss and 1.14 × 10⁻¹³ in a Hessian entry. The manuscript proves a uniform error bound separately. The dense lower-bound experiment evaluates the finite-difference margin by grouping rows by intersection size, so even its 137,846,528,820-row example requires only 20 off-diagonal groups.

| File | Role |
| --- | --- |
| [moment_sketch.py](moment_sketch.py) | General streaming reduction using local affine coordinates and exact rational moments |
| [pair_sketch.py](pair_sketch.py) | Specialized positive reduction for rows with at most two positive entries |
| [pair_vb.py](pair_vb.py) | General and pair portfolio learners, potential evaluation and both numerical solvers |
| [portfolio.py](portfolio.py) | Dyadic local online Newton algorithm for fixed asset count, as in the appendix |
| [benchmark_compression.py](benchmark_compression.py) | Exact moment check, floating-point error and dense-instance separation |
| [benchmark_charts.py](benchmark_charts.py) | Fixed-dimensional algorithm against a numerical hindsight optimum |

The code and sources are a research release candidate. The manuscript leaves authorship blank for the submitting authors. The source archive contains the two TeX files and uses an embedded bibliography. The results are proposed with proofs and reproducible checks. Priority and peer review remain open.

For two positive return factors per round with changing asset pairs, the bound specializes to O(d²J²) representative rows and O(d⁶J³) worst-round operations using a cold-start ellipsoid, where J = 1 + log(T+d). Measured wall-clock improvement over a full-history VB-FTRL implementation has not been established.

OpenAI Codex assisted with the mathematical construction, proofs, literature search, manuscript, implementation and tests. The paper includes this disclosure.

## Primary references

- Cover, *Universal Portfolios*. [Mathematical Finance, 1991](https://doi.org/10.1111/j.1467-9965.1991.tb00002.x)
- Jézéquel, Ostrovskii and Gaillard, *Efficient and Near-Optimal Online Portfolio Selection*. [Mathematics of Operations Research](https://doi.org/10.1287/moor.2023.0175)
- Van Erven, Van der Hoeven, Kotłowski and Koolen, *Open Problem: Fast and Optimal Online Portfolio Selection*. [COLT 2020](https://proceedings.mlr.press/v125/van-erven20a.html)
- Zimmert, Agarwal and Kale, *Pushing the Efficiency-Regret Pareto Frontier for Online Learning of Portfolios and Quantum States*. [COLT 2022](https://proceedings.mlr.press/v178/zimmert22a.html)
