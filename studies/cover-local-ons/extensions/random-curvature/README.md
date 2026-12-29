# Random curvature retention for online portfolios

The current title is *Fast Online Portfolios with Optimal Log-Wealth Regret at Prescribed Confidence*. For any prescribed failure probability, the amplified algorithm has optimal-order regret to the realized hindsight portfolio on one event covering all prefixes, including against nonanticipating adaptive markets. Confidence is charged in computation through replication. The single-copy result below is the base theorem.

Shifan Zhang. Research preprint. OpenAI Codex assisted with the mathematics, source checks, code and manuscript.

For every fixed market the one-step method has O(d log(1+T)) expected log-wealth regret and, for d≤T, O(d³ log(1+T)) worst-round real operations and O(d² log(1+T)) real registers on every coin path. A rational implementation has polynomial worst-round bit cost in the dimension, log horizon and input bit length (uniform bound on input sizes). The anytime version accepts prices without a horizon bound.

## Reproduce

Run `python insured.py` and `python insured_rational.py` for the literal switch-account checks. `AnytimeInsured(dimension, confidence_bits)` in insured_rational.py trades at failure probability at most 2 to the power minus confidence_bits with no horizon input. Read `weights()` before passing a return row to `observe(row)`. The default consumes OS random draws. A seed gives deterministic regression replay; an explicitly reduced diagnostic replication count is outside the theorem. Conservative theorem-sized counts can be large. INSURANCE.md proves the stopping argument, DYADIC-BOOST.md constructs the self-contained bank, and INSURED-BITS.md specifies finite-precision bookkeeping. Check the additional finite probability lemmas with `lake env lean /absolute/path/to/Insurance.lean` in the matching mathlib checkout.

Run `python fast.py` for the binary64 replay and forced-retention restart test. Run `python rational.py` for the rational replay, comparison against common-coin binary64 trades, and anytime-stage transitions. To trade, construct `AnytimePortfolio(dimension, seed)` from rational.py, call `weights()` before seeing a row, then pass the observed row to `observe(row)`. Supply integers or fractions for rational input. The seeded standard-library generator is for reproducible runs. The mathematical model assumes independent fair bits.

single-step.tex proves the one-update bound. BITS.md records the polynomial-bit argument. Run `lake env lean /absolute/path/to/SingleStep.lean` in the same mathlib environment as the other checks for the two additional constant and drift lemmas.

Compile main.tex twice using pdflatex. Run `python check.py` with standard-library Python 3. It exhausts two 256-path binary trees, using a small restart cap in the second experiment, and checks multivariate update formulas. This program exercises the proof components and does not implement the theoretical cold-start ellipsoid runtime test.

In a mathlib v4.24.0 checkout run `lake env lean /absolute/path/to/RandomCurvature.lean` and `lake env lean /absolute/path/to/EpochTree.lean`. The first file covers scalar conditional expectation, second moments, volume gain and restart accounting. The second encodes induction over a finite binary tree given local drift and terminal inequalities. The matrix analysis, construction of the certificate from the actual trading algorithm, continuous optimization and confidence bound have paper proofs.

## Research record

PROOF.md gives the expectation theorem. FIRST-AUDIT.md records an internal proof audit of the initial probability rule. The final rule rounds the leverage upward on a positive dyadic grid and uses at most twice the horizon as an importance weight. CONFIDENCE.md proves the uniform confidence bound with its explicit remainder. NO-HIT.md gives a fixed two-asset example separating the expectation theorem from an all-realizations assertion for exact leaders.
