# Reproducing the plane-oracle checks

Build the article with two runs of `pdflatex -halt-on-error main.tex`. In the arXiv archive the following programs are in `anc/`. The Python checks use only the standard library (tested on Windows).

- `python check_oracle.py` checks exact plane membership and endpoint reconstruction with rational input, then compares the four-table value oracle with the direct tangent-space VB objective on 192 queries.
- `python replay.py` runs two three-asset learners, one using each objective, at 64 successive prefixes. It independently bounds optimization error from the analytic gradient of the true historical objective. This replay uses binary64 and a numerical Newton solver. Neither its timing nor its tolerances realize the paper's real-arithmetic ellipsoid proof.
- `python plane_certificate.py 10_Industry_Portfolios_CSV.zip` reproduces the exact plane-count check and the separate floating-point single-plane fit. Download the original [monthly French industry archive](https://mba.tuck.dartmouth.edu/pages/faculty/ken.french/ftp/10_Industry_Portfolios_CSV.zip) separately. The analyzed vintage has SHA-256 `cee051709825e60cc38f2aff01c2dec52265aa7ea4a1fefa023a2c8114a5166e`. The reported date window is July 1946 through December 2025. The source archive is not redistributed.
- `python noisy_planes.py 10_Industry_Portfolios_CSV.zip` evaluates the ten-anchor predictor's worst-portfolio proxy charges for five given tolerances. It does not execute the full online optimization.
- With Lean and mathlib v4.24.0, run `lake env lean /absolute/path/to/PlaneOracle.lean` from a matching mathlib checkout. The declarations cover the scalar gain factor, entries of the Hessian, the positivity floor, a scalar optimization-error implication, and the coordinate error for two noisy anchors. The full algorithm, stochastic transfer and lower bound currently have paper proofs.

In the development workspace `plane_certificate.py` and `industry_data.py` reside in `../laminar/experiments/`. They are colocated with the other checks in the submission archive.
