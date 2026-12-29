import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace QuantileQuadrature

/-- Pointwise gain-ratio inequality used to obtain the nonnegative
    supermartingale for the normalized allocation. -/
theorem normalized_gain_bound (s z : ℝ) (hz : 1 / 2 ≤ z) :
    s / z ≤ 1 + s - z + (s - 1)^2 + 3*(z - 1)^2 := by
  have hpos : 0 < z := by linarith
  apply (div_le_iff₀ hpos).2
  have hsq : 0 ≤ (s - 1)^2 + 3*(z - 1)^2 := by positivity
  have hmul := mul_nonneg (sub_nonneg.mpr hz) hsq
  nlinarith [sq_nonneg (s + z - 2)]

/-- Relative envelope width implies a deterministic lower gain floor. -/
theorem estimator_floor (m a w q : ℝ) (encl : m ≤ a + w)
    (small : w ≤ m / 2) (estimate : a ≤ q) : m / 2 ≤ q := by
  linarith

/-- Mesh-length bound on the quadratic portion, including its first
    interior cell. -/
theorem quadratic_mesh (j : ℝ) (h : 2 ≤ j) :
    (2*j+1)^2 ≤ 25*(j-1)^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 21*j-12 by linarith)
  nlinarith

#print axioms normalized_gain_bound
#print axioms estimator_floor
#print axioms quadratic_mesh
end QuantileQuadrature
