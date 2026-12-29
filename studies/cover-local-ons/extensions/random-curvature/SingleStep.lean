import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SingleStep

/-- Curvature bounds relative to the step metric on its entire segment. -/
theorem metric_window (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1/256) :
    (1-1/32)*(1+r)^2 ≤ 1 ∧
    1+3*16/16384 ≤ (1+1/32)*(1-r)^2 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 2+r+1/256 by linarith)]
  · nlinarith [sq_nonneg r]

/-- Conditional stability accounting, with second moments already taken. -/
theorem bank (e2 b2 v2 next2 miss credit s : ℝ)
    (he : 0 ≤ e2) (hs : 0 ≤ s)
    (increment : v2 ≤ 17*s/8) (combined : b2 ≤ 3*e2+3*v2/2)
    (step : next2 ≤ b2/256) (objective : miss ≤ b2-credit)
    (volume : 4*s ≤ credit) :
    miss + 4*next2 ≤ 4*e2-3*s/4 := by
  linarith

#print axioms metric_window
#print axioms bank
end SingleStep
