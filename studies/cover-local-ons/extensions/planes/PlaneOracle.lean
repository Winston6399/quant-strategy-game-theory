import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PlaneOracle

/-- Reduction of a two-ray gain to one scalar on the probability simplex. -/
theorem gain_factor (A B α β : ℝ) (hc : A+B ≠ 0) :
    (A+B)*(α*(A/(A+B))+β*(1-A/(A+B))) = α*A+β*B := by
  field_simp
  ring

/-- Entry-wise tangent Hessian identity underlying the three rational tables. -/
theorem hess_entry (α β e f ej fj c g : ℝ) (hc : c ≠ 0) (hg : g ≠ 0) :
    ((α*e+β*f)*(α*ej+β*fj))/(c*g)^2 =
      ((α^2/g^2)*e*ej + (α*β/g^2)*(e*fj+ej*f) + (β^2/g^2)*f*fj)/c^2 := by
  field_simp
  ring

/-- The lower bound prevents poles inside the interpolation interval. -/
theorem gain_floor (α β z b : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (ht : α+β=1) (hz : b ≤ z) (hy : b ≤ 1-z) :
    b ≤ α*z+β*(1-z) := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hz ha)
    (mul_le_mul_of_nonneg_left hy hb)
  calc
    b = (α+β)*b := by rw [ht,one_mul]
    _ = α*b+β*b := by ring
    _ ≤ _ := h

/-- Uniform pointwise perturbation of an objective with quadratic growth. -/
theorem query_transfer (trueGap valueGap err distance curvature : ℝ)
    (growth : curvature*distance^2 ≤ 2*trueGap)
    (approximation : trueGap ≤ valueGap + 2*err)
    (optim : valueGap ≤ err) : curvature*distance^2 ≤ 6*err := by linarith

/-- Error of interpolating or moderately extrapolating two noisy anchors.
    Applying this coordinatewise gives the six-epsilon sup-norm test. -/
theorem noisy_witness (s e0 e1 e2 ε : ℝ) (hs : |s| ≤ 2)
    (h0 : |e0| ≤ ε) (h1 : |e1| ≤ ε) (h2 : |e2| ≤ ε) :
    |e0-(1-s)*e1-s*e2| ≤ 6*ε := by
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) h0
  have hc : |1-s| ≤ 3 := by
    calc
      |1-s| ≤ |(1:ℝ)| + |s| := abs_sub _ _
      _ ≤ 3 := by rw [abs_one]; linarith
  have hb := mul_le_mul hc h1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
  have hd := mul_le_mul hs h2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  calc
    |e0-(1-s)*e1-s*e2| ≤ |e0-(1-s)*e1| + |s*e2| := abs_sub _ _
    _ ≤ (|e0| + |(1-s)*e1|) + |s*e2| :=
      add_le_add_right (abs_sub _ _) _
    _ ≤ 6*ε := by rw [abs_mul,abs_mul]; linarith

#print axioms gain_factor
#print axioms hess_entry
#print axioms gain_floor
#print axioms query_transfer
#print axioms noisy_witness
end PlaneOracle
