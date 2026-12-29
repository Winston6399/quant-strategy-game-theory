import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SaddleRates

/-- A rank-one volume increment pays at least four times the old leverage. -/
theorem trade_credit (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 1) :
    4*s ≤ 16*Real.log (1+s/2) := by
  have h : 0 < 1+s/2 := by linarith
  have hz := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hz
  have recover : (1+s/2) * (1+s/2)⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  have one : s/4 ≤ 1-(1+s/2)⁻¹ := by
    apply (mul_le_mul_iff_left₀ h).mp
    nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  linarith

/-- Young's inequality with the actual constants of the saddle movement. -/
theorem motion (r e : ℝ) :
    ((1+64/169)*r+e)^2 ≤ 3*r^2+3*e^2 := by
  nlinarith [sq_nonneg ((1+64/169)*r-2*e), sq_nonneg r]

/-- Taking the dual supremum still leaves only a logarithmic comparator fee. -/
theorem terminal_fee (u c : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    c*Real.log (1+u) - u ≤ c*Real.log (1+c) := by
  have a : 0 < 1+u := by linarith
  have b : 0 < 1+c := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos a b)
  rw [Real.log_div a.ne' b.ne'] at ht
  have scaled := mul_le_mul_of_nonneg_left ht hc
  have bound : c*((1+u)/(1+c)-1) ≤ u := by
    apply (mul_le_mul_iff_left₀ b).mp
    field_simp
    nlinarith [sq_nonneg c]
  linarith

#print axioms trade_credit
#print axioms motion
#print axioms terminal_fee
end SaddleRates
