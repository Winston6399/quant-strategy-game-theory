import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar and finite-horizon accounting for the single-step volumetric update.
The matrix inequalities and their analytic link to these scalar bounds are
proved in the companion note. -/

namespace OneStepVB

theorem residual_invariant {e z b f : ℝ} (he : e ≤ 1/4) (hz : z ≤ 1/64)
    (hb : b ≤ e + (129/128)*z) (hf : f ≤ b/4) :
    b ≤ 1/2 ∧ f ≤ 1/4 := by
  constructor <;> linarith

theorem relative_step_contraction {ρ b D f : ℝ} (hb : 0 ≤ b)
    (hρ : ρ ≤ 1/100) (hD : 0 ≤ D) (hDb : D ≤ 9*b/8)
    (hf : f ≤ (1+ρ)*(b/8+D/25)) : f ≤ b/4 := by
  have h := mul_le_mul_of_nonneg_right (show 1+ρ ≤ 1+1/100 by linarith)
    (show 0 ≤ b/8+D/25 by positivity)
  linarith

theorem log_increment {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1/4096) :
    (4096/4097)*s ≤ Real.log (1+s) := by
  have hpos : 0 < 1+s := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h₁
  have h₂ : (4096/4097)*s ≤ s/(1+s) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  have heq : s/(1+s) = 1-(1+s)⁻¹ := by field_simp; ring
  linarith

/-- The next residual can be paid for by this round's leverage and
the preceding residual. -/
theorem pay_residual {e z b f : ℝ} (hf : 0 ≤ f) (hb : b ≤ e+(129/128)*z)
    (hstep : f ≤ b/4) : 3*f^2 ≤ e^2+z^2 := by
  have hsq := mul_self_le_mul_self (by linarith : 0 ≤ 4*f)
    (by linarith : 4*f ≤ e+(129/128)*z)
  nlinarith [sq_nonneg (e-(129/128)*z), sq_nonneg e, sq_nonneg z]

theorem round_budget {e z b f gain : ℝ} (hb₀ : 0 ≤ b) (hf : 0 ≤ f)
    (hb : b ≤ e+(129/128)*z) (hstep : f ≤ b/4) (hz : z^2 ≤ 1/4096)
    (hg : gain ≤ b^2-8*Real.log (1+z^2)) :
    gain+3*f^2+4*z^2 ≤ 3*e^2 := by
  have hlog := log_increment (sq_nonneg z) hz
  have hpay := pay_residual hf hb hstep
  have hsq := mul_self_le_mul_self hb₀ hb
  nlinarith [sq_nonneg (e-(129/128)*z), sq_nonneg z]

/-- Telescoping with the actual extra loss and the post-update residual. -/
theorem horizon_bound (charge energy err : Nat → ℝ) (T : Nat)
    (start : err 0 = 0)
    (rounds : ∀ i < T, charge i + 3*(err (i+1))^2 + 4*energy i ≤ 3*(err i)^2) :
    (∑ i ∈ Finset.range T, charge i) + 4*(∑ i ∈ Finset.range T, energy i) ≤ 0 := by
  have h (n : Nat) (hn : n ≤ T) :
      (∑ i ∈ Finset.range n, charge i) + 4*(∑ i ∈ Finset.range n, energy i) +
          3*(err n)^2 ≤ 0 := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hprev := ih (Nat.le_of_succ_le hn)
      have hround := rounds n (Nat.lt_of_succ_le hn)
      linarith
  nlinarith [h T (by rfl), sq_nonneg (err T)]

#print axioms residual_invariant
#print axioms relative_step_contraction
#print axioms log_increment
#print axioms pay_residual
#print axioms round_budget
#print axioms horizon_bound

end OneStepVB
