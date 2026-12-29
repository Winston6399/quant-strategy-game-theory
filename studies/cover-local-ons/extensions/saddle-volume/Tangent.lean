import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PortfolioTangent

/-- Global rational minorant for a normalized market gain x. -/
theorem rational_loss (x : ℝ) (hx : 0 < x) :
    (x-1)^2 / (2*(1+x)) ≤ x-1-Real.log x := by
  have hs := Real.sq_sqrt hx.le
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at hlog
  have hden : 0 < 2*(1+x) := by linarith
  calc
    (x-1)^2 / (2*(1+x)) ≤ (Real.sqrt x - 1)^2 := by
      apply (div_le_iff₀ hden).2
      nlinarith [sq_nonneg ((Real.sqrt x-1)^2),
        congrArg (fun a : ℝ => a*x) hs, congrArg (fun a : ℝ => a*Real.sqrt x) hs]
    _ ≤ x-1-Real.log x := by nlinarith

/-- Exact scalar saddle loss after leaving the new coordinate free. -/
theorem saddle_gap (z y : ℝ) (hz : -1 < z) :
    z^2/(2*(2+z)) - (y*z-(2+z)*y^2/2) =
    (2+z)/2*(y-z/(2+z))^2 := by
  have hn : 2+z ≠ 0 := by linarith
  field_simp
  ring

/-- The scalar determinant gain pays for the post-update leverage. -/
theorem determinant_credit (l : ℝ) (hl : 0 ≤ l) :
    l/(1+l/2) ≤ 2*Real.log (1+l/2) := by
  have h : 0 < 1+l/2 := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hh
  have he : l/(1+l/2) = 2*(1-(1+l/2)⁻¹) := by
    field_simp
    ring
  rw [he]
  linarith

/-- Deterministic accounting at a fixed sequence of trades, with signed travel. -/
theorem travel_sum (N : ℕ) (before after : ℕ → ℝ) :
    ∑ t ∈ Finset.range (N+1), (after t - before t) =
    after N-before 0 + ∑ t ∈ Finset.range N, (after t - before (t+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N+1), ih, Finset.sum_range_succ _ N]
    ring

#print axioms rational_loss
#print axioms saddle_gap
#print axioms determinant_credit
#print axioms travel_sum
end PortfolioTangent
