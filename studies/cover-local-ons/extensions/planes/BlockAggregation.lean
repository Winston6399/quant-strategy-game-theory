import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace BlockAggregation

open scoped BigOperators

private theorem sum_over {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    (∑ i, x i / a) = (∑ i, x i) / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The finite logarithmic AM-GM inequality, in a form suitable for one block. -/
theorem block_log_bound {b : ℕ} (x : Fin b → ℝ) (m : ℝ)
    (hx : ∀ k, 0 < x k) (hm : 0 < m) (hs : ∑ k, x k = (b : ℝ) * m) :
    ∑ k, Real.log (x k) ≤ (b : ℝ) * Real.log m := by
  have ht (k : Fin b) : Real.log (x k) - Real.log m ≤ x k / m - 1 := by
    rw [← Real.log_div (hx k).ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hx k) hm)
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun k _ => ht k)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sum_over, hs,
    mul_div_cancel_right₀ _ hm.ne'] at hall
  linarith

def gain {d : ℕ} (u r : Fin d → ℝ) : ℝ := ∑ i, u i * r i

/-- The synthetic return has the comparator's average relative gain. -/
theorem synthetic_gain {d b : ℕ} (u w : Fin d → ℝ) (r : Fin b → Fin d → ℝ) :
    gain u (fun i => (∑ k, r k i / gain w (r k)) / (b : ℝ)) =
      (∑ k, gain u (r k) / gain w (r k)) / (b : ℝ) := by
  simp only [gain, mul_div_assoc', Finset.mul_sum, sum_over]
  congr 1
  rw [Finset.sum_comm]
  simp only [sum_over]

/-- In the played numeraire, the synthetic row has unit gain at the play. -/
theorem played_gain {d b : ℕ} (hb : (b : ℝ) ≠ 0)
    (w : Fin d → ℝ) (r : Fin b → Fin d → ℝ) (hw : ∀ k, gain w (r k) ≠ 0) :
    gain w (fun i => (∑ k, r k i / gain w (r k)) / (b : ℝ)) = 1 := by
  rw [synthetic_gain]
  simp [hw, hb]

#print axioms block_log_bound
#print axioms synthetic_gain
#print axioms played_gain

end BlockAggregation
