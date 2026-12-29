import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! Scalar bookkeeping for proportional evidence withdrawal. -/
namespace FractionalDeletion

/-- Scaling a log evidence by (h−1)/h subtracts exactly its log mean. -/
theorem withdraw_identity {h : ℝ} (hp : 0 < h) (logEvidence : ℝ) :
    logEvidence - (h-1)/h*logEvidence = logEvidence/h := by
  field_simp [ne_of_gt hp]
  <;> ring

theorem exponent_budget {w h : ℝ} (hw : 0 ≤ w) (hh : 1 ≤ h) :
    0 ≤ ((h-1)/h)*w ∧ ((h-1)/h)*w ≤ w := by
  have hp : 0 < h := by linarith
  have hlo : 0 ≤ (h-1)/h := div_nonneg (by linarith) hp.le
  have hhi : (h-1)/h ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨mul_nonneg hlo hw, by simpa using mul_le_mul_of_nonneg_right hhi hw⟩

/-- In log coordinates the removed geometric-mean factor inherits a
coordinate lower bound that is shared by all its component rows. -/
theorem weighted_floor (xs : List (ℝ × ℝ)) (floor : ℝ)
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ floor ≤ a.2) :
    (xs.map Prod.fst).sum*floor ≤ (xs.map (fun a => a.1*a.2)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hh.2 hh.1) ht

theorem normalized_geometric_floor (xs : List (ℝ × ℝ)) (floor : ℝ)
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ floor ≤ a.2)
    (hw : (xs.map Prod.fst).sum = 1) :
    floor ≤ (xs.map (fun a => a.1*a.2)).sum := by
  simpa [hw] using weighted_floor xs floor h

#print axioms withdraw_identity
#print axioms normalized_geometric_floor
end FractionalDeletion
