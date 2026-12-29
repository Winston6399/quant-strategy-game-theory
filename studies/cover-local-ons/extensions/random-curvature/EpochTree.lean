import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EpochTree

/-- Each node records its retention probability and actual regret
increment against a fixed comparator. -/
inductive Tree where
  | stop : Tree
  | trade (q gain : ℝ) (miss hit : Tree) : Tree

noncomputable def expectedRegret : Tree → ℝ
  | .stop => 0
  | .trade q gain l r =>
    gain + (1-q) * expectedRegret l + q * expectedRegret r

/-- The branch potentials include the counter adjustment for resets. -/
inductive Certificate (B δ : ℝ) : ℕ → ℝ → Tree → Prop where
  | stop {v : ℝ} (endBound : v ≤ B) : Certificate B δ 0 v .stop
  | step {n : ℕ} {v vl vr q gain : ℝ} {l r : Tree}
    (prob₀ : 0 ≤ q) (prob₁ : q ≤ 1)
    (drift : gain + v - ((1-q)*vl + q*vr) ≤ δ)
    (miss : Certificate B δ n vl l) (hit : Certificate B δ n vr r) :
    Certificate B δ (n+1) v (.trade q gain l r)

theorem telescope {B δ v : ℝ} {n : ℕ} {tree : Tree}
    (cert : Certificate B δ n v tree) :
    expectedRegret tree + v ≤ B + (n:ℝ)*δ := by
  induction cert with
  | stop h => simpa [expectedRegret] using h
  | @step n v vl vr q gain l r h₀ h₁ drift _ _ il ir =>
    have ml := mul_le_mul_of_nonneg_left il (sub_nonneg.mpr h₁)
    have mr := mul_le_mul_of_nonneg_left ir h₀
    simp only [expectedRegret, Nat.cast_add, Nat.cast_one]
    linarith

#print axioms telescope
end EpochTree
