import SaddleProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SaddleFrame
open scoped BigOperators

/-- Energies of all the compressed positive effects together. The column
labels describe disjoint coordinate projections in a common dilation. -/
theorem effects_energy {l m d : ℕ} (O : Matrix (Fin l) (Fin m) ℝ)
    (hO : O.transpose*O = 1) (label : Fin l → Fin d)
    (v : Matrix (Fin m) (Fin 1) ℝ) :
    let w := O*v
    let H : Matrix (Fin l) (Fin d) ℝ :=
      Matrix.of (fun a i => if label a=i then w a 0 else 0)
    ∑ i, ∑ k, ((O.transpose*H) k i)^2 ≤ ∑ k, (v k 0)^2 := by
  intro w H
  have isom : w.transpose*w = v.transpose*v := by
    dsimp [w]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O.transpose O,
      hO, Matrix.one_mul]
  have ident := congrArg (fun S : Matrix (Fin 1) (Fin 1) ℝ => S 0 0) isom
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] at ident
  calc
    _ ≤ ∑ i, ∑ a, (H a i)^2 := Finset.sum_le_sum fun i _ =>
      SaddleProjection.column_contraction O H hO i
    _ = ∑ a, (w a 0)^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (label a)]
      · simp [H]
      · intro i _ hi
        simp [H, Ne.symm hi]
      · simp
    _ = _ := ident

/-- The right multiplication of the matrix of effect columns by the
normalized Gram factor costs no dimension factor. -/
theorem right_energy {m d n : ℕ} (Q : Matrix (Fin d) (Fin n) ℝ)
    (hQ : Q.transpose*Q = 1) (U : Matrix (Fin m) (Fin d) ℝ) :
    ∑ k, ∑ j, ((U*Q) k j)^2 ≤ ∑ i, ∑ k, (U k i)^2 := by
  rw [Finset.sum_comm (f := fun i k => (U k i)^2)]
  exact Finset.sum_le_sum fun k _ => by
    have hc := SaddleProjection.column_contraction Q U.transpose hQ k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm (Q _ _)] using hc

/-- Two isometry identities suffice for the normalized frame bound. Both
contractions used in the earlier frame_bound are now proved, not assumed. -/
theorem normalized_frame {l m d n : ℕ} (O : Matrix (Fin l) (Fin m) ℝ)
    (hO : O.transpose*O = 1) (label : Fin l → Fin d)
    (v : Matrix (Fin m) (Fin 1) ℝ) (Q : Matrix (Fin d) (Fin n) ℝ)
    (hQ : Q.transpose*Q = 1) (γ : ℝ) :
    let H : Matrix (Fin l) (Fin d) ℝ :=
      Matrix.of (fun a i => if label a=i then (O*v) a 0 else 0)
    let Z := (O.transpose*H)*Q
    ∑ k, ∑ j, (γ*Z k j)^2 ≤ γ^2 * ∑ k, (v k 0)^2 := by
  intro H Z
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((right_energy Q hQ (O.transpose*H)).trans (effects_energy O hO label v))
    (sq_nonneg _)

#print axioms normalized_frame
end SaddleFrame
