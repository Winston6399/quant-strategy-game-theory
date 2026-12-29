import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Filter Topology

namespace SaddleProjection

/-- Exact compression of the inverse-metric Gram matrix at a retained tangent. -/
theorem retained_metric {m n k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin m) (Fin n) ℝ) (J : Matrix (Fin m) (Fin k) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (Ai : Matrix (Fin m) (Fin m) ℝ)
    (Ri : Matrix (Fin n) (Fin n) ℝ) (ha : A*Ai = 1)
    (hr : Ri*(Q.transpose*A*Q) = 1) (keep : Ai*J = Q*W) :
    (Q.transpose*J).transpose * (Ri*(Q.transpose*J)) =
      J.transpose*(Ai*J) := by
  have hJ : A*(Q*W) = J := by
    rw [← keep, ← Matrix.mul_assoc, ha, Matrix.one_mul]
  have red : Q.transpose*J = (Q.transpose*A*Q)*W := by
    calc
      Q.transpose*J = Q.transpose*(A*(Q*W)) := congrArg (fun z => Q.transpose*z) hJ.symm
      _ = _ := by simp only [Matrix.mul_assoc]
  have sol : Ri*(Q.transpose*J) = W := by
    rw [red, ← Matrix.mul_assoc, hr, Matrix.one_mul]
  rw [sol, keep, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- A differentiable Gram residual with a local contact point has zero scalar slope.
Lean's totalized derivative makes the implication valid even without differentiability. -/
theorem touching_derivative (f : ℝ → ℝ) (hf : f 0 = 0)
    (hn : ∀ᶠ t in nhds (0 : ℝ), 0 ≤ f t) : deriv f 0 = 0 := by
  apply IsLocalMin.deriv_eq_zero
  change ∀ᶠ t in nhds (0 : ℝ), f 0 ≤ f t
  simpa only [hf] using hn

/-- Exact matrix Pythagorean identity for an arbitrary inverse-metric projection residual. -/
theorem residual_gram {m n k : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin k) ℝ)
    (E : Matrix (Fin m) (Fin k) ℝ) (hs : A.transpose = A)
    (normal : Q.transpose*(A*E) = 0) :
    (Q*W+E).transpose * (A*(Q*W+E)) =
      (Q*W).transpose*(A*(Q*W)) + E.transpose*(A*E) := by
  have cross : (Q*W).transpose*(A*E) = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, normal, Matrix.mul_zero]
  have rev := congrArg Matrix.transpose cross
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero, hs,
    Matrix.mul_assoc] at rev
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, cross,
    rev, add_zero, zero_add]

/-- Bessel's inequality for every column of a rectangular test matrix.
This supplies the Gram-factor contraction used in the volume calculation. -/
theorem column_contraction {m n k : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (hq : Q.transpose*Q = 1) (j : Fin k) :
    ∑ i, ((Q.transpose*B) i j)^2 ≤ ∑ i, (B i j)^2 := by
  let W := Q.transpose*B
  let E := B-Q*W
  have normal : Q.transpose*((1 : Matrix (Fin m) (Fin m) ℝ)*E) = 0 := by
    simp only [E, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hq, W, Matrix.one_mul,
      sub_self]
  have hp := residual_gram (1 : Matrix (Fin m) (Fin m) ℝ) Q W E
    Matrix.transpose_one normal
  have recov : Q*W+E = B := by dsimp [E]; abel
  rw [recov, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Q.transpose Q, hq, Matrix.one_mul] at hp
  have hd := congrArg (fun G : Matrix (Fin k) (Fin k) ℝ => G j j) hp
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq] at hd
  have hpE : 0 ≤ ∑ i, (E i j)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  change ∑ i, (W i j)^2 ≤ _
  linarith

#print axioms retained_metric
#print axioms touching_derivative
#print axioms residual_gram
#print axioms column_contraction
end SaddleProjection
