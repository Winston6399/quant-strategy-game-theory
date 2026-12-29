import SaddleCredit

namespace SaddleTolerance
open scoped BigOperators

/-- At the whitened trade the compressed determinant is exactly one minus
the squared length of the discarded row of the mixed matrix. -/
theorem hyperplane_det {m n k : ℕ} (R : SaddleCredit.Mat n)
    (C : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin k) ℝ)
    (N : Matrix (Fin m) (Fin 1) ℝ) (full : R+C.transpose*C = 1)
    (split : Q*Q.transpose + N*N.transpose = 1) :
    (R+(Q.transpose*C).transpose*(Q.transpose*C)).det =
      1-∑ i, ((N.transpose*C) 0 i)^2 := by
  have term {j : ℕ} (B : Matrix (Fin m) (Fin j) ℝ) :
      (B.transpose*C).transpose*(B.transpose*C) =
        C.transpose*(B*B.transpose)*C := by
    simp [Matrix.transpose_mul,Matrix.mul_assoc]
  have add : R+(Q.transpose*C).transpose*(Q.transpose*C) +
      (N.transpose*C).transpose*(N.transpose*C) = 1 := by
    rw [add_assoc,term Q,term N,← Matrix.add_mul,← Matrix.mul_add,split,Matrix.mul_one,full]
  rw [eq_sub_of_add_eq add, Matrix.det_one_sub_mul_comm,Matrix.det_fin_one]
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.mul_apply,Matrix.transpose_apply,← sq]

/-- Cost of discarding one approximately null direction of a whitened metric. -/
theorem volume_loss (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1/2) :
    -Real.log (1-u)/2 ≤ u := by
  have hn : 0 < 1-u := by linarith
  have tangent := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
  rw [Real.log_inv] at tangent
  have bound : (1-u)⁻¹-1 ≤ 2*u := by
    apply (mul_le_mul_iff_of_pos_right hn).mp
    rw [sub_mul,inv_mul_cancel₀ hn.ne',one_mul]
    nlinarith [mul_nonneg lo (show 0 ≤ 1-2*u by linarith)]
  linarith

/-- Both the lifted and pure-dual normalizations satisfy this scalar bound. -/
theorem drop_gradient (e a b r : ℝ) (he : 0 ≤ e) (small : e ≤ 1/4)
    (ha : a ≤ r/13) (hb : b ≤ r/13) (hr : 0 ≤ r) :
    (2*e*(a+b)+e^2*(3*a+2*b))/(2*(1-e^2)) ≤ e*r := by
  have eqb : e^2 ≤ e/4 := by nlinarith [mul_nonneg he (sub_nonneg.mpr small)]
  have den : 0 < 2*(1-e^2) := by linarith
  apply (div_le_iff₀ den).mpr
  have one := mul_le_mul_of_nonneg_left (show a+b ≤ 2*r/13 by linarith) he
  have two := mul_le_mul_of_nonneg_left (show 3*a+2*b ≤ 5*r/13 by linarith) (sq_nonneg e)
  have er := mul_nonneg he hr
  have e3 : e^3 ≤ e/16 := by nlinarith [mul_le_mul_of_nonneg_right eqb he]
  nlinarith [mul_le_mul_of_nonneg_right eqb hr,mul_le_mul_of_nonneg_right e3 hr]

/-- End-of-round accounting with the square loss of anchor credit caused by
the approximate hyperplane and the enlarged linear movement constant. -/
theorem paid (eps eta s old loss anchor next : ℝ) (small : eps ≤ 1/256)
    (en : 0 ≤ eta) (budget : eta ≤ eps/1000) (sn : 0 ≤ s)
    (anchorGap : old+loss ≤ anchor+eps^2-4*s+32*eta^2)
    (moveGap : anchor-2*eps-(3*s+12*eps^2) ≤ next) :
    loss+old-next ≤ 3*eps := by
  have ep : 0 ≤ eps := by linarith
  have le : eta ≤ eps := by linarith
  nlinarith [mul_nonneg ep (show 0 ≤ 1/256-eps by linarith),
    mul_nonneg (sub_nonneg.mpr le) (add_nonneg ep en)]

end SaddleTolerance
