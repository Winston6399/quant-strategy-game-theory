import SaddlePositive

open scoped BigOperators Matrix
open SaddleHistory SaddleMetric
namespace SaddleLocalSlope
noncomputable section

/-- The energy spent by the change of the vertex-weighted metric, for one
scalar relative velocity per vertex. Completing the square requires only
positive vertex forms and their actual weighted sum. -/
theorem weighted_square {d n} (q : Fin d → Quad n) (w a : Vec d) (u k : Vec n)
    (pos : ∀ i x, 0 ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (sym : ∀ i, (q i).M.IsHermitian)
    (hw : ∀ i, 0 ≤ w i) :
    2*(u ⬝ᵥ (metricM q (fun i => w i*a i) *ᵥ k)) -
      (u ⬝ᵥ (metricM q w *ᵥ u)) ≤ ∑ i,w i*(a i)^2*(k ⬝ᵥ ((q i).M *ᵥ k)) := by
  have eq (i) : k ⬝ᵥ ((q i).M *ᵥ u) = u ⬝ᵥ ((q i).M *ᵥ k) := by
    have e : (q i).M.transpose = (q i).M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (sym i).eq
    conv_lhs => rw [← e,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct_comm]
  have terms (i) : 2*(w i*a i*(u ⬝ᵥ ((q i).M *ᵥ k))) -
      w i*(u ⬝ᵥ ((q i).M *ᵥ u)) ≤ w i*(a i)^2*(k ⬝ᵥ ((q i).M *ᵥ k)) := by
    have h := mul_nonneg (hw i) (pos i (u-(a i) • k))
    simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,eq] at h
    linarith
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => terms i)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at total
  simpa only [metricM, Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,
    dotProduct_smul,smul_eq_mul] using total

def velocity {d n} (q : Fin d → Quad n) (w a : Vec d) (k : Vec n) : Vec n :=
  (metricM q w)⁻¹ *ᵥ (metricM q (fun i => w i*a i) *ᵥ k)

/-- Frame estimate for a family of directions, in the physical coordinates
of the stored metric. The row-energy cap is the simplex barrier leverage
bound. No dilation of the vertex matrices is supplied as input. -/
theorem frame {d n m} (q : Fin d → Quad n) (w : Vec d) (a : Fin m → Vec d) (k : Vec n)
    (cap : ℝ) (hw : ∀ i, 0 ≤ w i) (sym : ∀ i, (q i).M.IsHermitian)
    (pos : ∀ i x, 0 ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (inv : IsUnit (metricM q w).det)
    (rows : ∀ i, ∑ j,(a j i)^2 ≤ cap) :
    (∑ j, velocity q w (a j) k ⬝ᵥ (metricM q w *ᵥ velocity q w (a j) k)) ≤
      cap*(k ⬝ᵥ (metricM q w *ᵥ k)) := by
  let M := metricM q w
  let u := fun j => velocity q w (a j) k
  have point (j) : u j ⬝ᵥ (M *ᵥ u j) ≤ ∑ i,w i*(a j i)^2*(k ⬝ᵥ ((q i).M *ᵥ k)) := by
    have normal : M *ᵥ u j = metricM q (fun i => w i*a j i) *ᵥ k := by
      dsimp only [u,velocity,M]
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ inv,Matrix.one_mulVec]
    have h := weighted_square q w (a j) (u j) k pos sym hw
    change 2*_ - (u j ⬝ᵥ (M *ᵥ u j)) ≤ _ at h
    rw [← normal] at h
    linarith
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)).trans
  rw [Finset.sum_comm]
  simp only [metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,
    dotProduct_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (rows i) (mul_nonneg (hw i) (pos i k))
  calc _ = (∑ j,(a j i)^2)*(w i*(k ⬝ᵥ ((q i).M *ᵥ k))) := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
       _ ≤ _ := h

/-- The row cap in the frame estimate follows from the actual saddle
metric, for any matrix of K-orthonormal primal directions. -/
theorem actual_row {d n m} (q : Fin d → Quad n) (w : Vec d) (v : Vec n)
    (D : Matrix (Fin d) (Fin n) ℝ) (H : Matrix (Fin n) (Fin m) ℝ) (lambda B : ℝ)
    (hl : 0 < lambda) (hw : ∀ i, 0 < w i) (mass : ∑ i,w i=1)
    (cap : ∀ i x, value (q i) x ≤ B) (inv : IsUnit (metricM q w).det)
    (iso : H.transpose*metricK q w v D lambda*H=1) (i : Fin d) :
    (∑ j, ((D*H) i j/w i)^2) ≤ 1/lambda := by
  let y : Vec m := fun j => (D*H) i j/w i
  let b := ∑ j, (y j)^2
  have yn : sqNorm y = b := by simp [sqNorm,dotProduct,b,sq]
  have test := congrArg (fun M : Mat m => y ⬝ᵥ (M *ᵥ y)) iso
  simp only [← Matrix.mulVec_mulVec,Matrix.one_mulVec] at test
  rw [Matrix.dotProduct_mulVec y H.transpose,Matrix.vecMul_transpose] at test
  change _ = sqNorm y at test
  rw [yn] at test
  have row : (D *ᵥ (H *ᵥ y)) i / w i = b := by
    rw [Matrix.mulVec_mulVec]
    change (∑ j,(D*H) i j*y j)/w i = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [y]
    ring
  have single := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => sq_nonneg ((D *ᵥ (H *ᵥ y)) j/w j)) (Finset.mem_univ i)
  change ((D *ᵥ (H *ᵥ y)) i/w i)^2 ≤ SaddleVertex.energy w (D *ᵥ (H *ᵥ y)) at single
  rw [row] at single
  have bound := ((mul_le_mul_of_nonneg_left single hl.le).trans
    (actual_metric q w v (H *ᵥ y) D lambda B hw mass cap inv).1).trans_eq test
  change b ≤ 1/lambda
  by_cases hb : 0 < b
  · apply (le_div_iff₀ hl).mpr
    apply (mul_le_mul_iff_of_pos_right hb).mp
    nlinarith only [bound]
  · exact (le_of_not_gt hb).trans (by positivity)

end
end SaddleLocalSlope
