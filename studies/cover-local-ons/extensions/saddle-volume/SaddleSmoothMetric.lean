import SaddleStateLine
import SaddleSpectral

open scoped BigOperators Matrix
open SaddleHistory SaddleMetric SaddleStateLine
namespace SaddleSmoothMetric
noncomputable section

theorem det_at {n} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → Mat n) (t : E)
    (h : ∀ i j, ContDiffAt ℝ 2 (fun u => A u i j) t) :
    ContDiffAt ℝ 2 (fun u => (A u).det) t := by
  simp only [Matrix.det_apply']
  fun_prop (disch := assumption)

private theorem inv_at {n} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → Mat n) (t : E)
    (h : ∀ i j, ContDiffAt ℝ 2 (fun u => A u i j) t) (nz : (A t).det ≠ 0)
    (i j : Fin n) : ContDiffAt ℝ 2 (fun u => (A u)⁻¹ i j) t := by
  have adj : ContDiffAt ℝ 2 (fun u => (A u).adjugate i j) t := by
    simp only [Matrix.adjugate_apply]
    apply det_at
    intro l r
    by_cases e : l=j
    · subst l
      simp [Matrix.updateRow_apply]
      exact contDiffAt_const
    · simpa [Matrix.updateRow_apply,e] using h l r
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  exact ((det_at A t h).inv nz).mul adj

/-- Entrywise regularity for joint perturbations of the portfolio and dual variable. -/
theorem smooth_entry_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d m n} (q : Fin d → Quad m) (W : E → Vec d) (V : E → Vec m) (D : RMat d n)
    (lam : ℝ) (t : E) (smoothW : ∀ i,ContDiffAt ℝ 2 (fun u => W u i) t)
    (smoothV : ∀ i,ContDiffAt ℝ 2 (fun u => V u i) t)
    (hw : ∀ i,W t i ≠ 0) (hm : (metricM q (W t)).det ≠ 0)
    (i j : Fin n) :
    ContDiffAt ℝ 2 (fun u => stateK q (W u) (V u) D lam i j) t := by
  have smoothJ (i j) : ContDiffAt ℝ 2 (fun u => mixJac q (V u) D i j) t := by
    simp only [mixJac,Matrix.mul_apply,Matrix.transpose_apply,gradient,Pi.sub_apply,
      Pi.add_apply,Pi.smul_apply,Matrix.mulVec,dotProduct,smul_eq_mul]
    fun_prop (disch := assumption)
  have smoothM (i j) : ContDiffAt ℝ 2 (fun u => metricM q (W u) i j) t := by
    simp only [metricM,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop (disch := assumption)
  have smoothI := inv_at (fun u => metricM q (W u)) t smoothM hm
  have bar (i j) : ContDiffAt ℝ 2 (fun u => barrierM (W u) D i j) t := by
    have eq (u) : barrierM (W u) D i j = ∑ l,(D l i*((W u l)⁻¹)^2)*D l j := by
      rw [barrierM,Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    simp_rw [eq]
    exact ContDiffAt.sum (fun l _ =>
      (contDiffAt_const.mul (((smoothW l).inv (hw l)).pow 2)).mul contDiffAt_const)
  simp only [stateK,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.transpose_apply]
  change ContDiffAt ℝ 2 (fun u => lam*barrierM (W u) D i j+
    ∑ l,(∑ r,mixJac q (V u) D r i*((metricM q (W u))⁻¹ r l))*mixJac q (V u) D l j) t
  exact (contDiffAt_const.mul (bar i j)).add (ContDiffAt.sum (fun l _ =>
    (ContDiffAt.sum (fun r _ => (smoothJ r i).mul (smoothI r l))).mul (smoothJ l j)))

theorem smooth_entry {d m n} (q : Fin d → Quad m) (w dw : Vec d) (v k : Vec m) (D : RMat d n)
    (lam t : ℝ) (hw : ∀ i,(w+t • dw) i ≠ 0) (hm : (metricM q (w+t • dw)).det ≠ 0)
    (i j : Fin n) : ContDiffAt ℝ 2 (fun u => stateK q (w+u • dw) (v+u • k) D lam i j) t :=
  smooth_entry_map q _ _ D lam t (by intro; dsimp; fun_prop) (by intro; dsimp; fun_prop) hw hm i j

theorem smooth {d m n} (q : Fin d → Quad m) (w dw : Vec d) (v k : Vec m) (D : RMat d n)
    (lam t : ℝ) (hw : ∀ i,(w+t • dw) i ≠ 0)
    (hm : (metricM q (w+t • dw)).det ≠ 0)
    (hk : (stateK q (w+t • dw) (v+t • k) D lam).det ≠ 0) :
    ContDiffAt ℝ 2 (fun u => Real.log (stateK q (w+u • dw) (v+u • k) D lam).det) t :=
  (det_at _ t (smooth_entry q w dw v k D lam t hw hm)).log hk

end
end SaddleSmoothMetric
