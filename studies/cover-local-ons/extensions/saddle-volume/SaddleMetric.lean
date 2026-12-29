import SaddleVertex
import SaddleEpoch

open scoped BigOperators Matrix
open SaddleHistory SaddleTransport SaddleVertex
namespace SaddleMetric
noncomputable section

/-- Coordinate gradient of a stored quadratic, using its symmetric part. -/
def gradient {n} (q : Quad n) (v : Vec n) : Vec n :=
  q.b - (1/2:ℝ) • (q.M *ᵥ v + q.M.transpose *ᵥ v)

theorem gradient_direction {n} (q : Quad n) (v k : Vec n) :
    k ⬝ᵥ gradient q v = slope q v k := by
  unfold gradient SaddleTransport.slope
  simp only [dotProduct_sub,dotProduct_smul,dotProduct_add,smul_eq_mul]
  rw [dotProduct_comm k q.b, Matrix.dotProduct_mulVec k q.M.transpose,
    Matrix.vecMul_transpose, dotProduct_comm (q.M *ᵥ k) v]
  ring

def metricM {d n} (q : Fin d → Quad n) (w : Vec d) : Mat n := ∑ i, w i • (q i).M

def jac {d n} (q : Fin d → Quad n) (v : Vec n) (D : Matrix (Fin d) (Fin n) ℝ) :
    Mat n := Matrix.transpose (fun i => gradient (q i) v) * D

def barrierM {d n} (w : Vec d) (D : Matrix (Fin d) (Fin n) ℝ) : Mat n :=
  D.transpose * Matrix.diagonal (fun i => (w i)⁻¹ ^ 2) * D

def metricK {d n} (q : Fin d → Quad n) (w : Vec d) (v : Vec n)
    (D : Matrix (Fin d) (Fin n) ℝ) (lambda : ℝ) : Mat n :=
  lambda • barrierM w D + (jac q v D).transpose * (metricM q w)⁻¹ * jac q v D

private theorem transfer {d n} (D : Matrix (Fin d) (Fin n) ℝ) (h : Vec n) (y : Vec d) :
    h ⬝ᵥ (D.transpose *ᵥ y) = (D *ᵥ h) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem bar_energy {d n} (w : Vec d) (D : Matrix (Fin d) (Fin n) ℝ) (h : Vec n) :
    h ⬝ᵥ (barrierM w D *ᵥ h) = energy w (D *ᵥ h) := by
  rw [barrierM,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,transfer]
  simp only [dotProduct,energy,Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv]
  ring

private theorem dual_form {d n} (q : Fin d → Quad n) (w : Vec d) (k : Vec n) :
    k ⬝ᵥ (metricM q w *ᵥ k) = dual q w k := by
  simp only [metricM, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul,dual,curvature,neg_neg]

private theorem cross_form {d n} (q : Fin d → Quad n) (v h k : Vec n)
    (D : Matrix (Fin d) (Fin n) ℝ) :
    k ⬝ᵥ (jac q v D *ᵥ h) = cross q (D *ᵥ h) v k := by
  rw [jac,← Matrix.mulVec_mulVec,transfer]
  unfold dotProduct cross
  apply Finset.sum_congr rfl
  intro i _
  change (gradient (q i) v ⬝ᵥ k) * _ = _
  rw [dotProduct_comm,gradient_direction,mul_comm]

/-- Direct enclosure for the actual matrix R''+Jᵀ M⁻¹ J assembled from
the stored coefficients, in any affine simplex chart. -/
theorem actual_metric {d n} (q : Fin d → Quad n) (w : Vec d) (v h : Vec n)
    (D : Matrix (Fin d) (Fin n) ℝ) (lambda B : ℝ)
    (hw : ∀ i, 0 < w i) (mass : ∑ i, w i = 1)
    (cap : ∀ i x, value (q i) x ≤ B) (inv : IsUnit (metricM q w).det) :
    lambda*energy w (D *ᵥ h) ≤ h ⬝ᵥ (metricK q w v D lambda *ᵥ h) ∧
    h ⬝ᵥ (metricK q w v D lambda *ᵥ h) ≤
      (lambda+2*(B-∑ i,w i*value (q i) v))*energy w (D *ᵥ h) := by
  let J := jac q v D
  let M := metricM q w
  let k := M⁻¹ *ᵥ (J *ᵥ h)
  have normal : M *ᵥ k = J *ᵥ h := by
    dsimp only [k]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ inv,Matrix.one_mulVec]
  have eq : cross q (D *ᵥ h) v k = dual q w k := by
    rw [← cross_form,← dual_form]
    exact congrArg (fun y => k ⬝ᵥ y) normal.symm
  obtain ⟨low,high⟩ := solve_ceiling q w (D *ᵥ h) v k B hw mass cap eq
  have split : h ⬝ᵥ (metricK q w v D lambda *ᵥ h) =
      lambda*energy w (D *ᵥ h)+dual q w k := by
    simp only [metricK,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,
      dotProduct_smul,smul_eq_mul,bar_energy,← Matrix.mulVec_mulVec,transfer]
    change _+(J *ᵥ h) ⬝ᵥ k = _
    rw [dotProduct_comm (J *ᵥ h) k,← normal,dual_form]
  rw [split]
  constructor <;> linarith

end
end SaddleMetric
