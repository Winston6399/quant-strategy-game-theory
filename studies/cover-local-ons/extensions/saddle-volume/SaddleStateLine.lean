import SaddleLocalSlope

open scoped BigOperators Matrix
open SaddleHistory SaddleMetric
namespace SaddleStateLine
noncomputable section

abbrev RMat (d n : ℕ) := Matrix (Fin d) (Fin n) ℝ

def mixJac {d m n} (q : Fin d → Quad m) (v : Vec m) (D : RMat d n) : RMat m n :=
  Matrix.transpose (fun i => gradient (q i) v) * D

def slopeJac {d m n} (q : Fin d → Quad m) (k : Vec m) (D : RMat d n) : RMat m n :=
  Matrix.transpose (fun i => (q i).M *ᵥ k) * D

def stateK {d m n} (q : Fin d → Quad m) (w : Vec d) (v : Vec m) (D : RMat d n)
    (lambda : ℝ) : Mat n :=
  lambda • barrierM w D + (mixJac q v D).transpose*(metricM q w)⁻¹*mixJac q v D

theorem square_state {d n} (q : Fin d → Quad n) (w : Vec d) (v : Vec n)
    (D : RMat d n) (lambda : ℝ) : stateK q w v D lambda = metricK q w v D lambda := rfl

theorem mix_linear {d m} (q : Fin d → Quad m) (w dw : Vec d) (t : ℝ) :
    metricM q (w+t • dw) = metricM q w+t • metricM q dw := by
  simp only [metricM,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,Finset.sum_add_distrib,
    Finset.smul_sum]

theorem jac_linear {d m n} (q : Fin d → Quad m) (v k : Vec m) (D : RMat d n) (t : ℝ)
    (sym : ∀ i, (q i).M.IsHermitian) :
    mixJac q (v+t • k) D = mixJac q v D - t • slopeJac q k D := by
  have step (i : Fin d) : gradient (q i) (v+t • k) = gradient (q i) v-t • ((q i).M *ᵥ k) := by
    have eq : (q i).M.transpose=(q i).M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (sym i).eq
    ext j
    simp only [gradient,eq,Matrix.mulVec_add,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul]
    ring
  ext i j
  simp only [mixJac,slopeJac,Matrix.transpose_apply,Matrix.mul_apply,step,Pi.sub_apply,
    Matrix.sub_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
    mul_assoc,Finset.mul_sum]

theorem mix_sym {d m} (q : Fin d → Quad m) (w : Vec d) (sym : ∀ i,(q i).M.IsHermitian) :
    (metricM q w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [metricM,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,star_trivial]
  exact Finset.sum_congr rfl (fun k _ => congrArg (fun x : ℝ => w k*x) ((sym k).apply i j))

theorem mix_positive {d m} (q : Fin d → Quad m) (w : Vec d) (hw : SaddleEpoch.Simplex w)
    (lo : ∀ i k, sqNorm k ≤ k ⬝ᵥ ((q i).M *ᵥ k)) (k : Vec m) (nz : k ≠ 0) :
    0 < k ⬝ᵥ (metricM q w *ᵥ k) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (lo i k) (hw.1 i))
  rw [← Finset.sum_mul,hw.2,one_mul] at h
  have pos : 0 < sqNorm k := lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm (fun z => nz (dotProduct_self_eq_zero.mp z)))
  simpa only [metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]
    using pos.trans_le h

/-- Sum of the column energies of the physical mixed slope after the
dual and primal changes of coordinates, from the vertex frame estimate. -/
theorem slope_energy {d m n} (q : Fin d → Quad m) (w : Vec d) (k : Vec m)
    (D : RMat d n) (F : Mat m) (H : Mat n) (cap : ℝ)
    (hw : ∀ i, 0 < w i) (sym : ∀ i, (q i).M.IsHermitian)
    (pos : ∀ i x, 0 ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (inv : IsUnit (metricM q w).det)
    (ff : (metricM q w)⁻¹=F*F.transpose)
    (rows : ∀ i, ∑ j, ((D*H) i j / w i)^2 ≤ cap) :
    (∑ j,∑ l,((F.transpose*slopeJac q k D*H) l j)^2) ≤ cap*(k ⬝ᵥ (metricM q w *ᵥ k)) := by
  let a := fun j i => (D*H) i j/w i
  have energy := SaddleLocalSlope.frame q w a k cap (fun i => (hw i).le) sym pos inv rows
  let Z := slopeJac q k D
  let M := metricM q w
  let g := fun j => (Z*H).transpose j
  have colEq (j) : g j = metricM q (fun i => w i*a j i) *ᵥ k := by
    ext l
    have e (i) : w i*a j i=(D*H) i j := by dsimp [a]; field_simp [(hw i).ne']
    simp only [g,Z,slopeJac,Matrix.mul_assoc,Matrix.transpose_apply,Matrix.mul_apply,
      metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  have colNorm (j) : (∑ l,((F.transpose*Z*H) l j)^2) = sqNorm (F.transpose *ᵥ g j) := by
    rw [Matrix.mul_assoc]
    simp only [sqNorm,dotProduct,sq]
    rfl
  have gram (y : Vec m) : sqNorm (F.transpose *ᵥ y) = (M⁻¹ *ᵥ y) ⬝ᵥ y := by
    change (F.transpose *ᵥ y) ⬝ᵥ (F.transpose *ᵥ y) = _
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    change (F *ᵥ (F.transpose *ᵥ y)) ⬝ᵥ y = _
    rw [Matrix.mulVec_mulVec,← ff]
  change (∑ j,∑ l,((F.transpose*Z*H) l j)^2) ≤ _
  simp_rw [colNorm,gram,colEq]
  apply le_trans _ energy
  apply Finset.sum_le_sum
  intro j _
  let x := metricM q (fun i => w i*a j i) *ᵥ k
  change (M⁻¹ *ᵥ x) ⬝ᵥ x ≤ (M⁻¹ *ᵥ x) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ x))
  rw [Matrix.mulVec_mulVec x M M⁻¹,Matrix.mul_nonsing_inv M inv,Matrix.one_mulVec]

end
end SaddleStateLine
