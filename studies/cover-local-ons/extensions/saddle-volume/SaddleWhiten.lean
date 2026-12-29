import SaddleSpectral
import SaddlePencil

open scoped BigOperators Matrix
open Filter Topology SaddleHistory
namespace SaddleWhiten
noncomputable section

private theorem diagonalize {n} (A : Mat n) (ha : A.IsHermitian) :
    ∃ (F : Mat n) (s : Vec n), F.transpose*F=1 ∧
      F.transpose*A*F=Matrix.diagonal s := by
  let F : Mat n := ha.eigenvectorUnitary
  refine ⟨F,ha.eigenvalues,?_,?_⟩
  · have h := unitary.coe_star_mul_self ha.eigenvectorUnitary
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,F] using h
  · have h := ha.star_mul_self_mul_eq_diagonal
    simpa only [F,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using h

theorem whiten {n} (A : Mat n) (sym : A.IsHermitian)
    (pos : ∀ v : Vec n, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) :
    ∃ F : Mat n, F.transpose*A*F=1 := by
  obtain ⟨P,s,iso,diag⟩ := diagonalize A sym
  have eig (i) : 0 < s i := by
    let e : Vec n := Pi.single i 1
    let v := P *ᵥ e
    have gram := congrArg (fun m : Mat n => e ⬝ᵥ (m *ᵥ e)) iso
    dsimp only at gram
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec e P.transpose,Matrix.vecMul_transpose,
      Matrix.one_mulVec] at gram
    have one : e ⬝ᵥ e = 1 := by simp [e]
    have vn : v ≠ 0 := by
      intro bad
      change v ⬝ᵥ v = _ at gram
      simp [bad,one] at gram
    have g := congrArg (fun m : Mat n => e ⬝ᵥ (m *ᵥ e)) diag
    simp only [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec e P.transpose,Matrix.vecMul_transpose] at g
    have r : e ⬝ᵥ (Matrix.diagonal s *ᵥ e) = s i := by
      simp [e]
    exact (pos v vn).trans_eq (g.trans r)
  let r : Vec n := fun i => (Real.sqrt (s i))⁻¹
  let R := Matrix.diagonal r
  refine ⟨P*R,?_⟩
  have eq : (P*R).transpose*A*(P*R) = R*(P.transpose*A*P)*R := by
    simp only [Matrix.transpose_mul,R,Matrix.diagonal_transpose,Matrix.mul_assoc]
  rw [eq,diag]
  change Matrix.diagonal r*Matrix.diagonal s*Matrix.diagonal r=1
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  have hp := Real.sqrt_pos.mpr (eig i)
  dsimp only [r]
  field_simp [hp.ne']
  nlinarith [Real.sq_sqrt (eig i).le]

theorem simultaneous {n} (M N : Mat n) (hm : M.IsHermitian) (hn : N.IsHermitian)
    (pos : ∀ v : Vec n, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v)) :
    ∃ (F : Mat n) (s : Vec n), F.transpose*M*F=1 ∧ F.transpose*N*F=Matrix.diagonal s := by
  obtain ⟨A,ha⟩ := whiten M hm pos
  have sym : (A.transpose*N*A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul A hn
  obtain ⟨P,s,hp,hd⟩ := diagonalize _ sym
  refine ⟨A*P,s,?_,?_⟩
  · calc (A*P).transpose*M*(A*P) = P.transpose*(A.transpose*M*A)*P := by
           simp [Matrix.transpose_mul,Matrix.mul_assoc]
         _ = 1 := by rw [ha,Matrix.mul_one,hp]
  · simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using hd

theorem unit_of_white {n} (F M : Mat n) (fw : F.transpose*M*F=1) : IsUnit F.det := by
  have e := congrArg Matrix.det fw
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at e
  apply isUnit_iff_ne_zero.mpr
  intro hz
  simp [hz] at e

/-- Transport both derivatives of the ordinary log determinant through a
fixed congruence, allowing singular matrices away from the anchor. -/
theorem logdet_congruence {n} (H : Mat n) (K A : ℝ → Mat n) (hh : IsUnit H.det)
    (localEq : ∀ᶠ t in 𝓝 0, H.transpose*K t*H = A t)
    (nz : ∀ᶠ t in 𝓝 0, (A t).det ≠ 0) :
    deriv (deriv (fun t => Real.log (K t).det)) 0 =
      deriv (deriv (fun t => Real.log (A t).det)) 0 := by
  have eq : (fun t => Real.log (A t).det) =ᶠ[𝓝 0]
      (fun t => Real.log (K t).det + 2*Real.log H.det) := by
    filter_upwards [localEq,nz] with t he ha
    rw [← he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at ha ⊢
    have hk : (K t).det ≠ 0 := by intro bad; simp [bad] at ha
    rw [Real.log_mul (mul_ne_zero hh.ne_zero hk) hh.ne_zero,Real.log_mul hh.ne_zero hk]
    ring
  rw [eq.deriv.deriv_eq,deriv_add_const']

end
end SaddleWhiten
