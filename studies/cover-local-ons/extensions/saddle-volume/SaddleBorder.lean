import SaddleObjectiveLine

open scoped BigOperators Matrix
open Filter Topology
open SaddleHistory SaddleMetric SaddleStateLine SaddleObjectiveLine
namespace SaddleBorder
noncomputable section

/-- Polynomial bordered matrix for the saddle log determinant. Its rows
and columns are indexed, in order, by assets, dual coordinates and chart. -/
def bordered {d m n} (w : Vec d) (M : Mat m) (J : RMat m n) (D : RMat d n) :=
  Matrix.fromBlocks (Matrix.diagonal fun i => (w i)^2)
    (fun i j => Sum.elim (fun _ : Fin m => (0:ℝ)) (fun k => 13*D i k) j)
    (fun i j => Sum.elim (fun _ : Fin m => (0:ℝ)) (fun k => -13*D j k) i)
    (Matrix.fromBlocks M J (-J.transpose) (0 : Mat n))

def velocity {d m n} (w dw : Vec d) (N : Mat m) (H : RMat m n) :=
  Matrix.fromBlocks (Matrix.diagonal fun i => 2*w i*dw i)
    (0 : Matrix (Fin d) (Fin m ⊕ Fin n) ℝ) 0 (Matrix.fromBlocks N H (-H.transpose) (0 : Mat n))

theorem factor {d m n} (w : Vec d) (M : Mat m) (J : RMat m n) (D : RMat d n)
    (nz : ∀ i,w i ≠ 0) (unit : IsUnit M.det) :
    (bordered w M J D).det = (∏ i,(w i)^2)*M.det*((169:ℝ) • barrierM w D+J.transpose*M⁻¹*J).det := by
  classical
  let A := Matrix.diagonal fun i => (w i)^2
  let B : Matrix (Fin d) (Fin m ⊕ Fin n) ℝ :=
    fun i j => Sum.elim (fun _ => 0) (fun k => 13*D i k) j
  let C : Matrix (Fin m ⊕ Fin n) (Fin d) ℝ :=
    fun i j => Sum.elim (fun _ => 0) (fun k => -13*D j k) i
  let U := Matrix.fromBlocks M J (-J.transpose) (0 : Mat n)
  letI := Matrix.invertibleOfIsUnitDet A (by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nz i))))
  letI := Matrix.invertibleOfIsUnitDet M unit
  change (Matrix.fromBlocks A B C U).det=_
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  have invA : A⁻¹=Matrix.diagonal (fun i => ((w i)⁻¹)^2) := by
    apply Matrix.inv_eq_right_inv
    simp [A,Matrix.diagonal_mul_diagonal,nz,Matrix.diagonal_one]
  have schur : U-C*A⁻¹*B=Matrix.fromBlocks M J (-J.transpose) ((169:ℝ) • barrierM w D) := by
    have prod (i j) : (C*A⁻¹*B) i j=∑ k,(C i k*((w k)⁻¹)^2)*B k j := by
      rw [invA,Matrix.mul_apply]; simp only [Matrix.mul_diagonal]
    have bar (i j) : barrierM w D i j=∑ k,(D k i*((w k)⁻¹)^2)*D k j := by
      rw [barrierM,Matrix.mul_apply]; simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    ext i j
    rw [Matrix.sub_apply,prod]
    cases i <;> cases j <;> simp [U,B,C,bar,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [schur,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.neg_mul,Matrix.neg_mul,sub_neg_eq_add]
  simp [A,mul_assoc]

theorem objective_eq {d m n} (q : Fin d → Quad m) (D : RMat d n) (w : Vec d) (v : Vec m)
    (nz : ∀ i,w i ≠ 0) (mu : IsUnit (metricM q w).det) (ku : (stateK q w v D 169).det ≠ 0) :
    objective q D 169 32 w v = quadratic q w v-201*(∑ i,Real.log (w i))+
      16*(Real.log (bordered w (metricM q w) (mixJac q v D) D).det-Real.log (metricM q w).det) := by
  have prod := Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => pow_ne_zero 2 (nz i))
  have h := factor w (metricM q w) (mixJac q v D) D nz mu
  change _=(∏ i,(w i)^2)*(metricM q w).det*(stateK q w v D 169).det at h
  rw [h,Real.log_mul (mul_ne_zero prod mu.ne_zero) ku,Real.log_mul prod mu.ne_zero,
    Real.log_prod _ _ (fun i _ => pow_ne_zero 2 (nz i))]
  simp only [Real.log_pow, Nat.cast_ofNat,← Finset.mul_sum,objective,SaddleCertificate.barrier]
  ring

/-- A rational directional log derivative requiring only ordinary
determinants. Replacing a single column never requires that the resulting
matrix be invertible. -/
def logSlope {ι : Type*} [Fintype ι] [DecidableEq ι] (A H : Matrix ι ι ℝ) : ℝ :=
  (∑ j,(Matrix.of (fun i k => if k=j then H i k else A i k)).det)/A.det

theorem logSlope_correct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (H : Matrix ι ι ℝ)
    (regular : ∀ i j,HasDerivAt (fun t => A t i j) (H i j) 0) (nz : (A 0).det ≠ 0) :
    HasDerivAt (fun t => Real.log (A t).det) (logSlope (A 0) H) 0 := by
  classical
  let sign := fun σ : Equiv.Perm ι => ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have det (X : Matrix ι ι ℝ) : X.det=∑ σ,sign σ*∏ i,X (σ i) i := Matrix.det_apply' X
  have prod (σ : Equiv.Perm ι) (j : ι) :
      (∏ i,if i=j then H (σ i) i else A 0 (σ i) i)=
        (∏ i ∈ Finset.univ.erase j,A 0 (σ i) i)*H (σ j) j := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    simp only
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  have derivative := HasDerivAt.fun_sum (u := Finset.univ) (fun (σ : Equiv.Perm ι) _ =>
    (HasDerivAt.fun_finset_prod (u := Finset.univ) (fun i _ => regular (σ i) i)).const_mul (sign σ))
  have detDerivative := derivative.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => det (A t)))
  apply (detDerivative.log nz).congr_deriv
  simp only [logSlope,det,Matrix.of_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [prod]

/-- Entries of the bordered matrix are polynomial even along a simultaneous
primal and dual perturbation. The derivative is another explicit block matrix. -/
theorem border_first {d m n} (w dw : Vec d) (M N : Mat m) (J H : RMat m n) (D : RMat d n) :
    ∀ i j,HasDerivAt (fun t : ℝ => bordered (w+t • dw) (M+t • N) (J+t • H) D i j)
      (velocity w dw N H i j) 0 := by
  intro i j
  have lin (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
    simpa only [zero_add,one_mul] using (hasDerivAt_const 0 a).add ((hasDerivAt_id (0:ℝ)).mul_const b)
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i=j
      · subst j
        simpa [bordered,velocity,mul_assoc] using (lin (w i) (dw i)).pow 2
      · simpa [bordered,velocity,Matrix.diagonal_apply_ne _ h] using (hasDerivAt_const (0:ℝ) (0:ℝ))
    | inr j => exact hasDerivAt_const _ _
  | inr i =>
    cases j with
    | inl j => exact hasDerivAt_const _ _
    | inr j =>
      cases i with
      | inl i =>
        cases j with
        | inl j => exact lin (M i j) (N i j)
        | inr j => exact lin (J i j) (H i j)
      | inr i =>
        cases j with
        | inl j => exact (lin (J j i) (H j i)).neg
        | inr j => exact hasDerivAt_const _ _

/-- The exact directional oracle uses additions, products, divisions and
determinants on rational data. The inverses in the definition of the
saddle objective are absent from its evaluation. -/
def slope {d m n} (q : Fin d → Quad m) (D : RMat d n) (w dw : Vec d) (v k : Vec m) :=
  let M := metricM q w
  let N := metricM q dw
  let J := mixJac q v D
  let H := -slopeJac q k D
  (∑ i,(dw i*value (q i) v+w i*SaddleTransport.slope (q i) v k))-201*(∑ i,dw i/w i)+
    16*(logSlope (bordered w M J D) (velocity w dw N H)-logSlope M N)

theorem slope_correct {d m n} (q : Fin d → Quad m) (D : RMat d n) (w dw : Vec d) (v k : Vec m)
    (nw : ∀ i,w i ≠ 0) (sm : ∀ i,(q i).M.IsHermitian) (mu : IsUnit (metricM q w).det)
    (ku : (stateK q w v D 169).det ≠ 0) :
    HasDerivAt (fun t : ℝ => objective q D 169 32 (w+t • dw) (v+t • k)) (slope q D w dw v k) 0 := by
  let W := fun t : ℝ => w+t • dw
  let V := fun t : ℝ => v+t • k
  let M := metricM q w
  let N := metricM q dw
  let J := mixJac q v D
  let H := -slopeJac q k D
  let B := fun t : ℝ => bordered (W t) (M+t • N) (J+t • H) D
  have lin (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
    simpa only [zero_add,one_mul] using (hasDerivAt_const 0 a).add ((hasDerivAt_id (0:ℝ)).mul_const b)
  have dm (i j) : HasDerivAt (fun t : ℝ => (M+t • N) i j) (N i j) 0 := lin _ _
  have b0 : B 0=bordered w M J D := by simp [B,W]
  have hdet := factor w M J D nw mu
  have nzB : (B 0).det ≠ 0 := by
    rw [b0,hdet]; exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero 2 (nw i))) mu.ne_zero) ku
  have cols := border_first w dw M N J H D
  have db := logSlope_correct B (velocity w dw N H) cols nzB
  have dM := logSlope_correct (fun t : ℝ => M+t • N) N dm (by simpa only [zero_smul,add_zero] using mu.ne_zero)
  have nj : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i,W t i ≠ 0 := by
    exact Filter.eventually_all.mpr (fun i => (lin (w i) (dw i)).continuousAt.eventually_ne (by simpa using nw i))
  have nextM : ∀ᶠ t in 𝓝 (0:ℝ), (M+t • N).det ≠ 0 :=
    (SaddleCredit.det_diff _ (fun i j => (dm i j).differentiableAt)).continuousAt.eventually_ne
      (by simpa only [zero_smul,add_zero] using mu.ne_zero)
  have nextB : ∀ᶠ t in 𝓝 (0:ℝ), (B t).det ≠ 0 := by
    have reg (i j) : ContinuousAt (fun t => B t i j) 0 := (cols i j).continuousAt
    have cont : ContinuousAt (fun t => (B t).det) 0 := by
      simp only [Matrix.det_apply']; fun_prop (disch := solve_by_elim)
    exact cont.eventually_ne nzB
  have approx : (fun t => objective q D 169 32 (W t) (V t)) =ᶠ[𝓝 0] (fun t =>
      quadratic q (W t) (V t)-201*(∑ i,Real.log (W t i))+
        16*(Real.log (B t).det-Real.log (M+t • N).det)) := by
    filter_upwards [nj,nextM,nextB] with t hw hm hb
    have mm : metricM q (W t)=M+t • N := mix_linear _ _ _ _
    have jj : mixJac q (V t) D=J+t • H := by simp only [V,J,H,jac_linear q v k D t sm,smul_neg,sub_eq_add_neg]
    have ok : (stateK q (W t) (V t) D 169).det ≠ 0 := by
      have e := factor (W t) (M+t • N) (J+t • H) D hw (isUnit_iff_ne_zero.mpr hm)
      intro bad
      rw [stateK,mm,jj] at bad
      exact hb (by rw [show (B t).det=_ from e,bad,mul_zero])
    simpa only [mm,jj,B] using objective_eq q D (W t) (V t) hw (mm.symm ▸ isUnit_iff_ne_zero.mpr hm) ok
  have dq (i) : HasDerivAt (fun t => value (q i) (V t)) (SaddleTransport.slope (q i) v k) 0 := by
    simp_rw [V,SaddleTransport.quadratic_line]
    convert ((lin (value (q i) v) (SaddleTransport.slope (q i) v k)).add
      ((((hasDerivAt_id (0:ℝ)).pow 2).mul_const (SaddleTransport.curvature (q i) k)).div_const 2)) using 1
    simp
  have mix := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (lin (w i) (dw i)).mul (dq i))
  have logs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (lin (w i) (dw i)).log (by simpa using nw i))
  have all := (mix.sub (logs.const_mul 201)).add ((db.sub dM).const_mul 16)
  apply (all.congr_of_eventuallyEq approx).congr_deriv
  simp [slope,V,b0,M,N,J,H]

end
end SaddleBorder
