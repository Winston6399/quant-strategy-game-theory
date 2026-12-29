import SaddleCredit
import SaddleSmoothMetric
import SaddleTradingCurvature

open Filter Topology SaddleHistory SaddleMetric SaddleStateLine
open scoped BigOperators Matrix
namespace SaddlePhysicalCredit
noncomputable section

/-- Differentiate a fixed return's rank-one log-determinant credit at an
arbitrary nonsingular symmetric anchor. The mixed derivative is tested
only in the single solved direction x. -/
theorem credit_first {n} (K : ℝ → Mat n) (A : Mat n) (g x : Vec n) (y z : ℝ)
    (reg : ∀ i j, HasDerivAt (fun t => K t i j) (A i j) 0)
    (unit : IsUnit (K 0).det) (sym : (K 0).transpose=K 0)
    (solve : K 0 *ᵥ x=g) (nn : 0 ≤ g ⬝ᵥ x) :
    HasDerivAt (SaddleCredit.credit K g y z)
      (((-2*y-z/2)*(g ⬝ᵥ x)-x ⬝ᵥ (A *ᵥ x))/(2*(2+g ⬝ᵥ x))) 0 := by
  obtain ⟨u,hu,hs⟩ := SaddleCredit.local_solve K g (fun i j => (reg i j).differentiableAt) unit.ne_zero
  have at0 : u 0 = x := by
    have h := congrArg (fun v => (K 0)⁻¹ *ᵥ v) (hs.self_of_nhds.trans solve.symm)
    simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec] using h
  let du : Vec n := fun i => deriv (fun t => u t i) 0
  have rows : A *ᵥ x + K 0 *ᵥ du = 0 := by
    funext i
    have d := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (reg i j).mul (hu j).hasDerivAt)
    have eq : (fun t => ∑ j,K t i j*u t j) =ᶠ[𝓝 0] (fun _ => g i) :=
      hs.mono (fun _ ht => congrFun ht i)
    have h := (d.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const 0 (g i))
    simpa only [Pi.add_apply,Pi.zero_apply,Matrix.mulVec,dotProduct,du,Finset.sum_add_distrib,at0] using h
  have energy : g ⬝ᵥ du = -(x ⬝ᵥ (A *ᵥ x)) := by
    have h := congrArg (fun a => x ⬝ᵥ a) rows
    simp only [dotProduct_add,dotProduct_zero] at h
    have swap : x ⬝ᵥ (K 0 *ᵥ du) = g ⬝ᵥ du := by
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,sym,solve]
    rw [swap] at h
    linarith
  let s := fun t => g ⬝ᵥ u t
  have ds : HasDerivAt s (-(x ⬝ᵥ (A *ᵥ x))) 0 := by
    rw [← energy]
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hu i).hasDerivAt.const_mul (g i))
  have s0 : s 0=g ⬝ᵥ x := congrArg (fun a => g ⬝ᵥ a) at0
  have dc := (hasDerivAt_const 0 (1:ℝ)).add ((SaddleCredit.coefficient_first y z).mul ds)
  have pos : 0 < 1+SaddleCredit.coefficient y z 0*s 0 := by
    rw [s0]; norm_num [SaddleCredit.coefficient]; linarith
  have hd := SaddleCredit.det_diff K (fun i j => (reg i j).differentiableAt)
  have eq : SaddleCredit.credit K g y z =ᶠ[𝓝 0]
      (fun t => Real.log (1+SaddleCredit.coefficient y z t*s t)/2) := by
    filter_upwards [hs,hd.continuousAt.eventually_ne unit.ne_zero,dc.continuousAt.eventually_ne pos.ne']
      with t ht hn hp
    change 1+SaddleCredit.coefficient y z t*(∑ i,g i*u t i) ≠ 0 at hp
    rw [SaddleCredit.credit,SaddleCredit.det_rowUpdate _ _ _ _ ht,Real.log_mul hn hp]
    dsimp [s,dotProduct]
    ring
  apply (((dc.log pos.ne').div_const 2).congr_of_eventuallyEq eq).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,s0,SaddleCredit.coefficient,zero_mul,sub_zero,one_pow,
    add_zero,zero_add]
  have den : (2+g ⬝ᵥ x) ≠ 0 := by linarith
  have den' : 1+1/2*(g ⬝ᵥ x) ≠ 0 := by linarith
  field_simp [den,den']
  ring

def returnGradient {d n} (D : RMat d n) (w ret : Vec d) : Vec n :=
  (gain w ret)⁻¹ • (D.transpose *ᵥ ret)

/-- Recompute the primal metric after appending the free scalar observation.
The extra dual Hessian is 2+z and its mixed derivative is (1-y)g. -/
def augmented {m n} (R : Mat n) (M : Mat m) (J : RMat m n) (g : Vec n) (y z : ℝ) : Mat n :=
  let C : Matrix (Fin m ⊕ Fin 1) (Fin n) ℝ := Matrix.of (Sum.elim J (fun _ i => (1-y)*g i))
  let B : Mat 1 := Matrix.of (fun _ _ => 2+z)
  R+C.transpose*(Matrix.fromBlocks M 0 0 B)⁻¹*C

theorem augmented_eq {m n} (R : Mat n) (M : Mat m) (J : RMat m n) (g : Vec n) (y z : ℝ)
    (unit : IsUnit M.det) (hn : 2+z ≠ 0) :
    augmented R M J g y z =
      SaddleCredit.rowUpdate (R+J.transpose*M⁻¹*J) g ((1-y)^2/(2+z)) := by
  let B : Mat 1 := Matrix.of (fun _ _ => 2+z)
  let I1 : Mat 1 := Matrix.of (fun _ _ => (2+z)⁻¹)
  have eq : B*I1=1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [B,I1,Matrix.mul_apply,hn]
  have inv : (Matrix.fromBlocks M 0 0 B)⁻¹ = Matrix.fromBlocks M⁻¹ 0 0 I1 := by
    apply Matrix.inv_eq_right_inv
    simp [Matrix.fromBlocks_multiply,Matrix.mul_nonsing_inv _ unit,eq,Matrix.fromBlocks_one]
  unfold augmented
  change R+_*((Matrix.fromBlocks M 0 0 B)⁻¹)*_ = _
  rw [inv]
  ext i j
  simp [SaddleCredit.rowUpdate,Matrix.mul_apply,Fintype.sum_sum_type,I1,div_eq_mul_inv]
  ring

/-- The observed row itself supplies the leverage cap and positive volume
credit. Both bounds use the solve in the ordinary stored metric. -/
theorem observed_credit {d m n} (q : Fin d → Quad m) (w ret : Vec d) (v : Vec m)
    (D : RMat d n) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i k,sqNorm k ≤ k ⬝ᵥ ((q i).M *ᵥ k))
    (rank : Function.Injective D.mulVec) (hr : ∀ i,0 ≤ ret i) (hg : 0 < gain w ret) :
    let K := stateK q w v D 169
    let g := returnGradient D w ret
    let s := g ⬝ᵥ (K⁻¹ *ᵥ g)
    0 ≤ s ∧ s ≤ 1/169 ∧
      4*s ≤ 32*((Real.log (SaddleCredit.rowUpdate K g (1/2)).det-Real.log K.det)/2) := by
  intro K g s
  let x := K⁻¹ *ᵥ g
  have unit := SaddleTradingCurvature.state_unit q w v D 169 (by norm_num) hw mass sym lo rank
  have solve : K *ᵥ x=g := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec]
  have simplex : SaddleEpoch.Simplex w := ⟨fun i => (hw i).le,mass⟩
  obtain ⟨F,hF⟩ := SaddleWhiten.whiten _ (mix_sym q w sym) (mix_positive q w simplex lo)
  have e := SaddleTradingCurvature.quad q w v D 169 F (SaddleMovingMetric.inverse_anchor _ _ hF) x
  change x ⬝ᵥ (K *ᵥ x) = _ at e
  rw [solve,dotProduct_comm x g] at e
  have floor : 169*SaddleVertex.energy w (D *ᵥ x) ≤ s := by
    change _ ≤ g ⬝ᵥ x
    linarith [sqNorm_nonneg (F.transpose *ᵥ (mixJac q v D *ᵥ x))]
  have share : ∑ i,(D *ᵥ x) i*ret i = s*gain w ret := by
    change (D *ᵥ x) ⬝ᵥ ret = ((gain w ret)⁻¹ • (D.transpose *ᵥ ret)) ⬝ᵥ x * gain w ret
    rw [smul_dotProduct,smul_eq_mul,dotProduct_comm (D.transpose *ᵥ ret) x,
      Matrix.dotProduct_mulVec x,Matrix.vecMul_transpose]
    field_simp [hg.ne']
  have cap := SaddleCredit.leverage_cap w ret (D *ᵥ x) (gain w ret) s hw hr hg rfl share floor
  have upper : s ≤ 1 := cap.2.trans (by norm_num)
  exact ⟨cap.1,cap.2,SaddleCredit.anchor_payment K g x solve unit.ne_zero cap.1 upper⟩

/-- Instantiate the derivative with the return row and the true vertex
path. All differentiability, symmetry, nonsingularity and sign conditions
follow from state and market hypotheses. -/
theorem observed_first {d m n} (q : Fin d → Quad m) (w dw ret : Vec d) (v k : Vec m)
    (D : RMat d n) (y : ℝ) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i a,sqNorm a ≤ a ⬝ᵥ ((q i).M *ᵥ a))
    (rank : Function.Injective D.mulVec) (hr : ∀ i,0 ≤ ret i) (hg : 0 < gain w ret) :
    let K := fun t : ℝ => stateK q (w+t • dw) (v+t • k) D 169
    let g := returnGradient D w ret
    let x := (K 0)⁻¹ *ᵥ g
    let s := g ⬝ᵥ x
    let A : Mat n := fun i j => deriv (fun t => K t i j) 0
    let z := (dw ⬝ᵥ ret)/gain w ret
    HasDerivAt (SaddleCredit.credit K g y z)
      (((-2*y-z/2)*s-x ⬝ᵥ (A *ᵥ x))/(2*(2+s))) 0 := by
  intro K g x s A z
  have k0 : K 0=stateK q w v D 169 := by simp [K]
  have unit : IsUnit (K 0).det := k0.symm ▸
    SaddleTradingCurvature.state_unit q w v D 169 (by norm_num) hw mass sym lo rank
  apply credit_first
  · intro i j
    have smooth := SaddleSmoothMetric.smooth_entry q w dw v k D 169 0
      (by simpa using fun i => (hw i).ne')
      (by simpa using (SaddlePositive.mixture_unit q w ⟨fun i => (hw i).le,mass⟩ lo).ne_zero) i j
    exact (smooth.differentiableAt (by norm_num)).hasDerivAt
  · exact unit
  · rw [k0]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (SaddleTradingCurvature.state_sym q w v D 169 sym).eq
  · dsimp only [x]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec]
  · dsimp only [x,g]
    rw [k0]
    exact (observed_credit q w ret v D hw mass sym lo rank hr hg).1

/-- The derivative for the ordinary determinant of the augmented block
metric, before any restriction to a retained space. -/
theorem augmented_first {d m n} (q : Fin d → Quad m) (w dw ret : Vec d) (v k : Vec m)
    (D : RMat d n) (y : ℝ) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i a,sqNorm a ≤ a ⬝ᵥ ((q i).M *ᵥ a))
    (rank : Function.Injective D.mulVec) (hr : ∀ i,0 ≤ ret i) (hg : 0 < gain w ret) :
    let W := fun t : ℝ => w+t • dw
    let V := fun t : ℝ => v+t • k
    let K := fun t : ℝ => stateK q (W t) (V t) D 169
    let g := returnGradient D w ret
    let x := (K 0)⁻¹ *ᵥ g
    let s := g ⬝ᵥ x
    let A : Mat n := fun i j => deriv (fun t => K t i j) 0
    let z := (dw ⬝ᵥ ret)/gain w ret
    let full := fun t : ℝ => augmented ((169:ℝ) • barrierM (W t) D) (metricM q (W t))
      (mixJac q (V t) D) g (t*y) (t*z)
    HasDerivAt (fun t => (Real.log (full t).det-Real.log (K t).det)/2)
      (((-2*y-z/2)*s-x ⬝ᵥ (A *ᵥ x))/(2*(2+s))) 0 := by
  intro W V K g x s A z full
  have h := observed_first q w dw ret v k D y hw mass sym lo rank hr hg
  change HasDerivAt (SaddleCredit.credit K g y z) _ 0 at h
  apply h.congr_of_eventuallyEq
  have scalar : Continuous (fun t : ℝ => 2+t*z) := by fun_prop
  have nz := scalar.continuousAt.eventually_ne (x := (0:ℝ)) (by norm_num : 2+0*z ≠ 0)
  have unit := (SaddlePositive.mixture_unit q w ⟨fun i => (hw i).le,mass⟩ lo).ne_zero
  have entries (i j) : DifferentiableAt ℝ (fun t : ℝ => metricM q (W t) i j) 0 := by
    simp only [W,mix_linear,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have hd := SaddleCredit.det_diff (fun t => metricM q (W t)) entries
  have h0 : (metricM q (W 0)).det ≠ 0 := by simpa [W] using unit
  filter_upwards [nz,hd.continuousAt.eventually_ne h0] with t htz htm
  change (Real.log (augmented _ _ _ _ _ _).det-Real.log (K t).det)/2 = _
  rw [augmented_eq _ _ _ _ _ _ (isUnit_iff_ne_zero.mpr htm) htz]
  rfl

/-- Accounting for a rounded round retains one full leverage unit. The
two hypotheses are the pre-rounding anchor and motion bounds of Section 7. -/
theorem rounded_payment_with_credit (eps eta s old loss anchor next rounded : ℝ)
    (small : eps ≤ 1/256) (en : 0 ≤ eta) (budget : eta ≤ eps/1000)
    (anchorGap : old+loss ≤ anchor+eps^2-4*s+32*eta^2)
    (moveGap : anchor-2*eps-(3*s+12*eps^2) ≤ next)
    (perturb : next-eps ≤ rounded) :
    loss+old-rounded+s ≤ 4*eps := by
  have ep : 0 ≤ eps := by linarith
  have le : eta ≤ eps := by linarith
  nlinarith [mul_nonneg ep (sub_nonneg.mpr small),
    mul_nonneg (sub_nonneg.mpr le) (add_nonneg ep en)]

end
end SaddlePhysicalCredit
