import SaddlePhysicalCredit

open Filter Topology SaddleHistory SaddleMetric SaddleStateLine
open scoped BigOperators Matrix
namespace SaddleMetricSlope
noncomputable section

private theorem dot_deriv {m} {b u : ℝ → Vec m} {db du : Vec m}
    (hb : ∀ i,HasDerivAt (fun t => b t i) (db i) 0)
    (hu : ∀ i,HasDerivAt (fun t => u t i) (du i) 0) :
    HasDerivAt (fun t => b t ⬝ᵥ u t) (db ⬝ᵥ u 0 + b 0 ⬝ᵥ du) 0 := by
  simpa only [dotProduct,Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hb i).mul (hu i))

/-- Differentiate a quadratic inverse solve with moving matrix and moving
right hand side. Only the inverse at the anchor occurs in the derivative. -/
theorem inverse_pencil {m} (M N : Mat m) (b c : Vec m) (unit : IsUnit M.det)
    (sym : M.transpose=M) :
    let j := M⁻¹ *ᵥ b
    HasDerivAt (fun t : ℝ => (b+t • c) ⬝ᵥ ((M+t • N)⁻¹ *ᵥ (b+t • c)))
      (2*(c ⬝ᵥ j)-j ⬝ᵥ (N *ᵥ j)) 0 := by
  intro j
  let A := fun t : ℝ => M+t • N
  let B := fun t : ℝ => b+t • c
  have a0 : A 0=M := by simp [A]
  have b0 : B 0=b := by simp [B]
  have da (i l) : HasDerivAt (fun t => A t i l) (N i l) 0 := by
    simpa only [zero_add,one_mul] using (hasDerivAt_const 0 (M i l)).add ((hasDerivAt_id (0:ℝ)).mul_const (N i l))
  have db (i) : HasDerivAt (fun t => B t i) (c i) 0 := by
    simpa only [zero_add,one_mul] using (hasDerivAt_const 0 (b i)).add ((hasDerivAt_id (0:ℝ)).mul_const (c i))
  have nz : (A 0).det ≠ 0 := a0.symm ▸ unit.ne_zero
  have localSolve := SaddleCredit.local_solve A
  obtain ⟨u,hu,su⟩ := localSolve b (fun i l => (da i l).differentiableAt) nz
  obtain ⟨v,hv,sv⟩ := localSolve c (fun i l => (da i l).differentiableAt) nz
  let J := fun t : ℝ => u t+t • v t
  let dj : Vec m := fun i => deriv (fun t => J t i) 0
  have djreg (i) : HasDerivAt (fun t => J t i) (dj i) 0 :=
    ((hu i).add (differentiableAt_id.mul (hv i))).hasDerivAt
  have sj : ∀ᶠ t in 𝓝 0, A t *ᵥ J t=B t := by
    filter_upwards [su,sv] with t h k
    simp only [J,B,Matrix.mulVec_add,Matrix.mulVec_smul,h,k]
  have solve : M *ᵥ J 0=b := by simpa only [a0,b0] using sj.self_of_nhds
  have at0 : J 0=j := by
    have h := congrArg (fun a => M⁻¹ *ᵥ a) solve
    simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec] using h
  have rows : N *ᵥ j + M *ᵥ dj = c := by
    funext i
    have d := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (da i l).mul (djreg l))
    have eq : (fun t => ∑ l,A t i l*J t l) =ᶠ[𝓝 0] (fun t => B t i) :=
      sj.mono (fun _ ht => congrFun ht i)
    simpa only [Matrix.mulVec,dotProduct,Pi.add_apply,Finset.sum_add_distrib,at0,a0] using
      (d.congr_of_eventuallyEq eq.symm).unique (db i)
  have h := congrArg (fun a => j ⬝ᵥ a) rows
  dsimp only at h
  rw [dotProduct_add,Matrix.dotProduct_mulVec j M,← Matrix.mulVec_transpose,sym,← at0,solve,at0,
    dotProduct_comm j c] at h
  have hd := SaddleCredit.det_diff A (fun i l => (da i l).differentiableAt)
  have eq : (fun t => B t ⬝ᵥ ((A t)⁻¹ *ᵥ B t)) =ᶠ[𝓝 0] (fun t => B t ⬝ᵥ J t) := by
    filter_upwards [sj,hd.continuousAt.eventually_ne nz] with t ht hn
    conv_lhs => arg 2; rw [← ht,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  apply ((dot_deriv db djreg).congr_of_eventuallyEq eq).congr_deriv
  rw [at0,b0]
  linarith

private theorem barrier_first {d} (w dw a : Vec d) (hw : ∀ i,0 < w i) :
    HasDerivAt (fun t : ℝ => SaddleVertex.energy (w+t • dw) a)
      (∑ i,-2*(dw i/w i)*(a i/w i)^2) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have den := (hasDerivAt_const 0 (w i)).add ((hasDerivAt_id (0:ℝ)).mul_const (dw i))
  have dd := ((hasDerivAt_const 0 (a i)).div den (by simpa using (hw i).ne')).pow 2
  apply dd.congr_deriv
  simp
  field_simp [(hw i).ne']

/-- Contraction of the derivative of the actual stored metric in a fixed
primal direction. The three terms are the barrier, mixed and dual-metric
changes. Primal and dual dimensions may differ. -/
theorem contracted {d m n} (q : Fin d → Quad m) (D : RMat d n) (w dw : Vec d)
    (v k : Vec m) (x : Vec n) (lam : ℝ) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i a,sqNorm a ≤ a ⬝ᵥ ((q i).M *ᵥ a)) :
    let j := (metricM q w)⁻¹ *ᵥ (mixJac q v D *ᵥ x)
    let a := D *ᵥ x
    HasDerivAt (fun t : ℝ => x ⬝ᵥ (stateK q (w+t • dw) (v+t • k) D lam *ᵥ x))
      (lam*(∑ i,-2*(dw i/w i)*(a i/w i)^2) -
        2*((slopeJac q k D *ᵥ x) ⬝ᵥ j) - j ⬝ᵥ (metricM q dw *ᵥ j)) 0 := by
  intro j a
  let b := mixJac q v D *ᵥ x
  let c := -(slopeJac q k D *ᵥ x)
  have unit := SaddlePositive.mixture_unit q w ⟨fun i => (hw i).le,mass⟩ lo
  have sm := (mix_sym q w sym).eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at sm
  have inv := inverse_pencil (metricM q w) (metricM q dw) b c unit sm
  have d := ((barrier_first w dw a hw).const_mul lam).add inv
  have eq (t : ℝ) : x ⬝ᵥ (stateK q (w+t • dw) (v+t • k) D lam *ᵥ x) =
      lam*SaddleVertex.energy (w+t • dw) a +
      (b+t • c) ⬝ᵥ ((metricM q w+t • metricM q dw)⁻¹ *ᵥ (b+t • c)) := by
    simp only [stateK,Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,
      smul_eq_mul,bar_energy,a,add_right_inj,← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec x (mixJac q (v+t • k) D).transpose,Matrix.vecMul_transpose,
      jac_linear q v k D t sym,mix_linear,Matrix.sub_mulVec,Matrix.smul_mulVec]
    simp only [b,c,smul_neg,sub_eq_add_neg]
  apply (d.congr_of_eventuallyEq (Filter.Eventually.of_forall eq)).congr_deriv
  dsimp only [b,c,j]
  rw [neg_dotProduct]
  ring

private theorem mix_form {d m} (q : Fin d → Quad m) (w : Vec d) (v : Vec m) :
    v ⬝ᵥ (metricM q w *ᵥ v) = ∑ i,w i*(v ⬝ᵥ ((q i).M *ᵥ v)) := by
  simp only [metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]

private theorem weighted_bound {d} (p u : Vec d) (a : ℝ) (hp : ∀ i,0 ≤ p i)
    (hu : ∀ i,|u i| ≤ a) : |∑ i,u i*p i| ≤ a*∑ i,p i := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    rw [abs_mul,abs_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_right (hu i) (hp i))

/-- Young's inequality applied to the actual vertex forms controls the two
mixed derivative terms. This bound costs no factor of the dimension. -/
theorem mixed_bound {d m n} (q : Fin d → Quad m) (D : RMat d n) (w : Vec d)
    (x : Vec n) (j k : Vec m) (b : ℝ) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i z,sqNorm z ≤ z ⬝ᵥ ((q i).M *ᵥ z))
    (hb : 0 ≤ b) (size : k ⬝ᵥ (metricM q w *ᵥ k) ≤ 169*b^2) :
    |2*((slopeJac q k D *ᵥ x) ⬝ᵥ j)| ≤ b*(169*SaddleVertex.energy w (D *ᵥ x)+
      j ⬝ᵥ (metricM q w *ᵥ j)) := by
  let a := fun i => (D *ᵥ x) i/w i
  let P := SaddleVertex.energy w (D *ᵥ x)
  let U := metricM q (fun i => w i*a i) *ᵥ k
  have pos (i) (z) := (sqNorm_nonneg z).trans (lo i z)
  have col : slopeJac q k D *ᵥ x=U := by
    rw [slopeJac,← Matrix.mulVec_mulVec]
    ext l
    have e (i) : w i*a i=(D *ᵥ x) i := by dsimp [a]; field_simp [(hw i).ne']
    simp only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,
      U,metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,e]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [col,dotProduct_comm U j]
  by_cases bz : b=0
  · have kz : k=0 := by
      by_contra nz
      have p := mix_positive q w ⟨fun i => (hw i).le,mass⟩ lo k nz
      rw [bz] at size
      linarith
    simp [U,kz,bz]
  have pp : 0 ≤ P := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have sq (i) : (a i)^2 ≤ P := Finset.single_le_sum
    (s := Finset.univ) (fun l _ => sq_nonneg (a l)) (Finset.mem_univ i)
  have upper : ∑ i,w i*(a i)^2*(k ⬝ᵥ ((q i).M *ᵥ k)) ≤ P*(169*b^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left size pp)
    rw [mix_form,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (sq i) (mul_nonneg (hw i).le (pos i k))
    linarith only [h]
  have sides (t : ℝ) := SaddleLocalSlope.weighted_square q w a (t • j) k pos sym (fun i => (hw i).le)
  have side (t : ℝ) : 2*(t*(j ⬝ᵥ U))-t*(t*(j ⬝ᵥ (metricM q w *ᵥ j))) ≤ P*(169*b^2) := by
    simpa only [U,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] using
      (sides t).trans upper
  change |2*(j ⬝ᵥ U)| ≤ b*(169*P+_)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left (a := b) _ (lt_of_le_of_ne hb (Ne.symm bz))
    linarith only [side (-b)]
  · apply le_of_mul_le_mul_left (a := b) _ (lt_of_le_of_ne hb (Ne.symm bz))
    linarith only [side b]

/-- Bound the contraction of the entrywise derivative of the ordinary
metric. Here a bounds relative weight change and 13 b bounds dual speed. -/
theorem slope_bound {d m n} (q : Fin d → Quad m) (D : RMat d n) (w dw : Vec d)
    (v k : Vec m) (x : Vec n) (a b : ℝ) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i z,sqNorm z ≤ z ⬝ᵥ ((q i).M *ᵥ z))
    (ha : 0 ≤ a) (hab : ∀ i, |dw i/w i| ≤ a) (hb : 0 ≤ b)
    (hk : k ⬝ᵥ (metricM q w *ᵥ k) ≤ 169*b^2) :
    let K := fun t : ℝ => stateK q (w+t • dw) (v+t • k) D 169
    let A : Mat n := fun i j => deriv (fun t => K t i j) 0
    |x ⬝ᵥ (A *ᵥ x)| ≤ (2*a+b)*(x ⬝ᵥ (K 0 *ᵥ x)) := by
  intro K A
  let j := (metricM q w)⁻¹ *ᵥ (mixJac q v D *ᵥ x)
  let P := SaddleVertex.energy w (D *ᵥ x)
  let B := j ⬝ᵥ (metricM q w *ᵥ j)
  let e := fun i => dw i/w i
  let p := fun i => ((D *ᵥ x) i/w i)^2
  let bar := ∑ i,-2*e i*p i
  let mix := 2*((slopeJac q k D *ᵥ x) ⬝ᵥ j)
  let dm := j ⬝ᵥ (metricM q dw *ᵥ j)
  have unit := SaddlePositive.mixture_unit q w ⟨fun i => (hw i).le,mass⟩ lo
  have solve : metricM q w *ᵥ j = mixJac q v D *ᵥ x := by
    dsimp [j]; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec]
  have energy : x ⬝ᵥ (K 0 *ᵥ x)=169*P+B := by
    simp only [K,zero_smul,add_zero,stateK,Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,
      dotProduct_smul,smul_eq_mul,bar_energy,← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec x (mixJac q v D).transpose,Matrix.vecMul_transpose]
    dsimp only [B]; rw [solve,dotProduct_comm j]
  have regs (i l) : HasDerivAt (fun t => K t i l) (A i l) 0 := by
    have s := SaddleSmoothMetric.smooth_entry q w dw v k D 169 0
      (by simpa using fun i => (hw i).ne') (by simpa using unit.ne_zero) i l
    exact (s.differentiableAt (by norm_num)).hasDerivAt
  have diff : HasDerivAt (fun t => x ⬝ᵥ (K t *ᵥ x)) (x ⬝ᵥ (A *ᵥ x)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (regs i l).mul_const (x l))).const_mul (x i))
  have eq : x ⬝ᵥ (A *ᵥ x) = 169*bar-mix-dm :=
    diff.unique (contracted q D w dw v k x 169 hw mass sym lo)
  have mb := mixed_bound q D w x j k b hw mass sym lo hb hk
  change |mix| ≤ b*(169*P+B) at mb
  have bb := weighted_bound p e a (fun i => sq_nonneg _) hab
  have be : bar = -2*∑ i,e i*p i := by
    dsimp only [bar]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have barBound : |bar| ≤ 2*a*P := by rw [be,abs_mul]; norm_num; change _ ≤ 2*a*∑ i,p i; linarith
  let f := fun i => w i*(j ⬝ᵥ ((q i).M *ᵥ j))
  have fp (i) : 0 ≤ f i := mul_nonneg (hw i).le ((sqNorm_nonneg j).trans (lo i j))
  have Bsum : B=∑ i,f i := mix_form q w j
  have Bpos := (Finset.sum_nonneg (s := Finset.univ) (fun i _ => fp i))
  rw [← Bsum] at Bpos
  have dmEq : dm=∑ i,e i*f i := by
    dsimp only [dm]; rw [mix_form]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [e,f]; field_simp [(hw i).ne']
  have dmBound := weighted_bound f e a fp hab
  rw [← dmEq,← Bsum] at dmBound
  rw [eq,energy]
  have tri := abs_sub (169*bar-mix) dm
  have tri2 := abs_sub (169*bar) mix
  rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (169:ℝ))] at tri2
  linarith [mul_nonneg ha Bpos]

open SaddlePhysicalCredit

def creditLine {d m n} (q : Fin d → Quad m) (D : RMat d n) (w dw ret : Vec d)
    (v k : Vec m) (y t : ℝ) :=
  let W := w+t • dw
  let V := v+t • k
  let z := (dw ⬝ᵥ ret)/gain w ret
  let full := augmented ((169:ℝ) • barrierM W D) (metricM q W)
    (mixJac q V D) (returnGradient D w ret) (t*y) (t*z)
  (Real.log full.det-Real.log (stateK q W V D 169).det)/2

/-- Bound the actual first variation of the observed volume credit at an
arbitrary joint velocity, before restriction to the retained space. -/
theorem credit_bound {d m n} (q : Fin d → Quad m) (D : RMat d n) (w dw ret : Vec d)
    (v k : Vec m) (y a b : ℝ) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i z,sqNorm z ≤ z ⬝ᵥ ((q i).M *ᵥ z))
    (rank : Function.Injective D.mulVec) (hr : ∀ i,0 ≤ ret i) (hg : 0 < gain w ret)
    (ha : 0 ≤ a) (hab : ∀ i,|dw i/w i| ≤ a) (hb : 0 ≤ b)
    (hk : k ⬝ᵥ (metricM q w *ᵥ k) ≤ 169*b^2) :
    let g := returnGradient D w ret
    let s := g ⬝ᵥ ((stateK q w v D 169)⁻¹ *ᵥ g)
    let z := (dw ⬝ᵥ ret)/gain w ret
    |deriv (creditLine q D w dw ret v k y) 0| ≤ s*(|2*y+z/2|+2*a+b)/4 := by
  intro g s z
  let K := fun t : ℝ => stateK q (w+t • dw) (v+t • k) D 169
  let x := (stateK q w v D 169)⁻¹ *ᵥ g
  let A : Mat n := fun i j => deriv (fun t => K t i j) 0
  have h0 : K 0=stateK q w v D 169 := by simp [K]
  have hd := (augmented_first q w dw ret v k D y hw mass sym lo rank hr hg).deriv
  change deriv (creditLine q D w dw ret v k y) 0 =
    ((-2*y-z/2)*(g ⬝ᵥ ((K 0)⁻¹ *ᵥ g))-((K 0)⁻¹ *ᵥ g) ⬝ᵥ (A *ᵥ ((K 0)⁻¹ *ᵥ g)))/
      (2*(2+g ⬝ᵥ ((K 0)⁻¹ *ᵥ g))) at hd
  rw [h0] at hd
  change _ = ((-2*y-z/2)*s-x ⬝ᵥ (A *ᵥ x))/(2*(2+s)) at hd
  have unit := SaddleTradingCurvature.state_unit q w v D 169 (by norm_num) hw mass sym lo rank
  have solve : K 0 *ᵥ x=g := by
    dsimp only [x]; rw [h0,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec]
  have bound := slope_bound q D w dw v k x a b hw mass sym lo ha hab hb hk
  change |x ⬝ᵥ (A *ᵥ x)| ≤ (2*a+b)*(x ⬝ᵥ (K 0 *ᵥ x)) at bound
  rw [solve,dotProduct_comm x g] at bound
  change _ ≤ (2*a+b)*s at bound
  have sn : 0 ≤ s := (observed_credit q w ret v D hw mass sym lo rank hr hg).1
  have tr := abs_sub ((-2*y-z/2)*s) (x ⬝ᵥ (A *ᵥ x))
  rw [abs_mul,abs_of_nonneg sn,show -2*y-z/2= -(2*y+z/2) by ring,abs_neg] at tr
  rw [hd,abs_div,abs_of_pos (by linarith : 0 < 2*(2+s)),div_le_iff₀ (by linarith)]
  rw [show -2*y-z/2= -(2*y+z/2) by ring]
  nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ |2*y+z/2|+2*a+b by positivity)]

private theorem gain_move {d} (w dw ret : Vec d) (hw : ∀ i,0 < w i)
    (hr : ∀ i,0 ≤ ret i) (hg : 0 < gain w ret) (a : ℝ) (hab : ∀ i,|dw i/w i| ≤ a) :
    |(dw ⬝ᵥ ret)/gain w ret| ≤ a := by
  have h := weighted_bound (fun i => w i*ret i) (fun i => dw i/w i) a
    (fun i => mul_nonneg (hw i).le (hr i)) hab
  have e (i) : dw i/w i*(w i*ret i)=dw i*ret i := by field_simp [(hw i).ne']
  simp only [e] at h
  rwa [abs_div,abs_of_pos hg,div_le_iff₀ hg]

/-- The exact lifted credit bound of Section 4. The lift and radius are
computed from the original metric and the current observed return. -/
theorem lifted_sharp {d m n} (q : Fin d → Quad m) (D : RMat d n) (w ret : Vec d)
    (v : Vec m) (h : Vec n) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i u,sqNorm u ≤ u ⬝ᵥ ((q i).M *ᵥ u))
    (rank : Function.Injective D.mulVec) (hr : ∀ i,0 ≤ ret i) (hg : 0 < gain w ret) :
    let K := stateK q w v D 169
    let g := returnGradient D w ret
    let s := g ⬝ᵥ (K⁻¹ *ᵥ g)
    let dw := D *ᵥ h
    let k := (metricM q w)⁻¹ *ᵥ (mixJac q v D *ᵥ h)
    let z := (dw ⬝ᵥ ret)/gain w ret
    let r := Real.sqrt (h ⬝ᵥ (K *ᵥ h)+z^2/2)
    |deriv (creditLine q D w dw ret v k (z/2)) 0| ≤ (Real.sqrt 53/8)*s*r/13 := by
  intro K g s dw k z r
  let P := SaddleVertex.energy w dw
  let B := k ⬝ᵥ (metricM q w *ᵥ k)
  let a := Real.sqrt P
  let b := Real.sqrt B/13
  have pp : 0 ≤ P := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have bp : 0 ≤ B := by
    rw [show B= _ from (mix_form q w k)]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le ((sqNorm_nonneg k).trans (lo i k)))
  have aa : a^2=P := Real.sq_sqrt pp
  have bb : 169*b^2=B := by dsimp only [b]; nlinarith [Real.sq_sqrt bp]
  have an : 0 ≤ a := Real.sqrt_nonneg _
  have bn : 0 ≤ b := by dsimp only [b]; positivity
  have hab (i) : |dw i/w i| ≤ a := by
    have sq : (dw i/w i)^2 ≤ P := Finset.single_le_sum (s := Finset.univ)
      (fun l _ => sq_nonneg (dw l/w l)) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (sq.trans_eq aa.symm) an
  have hz := gain_move w dw ret hw hr hg a hab
  change |z| ≤ a at hz
  have unit := SaddlePositive.mixture_unit q w ⟨fun i => (hw i).le,mass⟩ lo
  have solve : metricM q w *ᵥ k=mixJac q v D *ᵥ h := by
    dsimp only [k]; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec]
  have energy : h ⬝ᵥ (K *ᵥ h)=169*P+B := by
    simp only [K,stateK,Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,dotProduct_smul,
      smul_eq_mul,bar_energy,← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec h (mixJac q v D).transpose,Matrix.vecMul_transpose]
    dsimp only [B]; rw [solve,dotProduct_comm k]
  have rr : r^2=169*P+B+z^2/2 := by dsimp only [r]; rw [energy,Real.sq_sqrt (by positivity)]
  have cs : (13*(7*a+2*b))^2 ≤ (Real.sqrt 53*r)^2 := by
    rw [mul_pow (Real.sqrt 53),Real.sq_sqrt (by norm_num),rr,← aa,← bb]
    nlinarith [sq_nonneg (2*a-7*b),sq_nonneg z]
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  have bound : 13*(7*a+2*b) ≤ Real.sqrt 53*r :=
    le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity) cs
  have d := credit_bound q D w dw ret v k (z/2) a b hw mass sym lo rank hr hg an hab bn bb.ge
  change _ ≤ s*(|2*(z/2)+z/2|+2*a+b)/4 at d
  rw [show 2*(z/2)+z/2=(3/2:ℝ)*z by ring,abs_mul,abs_of_pos (by norm_num : 0 < (3/2:ℝ))] at d
  have sn : 0 ≤ s := (observed_credit q w ret v D hw mass sym lo rank hr hg).1
  linarith only [d,mul_le_mul_of_nonneg_left hz sn,mul_le_mul_of_nonneg_left bound sn]

/-- Complementary pure-dual credit bound, including motion in the new
scalar dual coordinate. -/
theorem pure_sharp {d m n} (q : Fin d → Quad m) (D : RMat d n) (w ret : Vec d)
    (v k : Vec m) (y : ℝ) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i u,sqNorm u ≤ u ⬝ᵥ ((q i).M *ᵥ u))
    (rank : Function.Injective D.mulVec) (hr : ∀ i,0 ≤ ret i) (hg : 0 < gain w ret) :
    let g := returnGradient D w ret
    let s := g ⬝ᵥ ((stateK q w v D 169)⁻¹ *ᵥ g)
    let r := Real.sqrt (k ⬝ᵥ (metricM q w *ᵥ k)+2*y^2)
    |deriv (creditLine q D w 0 ret v k y) 0| ≤ Real.sqrt (2+1/169)*s*r/4 := by
  intro g s r
  let B := k ⬝ᵥ (metricM q w *ᵥ k)
  let u := Real.sqrt B
  have bp : 0 ≤ B := by
    rw [show B= _ from (mix_form q w k)]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le ((sqNorm_nonneg k).trans (lo i k)))
  have uu : u^2=B := Real.sq_sqrt bp
  have un : 0 ≤ u := Real.sqrt_nonneg _
  have rr : r^2=B+2*y^2 := Real.sq_sqrt (by positivity : 0 ≤ B+2*y^2)
  have rn : 0 ≤ r := Real.sqrt_nonneg _
  have sn : 0 ≤ s := (observed_credit q w ret v D hw mass sym lo rank hr hg).1
  have d := credit_bound q D w 0 ret v k y 0 (u/13) hw mass sym lo rank hr hg
    (by norm_num) (by simp) (by positivity) (by change B ≤ _; nlinarith only [uu])
  simp only [zero_dotProduct,zero_div,add_zero,mul_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at d
  have cs : (2*|y|+u/13)^2 ≤ (Real.sqrt (2+1/169)*r)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),rr,← uu,← sq_abs y]
    nlinarith only [sq_nonneg (13*u-|y|)]
  have bound := le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) rn) cs
  change _ ≤ s*(2*|y|+u/13)/4 at d
  linarith only [d,mul_le_mul_of_nonneg_left bound sn]

/-- Quantitative local payment after approximate restriction and rounding.
The pre-update leverage is s. The motion bound uses the lifted credit
coefficient one, which follows from sqrt 53 / 8 < 1. -/
theorem retained_payment (s eps eta old loss anchor rounded : ℝ) (sn : 0 ≤ s)
    (cap : s ≤ 1/169) (en : 0 ≤ eps) (small : eps ≤ 1/256) (hn : 0 ≤ eta)
    (budget : eta ≤ eps/1000)
    (anchorGap : old+loss ≤ anchor+eps^2-16*Real.log (1+s/2)+32*eta^2)
    (motion : anchor-3*eps-(Real.sqrt s+32*s/13+2*eps)^2 ≤ rounded) :
    loss+old-rounded+(13/2)*s ≤ 4*eps := by
  let u := Real.sqrt s
  have un : 0 ≤ u := Real.sqrt_nonneg _
  have uu : u^2=s := Real.sq_sqrt sn
  have uc : u ≤ 1/13 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by norm_num)
    rw [uu]; linarith
  have beta : u+32*s/13 ≤ (6/5)*u := by
    nlinarith [mul_le_mul_of_nonneg_left uc un]
  have move := pow_le_pow_left₀ (show 0 ≤ u+32*s/13+2*eps by positivity)
    (add_le_add_right beta (2*eps)) 2
  have cross := mul_le_mul_of_nonneg_right uc en
  have pos : 0 < 1+s/2 := by linarith
  have log := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at log
  have low : (159/20)*s ≤ 16*(1-(1+s/2)⁻¹) := by
    apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [show 16*(1-(1+s/2)⁻¹)*(1+s/2)=16*((1+s/2)-1) by field_simp [pos.ne']]
    nlinarith [mul_le_mul_of_nonneg_left cap sn]
  have eta2 := pow_le_pow_left₀ hn budget 2
  change anchor-3*eps-(u+32*s/13+2*eps)^2 ≤ rounded at motion
  nlinarith only [anchorGap,motion,move,cross,uu,low,log,eta2,
    mul_le_mul_of_nonneg_left small en,sn,en]

end
end SaddleMetricSlope
