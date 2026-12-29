import SaddleMetricSlope
import SaddleProjection
import SaddleObjectiveLine

open Filter Topology SaddleHistory SaddleMetric SaddleStateLine
open scoped BigOperators Matrix
namespace SaddleAffineContact
noncomputable section

def fullMetric {m n} (R : Mat n) (M : Mat m) (J : RMat m n) :=
  R+J.transpose*(M⁻¹*J)

def restrictedMetric {m p n} (Q : RMat m p) (R : Mat n) (M : Mat m) (J : RMat m n) :=
  fullMetric R (Q.transpose*M*Q) (Q.transpose*J)

private theorem split {m p n} (Q : RMat m p) (R : Mat n) (M : Mat m) (J : RMat m n)
    (sym : M.transpose=M) (u : IsUnit M.det) (v : IsUnit (Q.transpose*M*Q).det) :
    let E := M⁻¹*J-Q*((Q.transpose*M*Q)⁻¹*(Q.transpose*J))
    fullMetric R M J = restrictedMetric Q R M J+E.transpose*(M*E) := by
  intro E
  let G := M⁻¹*J
  let W := (Q.transpose*M*Q)⁻¹*(Q.transpose*J)
  have g : M*G=J := by simp only [G,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u,Matrix.one_mul]
  have w : (Q.transpose*M*Q)*W=Q.transpose*J := by
    simp only [W,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ v,Matrix.one_mul]
  have e : Q.transpose*(M*E)=0 := by
    change Q.transpose*(M*(G-Q*W))=0
    rw [Matrix.mul_sub,g,Matrix.mul_sub,← w]
    simp only [Matrix.mul_assoc,sub_self]
  have recov : Q*W+E=G := by change Q*W+(G-Q*W)=G; abel
  have py := SaddleProjection.residual_gram M Q W E sym e
  rw [recov] at py
  have full : G.transpose*(M*G)=J.transpose*G := by
    conv_rhs => rw [← g,Matrix.transpose_mul,sym,Matrix.mul_assoc]
  have small : (Q*W).transpose*(M*(Q*W))=(Q.transpose*J).transpose*W := by
    have sub (B : Mat p) (C : RMat p n) (X : RMat p n) (eq : B*X=C) (bs : B.transpose=B) :
        X.transpose*(B*X)=C.transpose*X := by rw [← eq,Matrix.transpose_mul,bs,Matrix.mul_assoc]
    have bs : (Q.transpose*M*Q).transpose=Q.transpose*M*Q := by
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,sym,Matrix.mul_assoc]
    simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using sub _ _ _ w bs
  rw [full,small] at py
  change R+J.transpose*G = (R+(Q.transpose*J).transpose*W)+_
  rw [py,add_assoc]

private theorem entry_inverse {m} (M : ℝ → Mat m) (h : ∀ i j,DifferentiableAt ℝ (fun t => M t i j) 0)
    (u : IsUnit (M 0).det) (i j : Fin m) :
    DifferentiableAt ℝ (fun t => (M t)⁻¹ i j) 0 := by
  have adj : DifferentiableAt ℝ (fun t => (M t).adjugate i j) 0 := by
    simp only [Matrix.adjugate_apply]
    apply SaddleCredit.det_diff
    intro a b
    by_cases e : a=j
    · subst a; simp [Matrix.updateRow_apply]
    · simpa [Matrix.updateRow_apply,e] using h a b
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  exact ((SaddleCredit.det_diff M h).inv u.ne_zero).mul adj

private theorem mul_reg {m p n} (A : ℝ → RMat m p) (B : ℝ → RMat p n)
    (a : ∀ i j,DifferentiableAt ℝ (fun t => A t i j) 0)
    (b : ∀ i j,DifferentiableAt ℝ (fun t => B t i j) 0) (i j) :
    DifferentiableAt ℝ (fun t => (A t*B t) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum (fun l _ => (a i l).mul (b l j))

/-- The actual inverse solves define both Gram matrices. Containment of
the full lift in the retained column space is imposed only at the anchor.
No whitening or second-derivative estimates enter this identity. -/
theorem log_contact {m p n} (Q : RMat m p) (R : ℝ → Mat n) (M : ℝ → Mat m) (J : ℝ → RMat m n)
    (hr : ∀ i j,DifferentiableAt ℝ (fun t => R t i j) 0)
    (hm : ∀ i j,DifferentiableAt ℝ (fun t => M t i j) 0)
    (hj : ∀ i j,DifferentiableAt ℝ (fun t => J t i j) 0)
    (sym : ∀ᶠ t in 𝓝 0,(M t).transpose=M t)
    (unit : IsUnit (M 0).det) (red : IsUnit (Q.transpose*M 0*Q).det)
    (keep : ∃ W : RMat p n,(M 0)⁻¹*J 0=Q*W)
    (nz : (fullMetric (R 0) (M 0) (J 0)).det ≠ 0) :
    fullMetric (R 0) (M 0) (J 0)=restrictedMetric Q (R 0) (M 0) (J 0) ∧
    deriv (fun t => Real.log (fullMetric (R t) (M t) (J t)).det) 0 =
      deriv (fun t => Real.log (restrictedMetric Q (R t) (M t) (J t)).det) 0 := by
  let A := fun t => Q.transpose*M t*Q
  let C := fun t => Q.transpose*J t
  let E := fun t => (M t)⁻¹*J t-Q*((A t)⁻¹*C t)
  let L := fun t => restrictedMetric Q (R t) (M t) (J t)
  let K := fun t => fullMetric (R t) (M t) (J t)
  have ar := mul_reg (fun t => Q.transpose*M t) (fun _ => Q)
    (mul_reg (fun _ => Q.transpose) M (fun _ _ => differentiableAt_const _) hm) (fun _ _ => differentiableAt_const _)
  have cr := mul_reg (fun _ => Q.transpose) J (fun _ _ => differentiableAt_const _) hj
  have wr := mul_reg (fun t => (A t)⁻¹) C (entry_inverse A ar red) cr
  have er (i j) : DifferentiableAt ℝ (fun t => E t i j) 0 :=
    (mul_reg (fun t => (M t)⁻¹) J (entry_inverse M hm unit) hj i j).sub
      (mul_reg (fun _ => Q) _ (fun _ _ => differentiableAt_const _) wr i j)
  have lr (i j) : DifferentiableAt ℝ (fun t => L t i j) 0 :=
    (hr i j).add (mul_reg (fun t => (C t).transpose) _ (fun i j => cr j i) wr i j)
  obtain ⟨W,hW⟩ := keep
  have eq : C 0=A 0*W := by
    have h := congrArg (fun X : RMat m n => M 0*X) hW
    simp only [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ unit,Matrix.one_mul] at h
    change Q.transpose*J 0=_
    rw [h]; simp only [A,Matrix.mul_assoc]
  have ez : E 0=0 := by
    have solve : (A 0)⁻¹*C 0=W := by rw [eq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ red,Matrix.one_mul]
    change (M 0)⁻¹*J 0-Q*((A 0)⁻¹*C 0)=0
    rw [solve,hW,sub_self]
  have near : ∀ᶠ t in 𝓝 0,K t=L t+(E t).transpose*(M t*E t) := by
    filter_upwards [sym,(SaddleCredit.det_diff M hm).continuousAt.eventually_ne unit.ne_zero,
      (SaddleCredit.det_diff A ar).continuousAt.eventually_ne red.ne_zero] with t hs h1 h2
    exact split Q (R t) (M t) (J t) hs (isUnit_iff_ne_zero.mpr h1) (isUnit_iff_ne_zero.mpr h2)
  have same : K 0=L 0 := by simpa only [ez,Matrix.transpose_zero,Matrix.mul_zero,add_zero] using near.self_of_nhds
  refine ⟨same,?_⟩
  let dL : Mat n := fun i j => deriv (fun t => L t i j) 0
  have dk (i j) : HasDerivAt (fun t => K t i j) (dL i j) 0 := by
    have mr := mul_reg M E hm er
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (er l i).hasDerivAt.mul (mr l j).hasDerivAt)
    have zero : HasDerivAt (fun t => ((E t).transpose*(M t*E t)) i j) 0 0 := by
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,ez,Matrix.zero_apply,Matrix.mul_zero,
        mul_zero,zero_mul,add_zero,Finset.sum_const_zero] using h
    simpa only [add_zero] using (((lr i j).hasDerivAt.add zero).congr_of_eventuallyEq
      (near.mono (fun _ ht => congrArg (fun X : Mat n => X i j) ht)))
  have detD (P : ℝ → Mat n) (hp : ∀ i j,HasDerivAt (fun t => P t i j) (dL i j) 0) :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun (σ : Equiv.Perm (Fin n)) _ =>
      (HasDerivAt.fun_finset_prod (u := Finset.univ) (fun i _ => hp (σ i) i)).const_mul
        ((Equiv.Perm.sign σ : ℤ) : ℝ))
  have d1 := detD K dk
  have d2 := detD L (fun i j => (lr i j).hasDerivAt)
  conv at d1 => arg 1; intro t; rw [← Matrix.det_apply']
  conv at d2 => arg 1; intro t; rw [← Matrix.det_apply']
  have t1 := (d1.log nz).deriv
  have t2 := (d2.log (same ▸ nz)).deriv
  rw [same] at t1
  exact t1.trans t2.symm

/-- Vertex coefficients after restricting the ambient variable to o+Qξ. -/
def restrictQuad {m p} (q : Quad m) (o : Vec m) (Q : RMat m p) : Quad p :=
  ⟨value q o,Q.transpose *ᵥ gradient q o,Q.transpose*q.M*Q⟩

private theorem transfer {m p} (Q : RMat m p) (a : Vec m) (b : Vec p) :
    (Q.transpose *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Q *ᵥ b) := by
  rw [Matrix.mulVec_transpose,Matrix.dotProduct_mulVec]

theorem restrict_value {m p} (q : Quad m) (o : Vec m) (Q : RMat m p) (z : Vec p) :
    value (restrictQuad q o Q) z=value q (o+Q *ᵥ z) := by
  simp only [value,restrictQuad,gradient,← Matrix.mulVec_mulVec,Matrix.mulVec_add,
    transfer,sub_dotProduct,smul_dotProduct,add_dotProduct,dotProduct_add,smul_eq_mul]
  rw [dotProduct_comm z (Q.transpose *ᵥ (q.M *ᵥ (Q *ᵥ z))),transfer,
    dotProduct_comm (q.M *ᵥ (Q *ᵥ z)) (Q *ᵥ z),
    dotProduct_comm (q.M *ᵥ o) (Q *ᵥ z)]
  ring

private theorem grad_simple {m} (q : Quad m) (x : Vec m) (sym : q.M.IsHermitian) :
    gradient q x=q.b-q.M *ᵥ x := by
  have h : q.M.transpose=q.M := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using sym.eq
  ext i
  simp only [gradient,h,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

private theorem restrict_sym {m p} (q : Quad m) (o : Vec m) (Q : RMat m p)
    (sym : q.M.IsHermitian) : (restrictQuad q o Q).M.IsHermitian := by
  simpa only [restrictQuad,Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul Q sym

private theorem restrict_grad {m p} (q : Quad m) (o : Vec m) (Q : RMat m p) (z : Vec p)
    (sym : q.M.IsHermitian) :
    gradient (restrictQuad q o Q) z = Q.transpose *ᵥ gradient q (o+Q *ᵥ z) := by
  rw [grad_simple _ _ (restrict_sym q o Q sym),grad_simple _ _ sym]
  simp only [restrictQuad,grad_simple q o sym,Matrix.mulVec_sub,Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec]
  abel

theorem restrict_metric {d m p} (q : Fin d → Quad m) (o : Vec m) (Q : RMat m p)
    (w : Vec d) :
    metricM (fun i => restrictQuad (q i) o Q) w=Q.transpose*metricM q w*Q := by
  simp only [metricM,restrictQuad,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem restrict_jac {d m p n} (q : Fin d → Quad m) (o : Vec m) (Q : RMat m p)
    (D : RMat d n) (z : Vec p) (sym : ∀ i,(q i).M.IsHermitian) :
    mixJac (fun i => restrictQuad (q i) o Q) z D = Q.transpose*mixJac q (o+Q *ᵥ z) D := by
  simp only [mixJac,← Matrix.mul_assoc]
  congr 1
  ext i j
  rw [Matrix.transpose_apply,restrict_grad _ _ _ _ (sym j)]
  rfl

private theorem restrict_lo {m p} (q : Quad m) (o : Vec m) (Q : RMat m p)
    (expands : ∀ z,sqNorm z ≤ sqNorm (Q *ᵥ z)) (lo : ∀ z,sqNorm z ≤ z ⬝ᵥ (q.M *ᵥ z)) (z : Vec p) :
    sqNorm z ≤ z ⬝ᵥ ((restrictQuad q o Q).M *ᵥ z) := by
  have h := (expands z).trans (lo (Q *ᵥ z))
  simpa only [restrictQuad,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec z Q.transpose,
    Matrix.vecMul_transpose] using h

/-- Exact restriction of the stored vertex arrays. The rectangular basis
is fixed after the trade. Its columns contain the computed lift at the
anchor and may discard it at other points of the line. -/
theorem vertex_contact {d m p n} (q : Fin d → Quad m) (D : RMat d n)
    (w dw : Vec d) (o : Vec m) (Q : RMat m p) (z : Vec p) (lam : ℝ)
    (hw : ∀ i,0<w i) (mass : ∑ i,w i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i v,sqNorm v ≤ v ⬝ᵥ ((q i).M *ᵥ v)) (rank : Function.Injective D.mulVec)
    (hl : 0 < lam) (expands : ∀ x,sqNorm x ≤ sqNorm (Q *ᵥ x))
    (keep : ∃ W : RMat p n,(metricM q w)⁻¹*mixJac q o D=Q*W) :
    let qr := fun i => restrictQuad (q i) o Q
    let K := fun t : ℝ => stateK q (w+t • dw) (o+Q *ᵥ (t • z)) D lam
    let L := fun t : ℝ => stateK qr (w+t • dw) (t • z) D lam
    K 0=L 0 ∧ deriv (fun t => Real.log (K t).det) 0=deriv (fun t => Real.log (L t).det) 0 := by
  intro qr K L
  let R := fun t : ℝ => lam • barrierM (w+t • dw) D
  let M := fun t : ℝ => metricM q (w+t • dw)
  let J := fun t : ℝ => mixJac q (o+Q *ᵥ (t • z)) D
  have hR (i j) : DifferentiableAt ℝ (fun t => R t i j) 0 := by
    have eq (t : ℝ) : R t i j=lam*∑ l,(D l i*((w l+t*dw l)⁻¹)^2)*D l j := by
      dsimp only [R,barrierM,Matrix.smul_apply,smul_eq_mul]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [eq]
    have ne (l) : w l+0*dw l ≠ 0 := by simpa using (hw l).ne'
    fun_prop (disch := solve_by_elim)
  have hM (i j) : DifferentiableAt ℝ (fun t => M t i j) 0 := by
    simp only [M,mix_linear,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; fun_prop
  have hJ (i j) : DifferentiableAt ℝ (fun t => J t i j) 0 := by
    simp only [J,Matrix.mulVec_smul,jac_linear q o (Q *ᵥ z) D _ sym,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]; fun_prop
  have full (t) : K t=fullMetric (R t) (M t) (J t) := by
    simp only [K,R,M,J,stateK,fullMetric,Matrix.mul_assoc]
  have small (t) : L t=restrictedMetric Q (R t) (M t) (J t) := by
    simp only [L,qr,R,M,J,stateK,restrictedMetric,fullMetric,restrict_metric,restrict_jac _ _ _ _ _ sym,
      Matrix.mul_assoc]
  have sx : SaddleEpoch.Simplex w := ⟨fun i => (hw i).le,mass⟩
  have red := SaddlePositive.mixture_unit qr w sx
    (fun i => restrict_lo (q i) o Q expands (lo i))
  change IsUnit (metricM (fun i => restrictQuad (q i) o Q) w).det at red
  rw [restrict_metric] at red
  have unit := SaddlePositive.mixture_unit q w sx lo
  have m0 : M 0=metricM q w := by simp [M]
  have j0 : J 0=mixJac q o D := by simp [J]
  have nz : (fullMetric (R 0) (M 0) (J 0)).det ≠ 0 := by
    rw [← full]; simpa [K] using (SaddleTradingCurvature.state_unit q w o D lam hl hw mass sym lo rank).ne_zero
  simp_rw [full,small]
  apply log_contact Q R M J hR hM hJ _ (m0.symm ▸ unit) _ _ nz
  · exact Filter.Eventually.of_forall (fun t => by
      simpa only [M,Matrix.conjTranspose_eq_transpose_of_trivial] using (mix_sym q (w+t • dw) sym).eq)
  · rwa [m0]
  · rwa [m0,j0]

/-- The complete saddle objective, with its log determinant recomputed
after restriction, has the same anchor value and tangential derivative. -/
theorem objective_contact {d m p n} (q : Fin d → Quad m) (D : RMat d n)
    (w dw : Vec d) (o : Vec m) (Q : RMat m p) (z : Vec p) (lam mu : ℝ)
    (hw : ∀ i,0<w i) (mass : ∑ i,w i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i v,sqNorm v ≤ v ⬝ᵥ ((q i).M *ᵥ v)) (rank : Function.Injective D.mulVec)
    (hl : 0 < lam) (expands : ∀ x,sqNorm x ≤ sqNorm (Q *ᵥ x))
    (keep : ∃ W : RMat p n,(metricM q w)⁻¹*mixJac q o D=Q*W) :
    let qr := fun i => restrictQuad (q i) o Q
    let f := fun t : ℝ => SaddleObjectiveLine.objective q D lam mu (w+t • dw) (o+Q *ᵥ (t • z))
    let g := fun t : ℝ => SaddleObjectiveLine.objective qr D lam mu (w+t • dw) (t • z)
    f 0=g 0 ∧ deriv f 0=deriv g 0 := by
  intro qr f g
  let K := fun t : ℝ => stateK q (w+t • dw) (o+Q *ᵥ (t • z)) D lam
  let L := fun t : ℝ => stateK qr (w+t • dw) (t • z) D lam
  let V := fun t => Real.log (K t).det
  let U := fun t => Real.log (L t).det
  have vc := vertex_contact q D w dw o Q z lam hw mass sym lo rank hl expands keep
  change K 0=L 0 ∧ deriv V 0=deriv U 0 at vc
  have iden (t : ℝ) : f t = g t + (mu/2)*(V t-U t) := by
    simp only [f,g,qr,SaddleObjectiveLine.objective,SaddleObjectiveLine.quadratic,
      restrict_value,V,U,K,L]
    ring
  have sx : SaddleEpoch.Simplex w := ⟨fun i => (hw i).le,mass⟩
  have smooth (qq : Fin d → Quad p) (symm : ∀ i,(qq i).M.IsHermitian)
      (lower : ∀ i v,sqNorm v ≤ v ⬝ᵥ ((qq i).M *ᵥ v)) :=
    SaddleSmoothMetric.smooth qq w dw 0 z D lam 0 (by simpa using fun i => (hw i).ne')
      (by simpa using (SaddlePositive.mixture_unit qq w sx lower).ne_zero)
      (by simpa using (SaddleTradingCurvature.state_unit qq w 0 D lam hl hw mass symm lower rank).ne_zero)
  have sy (i) := restrict_sym (q i) o Q (sym i)
  have lr (i) := restrict_lo (q i) o Q expands (lo i)
  have ud : DifferentiableAt ℝ U 0 := by
    simpa only [U,L,zero_add] using (smooth qr sy lr).differentiableAt (by norm_num)
  have vd : DifferentiableAt ℝ V 0 := by
    have a := SaddleSmoothMetric.smooth q w dw o (Q *ᵥ z) D lam 0
      (by simpa using fun i => (hw i).ne')
      (by simpa using (SaddlePositive.mixture_unit q w sx lo).ne_zero)
      (by simpa using (SaddleTradingCurvature.state_unit q w o D lam hl hw mass sym lo rank).ne_zero)
    simpa only [V,K,Matrix.mulVec_smul] using a.differentiableAt (by norm_num)
  have gd : HasDerivAt g (deriv g 0) 0 := by
    simpa only [g,zero_add] using (SaddleObjectiveLine.regular qr D lam mu w dw 0 z 0 hl
      (by simpa using hw) (by simpa using mass) sy lr rank).1
  have d := (gd.add ((vd.hasDerivAt.sub ud.hasDerivAt).const_mul (mu/2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall iden)
  exact ⟨by simpa only [V,U,vc.1,sub_self,mul_zero,add_zero] using iden 0,
    by simpa only [vc.2,sub_self,mul_zero,add_zero] using d.deriv⟩

/-- Sole varying singular value of the rational graph-basis construction.
t is the exact square root and s its rational upper approximation. -/
theorem graph_stretch (t s delta : ℝ) (unit : 1 ≤ t) (upper : t ≤ s) (err : s ≤ t+delta) :
    let f := t*(1-(t^2-1)/(s*(s+1)))
    1 ≤ f ∧ f ≤ 1+2*delta := by
  intro f
  have pos : 0 < s*(s+1) := mul_pos (by linarith) (by linarith)
  have eq : (f-1)*(s*(s+1))=(t-1)*(s-t)*(s+t+1) := by
    dsimp only [f]
    field_simp [show s ≠ 0 by linarith,show s+1 ≠ 0 by linarith]
    ring
  have lo : 0 ≤ (t-1)*(s-t)*(s+t+1) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have num : (t-1)*(s+t+1) ≤ 2*(s*(s+1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ s+t by linarith),
      mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ s by linarith)]
  constructor
  · by_contra! bad
    nlinarith only [eq,lo,mul_neg_of_neg_of_pos (sub_neg.mpr bad) pos]
  · apply (mul_le_mul_iff_of_pos_right pos).mp
    linarith only [eq,mul_le_mul_of_nonneg_right num (sub_nonneg.mpr upper),
      mul_le_mul_of_nonneg_right (show s-t ≤ delta by linarith) pos.le]

/-- Graph coordinates after moving a largest pivot of the normal last.
The output is split into the first n coordinates and the final scalar. -/
def graphMap {n} (b : Vec n) (s : ℝ) (x : Vec n) : Vec n × ℝ :=
  let v := x-((s*(s+1))⁻¹*(b ⬝ᵥ x)) • b
  (v,-(b ⬝ᵥ v))

/-- The explicit graph map constructed with an upper square-root
approximation is expansive and has distortion at most 1+2δ. -/
theorem graph_bounds {n} (b x : Vec n) (s delta : ℝ)
    (up : Real.sqrt (1+sqNorm b) ≤ s) (err : s ≤ Real.sqrt (1+sqNorm b)+delta) :
    let z := graphMap b s x
    sqNorm x ≤ sqNorm z.1+z.2^2 ∧
      sqNorm z.1+z.2^2 ≤ (1+2*delta)^2*sqNorm x := by
  intro z
  let u := sqNorm b
  let t := Real.sqrt (1+u)
  let c := (s*(s+1))⁻¹
  let w := b ⬝ᵥ x
  let h := 1-2*c*(1+u)+c^2*u*(1+u)
  let f := t*(1-(t^2-1)/(s*(s+1)))
  have un : 0 ≤ u := sqNorm_nonneg _
  have tt : t^2=1+u := Real.sq_sqrt (by positivity)
  have tn : 0 ≤ t := Real.sqrt_nonneg _
  have t1 : 1 ≤ t := by nlinarith
  have dn : 0 ≤ delta := by change t ≤ s at up; change s ≤ t+delta at err; linarith
  have shape := graph_stretch t s delta t1 up err
  change 1 ≤ f ∧ f ≤ 1+2*delta at shape
  have fu : h*u=f^2-1 := by
    dsimp only [h,f,c]; rw [mul_pow,tt]; simp only [add_sub_cancel_left,div_eq_mul_inv]; ring
  have energy : sqNorm z.1+z.2^2=sqNorm x+h*w^2 := by
    dsimp only [z,graphMap,h,w,c,u,sqNorm]
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm x b]; ring
  have cs : w^2 ≤ u*sqNorm x := by
    simpa only [w,u,sqNorm,dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b x
  have xn := sqNorm_nonneg x
  rw [energy]
  by_cases uz : u=0
  · have wz : w^2=0 := by rw [uz,zero_mul] at cs; linarith [sq_nonneg w]
    rw [wz,mul_zero,add_zero]
    exact ⟨le_rfl,by nlinarith [mul_nonneg xn dn,mul_nonneg xn (sq_nonneg delta)]⟩
  have hn : 0 ≤ h := by
    by_contra! neg
    nlinarith only [fu,mul_neg_of_neg_of_pos neg (lt_of_le_of_ne un (Ne.symm uz)),
      mul_nonneg (sub_nonneg.mpr shape.1) (show 0 ≤ f+1 by linarith [shape.1])]
  refine ⟨by linarith [mul_nonneg hn (sq_nonneg w)],?_⟩
  have lim := pow_le_pow_left₀ (show 0 ≤ f by linarith [shape.1]) shape.2 2
  calc sqNorm x+h*w^2 ≤ sqNorm x+h*(u*sqNorm x) :=
         add_le_add_left (mul_le_mul_of_nonneg_left cs hn) _
       _ = f^2*sqNorm x := by rw [← mul_assoc h u,fu]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right lim xn

/-- Exact equality of ranges, so every retained lift has a coordinate
preimage. This holds even when the unit normal is irrational. -/
theorem graph_range {n} (b : Vec n) (s : ℝ) (up : Real.sqrt (1+sqNorm b) ≤ s) :
    Set.range (graphMap b s) = {z | b ⬝ᵥ z.1 + z.2=0} := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    simp [graphMap]
  · intro h
    change b ⬝ᵥ z.1+z.2=0 at h
    let c := (s*(s+1))⁻¹
    have us := sqNorm_nonneg b
    have t0 := Real.sqrt_nonneg (1+sqNorm b)
    have bound := pow_le_pow_left₀ t0 up 2
    rw [Real.sq_sqrt (by positivity)] at bound
    have sn := t0.trans up
    have nz : 1-c*sqNorm b ≠ 0 := by
      intro bad
      dsimp only [c] at bad
      field_simp [show s ≠ 0 by intro hs; rw [hs] at bound; linarith,
        show s+1 ≠ 0 by linarith] at bad
      nlinarith
    let a := c*(b ⬝ᵥ z.1)/(1-c*sqNorm b)
    use z.1+a • b
    have cancel : c*(b ⬝ᵥ (z.1+a • b))=a := by
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
      change c*((b ⬝ᵥ z.1)+a*sqNorm b)=a
      dsimp only [a]; field_simp [nz]; ring
    change (z.1+a • b-(c*(b ⬝ᵥ (z.1+a • b))) • b,_) = z
    apply Prod.ext
    · change z.1+a • b-(c*(b ⬝ᵥ (z.1+a • b))) • b=z.1
      rw [cancel,add_sub_cancel_right]
    · change -(b ⬝ᵥ (z.1+a • b-(c*(b ⬝ᵥ (z.1+a • b))) • b))=z.2
      rw [cancel,add_sub_cancel_right]; linarith

/-- Across an epoch the accumulated stretch remains an absolute constant
even with an additive perturbation at every coordinate rounding. -/
theorem epoch_stretch (T : ℕ) (delta B theta : ℝ) (dn : 0 ≤ delta)
    (budget : 16*(T:ℝ)*delta ≤ 1) (bp : 0 ≤ B) (tn : 0 ≤ theta) (m : ℕ → ℝ)
    (init : m 0 ≤ B) (step : ∀ j < T,m (j+1) ≤ (1+2*delta)^2*max (m j) B+theta)
    (j : ℕ) (hj : j ≤ T) : m j ≤ Real.exp (1/4)*(B+j*theta) := by
  let c := (1+2*delta)^2
  have c1 : 1 ≤ c := by dsimp [c]; nlinarith [sq_nonneg delta]
  have growth (i : ℕ) (hi : i ≤ T) : m i ≤ c^i*(B+i*theta) := by
    induction i with
    | zero => simpa using init
    | succ i ih =>
      have ih' := ih (Nat.le_of_succ_le hi)
      have cc : 1 ≤ c^i := one_le_pow₀ c1
      have fac : 0 ≤ (i:ℝ)*theta := by positivity
      have b : B ≤ c^i*(B+i*theta) := by nlinarith [mul_nonneg (sub_nonneg.mpr cc) (add_nonneg bp fac)]
      have main := mul_le_mul_of_nonneg_left (max_le ih' b) (show 0 ≤ c by linarith)
      have extra := mul_le_mul_of_nonneg_right (one_le_pow₀ c1 (n := i+1)) tn
      have s := step i (Nat.lt_of_succ_le hi)
      change m (i+1) ≤ c*max (m i) B+theta at s
      rw [pow_succ] at extra ⊢
      push_cast
      linarith
  have e : 1+2*delta ≤ Real.exp (2*delta) := by simpa [add_comm] using Real.add_one_le_exp (2*delta)
  have d : c^j ≤ Real.exp (1/4) := by
    change ((1+2*delta)^2)^j ≤ _
    rw [← pow_mul]
    have a := pow_le_pow_left₀ (show 0 ≤ 1+2*delta by positivity) e (2*j)
    rw [← Real.exp_nat_mul] at a
    apply a.trans
    apply Real.exp_le_exp.mpr
    push_cast
    have bound := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ T by exact_mod_cast hj) dn
    linarith
  exact (growth j hj).trans (mul_le_mul_of_nonneg_right d (by positivity))

end
end SaddleAffineContact
