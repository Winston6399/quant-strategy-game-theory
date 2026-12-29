import SaddleSmoothMetric
import SaddleTradingCurvature

open scoped BigOperators Matrix
open Filter Topology SaddleHistory SaddleTransport SaddleMetric SaddleStateLine SaddleLogDet
namespace SaddleObjectiveLine
noncomputable section

/-- Scalar second derivatives used below have ordinary derivative witnesses. -/
private theorem from_smooth (f : ℝ → ℝ) (h : ContDiffAt ℝ 2 f 0) :
    Jet f (f 0) (deriv f 0) (deriv (deriv f) 0) := by
  obtain ⟨df,⟨U,mem,localD⟩,smoothD⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp h
  let g := fun x => df x 1
  have near : ∀ᶠ x in 𝓝 0, HasDerivAt f (g x) x := by
    filter_upwards [mem] with x hx
    exact (localD x hx).hasDerivAt
  have sg : ContDiffAt ℝ 1 g 0 := by dsimp [g]; fun_prop
  have eq : deriv f =ᶠ[𝓝 0] g := near.mono (fun _ hd => hd.deriv)
  refine ⟨rfl,g,near,eq.self_of_nhds.symm,?_⟩
  rw [eq.deriv_eq]
  exact (sg.differentiableAt (by norm_num)).hasDerivAt

def quadratic {d m} (q : Fin d → Quad m) (w : Vec d) (v : Vec m) :=
  ∑ i, w i*value (q i) v

private theorem quad_jet {d m} (q : Fin d → Quad m) (w dw : Vec d) (v k : Vec m) :
    ∃ a, Jet (fun t : ℝ => quadratic q (w+t • dw) (v+t • k)) (quadratic q w v) a
      (2*SaddleVertex.cross q dw v k - k ⬝ᵥ (metricM q w *ᵥ k)) := by
  have line (i : Fin d) : Jet (fun t : ℝ => value (q i) (v+t • k))
      (value (q i) v) (SaddleTransport.slope (q i) v k) (curvature (q i) k) := by
    let b := SaddleTransport.slope (q i) v k
    let c := curvature (q i) k
    have h := (jet_affine (value (q i) v) b).add
      ((jet_affine 0 1).mul ((jet_affine 0 1).mul (jet_const (c/2))))
    convert h using 1
    · funext t
      rw [quadratic_line]
      dsimp [b,c]
      ring
    all_goals ring
  have mix := jet_sum _ _ _ _ (fun i => (jet_affine (w i) (dw i)).mul (line i))
  refine ⟨∑ i,(dw i*value (q i) v+w i*SaddleTransport.slope (q i) v k),?_⟩
  have second : 2*SaddleVertex.cross q dw v k - k ⬝ᵥ (metricM q w *ᵥ k) =
      ∑ i,(2*dw i*SaddleTransport.slope (q i) v k+w i*curvature (q i) k) := by
    simp only [SaddleVertex.cross,metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,
      dotProduct_sum,dotProduct_smul,smul_eq_mul,curvature,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [second]
  simpa only [quadratic,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm _ (dw _),zero_mul,zero_add] using mix

private theorem barrier_jet {d} (w dw : Vec d) (lam : ℝ) (hw : ∀ i,0 < w i) :
    ∃ a, Jet (fun t : ℝ => SaddleCertificate.barrier lam (w+t • dw)) (SaddleCertificate.barrier lam w) a
      (lam*SaddleVertex.energy w dw) := by
  have lin (i) := (jet_affine 1 (dw i/w i)).log_one
  have h (i) : Jet (fun t : ℝ => Real.log (w i+t*dw i)) (Real.log (w i)) (dw i/w i) (-(dw i/w i)^2) := by
    have b := (jet_const (Real.log (w i))).add (lin i)
    have eq : (fun t : ℝ => Real.log (w i+t*dw i)) =ᶠ[𝓝 0]
        (fun t : ℝ => Real.log (w i)+Real.log (1+(dw i/w i)*t)) := by
      have nz : ∀ᶠ t : ℝ in 𝓝 0, 1+(dw i/w i)*t ≠ 0 :=
        (jet_affine 1 (dw i/w i)).first.continuousAt.eventually_ne (by simp)
      filter_upwards [nz] with t ht
      rw [← Real.log_mul (hw i).ne' ht]
      congr 1
      field_simp [(hw i).ne']
    obtain ⟨b0,g,hg,at0,g2⟩ := b
    refine ⟨by simp,g,?_,by simpa using at0,?_⟩
    · filter_upwards [hg,eq.eventuallyEq_nhds] with t hd equal
      exact hd.congr_of_eventuallyEq equal
    · convert g2 using 1
      ring
  have b := (jet_const (-lam)).mul (jet_sum _ _ _ _ h)
  refine ⟨-lam*∑ i,dw i/w i,?_⟩
  simpa [SaddleVertex.energy,SaddleCertificate.barrier,Finset.sum_neg_distrib] using b

def objective {d m n} (q : Fin d → Quad m) (D : RMat d n) (lam mu : ℝ)
    (w : Vec d) (v : Vec m) :=
  SaddleCertificate.barrier lam w + quadratic q w v + mu/2*Real.log (stateK q w v D lam).det

private theorem sum_jet {d m n} (q : Fin d → Quad m) (D : RMat d n) (lam mu : ℝ)
    (w dw : Vec d) (v k : Vec m) (hw : ∀ i,0<w i)
    (hm : (metricM q w).det ≠ 0) (hk : (stateK q w v D lam).det ≠ 0) :
    let p := fun t : ℝ => Real.log (stateK q (w+t • dw) (v+t • k) D lam).det
    ∃ a, Jet (fun t : ℝ => objective q D lam mu (w+t • dw) (v+t • k)) (objective q D lam mu w v) a
      (lam*SaddleVertex.energy w dw + (2*SaddleVertex.cross q dw v k - k ⬝ᵥ (metricM q w *ᵥ k)) +
        mu/2*deriv (deriv p) 0) := by
  intro p
  have smooth := SaddleSmoothMetric.smooth q w dw v k D lam 0 (by simpa using fun i => (hw i).ne')
    (by simpa using hm) (by simpa using hk)
  obtain ⟨a,ha⟩ := barrier_jet w dw lam hw
  obtain ⟨b,hb⟩ := quad_jet q w dw v k
  have all := (ha.add hb).add ((jet_const (mu/2)).mul (from_smooth p smooth))
  refine ⟨a+b+(0*p 0+mu/2*deriv p 0),?_⟩
  simpa only [objective,p,zero_smul,add_zero,zero_mul,mul_zero,zero_add] using all

/-- First and second derivative witnesses of the full objective at an
arbitrary interior time on a feasible line. -/
theorem regular {d m n} (q : Fin d → Quad m) (D : RMat d n) (lam mu : ℝ)
    (w dw : Vec d) (v k : Vec m) (t : ℝ) (hl : 0 < lam) (hw : ∀ i,0 < (w+t • dw) i)
    (mass : ∑ i,(w+t • dw) i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (rank : Function.Injective D.mulVec) :
    let f := fun u : ℝ => objective q D lam mu (w+u • dw) (v+u • k)
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t := by
  intro f
  have hm := SaddlePositive.mixture_unit q (w+t • dw) ⟨fun i => (hw i).le,mass⟩ lo
  have hk := SaddleTradingCurvature.state_unit q (w+t • dw) (v+t • k) D lam hl hw mass sym lo rank
  have vol := SaddleSmoothMetric.smooth q w dw v k D lam t (fun i => (hw i).ne') hm.ne_zero hk.ne_zero
  have b (i) : ContDiffAt ℝ 2 (fun u : ℝ => Real.log ((w+u • dw) i)) t := by
    have sw : ContDiffAt ℝ 2 (fun u : ℝ => w i+u*dw i) t := by fun_prop
    exact sw.log (hw i).ne'
  have qr (i) : ContDiffAt ℝ 2 (fun u : ℝ => (w+u • dw) i*value (q i) (v+u • k)) t := by
    simp only [quadratic_line,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have h : ContDiffAt ℝ 2 f t :=
    ((contDiffAt_const.mul (ContDiffAt.sum (fun i _ => b i))).add
      (ContDiffAt.sum (fun i _ => qr i))).add (contDiffAt_const.mul vol)
  obtain ⟨df,⟨U,mem,localD⟩,smoothD⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp h
  let g := fun x => df x 1
  have near : ∀ᶠ x in 𝓝 t, HasDerivAt f (g x) x := by
    filter_upwards [mem] with x hx
    exact (localD x hx).hasDerivAt
  have sg : ContDiffAt ℝ 1 g t := by dsimp [g]; fun_prop
  have eq : deriv f =ᶠ[𝓝 t] g := near.mono (fun _ hd => hd.deriv)
  refine ⟨(h.differentiableAt (by norm_num)).hasDerivAt,?_⟩
  rw [eq.deriv_eq]
  exact (sg.differentiableAt (by norm_num)).hasDerivAt.congr_of_eventuallyEq eq

/-- Lower curvature of the complete stored objective, with the signed
quadratic and log-barrier contributions evaluated, at any interior point. -/
theorem lower {d m n} (q : Fin d → Quad m) (D : RMat d n) (lam mu : ℝ)
    (w dw : Vec d) (v k : Vec m) (hl : 0 < lam) (hmu : 0 ≤ mu) (hw : ∀ i,0 < w i)
    (mass : ∑ i,w i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (rank : Function.Injective D.mulVec) :
    lam*SaddleVertex.energy w dw + 2*SaddleVertex.cross q dw v k -
      (1+mu/lam)*(k ⬝ᵥ (metricM q w *ᵥ k)) ≤
      deriv (deriv (fun t : ℝ => objective q D lam mu (w+t • dw) (v+t • k))) 0 := by
  have hm := SaddlePositive.mixture_unit q w ⟨fun i => (hw i).le,mass⟩ lo
  have hk := (SaddleTradingCurvature.state_unit q w v D lam hl hw mass sym lo rank).ne_zero
  obtain ⟨_,j⟩ := sum_jet q D lam mu w dw v k hw hm.ne_zero hk
  rw [j.second]
  have bound := SaddleTradingCurvature.joint_curvature q w dw v k D lam hl hw mass sym lo rank
  have paid := mul_le_mul_of_nonneg_left bound hmu
  simp only [div_eq_mul_inv] at paid ⊢
  linarith only [paid]

theorem dual_upper {d m n} (q : Fin d → Quad m) (D : RMat d n) (lam mu : ℝ)
    (w : Vec d) (v k : Vec m) (hl : 0 < lam) (hmu : 0 ≤ mu) (hw : ∀ i,0 < w i)
    (mass : ∑ i,w i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (rank : Function.Injective D.mulVec) :
    deriv (deriv (fun t : ℝ => objective q D lam mu w (v+t • k))) 0 ≤
      -(1-mu/lam)*(k ⬝ᵥ (metricM q w *ᵥ k)) := by
  have hm := SaddlePositive.mixture_unit q w ⟨fun i => (hw i).le,mass⟩ lo
  have hk := SaddleTradingCurvature.state_unit q w v D lam hl hw mass sym lo rank
  obtain ⟨_,j⟩ := sum_jet q D lam mu w 0 v k hw hm.ne_zero hk.ne_zero
  have eq := j.second
  simp [SaddleVertex.energy,SaddleVertex.cross] at eq
  rw [eq]
  have b := SaddleTradingCurvature.dual_curvature q w v k D lam hl hw mass sym lo rank
  have h := mul_le_mul_of_nonneg_left b hmu
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end
end SaddleObjectiveLine
