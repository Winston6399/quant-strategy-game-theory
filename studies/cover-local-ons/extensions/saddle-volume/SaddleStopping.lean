import SaddleDualGap
import SaddleBorder
import SaddleMetricSlope

open scoped BigOperators Matrix
open SaddleHistory SaddleMetric SaddleStateLine SaddleObjectiveLine
namespace SaddleStopping
noncomputable section

/-- Objective in local chart coordinates centered at the trade. -/
def localObjective {d m n} (q : Fin d → Quad m) (D : RMat d n) (p : Vec d) (v : Vec m)
    (z : Vec n × Vec m) := objective q D 169 32 (p+D *ᵥ z.1) (v+z.2)

theorem local_smooth {d m n} (q : Fin d → Quad m) (D : RMat d n) (p : Vec d) (v : Vec m)
    (hp : ∀ i,0 < p i) (mass : ∑ i,p i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i k,sqNorm k ≤ k ⬝ᵥ ((q i).M *ᵥ k)) (rank : Function.Injective D.mulVec) :
    ContDiffAt ℝ 2 (localObjective q D p v) 0 := by
  let W := fun z : Vec n × Vec m => p+D *ᵥ z.1
  let V := fun z : Vec n × Vec m => v+z.2
  have hw (i) : ContDiffAt ℝ 2 (fun z => W z i) 0 := by
    dsimp [W, Matrix.mulVec, dotProduct]; fun_prop
  have hv (i) : ContDiffAt ℝ 2 (fun z => V z i) 0 := by dsimp [V]; fun_prop
  have wz : W 0=p := by simp [W]
  have vz : V 0=v := by simp [V]
  have nz (i) : W 0 i ≠ 0 := by rw [wz]; exact (hp i).ne'
  have mu := SaddlePositive.mixture_unit q p ⟨fun i => (hp i).le,mass⟩ lo
  have ku := SaddleTradingCurvature.state_unit q p v D 169 (by norm_num) hp mass sym lo rank
  have entries := SaddleSmoothMetric.smooth_entry_map q W V D 169 0 hw hv nz (wz.symm ▸ mu.ne_zero)
  have det := SaddleSmoothMetric.det_at _ _ entries
  have vol := det.log (by rw [wz,vz]; exact ku.ne_zero)
  have quad (i) : ContDiffAt ℝ 2 (fun z => W z i*value (q i) (V z)) 0 := by
    simp only [value,Matrix.mulVec,dotProduct]
    fun_prop (disch := solve_by_elim)
  exact ((contDiffAt_const.mul (ContDiffAt.sum (fun i _ => (hw i).log (nz i)))).add
    (ContDiffAt.sum (fun i _ => quad i))).add (contDiffAt_const.mul vol)

/-- Coordinate gradients of a differential on the primal-dual product. -/
def primal {n m} (L : (Vec n × Vec m) →L[ℝ] ℝ) : Vec n := fun i => L (Pi.single i 1,0)
def dual {n m} (L : (Vec n × Vec m) →L[ℝ] ℝ) : Vec m := fun i => L (0,Pi.single i 1)

private theorem expand {n m} (L : (Vec n × Vec m) →L[ℝ] ℝ) (h : Vec n) (k : Vec m) :
    L (h,k)=primal L ⬝ᵥ h + dual L ⬝ᵥ k := by
  classical
  have rep : (h,k)=(∑ i,h i • ((Pi.single i 1,0) : Vec n × Vec m))+
      (∑ j,k j • ((0,Pi.single j 1) : Vec n × Vec m)) := by
    ext i <;> simp [Pi.single_apply,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum]
  rw [rep,map_add,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,primal,dual,dotProduct]
  simp_rw [mul_comm]

theorem line_derivative {d m n} (q : Fin d → Quad m) (D : RMat d n) (p : Vec d)
    (v : Vec m) (h : Vec n) (k : Vec m) (hp : ∀ i,0 < p i) (mass : ∑ i,p i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x))
    (rank : Function.Injective D.mulVec) :
    let L := fderiv ℝ (localObjective q D p v) 0
    HasDerivAt (fun t : ℝ => objective q D 169 32 (p+t • (D *ᵥ h)) (v+t • k))
      (primal L ⬝ᵥ h + dual L ⬝ᵥ k) 0 := by
  intro L
  have grad := ((local_smooth q D p v hp mass sym lo rank).differentiableAt (by norm_num)).hasFDerivAt
  have vel : HasDerivAt (fun t : ℝ => t • (h,k)) (h,k) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const (h,k)
  have joint := grad.comp_hasDerivAt_of_eq (x := (0:ℝ)) vel (by simp)
  rw [← expand L h k]
  simpa only [Function.comp_def,localObjective,Prod.smul_fst,Prod.smul_snd,Matrix.mulVec_smul] using joint

/-- The finite floor-simplex stopping test with the last chart coefficient zero
implies the directional gap for every feasible portfolio. -/
theorem floor_gap {n} (p u : Vec (n+1)) (g : Vec n) (a low eps : ℝ)
    (feas : SaddleEpoch.Floor a u) (last : low ≤ 0) (minor : ∀ i,low ≤ g i)
    (test : (∑ i,g i*p i.castSucc)-a*(∑ i,g i)-(1-((n:ℝ)+1)*a)*low ≤ eps) :
    -eps ≤ g ⬝ᵥ (fun i => u i.castSucc-p i.castSucc) := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    mul_nonneg (sub_nonneg.mpr (feas.2 i.castSucc)) (sub_nonneg.mpr (minor i)))
  have tail := mul_nonneg (sub_nonneg.mpr (feas.2 (Fin.last n))) (neg_nonneg.mpr last)
  have mass := feas.1.2
  rw [Fin.sum_univ_castSucc] at mass
  have e (i : Fin n) : (u i.castSucc-a)*(g i-low)=g i*u i.castSucc-a*g i-low*(u i.castSucc)+a*low := by ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simp only [dotProduct,mul_sub,Finset.sum_sub_distrib]
  nlinarith only [h,tail,test,congrArg (fun x : ℝ => low*x) mass]

/-- A squared Euclidean gradient test controls all directional residuals in
the actual mixture metric. -/
theorem dual_test {d m} (q : Fin d → Quad m) (p : Vec d) (g k : Vec m) (eps : ℝ)
    (mass : SaddleEpoch.Simplex p) (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x))
    (he : 0 ≤ eps) (test : sqNorm g ≤ eps^2) :
    |g ⬝ᵥ k| ≤ eps*Real.sqrt (k ⬝ᵥ (metricM q p *ᵥ k)) := by
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (lo i k) (mass.1 i))
  rw [← Finset.sum_mul,mass.2,one_mul] at lower
  have metric : sqNorm k ≤ k ⬝ᵥ (metricM q p *ᵥ k) := by
    simpa only [metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul] using lower
  have km := (sqNorm_nonneg k).trans metric
  have cs : (g ⬝ᵥ k)^2 ≤ sqNorm g*sqNorm k := by
    simpa only [sqNorm,dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g k
  have bound := cs.trans (mul_le_mul test metric (sqNorm_nonneg k) (sq_nonneg eps))
  have pos : 0 ≤ eps*Real.sqrt (k ⬝ᵥ (metricM q p *ᵥ k)) := mul_nonneg he (Real.sqrt_nonneg _)
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) pos
  simpa only [sq_abs,mul_pow,Real.sq_sqrt km] using bound

/-- Both old-state inputs to a trading round, from the finite primal gap
and the squared Euclidean dual stopping test in the executable chart. -/
theorem accepted_trade {n m} (q : Fin (n+1) → Quad m) (p : Vec (n+1)) (v : Vec m)
    (a eps low : ℝ) (ha : 0 < a) (he : 0 ≤ eps) (hp : SaddleEpoch.Floor a p)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) :
    let D := SaddleChart.chart n
    let L := fderiv ℝ (localObjective q D p v) 0
    let g := primal L
    low ≤ 0 → (∀ i,low ≤ g i) →
    (∑ i,g i*p i.castSucc)-a*(∑ i,g i)-(1-((n:ℝ)+1)*a)*low ≤ eps →
    sqNorm (dual L) ≤ eps^2 →
    sSup (Set.range (objective q D 169 32 p)) ≤ objective q D 169 32 p v+eps^2 ∧
    ∀ (h : Vec n) (k : Vec m), SaddleEpoch.Floor a (p+D *ᵥ h) →
      -eps-eps*Real.sqrt (k ⬝ᵥ (metricM q p *ᵥ k)) ≤
      deriv (fun t : ℝ => objective q D 169 32 (p+t • (D *ᵥ h)) (v+t • k)) 0 := by
  intro D L g last minor test dualTest
  have positive (i) := ha.trans_le (hp.2 i)
  have rank := SaddleTradingCurvature.chart_injective n
  have slope := line_derivative q D p v
  have both (h : Vec n) (k : Vec m) := (slope h k positive hp.1.2 sym lo rank).deriv
  have bound (k) := dual_test q p (dual L) k eps hp.1 lo he dualTest
  constructor
  · apply SaddleDualGap.anchor_gap q D p v eps positive hp.1.2 sym lo rank
    intro k
    have old := both 0 k
    simp only [Matrix.mulVec_zero,smul_zero,add_zero,dotProduct_zero,zero_add] at old
    exact old.trans_le ((le_abs_self _).trans (bound k))
  · intro h k feasible
    have pg := floor_gap p (p+D *ᵥ h) g a low eps feasible last minor test
    have coord (i : Fin n) : (p+D *ᵥ h) i.castSucc-p i.castSucc=h i := by
      simp [D,SaddleChart.chart,Matrix.mulVec,dotProduct,Fin.castSucc_ne_last]
    simp only [coord] at pg
    rw [both]
    have db := (abs_le.mp (bound k)).1
    change -eps ≤ primal L ⬝ᵥ h at pg
    linarith

private theorem oracle_coordinates {n m} (q : Fin (n+1) → Quad m) (p : Vec (n+1)) (v : Vec m)
    (positive : ∀ i,0 < p i) (mass : ∑ i,p i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) :
    let D := SaddleChart.chart n
    let L := fderiv ℝ (localObjective q D p v) 0
    primal L=(fun i => SaddleBorder.slope q D p (D *ᵥ Pi.single i 1) v 0) ∧
    dual L=(fun i => SaddleBorder.slope q D p 0 v (Pi.single i 1)) := by
  intro D L
  have rank := SaddleTradingCurvature.chart_injective n
  have mu := SaddlePositive.mixture_unit q p ⟨fun i => (positive i).le,mass⟩ lo
  have ku := SaddleTradingCurvature.state_unit q p v D 169 (by norm_num) positive mass sym lo rank
  have coord (h : Vec n) (k : Vec m) : primal L ⬝ᵥ h + dual L ⬝ᵥ k =
      SaddleBorder.slope q D p (D *ᵥ h) v k :=
    (line_derivative q D p v h k positive mass sym lo rank).unique
      (SaddleBorder.slope_correct q D p (D *ᵥ h) v k (fun i => (positive i).ne') sym mu ku.ne_zero)
  constructor
  · funext i
    simpa only [dotProduct_single_one,dotProduct_zero,add_zero] using coord (Pi.single i 1) 0
  · funext i
    simpa only [dotProduct_single_one,dotProduct_zero,zero_add,Matrix.mulVec_zero] using coord 0 (Pi.single i 1)

/-- All quantities tested here are obtained by algebra on the input
vertex arrays. No relationship between a supplied gradient and the
derivative of the saddle objective is assumed. -/
theorem accepted_bordered_trade {n m} (q : Fin (n+1) → Quad m) (p : Vec (n+1)) (v : Vec m)
    (a eps low : ℝ) (ha : 0 < a) (he : 0 ≤ eps) (hp : SaddleEpoch.Floor a p)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) :
    let D := SaddleChart.chart n
    let gx := fun i => SaddleBorder.slope q D p (D *ᵥ Pi.single i 1) v 0
    let gv := fun i => SaddleBorder.slope q D p 0 v (Pi.single i 1)
    low ≤ 0 → (∀ i,low ≤ gx i) →
    (∑ i,gx i*p i.castSucc)-a*(∑ i,gx i)-(1-((n:ℝ)+1)*a)*low ≤ eps →
    sqNorm gv ≤ eps^2 →
    sSup (Set.range (objective q D 169 32 p)) ≤ objective q D 169 32 p v+eps^2 ∧
    ∀ (h : Vec n) (k : Vec m), SaddleEpoch.Floor a (p+D *ᵥ h) →
      -eps-eps*Real.sqrt (k ⬝ᵥ (metricM q p *ᵥ k)) ≤
      deriv (fun t : ℝ => objective q D 169 32 (p+t • (D *ᵥ h)) (v+t • k)) 0 := by
  intro D gx gv last minor primalTest dualTest
  have positive (i) := ha.trans_le (hp.2 i)
  obtain ⟨cx,cv⟩ := oracle_coordinates q p v positive hp.1.2 sym lo
  exact accepted_trade q p v a eps low ha he hp sym lo last (cx.symm ▸ minor)
    (cx.symm ▸ primalTest) (cv.symm ▸ dualTest)

/-- Pure-dual residual of the full augmented objective at the trade, before
compression or state rounding. Its metric is the block diagonal (M,2).
Only the finite old-state dual test is required. -/
theorem observed_dual_residual {n m} (q : Fin (n+1) → Quad m) (p ret : Vec (n+1))
    (v k : Vec m) (y eps : ℝ) (he : 0 ≤ eps) (hp : ∀ i,0 < p i) (mass : ∑ i,p i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x))
    (hr : ∀ i,0 ≤ ret i) (hg : 0 < gain p ret) :
    let D := SaddleChart.chart n
    let K := stateK q p v D 169
    let g := SaddlePhysicalCredit.returnGradient D p ret
    let s := g ⬝ᵥ (K⁻¹ *ᵥ g)
    let M := metricM q p
    let r := Real.sqrt (k ⬝ᵥ (M *ᵥ k)+2*y^2)
    let f := fun t : ℝ => SaddleCertificate.barrier 169 p+quadratic q p (v+t • k)
      -Real.log (gain p ret)-(t*y)^2+16*Real.log
        (SaddlePhysicalCredit.augmented ((169:ℝ) • barrierM p D) M (mixJac q (v+t • k) D) g (t*y) 0).det
    sqNorm (fun i => SaddleBorder.slope q D p 0 v (Pi.single i 1)) ≤ eps^2 →
      |deriv f 0| ≤ (eps+8*Real.sqrt (2+1/169)*s)*r := by
  intro D K g s M r f tested
  let L := fderiv ℝ (localObjective q D p v) 0
  have rank := SaddleTradingCurvature.chart_injective n
  have cv := (oracle_coordinates q p v hp mass sym lo).2
  have test : sqNorm (dual L) ≤ eps^2 := cv.symm ▸ tested
  have bound := dual_test q p (dual L) k eps ⟨fun i => (hp i).le,mass⟩ lo he test
  have old := line_derivative q D p v 0 k hp mass sym lo rank
  simp only [Matrix.mulVec_zero,smul_zero,add_zero,dotProduct_zero,zero_add] at old
  let c := SaddleMetricSlope.creditLine q D p 0 ret v k y
  have dc : HasDerivAt c (deriv c 0) 0 :=
    (SaddlePhysicalCredit.augmented_first q p 0 ret v k D y hp mass sym lo rank hr hg).differentiableAt.hasDerivAt
  have cr := SaddleMetricSlope.pure_sharp q D p ret v k y hp mass sym lo rank hr hg
  change |deriv c 0| ≤ Real.sqrt (2+1/169)*s*r/4 at cr
  have row := ((old.sub_const (Real.log (gain p ret))).sub
    (((hasDerivAt_id (0:ℝ)).mul_const y).pow 2)).add (dc.const_mul 32)
  have eq : ∀ t : ℝ, f t=objective q D 169 32 p (v+t • k)-Real.log (gain p ret)-(t*y)^2+32*c t := by
    intro t
    simp only [f,c,SaddleMetricSlope.creditLine,objective,smul_zero,add_zero,zero_dotProduct,
      zero_div,mul_zero,g,M]
    ring
  have at0 := (row.congr_of_eventuallyEq (Filter.Eventually.of_forall eq)).deriv
  change |dual L ⬝ᵥ k| ≤ eps*Real.sqrt (k ⬝ᵥ (M *ᵥ k)) at bound
  have radius : Real.sqrt (k ⬝ᵥ (M *ᵥ k)) ≤ r := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have tri := abs_add_le (dual L ⬝ᵥ k) (32*deriv c 0)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<32)] at tri
  rw [at0]
  simp only [id_eq,zero_mul,zero_pow (by decide : 1 ≠ 0),mul_zero,sub_zero,one_mul,Nat.cast_ofNat]
  change |dual L ⬝ᵥ k+32*deriv c 0| ≤ _
  linarith only [tri,cr,bound,mul_le_mul_of_nonneg_left radius he]

end
end SaddleStopping
