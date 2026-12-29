import SaddleObjectiveLine
import SaddleLocalization
import Mathlib.Analysis.Calculus.Deriv.Shift

open scoped BigOperators Matrix
open SaddleHistory SaddleMetric SaddleStateLine SaddleObjectiveLine
namespace SaddlePhysicalLift
noncomputable section

private theorem diag_mix {d m} (q : Fin d → Quad m) (w : Vec d) (k : Vec m) :
    k ⬝ᵥ (metricM q w *ᵥ k)=∑ i,w i*(k ⬝ᵥ ((q i).M *ᵥ k)) := by
  simp only [metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]

private theorem cross_shift {d m} (q : Fin d → Quad m) (dw : Vec d) (v k : Vec m) (t : ℝ) :
    SaddleVertex.cross q dw (v+t • k) k = SaddleVertex.cross q dw v k -
      t*(k ⬝ᵥ (metricM q dw *ᵥ k)) := by
  rw [diag_mix]
  simp only [SaddleVertex.cross,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [SaddleTransport.slope,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,
    add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

private theorem positive_row (w y t : ℝ) (hw : 0 < w) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (size : (y/w)^2 ≤ 1/169) :
    0 < w+t*y ∧ t*y ≤ w/13 ∧ (13/14:ℝ)^2*(y/w)^2 ≤ (y/(w+t*y))^2 := by
  let x := y/w
  have upper : x ≤ 1/13 := by by_contra! bad; nlinarith [mul_self_lt_mul_self (by norm_num : 0 ≤ (1/13:ℝ)) bad]
  have lower : -(1/13:ℝ) ≤ x := by
    by_contra! bad
    have s := mul_self_lt_mul_self (by norm_num : 0 ≤ (1/13:ℝ)) (show 1/13 < -x by linarith)
    change x^2 ≤ 1/169 at size
    nlinarith
  have xw : x*w=y := div_mul_cancel₀ _ hw.ne'
  have lo : -(1/13:ℝ) ≤ t*x := by nlinarith [mul_le_mul_of_nonneg_left lower ht.1,ht.2]
  have hi : t*x ≤ 1/13 := by nlinarith [mul_le_mul_of_nonneg_left upper ht.1,ht.2]
  have eq : w+t*y=(1+t*x)*w := by rw [← xw]; ring
  have p : 0 < 1+t*x := by linarith
  have pos : 0 < w+t*y := by rw [eq]; exact mul_pos p hw
  have ex : t*y=t*x*w := by rw [mul_assoc,xw]
  have bound : t*y ≤ w/13 := by linarith [mul_le_mul_of_nonneg_right hi hw.le,ex]
  refine ⟨pos,bound,?_⟩
  have norm : (1+t*x)^2 ≤ (14/13:ℝ)^2 :=
    pow_le_pow_left₀ p.le (by linarith) 2
  have recover : y/w = (y/(w+t*y))*(1+t*x) := by rw [eq]; field_simp [hw.ne',p.ne']
  rw [recover,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left norm (sq_nonneg (y/(w+t*y)))]

/-- The second derivative of the full objective along the actual lifted
line of Section 4, at every time on its unit segment. The normal equation
is tested against the lift itself. -/
theorem lifted_curvature {d m n} (q : Fin d → Quad m) (D : RMat d n)
    (w dw : Vec d) (v k : Vec m) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (tangent : ∑ i,dw i=0) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (rank : Function.Injective D.mulVec)
    (normal : SaddleVertex.cross q dw v k = k ⬝ᵥ (metricM q w *ᵥ k))
    (unitBall : 169*SaddleVertex.energy w dw + (k ⬝ᵥ (metricM q w *ᵥ k)) ≤ 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (55/100:ℝ)*(169*SaddleVertex.energy w dw + (k ⬝ᵥ (metricM q w *ᵥ k))) ≤
      deriv (deriv (fun u : ℝ => objective q D 169 32 (w+u • dw) (v+u • k))) t := by
  let a := 169*SaddleVertex.energy w dw
  let b := k ⬝ᵥ (metricM q w *ᵥ k)
  let z := t*(k ⬝ᵥ (metricM q dw *ᵥ k))
  let W := w+t • dw
  let V := v+t • k
  have qpos (i) := (sqNorm_nonneg k).trans (lo i k)
  have bp : 0 ≤ b := by dsimp only [b]; rw [diag_mix]; exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (qpos i))
  have en : 0 ≤ SaddleVertex.energy w dw := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have row (i) := positive_row (w i) (dw i) t (hw i) ht (by
    have h := Finset.single_le_sum (s := Finset.univ) (fun j _ => sq_nonneg (dw j/w j)) (Finset.mem_univ i)
    change (dw i/w i)^2 ≤ SaddleVertex.energy w dw at h
    change a+b ≤ 1 at unitBall
    dsimp [a] at unitBall
    linarith)
  have wpos (i) : 0 < W i := (row i).1
  have wm : ∑ i,W i=1 := by
    simp [W,Finset.sum_add_distrib,← Finset.mul_sum,tangent,mass]
  have hbar := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (row i).2.2)
  rw [← Finset.mul_sum] at hbar
  change (13/14:ℝ)^2*SaddleVertex.energy w dw ≤ SaddleVertex.energy W dw at hbar
  have hm : z ≤ b/13 := by
    dsimp only [z,b]
    rw [diag_mix,diag_mix,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (row i).2.1 (qpos i)
    linarith only [h]
  have mb : k ⬝ᵥ (metricM q W *ᵥ k) = b+z := by
    simp only [W,mix_linear,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
      smul_eq_mul,b,z]
  have cr : SaddleVertex.cross q dw V k = b-z := by rw [show V=v+t • k from rfl,cross_shift,normal]
  let path := fun u : ℝ => objective q D 169 32 (w+u • dw) (v+u • k)
  have shift : (fun u : ℝ => objective q D 169 32 (W+u • dw) (V+u • k)) = fun u : ℝ => path (t+u) := by
    funext u
    simp only [W,V,path,add_smul,add_assoc]
  have low := lower q D 169 32 W dw V k (by norm_num) (by norm_num) wpos wm sym lo rank
  have shiftD : deriv (fun u : ℝ => path (t+u)) = fun u => deriv path (t+u) :=
    funext (deriv_comp_const_add path t)
  rw [mb,cr,shift,shiftD,deriv_comp_const_add,add_zero] at low
  change (55/100:ℝ)*(a+b) ≤ deriv (deriv path) t
  apply SaddleVolume.lift_curvature a b _ (by dsimp [a]; positivity) bp
  dsimp only [a]
  linarith only [hbar,low,hm]

/-- Integrated lower bound on the actual lifted objective. The algorithm
only needs its initial first derivative in the subsequent payment estimate. -/
theorem lifted_endpoint {d m n} (q : Fin d → Quad m) (D : RMat d n)
    (w dw : Vec d) (v k : Vec m) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (tangent : ∑ i,dw i=0) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (rank : Function.Injective D.mulVec)
    (normal : SaddleVertex.cross q dw v k = k ⬝ᵥ (metricM q w *ᵥ k))
    (unitBall : 169*SaddleVertex.energy w dw + (k ⬝ᵥ (metricM q w *ᵥ k)) ≤ 1) :
    let f := fun t : ℝ => objective q D 169 32 (w+t • dw) (v+t • k)
    f 0 + deriv f 0 + (275/1000:ℝ)*(169*SaddleVertex.energy w dw + k ⬝ᵥ (metricM q w *ᵥ k)) ≤ f 1 := by
  intro f
  let r2 := 169*SaddleVertex.energy w dw + k ⬝ᵥ (metricM q w *ᵥ k)
  have curv (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :=
    lifted_curvature q D w dw v k hw mass tangent sym lo rank normal unitBall t ht
  have bp : 0 ≤ k ⬝ᵥ (metricM q w *ᵥ k) := by
    rw [diag_mix]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le ((sqNorm_nonneg k).trans (lo i k)))
  have reg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t := by
    have wp (i) : 0 < (w+t • dw) i := by
      apply (positive_row (w i) (dw i) t (hw i) ht ?_).1
      have e := Finset.single_le_sum (s := Finset.univ)
        (fun j _ => sq_nonneg (dw j/w j)) (Finset.mem_univ i)
      change (dw i/w i)^2 ≤ SaddleVertex.energy w dw at e
      linarith
    have massW : ∑ i,(w+t • dw) i=1 := by
      simp [Finset.sum_add_distrib,← Finset.mul_sum,tangent,mass]
    exact regular q D 169 32 w dw v k t (by norm_num) wp massW sym lo rank
  have pay := SaddleLocalization.segment_lower f (deriv f) (deriv (deriv f)) ((55/100)*r2)
    (fun t ht => (reg t ht).1) (fun t ht => (reg t ht).2) curv
  change f 0+deriv f 0+(275/1000:ℝ)*r2 ≤ f 1
  linarith

/-- Specialization to the update's computed lift k = M⁻¹Jh and its actual
primal metric radius. Neither the normal equation nor a bound on the
lifted segment is required from the caller. -/
theorem inverse_lift_endpoint {d m n} (q : Fin d → Quad m) (D : RMat d n)
    (w : Vec d) (v : Vec m) (h : Vec n) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (tangent : ∑ i,(D *ᵥ h) i=0) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (rank : Function.Injective D.mulVec)
    (radius : h ⬝ᵥ (stateK q w v D 169 *ᵥ h) ≤ 1) :
    let k := (metricM q w)⁻¹ *ᵥ (mixJac q v D *ᵥ h)
    let f := fun t : ℝ => objective q D 169 32 (w+t • (D *ᵥ h)) (v+t • k)
    f 0+deriv f 0+(275/1000:ℝ)*(h ⬝ᵥ (stateK q w v D 169 *ᵥ h)) ≤ f 1 := by
  intro k f
  have hm := SaddlePositive.mixture_unit q w ⟨fun i => (hw i).le,mass⟩ lo
  have solved : metricM q w *ᵥ k = mixJac q v D *ᵥ h := by
    dsimp only [k]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hm,Matrix.one_mulVec]
  have normal : SaddleVertex.cross q (D *ᵥ h) v k = k ⬝ᵥ (metricM q w *ᵥ k) := by
    rw [solved,mixJac,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec k,Matrix.vecMul_transpose]
    unfold SaddleVertex.cross dotProduct
    apply Finset.sum_congr rfl
    intro i _
    change _ = (gradient (q i) v ⬝ᵥ k)*(D *ᵥ h) i
    rw [dotProduct_comm (gradient _ _) k,gradient_direction,mul_comm]
  have decomp : h ⬝ᵥ (stateK q w v D 169 *ᵥ h) =
      169*SaddleVertex.energy w (D *ᵥ h) + k ⬝ᵥ (metricM q w *ᵥ k) := by
    simp only [stateK,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
      smul_eq_mul,bar_energy,← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec h (mixJac q v D).transpose,Matrix.vecMul_transpose,solved]
    change _+(mixJac q v D *ᵥ h) ⬝ᵥ k = _
    rw [dotProduct_comm (mixJac q v D *ᵥ h) k]
  rw [decomp] at radius ⊢
  exact lifted_endpoint q D w (D *ᵥ h) v k hw mass tangent sym lo rank normal radius

end
end SaddlePhysicalLift
