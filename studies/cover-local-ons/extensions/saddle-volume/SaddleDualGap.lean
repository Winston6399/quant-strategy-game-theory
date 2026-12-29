import SaddleObjectiveLine
import SaddleLocalization
import Mathlib.Analysis.Calculus.Deriv.Shift

open scoped BigOperators Matrix
open SaddleHistory SaddleMetric SaddleStateLine SaddleObjectiveLine
namespace SaddleDualGap
noncomputable section

/-- Global dual upper model at a fixed portfolio, obtained by integrating
the curvature of the stored objective along its actual dual segment. -/
theorem dual_segment {d m n} (q : Fin d → Quad m) (D : RMat d n) (lam mu : ℝ)
    (w : Vec d) (v k : Vec m) (hl : 0 < lam) (hm : 0 ≤ mu)
    (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (rank : Function.Injective D.mulVec) :
    let f := fun t : ℝ => objective q D lam mu w (v+t • k)
    f 1 ≤ f 0 + deriv f 0 - (1-mu/lam)*(k ⬝ᵥ (metricM q w *ᵥ k))/2 := by
  intro f
  let b := (1-mu/lam)*(k ⬝ᵥ (metricM q w *ᵥ k))
  have rg (t : ℝ) : HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t := by
    simpa only [smul_zero,add_zero,f] using regular q D lam mu w 0 v k t hl
      (by simpa only [smul_zero,add_zero] using hw) (by simpa only [smul_zero,add_zero] using mass)
      sym lo rank
  have curve (t : ℝ) : b ≤ -(deriv (deriv f) t) := by
    have eq : (fun s : ℝ => objective q D lam mu w ((v+t • k)+s • k)) = fun s => f (t+s) := by
      funext s; simp only [f,add_smul,add_assoc]
    have h := dual_upper q D lam mu w (v+t • k) k hl hm hw mass sym lo rank
    have shiftD : deriv (fun u : ℝ => f (t+u)) = fun u => deriv f (t+u) :=
      funext (deriv_comp_const_add f t)
    rw [eq,shiftD,deriv_comp_const_add,add_zero] at h
    dsimp only [b]
    linarith only [h]
  have integrated := SaddleLocalization.segment_lower (fun t => -f t) (fun t => -deriv f t)
    (fun t => -deriv (deriv f) t) b (fun t _ => (rg t).1.neg) (fun t _ => (rg t).2.neg)
    (fun t _ => curve t)
  change f 1 ≤ f 0 + deriv f 0 - b/2
  linarith

/-- Anchor-to-supremum gap in the metric residual used by the one-step
argument. The supremum is over every real dual point. -/
theorem anchor_gap {d m n} (q : Fin d → Quad m) (D : RMat d n)
    (w : Vec d) (v : Vec m) (rho : ℝ)
    (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1) (sym : ∀ i,(q i).M.IsHermitian)
    (lo : ∀ i x,sqNorm x ≤ x ⬝ᵥ ((q i).M *ᵥ x)) (rank : Function.Injective D.mulVec)
    (res : ∀ k, deriv (fun t : ℝ => objective q D 169 32 w (v+t • k)) 0 ≤
      rho*Real.sqrt (k ⬝ᵥ (metricM q w *ᵥ k))) :
    sSup (Set.range (objective q D 169 32 w)) ≤ objective q D 169 32 w v+rho^2 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨u,rfl⟩
  let k := u-v
  let b := k ⬝ᵥ (metricM q w *ᵥ k)
  have nn : 0 ≤ b := by
    simp only [b,metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le ((sqNorm_nonneg _).trans (lo i k)))
  have h := dual_segment q D 169 32 w v k (by norm_num) (by norm_num) hw mass sym lo rank
  have endPt : v+k=u := by dsimp [k]; abel
  simp only [one_smul,zero_smul,add_zero,endPt] at h
  have r := res k
  change _ ≤ rho*Real.sqrt b at r
  change _ ≤ _ + _ - (1-32/169)*b/2 at h
  nlinarith only [h,r,sq_nonneg (rho-Real.sqrt b/2),Real.sq_sqrt nn,nn]

end
end SaddleDualGap
