import SaddleVolume
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set
namespace SaddleLocalization
noncomputable section

/-- Integrate the actual second derivative on the whole closed unit segment.
No stationarity assumption on its left endpoint is needed. -/
theorem segment_lower (g v a : ℝ → ℝ) (curv : ℝ)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, curv ≤ a t) :
    g 0 + v 0 + curv/2 ≤ g 1 := by
  let S := Icc (0:ℝ) 1
  have mono {f f' : ℝ → ℝ} (h : ∀ t ∈ S, HasDerivAt f (f' t) t)
      (hp : ∀ t ∈ S, 0 ≤ f' t) : MonotoneOn f S :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hp t (interior_subset ht))
  have upstream : MonotoneOn (fun t => v t-curv*t) S := by
    apply mono (f' := fun t => a t-curv)
    · intro t ht
      simpa using (hv t ht).sub ((hasDerivAt_id t).const_mul curv)
    · intro t ht
      exact sub_nonneg.mpr (ha t ht)
  have hzero : (0:ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have hone : (1:ℝ) ∈ S := ⟨zero_le_one,le_rfl⟩
  have down : MonotoneOn (fun t => g t-v 0*t-(curv/2)*t^2) S := by
    apply mono (f' := fun t => v t-v 0-curv*t)
    · intro t ht
      convert ((hg t ht).sub ((hasDerivAt_id t).const_mul (v 0))).sub
        (((hasDerivAt_id t).pow 2).const_mul (curv/2)) using 1
      simp
      ring
    · intro t ht
      have hu := upstream hzero ht ht.1
      dsimp at hu
      linarith
  have hd := down hzero hone zero_le_one
  dsimp at hd
  linarith

/-- Extend the local lift to every feasible endpoint, using convexity only
through its segment chord. The local test is on the segment clipped at metric
radius one, which also covers trades on the simplex floor. -/
theorem globally_lower (F g v a : ℝ → ℝ) (r b eps gap : ℝ)
    (small : gap+eps+b < 275/1000)
    (anchor : F 0 ≤ g 0+gap)
    (chord : ∀ t ∈ Icc (0:ℝ) 1, F t ≤ (1-t)*F 0+t*F 1)
    (lift : g 1 ≤ F (if r ≤ 1 then 1 else 1/r))
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (a t) t)
    (slope : -eps-b*min r 1 ≤ v 0)
    (curve : ∀ t ∈ Icc (0:ℝ) 1, (55/100)*(min r 1)^2 ≤ a t) :
    g 0-eps-b^2 ≤ F 1 := by
  have quadratic := segment_lower g v a _ hg hv curve
  have localFee := SaddleVolume.local_minimum (min r 1) b
  have inside : g 0-eps-b^2 ≤ g 1 := by linarith
  by_cases h : r ≤ 1
  · simpa [h] using inside.trans lift
  · rw [if_neg h] at lift
    have hgt : 1 < r := lt_of_not_ge h
    have hmin : min r 1 = 1 := min_eq_right hgt.le
    rw [hmin] at slope quadratic
    have hh : F 0 < g 1 := by nlinarith
    have pos : 0 < 1/r := by positivity
    have upper : 1/r ≤ 1 := (div_le_one (by linarith)).mpr hgt.le
    have hc := chord (1/r) ⟨pos.le,upper⟩
    have inc : F 0 ≤ F 1 := by
      by_contra! hbad
      nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr hbad.le)]
    have bound : (1-1/r)*F 0+(1/r)*F 1 ≤ F 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr inc)]
    exact inside.trans (lift.trans (hc.trans bound))

#print axioms segment_lower
#print axioms globally_lower

/-- One round against any feasible endpoint, from the two actual derivatives
of the lifted objective, its slope/credit estimates, and the old dual gap. -/
theorem paid_endpoint (F g v a : ℝ → ℝ) (r b eps gap old loss credit s : ℝ)
    (small : gap+eps+b < 275/1000) (precision : 4*eps^2 ≤ eps) (hs : 0 ≤ s)
    (oldGap : old ≤ g 0-loss-credit+eps^2) (creditBound : 4*s ≤ credit)
    (movement : b^2 ≤ 3*s+3*eps^2) (anchor : F 0 ≤ g 0+gap)
    (chord : ∀ t ∈ Icc (0:ℝ) 1, F t ≤ (1-t)*F 0+t*F 1)
    (lift : g 1 ≤ F (if r ≤ 1 then 1 else 1/r))
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (a t) t)
    (slope : -eps-b*min r 1 ≤ v 0)
    (curve : ∀ t ∈ Icc (0:ℝ) 1, (55/100)*(min r 1)^2 ≤ a t) :
    loss+old-F 1 ≤ 2*eps := by
  have h := globally_lower F g v a r b eps gap small anchor chord lift hg hv slope curve
  linarith

#print axioms paid_endpoint
end
end SaddleLocalization
