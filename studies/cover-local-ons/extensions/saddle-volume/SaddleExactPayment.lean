import SaddleRates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SaddleExactPayment
noncomputable section

def movement (s : ℝ) := Real.sqrt (s/(1+s/2))+4*Real.sqrt 53*s/13
def payment (s : ℝ) := 16*Real.log (1+s/2)-(10/11)*(movement s)^2

/-- The rank-one update changes the dual norm of the observed return.
Here E is the old quadratic energy and z is the linearized return. -/
theorem updated_direction (s E z : ℝ) (sn : 0 ≤ s) (en : 0 ≤ E) (cs : z^2 ≤ s*E) :
    |z| ≤ Real.sqrt (s/(1+s/2))*Real.sqrt (E+z^2/2) := by
  have pos : 0 < 1+s/2 := by linarith
  have h : z^2 ≤ (s/(1+s/2))*(E+z^2/2) := by
    apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [show s/(1+s/2)*(E+z^2/2)*(1+s/2)=s*(E+z^2/2) by field_simp]
    nlinarith
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
  simpa only [sq_abs,mul_pow,Real.sq_sqrt (div_nonneg sn pos.le),
    Real.sq_sqrt (by positivity : 0 ≤ E+z^2/2)] using h

private theorem movement_bound (s : ℝ) (sn : 0 ≤ s) (cap : s ≤ 1/169) :
    0 ≤ movement s ∧ movement s ≤ (41/35)*Real.sqrt s := by
  have root := Real.sq_sqrt sn
  have rn := Real.sqrt_nonneg s
  have c : Real.sqrt 53 ≤ 233/32 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have z : 0 ≤ s/(1+s/2) := by positivity
  constructor
  · unfold movement; positivity
  unfold movement
  have ct := mul_le_mul_of_nonneg_right c sn
  by_cases split : s ≤ 1/196
  · have u : Real.sqrt s ≤ 1/14 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by norm_num); rw [root]; linarith
    have fr := Real.sqrt_le_sqrt (show s/(1+s/2) ≤ s by
      apply (div_le_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg s])
    nlinarith only [fr,ct,root,mul_le_mul_of_nonneg_right u rn,rn]
  · have u : Real.sqrt s ≤ 1/13 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by norm_num); rw [root]; linarith
    have frac : s/(1+s/2) ≤ (999/1000)^2*s := by
      apply (div_le_iff₀ (by positivity)).mpr
      have h : 1 ≤ (999/1000:ℝ)^2*(1+s/2) := by linarith [lt_of_not_ge split]
      nlinarith only [mul_le_mul_of_nonneg_right h sn]
    have fr : Real.sqrt (s/(1+s/2)) ≤ (999/1000)*Real.sqrt s := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity)
      simpa only [mul_pow,Real.sq_sqrt z,root] using frac
    nlinarith only [fr,ct,root,mul_le_mul_of_nonneg_right u rn,rn]

/-- Uniform lower bound on the nonlinear credit, including zero leverage. -/
theorem payment_floor (s : ℝ) (sn : 0 ≤ s) (cap : s ≤ 1/169) : (337/50)*s ≤ payment s := by
  obtain ⟨mn,mb⟩ := movement_bound s sn cap
  have move := pow_le_pow_left₀ mn mb 2
  rw [mul_pow,Real.sq_sqrt sn] at move
  have log := Real.le_log_one_add_of_nonneg (show 0 ≤ s/2 by positivity)
  have t : (5408/677)*s ≤ 16*(2*(s/2)/(s/2+2)) := by
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < s/2+2)).mp
    rw [show 16*(2*(s/2)/(s/2+2))*(s/2+2)=16*s by field_simp]
    nlinarith only [mul_le_mul_of_nonneg_right cap sn]
  unfold payment
  linarith only [move,t,log,sn]

/-- A local quadratic lower model after rounding extends to any feasible
endpoint, with the exact coefficient from square completion. The chord
may start on a boundary face. -/
theorem clipped_endpoint (F : ℝ → ℝ) (r anchor b err gap : ℝ)
    (atZero : F 0 ≤ anchor+gap) (margin : gap+err+b < 11/40)
    (chord : ∀ t ∈ Set.Icc (0:ℝ) 1,F t ≤ (1-t)*F 0+t*F 1)
    (localModel : ∀ t ∈ Set.Icc (0:ℝ) 1,t*r ≤ 1 →
      anchor-err-b*(t*r)+(11/40)*(t*r)^2 ≤ F t) :
    anchor-err-(10/11)*b^2 ≤ F 1 := by
  have square (x : ℝ) :
      anchor-err-(10/11)*b^2 ≤ anchor-err-b*x+(11/40)*x^2 := by
    nlinarith only [sq_nonneg (11*x-20*b)]
  by_cases inside : r ≤ 1
  · exact (square (1*r)).trans (localModel 1 ⟨zero_le_one,le_rfl⟩ (by simpa))
  have gt : 1 < r := lt_of_not_ge inside
  let t := 1/r
  have pos : 0 < t := one_div_pos.mpr (lt_trans zero_lt_one gt)
  have upper : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have clip : t*r=1 := by dsimp [t]; field_simp [show r ≠ 0 by linarith]
  have loc := localModel t ⟨pos.le,upper⟩ clip.le
  rw [clip] at loc
  have gain : F 0 < F t := by linarith only [loc,margin,atZero]
  have ch := chord t ⟨pos.le,upper⟩
  have rise : F 0 ≤ F 1 := by
    by_contra! bad
    nlinarith only [gain,ch,mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr bad.le)]
  have endpt : F t ≤ F 1 := by
    nlinarith only [ch,mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr rise)]
  exact (square 1).trans (loc.trans endpt)

/-- Exact restriction, followed by signed rounding. The anchor and the
clipped local movement bound are the two analytic inputs. -/
theorem rounded_step (s eps zeta old loss anchor next : ℝ)
    (sn : 0 ≤ s) (cap : s ≤ 1/169) (en : 0 ≤ eps) (small : eps ≤ 1/256)
    (budget : zeta ≤ eps)
    (atTrade : old+loss ≤ anchor+eps^2-16*Real.log (1+s/2))
    (lower : anchor-eps-zeta-(10/11)*(movement s+eps)^2 ≤ next) :
    loss+old-next+payment s ≤ (11/5)*eps := by
  have u : Real.sqrt s ≤ 1/13 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by norm_num)
    rw [Real.sq_sqrt sn]; linarith
  have b : movement s ≤ 1/10 := by linarith [(movement_bound s sn cap).2]
  unfold payment
  nlinarith only [atTrade,lower,budget,mul_le_mul_of_nonneg_right b en,
    mul_le_mul_of_nonneg_right small en,en]

/-- Payment against a feasible endpoint, from models tested only inside
the clipped ball and a bound at the rounded trading portfolio. -/
theorem endpoint_payment (F : ℝ → ℝ) (r s eps zeta old loss anchor : ℝ)
    (sn : 0 ≤ s) (cap : s ≤ 1/169) (en : 0 ≤ eps) (small : eps ≤ 1/256)
    (budget : zeta ≤ eps)
    (atTrade : old+loss ≤ anchor+eps^2-16*Real.log (1+s/2))
    (atZero : F 0 ≤ anchor+39/12500+zeta)
    (chord : ∀ t ∈ Set.Icc (0:ℝ) 1,F t ≤ (1-t)*F 0+t*F 1)
    (localModel : ∀ t ∈ Set.Icc (0:ℝ) 1,t*r ≤ 1 →
      anchor-eps-zeta-(movement s+eps)*(t*r)+(11/40)*(t*r)^2 ≤ F t) :
    loss+old-F 1+payment s ≤ (11/5)*eps := by
  have u : Real.sqrt s ≤ 1/13 := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by norm_num)
    rw [Real.sq_sqrt sn]; linarith
  have b : movement s ≤ 1/10 := by linarith [(movement_bound s sn cap).2]
  have global := clipped_endpoint F r anchor (movement s+eps) (eps+zeta) (39/12500+zeta)
    (by linarith) (by linarith) chord (fun t ht htr => by linarith only [localModel t ht htr])
  exact rounded_step s eps zeta old loss anchor (F 1) sn cap en small budget atTrade (by linarith)

end
end SaddleExactPayment
