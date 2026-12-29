import SaddleGram
import Mathlib.Tactic.FieldSimp

open Filter Topology
namespace SaddleLogDet
noncomputable section

theorem jet_affine (q s : ℝ) : Jet (fun t => q+s*t) q s 0 := by
  have hd (t : ℝ) : HasDerivAt (fun u => q+s*u) s t := by
    simpa using ((hasDerivAt_id t).const_mul s).const_add q
  exact ⟨by simp, fun _ => s, .of_forall hd, rfl, hasDerivAt_const 0 s⟩

theorem Jet.exp_zero {f : ℝ → ℝ} {a b : ℝ} (hf : Jet f 0 a b) :
    Jet (fun t => Real.exp (f t)) 1 a (a^2+b) := by
  obtain ⟨h0, df, hd, rfl, hdd⟩ := hf
  refine ⟨by simp [h0], fun t => Real.exp (f t)*df t,
    hd.mono (fun _ h => h.exp), by simp [h0], ?_⟩
  simpa [h0, sq] using hd.self_of_nhds.exp.mul hdd

def invRoot (s t : ℝ) := Real.exp ((-(1:ℝ)/2)*Real.log (1+s*t))

theorem jet_invRoot (s : ℝ) : Jet (invRoot s) 1 (-s/2) (3*s^2/4) := by
  have hl := (jet_affine 1 s).log_one
  have hm := (jet_const (-(1:ℝ)/2)).mul hl
  simp only [zero_mul, mul_zero, zero_add, add_zero, zero_sub] at hm
  convert hm.exp_zero using 1 <;> dsimp [invRoot] <;> ring

theorem invRoot_sq (s t : ℝ) (ht : 0 < 1+s*t) :
    invRoot s t*invRoot s t = (1+s*t)⁻¹ := by
  unfold invRoot
  rw [← Real.exp_add]
  have h (z : ℝ) : (-(1:ℝ)/2)*z+(-(1:ℝ)/2)*z = -z := by ring
  rw [h, Real.exp_neg, Real.exp_log ht]

/-- Each row is either a simplex barrier row or one dual-metric eigenvector.
The flag is true for a barrier row. -/
def factor (barrier : Bool) (s q z t : ℝ) : ℝ :=
  if barrier then q*(1+s*t)⁻¹ else (q+(-z)*t)*invRoot s t

def slope (b : Bool) (s q z : ℝ) : ℝ := if b then -q*s else -s*q/2-z
def accel (b : Bool) (s q z : ℝ) : ℝ := if b then 2*q*s^2 else 3*s^2*q/4+s*z

theorem factor_jet (b : Bool) (s q z : ℝ) :
    Jet (factor b s q z) q (slope b s q z) (accel b s q z) := by
  cases b with
  | false =>
    convert (jet_affine q (-z)).mul (jet_invRoot s) using 1 <;>
      dsimp [factor, slope, accel] <;> ring
  | true =>
    convert (jet_const q).mul (jet_affine 1 s).inv_one using 1 <;>
      dsimp [factor, slope, accel] <;> ring

def pencilPath {m n : ℕ} (bar : Fin m → Bool) (s : Fin m → ℝ)
    (Q Z : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) (t : ℝ) : ℝ :=
  ∑ k, if bar k then Q k i*Q k j/(1+s k*t)^2
       else ((Q k i-Z k i*t)*(Q k j-Z k j*t))/(1+s k*t)

/-- The dimension-free lower bound for the actual log determinant of the
normalized pencil along the joint line, in an eigenbasis of the relative
metric slope. No derivatives or volume inequalities are premises. -/
theorem pencil_lower {m n : ℕ} (bar : Fin m → Bool) (s : Fin m → ℝ)
    (Q Z : Matrix (Fin m) (Fin n) ℝ) (hq : Q.transpose*Q = 1) :
    -(2*∑ i, ∑ k, (if bar k then 0 else (Z k i)^2)) ≤
      deriv (deriv (fun t => Real.log (atTime (pencilPath bar s Q Z) t).det)) 0 := by
  let Y := fun k i => factor (bar k) (s k) (Q k i) (Z k i)
  let P : Matrix (Fin m) (Fin n) ℝ := Matrix.of
    (fun k i => slope (bar k) (s k) (Q k i) (Z k i))
  let C : Matrix (Fin m) (Fin n) ℝ := Matrix.of
    (fun k i => accel (bar k) (s k) (Q k i) (Z k i))
  have hl := gram_volume_lower Y Q P C hq (fun k i => factor_jet _ _ _ _)
  have localPos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, 0 < 1+s k*t := by
    apply Filter.eventually_all.mpr
    intro k
    have hpos : 0 < (fun t : ℝ => 1+s k*t) 0 := by simp
    exact (jet_affine 1 (s k)).first.continuousAt.eventually (lt_mem_nhds hpos)
  have eq : (fun t => Real.log (atTime (pencilPath bar s Q Z) t).det) =ᶠ[𝓝 0]
      (fun t => Real.log (atTime (gramPath Y) t).det) := by
    filter_upwards [localPos] with t ht
    congr 2
    ext i j
    simp only [atTime, Matrix.of_apply, pencilPath, gramPath]
    apply Finset.sum_congr rfl
    intro k _
    cases hb : bar k <;> simp only [Y, factor, hb, Bool.false_eq_true,
      if_false, if_true, div_eq_mul_inv]
    · rw [show ∀ a b c : ℝ, (a*c)*(b*c) = a*b*(c*c) by intros; ring,
          invRoot_sq _ _ (ht k)]
      ring
    · rw [← inv_pow]
      ring
  rw [eq.deriv.deriv_eq]
  refine le_trans ?_ hl
  have point (i : Fin n) (k : Fin m) :
      -(if bar k then 0 else (Z k i)^2) ≤ Q k i*C k i-(P k i)^2 := by
    cases hb : bar k <;> simp [C,P,accel,slope,hb] <;>
      nlinarith [sq_nonneg (s k*Q k i)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun k _ => point i k))
  simp only [Finset.sum_neg_distrib] at hs
  linarith

#print axioms pencil_lower
end
end SaddleLogDet
