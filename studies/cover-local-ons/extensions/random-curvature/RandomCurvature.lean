import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RandomCurvature

/-- Expectation under the two conditional Bernoulli outcomes. -/
def bern (q onMiss onHit : ℝ) : ℝ := (1-q)*onMiss + q*onHit

/-- At a fixed comparator the importance-weighted surrogate is unbiased. -/
theorem comparator_unbiased (q affine residual : ℝ) (hq : 0 < q) :
    bern q affine (affine + residual/q) = affine + residual := by
  unfold bern
  field_simp [hq.ne']
  <;> ring

/-- Scalar rank-one factor used for the conditional second moment. -/
theorem leverage_fraction (s q : ℝ) (hs : 0 ≤ s) (hq : 0 < q) :
    q * (s/(q+s))^2 ≤ s := by
  have hd : 0 < q+s := by linarith
  have h0 : 0 ≤ s/(q+s) := div_nonneg hs hd.le
  have h1 : s/(q+s) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have ha : q*(s/(q+s)) ≤ s := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith [sq_nonneg s]
  have hb := mul_le_mul_of_nonneg_left h1 (mul_nonneg hq.le h0)
  nlinarith

/-- Conditional mean square for the two actual nonnegative increment norms.
    The coefficient 1/4 is 2*μ/sqrt(λ) for μ=16 and λ=16384. -/
theorem conditional_square (s q b₀ b₁ : ℝ) (hs : 0 ≤ s)
    (hq : 0 < q) (hq1 : q ≤ 1) (h₀ : 0 ≤ b₀) (h₁ : 0 ≤ b₁)
    (u₀ : b₀ ≤ Real.sqrt s)
    (u₁ : b₁ ≤ Real.sqrt s + (s/(q+s))/4) :
    bern q (b₀^2) (b₁^2) ≤ (17/8)*s := by
  let a := Real.sqrt s
  let v := s/(q+s)
  have ha : a^2 = s := Real.sq_sqrt hs
  have hv : q*v^2 ≤ s := leverage_fraction s q hs hq
  have t₀ := mul_self_le_mul_self h₀ u₀
  have t₁ := mul_self_le_mul_self h₁ u₁
  have c₀ : b₀^2 ≤ 2*a^2 := by
    change b₀*b₀ ≤ a*a at t₀
    nlinarith [sq_nonneg a]
  have c₁ : b₁^2 ≤ 2*a^2+v^2/8 := by
    change b₁*b₁ ≤ (a+v/4)*(a+v/4) at t₁
    nlinarith [sq_nonneg (a-v/4)]
  have m₀ := mul_le_mul_of_nonneg_left c₀ (sub_nonneg.mpr hq1)
  have m₁ := mul_le_mul_of_nonneg_left c₁ hq.le
  unfold bern
  nlinarith

/-- The sampled log-determinant increment pays at least four leverages. -/
theorem volume_gain (s q : ℝ) (hs : 0 ≤ s) (hq : 0 < q) (hsq : s ≤ q) :
    4*s ≤ 8*q*Real.log (1+s/q) := by
  let x := s/q
  have hx : 0 ≤ x := div_nonneg hs hq.le
  have hx1 : x ≤ 1 := (div_le_iff₀ hq).2 (by linarith)
  have hp : 0 < 1+x := by linarith
  have hid : 1-(1+x)⁻¹ = x/(1+x) := by
    field_simp [hp.ne']
    <;> ring
  have hlog := Real.one_sub_inv_le_log_of_pos hp
  rw [hid] at hlog
  have half : x/2 ≤ x/(1+x) := by
    apply (le_div_iff₀ hp).2
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have ht := mul_le_mul_of_nonneg_left (half.trans hlog) hq.le
  have corr : q*x = s := by
    dsimp [x]
    field_simp [hq.ne']
  change 4*s ≤ 8*q*Real.log (1+x)
  linarith

/-- Conditional stability minus gain is at most ε−15s/8. -/
theorem net_update (s q b₀ b₁ ε miss : ℝ) (hs : 0 ≤ s)
    (hq : 0 < q) (hq1 : q ≤ 1) (hsq : s ≤ q)
    (h₀ : 0 ≤ b₀) (h₁ : 0 ≤ b₁) (u₀ : b₀ ≤ Real.sqrt s)
    (u₁ : b₁ ≤ Real.sqrt s + (s/(q+s))/4)
    (account : miss ≤ ε + bern q (b₀^2) (b₁^2) - 8*q*Real.log (1+s/q)) :
    miss ≤ ε - (15/8)*s := by
  linarith [conditional_square s q b₀ b₁ hs hq hq1 h₀ h₁ u₀ u₁,
    volume_gain s q hs hq hsq]

/-- A concrete pair of completed epochs and retained hits since the last
    reset. A hit closing the current epoch belongs to the closing epoch. -/
def hitStep (M : Nat) (state : Nat × Nat) (hit : Bool) : Nat × Nat :=
  if hit then
    if state.2+1=M then (state.1+1,0) else (state.1,state.2+1)
  else state

theorem mass_step (M : Nat) (state : Nat × Nat) (hit : Bool) :
    M*(hitStep M state hit).1 + (hitStep M state hit).2 =
      M*state.1+state.2+hit.toNat := by
  cases hit with
  | false => simp [hitStep]
  | true =>
    by_cases h : state.2+1 = M
    · simp [hitStep, h, Nat.mul_succ]
      omega
    · simp [hitStep, h]
      omega

/-- The list has newest outcome first, so the tail is its prior state. -/
def run (M : Nat) : List Bool → Nat × Nat
  | [] => (0,0)
  | x :: xs => hitStep M (run M xs) x

theorem epoch_identity (M : Nat) (xs : List Bool) :
    M*(run M xs).1 + (run M xs).2 = (xs.map Bool.toNat).sum := by
  induction xs with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run, mass_step, List.map_cons, List.sum_cons, ih]
    omega

theorem paid_resets (M : Nat) (xs : List Bool) :
    M*(run M xs).1 ≤ (xs.map Bool.toNat).sum := by
  have h := epoch_identity M xs
  omega

/-- If each conditional probability is at most leverage plus the dyadic
    allowance, at most one extra expected hit is incurred over the stream. -/
theorem probability_budget (s q : List ℝ) (e : ℝ) (T : Nat)
    (paired : List.Forall₂ (fun a b => b ≤ a+e) s q)
    (len : s.length = T) (budget : (T:ℝ)*e ≤ 1) :
    q.sum ≤ s.sum + 1 := by
  have aux : ∀ {u v : List ℝ}, List.Forall₂ (fun a b => b ≤ a+e) u v →
      v.sum ≤ u.sum + (u.length:ℝ)*e := by
    intro u v pair
    induction pair with
    | nil => simp
    | cons first rest ih =>
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have h := aux paired
  rw [len] at h
  linarith

/-- Absorption after expectation. 'regret' includes the at-most-one
    comparator smoothing cost. The per-round variational error totals 1/16. -/
theorem restart_absorption (B M leverage epochs regret : ℝ)
    (hB : 0 ≤ B) (hM : 0 < M) (cap : 2*B ≤ M) (hs : 0 ≤ leverage)
    (count : epochs ≤ 1+(1+leverage)/M)
    (cost : regret ≤ 1+1/16+B*epochs-leverage) : regret ≤ B+2 := by
  have h₀ := mul_le_mul_of_nonneg_left count hB
  have hm : B*((1+leverage)/M) ≤ (1+leverage)/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hM).2
    nlinarith [mul_nonneg (show 0 ≤ 1+leverage by linarith) (sub_nonneg.mpr cap)]
  linarith

#print axioms comparator_unbiased
#print axioms leverage_fraction
#print axioms conditional_square
#print axioms volume_gain
#print axioms net_update
#print axioms mass_step
#print axioms epoch_identity
#print axioms paid_resets
#print axioms probability_budget
#print axioms restart_absorption
end RandomCurvature
