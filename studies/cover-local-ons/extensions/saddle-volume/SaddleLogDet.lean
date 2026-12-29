import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open Filter Topology
open scoped BigOperators
namespace SaddleLogDet
noncomputable section

/-- A second-order scalar germ at zero. The first derivative is witnessed
on a neighborhood, so the last field really is a second derivative. -/
def Jet (f : ℝ → ℝ) (v a b : ℝ) : Prop :=
  f 0 = v ∧ ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) ∧
    d 0 = a ∧ HasDerivAt d b 0

theorem Jet.second {f : ℝ → ℝ} {v a b : ℝ} (h : Jet f v a b) :
    deriv (deriv f) 0 = b := by
  obtain ⟨_, d, hd, _, hdd⟩ := h
  have eq : deriv f =ᶠ[𝓝 0] d := hd.mono (fun _ h' => h'.deriv)
  exact (hdd.congr_of_eventuallyEq eq).deriv

theorem Jet.first {f : ℝ → ℝ} {v a b : ℝ} (h : Jet f v a b) :
    HasDerivAt f a 0 := by
  obtain ⟨_, d, hd, rfl, _⟩ := h
  exact hd.self_of_nhds

theorem jet_const (c : ℝ) : Jet (fun _ => c) c 0 0 :=
  ⟨rfl, fun _ => 0, .of_forall (fun t => hasDerivAt_const t c), rfl,
    hasDerivAt_const 0 0⟩

theorem Jet.add {f g : ℝ → ℝ} {v a b w c e : ℝ}
    (hf : Jet f v a b) (hg : Jet g w c e) :
    Jet (fun t => f t+g t) (v+w) (a+c) (b+e) := by
  obtain ⟨rfl, df, hd, rfl, hdd⟩ := hf
  obtain ⟨rfl, dg, he, rfl, hee⟩ := hg
  exact ⟨rfl, fun t => df t+dg t, (hd.and he).mono (fun _ h => h.1.add h.2),
    rfl, hdd.add hee⟩

theorem Jet.sub {f g : ℝ → ℝ} {v a b w c e : ℝ}
    (hf : Jet f v a b) (hg : Jet g w c e) :
    Jet (fun t => f t-g t) (v-w) (a-c) (b-e) := by
  obtain ⟨rfl, df, hd, rfl, hdd⟩ := hf
  obtain ⟨rfl, dg, he, rfl, hee⟩ := hg
  exact ⟨rfl, fun t => df t-dg t, (hd.and he).mono (fun _ h => h.1.sub h.2),
    rfl, hdd.sub hee⟩

theorem Jet.mul {f g : ℝ → ℝ} {v a b w c e : ℝ}
    (hf : Jet f v a b) (hg : Jet g w c e) :
    Jet (fun t => f t*g t) (v*w) (a*w+v*c) (b*w+2*a*c+v*e) := by
  obtain ⟨rfl, df, hd, rfl, hdd⟩ := hf
  obtain ⟨rfl, dg, he, rfl, hee⟩ := hg
  refine ⟨rfl, fun t => df t*g t+f t*dg t,
    (hd.and he).mono (fun _ h => h.1.mul h.2), rfl, ?_⟩
  convert (hdd.mul he.self_of_nhds).add (hd.self_of_nhds.mul hee) using 1
  ring

theorem Jet.log_one {f : ℝ → ℝ} {a b : ℝ} (h : Jet f 1 a b) :
    Jet (fun t => Real.log (f t)) 0 a (b-a^2) := by
  obtain ⟨h0, d, hd, rfl, hdd⟩ := h
  have hn : f 0 ≠ 0 := by simp [h0]
  have localNZ := hd.self_of_nhds.continuousAt.eventually_ne hn
  refine ⟨by simp [h0], fun t => d t/f t,
    (hd.and localNZ).mono (fun _ q => q.1.log q.2), by simp [h0], ?_⟩
  simpa [h0, sq] using hdd.div hd.self_of_nhds hn

theorem Jet.inv_one {f : ℝ → ℝ} {a b : ℝ} (h : Jet f 1 a b) :
    Jet (fun t => (f t)⁻¹) 1 (-a) (2*a^2-b) := by
  obtain ⟨h0, d, hd, rfl, hdd⟩ := h
  have h := hd.self_of_nhds
  have hn : f 0 ≠ 0 := by simp [h0]
  have hn' : f 0*f 0 ≠ 0 := mul_ne_zero hn hn
  have localNZ := h.continuousAt.eventually_ne hn
  refine ⟨by simp [h0], fun t => -(d t)/(f t*f t),
    (hd.and localNZ).mono (fun _ q => ?_), by simp [h0], ?_⟩
  · simpa [sq, neg_div] using q.1.inv q.2
  · convert hdd.neg.div (h.mul h) hn' using 1
    simp [h0]
    ring

/-- The normalized Newton/Schur complement of the first pivot. -/
def schur {n : ℕ} (K : Fin (n+1) → Fin (n+1) → ℝ → ℝ) :
    Fin n → Fin n → ℝ → ℝ := fun i j t =>
  K i.succ j.succ t - (K i.succ 0 t * K 0 j.succ t) * (K 0 0 t)⁻¹

/-- Sum of logarithms of successive elimination pivots. -/
def pivotLog : (n : ℕ) → (Fin n → Fin n → ℝ → ℝ) → ℝ → ℝ
  | 0, _ => fun _ => 0
  | n+1, K => fun t => Real.log (K 0 0 t) + pivotLog n (schur K) t

theorem schur_jet {n : ℕ} {K : Fin (n+1) → Fin (n+1) → ℝ → ℝ}
    {A B : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ i j, Jet (K i j) (if i=j then 1 else 0) (A i j) (B i j))
    (i j : Fin n) :
    Jet (schur K i j) (if i=j then 1 else 0) (A i.succ j.succ)
      (B i.succ j.succ - 2*A i.succ 0*A 0 j.succ) := by
  have h0 : Jet (K 0 0) 1 (A 0 0) (B 0 0) := by simpa using h 0 0
  simpa [schur, (Fin.succ_ne_zero j).symm] using (h i.succ j.succ).sub
    (((h i.succ 0).mul (h 0 j.succ)).mul h0.inv_one)

/-- Actual second derivative of the log-pivot sum for every matrix path at
the identity. Symmetry of the tangent is unnecessary. -/
theorem pivot_jet (n : ℕ) (K : Fin n → Fin n → ℝ → ℝ) (A B : Fin n → Fin n → ℝ)
    (h : ∀ i j, Jet (K i j) (if i=j then 1 else 0) (A i j) (B i j)) :
    Jet (pivotLog n K) 0 (∑ i, A i i)
      ((∑ i, B i i) - ∑ i, ∑ j, A i j * A j i) := by
  induction n with
  | zero => simpa [pivotLog] using jet_const 0
  | succ n ih =>
    have h0 : Jet (K 0 0) 1 (A 0 0) (B 0 0) := by simpa using h 0 0
    have hs := ih (schur K) _ _ (schur_jet h)
    have hp := h0.log_one.add hs
    unfold pivotLog
    convert hp using 1
    all_goals simp only [add_zero, Fin.sum_univ_succ, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    all_goals first | rfl | (simp only [mul_comm (A 0 _), sq]; ring)

end
end SaddleLogDet
