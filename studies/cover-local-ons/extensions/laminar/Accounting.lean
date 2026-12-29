import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

namespace Laminar

/-- A deletion can reverse one potential increment and lose one prediction. -/
theorem deletion {gain old new D : ℝ} (hD : 0 < D)
    (hg : 1 ≤ D * gain) (ho : 0 ≤ old) (hr : new ≤ D * old) :
    new ≤ D^2 * gain * old := by
  have h := mul_le_mul_of_nonneg_right hg (mul_nonneg hD.le ho)
  nlinarith

/-- Telescope arbitrary (log gain, log potential after step, charge) triples. -/
def valid (z : ℝ) : List (ℝ × ℝ × ℝ) → Prop
  | [] => True
  | (g,v,c) :: xs => v-z ≤ g+c ∧ valid v xs

def lastPotential (z : ℝ) : List (ℝ × ℝ × ℝ) → ℝ
  | [] => z
  | (_,v,_) :: xs => lastPotential v xs

theorem telescope (xs : List (ℝ × ℝ × ℝ)) (z : ℝ) (h : valid z xs) :
    lastPotential z xs-z ≤ (xs.map (fun e => e.1+e.2.2)).sum := by
  induction xs generalizing z with
  | nil => simp [lastPotential]
  | cons x xs ih =>
    obtain ⟨g,v,c⟩ := x
    obtain ⟨head,tail⟩ := h
    have hh := ih v tail
    simp only [lastPotential,List.map_cons,List.sum_cons]
    linarith

/-- Gain on a two-level support factors through its conditional split. -/
theorem split_gain (m p a b : ℝ) :
    m*p*a+(m-m*p)*b = m*(p*a+(1-p)*b) := by ring

#print axioms deletion
#print axioms telescope
#print axioms split_gain
end Laminar
