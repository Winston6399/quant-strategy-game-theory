import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace SaddleVolume

/-- The frame estimate in the proof, with the two normalized contractions as hypotheses. -/
theorem frame_bound {m d n : ℕ} (u : Fin m → Fin d → ℝ) (b : Fin d → Fin n → ℝ)
    (invLam energy : ℝ) (hl : 0 ≤ invLam)
    (coord : ∀ a : Fin d → ℝ,
      ∑ j, (∑ i, a i * b i j)^2 ≤ invLam * ∑ i, (a i)^2)
    (effects : ∑ k, ∑ i, (u k i)^2 ≤ energy) :
    ∑ k, ∑ j, (∑ i, u k i*b i j)^2 ≤ invLam*energy := by
  calc
    _ ≤ ∑ k, invLam * ∑ i, (u k i)^2 := Finset.sum_le_sum (fun k _ => coord (u k))
    _ = invLam * ∑ k, ∑ i, (u k i)^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left effects hl

/-- Squared Frobenius bound for the symmetrized first derivative of a Gram matrix. -/
theorem symmetrize {n : ℕ} (a : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (a i j + a j i)^2 ≤ 4 * ∑ i, ∑ j, (a i j)^2 := by
  calc
    _ ≤ ∑ i, ∑ j, (2*(a i j)^2 + 2*(a j i)^2) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        nlinarith [sq_nonneg (a i j-a j i)]
    _ = 2 * (∑ i, ∑ j, (a i j)^2) + 2 * (∑ j, ∑ i, (a i j)^2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (Fin n))) (f := fun j i => (a i j)^2)]
      ring

/-- The lower-block cross terms cancel for each entry of S A and Z. -/
theorem gram_cancellation (s z : ℝ) :
    3*s^2/4+s*z-(-s/2-z)^2 = s^2/2-z^2 := by ring

/-- Curvature assembly from the differentiated Gram formula, in squared norms. -/
theorem joint_curvature (second innerD2 firstSq symSq barSq saSq zSq bound : ℝ)
    (gram : second = innerD2+firstSq-symSq/2)
    (sym : symSq ≤ 4*firstSq)
    (blocks : innerD2-firstSq = barSq+saSq/2-zSq)
    (bar : 0 ≤ barSq) (sa : 0 ≤ saSq) (frame : zSq ≤ bound) :
    -bound ≤ second := by linarith

/-- Local quadratic lower bound on the lifted path with the constants of the paper. -/
theorem lift_curvature (a b coeff : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcoeff : a*(13/14)^2+b*(1-3/13-32*(1+1/13)/169) ≤ coeff) :
    (55/100)*(a+b) ≤ coeff := by linarith

/-- Completing the square in the metric radius costs at most b². -/
theorem local_minimum (r b : ℝ) :
    -(b^2) ≤ -b*r + (275/1000)*r^2 := by nlinarith [sq_nonneg (b-r/2), sq_nonneg r]

/-- Equation (one-trade inequality) after the metric and volume bounds. -/
theorem paid_step (oldVal minOld minNew loss credit b2 s eps : ℝ)
    (small : eps^2*4 ≤ eps) (hs : 0 ≤ s)
    (anchor : minOld ≤ oldVal+eps^2)
    (localBound : oldVal+loss+credit-eps-b2 ≤ minNew)
    (creditBound : 4*s ≤ credit) (movement : b2 ≤ 3*s+3*eps^2) :
    loss + minOld - minNew ≤ 2*eps := by linarith

/-- Pathwise telescoping for the changing compressed states. -/
theorem pathwise (N : ℕ) (loss pot : ℕ → ℝ) (fee : ℝ)
    (step : ∀ i, i < N → loss i + pot i - pot (i+1) ≤ fee) :
    ∑ i ∈ Finset.range N, loss i ≤ (N:ℝ)*fee + pot N - pot 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have hlast := step n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    linarith

#print axioms frame_bound
#print axioms symmetrize
#print axioms gram_cancellation
#print axioms joint_curvature
#print axioms lift_curvature
#print axioms local_minimum
#print axioms paid_step
#print axioms pathwise
end SaddleVolume
