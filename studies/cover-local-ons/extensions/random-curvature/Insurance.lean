import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Insurance

/-- One stopped factor conditioned on the past and the current market row. -/
structure Coin where
  prob : ℝ
  before : ℝ
  miss : ℝ
  hit : ℝ
  p0 : 0 ≤ prob
  p1 : prob ≤ 1
  m0 : 0 ≤ miss
  h0 : 0 ≤ hit
  drift : (1-prob)*miss + prob*hit ≤ before

noncomputable def prior : List Coin → ℝ
  | [] => 1
  | c :: cs => c.before * prior cs

/-- Integrate the independent next bits. No trajectory independence at
different dates is assumed. -/
noncomputable def next : List Coin → ℝ
  | [] => 1
  | c :: cs => (1-c.prob)*(c.miss*next cs) + c.prob*(c.hit*next cs)

theorem product_drift (cs : List Coin) : 0 ≤ next cs ∧ next cs ≤ prior cs := by
  induction cs with
  | nil => simp [prior, next]
  | cons c cs ih =>
    have m := add_nonneg (mul_nonneg (sub_nonneg.mpr c.p1) c.m0)
      (mul_nonneg c.p0 c.h0)
    have a := mul_le_mul_of_nonneg_right c.drift ih.1
    have b := mul_le_mul_of_nonneg_left ih.2 (m.trans c.drift)
    have z := mul_nonneg m ih.1
    simp only [next, prior]
    constructor <;> linarith

/-- A finite rooted outcome tree. An alarm at a node counts once, even
if its descendants would also be alarms. -/
inductive Tree where
  | leaf (capital : ℝ)
  | fork (capital q : ℝ) (left right : Tree)

def cap : Tree → ℝ
  | .leaf s => s
  | .fork s _ _ _ => s

noncomputable def crosses (level : ℝ) : Tree → ℝ
  | .leaf s => if level ≤ s then 1 else 0
  | .fork s q l r => if level ≤ s then 1 else
      (1-q)*crosses level l + q*crosses level r

inductive Valid : Tree → Prop where
  | leaf (s : ℝ) (pos : 0 ≤ s) : Valid (.leaf s)
  | fork {s q : ℝ} {l r : Tree} (p0 : 0 ≤ q) (p1 : q ≤ 1)
      (budget : (1-q)*cap l + q*cap r ≤ s)
      (left : Valid l) (right : Valid r) : Valid (.fork s q l r)

theorem maximal {t : Tree} (good : Valid t) (level : ℝ) :
    level * crosses level t ≤ cap t := by
  induction good with
  | leaf s pos =>
    by_cases hit : level ≤ s <;> simp [cap, crosses, hit, *]
  | @fork s q l r p0 p1 budget left right il ir =>
    by_cases hit : level ≤ s
    · simpa [cap, crosses, hit] using hit
    · simp only [crosses, if_neg hit, cap]
      have ml := mul_le_mul_of_nonneg_left il (sub_nonneg.mpr p1)
      have mr := mul_le_mul_of_nonneg_left ir p0
      linarith

end Insurance
#print axioms Insurance.product_drift
#print axioms Insurance.maximal
