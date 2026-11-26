import Init

/-! Finite history movement and local compression certificates for VB-FTRL.
The algebra is polymorphic in a linearly ordered field. The analytic
stationarity equations and the trace bounds are explicit hypotheses. -/
namespace CoverPortfolio
open Std Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

def total {ι : Type} (xs : List ι) (f : ι → F) : F :=
  xs.foldr (fun i acc => f i + acc) 0

theorem total_mono {ι : Type} (xs : List ι) (f g : ι → F)
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total, Std.le_refl]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by intro i hi; exact h i (by simp [hi]))
    change f x + total xs f ≤ g x + total xs g
    grind

/- The ratio is the same row's return at the later portfolio divided
by its return at the earlier portfolio. -/
structure Row (F : Type) where
  mass : F
  ratio : F
  oldLev : F
  newLev : F

def oldDir (r : Row F) := 1 - r.ratio
def newDir (r : Row F) := r.ratio⁻¹ - 1

theorem row_displacement (r : Row F) (hp : 0 < r.ratio) :
    newDir r - oldDir r = (r.ratio - 1) * (r.ratio - 1) * r.ratio⁻¹ := by
  have hc := Field.mul_inv_cancel (Preorder.ne_of_gt hp)
  unfold newDir oldDir
  grind

theorem history_displacement (xs : List (Row F)) (hp : ∀ r ∈ xs, 0 < r.ratio) :
    total xs (fun r => r.mass * ((r.ratio - 1) * (r.ratio - 1) * r.ratio⁻¹)) =
    total xs (fun r => r.mass * newDir r) - total xs (fun r => r.mass * oldDir r) := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    have hr := row_displacement x (hp x (by simp))
    have ht := ih (by intro r h; exact hp r (by simp [h]))
    simp only [total, List.foldr_cons] at ht ⊢
    grind

/-- Block movement from the stationarity equations and leverage masses.
The arrivals have unit mass in the paper, but only their total mass
enters this statement. -/
theorem movement (old fresh : List (Row F)) (μ n : F) (hμ : 0 ≤ μ)
    (hp : ∀ r ∈ old ++ fresh, 0 < r.ratio)
    (ha : ∀ r ∈ fresh, 0 ≤ r.mass)
    (hl : ∀ r ∈ old, 0 ≤ r.oldLev)
    (hk : ∀ r ∈ old ++ fresh, 0 ≤ r.newLev)
    (tr0 : total old Row.oldLev = n) (tr1 : total (old ++ fresh) Row.newLev = n)
    (stat0 : total old (fun r => r.mass * oldDir r) +
      μ * total old (fun r => r.oldLev * oldDir r) = 0)
    (stat1 : total old (fun r => r.mass * newDir r) +
      total fresh (fun r => r.mass * newDir r) +
      μ * total (old ++ fresh) (fun r => r.newLev * newDir r) = 0) :
    total old (fun r => r.mass * ((r.ratio - 1) * (r.ratio - 1) * r.ratio⁻¹)) ≤
      total fresh Row.mass + 2 * μ * n := by
  have upper : total old (fun r => r.oldLev * oldDir r) ≤ n := by
    rw [← tr0]
    apply total_mono
    intro r hr
    have hpos := hp r (by simp [hr])
    have h := OrderedRing.mul_nonneg (hl r hr) (Preorder.le_of_lt hpos)
    unfold oldDir
    grind
  have lower {ι : Type} (xs : List ι) (w u : ι → F)
      (hw : ∀ i ∈ xs, 0 ≤ w i) (hu : ∀ i ∈ xs, 0 < u i) :
      0 ≤ total xs (fun i => w i * ((u i)⁻¹ - 1)) + total xs w := by
    induction xs with
    | nil => simp [total]; grind
    | cons x xs ih =>
      have ht := ih (by intro i h; exact hw i (by simp [h]))
        (by intro i h; exact hu i (by simp [h]))
      have h := OrderedRing.mul_nonneg (hw x (by simp))
        (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (hu x (by simp))))
      simp only [total, List.foldr_cons] at ht ⊢
      grind
  have arrivals := lower fresh Row.mass Row.ratio ha
    (by intro r hr; exact hp r (by simp [hr]))
  have newLev := lower (old ++ fresh) Row.newLev Row.ratio hk hp
  change 0 ≤ total fresh (fun r => r.mass * newDir r) + total fresh Row.mass at arrivals
  change 0 ≤ total (old ++ fresh) (fun r => r.newLev * newDir r) +
    total (old ++ fresh) Row.newLev at newLev
  rw [tr1] at newLev
  have h₀ := OrderedRing.mul_le_mul_of_nonneg_left upper hμ
  have h₁ := OrderedRing.mul_nonneg hμ newLev
  rw [history_displacement old (by intro r hr; exact hp r (by simp [hr]))]
  grind

/-- Comparison on the local ball, after convex localization places
the approximate minimizer inside it. The additive offset is unrestricted. -/
theorem local_gap (P Q : α → F) (v w : α) (c ε gap : F)
    (hv : Q v ≤ Q w) (hw : Q w + c ≤ P w + ε)
    (he : P v ≤ Q v + c + ε) (hg : P w + gap ≤ P v) : gap ≤ 2 * ε := by
  grind

/-- Clear denominators in the final leverage inequality. The conclusion
is twice the maximum surviving normalized displacement at most ρ. -/
theorem survivor_radius (b K ρ : F) (hb : 0 ≤ b) (hk : 0 ≤ K)
    (hr : 0 < ρ) (hr1 : ρ ≤ 1)
    (energy : 32*(K+1)*b*b ≤ ρ*ρ*(2+(1+b)*K)) : 2*b ≤ ρ := by
  apply Classical.byContradiction
  intro hn
  have hlt := LinearOrder.lt_of_not_le hn
  have hbpos : 0 < 2*b := by grind
  have h₁ := OrderedRing.mul_lt_mul_of_pos_right hlt hr
  have h₂ := OrderedRing.mul_lt_mul_of_pos_left hlt hbpos
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hr1 (Preorder.le_of_lt hr)
  have h₄ : ρ*ρ ≤ 2*b := by grind
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₄ hb
  have h₆ : ρ*ρ + ρ*ρ*b ≤ 6*b*b := by grind
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right h₆ hk
  have h₈ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb hb) hk
  have h₉ := OrderedRing.mul_nonneg hb hb
  grind

/-- A convex surrogate with strictly higher boundary values cannot
have a minimizer outside the ball. The radius and segment laws are
given in affine coordinates about the source minimizer w. -/
theorem localize (Q rad : α → F) (seg : α → F → α) (w v : α) (R : F)
    (hR : 0 < R) (hmin : Q v ≤ Q w)
    (dist : ∀ x θ, 0 ≤ θ → θ ≤ 1 → rad (seg x θ) = θ * rad x)
    (conv : ∀ x θ, 0 ≤ θ → θ ≤ 1 → Q (seg x θ) ≤ (1-θ)*Q w + θ*Q x)
    (sphere : ∀ y, rad y = R → Q w < Q y) : rad v < R := by
  apply Classical.byContradiction
  intro hn
  have hrv : R ≤ rad v := by grind
  have hp : 0 < rad v := by grind
  have hi := Field.IsOrdered.inv_pos_iff.mpr hp
  have hc := Field.mul_inv_cancel (Preorder.ne_of_gt hp)
  let θ := R * (rad v)⁻¹
  have hθ := OrderedRing.mul_nonneg (Preorder.le_of_lt hR) (Preorder.le_of_lt hi)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hrv (Preorder.le_of_lt hi)
  have ht : θ ≤ 1 := by dsimp [θ]; grind
  have hs := dist v θ hθ ht
  have hrad : rad (seg v θ) = R := by dsimp [θ] at hs; grind
  have hbad := sphere (seg v θ) hrad
  have hcv := conv v θ hθ ht
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hmin hθ
  change θ * Q v ≤ θ * Q w at hmul
  grind

/-- Local comparison on a ball, from quadratic growth and convexity
along segments. The surrogate need only be accurate inside this ball. -/
theorem local_minimizer_stability (P Q rad : α → F) (seg : α → F → α)
    (w v : α) (R c ε curvature : F) (hR : 0 < R) (atCenter : rad w = 0)
    (minimum : Q v ≤ Q w)
    (dist : ∀ x θ, 0 ≤ θ → θ ≤ 1 → rad (seg x θ) = θ * rad x)
    (conv : ∀ x θ, 0 ≤ θ → θ ≤ 1 → Q (seg x θ) ≤ (1-θ)*Q w + θ*Q x)
    (growth : ∀ x, P w + curvature*(rad x)^2 ≤ P x)
    (approx : ∀ x, rad x ≤ R → P x ≤ Q x + c + ε ∧ Q x + c ≤ P x + ε)
    (margin : 2*ε < curvature*R^2) : rad v < R ∧ curvature*(rad v)^2 ≤ 2*ε := by
  have center := approx w (by rw [atCenter]; exact Preorder.le_of_lt hR)
  have sphere (y : α) (hy : rad y = R) : Q w < Q y := by
    have bound := approx y (by grind)
    have h := growth y
    rw [hy] at h
    grind
  have located := localize Q rad seg w v R hR minimum dist conv sphere
  exact ⟨located, local_gap P Q v w c ε _ minimum center.2
    (approx v (Preorder.le_of_lt located)).1 (growth v)⟩

/-- One bound per link on an actual ancestry chain at a single prefix. -/
theorem chain_error (distance : α → α → F) (base : α) (v : Nat → α)
    (budget : Nat → F) (n : Nat) (initial : distance base (v 0) ≤ 0)
    (triangle : ∀ a b c, distance a c ≤ distance a b + distance b c)
    (links : ∀ i < n, distance (v i) (v (i+1)) ≤ budget i) :
    distance base (v n) ≤ total (List.range n) budget := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    have h := ih (by intro i hi; exact links i (by omega))
    have t := triangle base (v n) (v (n+1))
    have b := links n (by omega)
    have append_last (xs : List Nat) : total (xs ++ [n]) budget = total xs budget + budget n := by
      induction xs with
      | nil => simp [total]; grind
      | cons i xs ih =>
        change budget i + total (xs ++ [n]) budget = (budget i + total xs budget) + budget n
        rw [ih]; grind
    rw [List.range_succ, append_last]
    grind

theorem total_add {ι : Type} (xs : List ι) (f g : ι → F) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons i xs ih => simp only [total, List.foldr_cons] at ih ⊢; grind

theorem total_smul {ι : Type} (xs : List ι) (f : ι → F) (a : F) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp [total]; grind
  | cons i xs ih => simp only [total, List.foldr_cons] at ih ⊢; grind

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem total_zero {ι : Type} (xs : List ι) : total xs (fun _ => (0 : F)) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change 0 + total xs _ = 0; rw [ih]; grind

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem total_congr {ι : Type} (xs : List ι) (f g : ι → F)
    (h : ∀ i ∈ xs, f i = g i) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change f i + total xs f = g i + total xs g
    rw [h i (by simp), ih (by intro k hk; exact h k (by simp [hk]))]

theorem total_swap {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι → κ → F) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons i xs ih =>
    change total ys (f i) + total xs (fun k => total ys (f k)) =
      total ys (fun j => f i j + total xs (fun k => f k j))
    rw [total_add,ih]

/-- Trace identity for weighted leverage. Only the diagonal of the
matrix product H times its inverse needs to be supplied. -/
theorem leverage_trace {ι κ : Type} (rows : List ι) (axes : List κ)
    (mass : ι → F) (r : ι → κ → F) (H V : κ → κ → F)
    (cov : ∀ j ∈ axes, ∀ k ∈ axes, H j k = total rows (fun i => mass i * r i j * r i k))
    (inverse : ∀ j ∈ axes, total axes (fun k => H j k * V k j) = 1) :
    total rows (fun i => total axes (fun j => total axes
      (fun k => V k j * (mass i * r i j * r i k)))) = total axes (fun _ => 1) := by
  rw [total_swap]
  apply total_congr
  intro j hj
  change total rows (fun i => total axes (fun k => V k j * (mass i * r i j * r i k))) = 1
  rw [total_swap, ← inverse j hj]
  apply total_congr
  intro k hk
  change total rows (fun i => V k j * (mass i * r i j * r i k)) = H j k * V k j
  rw [total_smul, ← cov j hj k hk]
  grind

/-- A denominator for the one-sided Huber bound may be any majorant
of the positive wealth ratio. In particular take D = 1 + |u-1|. -/
theorem huber_minorant (u D : F) (hu : 0 < u) (hD : u ≤ D) :
    (u-1)^2 * D⁻¹ ≤ (u-1)^2 * u⁻¹ := by
  have hp : 0 < D := by grind
  have hi := OrderedRing.mul_le_mul_of_nonneg_right hD
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hu))
  have hj := OrderedRing.mul_le_mul_of_nonneg_right hi
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hp))
  have hc := Field.mul_inv_cancel (Preorder.ne_of_gt hu)
  have hd := Field.mul_inv_cancel (Preorder.ne_of_gt hp)
  have rearrange : D*u⁻¹*D⁻¹ = (D*D⁻¹)*u⁻¹ := by grind
  rw [hc,rearrange,hd,Semiring.one_mul,Semiring.one_mul] at hj
  have hinv : D⁻¹ ≤ u⁻¹ := hj
  exact OrderedRing.mul_le_mul_of_nonneg_left hinv OrderedRing.sq_nonneg

/-- A null direction of a feature matrix preserves the entire column's
weighted moment after one elimination, for any step length. -/
theorem preserve_moment {ι : Type} (xs : List ι) (w h f : ι → F) (t : F)
    (null : total xs (fun i => h i * f i) = 0) :
    total xs (fun i => (w i - t*h i)*f i) = total xs (fun i => w i*f i) := by
  have he : (fun i => (w i - t*h i)*f i) =
      (fun i => w i*f i + (-t)*(h i*f i)) := by funext i; grind
  rw [he, total_add, total_smul, null]
  grind

/-- Sum of one-round additive comparison losses, for a comparator
value C and any supplied per-round budgets. -/
theorem transfer_regret {ι : Type} (rounds : List ι) (actual exactLoss budget : ι → F)
    (C R ε : F) (h : ∀ i ∈ rounds, actual i ≤ exactLoss i + budget i)
    (base : total rounds exactLoss - C ≤ R) (err : total rounds budget ≤ ε) :
    total rounds actual - C ≤ R + ε := by
  have hs := total_mono rounds _ _ h
  rw [total_add] at hs
  grind

/-- The previous completed parent is available at birth and covers the
entire four-block child interval. Includes the startup fallback. -/
theorem parent_schedule (m P B : Nat) (hP : 0 < P) (hB : 2*B ≤ P) :
    let p := (m/P - 1)*P
    (p = 0 → m < 2*P) ∧
    (0 < p → p + P ≤ m ∧ m < p + 2*P ∧ m + 4*B ≤ p + 4*P) := by
  have hm := Nat.mod_add_div m P
  have hr := Nat.mod_lt m hP
  cases hx : m/P with
  | zero => simp [hx] at hm ⊢; omega
  | succ k =>
    rw [hx, Nat.mul_succ] at hm
    simp only [Nat.succ_sub_one, Nat.mul_comm k P]
    omega

/-- A job of W primitive operations can be scheduled at the same
integer quota on each of B rounds, including the divisible case. -/
theorem work_quota (W B : Nat) (hB : 0 < B) :
    W ≤ B * ((W+B-1)/B) := by
  have h := Nat.mod_add_div (W+B-1) B
  have r := Nat.mod_lt (W+B-1) hB
  omega

def phaseHorizon (j : Nat) := 2^(2^j)
def phaseLogSum : Nat → Nat
  | 0 => 1
  | j+1 => phaseLogSum j + 2^(j+1)

theorem phase_log_budget (j : Nat) : phaseLogSum j + 1 = 2*(2^j) := by
  induction j with
  | zero => decide
  | succ j ih => simp only [phaseLogSum,Nat.pow_succ]; omega

theorem phase_square (j : Nat) : phaseHorizon (j+1) = phaseHorizon j * phaseHorizon j := by
  unfold phaseHorizon
  rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]

theorem phase_work_horizon (j t : Nat) (observed : phaseHorizon j ≤ t) :
    phaseHorizon (j+1) ≤ t*t := by
  rw [phase_square]
  exact Nat.mul_le_mul observed observed

end CoverPortfolio
