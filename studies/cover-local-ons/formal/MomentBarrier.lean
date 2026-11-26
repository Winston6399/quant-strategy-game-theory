import Portfolio

namespace CoverPortfolio.Cube
open Std Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

/-- Polynomials in countably many coordinates. Each expression uses
finitely many coordinates and has a syntactic upper bound on total degree. -/
inductive Poly (F : Type) where
  | const (a : F) | var (j : Nat)
  | sub (a b : Poly F) | mul (a b : Poly F)

def Poly.degree : Poly F → Nat
  | .const _ => 0 | .var _ => 1
  | .sub a b => max a.degree b.degree | .mul a b => a.degree+b.degree

def Poly.arity : Poly F → Nat
  | .const _ => 0 | .var j => j+1
  | .sub a b | .mul a b => max a.arity b.arity

def Poly.eval (x : Nat → F) : Poly F → F
  | .const c => c | .var j => x j
  | .sub a b => a.eval x - b.eval x | .mul a b => a.eval x * b.eval x

def bit (b : Bool) : F := if b then 1 else 0
def point (s : List Bool) (i : Nat) : F := bit (s[i]?.getD false)

def selector (j : Nat) : List Bool → Poly F
  | [] => .const 1
  | b :: s => .mul (if b then .var j else .sub (.const 1) (.var j)) (selector (j+1) s)

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem selector_degree (s : List Bool) (j : Nat) : (selector (F := F) j s).degree = s.length := by
  induction s generalizing j with
  | nil => rfl
  | cons b s ih => cases b <;> simp [selector, Poly.degree, ih, Nat.add_comm]

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem selector_arity (s : List Bool) (j : Nat) : (selector (F := F) j s).arity ≤ j+s.length := by
  induction s generalizing j with
  | nil => simp [selector,Poly.arity]
  | cons b s ih =>
    have ht := ih (j+1)
    cases b <;> simp [selector, Poly.arity] <;> omega

def basisVal (x : Nat → F) (j : Nat) : List Bool → F
  | [] => 1
  | b :: s => (if b then x j else 1-x j) * basisVal x (j+1) s

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem eval_selector (x : Nat → F) (s : List Bool) (j : Nat) :
    (selector j s).eval x = basisVal x j s := by
  induction s generalizing j with
  | nil => rfl
  | cons b s ih => cases b <;> simp [selector, Poly.eval, basisVal, ih]

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem basis_self (s : List Bool) (x : Nat → F) (j : Nat)
    (hits : ∀ i < s.length, x (j+i) = point s i) : basisVal x j s = 1 := by
  induction s generalizing j with
  | nil => rfl
  | cons b s ih =>
    have hh := hits 0 (by simp)
    have ht : basisVal x (j+1) s = 1 := by
      apply ih
      intro i hi
      simpa [point, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hits (i+1) (by simp; omega)
    cases b <;> simp [point, bit] at hh <;> simp [basisVal, hh, ht] <;> grind

theorem basis_nonneg (s : List Bool) (x : Nat → F) (j : Nat)
    (bits : ∀ i, x i = 0 ∨ x i = 1) : 0 ≤ basisVal x j s := by
  induction s generalizing j with
  | nil => exact OrderedRing.zero_le_one
  | cons b s ih =>
    apply OrderedRing.mul_nonneg _ (ih (j+1))
    cases b <;> rcases bits j with h | h <;> simp [h] <;> grind

def words : Nat → List (List Bool)
  | 0 => [[]]
  | m+1 => (words m).map (false :: ·) ++ (words m).map (true :: ·)

theorem all_words (s : List Bool) : s ∈ words s.length := by
  induction s with
  | nil => simp [words]
  | cons b s ih => cases b <;> simp [words, ih]

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem point_binary (s : List Bool) (i : Nat) : point (F := F) s i = 0 ∨ point (F := F) s i = 1 := by
  unfold point bit
  split <;> simp

def quartic (j : Nat) : Poly F :=
  let a := Poly.mul (.var j) (.sub (.var j) (.const 1))
  .mul a a

theorem total_nonneg {ι : Type} (xs : List ι) (f : ι → F)
    (hn : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ total xs f := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons a xs ih =>
    have ha := hn a (by simp)
    have ht := ih (by intro k hk; exact hn k (by simp [hk]))
    change 0 ≤ f a + total xs f
    grind

theorem total_pos_of_member {ι : Type} (xs : List ι) (f : ι → F) (z : ι)
    (hz : z ∈ xs) (hp : 0 < f z) (hn : ∀ i ∈ xs, 0 ≤ f i) : 0 < total xs f := by
  induction xs with
  | nil => simp at hz
  | cons i xs ih =>
    have ht := total_nonneg xs f (by intro k hk; exact hn k (by simp [hk]))
    have hi := hn i (by simp)
    change 0 < f i + total xs f
    rcases List.mem_cons.mp hz with h | h
    · subst i; grind
    · have := ih h (by intro k hk; exact hn k (by simp [hk])); grind

def decode [DecidableEq F] (x : Nat → F) (j : Nat) : Nat → List Bool
  | 0 => []
  | m+1 => decide (x j = 1) :: decode x (j+1) m

theorem decode_of_nonzero [DecidableEq F] (s : List Bool) (x : Nat → F) (j : Nat)
    (hb : ∀ i < s.length, x (j+i) = 0 ∨ x (j+i) = 1)
    (h : basisVal x j s ≠ 0) : decode x j s.length = s := by
  induction s generalizing j with
  | nil => rfl
  | cons b s ih =>
    have ht : basisVal x (j+1) s ≠ 0 := by
      intro hzero
      simp [basisVal,hzero,Semiring.mul_zero] at h
    have htt := ih (j+1) (by
      intro i hi
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb (i+1) (by simp; omega)) ht
    have hh := hb 0 (by simp)
    simp only [Nat.add_zero] at hh
    have h01 : (0 : F) ≠ 1 := Preorder.ne_of_lt OrderedRing.zero_lt_one
    cases b <;> rcases hh with hx | hx <;>
        simp [decode, htt, hx, h01, basisVal, Semiring.zero_mul] at h ⊢ <;> grind

def tails (b : Bool) (xs : List (List Bool)) := xs.filterMap fun
  | [] => none | a :: s => if a = b then some s else none

theorem mem_tails (b : Bool) (s : List Bool) (xs : List (List Bool)) (h : b::s ∈ xs) :
    s ∈ tails b xs := by
  apply List.mem_filterMap.mpr
  exact ⟨b::s,h,by simp⟩

theorem tails_length (xs : List (List Bool)) :
    (tails false xs).length + (tails true xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [tails]
  | cons a xs ih =>
    cases a with
    | nil => simp [tails] at ih ⊢; omega
    | cons b s => cases b <;> simp [tails] at ih ⊢ <;> omega

theorem count_words (m : Nat) (xs : List (List Bool))
    (h : ∀ s : List Bool, s.length = m → s ∈ xs) : 2^m ≤ xs.length := by
  induction m generalizing xs with
  | zero => have := h [] rfl; cases xs <;> simp_all
  | succ m ih =>
    have lo := ih (tails false xs) (by intro s hs; apply mem_tails; exact h _ (by simp [hs]))
    have hi := ih (tails true xs) (by intro s hs; apply mem_tails; exact h _ (by simp [hs]))
    have bound := tails_length xs
    rw [Nat.pow_succ]
    omega

/-- Any positive quadrature on arbitrary synthetic nodes that integrates
degree max(4,m) for the Boolean cube requires at least 2^m nodes.
Coordinates after m are padded with zeros on the source. -/
theorem positive_quadrature_size {ι : Type} (nodes : List ι) (x : ι → Nat → F)
    (w : ι → F) (m : Nat) (positive : ∀ i ∈ nodes, 0 < w i)
    (moments : ∀ p : Poly F, p.arity ≤ m → p.degree ≤ max 4 m →
      total nodes (fun i => w i * p.eval (x i)) =
      total (words m) (fun s => p.eval (point s))) : 2^m ≤ nodes.length := by
  classical
  have binary (i : ι) (hi : i ∈ nodes) (j : Nat) (hj : j < m) : x i j = 0 ∨ x i j = 1 := by
    have hm := moments (quartic j) (by simpa [quartic,Poly.arity] using hj)
      (by change 4 ≤ max 4 m; omega)
    have hz : ∀ xs : List (List Bool), total xs (fun s => (quartic j : Poly F).eval (point s)) = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons s xs ih =>
        change (quartic j : Poly F).eval (point s) + total xs (fun t => (quartic j : Poly F).eval (point t)) = 0
        rw [ih]
        rcases point_binary (F := F) s j with hb | hb <;>
          simp [quartic,Poly.eval,hb] <;> grind
    rw [hz] at hm
    have nonneg (k : ι) (hk : k ∈ nodes) : 0 ≤ w k * (quartic j).eval (x k) := by
      apply OrderedRing.mul_nonneg (Preorder.le_of_lt (positive k hk))
      have := OrderedRing.sq_nonneg (a := x k j * (x k j - 1))
      simp [quartic,Poly.eval]; grind
    apply Classical.byContradiction
    intro hn
    have hzero : x i j * (x i j - 1) ≠ 0 := by
      intro h
      rcases Field.of_mul_eq_zero h with h' | h' <;> grind
    have hs := OrderedRing.sq_pos hzero
    have hp : 0 < (quartic j).eval (x i) := by simp [quartic,Poly.eval]; grind
    have contradiction := total_pos_of_member nodes (fun k => w k * (quartic j).eval (x k))
      i hi (OrderedRing.mul_pos (positive i hi) hp) nonneg
    grind
  let decoded := nodes.map (fun i => decode (x i) 0 m)
  have present (s : List Bool) (hs : s.length = m) : s ∈ decoded := by
    have hm := moments (selector 0 s) (by simpa [hs] using selector_arity (F := F) s 0)
      (by rw [selector_degree,hs]; omega)
    have hmember : s ∈ words m := hs ▸ all_words s
    have hself := basis_self (F := F) s (point s) 0 (by simp)
    have hp : 0 < (selector 0 s).eval (point (F := F) s) := by
      rw [eval_selector,hself]; exact OrderedRing.zero_lt_one
    have hpos := total_pos_of_member (words m) (fun t => (selector 0 s).eval (point (F := F) t)) s hmember hp
      (by intro t _; simpa only [eval_selector] using basis_nonneg s (point (F := F) t) 0 (point_binary t))
    have occurs : ∃ i ∈ nodes, basisVal (x i) 0 s ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      have hz : ∀ i ∈ nodes, (selector 0 s).eval (x i) = 0 := by
        intro i hi; rw [eval_selector]; grind
      have zeroSum (ns : List ι) (sub : ∀ i ∈ ns, i ∈ nodes) :
          total ns (fun i => w i * (selector 0 s).eval (x i)) = 0 := by
        induction ns with
        | nil => rfl
        | cons i ns ih =>
          have hi := hz i (sub i (by simp))
          have ht := ih (by intro k hk; exact sub k (by simp [hk]))
          change w i * (selector 0 s).eval (x i) + total ns (fun k => w k * (selector 0 s).eval (x k)) = 0
          rw [hi, ht]; grind
      have := zeroSum nodes (by simp)
      grind
    obtain ⟨i,hi,hn⟩ := occurs
    apply List.mem_map.mpr
    exact ⟨i,hi,hs ▸ decode_of_nonzero s (x i) 0
      (by intro j hj; simpa using binary i hi j (by omega)) hn⟩
  have hc := count_words m decoded present
  simpa [decoded] using hc

/-- The two coordinates of each asset pair have complementary gains
1 ± η. Only coordinates below 2*m are used for words of length m. -/
def pairRow (η : F) (s : List Bool) (k : Nat) : F :=
  if k % 2 = 0 then (1-η)+(2*η)*point s (k/2) else (1+η)-(2*η)*point s (k/2)

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem pair_sum (η : F) (s : List Bool) (j : Nat) :
    pairRow η s (2*j) + pairRow η s (2*j+1) = 2 := by
  have he : 2*j % 2 = 0 := by omega
  have ho : (2*j+1) % 2 = 1 := by omega
  have de : 2*j/2 = j := by omega
  have do' : (2*j+1)/2 = j := by omega
  simp [pairRow,he,ho,de,do']
  grind

theorem pair_bounds (η : F) (s : List Bool) (j : Nat) (hp : 0 < η) (hu : η < 1) :
    0 < pairRow η s j ∧ 1-η ≤ pairRow η s j ∧ pairRow η s j ≤ 1+η := by
  unfold pairRow
  split <;> rcases point_binary (F := F) s (j/2) with h | h <;> rw [h] <;> grind

/-- All simplex portfolios have gains in the specified interval. -/
theorem portfolio_locality (η : F) (s : List Bool) (m : Nat) (w : Nat → F)
    (hp : 0 < η) (hu : η < 1) (nonneg : ∀ j ∈ List.range (2*m), 0 ≤ w j)
    (unit : total (List.range (2*m)) w = 1) :
    let gain := total (List.range (2*m)) (fun j => pairRow η s j * w j)
    1-η ≤ gain ∧ gain ≤ 1+η := by
  let axes := List.range (2*m)
  have lo := total_mono axes (fun j => (1-η)*w j) (fun j => pairRow η s j * w j)
    (by intro j hj; exact OrderedRing.mul_le_mul_of_nonneg_right (pair_bounds η s j hp hu).2.1 (nonneg j hj))
  have hi := total_mono axes (fun j => pairRow η s j * w j) (fun j => (1+η)*w j)
    (by intro j hj; exact OrderedRing.mul_le_mul_of_nonneg_right (pair_bounds η s j hp hu).2.2 (nonneg j hj))
  rw [total_smul] at lo hi
  change total axes w = 1 at unit
  rw [unit,Semiring.mul_one] at lo hi
  exact ⟨lo,hi⟩

def project (η : F) (x : Nat → F) (j : Nat) : F := (x (2*j) - (1-η)) * (2*η)⁻¹

def pull (η : F) : Poly F → Poly F
  | .const c => .const c
  | .var j => .mul (.sub (.var (2*j)) (.const (1-η))) (.const (2*η)⁻¹)
  | .sub a b => .sub (pull η a) (pull η b)
  | .mul a b => .mul (pull η a) (pull η b)

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem pull_degree (η : F) (p : Poly F) : (pull η p).degree = p.degree := by
  induction p <;> simp_all [pull,Poly.degree]

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem pull_arity (η : F) (p : Poly F) : (pull η p).arity ≤ 2*p.arity := by
  induction p <;> simp_all [pull,Poly.arity] <;> omega

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem pull_eval (η : F) (x : Nat → F) (p : Poly F) :
    (pull η p).eval x = p.eval (project η x) := by
  induction p <;> simp_all [pull,Poly.eval,project]

theorem project_pair (η : F) (s : List Bool) (hp : 0 < η) :
    project η (pairRow η s) = point s := by
  funext j
  have he : 2*j % 2 = 0 := by omega
  have de : 2*j/2 = j := by omega
  have pos : 0 < 2*η := by grind
  have hc := Field.mul_inv_cancel (Preorder.ne_of_gt pos)
  simp only [project,pairRow,he,de,if_true]
  have hr : ((1-η + 2*η*point s j) - (1-η)) * (2*η)⁻¹ =
      ((2*η)*(2*η)⁻¹) * point s j := by grind
  rw [hr,hc,Semiring.one_mul]

/-- In d = 2*m actual asset coordinates, every positive exact
quadrature of the stated degree requires exponentially many nodes. -/
theorem portfolio_moment_barrier {ι : Type} (nodes : List ι) (x : ι → Nat → F)
    (w : ι → F) (m : Nat) (η : F) (hp : 0 < η)
    (positive : ∀ i ∈ nodes, 0 < w i)
    (moments : ∀ p : Poly F, p.arity ≤ 2*m → p.degree ≤ max 4 m →
      total nodes (fun i => w i * p.eval (x i)) =
      total (words m) (fun s => p.eval (pairRow η s))) : 2^m ≤ nodes.length := by
  apply positive_quadrature_size nodes (fun i => project η (x i)) w m positive
  intro p ha hd
  have h := moments (pull η p) (by have := pull_arity η p; omega) (by rwa [pull_degree])
  simpa only [pull_eval,project_pair η _ hp] using h

end CoverPortfolio.Cube
