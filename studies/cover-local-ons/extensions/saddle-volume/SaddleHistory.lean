import SaddleRounding
import Tangent

open scoped BigOperators Matrix
namespace SaddleHistory
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

structure Quad (n : ℕ) where
  c : ℝ
  b : Vec n
  M : Mat n

def value {n} (q : Quad n) (v : Vec n) : ℝ :=
  q.c + q.b ⬝ᵥ v - (v ⬝ᵥ (q.M *ᵥ v))/2

def plus {n} (q s : Quad n) : Quad n := ⟨q.c+s.c, q.b+s.b, q.M+s.M⟩

theorem value_plus {n} (q s : Quad n) (v : Vec n) :
    value (plus q s) v = value q v + value s v := by
  simp only [value,plus,add_dotProduct,Matrix.add_mulVec,dotProduct_add]
  ring

private theorem transfer {n} (P : Mat n) (u v : Vec n) :
    (P.transpose *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (P *ᵥ v) := by
  rw [Matrix.mulVec_transpose,Matrix.dotProduct_mulVec]

/-- Coefficients after an affine restriction; the symmetric part of the
metric handles translations even if a caller supplies an asymmetric matrix. -/
def pull {n} (q : Quad n) (o : Vec n) (P : Mat n) : Quad n :=
  ⟨value q o, P.transpose *ᵥ (q.b - (1/2:ℝ) • (q.M *ᵥ o + q.M.transpose *ᵥ o)),
    P.transpose * q.M * P⟩

theorem value_pull {n} (q : Quad n) (o v : Vec n) (P : Mat n) :
    value (pull q o P) v = value q (o+P *ᵥ v) := by
  simp only [value,pull, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
    transfer,sub_dotProduct,smul_dotProduct,add_dotProduct,dotProduct_add,smul_eq_mul]
  rw [dotProduct_comm v (P.transpose *ᵥ (q.M *ᵥ (P *ᵥ v))),transfer,
    dotProduct_comm (q.M *ᵥ (P *ᵥ v)) (P *ᵥ v),
    dotProduct_comm (q.M *ᵥ o) (P *ᵥ v)]
  ring

def rowValue (traded z y : ℝ) :=
  -Real.log traded - z + z*y - (2+z)*y^2/2

def rowQuad {n} (traded z : ℝ) (r : Vec n) : Quad n :=
  ⟨-Real.log traded-z, z • r, (2+z) • Matrix.vecMulVec r r⟩

theorem value_row {n} (traded z : ℝ) (r v : Vec n) :
    value (rowQuad traded z r) v = rowValue traded z (r ⬝ᵥ v) := by
  simp only [value,rowQuad,Matrix.smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  have outer : Matrix.vecMulVec r r *ᵥ v = (r ⬝ᵥ v) • r := by
    ext i
    simp [Matrix.mulVec,Matrix.vecMulVec,dotProduct,Pi.smul_apply,Finset.sum_mul,mul_assoc,
      mul_comm (r i)]
  rw [outer,dotProduct_smul,dotProduct_comm v r]
  simp only [smul_eq_mul,rowValue]
  ring

structure Noise (n : ℕ) where
  mesh : ℝ
  dc : ℝ
  db : Vec n
  dm : Mat n
  nonneg : 0 ≤ mesh
  hc : |dc| ≤ mesh
  hb : ∀ i, |db i| ≤ mesh
  hm : ∀ i j, |dm i j| ≤ mesh

def adjustment {n} (e : Noise n) : Quad n :=
  ⟨-((n+2:ℝ)*e.mesh+e.dc),-e.db, ((2*n+1:ℝ)*e.mesh) • 1 + e.dm⟩

def penalty {n} (e : Noise n) (v : Vec n) := -value (adjustment e) v

theorem penalty_nonneg {n} (e : Noise n) (v : Vec n) : 0 ≤ penalty e v := by
  have h := SaddleRounding.vertex_penalty e.mesh e.dc e.db v e.dm e.nonneg e.hc e.hb e.hm
  simp only [penalty,value,adjustment,neg_dotProduct,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,← sq,mul_assoc] at *
  linarith

structure Step (d n : ℕ) where
  price : Vec d
  trade : Vec d
  origin : Vec n
  P : Mat n
  last : Vec n
  noise : Fin d → Noise n

def gain {d} (w r : Vec d) := w ⬝ᵥ r
def traded {d n} (s : Step d n) := gain s.trade s.price
def rel {d n} (s : Step d n) (i : Fin d) := s.price i / traded s-1
def relAt {d n} (s : Step d n) (w : Vec d) := gain w s.price / traded s-1
def previous {d n} (s : Step d n) (v : Vec n) := s.origin + s.P *ᵥ v
def lastCoord {d n} (s : Step d n) (v : Vec n) := s.last ⬝ᵥ v

def vertices {d n} (base : Fin d → Vec n) (steps : ℕ → Step d n) :
    ℕ → Fin d → Quad n
  | 0,i => ⟨0,base i,1⟩
  | t+1,i =>
    let s := steps t
    plus (plus (pull (vertices base steps t i) s.origin s.P)
      (rowQuad (traded s) (rel s i) s.last)) (adjustment (s.noise i))

def mix {d n} (base : Fin d → Vec n) (w : Vec d) : Vec n := fun j => ∑ i, w i*base i j
def stored {d n} (base : Fin d → Vec n) (steps : ℕ → Step d n) (t : ℕ)
    (w : Vec d) (v : Vec n) := ∑ i, w i*value (vertices base steps t i) v

/-- The analytical raw dual keeps the original vector and one free scalar
for each previous observation. -/
def Raw (n : ℕ) : ℕ → Type
  | 0 => Vec n
  | t+1 => Raw n t × ℝ

def embed {d n} (steps : ℕ → Step d n) : (t : ℕ) → Vec n → Raw n t
  | 0,v => v
  | t+1,v => (embed steps t (previous (steps t) v),lastCoord (steps t) v)

def rawValue {d n} (base : Fin d → Vec n) (steps : ℕ → Step d n) (w : Vec d) :
    (t : ℕ) → Raw n t → ℝ
  | 0,v => mix base w ⬝ᵥ v - (v ⬝ᵥ v)/2
  | t+1,q => rawValue base steps w t q.1 +
      rowValue (traded (steps t)) (relAt (steps t) w) q.2

def errors {d n} (steps : ℕ → Step d n) : ℕ → Fin d → Vec n → ℝ
  | 0,_,_ => 0
  | t+1,i,v => errors steps t i (previous (steps t) v) + penalty ((steps t).noise i) v

def totalError {d n} (steps : ℕ → Step d n) (t : ℕ) (w : Vec d) (v : Vec n) :=
  ∑ i, w i*errors steps t i v

theorem errors_nonneg {d n} (steps : ℕ → Step d n) (t : ℕ) (i : Fin d) (v : Vec n) :
    0 ≤ errors steps t i v := by
  induction t generalizing v with
  | zero => exact le_rfl
  | succ t ih => exact add_nonneg (ih _) (penalty_nonneg _ _)

theorem total_nonneg {d n} (steps : ℕ → Step d n) (t : ℕ) (w : Vec d)
    (hw : ∀ i, 0 ≤ w i) (v : Vec n) : 0 ≤ totalError steps t w v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (errors_nonneg steps t i v)

private theorem mix_dot {d n} (b : Fin d → Vec n) (w : Vec d) (v : Vec n) :
    (∑ i, w i*(b i ⬝ᵥ v)) = mix b w ⬝ᵥ v := by
  simp only [mix,dotProduct,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

private theorem row_average {d n} (s : Step d n) (w : Vec d) (y : ℝ)
    (mass : ∑ i, w i = 1) :
    (∑ i, w i*rowValue (traded s) (rel s i) y) = rowValue (traded s) (relAt s w) y := by
  have ratio : (∑ i, w i*rel s i) = relAt s w := by
    simp only [rel,relAt,gain,dotProduct,div_eq_mul_inv,mul_sub,mul_one,Finset.sum_sub_distrib,
      ← mul_assoc, ← Finset.sum_mul,mass]
  have aff (z : ℝ) : rowValue (traded s) z y =
      (-Real.log (traded s)-y^2)+z*(-1+y-y^2/2) := by unfold rowValue; ring
  simp only [aff,mul_add,Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,mass,ratio,one_mul]

/-- Exact identity for the stored vertex arrays after arbitrarily many
updates, including the full history of translated rounding penalties. -/
theorem raw_identity {d n} (base : Fin d → Vec n) (steps : ℕ → Step d n)
    (w : Vec d) (mass : ∑ i, w i = 1) (t : ℕ) (v : Vec n) :
    stored base steps t w v = rawValue base steps w t (embed steps t v)-totalError steps t w v := by
  induction t generalizing v with
  | zero =>
    simp only [stored,vertices,value,Matrix.one_mulVec,zero_add,mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul,mass,one_mul,mix_dot,
      rawValue,embed,totalError,errors,mul_zero,Finset.sum_const_zero,sub_zero]
  | succ t ih =>
    have h := ih (previous (steps t) v)
    simp only [stored] at h
    simp only [stored,vertices,value_plus,value_pull,value_row,mul_add,Finset.sum_add_distrib,
      embed,rawValue,totalError,errors,row_average _ _ _ mass,penalty,mul_neg,Finset.sum_neg_distrib,
      previous,lastCoord] at *
    linarith

def sqNorm {n} (x : Vec n) := x ⬝ᵥ x

theorem sqNorm_nonneg {n} (x : Vec n) : 0 ≤ sqNorm x := by
  change 0 ≤ ∑ i, x i*x i
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

def bestScalar (z : ℝ) := z/(2+z)

def separation {n} (u v : Vec n) := sqNorm (u-v)

def distance {d n} (base : Fin d → Vec n) (steps : ℕ → Step d n) (w : Vec d) :
    (t : ℕ) → Raw n t → ℝ
  | 0,v => separation v (mix base w)
  | t+1,q => distance base steps w t q.1+(q.2-bestScalar (relAt (steps t) w))^2

theorem distance_nonneg {d n} (base : Fin d → Vec n) (steps : ℕ → Step d n)
    (w : Vec d) (t : ℕ) (q : Raw n t) : 0 ≤ distance base steps w t q := by
  induction t with
  | zero => exact sqNorm_nonneg _
  | succ t ih => exact add_nonneg (ih _) (sq_nonneg _)

/-- The gain model bounds the row even before maximization over its dual.
The retained quadratic slack is needed to pay for the determinant. -/
theorem row_distance (p g y : ℝ) (hp : 0 < p) (hg : 0 < g) :
    rowValue p (g/p-1) y+(y-bestScalar (g/p-1))^2/2 ≤ -Real.log g := by
  let z := g/p-1
  have pos := div_pos hg hp
  have hz : -1 < z := by dsimp [z]; linarith
  have h := PortfolioTangent.rational_loss (g/p) pos
  rw [Real.log_div hg.ne' hp.ne'] at h
  have den : 1+g/p=2+z := by dsimp [z]; ring
  rw [den] at h
  have gap := PortfolioTangent.saddle_gap z y hz
  change -Real.log p-z+z*y-(2+z)*y^2/2+(y-z/(2+z))^2/2 ≤ -Real.log g
  change z^2/(2*(2+z)) ≤ z-(Real.log g-Real.log p) at h
  nlinarith [mul_nonneg (show 0 ≤ 1+z by linarith) (sq_nonneg (y-z/(2+z)))]

def cumLoss {d n} (steps : ℕ → Step d n) (t : ℕ) (w : Vec d) :=
  ∑ j ∈ Finset.range t, -Real.log (gain w (steps j).price)

theorem raw_bound {d n} (base : Fin d → Vec n) (steps : ℕ → Step d n)
    (w : Vec d) (t : ℕ) (q : Raw n t)
    (pos : ∀ j < t, 0 < traded (steps j) ∧ 0 < gain w (steps j).price) :
    rawValue base steps w t q + distance base steps w t q/2 ≤
      sqNorm (mix base w)/2 + cumLoss steps t w := by
  induction t with
  | zero =>
    simp only [rawValue,distance,cumLoss,Finset.range_zero,Finset.sum_empty,add_zero,
      separation,sqNorm,sub_dotProduct,dotProduct_sub]
    rw [dotProduct_comm q (mix base w)]
    linarith
  | succ t ih =>
    have earlier := ih q.1 (fun j hj => pos j (Nat.lt_succ_of_lt hj))
    have now := row_distance (traded (steps t)) (gain w (steps t).price) q.2
      (pos t (Nat.lt_succ_self t)).1 (pos t (Nat.lt_succ_self t)).2
    simp only [cumLoss,Finset.sum_range_succ,rawValue,distance,relAt] at *
    linarith

theorem stored_bound {d n} (base : Fin d → Vec n) (steps : ℕ → Step d n)
    (w : Vec d) (mass : ∑ i,w i = 1) (t : ℕ) (v : Vec n)
    (pos : ∀ j < t, 0 < traded (steps j) ∧ 0 < gain w (steps j).price) :
    stored base steps t w v ≤ sqNorm (mix base w)/2+cumLoss steps t w
      -distance base steps w t (embed steps t v)/2-totalError steps t w v := by
  rw [raw_identity base steps w mass]
  linarith [raw_bound base steps w t (embed steps t v) pos]

end
end SaddleHistory
