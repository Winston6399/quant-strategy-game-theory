import SaddleHistory

open scoped BigOperators Matrix
open SaddleHistory
namespace SaddleTransport
noncomputable section

def rawDist {n : ℕ} : (t : ℕ) → Raw n t → Raw n t → ℝ
  | 0,u,v => separation u v
  | t+1,u,v => rawDist t u.1 v.1 + (u.2-v.2)^2

theorem iso_energy {n} (P : Mat n) (r x : Vec n)
    (iso : P.transpose*P+Matrix.vecMulVec r r = 1) :
    sqNorm (P *ᵥ x) + (r ⬝ᵥ x)^2 = sqNorm x := by
  have applied := congrArg (fun M : Mat n => x ⬝ᵥ (M *ᵥ x)) iso
  have outer : Matrix.vecMulVec r r *ᵥ x = (r ⬝ᵥ x) • r := by
    ext i
    simp [Matrix.mulVec,Matrix.vecMulVec,dotProduct,Pi.smul_apply,Finset.sum_mul,mul_assoc,
      mul_comm (r i)]
  simp only [Matrix.add_mulVec,outer,Matrix.one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,← Matrix.mulVec_mulVec] at applied
  have gram : x ⬝ᵥ (P.transpose *ᵥ (P *ᵥ x)) = sqNorm (P *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,sqNorm]
  rw [gram,dotProduct_comm x r] at applied
  simpa only [sqNorm,sq] using applied

/-- All earlier coordinates together preserve squared distances even though
only the current state has bounded dimension. -/
theorem embed_isometry {d n} (s : ℕ → Step d n) (t : ℕ) (v u : Vec n)
    (iso : ∀ j < t, (s j).P.transpose*(s j).P+Matrix.vecMulVec (s j).last (s j).last=1) :
    rawDist t (embed s t v) (embed s t u) = sqNorm (v-u) := by
  induction t generalizing v u with
  | zero => rfl
  | succ t ih =>
    simp only [embed,rawDist,lastCoord]
    rw [ih _ _ (fun j hj => iso j (Nat.lt_succ_of_lt hj))]
    simp only [previous,add_sub_add_left_eq_sub,← Matrix.mulVec_sub,← dotProduct_sub]
    exact iso_energy _ _ _ (iso t (Nat.lt_succ_self t))

def negQ {n} (q : Quad n) : Quad n := ⟨-q.c,-q.b,-q.M⟩

theorem value_neg {n} (q : Quad n) (v : Vec n) : value (negQ q) v = -value q v := by
  simp only [negQ,value,neg_dotProduct,Matrix.neg_mulVec,dotProduct_neg]
  ring

def errorQuad {d n} (s : ℕ → Step d n) : ℕ → Fin d → Quad n
  | 0,_ => ⟨0,0,0⟩
  | t+1,i => plus (pull (errorQuad s t i) (s t).origin (s t).P) (negQ (adjustment ((s t).noise i)))

theorem error_value {d n} (s : ℕ → Step d n) (t : ℕ) (i : Fin d) (v : Vec n) :
    value (errorQuad s t i) v = errors s t i v := by
  induction t generalizing v with
  | zero => simp [errorQuad,errors,value]
  | succ t ih =>
    simp only [errorQuad,errors,value_plus,value_pull,value_neg,penalty,previous,ih]

def slope {n} (q : Quad n) (v k : Vec n) :=
  q.b ⬝ᵥ k-((v ⬝ᵥ (q.M *ᵥ k))+(k ⬝ᵥ (q.M *ᵥ v)))/2
def curvature {n} (q : Quad n) (k : Vec n) := -(k ⬝ᵥ (q.M *ᵥ k))

theorem quadratic_line {n} (q : Quad n) (v k : Vec n) (t : ℝ) :
    value q (v+t • k) = value q v+t*slope q v k+t^2*curvature q k/2 := by
  simp only [value,slope,curvature,Matrix.mulVec_add,Matrix.mulVec_smul,
    dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem nonnegative_curvature (g b h : ℝ) (line : ∀ t : ℝ, 0 ≤ g+t*b+t^2*h/2) :
    0 ≤ h := by
  by_contra! neg
  have gn : 0 ≤ g := by simpa using line 0
  have hp : 0 < -h := by linarith
  let t := Real.sqrt ((2*g+1)/(-h))
  have test : t^2*(-h)=2*g+1 := by
    rw [show t^2=(2*g+1)/(-h) from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']
  nlinarith [line t,line (-t)]

/-- The accumulated mixed-slope inequality with the nonnegative vertex
lines and their nonnegative curvature derived from the signed mesh errors
and translated coefficient arrays at every preceding step. -/
theorem history_mixed {d n} (s : ℕ → Step d n) (t : ℕ) (w a : Vec d) (v k : Vec n)
    (cap : ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, (a i)^2 ≤ cap^2) :
    (∑ i, w i*a i*slope (errorQuad s t i) v k)^2 ≤
      2*totalError s t w v*cap^2*(∑ i, w i*curvature (errorQuad s t i) k) := by
  have line (i : Fin d) (j : ℝ) : 0 ≤ errors s t i v+j*slope (errorQuad s t i) v k+
      j^2*curvature (errorQuad s t i) k/2 := by
    rw [← error_value s t i v,← quadratic_line,error_value]
    exact errors_nonneg _ _ _ _
  exact SaddleRounding.accumulated_mixed w _ _ _ a cap hw
    (fun i => nonnegative_curvature _ _ _ (line i)) line ha

end
end SaddleTransport
