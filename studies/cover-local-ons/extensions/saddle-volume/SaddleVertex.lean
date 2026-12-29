import SaddleTransport

open scoped BigOperators Matrix
open SaddleHistory SaddleTransport
namespace SaddleVertex
noncomputable section

/-- At a simplex vertex the price can vanish. The cap is finite even then. -/
theorem row_ceiling (p z y : ℝ) (hz : -1 ≤ z) : rowValue p z y ≤ -Real.log p+3/2 := by
  unfold rowValue
  by_cases hn : 0 ≤ z
  · nlinarith [mul_nonneg hn (sq_nonneg (y-1)),sq_nonneg y]
  · have plus : 0 ≤ 1+z := by linarith
    have minus : 0 ≤ 1-z := by linarith
    have zz : z^2 ≤ 1 := by nlinarith [mul_nonneg plus minus]
    nlinarith [sq_nonneg (y-z), mul_nonneg (show 0 ≤ 1+z by linarith) (sq_nonneg y)]

/-- A uniform vertex ceiling proved directly for every translated state,
without an upper bound on the stored dual origins. -/
theorem vertex_ceiling {d n} (base : Fin d → Vec n) (s : ℕ → Step d n) (t : ℕ)
    (a : ℝ) (ha : 0 < a) (init : ∀ i, sqNorm (base i) ≤ 1)
    (rows : ∀ j < t, a ≤ traded (s j) ∧ ∀ i, 0 ≤ (s j).price i)
    (i : Fin d) (v : Vec n) :
    value (vertices base s t i) v ≤ 1/2+(t:ℝ)*(Real.log (1/a)+3/2) := by
  induction t generalizing v with
  | zero =>
    have h := sqNorm_nonneg (v-base i)
    simp only [sqNorm,sub_dotProduct,dotProduct_sub] at h
    rw [dotProduct_comm v (base i)] at h
    have h0 := init i
    simp only [vertices,value,Matrix.one_mulVec,Nat.cast_zero,zero_mul,add_zero,zero_add]
    dsimp [sqNorm] at h0
    linarith
  | succ t ih =>
    have before := ih (fun j hj => rows j (Nat.lt_succ_of_lt hj)) (previous (s t) v)
    obtain ⟨tr,pr⟩ := rows t (Nat.lt_succ_self t)
    have nn := div_nonneg (pr i) (ha.le.trans tr)
    have row := row_ceiling (traded (s t)) (rel (s t) i) (lastCoord (s t) v)
      (by dsimp [rel]; linarith)
    have loss := Real.log_le_log ha tr
    have err := penalty_nonneg ((s t).noise i) v
    dsimp [penalty] at err
    simp only [vertices,value_plus,value_pull,value_row,Nat.cast_succ,add_mul,one_mul,
      one_div,Real.log_inv,previous,lastCoord] at *
    linarith

def energy {d} (w dw : Vec d) := ∑ i, (dw i/w i)^2
def dual {d n} (q : Fin d → Quad n) (w : Vec d) (k : Vec n) :=
  ∑ i, w i*(-curvature (q i) k)
def cross {d n} (q : Fin d → Quad n) (dw : Vec d) (v k : Vec n) :=
  ∑ i, dw i*slope (q i) v k

/-- The paper's terminal metric bound from an upper bound on each stored
vertex quadratic. It applies at an arbitrary new dual origin. -/
theorem mixed_ceiling {d n} (q : Fin d → Quad n) (w dw : Vec d) (v k : Vec n)
    (B : ℝ) (hw : ∀ i, 0 < w i) (mass : ∑ i, w i=1)
    (cap : ∀ i x, value (q i) x ≤ B) :
    0 ≤ dual q w k ∧ (cross q dw v k)^2 ≤
      2*(B-∑ i,w i*value (q i) v)*energy w dw*dual q w k := by
  let a := fun i => dw i/w i
  have line (i : Fin d) (t : ℝ) :
      0 ≤ (B-value (q i) v)+t*(-slope (q i) v k)+t^2*(-curvature (q i) k)/2 := by
    have est := cap i (v+t • k)
    rw [quadratic_line] at est
    linarith
  have positive (i : Fin d) : 0 ≤ -curvature (q i) k := by
    by_contra! bad
    have cost := cap i v
    let z := Real.sqrt ((2*(B-value (q i) v)+1)/curvature (q i) k)
    have cs : 0 < curvature (q i) k := by linarith
    have eq : z^2*curvature (q i) k=2*(B-value (q i) v)+1 := by
      rw [show z^2=(2*(B-value (q i) v)+1)/curvature (q i) k from
        Real.sq_sqrt (div_nonneg (by linarith) cs.le),div_mul_cancel₀ _ cs.ne']
    nlinarith [line i z,line i (-z)]
  have en : 0 ≤ energy w dw := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (dw i/w i))
  have mix := SaddleRounding.accumulated_mixed w (fun i => B-value (q i) v)
    (fun i => -slope (q i) v k) (fun i => -curvature (q i) k) a (Real.sqrt (energy w dw))
    (fun i => (hw i).le) positive line (fun i => by
      rw [Real.sq_sqrt en]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i))
  have cancel (i : Fin d) : w i*a i = dw i := by
    dsimp [a]; field_simp [(hw i).ne']
  simp only [cancel,mul_neg,Finset.sum_neg_distrib,neg_sq,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,mass,one_mul,Real.sq_sqrt en] at mix
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (positive i)),?_⟩
  unfold cross dual
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith only [mix]

/-- Testing the dual linear solve on its solution pays for the whole
inverse-metric contribution, including the case of a vanishing solution. -/
theorem solve_ceiling {d n} (q : Fin d → Quad n) (w dw : Vec d) (v k : Vec n) (B : ℝ)
    (hw : ∀ i, 0 < w i) (mass : ∑ i, w i=1) (cap : ∀ i x, value (q i) x ≤ B)
    (normal : cross q dw v k = dual q w k) :
    0 ≤ dual q w k ∧ dual q w k ≤ 2*(B-∑ i,w i*value (q i) v)*energy w dw := by
  obtain ⟨nn,h⟩ := mixed_ceiling q w dw v k B hw mass cap
  rw [normal,sq] at h
  refine ⟨nn,?_⟩
  by_cases pos : 0 < dual q w k
  · exact (mul_le_mul_iff_of_pos_right pos).mp h
  · have zero : dual q w k = 0 := le_antisymm (le_of_not_gt pos) nn
    have avg := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (cap i v) (hw i).le)
    rw [← Finset.sum_mul,mass,one_mul] at avg
    rw [zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr avg))
      (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (dw i/w i)))

end
end SaddleVertex
