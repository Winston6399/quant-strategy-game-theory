import SaddleCertificate
import SaddleMetric

open scoped BigOperators Matrix
open SaddleHistory SaddleEpoch SaddleCertificate SaddleVertex SaddleMetric SaddleSpectral
namespace SaddleChart
noncomputable section

def chart (n : ℕ) : Matrix (Fin (n+1)) (Fin n) ℝ :=
  fun i j => if i = Fin.last n then -1 else if i = j.castSucc then 1 else 0

theorem chart_energy {n} (w : Vec (n+1)) (h : Vec n) (a : ℝ) (ha : 0 < a) (hw : Floor a w) :
    sqNorm h ≤ energy w (chart n *ᵥ h) ∧
    energy w (chart n *ᵥ h) ≤ (((n:ℝ)+1)/a^2)*sqNorm h := by
  let y := chart n *ᵥ h
  have first (j : Fin n) : y j.castSucc = h j := by
    simp [y,chart,Matrix.mulVec,dotProduct,Fin.castSucc_ne_last]
  have last : y (Fin.last n) = -(∑ j, h j) := by
    simp [y,chart,Matrix.mulVec,dotProduct]
  have hn : sqNorm h = ∑ j, (h j)^2 := by simp [sqNorm,dotProduct,sq]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) h
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cs
  have geom : sqNorm h ≤ ∑ i,(y i)^2 ∧ ∑ i,(y i)^2 ≤ ((n:ℝ)+1)*sqNorm h := by
    rw [Fin.sum_univ_castSucc,hn]
    simp only [first,last,neg_sq]
    constructor <;> nlinarith [sq_nonneg (∑ j,h j)]
  have wi (i) : w i ≤ 1 := by
    rw [← hw.1.2]
    exact Finset.single_le_sum (fun j _ => hw.1.1 j) (Finset.mem_univ i)
  have low (i) : (y i)^2 ≤ (y i/w i)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos (ha.trans_le (hw.2 i)))]
    have ws := pow_le_pow_left₀ (hw.1.1 i) (wi i) 2
    exact mul_le_of_le_one_right (sq_nonneg _) (by simpa using ws)
  have high (i) : (y i/w i)^2 ≤ (y i)^2/a^2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
    exact pow_le_pow_left₀ ha.le (hw.2 i) 2
  change sqNorm h ≤ ∑ i,(y i/w i)^2 ∧ (∑ i,(y i/w i)^2) ≤ _
  refine ⟨geom.1.trans (Finset.sum_le_sum (fun i _ => low i)),?_⟩
  calc _ ≤ ∑ i,(y i)^2/a^2 := Finset.sum_le_sum (fun i _ => high i)
       _ = (∑ i,(y i)^2)/a^2 := (Finset.sum_div ..).symm
       _ ≤ (((n:ℝ)+1)*sqNorm h)/a^2 := div_le_div_of_nonneg_right geom.2 (sq_nonneg _)
       _ = _ := by ring

def capAt (a : ℝ) (t : ℕ) := 1/2+(t:ℝ)*(Real.log (1/a)+3/2)
def scale (n T : ℕ) (a lambda : ℝ) := (((n:ℝ)+1)/a^2)*(lambda+2*capAt a T)

theorem canonical_vertex {n} (i : Fin (n+1)) : sqNorm (canonical n i) ≤ 1 := by
  let w : Vec (n+1) := fun j => if j=i then 1 else 0
  have hw : Simplex w := ⟨fun j => by dsimp [w]; split <;> norm_num,by simp [w]⟩
  have hw' : mix (canonical n) w = canonical n i := by
    ext j
    simp [mix,w]
  rw [← hw']
  exact canonical_energy w hw

def actualK {n} (s : ℕ → Step (n+1) n) (lambda : ℝ) (t : ℕ) (w : Vec (n+1)) (v : Vec n) :=
  metricK (vertices (canonical n) s t) w v (chart n) lambda

/-- Enclosure required by the wealth certificate, specialized to the actual
stored metric, every epoch prefix, and the simplex coordinate chart. -/
theorem metric_box {n} (s : ℕ → Step (n+1) n) (T t : ℕ) (step : t ≤ T)
    (a lambda : ℝ) (ha : 0 < a) (a1 : a ≤ 1) (hl : 1 ≤ lambda)
    (w : Vec (n+1)) (v h : Vec n) (hw : Floor a w)
    (market : ∀ j < t, Floor a (s j).trade ∧ Normalized (s j).price ∧ ∀ i,(s j).price i ≤ 1)
    (inv : IsUnit (metricM (vertices (canonical n) s t) w).det) :
    sqNorm h ≤ h ⬝ᵥ (actualK s lambda t w v *ᵥ h) ∧ h ⬝ᵥ (actualK s lambda t w v *ᵥ h) ≤
      scale n T a lambda*(1+excess (canonical n) s t w v)*sqNorm h := by
  let q := vertices (canonical n) s t
  let E := energy w (chart n *ᵥ h)
  let S := sqNorm (mix (canonical n) w)/2+cumLoss s t w
  let f := stored (canonical n) s t w v
  have prices (j) (hj : j < t) := (market j hj).2.1
  have gains (j) (hj : j < t) := gain_floor a _ _ (market j hj).1 (prices j hj)
  have posw (i) := ha.trans_le (hw.2 i)
  have cap : ∀ i x, value (q i) x ≤ capAt a t := fun i x =>
    vertex_ceiling _ s t a ha canonical_vertex
      (fun j hj => ⟨gains j hj,(prices j hj).1⟩) i x
  have bound := actual_metric q w v h (chart n) lambda (capAt a t) posw hw.1.2 cap inv
  change lambda*E ≤ _ ∧ _ ≤ (lambda+2*(capAt a t-f))*E at bound
  obtain ⟨emin,emax⟩ := chart_energy w h a ha hw
  change sqNorm h ≤ E at emin
  change E ≤ _ at emax
  have loga : 0 ≤ Real.log (1/a) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have bt : capAt a t ≤ capAt a T := by
    unfold capAt
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast step)
    linarith
  have bpos : 0 ≤ capAt a T := by unfold capAt; positivity
  have loss : 0 ≤ cumLoss s t w := by
    apply Finset.sum_nonneg
    intro j hj
    have jt := Finset.mem_range.mp hj
    have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left ((market j jt).2.2 i) (hw.1.1 i))
    simp only [mul_one,hw.1.2] at upper
    exact neg_nonneg.mpr (Real.log_nonpos (ha.trans_le (gain_floor a _ _ hw (prices j jt))).le upper)
  have Spos : 0 ≤ S := by dsimp [S]; linarith [sqNorm_nonneg (mix (canonical n) w)]
  have Upos := excess_nonneg (canonical n) s t w v hw.1
    (fun j hj => ⟨ha.trans_le (gains j hj), ha.trans_le (gain_floor a _ _ hw (prices j hj))⟩)
  change 0 ≤ 2*(S-f) at Upos
  have factor : lambda+2*(capAt a t-f) ≤ (lambda+2*capAt a T)*(1+2*(S-f)) := by
    nlinarith [mul_nonneg (show 0 ≤ lambda+2*capAt a T-1 by linarith) Upos]
  have Epos := (sqNorm_nonneg h).trans emin
  refine ⟨emin.trans ((le_mul_of_one_le_left Epos hl).trans bound.1),bound.2.trans ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right factor Epos)
  have pos : 0 ≤ (lambda+2*capAt a T)*(1+2*(S-f)) :=
    mul_nonneg (by linarith) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_left emax pos)
  change _ ≤ ((((n:ℝ)+1)/a^2)*(lambda+2*capAt a T))*(1+2*(S-f))*sqNorm h
  apply le_of_eq
  ring

end
end SaddleChart
