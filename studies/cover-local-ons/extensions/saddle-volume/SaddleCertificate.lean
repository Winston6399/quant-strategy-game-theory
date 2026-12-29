import SaddleEpoch
import SaddleSpectral

open scoped BigOperators Matrix
open SaddleEpoch SaddleHistory SaddleSpectral
namespace SaddleCertificate
noncomputable section

def barrier {d} (lambda : ℝ) (w : Vec d) := -lambda*(∑ i, Real.log (w i))

theorem barrier_bounds {d} (lambda a : ℝ) (w : Vec d) (hl : 0 ≤ lambda)
    (ha : 0 < a) (hw : Floor a w) :
    0 ≤ barrier lambda w ∧ barrier lambda w ≤ lambda*d*Real.log (1/a) := by
  have bound (i : Fin d) : w i ≤ 1 := by
    rw [← hw.1.2]
    exact Finset.single_le_sum (fun j _ => hw.1.1 j) (Finset.mem_univ i)
  have lower := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.log_le_log ha (hw.2 i))
  have upper := Finset.sum_nonpos (s := Finset.univ)
    (fun i _ => Real.log_nonpos (hw.1.1 i) (bound i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  rw [one_div,Real.log_inv]
  dsimp [barrier]
  constructor
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hl upper]
  · nlinarith [mul_le_mul_of_nonneg_left lower hl]

def canonical (n : ℕ) (i : Fin (n+1)) : Vec n := fun j => if i=j.castSucc then 1 else 0

theorem canonical_energy {n} (w : Vec (n+1)) (hw : Simplex w) :
    sqNorm (mix (canonical n) w) ≤ 1 := by
  have comp (j : Fin n) : mix (canonical n) w j = w j.castSucc := by
    simp [mix,canonical]
  have coord (i : Fin (n+1)) : w i ≤ 1 := by
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j : Fin n => fun _ =>
    mul_le_mul_of_nonneg_left (coord j.castSucc) (hw.1 j.castSucc))
  simp only [mul_one] at h
  have mass := hw.2
  rw [Fin.sum_univ_castSucc] at mass
  simp only [sqNorm,dotProduct,comp]
  linarith [hw.1 (Fin.last n)]

/-- Conditional finite-epoch wealth certificate. The two remaining
algorithm-specific inputs are the directional metric enclosure for the
matrix family and the one-step payment for its actual saddle values. -/
theorem epoch_wealth {n} (s : ℕ → Step (n+1) n) (prices : ℕ → Vec (n+1))
    (K : ℕ → Vec (n+1) → Vec n → Mat n) (u : Vec (n+1)) (N T : ℕ)
    (a mesh fee P lambda mu : ℝ) (ht : 0 < T) (withinEpoch : N ≤ T)
    (ha : 0 < a) (floorMass : ((n+1:ℕ):ℝ)*a = 1/((T:ℝ)+1))
    (prec : mesh ≤ a/T) (hp : 0 < P) (hl : 0 ≤ lambda) (hmul : 0 ≤ mu)
    (hu : Simplex u)
    (market : ∀ j < N, Floor a (s j).trade ∧ Normalized (s j).price ∧
      Normalized (prices j) ∧ ∀ i, prices j i ≤ (s j).price i ∧ (s j).price i ≤ prices j i+mesh)
    (metric : ∀ t ≤ N, ∀ w, Floor a w → ∀ v, (K t w v).IsHermitian ∧
      ∀ h : Vec n, sqNorm h ≤ h ⬝ᵥ (K t w v *ᵥ h) ∧ h ⬝ᵥ (K t w v *ᵥ h) ≤
        P*(1+excess (canonical n) s t w v)*sqNorm h)
    (paid : ∀ j < N, -Real.log (traded (s j)) +
      potential (canonical n) s (barrier lambda) (fun t w v => volume mu (K t w v)) a j -
      potential (canonical n) s (barrier lambda) (fun t w v => volume mu (K t w v)) a (j+1) ≤ fee) :
    (∏ j ∈ Finset.range N, gain u (prices j)) ≤
      Real.exp (N*fee+lambda*(n+1)*Real.log (1/a)+1/2+
        (mu*n)*Real.log P/2+(mu*n)*Real.log (1+mu*n)/2+2) *
      ∏ j ∈ Finset.range N, gain (s j).trade (prices j) := by
  let alpha := 1/((T:ℝ)+1)
  let w := smooth alpha a u
  have pos : 0 < (T:ℝ) := by exact_mod_cast ht
  have hα : alpha < 1 := by dsimp [alpha]; apply (div_lt_one (by linarith)).mpr; linarith
  have hw : Floor a w := smooth_floor u hu alpha a ha.le hα.le floorMass
  let V := fun t w v => volume mu (K t w v)
  let C := (mu*n)*Real.log P/2
  have vol (t) (p : t ≤ N) (v) (hv : Floor a v) (x : Vec n) :=
    volume_enclosure (K t v x) (metric t p v hv x).1 P (excess (canonical n) s t v x)
      mu hp (excess_nonneg (canonical n) s t v x hv.1 (fun j hj => by
        have h := market j (Nat.lt_of_lt_of_le hj p)
        exact ⟨ha.trans_le (gain_floor a _ _ h.1 h.2.1),ha.trans_le (gain_floor a _ _ hv h.2.1)⟩))
      hmul (metric t p v hv x).2
  have path := epoch (canonical n) s (barrier lambda) V a C (mu*n) fee N w
    ha (by positivity) hw (fun j hj => ⟨(market j hj).1,(market j hj).2.1⟩)
    (fun t h v hv x => (vol t h v hv x).2)
    (fun t h v hv => add_nonneg (barrier_bounds lambda a v hl ha hv).1 (vol t h v hv 0).1) paid
  have realBound := wealth s prices u N alpha a mesh _ ha hα hu
    (fun j hj => ⟨(market j hj).1,(market j hj).2.2⟩) path
  apply le_trans realBound
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun j hj =>
    (ha.trans_le (gain_floor a _ _ (market j (Finset.mem_range.mp hj)).1
      (market j (Finset.mem_range.mp hj)).2.2.1)).le))
  apply Real.exp_le_exp.mpr
  have budget := transfer_budget N T ht withinEpoch a mesh ha prec
  change (N:ℝ)*(mesh/a-Real.log (1-alpha)) ≤ 2 at budget
  have cap := (barrier_bounds lambda a w hl ha hw).2
  rw [Nat.cast_succ] at cap
  have energy := canonical_energy w hw.1
  dsimp only [feeAt,C]
  linarith

end
end SaddleCertificate
