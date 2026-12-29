import SaddleChart
import SaddlePositive

open scoped BigOperators Matrix
open SaddleHistory SaddleEpoch SaddleCertificate SaddleVertex SaddleMetric SaddleSpectral SaddleChart
open SaddlePositive
namespace SaddleTrading
noncomputable section

/-- From a sequence of the actual stored-array updates to a comparison of true
wealths. The only saddle-optimization hypothesis is the paid one-step
inequality on the recomputed ordinary log determinant. -/
theorem epoch_from_expanding_payment {n} (s : ℕ → Step (n+1) n) (realRow : ℕ → Vec (n+1))
    (u : Vec (n+1)) (N T : ℕ) (a mesh fee lambda mu : ℝ)
    (ht : 0 < T) (withinEpoch : N ≤ T) (ha : 0 < a)
    (floorMass : ((n+1:ℕ):ℝ)*a = 1/((T:ℝ)+1))
    (prec : mesh ≤ a/T) (hl : 1 ≤ lambda) (hm : 0 ≤ mu) (hu : Simplex u)
    (market : ∀ j < N, Floor a (s j).trade ∧ Normalized (s j).price ∧
      Normalized (realRow j) ∧ ∀ i, realRow j i ≤ (s j).price i ∧ (s j).price i ≤ realRow j i+mesh)
    (upper : ∀ j < N, ∀ i, (s j).price i ≤ 1)
    (expands : ∀ j < N, ∀ x,sqNorm x ≤ sqNorm ((s j).P *ᵥ x)+((s j).last ⬝ᵥ x)^2)
    (sym : ∀ j < N, ∀ i, ((s j).noise i).dm.IsHermitian)
    (paid : ∀ j < N, -Real.log (traded (s j)) +
      potential (canonical n) s (barrier lambda) (fun t w v => volume mu (actualK s lambda t w v)) a j -
      potential (canonical n) s (barrier lambda) (fun t w v => volume mu (actualK s lambda t w v)) a (j+1) ≤ fee) :
    (∏ j ∈ Finset.range N, gain u (realRow j)) ≤
      Real.exp (N*fee+lambda*(n+1)*Real.log (1/a)+1/2+
        (mu*n)*Real.log (scale n T a lambda)/2+(mu*n)*Real.log (1+mu*n)/2+2) *
      ∏ j ∈ Finset.range N, gain (s j).trade (realRow j) := by
  have total : (1:ℝ) / ((T:ℝ)+1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg T (α := ℝ)]
  have a1 : a ≤ 1 := by
    rw [Nat.cast_succ] at floorMass
    nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) ha.le]
  have loga : 0 ≤ Real.log (1/a) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have b : 0 ≤ capAt a T := by unfold capAt; positivity
  have Ppos : 0 < scale n T a lambda := by
    unfold scale
    exact mul_pos (by positivity) (by linarith)
  apply epoch_wealth s realRow (actualK s lambda) u N T a mesh fee _ lambda mu ht withinEpoch ha
    floorMass prec Ppos (by linarith) hm hu market _ paid
  intro t time w hw v
  have book (j) (hj : j < t) := market j (hj.trans_le time)
  have symmetry := vertex_sym (canonical n) s t (fun j hj => sym j (hj.trans_le time))
  have lo := vertex_lower_expanding (canonical n) s t (fun j hj =>
    ⟨ha.trans_le (gain_floor a _ _ (book j hj).1 (book j hj).2.1),
      (book j hj).2.1.1,expands j (hj.trans_le time)⟩)
  exact ⟨metric_symmetric _ _ _ _ _ symmetry, fun h => metric_box s T t (time.trans withinEpoch) a lambda ha a1 hl w v h hw
    (fun j hj => ⟨(book j hj).1,(book j hj).2.1,upper j (hj.trans_le time)⟩)
    (mixture_unit _ w hw.1 lo)⟩

theorem epoch_from_payment {n} (s : ℕ → Step (n+1) n) (realRow : ℕ → Vec (n+1))
    (u : Vec (n+1)) (N T : ℕ) (a mesh fee lambda mu : ℝ)
    (ht : 0 < T) (withinEpoch : N ≤ T) (ha : 0 < a)
    (floorMass : ((n+1:ℕ):ℝ)*a = 1/((T:ℝ)+1))
    (prec : mesh ≤ a/T) (hl : 1 ≤ lambda) (hm : 0 ≤ mu) (hu : Simplex u)
    (market : ∀ j < N, Floor a (s j).trade ∧ Normalized (s j).price ∧
      Normalized (realRow j) ∧ ∀ i, realRow j i ≤ (s j).price i ∧ (s j).price i ≤ realRow j i+mesh)
    (upper : ∀ j < N, ∀ i, (s j).price i ≤ 1)
    (iso : ∀ j < N, (s j).P.transpose*(s j).P+Matrix.vecMulVec (s j).last (s j).last=1)
    (sym : ∀ j < N, ∀ i, ((s j).noise i).dm.IsHermitian)
    (paid : ∀ j < N, -Real.log (traded (s j)) +
      potential (canonical n) s (barrier lambda) (fun t w v => volume mu (actualK s lambda t w v)) a j -
      potential (canonical n) s (barrier lambda) (fun t w v => volume mu (actualK s lambda t w v)) a (j+1) ≤ fee) :
    (∏ j ∈ Finset.range N, gain u (realRow j)) ≤
      Real.exp (N*fee+lambda*(n+1)*Real.log (1/a)+1/2+
        (mu*n)*Real.log (scale n T a lambda)/2+(mu*n)*Real.log (1+mu*n)/2+2) *
      ∏ j ∈ Finset.range N, gain (s j).trade (realRow j) :=
  epoch_from_expanding_payment s realRow u N T a mesh fee lambda mu ht withinEpoch ha floorMass
    prec hl hm hu market upper (fun j hj x => (SaddleTransport.iso_energy _ _ x (iso j hj)).symm.le) sym paid

end
end SaddleTrading
