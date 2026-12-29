import SaddleDeterminant
import SaddleVolume
import SaddleProjection

open Filter Topology
open scoped BigOperators
namespace SaddleLogDet
noncomputable section

theorem jet_sum {m : ℕ} (f : Fin m → ℝ → ℝ) (v a b : Fin m → ℝ)
    (h : ∀ i, Jet (f i) (v i) (a i) (b i)) :
    Jet (fun t => ∑ i, f i t) (∑ i, v i) (∑ i, a i) (∑ i, b i) := by
  induction m with
  | zero => simpa using jet_const 0
  | succ m ih =>
    simpa only [Fin.sum_univ_succ] using (h 0).add
      (ih (fun i => f i.succ) _ _ _ (fun i => h i.succ))

def gramPath {m n : ℕ} (Y : Fin m → Fin n → ℝ → ℝ) :
    Fin n → Fin n → ℝ → ℝ := fun i j t => ∑ k, Y k i t * Y k j t

/-- No differential identity for the determinant is assumed. The inputs are
only the actual entrywise values and two derivatives of a Gram factor. -/
theorem gram_volume_lower {m n : ℕ} (Y : Fin m → Fin n → ℝ → ℝ)
    (Q P C : Matrix (Fin m) (Fin n) ℝ)
    (hq : Q.transpose * Q = 1)
    (hy : ∀ k i, Jet (Y k i) (Q k i) (P k i) (C k i)) :
    2 * (∑ i, ∑ k, (Q k i*C k i-(P k i)^2)) ≤
      deriv (deriv (fun t => Real.log (atTime (gramPath Y) t).det)) 0 := by
  let X := Q.transpose*P
  let A := fun i j => X i j + X j i
  let B := fun i j => ∑ k, (C k i*Q k j+2*P k i*P k j+Q k i*C k j)
  have gramJet (i j : Fin n) :
      Jet (gramPath Y i j) (if i=j then 1 else 0) (A i j) (B i j) := by
    have s := jet_sum _ _ _ _ (fun k => (hy k i).mul (hy k j))
    have init : (∑ k, Q k i*Q k j) = (if i=j then 1 else 0) := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun z => z i j) hq
    have fst : (∑ k, (P k i*Q k j+Q k i*P k j)) = A i j := by
      simp only [A,X,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_add_distrib]
      simp only [mul_comm (P _ _), add_comm]
    rw [init, fst] at s
    exact s
  rw [logdet_second n (gramPath Y) A B gramJet]
  have hnorm : (∑ i, ∑ j, (X i j)^2) ≤ ∑ i, ∑ k, (P k i)^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => SaddleProjection.column_contraction Q P hq j
  have hsym := SaddleVolume.symmetrize (fun i j => X i j)
  have flip (i j : Fin n) : A i j*A j i = (X i j+X j i)^2 := by dsimp [A]; ring
  simp_rw [flip]
  have diag (i : Fin n) : B i i = 2*(∑ k, Q k i*C k i)+2*(∑ k, (P k i)^2) := by
    dsimp [B]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [diag, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  linarith

#print axioms gram_volume_lower
end
end SaddleLogDet
