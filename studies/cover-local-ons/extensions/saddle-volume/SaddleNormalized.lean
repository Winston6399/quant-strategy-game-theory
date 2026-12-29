import SaddlePencil
import SaddleFrame

open scoped BigOperators
namespace SaddleLogDet
noncomputable section

/-- A purely dual affine variation of a normalized Gram factor gives the
upper second-derivative inequality as well. -/
theorem affine_gram_upper {m n : ℕ} (Q P : Matrix (Fin m) (Fin n) ℝ)
    (hq : Q.transpose*Q = 1) :
    let Y := fun k i => fun t => Q k i+P k i*t
    deriv (deriv (fun t => Real.log (atTime (gramPath Y) t).det)) 0 ≤
      2*∑ i, ∑ k, (P k i)^2 := by
  intro Y
  let A := fun i j => ∑ k, (P k i*Q k j+Q k i*P k j)
  let B := fun i j => ∑ k, 2*P k i*P k j
  have jets (i j : Fin n) : Jet (gramPath Y i j) (if i=j then 1 else 0) (A i j) (B i j) := by
    have e : (∑ k, Q k i*Q k j) = (if i=j then 1 else 0) := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun z => z i j) hq
    simpa only [zero_mul,mul_zero,zero_add,add_zero,e,gramPath,Y,A,B] using
      jet_sum _ _ _ _ (fun k => (jet_affine (Q k i) (P k i)).mul (jet_affine (Q k j) (P k j)))
  rw [logdet_second n _ A B jets]
  have sym (i j : Fin n) : A j i=A i j := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  have pos : 0 ≤ ∑ i, ∑ j, A i j*A j i :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by rw [sym i j]; exact mul_self_nonneg _))
  have diag (i : Fin n) : B i i = 2*∑ k, (P k i)^2 := by
    simp only [B, Finset.mul_sum, sq, mul_assoc]
  simp_rw [diag]
  rw [← Finset.mul_sum]
  linarith

/-- The normalized joint variation with all energy and differential
estimates discharged. The primal and dilating matrices are isometries. -/
theorem normalized_joint_bound {l m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (hq : Q.transpose*Q = 1) (O : Matrix (Fin l) (Fin m) ℝ) (ho : O.transpose*O = 1)
    (label : Fin l → Fin m) (v : Matrix (Fin m) (Fin 1) ℝ) (γ : ℝ)
    (bar : Fin m → Bool) (s : Fin m → ℝ) :
    let H : Matrix (Fin l) (Fin m) ℝ := Matrix.of
      (fun a i => if label a=i then (O*v) a 0 else 0)
    let Z := γ • ((O.transpose*H)*Q);
    -(γ^2*∑ k, (v k 0)^2) ≤
      deriv (deriv (fun t => Real.log (atTime (pencilPath bar s Q Z) t).det)) 0 / 2 := by
  intro H Z
  have energy := SaddleFrame.normalized_frame O ho label v Q hq γ
  change (∑ k, ∑ i, (Z k i)^2) ≤ _ at energy
  have masked : (∑ i, ∑ k, (if bar k then 0 else (Z k i)^2)) ≤ ∑ k, ∑ i, (Z k i)^2 := by
    rw [Finset.sum_comm (f := fun k i => (Z k i)^2)]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
      cases bar k <;> simp [sq_nonneg]
  have lower := pencil_lower bar s Q Z hq
  linarith

#print axioms affine_gram_upper
#print axioms normalized_joint_bound

/-- The exact pure-dual upper bound for the same rational matrix path and
the same dilation as in the joint lower bound. -/
theorem normalized_dual_bound {l m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ)
    (hq : Q.transpose*Q = 1) (O : Matrix (Fin l) (Fin m) ℝ) (ho : O.transpose*O = 1)
    (label : Fin l → Fin m) (v : Matrix (Fin m) (Fin 1) ℝ) (γ : ℝ)
    (bar : Fin m → Bool) :
    let H : Matrix (Fin l) (Fin m) ℝ := Matrix.of
      (fun a i => if label a=i then (O*v) a 0 else 0)
    let Z := γ • ((O.transpose*H)*Q);
    deriv (deriv (fun t => Real.log (atTime (pencilPath bar (fun _ => 0) Q Z) t).det)) 0 / 2
      ≤ γ^2*∑ k, (v k 0)^2 := by
  intro H Z
  let P : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun k i => if bar k then 0 else -Z k i)
  let Y := fun k i => fun t => Q k i+P k i*t
  have equal (t : ℝ) : atTime (pencilPath bar (fun _ => 0) Q Z) t = atTime (gramPath Y) t := by
    ext i j
    simp only [atTime, Matrix.of_apply, pencilPath, gramPath]
    apply Finset.sum_congr rfl
    intro k _
    cases hb : bar k <;> simp [Y,P,hb]
    ring
  simp_rw [equal]
  have top := affine_gram_upper Q P hq
  have energy := SaddleFrame.normalized_frame O ho label v Q hq γ
  change (∑ k, ∑ i, (Z k i)^2) ≤ _ at energy
  have bound : (∑ i, ∑ k, (P k i)^2) ≤ ∑ k, ∑ i, (Z k i)^2 := by
    rw [Finset.sum_comm (f := fun k i => (Z k i)^2)]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
      cases hb : bar k <;> simp [P,hb,sq_nonneg]
  change deriv (deriv (fun t => Real.log (atTime (gramPath Y) t).det)) 0 ≤ _ at top
  linarith
#print axioms normalized_dual_bound
end
end SaddleLogDet
