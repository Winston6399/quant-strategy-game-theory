import SaddleLogDet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Filter Topology
namespace SaddleLogDet
noncomputable section

def atTime {n : ℕ} (K : Fin n → Fin n → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => K i j t)

/-- One scalar pivot retains the actual mathlib determinant of the matrix path. -/
theorem det_pivot {n : ℕ} (K : Fin (n+1) → Fin (n+1) → ℝ → ℝ) (t : ℝ)
    (hp : K 0 0 t ≠ 0) :
    (atTime K t).det = K 0 0 t * (atTime (schur K) t).det := by
  let c : Fin (n+1) → ℝ := fun i => if i = 0 then 0 else -(K i 0 t)/(K 0 0 t)
  let N : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of (fun i j => K i j t + c i*K 0 j t)
  have hdet : N.det = (atTime K t).det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have col (i : Fin n) : N i.succ 0 = 0 := by
    simp [N, c, Fin.succ_ne_zero, hp]
  have minor : N.submatrix Fin.succ Fin.succ = atTime (schur K) t := by
    ext i j
    simp [N, c, atTime, schur, Matrix.submatrix, Fin.succ_ne_zero, div_eq_mul_inv]
    ring
  rw [← hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have top : N 0 0 = K 0 0 t := by simp [N,c]
  simp [col, minor, top]

/-- The pivot formula and the usual log determinant agree on a full neighborhood
of the identity point, including when later points of the path are singular. -/
theorem local_pivot (n : ℕ) (K : Fin n → Fin n → ℝ → ℝ) (A B : Fin n → Fin n → ℝ)
    (h : ∀ i j, Jet (K i j) (if i=j then 1 else 0) (A i j) (B i j)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (atTime K t).det ≠ 0 ∧
      Real.log (atTime K t).det = pivotLog n K t := by
  induction n with
  | zero => exact .of_forall (fun _ => by simp [Matrix.det_fin_zero, pivotLog])
  | succ n ih =>
    have h0 := h 0 0
    have hn : K 0 0 0 ≠ 0 := by simp [h0.1]
    have he := h0.first.continuousAt.eventually_ne hn
    filter_upwards [he, ih (schur K) _ _ (schur_jet h)] with t ht hs
    rw [det_pivot K t ht]
    exact ⟨mul_ne_zero ht hs.1, by rw [Real.log_mul ht hs.1, hs.2, pivotLog]⟩

/-- The scalar Hessian of the true log determinant at an identity anchor. -/
theorem logdet_second (n : ℕ) (K : Fin n → Fin n → ℝ → ℝ) (A B : Fin n → Fin n → ℝ)
    (h : ∀ i j, Jet (K i j) (if i=j then 1 else 0) (A i j) (B i j)) :
    deriv (deriv (fun t => Real.log (atTime K t).det)) 0 =
      (∑ i, B i i) - ∑ i, ∑ j, A i j*A j i := by
  have eq : (fun t => Real.log (atTime K t).det) =ᶠ[𝓝 0] pivotLog n K :=
    (local_pivot n K A B h).mono (fun _ q => q.2)
  rw [eq.deriv.deriv_eq]
  exact (pivot_jet n K A B h).second

#print axioms logdet_second

/-- A fixed invertible change of primal basis adds a constant to the log
volume near the anchor. Both directional derivatives survive whitening. -/
theorem congruence_derivatives {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : T.det ≠ 0)
    (hk : ∀ᶠ t in 𝓝 (0 : ℝ), (K t).det ≠ 0) :
    let f := fun t => Real.log (K t).det
    let g := fun t => Real.log (T.transpose*K t*T).det
    deriv g 0 = deriv f 0 ∧ deriv (deriv g) 0 = deriv (deriv f) 0 := by
  intro f g
  have eq : g =ᶠ[𝓝 0] (fun t => f t + (2*Real.log T.det)) := by
    filter_upwards [hk] with t ht
    simp only [f,g,Matrix.det_mul,Matrix.det_transpose,
      Real.log_mul (mul_ne_zero hT ht) hT,Real.log_mul hT ht]
    ring
  have he : deriv g =ᶠ[𝓝 0] deriv f := by
    simpa only [deriv_add_const'] using eq.deriv
  exact ⟨he.self_of_nhds,he.deriv_eq⟩
#print axioms congruence_derivatives
end
end SaddleLogDet
