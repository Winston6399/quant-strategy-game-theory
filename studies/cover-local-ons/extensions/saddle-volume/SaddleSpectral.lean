import SaddleHistory
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.DotProduct

open scoped BigOperators Matrix
open SaddleHistory
namespace SaddleSpectral
noncomputable section

/-- Convert a quadratic-form enclosure to the true matrix determinant.
Both ends hold also in dimension zero, where the determinant is one. -/
theorem determinant_enclosure {n} (K : Mat n) (sym : K.IsHermitian) (B : ℝ)
    (box : ∀ h : Vec n, sqNorm h ≤ h ⬝ᵥ (K *ᵥ h) ∧ h ⬝ᵥ (K *ᵥ h) ≤ B*sqNorm h) :
    1 ≤ K.det ∧ K.det ≤ B^n := by
  have eig (i : Fin n) : 1 ≤ sym.eigenvalues i ∧ sym.eigenvalues i ≤ B := by
    let u : Vec n := fun j => sym.eigenvectorBasis i j
    have hn : u ≠ 0 := by
      intro hz
      apply sym.eigenvectorBasis.orthonormal.ne_zero i
      ext j
      exact congrFun hz j
    have norm : 0 < sqNorm u := lt_of_le_of_ne (sqNorm_nonneg u)
      (Ne.symm (fun he => hn (dotProduct_self_eq_zero.mp he)))
    have eq : K *ᵥ u = (sym.eigenvalues i) • u := sym.mulVec_eigenvectorBasis i
    have h := box u
    rw [eq,dotProduct_smul] at h
    change sqNorm u ≤ sym.eigenvalues i * sqNorm u ∧
      sym.eigenvalues i * sqNorm u ≤ B * sqNorm u at h
    constructor
    · exact (mul_le_mul_iff_of_pos_right norm).mp (by simpa using h.1)
    · exact (mul_le_mul_iff_of_pos_right norm).mp h.2
  have l := Finset.prod_le_prod (s := Finset.univ)
    (f := fun _ : Fin n => (1:ℝ)) (g := sym.eigenvalues)
    (fun _ _ => zero_le_one) (fun i _ => (eig i).1)
  have h := Finset.prod_le_prod (s := Finset.univ)
    (f := sym.eigenvalues) (g := fun _ => B)
    (fun i _ => le_trans zero_le_one (eig i).1) (fun i _ => (eig i).2)
  rw [sym.det_eq_prod_eigenvalues]
  simpa using And.intro l h

def volume {n} (mu : ℝ) (K : Mat n) := mu*Real.log K.det/2

theorem volume_enclosure {n} (K : Mat n) (sym : K.IsHermitian) (P U mu : ℝ)
    (hp : 0 < P) (hu : 0 ≤ U) (hm : 0 ≤ mu)
    (box : ∀ h : Vec n, sqNorm h ≤ h ⬝ᵥ (K *ᵥ h) ∧
      h ⬝ᵥ (K *ᵥ h) ≤ P*(1+U)*sqNorm h) :
    0 ≤ volume mu K ∧ volume mu K ≤
      (mu*n)*Real.log P/2+(mu*n)*Real.log (1+U)/2 := by
  have pu : 0 < 1+U := by linarith
  obtain ⟨lo,hi⟩ := determinant_enclosure K sym _ box
  have dpos : 0 < K.det := zero_lt_one.trans_le lo
  have bound := mul_le_mul_of_nonneg_left (Real.log_le_log dpos hi) hm
  rw [Real.log_pow, Real.log_mul hp.ne' pu.ne'] at bound
  unfold volume
  exact ⟨div_nonneg (mul_nonneg hm (Real.log_nonneg lo)) (by norm_num),by nlinarith⟩


end
end SaddleSpectral
