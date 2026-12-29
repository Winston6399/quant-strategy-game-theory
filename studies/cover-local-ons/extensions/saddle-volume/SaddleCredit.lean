import SaddleRates
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter Topology
open scoped BigOperators Matrix
namespace SaddleCredit
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def rowUpdate {n : ℕ} (K : Mat n) (g : Fin n → ℝ) (a : ℝ) : Mat n :=
  K + Matrix.of (fun i j => g i * (a * g j))

/-- Rank-one credit is valid for any solved return column, without an inverse
in the statement. The proof reduces the determinant ratio to a 1-by-1 matrix. -/
theorem det_rowUpdate {n : ℕ} (K : Mat n) (g u : Fin n → ℝ) (a : ℝ)
    (solve : K *ᵥ u = g) :
    (rowUpdate K g a).det = K.det * (1 + a * ∑ i, g i * u i) := by
  let U : Matrix (Fin n) (Fin 1) ℝ := Matrix.of (fun i _ => u i)
  let G : Matrix (Fin 1) (Fin n) ℝ := Matrix.of (fun _ j => a * g j)
  have factor : rowUpdate K g a = K * (1 + U * G) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    ext i j
    have hi := congrFun solve i
    simp only [Matrix.mulVec, dotProduct] at hi
    simp [rowUpdate,U,G,Matrix.mul_apply,hi]
    ring
  rw [factor, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  simp [G,U,Matrix.mul_apply,Finset.mul_sum]

/-- The actual difference of two log determinants supplies the one-step credit. -/
theorem anchor_payment {n : ℕ} (K : Mat n) (g u : Fin n → ℝ)
    (solve : K *ᵥ u = g) (nz : K.det ≠ 0)
    (lo : 0 ≤ ∑ i, g i*u i) (hi : ∑ i, g i*u i ≤ 1) :
    4*(∑ i, g i*u i) ≤
      32*((Real.log (rowUpdate K g (1/2)).det - Real.log K.det)/2) := by
  let s := ∑ i, g i*u i
  change 0 ≤ s at lo
  have pos : 0 < 1 + (1/2:ℝ)*s := by linarith
  rw [det_rowUpdate K g u _ solve,Real.log_mul nz pos.ne']
  have h := SaddleRates.trade_credit s lo hi
  change 4*s ≤ 32*((Real.log K.det+Real.log (1+(1/2)*s)-Real.log K.det)/2)
  convert h using 1
  ring_nf

theorem det_diff {n : ℕ} (K : ℝ → Mat n)
    (h : ∀ i j, DifferentiableAt ℝ (fun t => K t i j) 0) :
    DifferentiableAt ℝ (fun t => (K t).det) 0 := by
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  exact DifferentiableAt.fun_finset_prod (fun i _ => h (σ i) i)

/-- Local differentiable solve from entrywise derivatives alone. Cramer's
rule is used to prove existence; it is not a computational subroutine. -/
theorem local_solve {n : ℕ} (K : ℝ → Mat n) (g : Fin n → ℝ)
    (h : ∀ i j, DifferentiableAt ℝ (fun t => K t i j) 0) (h0 : (K 0).det ≠ 0) :
    ∃ u : ℝ → Fin n → ℝ, (∀ i, DifferentiableAt ℝ (fun t => u t i) 0) ∧
       ∀ᶠ t in 𝓝 0, K t *ᵥ u t = g := by
  let u := fun t => ((K t).det)⁻¹ • ((K t).cramer g)
  have hd := det_diff K h
  refine ⟨u,?_,?_⟩
  · intro i
    change DifferentiableAt ℝ (fun t => ((K t).det)⁻¹ * ((K t).updateCol i g).det) 0
    apply (hd.inv h0).mul
    apply det_diff
    intro j k
    by_cases eq : k = i
    · subst k
      simpa only [Matrix.updateCol_self] using
        (differentiableAt_const (c := g j) : DifferentiableAt ℝ _ (0:ℝ))
    · simpa only [Matrix.updateCol_ne eq] using h j k
  · filter_upwards [hd.continuousAt.eventually_ne h0] with t ht
    simp [u,Matrix.mulVec_smul,smul_smul,ht]

/-- Differentiate each row equation at an identity anchor. -/
theorem solve_first {n : ℕ} (K : ℝ → Mat n) (A : Mat n) (g : Fin n → ℝ)
    (u : ℝ → Fin n → ℝ) (hK : K 0 = 1)
    (hk : ∀ i j, HasDerivAt (fun t => K t i j) (A i j) 0)
    (hu : ∀ i, DifferentiableAt ℝ (fun t => u t i) 0)
    (solve : ∀ᶠ t in 𝓝 0, K t *ᵥ u t = g) (i : Fin n) :
    HasDerivAt (fun t => u t i) (-(∑ j, A i j*g j)) 0 := by
  have h0 := solve.self_of_nhds
  rw [hK,Matrix.one_mulVec] at h0
  have d := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hk i j).mul (hu j).hasDerivAt)
  have eq : (fun t => ∑ j, K t i j * u t j) =ᶠ[𝓝 0] (fun _ => g i) :=
    solve.mono (fun _ ht => congrFun ht i)
  have zero := (d.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const 0 (g i))
  simp [hK,h0,Finset.sum_add_distrib,Matrix.one_apply,ite_mul] at zero
  exact (hu i).hasDerivAt.congr_deriv (by linarith)

def energy {n : ℕ} (g : Fin n → ℝ) := ∑ i, g i*g i
def quadratic {n : ℕ} (A : Mat n) (g : Fin n → ℝ) := ∑ i, g i*(∑ j, A i j*g j)
def coefficient (y z t : ℝ) := (1-t*y)^2/(2+t*z)

theorem coefficient_first (y z : ℝ) :
    HasDerivAt (coefficient y z) (-y-z/4) 0 := by
  have h (v : ℝ) := (hasDerivAt_id (0:ℝ)).mul_const v
  convert (((hasDerivAt_const 0 (1:ℝ)).sub (h y)).pow 2).div
    ((hasDerivAt_const 0 (2:ℝ)).add (h z)) (by norm_num) using 1
  simp
  ring

/-- Actual half-logdet credit on a joint line; no regularity of inverse
matrices or leverage derivatives is supplied by the caller. -/
def credit {n : ℕ} (K : ℝ → Mat n) (g : Fin n → ℝ) (y z t : ℝ) :=
  (Real.log (rowUpdate (K t) g (coefficient y z t)).det - Real.log (K t).det)/2

theorem credit_first {n : ℕ} (K : ℝ → Mat n) (A : Mat n) (g : Fin n → ℝ)
    (y z : ℝ) (hK : K 0 = 1) (hk : ∀ i j, HasDerivAt (fun t => K t i j) (A i j) 0) :
    HasDerivAt (credit K g y z)
      (((-2*y-z/2)*energy g - quadratic A g)/(2*(2+energy g))) 0 := by
  have hd := det_diff K (fun i j => (hk i j).differentiableAt)
  have nz : (K 0).det ≠ 0 := by simp [hK]
  obtain ⟨u,hu,solve⟩ := local_solve K g (fun i j => (hk i j).differentiableAt) nz
  have u0 := solve.self_of_nhds
  rw [hK,Matrix.one_mulVec] at u0
  let s := fun t => ∑ i, g i*u t i
  have ds : HasDerivAt s (-quadratic A g) 0 := by
    simpa [s,quadratic,Finset.sum_neg_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ)
        (fun i _ => (solve_first K A g u hK hk hu solve i).const_mul (g i))
  have s0 : s 0 = energy g := by simp [s,energy,u0]
  have nn : 0 ≤ energy g := Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i))
  have dc := (hasDerivAt_const 0 (1:ℝ)).add ((coefficient_first y z).mul ds)
  have pos : 0 < 1 + coefficient y z 0 * s 0 := by
    rw [s0]; norm_num [coefficient]; linarith
  have de := (dc.log pos.ne').div_const 2
  have eq : credit K g y z =ᶠ[𝓝 0] (fun t => Real.log (1+coefficient y z t*s t)/2) := by
    filter_upwards [solve, hd.continuousAt.eventually_ne nz,
      dc.continuousAt.eventually_ne pos.ne'] with t ht ht' ht''
    dsimp [credit]
    change 1+coefficient y z t*(∑ i, g i*u t i) ≠ 0 at ht''
    rw [det_rowUpdate (K t) g (u t) _ ht, Real.log_mul ht' ht'']
    dsimp [s]
    ring
  apply (de.congr_of_eventuallyEq eq).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,s0,coefficient,zero_mul,sub_zero,one_pow,
    add_zero,zero_add]
  have den : (2 + energy g) ≠ 0 := by linarith
  have den' : (1 + 1/2 * energy g) ≠ 0 := by linarith
  field_simp [den,den']
  ring

/-- A return row averages relative coordinate changes using its wealth shares.
The energy inequality is needed only in the solved return direction. -/
theorem leverage_cap {d : ℕ} (w ret move : Fin d → ℝ) (gain s : ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ ret i) (hgain : 0 < gain)
    (value : ∑ i, w i*ret i = gain) (change : ∑ i, move i*ret i = s*gain)
    (metric : 169*(∑ i, (move i / w i)^2) ≤ s) : 0 ≤ s ∧ s ≤ 1/169 := by
  let p := fun i => w i*ret i/gain
  let q := fun i => move i/w i
  have positive (i : Fin d) : 0 ≤ p i := div_nonneg (mul_nonneg (hw i).le (hr i)) hgain.le
  have mass : ∑ i, p i = 1 := by simp [p,div_eq_mul_inv, ← Finset.sum_mul, value, hgain.ne']
  have share (i : Fin d) : p i ≤ 1 := by
    rw [← mass]
    exact Finset.single_le_sum (fun j _ => positive j) (Finset.mem_univ i)
  have first : ∑ i, p i*q i = s := by
    have term (i : Fin d) : p i*q i = move i*ret i/gain := by
      dsimp [p,q]
      field_simp [(hw i).ne']
    simp only [term,div_eq_mul_inv, ← Finset.sum_mul,change]
    rw [mul_assoc,mul_inv_cancel₀ hgain.ne',mul_one]
  have variance := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (positive i) (sq_nonneg (q i-s)))
  have expand (i : Fin d) : p i*(q i-s)^2 = p i*(q i)^2-(p i*q i)*(2*s)+p i*s^2 := by ring
  simp only [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    first,mass,one_mul] at variance
  have contraction := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_right (share i) (sq_nonneg (q i)))
  simp only [one_mul] at contraction
  change 169*(∑ i, (q i)^2) ≤ s at metric
  have nn : 0 ≤ ∑ i, (q i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  refine ⟨by linarith,?_⟩
  by_contra! bad
  nlinarith [mul_pos (show 0 < s by linarith) (show 0 < 169*s-1 by linarith)]

private theorem abs_credit_bound (s c m L : ℝ) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (bound : |c| * s + |m| ≤ 4*L) : |(c*s-m)/(2*(2+s))| ≤ L := by
  have denom : 0 < 2*(2+s) := by linarith
  rw [abs_div,abs_of_pos denom,div_le_iff₀ denom]
  have tri := abs_sub (c*s) m
  rw [abs_mul,abs_of_nonneg hs] at tri
  nlinarith [mul_nonneg hs hL]

theorem lifted_credit_bound {n : ℕ} (K : ℝ → Mat n) (A : Mat n) (g : Fin n → ℝ)
    (z r : ℝ) (hK : K 0 = 1) (hk : ∀ i j, HasDerivAt (fun t => K t i j) (A i j) 0)
    (hz : |z| ≤ r/13) (slope : |quadratic A g| ≤ 4*(r/13)*energy g) :
    |deriv (credit K g (z/2) z) 0| ≤ 2*energy g*r/13 := by
  rw [(credit_first K A g (z/2) z hK hk).deriv]
  have hs : 0 ≤ energy g := Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i))
  have hr : 0 ≤ r := by linarith [abs_nonneg z]
  apply abs_credit_bound _ _ _ _ hs (by positivity)
  rw [show -2*(z/2)-z/2 = (-(3/2):ℝ)*z by ring,abs_mul]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hz hs,mul_nonneg hs hr]

theorem dual_credit_bound {n : ℕ} (K : ℝ → Mat n) (A : Mat n) (g : Fin n → ℝ)
    (y b : ℝ) (hK : K 0 = 1) (hk : ∀ i j, HasDerivAt (fun t => K t i j) (A i j) 0)
    (hy : |y| ≤ b) (slope : |quadratic A g| ≤ 2*(b/13)*energy g) :
    |deriv (credit K g y 0) 0| ≤ energy g*b := by
  rw [(credit_first K A g y 0 hK hk).deriv]
  have hs : 0 ≤ energy g := Finset.sum_nonneg (fun i _ => mul_self_nonneg (g i))
  have hb : 0 ≤ b := (abs_nonneg y).trans hy
  apply abs_credit_bound _ _ _ _ hs (by positivity)
  simp only [zero_div,sub_zero,abs_mul]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hy hs,mul_nonneg hs hb]

end
end SaddleCredit

