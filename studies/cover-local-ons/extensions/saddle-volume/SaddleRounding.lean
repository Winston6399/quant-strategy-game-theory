import SaddleTolerance
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace SaddleRounding

private theorem entry_error (x e y delta : ℝ) (he : |e| ≤ delta) :
    -(delta*(x^2+y^2)) ≤ 2*(x*e*y) := by
  have hd : 0 ≤ delta := (abs_nonneg e).trans he
  have young : 2*(|x| * |y|) ≤ x^2+y^2 := by
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have bound := mul_le_mul_of_nonneg_left young hd
  have mult := mul_le_mul_of_nonneg_right he (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  have low := neg_abs_le (x*e*y)
  rw [abs_mul,abs_mul] at low
  nlinarith

/-- The actual dimension-scaled diagonal and constant biases dominate every
entrywise rounding error at a vertex, everywhere in the dual space. -/
theorem vertex_penalty {n : ℕ} (delta dc : ℝ) (b x : Fin n → ℝ)
    (E : Fin n → Fin n → ℝ) (hd : 0 ≤ delta) (hc : |dc| ≤ delta)
    (hb : ∀ i, |b i| ≤ delta) (hE : ∀ i j, |E i j| ≤ delta) :
    0 ≤ (n+2:ℝ)*delta+dc+(∑ i, b i*x i) +
      ((2*n+1:ℝ)*delta*(∑ i, (x i)^2) +
        ∑ i, ∑ j, x i*E i j*x j)/2 := by
  have le1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    entry_error 1 (b i) (x i) delta (hb i))
  have le2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      entry_error (x i) (E i j) (x j) delta (hE i j)))
  simp only [one_pow,one_mul,mul_add,mul_one,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at le1 le2
  have low := (abs_le.mp hc).1
  have xx : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) hd,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) hd) xx]

/-- A globally nonnegative quadratic pays for the square of its slope. -/
theorem penalty_discriminant (g b h : ℝ) (hh : 0 ≤ h)
    (line : ∀ t : ℝ, 0 ≤ g+t*b+t^2*h/2) : b^2 ≤ 2*g*h := by
  by_cases hz : h = 0
  · subst h
    by_cases hb : b = 0
    · simp [hb]
    · have neg := line (-(g+1)/b)
      simp only [div_mul_cancel₀ _ hb, mul_zero, zero_div, add_zero] at neg
      nlinarith
  · have hpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hz)
    have scaled := mul_nonneg (line (-b/h)) hh
    field_simp [hz] at scaled
    nlinarith

/-- An affine mixture of accumulated vertex penalties controls its mixed
derivative, regardless of how far earlier dual coordinates were translated. -/
theorem accumulated_mixed {d : ℕ} (w g b h a : Fin d → ℝ) (bound : ℝ)
    (weights : ∀ i, 0 ≤ w i) (curv : ∀ i, 0 ≤ h i)
    (line : ∀ i (t : ℝ), 0 ≤ g i+t*b i+t^2*h i/2)
    (slopes : ∀ i, (a i)^2 ≤ bound^2) :
    (∑ i, w i*a i*b i)^2 ≤ 2*(∑ i, w i*g i)*bound^2*(∑ i, w i*h i) := by
  let H := ∑ i, w i*(a i)^2*h i
  have hp : 0 ≤ H := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (weights i) (sq_nonneg _)) (curv i))
  have lifted (t : ℝ) :
      0 ≤ (∑ i, w i*g i)+t*(∑ i, w i*a i*b i)+t^2*H/2 := by
    have pos := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => mul_nonneg (weights i) (line i (t*a i)))
    convert pos using 1
    dsimp [H]
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have cap : H ≤ bound^2*(∑ i, w i*h i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have e := mul_le_mul_of_nonneg_right (slopes i) (mul_nonneg (weights i) (curv i))
      nlinarith
  have gn : 0 ≤ ∑ i, w i*g i := Finset.sum_nonneg (fun i _ =>
    mul_nonneg (weights i) (by simpa using line i 0))
  have combined := penalty_discriminant _ _ H hp lifted
  nlinarith [mul_le_mul_of_nonneg_left cap gn]

/-- The rounded terminal fee uses one scalar combining distance from the
raw maximizer with all accumulated penalties. -/
theorem terminal_penalty (dist penalty c : ℝ) (hd : 0 ≤ dist)
    (hg : 0 ≤ penalty) (hc : 0 ≤ c) :
    c*Real.log (1+dist+2*penalty)/2-dist/2-penalty ≤ c*Real.log (1+c)/2 := by
  have h := SaddleRates.terminal_fee (dist+2*penalty) c (by linarith) hc
  rw [← add_assoc] at h
  linarith

/-- An upper approximation of a normalized return is optimistic for the
comparator and costs at most the absolute price error divided by the floor. -/
theorem prefix_fee (u U p P a delta : ℝ) (hu : 0 < u) (huU : u ≤ U)
    (ha : 0 < a) (hp : a ≤ p) (hP : p ≤ P) (err : P-p ≤ delta) :
    Real.log u-Real.log p ≤ Real.log U-Real.log P+delta/a := by
  have pp := lt_of_lt_of_le ha hp
  have pP := lt_of_lt_of_le pp hP
  have logbound := Real.log_le_sub_one_of_pos (div_pos pP pp)
  rw [Real.log_div pP.ne' pp.ne'] at logbound
  have pos : 0 ≤ delta := le_trans (sub_nonneg.mpr hP) err
  have rate : P/p-1 ≤ delta/a := by
    rw [div_sub_one pp.ne']
    exact (div_le_div_of_nonneg_right err pp.le).trans
      (div_le_div_of_nonneg_left pos ha hp)
  have comp := Real.log_le_log hu huU
  linarith

end SaddleRounding
