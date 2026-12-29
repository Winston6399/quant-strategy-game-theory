import SaddleNormalized

open scoped BigOperators Matrix
open Filter Topology SaddleLogDet
namespace SaddleBlockPencil
noncomputable section

abbrev Rect (r n : ℕ) := Matrix (Fin r) (Fin n) ℝ

def weightGram {r n} (A : Rect r n) (s : Fin r → ℝ) : Rect n n :=
  A.transpose * Matrix.diagonal s * A

theorem weight_entry {r n} (A : Rect r n) (s : Fin r → ℝ) (i j) :
    weightGram A s i j = ∑ k, (A k i*s k)*A k j := by
  rw [weightGram,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]

def block {d m n} (B : Rect d n) (C Z : Rect m n) (e : Fin d → ℝ) (s : Fin m → ℝ)
    (t : ℝ) : Rect n n :=
  weightGram B (fun i => ((1+e i*t)^2)⁻¹) +
    weightGram (C-t • Z) (fun i => (1+s i*t)⁻¹)

def stack {d m n} (B : Rect d n) (C : Rect m n) : Rect (d+m) n := Fin.append B C

private theorem pencil_eq {d m n} (B : Rect d n) (C Z : Rect m n) (e : Fin d → ℝ)
    (s : Fin m → ℝ) (t : ℝ) :
    atTime (pencilPath (Fin.append (fun _ : Fin d => true) (fun _ : Fin m => false))
      (Fin.append e s) (stack B C) (stack (0 : Rect d n) Z)) t = block B C Z e s t := by
  ext i j
  simp only [atTime,Matrix.of_apply,pencilPath,Fin.sum_univ_add,stack,Fin.append_left,
    Fin.append_right,ite_true, Bool.false_eq_true,ite_false,block,Matrix.add_apply,weight_entry,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> simp [div_eq_mul_inv] <;> ring

theorem block_zero {d m n} (B : Rect d n) (C Z : Rect m n) (e : Fin d → ℝ) (s : Fin m → ℝ) :
    block B C Z e s 0 = (stack B C).transpose * stack B C := by
  ext i j
  simp [block,weight_entry,Matrix.mul_apply,Fin.sum_univ_add,stack]

theorem block_continuous {d m n} (B : Rect d n) (C Z : Rect m n) (e : Fin d → ℝ)
    (s : Fin m → ℝ) : ContinuousAt (fun t => (block B C Z e s t).det) 0 := by
  have entry (i j : Fin n) : ContinuousAt (fun t => block B C Z e s t i j) 0 := by
    simp only [block,Matrix.add_apply,weight_entry,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop (disch := norm_num)
  simp only [Matrix.det_apply']
  fun_prop (disch := assumption)

theorem joint_lower {d m n} (B : Rect d n) (C Z : Rect m n) (e : Fin d → ℝ) (s : Fin m → ℝ)
    (anchor : block B C Z e s 0=1) :
    -(∑ i,∑ k,(Z k i)^2) ≤ deriv (deriv (fun t => Real.log (block B C Z e s t).det)) 0/2 := by
  rw [block_zero] at anchor
  have h := pencil_lower (Fin.append (fun _ : Fin d => true) (fun _ : Fin m => false))
    (Fin.append e s) (stack B C) (stack (0 : Rect d n) Z) anchor
  simp_rw [pencil_eq] at h
  simp only [Fin.sum_univ_add,stack,Fin.append_left,Fin.append_right,Bool.false_eq_true,
    ite_false,ite_true,Finset.sum_const_zero,zero_add] at h
  linarith

theorem dual_upper {d m n} (B : Rect d n) (C Z : Rect m n) (anchor : block B C Z 0 0 0=1) :
    deriv (deriv (fun t => Real.log (block B C Z 0 0 t).det)) 0/2 ≤ ∑ i,∑ k,(Z k i)^2 := by
  rw [block_zero] at anchor
  let P := stack (0 : Rect d n) (-Z)
  have h := affine_gram_upper (stack B C) P anchor
  have eq (t : ℝ) : atTime (gramPath (fun k i t => stack B C k i+P k i*t)) t =
      block B C Z 0 0 t := by
    ext i j
    simp [atTime,gramPath,block,weight_entry,Fin.sum_univ_add,P,stack]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [eq] at h
  simp only [P,stack,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Matrix.zero_apply,
    Matrix.neg_apply,neg_sq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Finset.sum_const_zero,zero_add] at h
  linarith

end
end SaddleBlockPencil
