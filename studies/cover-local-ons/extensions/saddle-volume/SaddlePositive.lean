import SaddleMetric
import SaddleSpectral

open scoped BigOperators Matrix
open SaddleHistory SaddleTransport SaddleMetric
namespace SaddlePositive
noncomputable section

private theorem smul_sym {n} (A : Mat n) (c : ℝ) (sym : A.IsHermitian) :
    (c • A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have e := sym.apply i j
  simpa using congrArg (fun x : ℝ => c*x) e

private theorem congr_sym {d n} (P : Matrix (Fin d) (Fin n) ℝ) (A : Mat d)
    (sym : A.IsHermitian) : (P.transpose*A*P).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul P sym

theorem vertex_sym {d n} (base : Fin d → Vec n) (s : ℕ → Step d n) (t : ℕ)
    (sym : ∀ j < t, ∀ i, ((s j).noise i).dm.IsHermitian) (i : Fin d) :
    (vertices base s t i).M.IsHermitian := by
  induction t with
  | zero => exact Matrix.isHermitian_one
  | succ t ih =>
    let st := s t
    have prev := ih (fun j hj => sym j (Nat.lt_succ_of_lt hj))
    have outer : (Matrix.vecMulVec st.last st.last).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro j k
      simp [Matrix.vecMulVec,mul_comm]
    exact ((congr_sym st.P _ prev).add (smul_sym _ _ outer)).add
      ((smul_sym _ _ Matrix.isHermitian_one).add (sym t (Nat.lt_succ_self t) i))

private theorem penalty_form {n} (e : Noise n) (k : Vec n) :
    0 ≤ k ⬝ᵥ ((adjustment e).M *ᵥ k) := by
  have line (t : ℝ) := penalty_nonneg e ((0 : Vec n)+t • k)
  simp only [penalty,quadratic_line] at line
  have h := nonnegative_curvature (-value (adjustment e) 0) (-SaddleTransport.slope (adjustment e) 0 k)
    (-curvature (adjustment e) k) (fun t => by linarith [line t])
  simpa [curvature] using h

theorem vertex_lower_expanding {d n} (base : Fin d → Vec n) (s : ℕ → Step d n) (t : ℕ)
    (data : ∀ j < t, 0 < traded (s j) ∧ (∀ i, 0 ≤ (s j).price i) ∧
      ∀ x,sqNorm x ≤ sqNorm ((s j).P *ᵥ x)+((s j).last ⬝ᵥ x)^2)
    (i : Fin d) (k : Vec n) : sqNorm k ≤ k ⬝ᵥ ((vertices base s t i).M *ᵥ k) := by
  induction t generalizing k with
  | zero => simp [sqNorm,vertices]
  | succ t ih =>
    let st := s t
    let M := (vertices base s t i).M
    obtain ⟨pos,pr,expands⟩ := data t (Nat.lt_succ_self t)
    have old := ih (fun j hj => data j (Nat.lt_succ_of_lt hj)) (st.P *ᵥ k)
    have norm := expands k
    have bnd : 0 ≤ 1+rel st i := by
      dsimp [rel]; linarith [div_nonneg (pr i) pos.le]
    have adj := penalty_form (st.noise i) k
    have gram : k ⬝ᵥ ((st.P.transpose*M*st.P) *ᵥ k) =
        (st.P *ᵥ k) ⬝ᵥ (M *ᵥ (st.P *ᵥ k)) := by
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec k st.P.transpose,
        Matrix.vecMul_transpose]
    have outer : Matrix.vecMulVec st.last st.last *ᵥ k = (st.last ⬝ᵥ k) • st.last := by
      ext j
      simp [Matrix.mulVec,Matrix.vecMulVec,dotProduct,Pi.smul_apply,Finset.sum_mul,mul_assoc,mul_comm (st.last j)]
    change _ ≤ k ⬝ᵥ ((st.P.transpose*M*st.P+(2+rel st i) • Matrix.vecMulVec st.last st.last+
      (adjustment (st.noise i)).M) *ᵥ k)
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,outer,smul_eq_mul,
      dotProduct_comm k st.last,gram]
    change sqNorm (st.P *ᵥ k) ≤ (st.P *ᵥ k) ⬝ᵥ (M *ᵥ (st.P *ᵥ k)) at old
    change sqNorm k ≤ sqNorm (st.P *ᵥ k)+(st.last ⬝ᵥ k)^2 at norm
    nlinarith [mul_nonneg bnd (sq_nonneg (st.last ⬝ᵥ k))]

theorem vertex_lower {d n} (base : Fin d → Vec n) (s : ℕ → Step d n) (t : ℕ)
    (data : ∀ j < t, 0 < traded (s j) ∧ (∀ i, 0 ≤ (s j).price i) ∧
      (s j).P.transpose*(s j).P + Matrix.vecMulVec (s j).last (s j).last = 1)
    (i : Fin d) (k : Vec n) : sqNorm k ≤ k ⬝ᵥ ((vertices base s t i).M *ᵥ k) :=
  vertex_lower_expanding base s t (fun j hj => ⟨(data j hj).1,(data j hj).2.1,
    fun x => (iso_energy _ _ x (data j hj).2.2).symm.le⟩) i k

theorem mixture_unit {d n} (q : Fin d → Quad n) (w : Vec d) (hw : SaddleEpoch.Simplex w)
    (lo : ∀ i k, sqNorm k ≤ k ⬝ᵥ ((q i).M *ᵥ k)) : IsUnit (metricM q w).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y same
  let k := x-y
  have zero : metricM q w *ᵥ k = 0 := by simp [k,Matrix.mulVec_sub,same]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (lo i k) (hw.1 i))
  rw [← Finset.sum_mul,hw.2,one_mul] at h
  have eq := congrArg (fun v => k ⬝ᵥ v) zero
  simp only [metricM,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,
    dotProduct_smul,smul_eq_mul,dotProduct_zero] at eq
  have hh : sqNorm k = 0 := le_antisymm (h.trans_eq eq) (sqNorm_nonneg k)
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hh)

theorem metric_symmetric {d n} (q : Fin d → Quad n) (w : Vec d) (v : Vec n)
    (D : Matrix (Fin d) (Fin n) ℝ) (lambda : ℝ) (sym : ∀ i, (q i).M.IsHermitian) :
    (metricK q w v D lambda).IsHermitian := by
  have m : (metricM q w).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [metricM,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun x : ℝ => w k*x) ((sym k).apply i j)
  exact (smul_sym _ _ (congr_sym D _ (Matrix.isHermitian_diagonal _))).add
    (congr_sym (jac q v D) _ m.inv)

end
end SaddlePositive
