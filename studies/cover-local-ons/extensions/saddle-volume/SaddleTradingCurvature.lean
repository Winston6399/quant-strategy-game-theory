import SaddleStateLine
import SaddleMovingMetric
import SaddleChart

open scoped BigOperators Matrix
open Filter Topology SaddleHistory SaddleMetric SaddleStateLine SaddleWhiten SaddleMovingMetric
open SaddleBlockPencil
namespace SaddleTradingCurvature
noncomputable section

private theorem primitive {d m n} (q : Fin d → Quad m) (w dw : Vec d) (v k : Vec m)
    (D : Rect d n) (lam t : ℝ) (sym : ∀ i,(q i).M.IsHermitian) :
    stateK q (w+t • dw) (v+t • k) D lam =
    lineK D (mixJac q v D) (slopeJac q k D) (metricM q w) (metricM q dw) w dw lam t := by
  simp only [stateK,jac_linear q v k D t sym,mix_linear,lineK,add_left_inj]
  ext i j
  simp only [barrierM,Matrix.smul_apply,smul_eq_mul,Pi.add_apply,Pi.smul_apply,weight_entry]
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply]
  simp only [div_eq_mul_inv,inv_pow]
  ring

/-- Testing a physical metric at fixed weights using a factor of M⁻¹. -/
theorem quad {d m n} (q : Fin d → Quad m) (w : Vec d) (v : Vec m) (D : Rect d n)
    (lam : ℝ) (F : Mat m) (ff : (metricM q w)⁻¹=F*F.transpose) (h : Vec n) :
    h ⬝ᵥ (stateK q w v D lam *ᵥ h) =
      lam*SaddleVertex.energy w (D *ᵥ h)+sqNorm (F.transpose *ᵥ (mixJac q v D *ᵥ h)) := by
  simp only [stateK,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,bar_energy,add_right_inj,ff,← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec h (mixJac q v D).transpose,Matrix.vecMul_transpose]
  rw [Matrix.dotProduct_mulVec _ F,← Matrix.mulVec_transpose]
  rfl

theorem state_sym {d m n} (q : Fin d → Quad m) (w : Vec d) (v : Vec m)
    (D : Rect d n) (lam : ℝ) (sym : ∀ i,(q i).M.IsHermitian) :
    (stateK q w v D lam).IsHermitian := by
  have gr (p r : ℕ) (Y : Rect r p) (X : Mat r) (hx : X.IsHermitian) :
      (Y.transpose*X*Y).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_conjTranspose_mul_mul Y hx
  have hb := gr n d D _ (Matrix.isHermitian_diagonal (fun i => (w i)⁻¹^2))
  have hbs : (lam • barrierM w D).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact congrArg (fun x : ℝ => lam*x) (hb.apply i j)
  exact hbs.add (gr n m _ _ (mix_sym q w sym).inv)

private theorem rows {d m n} (q : Fin d → Quad m) (w : Vec d) (v : Vec m) (D : Rect d n)
    (lam : ℝ) (F : Mat m) (H : Mat n) (hl : 0 < lam)
    (ff : (metricM q w)⁻¹=F*F.transpose) (iso : H.transpose*stateK q w v D lam*H=1)
    (i : Fin d) : (∑ j,((D*H) i j / w i)^2) ≤ 1/lam := by
  let y : Vec n := fun j => (D*H) i j / w i
  let b := ∑ j, (y j)^2
  have test := congrArg (fun A : Mat n => y ⬝ᵥ (A *ᵥ y)) iso
  simp only [← Matrix.mulVec_mulVec,Matrix.one_mulVec] at test
  rw [Matrix.dotProduct_mulVec y H.transpose,Matrix.vecMul_transpose,quad q w v D lam F ff] at test
  have row : (D *ᵥ (H *ᵥ y)) i / w i = b := by
    rw [Matrix.mulVec_mulVec]
    change (∑ j,(D*H) i j*y j)/w i = _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [y]
    ring
  have single := Finset.single_le_sum (s := Finset.univ)
    (fun j _ => sq_nonneg ((D *ᵥ (H *ᵥ y)) j/w j)) (Finset.mem_univ i)
  change ((D *ᵥ (H *ᵥ y)) i/w i)^2 ≤ SaddleVertex.energy w (D *ᵥ (H *ᵥ y)) at single
  rw [row] at single
  have yy : y ⬝ᵥ y = b := by simp [b,dotProduct,sq]
  rw [yy] at test
  have bound : lam*b^2 ≤ b := by
    linarith [mul_le_mul_of_nonneg_left single hl.le,
      sqNorm_nonneg (F.transpose *ᵥ (mixJac q v D *ᵥ (H *ᵥ y)))]
  change b ≤ 1/lam
  by_cases hb : 0 < b
  · apply (le_div_iff₀ hl).mpr
    apply (mul_le_mul_iff_of_pos_right hb).mp
    nlinarith only [bound]
  · exact (le_of_not_gt hb).trans (by positivity)

private theorem basis_energy {d m n} (q : Fin d → Quad m) (w dw : Vec d) (v k : Vec m)
    (D : Rect d n) (lam : ℝ) (hl : 0 < lam) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i k, sqNorm k ≤ k ⬝ᵥ ((q i).M *ᵥ k))
    (rank : Function.Injective D.mulVec) :
    ∃ (F : Mat m) (s : Vec m) (H : Mat n),
      F.transpose*metricM q w*F=1 ∧ F.transpose*metricM q dw*F=Matrix.diagonal s ∧
      H.transpose*stateK q w v D lam*H=1 ∧
      (∑ j,∑ l,((F.transpose*slopeJac q k D*H) l j)^2) ≤ (k ⬝ᵥ (metricM q w *ᵥ k))/lam := by
  have simplex : SaddleEpoch.Simplex w := ⟨fun i => (hw i).le,mass⟩
  obtain ⟨F,s,fw,fs⟩ := simultaneous (metricM q w) (metricM q dw) (mix_sym q w sym)
    (mix_sym q dw sym) (mix_positive q w simplex lo)
  have ff := inverse_anchor _ _ fw
  have kp (h : Vec n) (hn : h ≠ 0) : 0 < h ⬝ᵥ (stateK q w v D lam *ᵥ h) := by
    have y : D *ᵥ h ≠ 0 := fun he => hn (rank (he.trans (Matrix.mulVec_zero D).symm))
    obtain ⟨i,hi⟩ : ∃ i, (D *ᵥ h) i ≠ 0 := Function.ne_iff.mp y
    have e := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => sq_nonneg ((D *ᵥ h) j/w j)) (Finset.mem_univ i)
    have ee : 0 < SaddleVertex.energy w (D *ᵥ h) := (sq_pos_of_ne_zero (div_ne_zero hi (hw i).ne')).trans_le e
    rw [quad q w v D lam F ff]
    exact add_pos_of_pos_of_nonneg (mul_pos hl ee) (sqNorm_nonneg _)
  obtain ⟨H,hk⟩ := whiten _ (state_sym q w v D lam sym) kp
  refine ⟨F,s,H,fw,fs,hk,?_⟩
  have energy := slope_energy q w k D F H (1/lam) hw sym (fun i x => (sqNorm_nonneg x).trans (lo i x))
    (SaddlePositive.mixture_unit q w simplex lo) ff (rows q w v D lam F H hl ff hk)
  simpa only [div_eq_mul_inv,one_mul,mul_comm lam⁻¹] using energy

/-- Lemma 2 for vertex arrays in physical coordinates, including augmented
states with more dual than primal variables. No normalized path, basis,
frame, curvature, or differential identities are supplied as premises. -/
theorem joint_curvature {d m n} (q : Fin d → Quad m) (w dw : Vec d) (v k : Vec m)
    (D : Rect d n) (lam : ℝ) (hl : 0 < lam) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i k, sqNorm k ≤ k ⬝ᵥ ((q i).M *ᵥ k))
    (rank : Function.Injective D.mulVec) :
    -(k ⬝ᵥ (metricM q w *ᵥ k))/lam ≤
      deriv (deriv (fun t : ℝ => Real.log (stateK q (w+t • dw) (v+t • k) D lam).det)) 0/2 := by
  obtain ⟨F,s,H,fw,fs,hk,energy⟩ := basis_energy q w dw v k D lam hl hw mass sym lo rank
  have zero := primitive q w dw v k D lam 0 sym
  simp only [zero_smul,add_zero] at zero
  have white := hk
  rw [zero] at white
  simp_rw [primitive q w dw v k D lam _ sym]
  have bound := joint D (mixJac q v D) (slopeJac q k D) _ _ w dw lam F s H fw fs
    (fun i => (hw i).ne') hl.le white
  rw [neg_div]
  exact (neg_le_neg energy).trans bound

theorem dual_curvature {d m n} (q : Fin d → Quad m) (w : Vec d) (v k : Vec m)
    (D : Rect d n) (lam : ℝ) (hl : 0 < lam) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i k, sqNorm k ≤ k ⬝ᵥ ((q i).M *ᵥ k))
    (rank : Function.Injective D.mulVec) :
    deriv (deriv (fun t : ℝ => Real.log (stateK q w (v+t • k) D lam).det)) 0/2 ≤
      (k ⬝ᵥ (metricM q w *ᵥ k))/lam := by
  obtain ⟨F,s,H,fw,fs,hk,energy⟩ := basis_energy q w 0 v k D lam hl hw mass sym lo rank
  have eq (t : ℝ) := primitive q w 0 v k D lam t sym
  simp only [smul_zero,add_zero,metricM,Pi.zero_apply,zero_smul,Finset.sum_const_zero] at eq
  have z := eq 0
  simp only [zero_smul,add_zero] at z
  rw [z] at hk
  simp_rw [eq]
  exact (pure D (mixJac q v D) (slopeJac q k D) _ w lam F H fw (fun i => (hw i).ne') hl.le hk).trans energy

/-- The actual volume is locally nonsingular on the interior of the chart. -/
theorem state_unit {d m n} (q : Fin d → Quad m) (w : Vec d) (v : Vec m) (D : Rect d n)
    (lam : ℝ) (hl : 0 < lam) (hw : ∀ i,0 < w i) (mass : ∑ i,w i=1)
    (sym : ∀ i,(q i).M.IsHermitian) (lo : ∀ i k, sqNorm k ≤ k ⬝ᵥ ((q i).M *ᵥ k))
    (rank : Function.Injective D.mulVec) : IsUnit (stateK q w v D lam).det := by
  obtain ⟨_,_,H,_,_,hk,_⟩ := basis_energy q w 0 v 0 D lam hl hw mass sym lo rank
  have det := congrArg Matrix.det hk
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at det
  apply isUnit_iff_ne_zero.mpr
  intro z
  simp [z] at det

/-- The floor-simplex chart is faithful, including zero-dimensional charts. -/
theorem chart_injective (n : ℕ) : Function.Injective (SaddleChart.chart n).mulVec := by
  intro x y eq
  funext j
  have h := congrFun eq j.castSucc
  simpa [SaddleChart.chart,Matrix.mulVec,dotProduct,Fin.castSucc_ne_last] using h

/-- Both curvature estimates at an arbitrary state produced by the actual
vertex recursion. The price floor, orthogonal compression and symmetric
entry errors provide all metric hypotheses. -/
theorem stored_curvature {n} (s : ℕ → Step (n+1) n) (N : ℕ)
    (w dw : Vec (n+1)) (v k : Vec n) (lam a : ℝ) (hl : 0 < lam) (ha : 0 < a)
    (hw : SaddleEpoch.Floor a w)
    (market : ∀ j < N, SaddleEpoch.Floor a (s j).trade ∧ SaddleEpoch.Normalized (s j).price)
    (iso : ∀ j < N, (s j).P.transpose*(s j).P+Matrix.vecMulVec (s j).last (s j).last=1)
    (noise : ∀ j < N, ∀ i, ((s j).noise i).dm.IsHermitian) :
    let q := vertices (SaddleCertificate.canonical n) s N
    let c := (k ⬝ᵥ (metricM q w *ᵥ k))/lam;
    -c ≤ deriv (deriv (fun t : ℝ => Real.log (SaddleChart.actualK s lam N (w+t • dw) (v+t • k)).det)) 0/2 ∧
    deriv (deriv (fun t : ℝ => Real.log (SaddleChart.actualK s lam N w (v+t • k)).det)) 0/2 ≤ c := by
  intro q c
  have sym := SaddlePositive.vertex_sym (SaddleCertificate.canonical n) s N noise
  have lo := SaddlePositive.vertex_lower (SaddleCertificate.canonical n) s N (fun j hj =>
    ⟨ha.trans_le (SaddleEpoch.gain_floor a _ _ (market j hj).1 (market j hj).2),
      (market j hj).2.1,iso j hj⟩)
  have lower := joint_curvature q w dw v k _ lam hl (fun i => ha.trans_le (hw.2 i))
    hw.1.2 sym lo (chart_injective n)
  have upper := dual_curvature q w v k _ lam hl (fun i => ha.trans_le (hw.2 i))
    hw.1.2 sym lo (chart_injective n)
  exact ⟨by simpa only [neg_div] using lower, upper⟩

end
end SaddleTradingCurvature
