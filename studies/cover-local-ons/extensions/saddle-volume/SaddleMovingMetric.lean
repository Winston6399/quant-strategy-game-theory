import SaddleWhiten
import SaddleBlockPencil

open scoped BigOperators Matrix
open Filter Topology SaddleHistory SaddleWhiten SaddleBlockPencil
namespace SaddleMovingMetric
noncomputable section

def lineK {d m n} (D : Rect d n) (J Z : Rect m n) (M N : Mat m)
    (w dw : Vec d) (lam t : ℝ) : Mat n :=
  weightGram D (fun i => lam/((w i+t*dw i)^2)) +
    (J-t • Z).transpose*(M+t • N)⁻¹*(J-t • Z)

private theorem inverse_line {m} (F M N : Mat m) (s : Vec m) (t : ℝ)
    (f0 : F.transpose*M*F=1) (f1 : F.transpose*N*F=Matrix.diagonal s)
    (nz : ∀ i, 1+s i*t ≠ 0) :
    (M+t • N)⁻¹ = F*Matrix.diagonal (fun i => (1+s i*t)⁻¹)*F.transpose := by
  let p := fun i => 1+s i*t
  let A := M+t • N
  have fd := unit_of_white F M f0
  have diag : F.transpose*A*F=Matrix.diagonal p := by
    simp only [A,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,f0,f1]
    ext i j
    by_cases ij : i=j
    · subst j
      simp [p,mul_comm]
    · simp [p,Matrix.one_apply_ne ij,ij]
  let B := Matrix.diagonal (fun i => (p i)⁻¹)
  have cancel : B*Matrix.diagonal p=1 := by
    rw [show B=Matrix.diagonal (fun i => (p i)⁻¹) from rfl,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    ext i
    simp [p,nz i]
  apply Matrix.inv_eq_left_inv
  change (F*B*F.transpose)*A=1
  have right : ((F*B*F.transpose)*A)*F=F := by
    calc _ = F*(B*(F.transpose*A*F)) := by simp only [Matrix.mul_assoc]
         _ = F := by rw [diag,cancel,Matrix.mul_one]
  have h := congrArg (fun x : Mat m => x*F⁻¹) right
  simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv F fd,Matrix.mul_one] using h

def barrierFactor {d n} (D : Rect d n) (H : Mat n) (w : Vec d) (lam : ℝ) : Rect d n :=
  Matrix.diagonal (fun i => Real.sqrt lam / w i)*(D*H)

private theorem bar_pull {d n} (D : Rect d n) (H : Mat n) (w dw : Vec d) (lam t : ℝ)
    (hw : ∀ i, w i ≠ 0) (hl : 0 ≤ lam) :
    H.transpose * weightGram D (fun i => lam/(w i+t*dw i)^2) * H =
    weightGram (barrierFactor D H w lam) (fun i => ((1+(dw i/w i)*t)^2)⁻¹) := by
  have eq (i) : (Real.sqrt lam/w i)^2*((1+dw i/w i*t)^2)⁻¹ = lam/(w i+t*dw i)^2 := by
    rw [show 1+dw i/w i*t = (w i+t*dw i)/w i by field_simp [hw i],div_pow,div_pow,
      Real.sq_sqrt hl,inv_div]
    field_simp [hw i]
  have assoc : H.transpose * weightGram D (fun i => lam/(w i+t*dw i)^2) * H =
      weightGram (D*H) (fun i => lam/(w i+t*dw i)^2) := by
    simp only [weightGram,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [assoc]
  ext i j
  simp only [weight_entry,barrierFactor,Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← eq k]
  ring

private theorem pulled {d m n} (D : Rect d n) (J Z : Rect m n) (M N : Mat m)
    (w dw : Vec d) (lam : ℝ) (F : Mat m) (s : Vec m) (H : Mat n)
    (hf : F.transpose*M*F=1) (hs : F.transpose*N*F=Matrix.diagonal s)
    (hw : ∀ i, w i ≠ 0) (hl : 0 ≤ lam) (t : ℝ) (nz : ∀ i, 1+s i*t ≠ 0) :
    H.transpose*lineK D J Z M N w dw lam t*H =
      block (barrierFactor D H w lam) (F.transpose*J*H) (F.transpose*Z*H)
        (fun i => dw i/w i) s t := by
  rw [lineK,Matrix.mul_add,Matrix.add_mul,bar_pull D H w dw lam t hw hl,block,add_right_inj,
    inverse_line F M N s t hf hs nz,weightGram]
  have changeJ : F.transpose*(J-t • Z)*H = F.transpose*J*H-t • (F.transpose*Z*H) := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [← changeJ]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

/-- Exact transfer of the joint log-determinant curvature into the
original coordinates of a rectangular observation/auxiliary metric. -/
theorem joint {d m n} (D : Rect d n) (J Z : Rect m n) (M N : Mat m)
    (w dw : Vec d) (lam : ℝ) (F : Mat m) (s : Vec m) (H : Mat n)
    (hf : F.transpose*M*F=1) (hs : F.transpose*N*F=Matrix.diagonal s)
    (hw : ∀ i, w i ≠ 0) (hl : 0 ≤ lam)
    (hk : H.transpose*lineK D J Z M N w dw lam 0*H=1) :
    -(∑ i, ∑ k, ((F.transpose*Z*H) k i)^2) ≤
      deriv (deriv (fun t => Real.log (lineK D J Z M N w dw lam t).det)) 0/2 := by
  let K := lineK D J Z M N w dw lam
  let A := block (barrierFactor D H w lam) (F.transpose*J*H) (F.transpose*Z*H) (fun i => dw i/w i) s
  have zero : A 0=1 := (pulled D J Z M N w dw lam F s H hf hs hw hl 0 (by simp)).symm.trans hk
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 1+s i*t ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (SaddleLogDet.jet_affine 1 (s i)).first.continuousAt.eventually_ne (by simp)
  have good : ∀ᶠ t : ℝ in 𝓝 0, (A t).det ≠ 0 :=
    (block_continuous _ _ _ _ _).eventually_ne (by change (A 0).det ≠ 0; simp [zero])
  have calcEq := logdet_congruence H K A (unit_of_white H _ hk)
    (near.mono (fun t ht => pulled D J Z M N w dw lam F s H hf hs hw hl t ht)) good
  change _ ≤ deriv (deriv (fun t => Real.log (K t).det)) 0/2
  rw [calcEq]
  exact joint_lower _ _ _ _ _ zero

/-- A metric-normalizing basis factors the inverse in the original coordinates. -/
theorem inverse_anchor {m} (M F : Mat m) (hf : F.transpose*M*F=1) : M⁻¹=F*F.transpose := by
  have z : F.transpose*(0 : Mat m)*F=Matrix.diagonal (0 : Vec m) := by
    ext i j
    by_cases e : i=j <;> simp [e]
  simpa using inverse_line F M 0 0 0 hf z (by simp)

/-- With primal coordinates fixed, the Gram factor moves affinely and
gives the complementary upper bound for strong dual concavity. -/
theorem pure {d m n} (D : Rect d n) (J Z : Rect m n) (M : Mat m)
    (w : Vec d) (lam : ℝ) (F : Mat m) (H : Mat n)
    (hf : F.transpose*M*F=1) (hw : ∀ i,w i ≠ 0) (hl : 0 ≤ lam)
    (hk : H.transpose*lineK D J Z M 0 w 0 lam 0*H=1) :
    deriv (deriv (fun t => Real.log (lineK D J Z M 0 w 0 lam t).det)) 0/2 ≤
      ∑ i, ∑ k, ((F.transpose*Z*H) k i)^2 := by
  let K := lineK D J Z M 0 w 0 lam
  let A := block (barrierFactor D H w lam) (F.transpose*J*H) (F.transpose*Z*H) 0 0
  have eq (t : ℝ) : H.transpose*K t*H=A t := by
    simpa only [Pi.zero_apply,zero_div] using
      pulled D J Z M 0 w 0 lam F 0 H hf (by ext i j; by_cases e : i=j <;> simp [e]) hw hl t (by simp)
  have at0 : A 0=1 := (eq 0).symm.trans hk
  have nz : ∀ᶠ t in 𝓝 (0:ℝ), (A t).det ≠ 0 :=
    (block_continuous _ _ _ _ _).eventually_ne (by change (A 0).det ≠ 0; simp [at0])
  have tr := logdet_congruence H K A (unit_of_white H _ hk) (.of_forall eq) nz
  change deriv (deriv (fun t => Real.log (K t).det)) 0/2 ≤ _
  rw [tr]
  exact dual_upper _ _ _ at0

end
end SaddleMovingMetric
