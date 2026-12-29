import SaddleDeterminant
import SaddleProjection

open Filter Topology
namespace SaddleLogDet
noncomputable section

theorem logdet_first (n : ℕ) (K : Fin n → Fin n → ℝ → ℝ) (A B : Fin n → Fin n → ℝ)
    (h : ∀ i j, Jet (K i j) (if i=j then 1 else 0) (A i j) (B i j)) :
    deriv (fun t => Real.log (atTime K t).det) 0 = ∑ i, A i i := by
  have eq : (fun t => Real.log (atTime K t).det) =ᶠ[𝓝 0] pivotLog n K :=
    (local_pivot n K A B h).mono (fun _ q => q.2)
  rw [eq.deriv_eq]
  exact (pivot_jet n K A B h).first.deriv

/-- Log volumes of a full and a restricted state have the same directional
derivative at a normalized anchor whenever their diagonal residuals have
local minima there. The actual determinants occur in the conclusion. -/
theorem volume_contact (n : ℕ) (K L : Fin n → Fin n → ℝ → ℝ)
    (A B C D : Fin n → Fin n → ℝ)
    (hk : ∀ i j, Jet (K i j) (if i=j then 1 else 0) (A i j) (B i j))
    (hl : ∀ i j, Jet (L i j) (if i=j then 1 else 0) (C i j) (D i j))
    (lower : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), L i i t ≤ K i i t) :
    deriv (fun t => Real.log (atTime K t).det) 0 =
      deriv (fun t => Real.log (atTime L t).det) 0 := by
  rw [logdet_first n K A B hk, logdet_first n L C D hl]
  apply Finset.sum_congr rfl
  intro i _
  let delta := fun t => K i i t-L i i t
  have zero : delta 0 = 0 := by simp [delta,(hk i i).1,(hl i i).1]
  have pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ delta t := (lower i).mono (fun _ h => sub_nonneg.mpr h)
  have stationary := SaddleProjection.touching_derivative delta zero pos
  have diff : HasDerivAt delta (A i i-C i i) 0 := (hk i i).first.sub (hl i i).first
  linarith [diff.deriv]

#print axioms volume_contact

/-- Pointwise Gram domination from the full and reduced linear systems,
including arbitrary deficient right-hand sides. -/
theorem diagonal_compression {m q n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin m) (Fin q) ℝ) (J G : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin q) (Fin n) ℝ) (hs : M.transpose=M)
    (positive : ∀ z : Fin m → ℝ, 0 ≤ ∑ i, z i*(∑ k, M i k*z k))
    (full : M*G = J) (small : Q.transpose*(M*(Q*W))=Q.transpose*J) (j : Fin n) :
    ((Q.transpose*J).transpose*W) j j ≤ (J.transpose*G) j j := by
  let E := G-Q*W
  have normal : Q.transpose*(M*E)=0 := by
    simp only [E,Matrix.mul_sub,full,small,sub_self]
  have hp := SaddleProjection.residual_gram M Q W E hs normal
  have split : Q*W+E=G := by dsimp [E]; abel
  rw [split,full] at hp
  have hd := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X j j) hp
  have hL : (G.transpose*J) j j = (J.transpose*G) j j := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm (G _ _)]
  have hR : ((Q*W).transpose*(M*(Q*W))) j j = ((Q.transpose*J).transpose*W) j j := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,small]
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hE : 0 ≤ (E.transpose*(M*E)) j j := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply] using positive (fun i => E i j)
  simp only [Matrix.add_apply,hL,hR] at hd
  linarith

/-- The first derivative of the determinant volume survives restricting an
entire smooth matrix path. The retained-tangent condition is needed only at
the anchor. Away from it, the two linear systems imply domination. -/
theorem restricted_contact {m q n : ℕ} (Q : Matrix (Fin m) (Fin q) ℝ)
    (M : ℝ → Matrix (Fin m) (Fin m) ℝ) (R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (J G : ℝ → Matrix (Fin m) (Fin n) ℝ) (W : ℝ → Matrix (Fin q) (Fin n) ℝ)
    (anchor : G 0 = Q*W 0)
    (systems : ∀ᶠ t in 𝓝 (0 : ℝ), (M t).transpose=M t ∧
      (∀ z : Fin m → ℝ, 0 ≤ ∑ i, z i*(∑ k, M t i k*z k)) ∧
      M t*G t=J t ∧ Q.transpose*(M t*(Q*W t))=Q.transpose*J t)
    (A B C D : Fin n → Fin n → ℝ)
    (hk : ∀ i j, Jet (fun t => (R t+(J t).transpose*G t) i j)
      (if i=j then 1 else 0) (A i j) (B i j))
    (hl : ∀ i j, Jet (fun t => (R t+(Q.transpose*J t).transpose*W t) i j)
      ((R 0+(Q.transpose*J 0).transpose*W 0) i j) (C i j) (D i j)) :
    deriv (fun t => Real.log (R t+(J t).transpose*G t).det) 0 =
      deriv (fun t => Real.log (R t+(Q.transpose*J t).transpose*W t).det) 0 := by
  let K := fun i j t => (R t+(J t).transpose*G t) i j
  let L := fun i j t => (R t+(Q.transpose*J t).transpose*W t) i j
  have eq0 : (Q.transpose*J 0).transpose*W 0=(J 0).transpose*G 0 := by
    rw [anchor,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hL (i j) : Jet (L i j) (if i=j then 1 else 0) (C i j) (D i j) := by
    have h := hl i j
    have h0 : (R 0+(J 0).transpose*G 0) i j=(if i=j then 1 else 0) := (hk i j).1
    rw [eq0,h0] at h
    exact h
  apply volume_contact n K L A B C D hk hL
  intro i
  filter_upwards [systems] with t ht
  exact add_le_add_left (diagonal_compression (M t) Q (J t) (G t) (W t) ht.1
    ht.2.1 ht.2.2.1 ht.2.2.2 i) _

#print axioms restricted_contact
end
end SaddleLogDet
