import SaddleHistory
import SaddleVolume

open scoped BigOperators
open SaddleHistory
namespace SaddleEpoch
noncomputable section

def Simplex {d} (w : Vec d) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
def Floor {d} (a : ℝ) (w : Vec d) : Prop := Simplex w ∧ ∀ i, a ≤ w i
/-- Only these two consequences of maximum-one normalization enter the proof. -/
def Normalized {d} (r : Vec d) : Prop := (∀ i, 0 ≤ r i) ∧ ∃ i, r i=1

theorem gain_floor {d} (a : ℝ) (w r : Vec d) (hw : Floor a w) (hr : Normalized r) :
    a ≤ gain w r := by
  obtain ⟨i,hi⟩ := hr.2
  have one := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => w j*r j) (fun j _ => mul_nonneg (hw.1.1 j) (hr.1 j)) (Finset.mem_univ i)
  change w i*r i ≤ ∑ j, w j*r j at one
  rw [hi,mul_one] at one
  exact (hw.2 i).trans one

def smooth {d} (alpha a : ℝ) (u : Vec d) : Vec d := fun i => (1-alpha)*u i+a

theorem smooth_floor {d} (u : Vec d) (hu : Simplex u) (alpha a : ℝ)
    (ha : 0 ≤ a) (halpha : alpha ≤ 1) (mass : (d:ℝ)*a=alpha) :
    Floor a (smooth alpha a u) := by
  have lower (i) : a ≤ smooth alpha a u i := by
    dsimp [smooth]
    linarith [mul_nonneg (sub_nonneg.mpr halpha) (hu.1 i)]
  refine ⟨⟨fun i => ha.trans (lower i),?_⟩,lower⟩
  simp [smooth,Finset.sum_add_distrib,← Finset.mul_sum,hu.2,mass]

theorem smooth_gain {d} (w r : Vec d) (alpha a : ℝ) (ha : 0 ≤ a) (hr : ∀ i, 0 ≤ r i) :
    (1-alpha)*gain w r ≤ gain (smooth alpha a w) r := by
  simp only [gain,dotProduct,smooth,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hr i),
    mul_nonneg ha (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hr i))]

def excess {d n} (base : Fin d → Vec n) (s : ℕ → Step d n) (t : ℕ) (w : Vec d) (v : Vec n) :=
  2*(sqNorm (mix base w)/2+cumLoss s t w-stored base s t w v)

theorem excess_nonneg {d n} (base : Fin d → Vec n) (s : ℕ → Step d n) (t : ℕ)
    (w : Vec d) (v : Vec n) (hw : Simplex w)
    (prices : ∀ j < t, 0 < traded (s j) ∧ 0 < gain w (s j).price) :
    0 ≤ excess base s t w v := by
  unfold excess
  linarith [stored_bound base s w hw.2 t v prices, distance_nonneg base s w t (embed s t v),
    total_nonneg s t w hw.1 v]

def score {d n} (base : Fin d → Vec n) (s : ℕ → Step d n)
    (R : Vec d → ℝ) (V : ℕ → Vec d → Vec n → ℝ) (t : ℕ) (w : Vec d) (v : Vec n) :=
  R w + stored base s t w v + V t w v

def leader {d n} (base : Fin d → Vec n) (s : ℕ → Step d n) (R : Vec d → ℝ)
    (V : ℕ → Vec d → Vec n → ℝ) (t : ℕ) (w : Vec d) :=
  sSup (Set.range (score base s R V t w))

def potential {d n} (base : Fin d → Vec n) (s : ℕ → Step d n)
    (R : Vec d → ℝ) (V : ℕ → Vec d → Vec n → ℝ) (a : ℝ) (t : ℕ) :=
  sInf (leader base s R V t '' {w | Floor a w})

def feeAt {d n} (base : Fin d → Vec n) (R : Vec d → ℝ) (C c : ℝ) (w : Vec d) :=
  R w + sqNorm (mix base w)/2 + C + c*Real.log (1+c)/2

/-- Upper bound for the actual stored objective at any auxiliary vector.
The geometric volume estimate is the remaining terminal hypothesis. -/
theorem score_bound {d n} (base : Fin d → Vec n) (s : ℕ → Step d n)
    (R : Vec d → ℝ) (V : ℕ → Vec d → Vec n → ℝ) (t : ℕ) (w : Vec d) (v : Vec n)
    (C c : ℝ) (hc : 0 ≤ c) (hw : Simplex w)
    (prices : ∀ j < t, 0 < traded (s j) ∧ 0 < gain w (s j).price)
    (geom : V t w v ≤ C+c*Real.log (1+excess base s t w v)/2) :
    score base s R V t w v ≤ feeAt base R C c w + cumLoss s t w := by
  have terminal := SaddleRates.terminal_fee (excess base s t w v) c
    (excess_nonneg base s t w v hw prices) hc
  have eq : excess base s t w v = 2*(sqNorm (mix base w)/2+cumLoss s t w-stored base s t w v) := rfl
  dsimp [score,feeAt]
  linarith

private theorem anchor_floor {d n} (q : Fin d → Quad n) (w : Vec d) (hw : Simplex w) :
    -(∑ i, |(q i).c|) ≤ ∑ i, w i*value (q i) 0 := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have wi : w i ≤ 1 := hw.2 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have bound := mul_le_mul_of_nonneg_right wi (abs_nonneg (q i).c)
  have low := mul_le_mul_of_nonneg_left (neg_abs_le (q i).c) (hw.1 i)
  simp only [value,Matrix.mulVec_zero,dotProduct_zero,zero_div,sub_zero,add_zero]
  linarith

/-- Every prefix of rounded trades compared with a common feasible portfolio.
The saddle values are the infimum/supremum of the recursively computed arrays.
Inputs left to the local geometry are the volume estimate and the per-trade inequality. -/
theorem epoch {d n} (base : Fin d → Vec n) (s : ℕ → Step d n) (R : Vec d → ℝ)
    (V : ℕ → Vec d → Vec n → ℝ) (a C c fee : ℝ) (N : ℕ) (u : Vec d)
    (ha : 0 < a) (hc : 0 ≤ c) (hu : Floor a u)
    (market : ∀ j < N, Floor a (s j).trade ∧ Normalized (s j).price)
    (geom : ∀ t ≤ N, ∀ w, Floor a w → ∀ v,
      V t w v ≤ C+c*Real.log (1+excess base s t w v)/2)
    (anchor : ∀ t ≤ N, ∀ w, Floor a w → 0 ≤ R w+V t w 0)
    (paid : ∀ j < N, -Real.log (traded (s j)) + potential base s R V a j
      -potential base s R V a (j+1) ≤ fee) :
    (∑ j ∈ Finset.range N, -Real.log (traded (s j)))-cumLoss s N u ≤
      (N:ℝ)*fee+feeAt base R C c u := by
  have bound (t) (ht : t ≤ N) (w) (hw : Floor a w) (v : Vec n) :=
    score_bound base s R V t w v C c hc hw.1 (fun j hj => by
      obtain ⟨htrade,hrow⟩ := market j (Nat.lt_of_lt_of_le hj ht)
      exact ⟨ha.trans_le (gain_floor a _ _ htrade hrow),ha.trans_le (gain_floor a _ _ hw hrow)⟩)
      (geom t ht w hw v)
  have above (t) (ht : t ≤ N) (w) (hw : Floor a w) :
      BddAbove (Set.range (score base s R V t w)) :=
    ⟨_,fun _ ⟨v,eq⟩ => eq ▸ bound t ht w hw v⟩
  have reach (t) (ht : t ≤ N) (w) (hw : Floor a w) :
      score base s R V t w 0 ≤ leader base s R V t w :=
    le_csSup (above t ht w hw) ⟨0,rfl⟩
  have origin : 0 ≤ potential base s R V a 0 := by
    unfold potential
    have inhabited : (leader base s R V 0 '' {w | Floor a w}).Nonempty :=
      ⟨leader base s R V 0 u,⟨u,hu,rfl⟩⟩
    apply le_csInf inhabited
    rintro _ ⟨w,hw,rfl⟩
    refine le_trans ?_ (reach 0 (Nat.zero_le _) w hw)
    simpa [score,stored,vertices,value] using anchor 0 (Nat.zero_le _) w hw
  have below : BddBelow (leader base s R V N '' {w | Floor a w}) := by
    refine ⟨-(∑ i, |(vertices base s N i).c|),?_⟩
    rintro _ ⟨w,hw,rfl⟩
    refine le_trans ?_ (reach N le_rfl w hw)
    have low := anchor_floor (vertices base s N) w hw.1
    have rest := anchor N le_rfl w hw
    dsimp [score,stored]
    linarith
  have last := csInf_le below (show leader base s R V N u ∈
    leader base s R V N '' {w | Floor a w} from ⟨u,hu,rfl⟩)
  change potential base s R V a N ≤ leader base s R V N u at last
  have cap : leader base s R V N u ≤ feeAt base R C c u+cumLoss s N u := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨v,rfl⟩
    exact bound N le_rfl u hu v
  have chain := SaddleVolume.pathwise N (fun j => -Real.log (traded (s j)))
    (potential base s R V a) fee paid
  linarith

/-- Rounding a nonnegative price row upward changes every simplex gain by
at most the scalar mesh. -/
theorem gain_error {d} (w r upper : Vec d) (mesh : ℝ) (hw : Simplex w)
    (err : ∀ i, r i ≤ upper i ∧ upper i ≤ r i+mesh) :
    gain w r ≤ gain w upper ∧ gain w upper-gain w r ≤ mesh := by
  have low := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (err i).1 (hw.1 i))
  have high := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (err i).2 (hw.1 i))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw.2,one_mul] at high
  exact ⟨low,by dsimp [gain,dotProduct]; linarith⟩

theorem transferred_round {d n} (s : Step d n) (r u : Vec d)
    (alpha a mesh : ℝ) (ha : 0 < a) (hα : alpha < 1)
    (hu : Simplex u) (hp : Floor a s.trade) (hr : Normalized r)
    (err : ∀ i, r i ≤ s.price i ∧ s.price i ≤ r i+mesh)
    (positive : 0 < gain u r) :
    Real.log (gain u r)-Real.log (gain s.trade r) ≤
      Real.log (gain (smooth alpha a u) s.price)-Real.log (traded s)
        +mesh/a-Real.log (1-alpha) := by
  have obs := gain_error s.trade r s.price mesh hp.1 err
  have cmp := gain_error u r s.price mesh hu err
  have pos := lt_of_lt_of_le positive cmp.1
  have keep : 0 < 1-alpha := sub_pos.mpr hα
  have scaled := smooth_gain u s.price alpha a ha.le (fun i => (hr.1 i).trans (err i).1)
  have logs := Real.log_le_log (mul_pos keep pos) scaled
  rw [Real.log_mul keep.ne' pos.ne'] at logs
  have base := SaddleRounding.prefix_fee _ _ _ _ a mesh positive cmp.1 ha
    (gain_floor a _ _ hp hr) obs.1 obs.2
  dsimp [traded]
  linarith

/-- Transfer a finite epoch to true wealth for every comparator, including
comparators with zero wealth. The conclusion uses products so log zero is
never identified with Lean's totalized real logarithm. -/
theorem wealth {d n} (s : ℕ → Step d n) (realRow : ℕ → Vec d) (u : Vec d)
    (N : ℕ) (alpha a mesh bound : ℝ) (ha : 0 < a) (hα : alpha < 1) (hu : Simplex u)
    (market : ∀ j < N, Floor a (s j).trade ∧ Normalized (realRow j) ∧
      ∀ i, realRow j i ≤ (s j).price i ∧ (s j).price i ≤ realRow j i+mesh)
    (account : (∑ j ∈ Finset.range N, -Real.log (traded (s j)))
      -cumLoss s N (smooth alpha a u) ≤ bound) :
    (∏ j ∈ Finset.range N, gain u (realRow j)) ≤
      Real.exp (bound + N*(mesh/a-Real.log (1-alpha))) *
        ∏ j ∈ Finset.range N, gain (s j).trade (realRow j) := by
  have pp (j) (hj : j ∈ Finset.range N) :
      0 < gain (s j).trade (realRow j) := by
    have h := market j (Finset.mem_range.mp hj)
    exact ha.trans_le (gain_floor a _ _ h.1 h.2.1)
  have totalPos := Finset.prod_pos pp
  by_cases zero : ∃ j ∈ Finset.range N, gain u (realRow j)=0
  · obtain ⟨j,hj,hz⟩ := zero
    rw [Finset.prod_eq_zero hj hz]
    exact mul_nonneg (Real.exp_pos _).le totalPos.le
  · have good (j) (hj : j ∈ Finset.range N) : 0 < gain u (realRow j) := by
      have h := market j (Finset.mem_range.mp hj)
      have hn : 0 ≤ gain u (realRow j) := by
        change 0 ≤ ∑ i, u i*realRow j i
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hu.1 i) (h.2.1.1 i))
      exact lt_of_le_of_ne hn (Ne.symm (fun h => zero ⟨j,hj,h⟩))
    have equations := Finset.sum_le_sum (s := Finset.range N) (fun j hj => by
      have h := market j (Finset.mem_range.mp hj)
      exact transferred_round (s j) (realRow j) u alpha a mesh ha hα hu h.1 h.2.1 h.2.2 (good j hj))
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul] at equations
    simp only [cumLoss,Finset.sum_neg_distrib] at account
    apply (Real.log_le_log_iff (Finset.prod_pos good) (mul_pos (Real.exp_pos _) totalPos)).mp
    rw [Real.log_mul (Real.exp_pos _).ne' totalPos.ne',Real.log_exp,
      Real.log_prod _ _ (fun j hj => (good j hj).ne'),
      Real.log_prod _ _ (fun j hj => (pp j hj).ne')]
    linarith

/-- With the actual floor, mesh and smoothing weight, their joint fee is at
most two natural log units on every prefix of a known horizon. -/
theorem transfer_budget (N T : ℕ) (ht : 0 < T) (hn : N ≤ T) (a mesh : ℝ)
    (ha : 0 < a) (prec : mesh ≤ a/T) :
    (N:ℝ)*(mesh/a-Real.log (1-1/((T:ℝ)+1))) ≤ 2 := by
  have pos : 0 < (T:ℝ) := by exact_mod_cast ht
  have one : 1-1/((T:ℝ)+1) = ((T:ℝ)+1)⁻¹*T := by
    field_simp
    ring
  have charg : -Real.log (1-1/((T:ℝ)+1)) ≤ 1/T := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((T:ℝ)+1)/T by positivity)
    rw [one,Real.log_mul (by positivity) pos.ne',Real.log_inv,
      Real.log_div (by positivity) pos.ne'] at *
    have eq : ((T:ℝ)+1)/T-1=1/T := by field_simp; ring
    linarith
  have price : mesh/a ≤ 1/T := by
    apply (div_le_iff₀ ha).mpr
    calc mesh ≤ a/T := prec
         _ = 1/T*a := by ring
  have leT : (N:ℝ) ≤ T := by exact_mod_cast hn
  have a1 := mul_le_mul_of_nonneg_left (show mesh/a-Real.log (1-1/((T:ℝ)+1)) ≤ 2/T
      by simp only [div_eq_mul_inv,one_mul] at charg price ⊢; linarith) (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  have a2 := mul_le_mul_of_nonneg_right leT (show 0 ≤ 2/(T:ℝ) by positivity)
  have eq : (T:ℝ)*(2/T)=2 := by field_simp
  linarith

end
end SaddleEpoch
