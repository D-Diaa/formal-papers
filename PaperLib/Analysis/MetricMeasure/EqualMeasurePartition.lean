module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equal-Measure Diameter-Bounded Partitions via Coordinate Box Splitting

This module constructs equal-measure, diameter-bounded Borel partitions of metric measure spaces
covered by bi-Lipschitz coordinate charts from the unit cube `[-1, 1]^D`.

All results are proved under standard Lean axioms.

## Main declarations

* `MetricMeasure.unitCube`, `MetricMeasure.coordBox`, `MetricMeasure.diam_coordBox_le`,
  `MetricMeasure.diam_unitCube_le`: closed unit cube `[-1, 1]^D`, coordinate boxes
  `∏ i, [a i, b i]`, measurability, compactness, and sup-metric diameter bounds.
* `MetricMeasure.HasBoxVolumeBounds`, `MetricMeasure.HasBoxVolumeBounds.measure_unitCube_lt_top`,
  `MetricMeasure.measureReal_slab_le_of_upper`, `MetricMeasure.measure_hyperplane_eq_zero_of_upper`,
  `MetricMeasure.continuous_measureReal_cut_of_upper`: two-sided comparability with Lebesgue box
  volume, slab estimates, hyperplane nullity, and Lipschitz continuity of 1D cuts.
* `MetricMeasure.boxSplitConst`, `MetricMeasure.boxSplitConst_pos`,
  `MetricMeasure.exists_boxPartition_of_weights`: explicit splitting constant and balanced recursive
  longest-side box splitting placing the final piece in a sub-box at the top corner.
* `MetricMeasure.sliceUnionIntoEqualParts_of_sum`, `MetricMeasure.sliceUnionIntoEqualParts`:
  slicing a finite disjoint union of charted sets into equal-measure pieces by one-dimensional
  intermediate-value cuts.
-/

public section

namespace MetricMeasure

open MeasureTheory Set
open scoped NNReal

section BoxGeometry

/-- The closed `D`-dimensional unit cube `[-1, 1]^D` in `Fin D → ℝ`. -/
@[expose] def unitCube (D : ℕ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- Unfolding identity for `MetricMeasure.unitCube`. -/
theorem unitCube_def (D : ℕ) :
    unitCube D = Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := rfl

/-- Membership characterization for `MetricMeasure.unitCube`. -/
@[simp]
theorem mem_unitCube_iff {D : ℕ} {x : Fin D → ℝ} :
    x ∈ unitCube D ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := by
  simp [unitCube, Pi.le_def, forall_and]

/-- `unitCube D` is measurable. -/
theorem measurableSet_unitCube (D : ℕ) : MeasurableSet (unitCube D) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- `unitCube D` is compact. -/
theorem isCompact_unitCube (D : ℕ) : IsCompact (unitCube D) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The closed coordinate box `∏ i, [a i, b i]` in `Fin D → ℝ`. -/
@[expose] def coordBox {D : ℕ} (a b : Fin D → ℝ) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

/-- Unfolding identity for `MetricMeasure.coordBox`. -/
theorem coordBox_def {D : ℕ} (a b : Fin D → ℝ) :
    coordBox a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := rfl

/-- Membership characterization for `MetricMeasure.coordBox`. -/
@[simp]
theorem mem_coordBox_iff {D : ℕ} {a b x : Fin D → ℝ} :
    x ∈ coordBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  simp [coordBox, Pi.le_def, forall_and]

/-- `coordBox a b` is measurable. -/
theorem measurableSet_coordBox {D : ℕ} (a b : Fin D → ℝ) : MeasurableSet (coordBox a b) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- `coordBox a b` is compact. -/
theorem isCompact_coordBox {D : ℕ} (a b : Fin D → ℝ) : IsCompact (coordBox a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `coordBox a b` is bounded. -/
theorem isBounded_coordBox {D : ℕ} (a b : Fin D → ℝ) : Bornology.IsBounded (coordBox a b) :=
  (isCompact_coordBox a b).isBounded

/-- `unitCube D` as a `coordBox`. -/
theorem coordBox_negOne_one (D : ℕ) :
    coordBox (fun _ : Fin D ↦ (-1 : ℝ)) (fun _ ↦ 1) = unitCube D := rfl

/-- Monotonicity of `coordBox` in its endpoints. -/
theorem coordBox_subset_coordBox {D : ℕ} {a a' b b' : Fin D → ℝ}
    (ha : ∀ i, a' i ≤ a i) (hb : ∀ i, b i ≤ b' i) :
    coordBox a b ⊆ coordBox a' b' := by
  intro x hx
  simp only [mem_coordBox_iff] at hx ⊢
  intro i
  exact ⟨(ha i).trans (hx i).1, (hx i).2.trans (hb i)⟩

/-- A `coordBox` with endpoints in `[-1, 1]` is contained in `unitCube D`. -/
theorem coordBox_subset_unitCube {D : ℕ} {a b : Fin D → ℝ}
    (ha : ∀ i, -1 ≤ a i) (hb : ∀ i, b i ≤ 1) :
    coordBox a b ⊆ unitCube D := by
  rw [← coordBox_negOne_one]
  exact coordBox_subset_coordBox ha hb

/-- Diameter bound on `coordBox a b` in the sup metric on `Fin D → ℝ`. -/
theorem diam_coordBox_le {D : ℕ} {a b : Fin D → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, b i - a i ≤ d) :
    Metric.diam (coordBox a b) ≤ d := by
  refine Metric.diam_le_of_forall_dist_le hd fun x hx y hy ↦ ?_
  rw [dist_pi_le_iff hd]
  intro i
  simp only [mem_coordBox_iff] at hx hy
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2, h i]

/-- Diameter of `unitCube D` is at most `2`. -/
theorem diam_unitCube_le (D : ℕ) : Metric.diam (unitCube D) ≤ 2 := by
  rw [← coordBox_negOne_one]
  exact diam_coordBox_le (by norm_num) fun _ ↦ by norm_num

end BoxGeometry

section BoxVolumeBounds

/-- Two-sided comparability of `ν.real` with Lebesgue box volume on boxes inside `unitCube D`. -/
@[expose] def HasBoxVolumeBounds (D : ℕ) (c_lo c_hi : ℝ) (ν : Measure (Fin D → ℝ)) : Prop :=
  ∀ u v : Fin D → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) →
    c_lo * (∏ i, (v i - u i)) ≤ ν.real (coordBox u v) ∧
      ν.real (coordBox u v) ≤ c_hi * (∏ i, (v i - u i))

/-- Unfolding identity for `MetricMeasure.HasBoxVolumeBounds`. -/
theorem hasBoxVolumeBounds_def (D : ℕ) (c_lo c_hi : ℝ) (ν : Measure (Fin D → ℝ)) :
    HasBoxVolumeBounds D c_lo c_hi ν =
      (∀ u v : Fin D → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) →
        c_lo * (∏ i, (v i - u i)) ≤ ν.real (coordBox u v) ∧
          ν.real (coordBox u v) ≤ c_hi * (∏ i, (v i - u i))) := rfl

/-- Characterization of `MetricMeasure.HasBoxVolumeBounds`. -/
@[simp]
theorem hasBoxVolumeBounds_iff {D : ℕ} {c_lo c_hi : ℝ} {ν : Measure (Fin D → ℝ)} :
    HasBoxVolumeBounds D c_lo c_hi ν ↔
      ∀ u v : Fin D → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) →
        c_lo * (∏ i, (v i - u i)) ≤ ν.real (coordBox u v) ∧
          ν.real (coordBox u v) ≤ c_hi * (∏ i, (v i - u i)) := Iff.rfl

private noncomputable def clampUnit (t : ℝ) : ℝ := max (-1 : ℝ) (min 1 t)

private lemma clampUnit_mem_Icc (t : ℝ) : -1 ≤ clampUnit t ∧ clampUnit t ≤ 1 := by
  simp only [clampUnit, le_max_iff, max_le_iff, min_le_iff]
  exact ⟨Or.inl le_rfl, by norm_num, Or.inl le_rfl⟩

private lemma monotone_clampUnit : Monotone clampUnit := fun _ _ h ↦
  max_le_max le_rfl (min_le_min le_rfl h)

private lemma clampUnit_sub_le {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    clampUnit t₂ - clampUnit t₁ ≤ t₂ - t₁ := by
  rcases le_total t₁ 1 with h1 | h1 <;> rcases le_total t₂ 1 with h2 | h2
  · simp only [clampUnit, min_eq_right h1, min_eq_right h2]
    rcases le_total (-1) t₁ with hm1 | hm1 <;> rcases le_total (-1) t₂ with hm2 | hm2
    · rw [max_eq_right hm1, max_eq_right hm2]
    · rw [max_eq_right hm1, max_eq_left hm2]; linarith
    · rw [max_eq_left hm1, max_eq_right hm2]; linarith
    · rw [max_eq_left hm1, max_eq_left hm2]; linarith
  · simp only [clampUnit, min_eq_right h1, min_eq_left h2]
    rw [max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rcases le_total (-1) t₁ with hm1 | hm1
    · rw [max_eq_right hm1]; linarith
    · rw [max_eq_left hm1]; linarith
  · have : t₁ = t₂ := by linarith
    subst this
    simp
  · simp only [clampUnit, min_eq_left h1, min_eq_left h2]
    linarith

private lemma clampUnit_eq_self {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) : clampUnit t = t := by
  simp [clampUnit, min_eq_right ht2, max_eq_right ht1]

private lemma prod_update_slab {D : ℕ} (i₀ : Fin D) (a b : ℝ) :
    (∏ i : Fin D,
      (Function.update (fun _ ↦ (1 : ℝ)) i₀ b i -
        Function.update (fun _ ↦ (-1 : ℝ)) i₀ a i)) =
      (b - a) * (2 : ℝ) ^ (D - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [Function.update_self]
  have hprod :
      (∏ i ∈ Finset.univ.erase i₀,
        (Function.update (fun _ ↦ (1 : ℝ)) i₀ b i -
          Function.update (fun _ ↦ (-1 : ℝ)) i₀ a i)) =
        (2 : ℝ) ^ (D - 1) := by
    calc (∏ i ∈ Finset.univ.erase i₀,
          (Function.update (fun _ ↦ (1 : ℝ)) i₀ b i -
            Function.update (fun _ ↦ (-1 : ℝ)) i₀ a i))
        = ∏ _i ∈ Finset.univ.erase i₀, (2 : ℝ) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [Function.update_of_ne hne]
          norm_num
      _ = (2 : ℝ) ^ (Finset.univ.erase i₀).card := Finset.prod_const _
      _ = (2 : ℝ) ^ (D - 1) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  rw [hprod]

/-- From a positive lower box volume bound, `ν (unitCube D) < ⊤`. -/
theorem HasBoxVolumeBounds.measure_unitCube_lt_top {D : ℕ} {c_lo c_hi : ℝ}
    {ν : Measure (Fin D → ℝ)} (hc_lo : 0 < c_lo) (hν : HasBoxVolumeBounds D c_lo c_hi ν) :
    ν (unitCube D) < ⊤ := by
  have hbound := (hν (fun _ ↦ -1) (fun _ ↦ 1) fun _ ↦ ⟨le_rfl, by norm_num, le_rfl⟩).1
  have hpos : 0 < ν.real (unitCube D) := by
    have hprod : (∏ _i : Fin D, ((1 : ℝ) - (-1))) = (2 : ℝ) ^ D := by
      simp [show (1 : ℝ) - (-1) = 2 by norm_num]
    rw [coordBox_negOne_one, hprod] at hbound
    exact lt_of_lt_of_le (mul_pos hc_lo (by positivity)) hbound
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  simp [Measure.real, htop] at hpos

/-- Upper slab estimate for subsets of `unitCube D` under an upper box volume bound. -/
theorem measureReal_slab_le_of_upper {D : ℕ} {c_hi : ℝ} (hc_hi : 0 ≤ c_hi)
    {ν : Measure (Fin D → ℝ)} (hfin : ν (unitCube D) ≠ ⊤)
    (hupper : ∀ u v : Fin D → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) →
      ν.real (coordBox u v) ≤ c_hi * (∏ i, (v i - u i)))
    {S : Set (Fin D → ℝ)} (hS : S ⊆ unitCube D) (i₀ : Fin D) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ν.real (S ∩ {x | t₁ < x i₀ ∧ x i₀ ≤ t₂}) ≤ c_hi * (2 : ℝ) ^ (D - 1) * (t₂ - t₁) := by
  let u : Fin D → ℝ := Function.update (fun _ ↦ (-1 : ℝ)) i₀ (clampUnit t₁)
  let v : Fin D → ℝ := Function.update (fun _ ↦ (1 : ℝ)) i₀ (clampUnit t₂)
  have huv : ∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [u, v, Function.update_self]
      exact ⟨(clampUnit_mem_Icc t₁).1, monotone_clampUnit ht, (clampUnit_mem_Icc t₂).2⟩
    · simp only [u, v, Function.update_of_ne hi]
      exact ⟨le_rfl, by norm_num, le_rfl⟩
  have hsub : S ∩ {x | t₁ < x i₀ ∧ x i₀ ≤ t₂} ⊆ coordBox u v := by
    intro x ⟨hxS, hx1, hx2⟩
    rw [mem_coordBox_iff]
    intro i
    have hxU := mem_unitCube_iff.mp (hS hxS) i
    by_cases hi : i = i₀
    · subst hi
      simp only [u, v, Function.update_self]
      rw [← clampUnit_eq_self hxU.1 hxU.2]
      exact ⟨monotone_clampUnit hx1.le, monotone_clampUnit hx2⟩
    · simp only [u, v, Function.update_of_ne hi]
      exact hxU
  have hbox_fin : ν (coordBox u v) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (coordBox_subset_unitCube (fun i ↦ (huv i).1)
      (fun i ↦ (huv i).2.2)))
  calc ν.real (S ∩ {x | t₁ < x i₀ ∧ x i₀ ≤ t₂})
      ≤ ν.real (coordBox u v) := measureReal_mono hsub hbox_fin
    _ ≤ c_hi * (∏ i, (v i - u i)) := hupper u v huv
    _ = c_hi * ((clampUnit t₂ - clampUnit t₁) * (2 : ℝ) ^ (D - 1)) := by
        rw [prod_update_slab]
    _ = c_hi * (2 : ℝ) ^ (D - 1) * (clampUnit t₂ - clampUnit t₁) := by ring
    _ ≤ c_hi * (2 : ℝ) ^ (D - 1) * (t₂ - t₁) :=
        mul_le_mul_of_nonneg_left (clampUnit_sub_le ht) (by positivity)

/-- Hyperplane slices inside `unitCube D` have `ν`-measure `0` under an upper box bound. -/
theorem measure_hyperplane_eq_zero_of_upper {D : ℕ} {c_hi : ℝ} (hc_hi : 0 ≤ c_hi)
    {ν : Measure (Fin D → ℝ)} (hfin : ν (unitCube D) ≠ ⊤)
    (hupper : ∀ u v : Fin D → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) →
      ν.real (coordBox u v) ≤ c_hi * (∏ i, (v i - u i)))
    (i₀ : Fin D) (t : ℝ) :
    ν (unitCube D ∩ {x | x i₀ = t}) = 0 := by
  have hfin_slice : ν (unitCube D ∩ {x | x i₀ = t}) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hzero_real : ν.real (unitCube D ∩ {x | x i₀ = t}) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hK : 0 < c_hi * (2 : ℝ) ^ (D - 1) + 1 := by positivity
    let δ : ℝ := ε / (c_hi * (2 : ℝ) ^ (D - 1) + 1)
    have hδ : 0 < δ := div_pos hε hK
    have hsub : unitCube D ∩ {x | x i₀ = t} ⊆ unitCube D ∩ {x | t - δ < x i₀ ∧ x i₀ ≤ t} := by
      intro x ⟨hxU, hxt⟩
      dsimp at hxt
      exact ⟨hxU, by linarith, hxt.le⟩
    have hslab_fin : ν (unitCube D ∩ {x | t - δ < x i₀ ∧ x i₀ ≤ t}) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
    calc ν.real (unitCube D ∩ {x | x i₀ = t})
        ≤ ν.real (unitCube D ∩ {x | t - δ < x i₀ ∧ x i₀ ≤ t}) :=
          measureReal_mono hsub hslab_fin
      _ ≤ c_hi * (2 : ℝ) ^ (D - 1) * (t - (t - δ)) :=
          measureReal_slab_le_of_upper hc_hi hfin hupper Subset.rfl i₀ (by linarith)
      _ = c_hi * (2 : ℝ) ^ (D - 1) * δ := by ring
      _ ≤ (c_hi * (2 : ℝ) ^ (D - 1) + 1) * δ := by
          have : 0 ≤ δ := hδ.le
          nlinarith
      _ = ε := by
          dsimp [δ]
          field_simp [hK.ne']
      _ = 0 + ε := (zero_add ε).symm
  rw [← ofReal_measureReal hfin_slice, hzero_real, ENNReal.ofReal_zero]

/-- Continuity of one-dimensional cumulative cut measures on subsets of `unitCube D`. -/
theorem continuous_measureReal_cut_of_upper {D : ℕ} {c_hi : ℝ} (hc_hi : 0 ≤ c_hi)
    {ν : Measure (Fin D → ℝ)} (hfin : ν (unitCube D) ≠ ⊤)
    (hupper : ∀ u v : Fin D → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) →
      ν.real (coordBox u v) ≤ c_hi * (∏ i, (v i - u i)))
    {S : Set (Fin D → ℝ)} (hS : S ⊆ unitCube D) (hSm : MeasurableSet S) (i₀ : Fin D) :
    Continuous (fun t : ℝ ↦ ν.real (S ∩ {x | x i₀ ≤ t})) := by
  let K : ℝ≥0 := ⟨c_hi * (2 : ℝ) ^ (D - 1), by positivity⟩
  have hle : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      dist (ν.real (S ∩ {x | x i₀ ≤ t₁})) (ν.real (S ∩ {x | x i₀ ≤ t₂})) ≤
        (K : ℝ) * dist t₁ t₂ := by
    intro t₁ t₂ ht
    have hfin2 : ν (S ∩ {x | x i₀ ≤ t₂}) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (inter_subset_left.trans hS))
    have hsub12 : S ∩ {x | x i₀ ≤ t₁} ⊆ S ∩ {x | x i₀ ≤ t₂} := by
      intro x ⟨hxS, hx1⟩
      exact ⟨hxS, hx1.trans ht⟩
    have hmeas1 : MeasurableSet (S ∩ {x | x i₀ ≤ t₁}) :=
      hSm.inter (measurableSet_le (measurable_pi_apply i₀) measurable_const)
    have hdiff_eq :
        (S ∩ {x | x i₀ ≤ t₂}) \ (S ∩ {x | x i₀ ≤ t₁}) = S ∩ {x | t₁ < x i₀ ∧ x i₀ ≤ t₂} := by
      ext x
      simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_and, not_le]
      tauto
    have hmono : ν.real (S ∩ {x | x i₀ ≤ t₁}) ≤ ν.real (S ∩ {x | x i₀ ≤ t₂}) :=
      measureReal_mono hsub12 hfin2
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono),
      ← measureReal_sdiff hsub12 hmeas1 hfin2, hdiff_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ht)]
    exact measureReal_slab_le_of_upper hc_hi hfin hupper hS i₀ ht
  refine LipschitzWith.continuous (K := K) ?_
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  rcases le_total t₁ t₂ with ht | ht
  · exact hle t₁ t₂ ht
  · rw [dist_comm, dist_comm t₁ t₂]
    exact hle t₂ t₁ ht

end BoxVolumeBounds

section BoxSplitting

/-- Explicit diameter constant for balanced recursive box splitting inside `unitCube D`. -/
@[expose] noncomputable def boxSplitConst (D : ℕ) (c_lo c_hi ρ : ℝ) : ℝ :=
  max ρ (12 * c_hi / c_lo) * (2 * c_hi / c_lo) ^ (1 / (D : ℝ)) * 2

/-- Unfolding identity for `MetricMeasure.boxSplitConst`. -/
theorem boxSplitConst_apply (D : ℕ) (c_lo c_hi ρ : ℝ) :
    boxSplitConst D c_lo c_hi ρ =
      max ρ (12 * c_hi / c_lo) * (2 * c_hi / c_lo) ^ (1 / (D : ℝ)) * 2 := rfl

/-- Positivity of `MetricMeasure.boxSplitConst`. -/
theorem boxSplitConst_pos {D : ℕ} {c_lo c_hi ρ : ℝ} (hc_lo : 0 < c_lo) (hc : c_lo ≤ c_hi) :
    0 < boxSplitConst D c_lo c_hi ρ := by
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hc
  have h1 : 0 < max ρ (12 * c_hi / c_lo) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have h2 : 0 < (2 * c_hi / c_lo) ^ (1 / (D : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  unfold boxSplitConst
  positivity

private lemma measureReal_eq_of_subset_diff_null {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {S T : Set α} (hST : S ⊆ T) (hSm : MeasurableSet S) (hTfin : ν T ≠ ⊤)
    (hnull : ν (T \ S) = 0) : ν.real S = ν.real T := by
  have hdiff := measureReal_sdiff hST hSm hTfin
  have hzero : ν.real (T \ S) = 0 := by simp [Measure.real, hnull]
  have hle : ν.real S ≤ ν.real T := measureReal_mono hST hTfin
  linarith

private lemma boxSplit_side_ratio {D : ℕ} {c_lo c_hi M_aspect W W' : ℝ}
    (hc_lo : 0 < c_lo) (hM : 12 * c_hi / c_lo ≤ M_aspect) (i₀ : Fin D)
    {a b a' b' : Fin D → ℝ} (hside : ∀ i ≠ i₀, b' i - a' i = b i - a i)
    (hpos : ∀ i, 0 < b i - a i) (hpos' : 0 ≤ b' i₀ - a' i₀)
    (hlo : c_lo * ∏ i, (b i - a i) ≤ W) (hhi : W' ≤ c_hi * ∏ i, (b' i - a' i))
    (hW : W ≤ 12 * W') :
    b i₀ - a i₀ ≤ M_aspect * (b' i₀ - a' i₀) := by
  have hP_pos : 0 < ∏ i ∈ Finset.univ.erase i₀, (b i - a i) :=
    Finset.prod_pos fun i _ ↦ hpos i
  have hvol_ab : (∏ i, (b i - a i)) =
      (b i₀ - a i₀) * ∏ i ∈ Finset.univ.erase i₀, (b i - a i) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  have hvol_ab' : (∏ i, (b' i - a' i)) =
      (b' i₀ - a' i₀) * ∏ i ∈ Finset.univ.erase i₀, (b i - a i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ hside i (Finset.mem_erase.mp hi).1
  rw [hvol_ab] at hlo
  rw [hvol_ab'] at hhi
  have hprod_ineq :
      (c_lo * (b i₀ - a i₀)) * ∏ i ∈ Finset.univ.erase i₀, (b i - a i) ≤
        (12 * c_hi * (b' i₀ - a' i₀)) * ∏ i ∈ Finset.univ.erase i₀, (b i - a i) := by
    linarith
  have hlin : c_lo * (b i₀ - a i₀) ≤ 12 * c_hi * (b' i₀ - a' i₀) :=
    le_of_mul_le_mul_right hprod_ineq hP_pos
  have hdiv : b i₀ - a i₀ ≤ (12 * c_hi / c_lo) * (b' i₀ - a' i₀) := by
    have hmul : (12 * c_hi / c_lo) * (b' i₀ - a' i₀) * c_lo = 12 * c_hi * (b' i₀ - a' i₀) := by
      field_simp [hc_lo.ne']
    rw [mul_comm c_lo] at hlin
    exact le_of_mul_le_mul_right (hlin.trans_eq hmul.symm) hc_lo
  exact hdiv.trans (mul_le_mul_of_nonneg_right hM hpos')

private lemma boxSplit_aux {D : ℕ} (hD : 1 ≤ D) {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hc : c_lo ≤ c_hi) {ν : Measure (Fin D → ℝ)} (hν : HasBoxVolumeBounds D c_lo c_hi ν)
    {avg₀ M_aspect : ℝ} (havg : 0 < avg₀) (hM : 12 * c_hi / c_lo ≤ M_aspect)
    (r : ℕ) (hr : 1 ≤ r) (S : Set (Fin D → ℝ)) (hSm : MeasurableSet S)
    (a b : Fin D → ℝ) (hab : ∀ i, -1 ≤ a i ∧ a i < b i ∧ b i ≤ 1)
    (hSb : S ⊆ coordBox a b) (hSnull : ν (coordBox a b \ S) = 0)
    (hAspect : ∀ i j, b i - a i ≤ M_aspect * (b j - a j))
    (w : Fin r → ℝ) (hw_sum : ∑ j, w j = ν.real S)
    (hw_bounds : ∀ j, (1 / 2 : ℝ) * avg₀ ≤ w j ∧ w j ≤ 2 * avg₀) :
    ∃ (B : Fin r → Set (Fin D → ℝ)) (u v : Fin r → Fin D → ℝ),
      (∀ j, MeasurableSet (B j)) ∧
      Pairwise (Function.onFun Disjoint B) ∧
      (⋃ j, B j) = S ∧
      (∀ j, ν.real (B j) = w j) ∧
      (∀ j, B j ⊆ coordBox (u j) (v j)) ∧
      (∀ j i, a i ≤ u j i ∧ u j i < v j i ∧ v j i ≤ b i) ∧
      (∀ j i k, v j i - u j i ≤ M_aspect * (v j k - u j k)) ∧
      (∀ j, ν.real (coordBox (u j) (v j)) ≤ 2 * avg₀) ∧
      v ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = b := by
  induction r using Nat.strong_induction_on generalizing S a b with
  | ind r ih =>
    have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hc
    have hfin : ν (unitCube D) ≠ ⊤ := (hν.measure_unitCube_lt_top hc_lo).ne
    have hbox_sub : coordBox a b ⊆ unitCube D :=
      coordBox_subset_unitCube (fun i ↦ (hab i).1) (fun i ↦ (hab i).2.2)
    have hbox_fin : ν (coordBox a b) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hbox_sub)
    have hνS : ν.real S = ν.real (coordBox a b) :=
      measureReal_eq_of_subset_diff_null hSb hSm hbox_fin hSnull
    by_cases hr1 : r = 1
    · subst hr1
      refine ⟨fun _ ↦ S, fun _ ↦ a, fun _ ↦ b, fun _ ↦ hSm, ?_, ?_, ?_, fun _ ↦ hSb,
        fun _ i ↦ ⟨le_rfl, (hab i).2.1, le_rfl⟩, fun _ ↦ hAspect, ?_, rfl⟩
      · intro j₁ j₂ hne
        exact (hne (Subsingleton.elim j₁ j₂)).elim
      · ext x
        simp only [mem_iUnion, exists_const]
      · intro j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simpa using hw_sum.symm
      · intro j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        rw [← hνS, ← hw_sum]
        simpa using (hw_bounds 0).2
    · have hr2 : 2 ≤ r := by omega
      let k : ℕ := r / 2
      have hk_ge : 1 ≤ k := by omega
      have hk_lt : k < r := by omega
      have hrk_ge : 1 ≤ r - k := by omega
      have hrk_lt : r - k < r := by omega
      have h3k : r ≤ 3 * k := by omega
      have h3rk : r ≤ 3 * (r - k) := by omega
      let e : Fin (k + (r - k)) ≃ Fin r := finCongr (by omega)
      let w_lo : Fin k → ℝ := fun j ↦ w (e (Fin.castAdd (r - k) j))
      let w_hi : Fin (r - k) → ℝ := fun j ↦ w (e (Fin.natAdd k j))
      have hw_split : ∑ j, w_lo j + ∑ j, w_hi j = ∑ j, w j := by
        dsimp only [w_lo, w_hi]
        rw [← Fin.sum_univ_add (fun i ↦ w (e i))]
        exact Equiv.sum_comp e w
      let target : ℝ := ∑ j, w_lo j
      have hw_lo_ge : ((k : ℕ) : ℝ) * ((1 / 2 : ℝ) * avg₀) ≤ target := by
        calc ((k : ℕ) : ℝ) * ((1 / 2 : ℝ) * avg₀)
            = ∑ _j : Fin k, ((1 / 2 : ℝ) * avg₀) := by simp
          _ ≤ ∑ j : Fin k, w_lo j := Finset.sum_le_sum fun j _ ↦ (hw_bounds _).1
      have hw_hi_ge : ((r - k : ℕ) : ℝ) * ((1 / 2 : ℝ) * avg₀) ≤ ∑ j, w_hi j := by
        calc ((r - k : ℕ) : ℝ) * ((1 / 2 : ℝ) * avg₀)
            = ∑ _j : Fin (r - k), ((1 / 2 : ℝ) * avg₀) := by simp
          _ ≤ ∑ j : Fin (r - k), w_hi j := Finset.sum_le_sum fun j _ ↦ (hw_bounds _).1
      have htarget_pos : 0 < target := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge
        exact lt_of_lt_of_le (by positivity) hw_lo_ge
      have hhi_pos : 0 < ∑ j, w_hi j := by
        have hrkpos : (0 : ℝ) < ((r - k : ℕ) : ℝ) := by exact_mod_cast hrk_ge
        exact lt_of_lt_of_le (by positivity) hw_hi_ge
      have htarget_lt : target < ν.real (coordBox a b) := by
        linarith [hw_split, hw_sum, hνS]
      have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_max_image Finset.univ (fun i : Fin D ↦ b i - a i) Finset.univ_nonempty
      let f : ℝ → ℝ := fun t ↦ ν.real (coordBox a b ∩ {x | x i₀ ≤ t})
      have hf_cont : Continuous f :=
        continuous_measureReal_cut_of_upper hc_hi.le hfin (fun u v huv ↦ (hν u v huv).2)
          hbox_sub (measurableSet_coordBox a b) i₀
      have hfa : f (a i₀) = 0 := by
        have hsub_a : coordBox a b ∩ {x | x i₀ ≤ a i₀} ⊆ unitCube D ∩ {x | x i₀ = a i₀} := by
          intro x ⟨hx, hxa⟩
          dsimp at hxa
          exact ⟨hbox_sub hx, le_antisymm hxa (mem_coordBox_iff.mp hx i₀).1⟩
        have hzero : ν (unitCube D ∩ {x | x i₀ = a i₀}) = 0 :=
          measure_hyperplane_eq_zero_of_upper hc_hi.le hfin (fun u v huv ↦ (hν u v huv).2)
            i₀ (a i₀)
        have hfin_a : ν (unitCube D ∩ {x | x i₀ = a i₀}) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
        exact le_antisymm ((measureReal_mono hsub_a hfin_a).trans (by simp [Measure.real, hzero]))
          measureReal_nonneg
      have hfb : f (b i₀) = ν.real (coordBox a b) := by
        have heq : coordBox a b ∩ {x | x i₀ ≤ b i₀} = coordBox a b := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
          intro hx
          exact (mem_coordBox_iff.mp hx i₀).2
        simp [f, heq]
      have hmem_ivt : target ∈ Set.Icc (f (a i₀)) (f (b i₀)) := by
        rw [hfa, hfb]
        exact ⟨htarget_pos.le, htarget_lt.le⟩
      obtain ⟨t, ht_icc, hft⟩ :=
        intermediate_value_Icc (hab i₀).2.1.le hf_cont.continuousOn hmem_ivt
      have ht_lo : a i₀ < t := by
        refine lt_of_le_of_ne ht_icc.1 ?_
        rintro rfl
        linarith [hfa, hft, htarget_pos]
      have ht_hi : t < b i₀ := by
        refine lt_of_le_of_ne ht_icc.2 ?_
        rintro rfl
        linarith [hfb, hft, htarget_lt]
      let b' : Fin D → ℝ := Function.update b i₀ t
      let a' : Fin D → ℝ := Function.update a i₀ t
      let S_lo : Set (Fin D → ℝ) := S ∩ {x | x i₀ ≤ t}
      let S_hi : Set (Fin D → ℝ) := S ∩ {x | t < x i₀}
      have hSm_lo : MeasurableSet S_lo :=
        hSm.inter (measurableSet_le (measurable_pi_apply i₀) measurable_const)
      have hSm_hi : MeasurableSet S_hi :=
        hSm.inter (measurableSet_lt measurable_const (measurable_pi_apply i₀))
      have hab_lo : ∀ i, -1 ≤ a i ∧ a i < b' i ∧ b' i ≤ 1 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [b', Function.update_self]
          exact ⟨(hab i).1, ht_lo, ht_hi.le.trans (hab i).2.2⟩
        · simp only [b', Function.update_of_ne hi]
          exact hab i
      have hab_hi : ∀ i, -1 ≤ a' i ∧ a' i < b i ∧ b i ≤ 1 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [a', Function.update_self]
          exact ⟨(hab i).1.trans ht_lo.le, ht_hi, (hab i).2.2⟩
        · simp only [a', Function.update_of_ne hi]
          exact hab i
      have hbox_lo_eq : coordBox a b' = coordBox a b ∩ {x | x i₀ ≤ t} := by
        ext x
        simp only [mem_coordBox_iff, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro hx
          refine ⟨fun i ↦ ?_, ?_⟩
          · by_cases hi : i = i₀
            · subst hi
              have hx' := hx i
              simp only [b', Function.update_self] at hx'
              exact ⟨hx'.1, hx'.2.trans ht_hi.le⟩
            · simpa [b', hi] using hx i
          · simpa [b'] using (hx i₀).2
        · intro ⟨hx, hxt⟩ i
          by_cases hi : i = i₀
          · subst hi; simp [b', (hx i).1, hxt]
          · simp [b', hi, hx i]
      have hS_lo_sub : S_lo ⊆ coordBox a b' := by
        rw [hbox_lo_eq]
        exact inter_subset_inter_left _ hSb
      have hS_hi_sub : S_hi ⊆ coordBox a' b := by
        intro x ⟨hxS, hxt⟩
        dsimp at hxt
        rw [mem_coordBox_iff]
        intro i
        have hxab := mem_coordBox_iff.mp (hSb hxS) i
        by_cases hi : i = i₀
        · subst hi; simp [a', hxt.le, hxab.2]
        · simp [a', hi, hxab]
      have hS_lo_null : ν (coordBox a b' \ S_lo) = 0 := by
        have hsub : coordBox a b' \ S_lo ⊆ coordBox a b \ S := by
          intro x ⟨hxbox, hxnot⟩
          rw [hbox_lo_eq] at hxbox
          refine ⟨hxbox.1, fun hxS ↦ hxnot ⟨hxS, hxbox.2⟩⟩
        exact measure_mono_null hsub hSnull
      have hS_hi_null : ν (coordBox a' b \ S_hi) = 0 := by
        have hplane : ν (unitCube D ∩ {x | x i₀ = t}) = 0 :=
          measure_hyperplane_eq_zero_of_upper hc_hi.le hfin (fun u v huv ↦ (hν u v huv).2) i₀ t
        have hsub : coordBox a' b \ S_hi ⊆ (coordBox a b \ S) ∪ (unitCube D ∩ {x | x i₀ = t}) := by
          intro x ⟨hxbox, hxnot⟩
          have hxab : x ∈ coordBox a b := by
            rw [mem_coordBox_iff]
            intro i
            have hxi := mem_coordBox_iff.mp hxbox i
            by_cases hi : i = i₀
            · subst hi; simp only [a', Function.update_self] at hxi
              exact ⟨ht_lo.le.trans hxi.1, hxi.2⟩
            · simpa [a', hi] using hxi
          have hxt_ge : t ≤ x i₀ := by
            simpa [a'] using (mem_coordBox_iff.mp hxbox i₀).1
          rcases eq_or_lt_of_le hxt_ge with hxt_eq | hxt_gt
          · exact Or.inr ⟨hbox_sub hxab, hxt_eq.symm⟩
          · exact Or.inl ⟨hxab, fun hxS ↦ hxnot ⟨hxS, hxt_gt⟩⟩
        exact measure_mono_null hsub (measure_union_null hSnull hplane)
      have hν_S_lo : ν.real S_lo = ∑ j, w_lo j := by
        have hbox_lo_fin : ν (coordBox a b') ≠ ⊤ :=
          ne_top_of_le_ne_top hbox_fin (measure_mono (by rw [hbox_lo_eq]; exact inter_subset_left))
        rw [measureReal_eq_of_subset_diff_null hS_lo_sub hSm_lo hbox_lo_fin hS_lo_null,
          hbox_lo_eq]
        exact hft
      have hdisj_lohi : Disjoint S_lo S_hi := by
        rw [Set.disjoint_left]
        intro x ⟨_, hx1⟩ ⟨_, hx2⟩
        dsimp at hx1 hx2
        linarith
      have hunion_lohi : S_lo ∪ S_hi = S := by
        ext x
        simp only [S_lo, S_hi, mem_union, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases le_or_gt (x i₀) t with hxt | hxt
          · exact Or.inl ⟨h, hxt⟩
          · exact Or.inr ⟨h, hxt⟩
      have hS_fin : ν S ≠ ⊤ := ne_top_of_le_ne_top hbox_fin (measure_mono hSb)
      have hS_lo_fin : ν S_lo ≠ ⊤ := ne_top_of_le_ne_top hS_fin (measure_mono inter_subset_left)
      have hS_hi_fin : ν S_hi ≠ ⊤ := ne_top_of_le_ne_top hS_fin (measure_mono inter_subset_left)
      have hν_S_hi : ν.real S_hi = ∑ j, w_hi j := by
        have hadd : ν.real S = ν.real S_lo + ν.real S_hi := by
          rw [← hunion_lohi, measureReal_union hdisj_lohi hSm_hi hS_lo_fin hS_hi_fin]
        linarith [hw_split, hw_sum, hν_S_lo]
      have hW_S_le : ν.real (coordBox a b) ≤ 2 * (r : ℝ) * avg₀ := by
        rw [← hνS, ← hw_sum]
        calc ∑ j : Fin r, w j
            ≤ ∑ _j : Fin r, (2 * avg₀) := Finset.sum_le_sum fun j _ ↦ (hw_bounds j).2
          _ = 2 * (r : ℝ) * avg₀ := by simp; ring
      have hvol_pos : ∀ i' : Fin D, 0 < b i' - a i' := fun i' ↦ sub_pos.mpr (hab i').2.1
      have hside_lo : b i₀ - a i₀ ≤ M_aspect * (b' i₀ - a i₀) := by
        have hbox_lo_fin : ν (coordBox a b') ≠ ⊤ :=
          ne_top_of_le_ne_top hbox_fin (measure_mono (by rw [hbox_lo_eq]; exact inter_subset_left))
        have hW_lo_ge : (1 / 2 : ℝ) * (k : ℝ) * avg₀ ≤ ν.real (coordBox a b') := by
          rw [← measureReal_eq_of_subset_diff_null hS_lo_sub hSm_lo hbox_lo_fin hS_lo_null,
            hν_S_lo]
          linarith
        have hW_ratio : ν.real (coordBox a b) ≤ 12 * ν.real (coordBox a b') := by
          have h3kR : (r : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h3k
          nlinarith
        exact boxSplit_side_ratio hc_lo hM i₀ (fun i hi ↦ by simp [b', hi]) hvol_pos
          (sub_nonneg.mpr (hab_lo i₀).2.1.le)
          (hν a b fun i ↦ ⟨(hab i).1, (hab i).2.1.le, (hab i).2.2⟩).1
          (hν a b' fun i ↦ ⟨(hab_lo i).1, (hab_lo i).2.1.le, (hab_lo i).2.2⟩).2 hW_ratio
      have hside_hi : b i₀ - a i₀ ≤ M_aspect * (b i₀ - a' i₀) := by
        have hbox_hi_fin : ν (coordBox a' b) ≠ ⊤ :=
          ne_top_of_le_ne_top hfin (measure_mono (coordBox_subset_unitCube
            (fun i ↦ (hab_hi i).1) (fun i ↦ (hab_hi i).2.2)))
        have hW_hi_ge : (1 / 2 : ℝ) * ((r - k : ℕ) : ℝ) * avg₀ ≤ ν.real (coordBox a' b) := by
          rw [← measureReal_eq_of_subset_diff_null hS_hi_sub hSm_hi hbox_hi_fin hS_hi_null,
            hν_S_hi]
          linarith
        have hW_ratio : ν.real (coordBox a b) ≤ 12 * ν.real (coordBox a' b) := by
          have h3rkR : (r : ℝ) ≤ 3 * ((r - k : ℕ) : ℝ) := by exact_mod_cast h3rk
          nlinarith
        exact boxSplit_side_ratio hc_lo hM i₀ (fun i hi ↦ by simp [a', hi]) hvol_pos
          (sub_nonneg.mpr (hab_hi i₀).2.1.le)
          (hν a b fun i ↦ ⟨(hab i).1, (hab i).2.1.le, (hab i).2.2⟩).1
          (hν a' b fun i ↦ ⟨(hab_hi i).1, (hab_hi i).2.1.le, (hab_hi i).2.2⟩).2 hW_ratio
      have hAspect_lo : ∀ i j, b' i - a i ≤ M_aspect * (b' j - a j) := by
        intro i j
        have hbi : b' i - a i ≤ b i - a i := by
          by_cases hi : i = i₀
          · subst hi; simp [b']; linarith
          · simp [b', hi]
        by_cases hj : j = i₀
        · subst hj
          exact hbi.trans ((hi₀ i (Finset.mem_univ i)).trans hside_lo)
        · simp only [b', Function.update_of_ne hj]
          exact hbi.trans (hAspect i j)
      have hAspect_hi : ∀ i j, b i - a' i ≤ M_aspect * (b j - a' j) := by
        intro i j
        have hai : b i - a' i ≤ b i - a i := by
          by_cases hi : i = i₀
          · subst hi; simp [a']; linarith
          · simp [a', hi]
        by_cases hj : j = i₀
        · subst hj
          exact hai.trans ((hi₀ i (Finset.mem_univ i)).trans hside_hi)
        · simp only [a', Function.update_of_ne hj]
          exact hai.trans (hAspect i j)
      obtain ⟨B_lo, u_lo, v_lo, hBm_lo, hBd_lo, hBu_lo, hBw_lo, hBb_lo, hBuv_lo, hBasp_lo,
        hBvol_lo, _⟩ :=
        ih k hk_lt hk_ge S_lo hSm_lo a b' hab_lo hS_lo_sub hS_lo_null hAspect_lo w_lo
          hν_S_lo.symm (fun j ↦ hw_bounds _)
      obtain ⟨B_hi, u_hi, v_hi, hBm_hi, hBd_hi, hBu_hi, hBw_hi, hBb_hi, hBuv_hi, hBasp_hi,
        hBvol_hi, hBlast_hi⟩ :=
        ih (r - k) hrk_lt hrk_ge S_hi hSm_hi a' b hab_hi hS_hi_sub hS_hi_null hAspect_hi w_hi
          hν_S_hi.symm (fun j ↦ hw_bounds _)
      let B : Fin r → Set (Fin D → ℝ) := fun j ↦
        if h : (e.symm j).val < k then B_lo ⟨(e.symm j).val, h⟩
        else B_hi ⟨(e.symm j).val - k, by omega⟩
      let u : Fin r → Fin D → ℝ := fun j ↦
        if h : (e.symm j).val < k then u_lo ⟨(e.symm j).val, h⟩
        else u_hi ⟨(e.symm j).val - k, by omega⟩
      let v : Fin r → Fin D → ℝ := fun j ↦
        if h : (e.symm j).val < k then v_lo ⟨(e.symm j).val, h⟩
        else v_hi ⟨(e.symm j).val - k, by omega⟩
      have hBlo_sub : ∀ a₁, B_lo a₁ ⊆ S_lo := fun a₁ ↦ by
        rw [← hBu_lo]
        exact subset_iUnion B_lo a₁
      have hBhi_sub : ∀ b₂, B_hi b₂ ⊆ S_hi := fun b₂ ↦ by
        rw [← hBu_hi]
        exact subset_iUnion B_hi b₂
      refine ⟨B, u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        dsimp only [B]
        split_ifs
        · exact hBm_lo _
        · exact hBm_hi _
      · intro j₁ j₂ hne
        have hne' : (e.symm j₁).val ≠ (e.symm j₂).val :=
          fun hval ↦ hne (e.symm.injective (Fin.ext hval))
        dsimp only [Function.onFun, B]
        split_ifs with h1 h2
        · exact hBd_lo fun h ↦ hne' (Fin.mk.inj h)
        · exact hdisj_lohi.mono (hBlo_sub _) (hBhi_sub _)
        · exact hdisj_lohi.symm.mono (hBhi_sub _) (hBlo_sub _)
        · exact hBd_hi fun h ↦ hne' (by
            have hv := Fin.mk.inj h
            omega)
      · ext x
        simp only [mem_iUnion]
        constructor
        · rintro ⟨j, hj⟩
          dsimp only [B] at hj
          split_ifs at hj
          · exact (hBlo_sub _ hj).1
          · exact (hBhi_sub _ hj).1
        · intro hx
          rw [← hunion_lohi] at hx
          rcases hx with hx_lo | hx_hi
          · rw [← hBu_lo, mem_iUnion] at hx_lo
            rcases hx_lo with ⟨j₁, hj₁⟩
            refine ⟨e (Fin.castAdd (r - k) j₁), ?_⟩
            dsimp only [B]
            split_ifs with hlt
            · have heq : (⟨(e.symm (e (Fin.castAdd (r - k) j₁))).val, hlt⟩ : Fin k) = j₁ := by
                ext; simp [Equiv.symm_apply_apply]
              rwa [heq]
            · exfalso; apply hlt; rw [Equiv.symm_apply_apply]; exact j₁.isLt
          · rw [← hBu_hi, mem_iUnion] at hx_hi
            rcases hx_hi with ⟨j₂, hj₂⟩
            refine ⟨e (Fin.natAdd k j₂), ?_⟩
            dsimp only [B]
            split_ifs with hge
            · exfalso; rw [Equiv.symm_apply_apply] at hge; dsimp at hge; omega
            · have heq :
                  (⟨(e.symm (e (Fin.natAdd k j₂))).val - k, by omega⟩ : Fin (r - k)) = j₂ := by
                ext; simp [Equiv.symm_apply_apply]
              rwa [heq]
      · intro j
        dsimp only [B]
        split_ifs with hj
        · rw [hBw_lo]
          dsimp only [w_lo]
          have heq : Fin.castAdd (r - k) ⟨(e.symm j).val, hj⟩ = e.symm j := Fin.ext rfl
          rw [heq, Equiv.apply_symm_apply]
        · rw [hBw_hi]
          dsimp only [w_hi]
          have heq : Fin.natAdd k ⟨(e.symm j).val - k, by omega⟩ = e.symm j := by
            ext; dsimp; omega
          rw [heq, Equiv.apply_symm_apply]
      · intro j
        dsimp only [B, u, v]
        split_ifs
        · exact hBb_lo _
        · exact hBb_hi _
      · intro j i
        dsimp only [u, v]
        split_ifs with hj
        · have h := hBuv_lo ⟨(e.symm j).val, hj⟩ i
          have hb' : b' i ≤ b i := by
            by_cases hi : i = i₀
            · subst hi; simp [b', ht_hi.le]
            · simp [b', hi]
          exact ⟨h.1, h.2.1, h.2.2.trans hb'⟩
        · have h := hBuv_hi ⟨(e.symm j).val - k, by omega⟩ i
          have ha' : a i ≤ a' i := by
            by_cases hi : i = i₀
            · subst hi; simp [a', ht_lo.le]
            · simp [a', hi]
          exact ⟨ha'.trans h.1, h.2.1, h.2.2⟩
      · intro j i i'
        dsimp only [u, v]
        split_ifs
        · exact hBasp_lo _ i i'
        · exact hBasp_hi _ i i'
      · intro j
        dsimp only [u, v]
        split_ifs
        · exact hBvol_lo _
        · exact hBvol_hi _
      · dsimp only [v]
        split_ifs with hlt
        · exfalso; dsimp [e] at hlt; omega
        · have heq : (⟨(e.symm ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).val - k, by omega⟩ :
              Fin (r - k)) = ⟨r - k - 1, Nat.sub_lt hrk_ge Nat.one_pos⟩ := by
            ext; dsimp [e]; omega
          rw [heq]
          exact hBlast_hi

/-- Balanced recursive box splitting of `coordBox a b` into `m` measurable subsets of prescribed
weights `w`, with `diam (coordBox (u j) (v j)) ≤ boxSplitConst D c_lo c_hi ρ * m ^ (-1 / D)`
and the final piece contained in a sub-box containing the top corner `b`. -/
theorem exists_boxPartition_of_weights {D : ℕ} (hD : 1 ≤ D) {c_lo c_hi ρ : ℝ}
    (hc_lo : 0 < c_lo) (hc : c_lo ≤ c_hi) {ν : Measure (Fin D → ℝ)}
    (hν : HasBoxVolumeBounds D c_lo c_hi ν)
    (a b : Fin D → ℝ) (hab : ∀ i, -1 ≤ a i ∧ a i < b i ∧ b i ≤ 1)
    (hρ : ∀ i j, b i - a i ≤ ρ * (b j - a j))
    (m : ℕ) (hm : 1 ≤ m) (w : Fin m → ℝ)
    (hw_sum : ∑ j, w j = ν.real (coordBox a b))
    (hw_bounds : ∀ j, (1 / 2 : ℝ) * (ν.real (coordBox a b) / m) ≤ w j ∧
      w j ≤ 2 * (ν.real (coordBox a b) / m)) :
    ∃ (B : Fin m → Set (Fin D → ℝ)) (u v : Fin m → Fin D → ℝ),
      (∀ j, MeasurableSet (B j)) ∧
      Pairwise (Function.onFun Disjoint B) ∧
      (⋃ j, B j) = coordBox a b ∧
      (∀ j, ν.real (B j) = w j) ∧
      (∀ j, B j ⊆ coordBox (u j) (v j)) ∧
      (∀ j i, a i ≤ u j i ∧ u j i < v j i ∧ v j i ≤ b i) ∧
      (∀ j, Metric.diam (coordBox (u j) (v j)) ≤
        boxSplitConst D c_lo c_hi ρ * (m : ℝ) ^ (-(1 / (D : ℝ)))) ∧
      v ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = b := by
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo hc
  have hvol_ab_pos : 0 < ∏ i : Fin D, (b i - a i) :=
    Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i).2.1
  have hν_ab_pos : 0 < ν.real (coordBox a b) :=
    lt_of_lt_of_le (mul_pos hc_lo hvol_ab_pos)
      (hν a b fun i ↦ ⟨(hab i).1, (hab i).2.1.le, (hab i).2.2⟩).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let avg₀ : ℝ := ν.real (coordBox a b) / m
  have havg : 0 < avg₀ := div_pos hν_ab_pos hm_pos
  let M_aspect : ℝ := max ρ (12 * c_hi / c_lo)
  have hM : 12 * c_hi / c_lo ≤ M_aspect := le_max_right _ _
  have hM_pos : 0 < M_aspect := lt_of_lt_of_le (by positivity) hM
  have hAspect : ∀ i j, b i - a i ≤ M_aspect * (b j - a j) := fun i j ↦
    (hρ i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (hab j).2.1.le))
  obtain ⟨B, u, v, hBm, hBd, hBu, hBw, hBb, hBuv, hBasp, hBvol, hBlast⟩ :=
    boxSplit_aux hD hc_lo hc hν havg hM m hm (coordBox a b) (measurableSet_coordBox a b)
      a b hab Subset.rfl (by simp) hAspect w hw_sum hw_bounds
  refine ⟨B, u, v, hBm, hBd, hBu, hBw, hBb, hBuv, ?_, hBlast⟩
  intro j
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin D ↦ v j i - u j i) Finset.univ_nonempty
  let d_j : ℝ := v j i_max - u j i_max
  have hd_j_pos : 0 < d_j := sub_pos.mpr (hBuv j i_max).2.1
  have hdiam_le : Metric.diam (coordBox (u j) (v j)) ≤ d_j :=
    diam_coordBox_le hd_j_pos.le fun i ↦ hi_max i (Finset.mem_univ i)
  have hside_ge : ∀ i : Fin D, d_j / M_aspect ≤ v j i - u j i := by
    intro i
    rw [div_le_iff₀ hM_pos, mul_comm]
    exact hBasp j i_max i
  have hprod_ge : (d_j / M_aspect) ^ D ≤ ∏ i : Fin D, (v j i - u j i) := by
    calc (d_j / M_aspect) ^ D
        = ∏ _i : Fin D, (d_j / M_aspect) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin D, (v j i - u j i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hside_ge i
  have hvol_ab_le : ∏ i : Fin D, (b i - a i) ≤ (2 : ℝ) ^ D := by
    calc ∏ i : Fin D, (b i - a i)
        ≤ ∏ _i : Fin D, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hab i).2.1.le)
            fun i _ ↦ by linarith [(hab i).1, (hab i).2.2]
      _ = (2 : ℝ) ^ D := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbox_uv_sub : ∀ i, -1 ≤ u j i ∧ u j i ≤ v j i ∧ v j i ≤ 1 := fun i ↦
    ⟨(hab i).1.trans (hBuv j i).1, (hBuv j i).2.1.le, (hBuv j i).2.2.trans (hab i).2.2⟩
  have hlo_uv := (hν (u j) (v j) hbox_uv_sub).1
  have hhi_ab := (hν a b fun i ↦ ⟨(hab i).1, (hab i).2.1.le, (hab i).2.2⟩).2
  have hvol_uv_le : ∏ i : Fin D, (v j i - u j i) ≤ (2 * c_hi / c_lo) * (2 : ℝ) ^ D / m := by
    have h1 : c_lo * (∏ i, (v j i - u j i)) ≤ 2 * (c_hi * (2 : ℝ) ^ D / m) := by
      have h2 : ν.real (coordBox a b) / m ≤ c_hi * (2 : ℝ) ^ D / m :=
        div_le_div_of_nonneg_right (hhi_ab.trans (mul_le_mul_of_nonneg_left hvol_ab_le hc_hi.le))
          hm_pos.le
      have h3 := (hBvol j).trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      exact hlo_uv.trans h3
    rw [le_div_iff₀ hm_pos]
    have h4 : (2 * c_hi / c_lo) * (2 : ℝ) ^ D * c_lo = 2 * c_hi * (2 : ℝ) ^ D := by
      field_simp [hc_lo.ne']
    have h5 : (∏ i, (v j i - u j i)) * m * c_lo ≤ (2 * c_hi / c_lo) * (2 : ℝ) ^ D * c_lo := by
      have h1m := mul_le_mul_of_nonneg_right h1 hm_pos.le
      have hrhs : 2 * (c_hi * (2 : ℝ) ^ D / m) * m = 2 * c_hi * (2 : ℝ) ^ D := by
        field_simp [hm_pos.ne']
      calc (∏ i, (v j i - u j i)) * m * c_lo
          = (c_lo * (∏ i, (v j i - u j i))) * m := by ring
        _ ≤ (2 * (c_hi * (2 : ℝ) ^ D / m)) * m := h1m
        _ = 2 * c_hi * (2 : ℝ) ^ D := hrhs
        _ = (2 * c_hi / c_lo) * (2 : ℝ) ^ D * c_lo := h4.symm
    exact le_of_mul_le_mul_right h5 hc_lo
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hrpow_le : ((d_j / M_aspect) ^ D) ^ (1 / (D : ℝ)) ≤
      ((2 * c_hi / c_lo) * (2 : ℝ) ^ D / m) ^ (1 / (D : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (hprod_ge.trans hvol_uv_le) (by positivity)
  have hlhs : ((d_j / M_aspect) ^ D) ^ (1 / (D : ℝ)) = d_j / M_aspect := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simp [hD_pos.ne']
  have hrhs : ((2 * c_hi / c_lo) * (2 : ℝ) ^ D / m) ^ (1 / (D : ℝ)) =
      (2 * c_hi / c_lo) ^ (1 / (D : ℝ)) * 2 * (m : ℝ) ^ (-(1 / (D : ℝ))) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]
    have htwo : ((2 : ℝ) ^ D) ^ (1 / (D : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      simp [hD_pos.ne']
    rw [htwo]
  rw [hlhs, hrhs, div_le_iff₀ hM_pos] at hrpow_le
  refine hdiam_le.trans (hrpow_le.trans_eq ?_)
  simp only [boxSplitConst, M_aspect]
  ring

end BoxSplitting

section UnionSlicing

private lemma cutPoint_spec {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : g 0 = 0) {y : ℝ} (hy0 : 0 ≤ y) (hyd : y ≤ g d) :
    let t := sInf {t ∈ Set.Icc (0 : ℝ) (d : ℝ) | y ≤ g t}
    t ∈ Set.Icc (0 : ℝ) (d : ℝ) ∧ g t = y := by
  let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (d : ℝ) | y ≤ g t}
  have hd_pos : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hE_ne : E.Nonempty := ⟨(d : ℝ), ⟨hd_pos, le_rfl⟩, hyd⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hE_closed : IsClosed E := isClosed_Icc.inter (isClosed_le continuous_const hg)
  have ht_mem : sInf E ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  refine ⟨ht_mem.1, le_antisymm ?_ ht_mem.2⟩
  by_contra hlt
  push Not at hlt
  have ht_pos : 0 < sInf E := by
    refine lt_of_le_of_ne ht_mem.1.1 ?_
    rintro h0
    rw [← h0, hg0] at hlt
    linarith [hy0, hlt]
  have hopen : IsOpen {t : ℝ | y < g t} := isOpen_lt continuous_const hg
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen (sInf E) hlt
  let ε : ℝ := min (sInf E) (δ / 2)
  have hε_pos : 0 < ε := lt_min ht_pos (half_pos hδ_pos)
  let t' : ℝ := sInf E - ε
  have ht'_mem_Icc : t' ∈ Set.Icc (0 : ℝ) (d : ℝ) :=
    ⟨by linarith [min_le_left (sInf E) (δ / 2)],
     by linarith [ht_mem.1.2, hε_pos]⟩
  have ht'_ball : t' ∈ Metric.ball (sInf E) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hε_le : ε ≤ δ / 2 := min_le_right _ _
    rw [abs_of_neg (by linarith)]
    linarith
  have ht'_mem : t' ∈ E := ⟨ht'_mem_Icc, (hδ_sub ht'_ball).le⟩
  have := csInf_le hE_bdd ht'_mem
  linarith

/-- Slices a finite disjoint union `S = ⋃ k, S k` of charted sets (with total `μ.real`-mass
`r / N`) into `r` pairwise disjoint measurable subsets covering `S`, each of `μ.real`-measure
`1 / N` and diameter at most `Metric.diam S`. -/
theorem sliceUnionIntoEqualParts_of_sum {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {D d r N : ℕ} (hD : 1 ≤ D)
    (hr : 1 ≤ r) (hN : 1 ≤ N) (S : Fin d → Set X)
    (hSm : ∀ k, MeasurableSet (S k)) (hSd : Pairwise (Function.onFun Disjoint S))
    (hSbdd : Bornology.IsBounded (⋃ k, S k))
    (ψ : Fin d → X → (Fin D → ℝ)) (hψm : ∀ k, Measurable (ψ k))
    (hψu : ∀ k, ∀ x ∈ S k, ψ k x ∈ unitCube D) {c_hi : ℝ} (hc_hi : 0 < c_hi)
    (hUpper : ∀ k u v, (∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) →
      ((μ.restrict (S k)).map (ψ k)).real (coordBox u v) ≤ c_hi * (∏ i, (v i - u i)))
    (hSum : ∑ k, μ.real (S k) = (r : ℝ) / (N : ℝ)) :
    ∃ A : Fin r → Set X,
      (∀ j, MeasurableSet (A j)) ∧
      (∀ j, A j ⊆ ⋃ k, S k) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (⋃ j, A j) = (⋃ k, S k) ∧
      (∀ j, μ.real (A j) = 1 / (N : ℝ)) ∧
      (∀ j, Metric.diam (A j) ≤ Metric.diam (⋃ k, S k)) := by
  let i₀ : Fin D := ⟨0, hD⟩
  let piece : Fin d → ℝ → Set X := fun k s ↦
    if (k : ℝ) < s then
      (if s < (k : ℝ) + 1 then S k ∩ (ψ k)⁻¹' {z | z i₀ ≤ 2 * (s - k) - 1} else S k)
    else ∅
  let sliceUpTo : ℝ → Set X := fun s ↦ ⋃ k : Fin d, piece k s
  have hpiece_sub : ∀ k s, piece k s ⊆ S k := by
    intro k s
    dsimp [piece]
    split_ifs <;> simp
  have hpiece_meas : ∀ k s, MeasurableSet (piece k s) := by
    intro k s
    dsimp [piece]
    split_ifs
    · exact (hSm k).inter ((measurableSet_le (measurable_pi_apply i₀) measurable_const).preimage
        (hψm k))
    · exact hSm k
    · exact MeasurableSet.empty
  have hslice_meas : ∀ s, MeasurableSet (sliceUpTo s) := fun s ↦
    MeasurableSet.iUnion fun k ↦ hpiece_meas k s
  have hslice_sub : ∀ s, sliceUpTo s ⊆ ⋃ k, S k := fun s ↦
    iUnion_mono fun k ↦ hpiece_sub k s
  have hslice_mono : Monotone sliceUpTo := by
    intro s₁ s₂ hs
    refine iUnion_mono fun k x hx ↦ ?_
    dsimp [piece] at hx ⊢
    by_cases hk1 : (k : ℝ) < s₁
    · have hk2 : (k : ℝ) < s₂ := hk1.trans_le hs
      simp only [hk1, hk2, ↓reduceIte] at hx ⊢
      by_cases h1 : s₁ < (k : ℝ) + 1
      · simp only [h1, ↓reduceIte] at hx
        by_cases h2 : s₂ < (k : ℝ) + 1
        · simp only [h2, ↓reduceIte]
          have hx2 : ψ k x i₀ ≤ 2 * (s₁ - (k : ℝ)) - 1 := hx.2
          exact ⟨hx.1, hx2.trans (by linarith)⟩
        · simp only [h2, ↓reduceIte]
          exact hx.1
      · simp only [h1, ↓reduceIte] at hx
        have h2 : ¬ (s₂ < (k : ℝ) + 1) := by linarith
        simp only [h2, ↓reduceIte]
        exact hx
    · simp only [hk1, ↓reduceIte] at hx
      exact False.elim hx
  have hslice_zero : sliceUpTo 0 = ∅ := by
    ext x
    simp [sliceUpTo, piece]
  have hslice_d : sliceUpTo (d : ℝ) = ⋃ k, S k := by
    ext x
    simp only [sliceUpTo, piece, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, hpiece_sub k d hk⟩
    · rintro ⟨k, hk⟩
      have hk1 : (k : ℝ) < (d : ℝ) := by exact_mod_cast k.isLt
      have hk2 : ¬ ((d : ℝ) < (k : ℝ) + 1) := by
        have : (k : ℕ) + 1 ≤ d := k.isLt
        have : ((k : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
        linarith
      exact ⟨k, by simpa [hk1, hk2] using hk⟩
  let ν : Fin d → Measure (Fin D → ℝ) := fun k ↦ (μ.restrict (S k)).map (ψ k)
  have hν_fin : ∀ k, ν k (unitCube D) ≠ ⊤ := fun k ↦ measure_ne_top _ _
  have hpiece_eq_cut : ∀ k s,
      μ.real (piece k s) = (ν k).real (unitCube D ∩ {z | z i₀ ≤ 2 * (s - k) - 1}) := by
    intro k s
    let t : ℝ := 2 * (s - (k : ℝ)) - 1
    let B : Set (Fin D → ℝ) := unitCube D ∩ {z | z i₀ ≤ t}
    have hBm : MeasurableSet B :=
      (measurableSet_unitCube D).inter (measurableSet_le (measurable_pi_apply i₀) measurable_const)
    have hνB : (ν k).real B = μ.real (S k ∩ (ψ k)⁻¹' {z | z i₀ ≤ t}) := by
      have hpre : (ψ k)⁻¹' B ∩ S k = S k ∩ (ψ k)⁻¹' {z | z i₀ ≤ t} := by
        ext x
        simp only [B, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨_, hx2⟩, hxS⟩; exact ⟨hxS, hx2⟩
        · rintro ⟨hxS, hx2⟩; exact ⟨⟨hψu k x hxS, hx2⟩, hxS⟩
      simp only [ν, Measure.real]
      rw [Measure.map_apply (hψm k) hBm, Measure.restrict_apply ((hψm k) hBm), hpre]
    rw [hνB]
    by_cases hlt : s < (k : ℝ)
    · have hnot : ¬ ((k : ℝ) < s) := not_lt_of_gt hlt
      have hempty : S k ∩ (ψ k)⁻¹' {z | z i₀ ≤ t} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_and, not_le]
        intro hxS
        have hmem := (mem_unitCube_iff.mp (hψu k x hxS) i₀).1
        dsimp [t]
        linarith
      rw [hempty, measureReal_empty]
      simp [piece, hnot]
    · by_cases heq : s = (k : ℝ)
      · subst heq
        have ht_eq : t = -1 := by dsimp [t]; ring
        have hsub_plane : B ⊆ unitCube D ∩ {z | z i₀ = -1} := by
          intro z ⟨hzU, hzt⟩
          dsimp at hzt
          rw [ht_eq] at hzt
          exact ⟨hzU, le_antisymm hzt (mem_unitCube_iff.mp hzU i₀).1⟩
        have hplane0 := measure_hyperplane_eq_zero_of_upper hc_hi.le (hν_fin k) (hUpper k) i₀ (-1)
        have hνB0 : (ν k).real B = 0 :=
          le_antisymm ((measureReal_mono hsub_plane (measure_ne_top _ _)).trans
            (by simp [Measure.real, hplane0])) measureReal_nonneg
        rw [← hνB, hνB0]
        simp [piece]
      · have hgt : (k : ℝ) < s := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        by_cases hhi : s < (k : ℝ) + 1
        · simp [piece, hgt, hhi, t]
        · have hge : (k : ℝ) + 1 ≤ s := le_of_not_gt hhi
          have hfull : S k ∩ (ψ k)⁻¹' {z | z i₀ ≤ t} = S k := by
            ext x
            simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_left_iff_imp]
            intro hxS
            have hmem := (mem_unitCube_iff.mp (hψu k x hxS) i₀).2
            dsimp [t]
            linarith
          rw [hfull]
          simp [piece, hgt, hhi]
  let g : ℝ → ℝ := fun s ↦ μ.real (sliceUpTo s)
  have hg_eq : ∀ s, g s = ∑ k : Fin d, (ν k).real (unitCube D ∩ {z | z i₀ ≤ 2 * (s - k) - 1}) := by
    intro s
    have hdisj : Pairwise (Function.onFun Disjoint fun k ↦ piece k s) :=
      hSd.mono fun k₁ k₂ hdisj ↦ hdisj.mono (hpiece_sub k₁ s) (hpiece_sub k₂ s)
    dsimp [g, sliceUpTo]
    rw [measureReal_iUnion_fintype hdisj (fun k ↦ hpiece_meas k s)]
    exact Finset.sum_congr rfl fun k _ ↦ hpiece_eq_cut k s
  have hg_cont : Continuous g := by
    have hfun : g = ∑ k : Fin d, fun s : ℝ ↦
        (ν k).real (unitCube D ∩ {z | z i₀ ≤ 2 * (s - k) - 1}) := by
      ext s
      rw [hg_eq s, Finset.sum_apply]
    rw [hfun]
    refine Finset.sum_induction _ (fun (h : ℝ → ℝ) ↦ Continuous h)
      (fun _ _ ha hb ↦ ha.add hb) continuous_const fun k _ ↦ ?_
    have hcut := continuous_measureReal_cut_of_upper hc_hi.le (hν_fin k) (hUpper k)
      Subset.rfl (measurableSet_unitCube D) i₀
    have haff : Continuous (fun s : ℝ ↦ 2 * (s - (k : ℝ)) - 1) := by fun_prop
    exact hcut.comp haff
  have hg0 : g 0 = 0 := by simp [g, hslice_zero]
  have hgd : g (d : ℝ) = (r : ℝ) / (N : ℝ) := by
    have hdisj : Pairwise (Function.onFun Disjoint S) := hSd
    dsimp [g]
    rw [hslice_d, measureReal_iUnion_fintype hdisj hSm, hSum]
  let cut : ℕ → ℝ := fun i ↦
    if i = r then (d : ℝ) else sInf {t ∈ Set.Icc (0 : ℝ) (d : ℝ) | (i : ℝ) / (N : ℝ) ≤ g t}
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcut_eq : ∀ i ≤ r, cut i ∈ Set.Icc (0 : ℝ) (d : ℝ) ∧ g (cut i) = (i : ℝ) / (N : ℝ) := by
    intro i hi
    by_cases hir : i = r
    · subst hir
      simp only [cut, ↓reduceIte]
      exact ⟨⟨by positivity, le_rfl⟩, hgd⟩
    · simp only [cut, hir, ↓reduceIte]
      have hyd : (i : ℝ) / (N : ℝ) ≤ g (d : ℝ) := by
        rw [hgd]
        have hiR : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi
        exact div_le_div_of_nonneg_right hiR hN_pos.le
      exact cutPoint_spec hg_cont hg0 (by positivity) hyd
  have hcut_mono : ∀ i j, i ≤ j → j ≤ r → cut i ≤ cut j := by
    intro i j hij hjr
    by_cases hjr_eq : j = r
    · subst hjr_eq
      simpa [cut] using (hcut_eq i hij).1.2
    · have hir_eq : i ≠ r := by omega
      simp only [cut, hir_eq, hjr_eq, ↓reduceIte]
      have hsub : {t ∈ Set.Icc (0 : ℝ) (d : ℝ) | (j : ℝ) / (N : ℝ) ≤ g t} ⊆
          {t ∈ Set.Icc (0 : ℝ) (d : ℝ) | (i : ℝ) / (N : ℝ) ≤ g t} := by
        intro t ⟨htI, hgt⟩
        have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        exact ⟨htI, le_trans (div_le_div_of_nonneg_right hijR hN_pos.le) hgt⟩
      have hj_ne : {t ∈ Set.Icc (0 : ℝ) (d : ℝ) | (j : ℝ) / (N : ℝ) ≤ g t}.Nonempty := by
        refine ⟨(d : ℝ), ⟨by positivity, le_rfl⟩, ?_⟩
        rw [hgd]
        have hjR : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
        exact div_le_div_of_nonneg_right hjR hN_pos.le
      have hi_bdd : BddBelow {t ∈ Set.Icc (0 : ℝ) (d : ℝ) | (i : ℝ) / (N : ℝ) ≤ g t} :=
        ⟨0, fun _ ht ↦ ht.1.1⟩
      exact csInf_le_csInf hi_bdd hj_ne hsub
  have hcut0 : cut 0 = 0 := by
    have h0_ne : r ≠ 0 := by omega
    simp only [cut, h0_ne.symm, ↓reduceIte, Nat.cast_zero, zero_div]
    have h0_mem : (0 : ℝ) ∈ {t ∈ Set.Icc (0 : ℝ) (d : ℝ) | (0 : ℝ) ≤ g t} :=
      ⟨⟨le_rfl, by positivity⟩, by rw [hg0]⟩
    have h0_ge := (hcut_eq 0 (Nat.zero_le r)).1.1
    simp only [cut, h0_ne.symm, ↓reduceIte, Nat.cast_zero, zero_div] at h0_ge
    exact le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht.1.1⟩ h0_mem) h0_ge
  let A : Fin r → Set X := fun j ↦ sliceUpTo (cut (j.val + 1)) \ sliceUpTo (cut j.val)
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hslice_meas _).diff (hslice_meas _)
  · intro j
    exact sdiff_subset.trans (hslice_sub _)
  · intro j₁ j₂ hne
    have hlt_or : j₁ < j₂ ∨ j₂ < j₁ := lt_or_gt_of_ne hne
    dsimp only [Function.onFun]
    rcases hlt_or with hlt | hgt
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.2 (hslice_mono (hcut_mono (j₁.val + 1) j₂.val hlt j₂.isLt.le) hx1.1)
    · rw [Set.disjoint_right]
      intro x hx2 hx1
      exact hx1.2 (hslice_mono (hcut_mono (j₂.val + 1) j₁.val hgt j₁.isLt.le) hx2.1)
  · apply Subset.antisymm
    · exact iUnion_subset fun j ↦ sdiff_subset.trans (hslice_sub _)
    · intro x hx
      rw [← hslice_d] at hx
      have hx_cutr : x ∈ sliceUpTo (cut r) := by simpa [cut] using hx
      have hex : ∃ m ≤ r, x ∈ sliceUpTo (cut m) := ⟨r, le_rfl, hx_cutr⟩
      classical
      let m₀ := Nat.find hex
      have hm₀_spec : m₀ ≤ r ∧ x ∈ sliceUpTo (cut m₀) := Nat.find_spec hex
      have hm₀_pos : 0 < m₀ := by
        by_contra h0
        have hm0 : m₀ = 0 := by omega
        have hmem := hm₀_spec.2
        rw [hm0, hcut0, hslice_zero] at hmem
        exact hmem
      have hm₀_pred : x ∉ sliceUpTo (cut (m₀ - 1)) := by
        intro hmem
        have hlt_find : m₀ - 1 < Nat.find hex := by dsimp only [m₀]; omega
        exact Nat.find_min hex hlt_find ⟨by omega, hmem⟩
      refine mem_iUnion.mpr ⟨⟨m₀ - 1, by omega⟩, ?_⟩
      change x ∈ sliceUpTo (cut ((m₀ - 1) + 1)) \ sliceUpTo (cut (m₀ - 1))
      rw [show (m₀ - 1) + 1 = m₀ by omega]
      exact ⟨hm₀_spec.2, hm₀_pred⟩
  · intro j
    have hsub_step : sliceUpTo (cut j.val) ⊆ sliceUpTo (cut (j.val + 1)) :=
      hslice_mono (hcut_mono j.val (j.val + 1) (Nat.le_succ _) j.isLt)
    rw [measureReal_sdiff hsub_step (hslice_meas _) (measure_ne_top _ _)]
    change g (cut (j.val + 1)) - g (cut j.val) = 1 / (N : ℝ)
    rw [(hcut_eq (j.val + 1) j.isLt).2, (hcut_eq j.val j.isLt.le).2]
    push_cast
    ring
  · intro j
    exact Metric.diam_mono (sdiff_subset.trans (hslice_sub _)) hSbdd

/-- Specialization of `sliceUnionIntoEqualParts_of_sum` when each cell `S k` has equal measure
`r / (d * N)`. -/
theorem sliceUnionIntoEqualParts {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {D d r N : ℕ} (hD : 1 ≤ D)
    (hd : 1 ≤ d) (hr : 1 ≤ r) (hN : 1 ≤ N) (S : Fin d → Set X)
    (hSm : ∀ k, MeasurableSet (S k)) (hSd : Pairwise (Function.onFun Disjoint S))
    (hSbdd : Bornology.IsBounded (⋃ k, S k))
    (ψ : Fin d → X → (Fin D → ℝ)) (hψm : ∀ k, Measurable (ψ k))
    (hψu : ∀ k, ∀ x ∈ S k, ψ k x ∈ unitCube D) {c_hi : ℝ} (hc_hi : 0 < c_hi)
    (hUpper : ∀ k u v, (∀ i, -1 ≤ u i ∧ u i ≤ v i ∧ v i ≤ 1) →
      ((μ.restrict (S k)).map (ψ k)).real (coordBox u v) ≤ c_hi * (∏ i, (v i - u i)))
    (hMass : ∀ k, μ.real (S k) = (r : ℝ) / ((d : ℝ) * (N : ℝ))) :
    ∃ A : Fin r → Set X,
      (∀ j, MeasurableSet (A j)) ∧
      (∀ j, A j ⊆ ⋃ k, S k) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (⋃ j, A j) = (⋃ k, S k) ∧
      (∀ j, μ.real (A j) = 1 / (N : ℝ)) ∧
      (∀ j, Metric.diam (A j) ≤ Metric.diam (⋃ k, S k)) := by
  refine sliceUnionIntoEqualParts_of_sum μ hD hr hN S hSm hSd hSbdd ψ hψm hψu hc_hi hUpper ?_
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  calc ∑ k : Fin d, μ.real (S k)
      = ∑ _k : Fin d, (r : ℝ) / ((d : ℝ) * (N : ℝ)) := Finset.sum_congr rfl fun k _ ↦ hMass k
    _ = (d : ℝ) * ((r : ℝ) / ((d : ℝ) * (N : ℝ))) := by simp
    _ = (r : ℝ) / (N : ℝ) := by field_simp [hd_ne]

end UnionSlicing

end MetricMeasure

end
