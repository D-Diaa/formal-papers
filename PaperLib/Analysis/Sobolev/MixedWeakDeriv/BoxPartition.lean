/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.MixedWeakDeriv.AlternatingSum
public import Mathlib.Analysis.BoxIntegral.Partition.Additive
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Box Partitions, Partition Additivity, and `L^p` Bounds for Alternating Sums

This module bridges `MixedWeakDeriv.openBoxPi`, `MixedWeakDeriv.closedBoxPi`, and
`MixedWeakDeriv.alternatingSum` with Mathlib's `BoxIntegral.Box` and `BoxIntegral.Prepartition`.
It proves that alternating sums telescope additively across hyperplane splits and arbitrary finite
partitions of a box, that `L^p` norms to the `p`-th power decompose additively across partitions,
and combines the alternating-sum integration identity
(`MixedWeakDeriv.alternatingSum_eq_integral_weakMixedDeriv`) with Hölder/Jensen bounds on a box.

## Main declarations

* `BoxIntegral.Box.isOpen_Ioo`, `MixedWeakDeriv.openBoxPi_eq_boxIoo`,
  `MixedWeakDeriv.closedBoxPi_eq_boxIcc`, `BoxIntegral.Box.alternatingSum`: bridges between
  `MixedWeakDeriv` boxes/alternating sums and `BoxIntegral.Box`.
* `MixedWeakDeriv.alternatingSumBoxMap`, `MixedWeakDeriv.alternatingSum_split`,
  `MixedWeakDeriv.alternatingSum_eq_sum_partition`: telescoping additivity of
  `MixedWeakDeriv.alternatingSum` under single hyperplane splits and arbitrary
  `BoxIntegral.Prepartition.IsPartition`.
* `MixedWeakDeriv.setLIntegral_eq_sum_partition`, `MixedWeakDeriv.setIntegral_eq_sum_partition`,
  `MixedWeakDeriv.sum_eLpNorm_rpow_partition`, `MixedWeakDeriv.sum_toReal_eLpNorm_rpow_partition`,
  `MixedWeakDeriv.sum_toReal_eLpNorm_sq_le`: partition additivity for Lebesgue integrals, Bochner
  integrals, and `L^p` norms, plus `p ≤ 2` `ℓ²` superadditivity.
* `BoxIntegral.Box.alternatingSum_eq_setIntegral`,
  `MixedWeakDeriv.enorm_alternatingSum_box_le_eLpNorm`,
  `MixedWeakDeriv.norm_alternatingSum_box_le_eLpNorm`,
  `MixedWeakDeriv.norm_alternatingSum_box_le_integral_rpow`: `L^p` and Hölder/Jensen bounds on
  alternating box sums of functions with integrable weak mixed first-order derivatives.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal BoxIntegral

private theorem isOpen_box_Ioo {ι : Type*} [Finite ι] (I : BoxIntegral.Box ι) :
    IsOpen (BoxIntegral.Box.Ioo I) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-! ### Bridges to `BoxIntegral.Box` -/

namespace BoxIntegral.Box

/-- The open interior `Box.Ioo I` of a box `I : BoxIntegral.Box ι` is open when `ι` is finite. -/
theorem isOpen_Ioo {ι : Type*} [Finite ι] (I : Box ι) : IsOpen (Box.Ioo I) :=
  isOpen_box_Ioo I

/-- Alternating sum of `f` over the corners of `I : BoxIntegral.Box (Fin s)`. -/
def alternatingSum {s : ℕ} {F : Type*} [AddCommGroup F]
    (I : Box (Fin s)) (f : (Fin s → ℝ) → F) : F :=
  MixedWeakDeriv.alternatingSum f I.lower I.upper

/-- Definitional unfolding lemma for `BoxIntegral.Box.alternatingSum`. -/
theorem alternatingSum_def {s : ℕ} {F : Type*} [AddCommGroup F]
    (I : Box (Fin s)) (f : (Fin s → ℝ) → F) :
    I.alternatingSum f = MixedWeakDeriv.alternatingSum f I.lower I.upper :=
  rfl

@[simp]
theorem alternatingSum_zero {s : ℕ} {F : Type*} [AddCommGroup F] (I : Box (Fin s)) :
    I.alternatingSum (0 : (Fin s → ℝ) → F) = 0 :=
  MixedWeakDeriv.alternatingSum_zero _ _

/-- `BoxIntegral.Box.alternatingSum` is additive in the function argument. -/
theorem alternatingSum_add {s : ℕ} {F : Type*} [AddCommGroup F]
    (I : Box (Fin s)) (f g : (Fin s → ℝ) → F) :
    I.alternatingSum (f + g) = I.alternatingSum f + I.alternatingSum g :=
  MixedWeakDeriv.alternatingSum_add f g _ _

/-- `BoxIntegral.Box.alternatingSum` commutes with subtraction. -/
theorem alternatingSum_sub {s : ℕ} {F : Type*} [AddCommGroup F]
    (I : Box (Fin s)) (f g : (Fin s → ℝ) → F) :
    I.alternatingSum (f - g) = I.alternatingSum f - I.alternatingSum g :=
  MixedWeakDeriv.alternatingSum_sub f g _ _

@[simp]
theorem alternatingSum_neg {s : ℕ} {F : Type*} [AddCommGroup F]
    (I : Box (Fin s)) (f : (Fin s → ℝ) → F) :
    I.alternatingSum (-f) = -I.alternatingSum f :=
  MixedWeakDeriv.alternatingSum_neg f _ _

/-- `BoxIntegral.Box.alternatingSum` commutes with scalar multiplication. -/
theorem alternatingSum_smul {s : ℕ} {R F : Type*} [Ring R] [AddCommGroup F] [Module R F]
    (I : Box (Fin s)) (c : R) (f : (Fin s → ℝ) → F) :
    I.alternatingSum (c • f) = c • I.alternatingSum f :=
  MixedWeakDeriv.alternatingSum_smul c f _ _

end BoxIntegral.Box

namespace MixedWeakDeriv

section Bridge

/-- `MixedWeakDeriv.openBoxPi I.lower I.upper` equals `BoxIntegral.Box.Ioo I`. -/
theorem openBoxPi_eq_boxIoo {s : ℕ} (I : BoxIntegral.Box (Fin s)) :
    openBoxPi I.lower I.upper = BoxIntegral.Box.Ioo I :=
  rfl

/-- `MixedWeakDeriv.closedBoxPi I.lower I.upper` equals `BoxIntegral.Box.Icc I`. -/
theorem closedBoxPi_eq_boxIcc {s : ℕ} (I : BoxIntegral.Box (Fin s)) :
    closedBoxPi I.lower I.upper = BoxIntegral.Box.Icc I := by
  rw [closedBoxPi_eq_Icc, BoxIntegral.Box.Icc_def]

end Bridge

/-! ### Telescoping of alternating sums over box splits and partitions -/

section AlternatingSumPartition

/-- Single hyperplane split-additivity helper for `MixedWeakDeriv.alternatingSum`. -/
theorem alternatingSum_split_aux {s : ℕ} {F : Type*} [AddCommGroup F]
    (f : (Fin s → ℝ) → F) (I : BoxIntegral.Box (Fin s)) {i : Fin s} {c : ℝ}
    (hc : c ∈ Set.Ioo (I.lower i) (I.upper i)) :
    (I.splitLower i c).elim' 0 (fun J ↦ alternatingSum f J.lower J.upper) +
        (I.splitUpper i c).elim' 0 (fun J ↦ alternatingSum f J.lower J.upper) =
      alternatingSum f I.lower I.upper := by
  classical
  let h₁ : ∀ j, I.lower j < Function.update I.upper i c j :=
    (Function.forall_update_iff I.upper fun j y ↦ I.lower j < y).2
      ⟨hc.1, fun _ _ ↦ I.lower_lt_upper _⟩
  let h₂ : ∀ j, Function.update I.lower i c j < I.upper j :=
    (Function.forall_update_iff I.lower fun j y ↦ y < I.upper j).2
      ⟨hc.2, fun _ _ ↦ I.lower_lt_upper _⟩
  let I₁ : BoxIntegral.Box (Fin s) := ⟨I.lower, Function.update I.upper i c, h₁⟩
  let I₂ : BoxIntegral.Box (Fin s) := ⟨Function.update I.lower i c, I.upper, h₂⟩
  have hsL : I.splitLower i c = ↑I₁ := BoxIntegral.Box.splitLower_def hc h₁
  have hsU : I.splitUpper i c = ↑I₂ := BoxIntegral.Box.splitUpper_def hc h₂
  rw [hsL, hsU]
  simp only [Option.elim']
  rw [alternatingSum_def, alternatingSum_def, alternatingSum_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Finset (Fin s) ↦ i ∈ u),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Finset (Fin s) ↦ i ∈ u)]
  have hL_in :
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I₁.lower I₁.upper u) =
        ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I.lower I.upper u) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hiu : i ∈ u := (Finset.mem_filter.1 hu).2
    congr 2
    ext j
    by_cases hj : j = i
    · subst hj
      simp [I₁, hiu]
    · simp [I₁, hj]
  have hU_out :
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ ¬i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I₂.lower I₂.upper u) =
        ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ ¬i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I.lower I.upper u) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hiu : i ∉ u := (Finset.mem_filter.1 hu).2
    congr 2
    ext j
    by_cases hj : j = i
    · subst hj
      simp [I₂, hiu]
    · simp [I₂, hj]
  have hcancel :
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ ¬i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I₁.lower I₁.upper u) +
        ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I₂.lower I₂.upper u) = 0 := by
    have hbij :
        ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ i ∈ u),
            ((-1 : ℤ) ^ u.card) • f (boxCorner I₂.lower I₂.upper u) =
          -∑ u ∈ Finset.univ.filter (fun u : Finset (Fin s) ↦ ¬i ∈ u),
            ((-1 : ℤ) ^ u.card) • f (boxCorner I₁.lower I₁.upper u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij' (fun u _ ↦ u.erase i) (fun v _ ↦ insert i v) ?_ ?_ ?_ ?_ ?_
      · intro u _
        simp
      · intro v _
        simp
      · intro u hu
        exact Finset.insert_erase (Finset.mem_filter.1 hu).2
      · intro v hv
        exact Finset.erase_insert (Finset.mem_filter.1 hv).2
      · intro u hu
        have hiu : i ∈ u := (Finset.mem_filter.1 hu).2
        have hcard : u.card = (u.erase i).card + 1 := (Finset.card_erase_add_one hiu).symm
        have hcorner : boxCorner I₂.lower I₂.upper u = boxCorner I₁.lower I₁.upper (u.erase i) := by
          ext j
          by_cases hj : j = i
          · subst hj
            simp [I₁, I₂, hiu]
          · simp [I₁, I₂, hj, Finset.mem_erase]
        rw [hcorner, hcard, pow_succ, mul_neg, mul_one, neg_smul]
    rw [hbij, add_neg_cancel]
  rw [hL_in, hU_out]
  calc
    (∑ u ∈ Finset.univ.filter (fun u ↦ i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I.lower I.upper u) +
        ∑ u ∈ Finset.univ.filter (fun u ↦ ¬i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I₁.lower I₁.upper u)) +
      (∑ u ∈ Finset.univ.filter (fun u ↦ i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I₂.lower I₂.upper u) +
        ∑ u ∈ Finset.univ.filter (fun u ↦ ¬i ∈ u),
          ((-1 : ℤ) ^ u.card) • f (boxCorner I.lower I.upper u))
        = (∑ u ∈ Finset.univ.filter (fun u ↦ i ∈ u),
            ((-1 : ℤ) ^ u.card) • f (boxCorner I.lower I.upper u) +
          ∑ u ∈ Finset.univ.filter (fun u ↦ ¬i ∈ u),
            ((-1 : ℤ) ^ u.card) • f (boxCorner I.lower I.upper u)) +
          (∑ u ∈ Finset.univ.filter (fun u ↦ ¬i ∈ u),
            ((-1 : ℤ) ^ u.card) • f (boxCorner I₁.lower I₁.upper u) +
          ∑ u ∈ Finset.univ.filter (fun u ↦ i ∈ u),
            ((-1 : ℤ) ^ u.card) • f (boxCorner I₂.lower I₂.upper u)) := by
      abel
    _ = ∑ u : Finset (Fin s), ((-1 : ℤ) ^ u.card) • f (boxCorner I.lower I.upper u) := by
      rw [hcancel, add_zero, Finset.sum_filter_add_sum_filter_not]

/-- The bundled box-additive map `I ↦ MixedWeakDeriv.alternatingSum f I.lower I.upper`. -/
def alternatingSumBoxMap {s : ℕ} {F : Type*} [AddCommGroup F] (f : (Fin s → ℝ) → F) :
    Fin s →ᵇᵃ F :=
  BoxIntegral.BoxAdditiveMap.ofMapSplitAdd (fun I ↦ alternatingSum f I.lower I.upper) ⊤
    fun I _ _ _ hc ↦ alternatingSum_split_aux f I hc

@[simp]
theorem alternatingSumBoxMap_apply {s : ℕ} {F : Type*} [AddCommGroup F]
    (f : (Fin s → ℝ) → F) (I : BoxIntegral.Box (Fin s)) :
    alternatingSumBoxMap f I = alternatingSum f I.lower I.upper :=
  rfl

/-- Splitting a box along any coordinate hyperplane `x i = c` preserves the sum of alternating
box differences. -/
theorem alternatingSum_split {s : ℕ} {F : Type*} [AddCommGroup F]
    (f : (Fin s → ℝ) → F) (I : BoxIntegral.Box (Fin s)) (i : Fin s) (c : ℝ) :
    alternatingSum f I.lower I.upper =
      ∑ J ∈ (BoxIntegral.Prepartition.split I i c).boxes, alternatingSum f J.lower J.upper := by
  rw [BoxIntegral.Prepartition.sum_split_boxes]
  exact ((alternatingSumBoxMap f).map_split_add (le_top) i c).symm

/-- **Telescoping of alternating box sums over an arbitrary partition.** For any partition `π` of
a box `I : BoxIntegral.Box (Fin s)`, the alternating sum of `f` over `I` equals the sum of the
alternating sums of `f` over the subboxes `J ∈ π.boxes`. -/
theorem alternatingSum_eq_sum_partition {s : ℕ} {F : Type*} [AddCommGroup F]
    (f : (Fin s → ℝ) → F) {I : BoxIntegral.Box (Fin s)}
    {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition) :
    alternatingSum f I.lower I.upper = ∑ J ∈ π.boxes, alternatingSum f J.lower J.upper :=
  ((alternatingSumBoxMap f).sum_partition_boxes le_top hπ).symm

end AlternatingSumPartition

/-! ### Partition additivity of Lebesgue integrals and `L^p` norms -/

section PartitionLpAdditivity

/-- Set Lebesgue integral over `Box.Icc I` decomposes additively over any box partition `π`. -/
theorem setLIntegral_eq_sum_partition {s : ℕ} {I : BoxIntegral.Box (Fin s)}
    {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition) (u : (Fin s → ℝ) → ℝ≥0∞) :
    ∫⁻ x in BoxIntegral.Box.Icc I, u x ∂volume =
      ∑ J ∈ π.boxes, ∫⁻ x in BoxIntegral.Box.Icc J, u x ∂volume := by
  have hI : ∫⁻ x in BoxIntegral.Box.Icc I, u x ∂volume =
      ∫⁻ x in (I : Set (Fin s → ℝ)), u x ∂volume :=
    setLIntegral_congr I.coe_ae_eq_Icc.symm
  have hJ : ∀ J ∈ π.boxes, ∫⁻ x in BoxIntegral.Box.Icc J, u x ∂volume =
      ∫⁻ x in (J : Set (Fin s → ℝ)), u x ∂volume := fun J _ ↦
    setLIntegral_congr J.coe_ae_eq_Icc.symm
  rw [hI, Finset.sum_congr rfl hJ]
  have hiU : (I : Set (Fin s → ℝ)) = ⋃ J ∈ π.boxes, (J : Set (Fin s → ℝ)) := by
    rw [← hπ.iUnion_eq, BoxIntegral.Prepartition.iUnion_def']
  rw [hiU]
  exact lintegral_biUnion_finset π.pairwiseDisjoint (fun J _ ↦ J.measurableSet_coe) u

/-- Set Bochner integral over `Box.Icc I` decomposes additively over any box partition `π`. -/
theorem setIntegral_eq_sum_partition {s : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {I : BoxIntegral.Box (Fin s)} {π : BoxIntegral.Prepartition I}
    (hπ : π.IsPartition) {u : (Fin s → ℝ) → F}
    (hu : IntegrableOn u (BoxIntegral.Box.Icc I) volume) :
    ∫ x in BoxIntegral.Box.Icc I, u x ∂volume =
      ∑ J ∈ π.boxes, ∫ x in BoxIntegral.Box.Icc J, u x ∂volume := by
  have hI : ∫ x in BoxIntegral.Box.Icc I, u x ∂volume =
      ∫ x in (I : Set (Fin s → ℝ)), u x ∂volume :=
    setIntegral_congr_set I.coe_ae_eq_Icc.symm
  have hJ : ∀ J ∈ π.boxes, ∫ x in BoxIntegral.Box.Icc J, u x ∂volume =
      ∫ x in (J : Set (Fin s → ℝ)), u x ∂volume := fun J _ ↦
    setIntegral_congr_set J.coe_ae_eq_Icc.symm
  rw [hI, Finset.sum_congr rfl hJ]
  have hiU : (I : Set (Fin s → ℝ)) = ⋃ J ∈ π.boxes, (J : Set (Fin s → ℝ)) := by
    rw [← hπ.iUnion_eq, BoxIntegral.Prepartition.iUnion_def']
  rw [hiU]
  refine integral_biUnion_finset π.boxes (fun J _ ↦ J.measurableSet_coe) π.pairwiseDisjoint
    fun J hJ ↦ ?_
  have hsub : BoxIntegral.Box.Icc J ⊆ BoxIntegral.Box.Icc I :=
    BoxIntegral.Box.le_iff_Icc.1 (π.le_of_mem hJ)
  exact (hu.mono_set hsub).congr_set_ae J.coe_ae_eq_Icc

/-- For `0 < p < ∞`, the `p`-th power of the `eLpNorm` over `Box.Icc I` is additive over any
partition `π` of `I`. -/
theorem sum_eLpNorm_rpow_partition {s : ℕ} {F : Type*} [NormedAddCommGroup F]
    {I : BoxIntegral.Box (Fin s)} {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition)
    {u : (Fin s → ℝ) → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hu : AEStronglyMeasurable u (volume.restrict (BoxIntegral.Box.Icc I))) :
    eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc I)) ^ p.toReal =
      ∑ J ∈ π.boxes, eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J)) ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have huJ : ∀ J ∈ π.boxes, AEStronglyMeasurable u (volume.restrict (BoxIntegral.Box.Icc J)) :=
    fun J hJ ↦ hu.mono_measure (Measure.restrict_mono (BoxIntegral.Box.le_iff_Icc.1
      (π.le_of_mem hJ)) le_rfl)
  have hI : eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc I)) ^ p.toReal =
      ∫⁻ x in BoxIntegral.Box.Icc I, ‖u x‖ₑ ^ p.toReal ∂volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hu, one_div,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
  have hJ : ∀ J ∈ π.boxes, eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J)) ^ p.toReal =
      ∫⁻ x in BoxIntegral.Box.Icc J, ‖u x‖ₑ ^ p.toReal ∂volume := fun J hJ ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (huJ J hJ), one_div,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
  rw [hI, Finset.sum_congr rfl hJ]
  exact setLIntegral_eq_sum_partition hπ _

/-- Real-valued version of `MixedWeakDeriv.sum_eLpNorm_rpow_partition` when
`u ∈ L^p(Box.Icc I)`. -/
theorem sum_toReal_eLpNorm_rpow_partition {s : ℕ} {F : Type*} [NormedAddCommGroup F]
    {I : BoxIntegral.Box (Fin s)} {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition)
    {u : (Fin s → ℝ) → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (hu : MemLp u p (volume.restrict (BoxIntegral.Box.Icc I))) :
    (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc I))).toReal ^ p.toReal =
      ∑ J ∈ π.boxes, (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have htop : eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc I)) ^ p.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp_pos.le hu.eLpNorm_lt_top.ne
  have htopJ : ∀ J ∈ π.boxes,
      eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J)) ^ p.toReal ≠ ∞ := by
    intro J hJ
    have huJ : MemLp u p (volume.restrict (BoxIntegral.Box.Icc J)) :=
      hu.mono_measure (Measure.restrict_mono (BoxIntegral.Box.le_iff_Icc.1
        (π.le_of_mem hJ)) le_rfl)
    exact ENNReal.rpow_ne_top_of_nonneg hp_pos.le huJ.eLpNorm_lt_top.ne
  have h := congrArg ENNReal.toReal
    (sum_eLpNorm_rpow_partition hπ hp0 hp_top hu.aestronglyMeasurable)
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_sum htopJ] at h
  simpa only [← ENNReal.toReal_rpow] using h

/-- For `0 < p ≤ 2`, the sum of squared `L^p` norms over a partition `π` of `I` is bounded by
the squared `L^p` norm on `I`. -/
theorem sum_toReal_eLpNorm_sq_le {s : ℕ} {F : Type*} [NormedAddCommGroup F]
    {I : BoxIntegral.Box (Fin s)} {π : BoxIntegral.Prepartition I} (hπ : π.IsPartition)
    {u : (Fin s → ℝ) → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp2 : p ≤ 2)
    (hu : MemLp u p (volume.restrict (BoxIntegral.Box.Icc I))) :
    ∑ J ∈ π.boxes, (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ (2 : ℝ) ≤
      (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc I))).toReal ^ (2 : ℝ) := by
  have hp_top : p ≠ ∞ := (hp2.trans_lt (by simp : (2 : ℝ≥0∞) < ∞)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp_le2 : p.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by simp) hp2
  let S : ℝ := (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc I))).toReal ^ p.toReal
  have hsum : ∑ J ∈ π.boxes,
      (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal = S :=
    (sum_toReal_eLpNorm_rpow_partition hπ hp0 hp_top hu).symm
  have hS_nonneg : 0 ≤ S := Real.rpow_nonneg ENNReal.toReal_nonneg _
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hJ0 : ∀ J ∈ π.boxes,
        (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal = 0 := by
      rw [← hS0] at hsum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun J _ ↦
        Real.rpow_nonneg ENNReal.toReal_nonneg _).1 hsum
    have hsq0 : ∑ J ∈ π.boxes,
        (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ (2 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have ha0 : (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal = 0 :=
        (Real.rpow_eq_zero ENNReal.toReal_nonneg hp_pos.ne').1 (hJ0 J hJ)
      simp [ha0]
    rw [hsq0]
    exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  · have hratio : ∀ J ∈ π.boxes,
        ((eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal / S) ^
            ((2 : ℝ) / p.toReal) ≤
          (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal / S := by
      intro J hJ
      have hterm_nonneg :
          0 ≤ (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      have hterm_le :
          (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal ≤ S := by
        rw [← hsum]
        exact Finset.single_le_sum
          (f := fun K ↦ (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc K))).toReal ^ p.toReal)
          (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hJ
      have h01_lo :
          0 ≤ (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal / S :=
        div_nonneg hterm_nonneg hSpos.le
      have h01_hi :
          (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal / S ≤ 1 :=
        (div_le_one hSpos).2 hterm_le
      have hexp : 1 ≤ (2 : ℝ) / p.toReal := (one_le_div hp_pos).2 hp_le2
      exact Real.rpow_le_self_of_le_one h01_lo h01_hi hexp
    have hsum_le :
        ∑ J ∈ π.boxes,
            ((eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal / S) ^
              ((2 : ℝ) / p.toReal) ≤ 1 := by
      calc
        ∑ J ∈ π.boxes,
            ((eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal / S) ^
              ((2 : ℝ) / p.toReal)
            ≤ ∑ J ∈ π.boxes,
              (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal / S :=
          Finset.sum_le_sum hratio
        _ = (∑ J ∈ π.boxes,
              (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal) / S :=
          (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [hsum, div_self hSpos.ne']
    have hpow_S : 0 < S ^ ((2 : ℝ) / p.toReal) := Real.rpow_pos_of_pos hSpos _
    have hmul := mul_le_mul_of_nonneg_right hsum_le hpow_S.le
    rw [one_mul, Finset.sum_mul] at hmul
    have hrewrite_J : ∀ J ∈ π.boxes,
        ((eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal / S) ^
            ((2 : ℝ) / p.toReal) * S ^ ((2 : ℝ) / p.toReal) =
          (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ (2 : ℝ) := by
      intro J _
      have hterm_nonneg :
          0 ≤ (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ p.toReal :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      rw [Real.div_rpow hterm_nonneg hSpos.le, div_mul_cancel₀ _ hpow_S.ne',
        ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hp_pos.ne']
    have hrewrite_S :
        S ^ ((2 : ℝ) / p.toReal) =
          (eLpNorm u p (volume.restrict (BoxIntegral.Box.Icc I))).toReal ^ (2 : ℝ) := by
      dsimp only [S]
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hp_pos.ne']
    rwa [Finset.sum_congr rfl hrewrite_J, hrewrite_S] at hmul

end PartitionLpAdditivity

end MixedWeakDeriv

/-! ### Box `L^p` / Hölder bounds for alternating sums -/

namespace BoxIntegral.Box

/-- Alternating-sum integration identity phrased for `BoxIntegral.Box`: if `f` is continuous on
`Box.Icc I` and has integrable weak mixed first-order derivative `g` on `Box.Ioo I`, then
`alternatingSum f I.lower I.upper = ∫ t in Box.Icc I, g t ∂volume`. -/
theorem alternatingSum_eq_setIntegral {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : Box (Fin s))
    {f g : (Fin s → ℝ) → F} (hf : ContinuousOn f (Box.Icc I))
    (hweak : MixedWeakDeriv.HasWeakMixedDerivOn volume
      ⟨Box.Ioo I, I.isOpen_Ioo⟩ f g Finset.univ)
    (hg : IntegrableOn g (Box.Ioo I) volume) :
    MixedWeakDeriv.alternatingSum f I.lower I.upper = ∫ t in Box.Icc I, g t ∂volume := by
  rw [← MixedWeakDeriv.closedBoxPi_eq_boxIcc I]
  exact MixedWeakDeriv.alternatingSum_eq_integral_weakMixedDeriv I.lower_lt_upper
    (by simpa only [MixedWeakDeriv.closedBoxPi_eq_boxIcc] using hf) hweak
    (by simpa only [MixedWeakDeriv.openBoxPi_eq_boxIoo] using hg)

end BoxIntegral.Box

namespace MixedWeakDeriv

section BoxLpBounds

/-- Extended-norm Hölder/Jensen bound for the alternating sum of `f` on `I` in terms of the `L^p`
seminorm of its weak mixed derivative `g` (`1 ≤ p ≤ ∞`). -/
theorem enorm_alternatingSum_box_le_eLpNorm {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : BoxIntegral.Box (Fin s))
    {f g : (Fin s → ℝ) → F} (hf : ContinuousOn f (BoxIntegral.Box.Icc I))
    (hweak : HasWeakMixedDerivOn volume ⟨BoxIntegral.Box.Ioo I, I.isOpen_Ioo⟩ f g Finset.univ)
    (hg : IntegrableOn g (BoxIntegral.Box.Ioo I) volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ‖alternatingSum f I.lower I.upper‖ₑ ≤
      eLpNorm g p (volume.restrict (BoxIntegral.Box.Icc I)) *
        volume (BoxIntegral.Box.Icc I) ^ (1 - 1 / p.toReal) := by
  rw [I.alternatingSum_eq_setIntegral hf hweak hg]
  have hae_cc : (BoxIntegral.Box.Ioo I : Set (Fin s → ℝ)) =ᵐ[volume] BoxIntegral.Box.Icc I := by
    rw [← openBoxPi_eq_boxIoo, ← closedBoxPi_eq_boxIcc]
    exact openBoxPi_ae_eq_closedBoxPi _ _
  have hg_cc : IntegrableOn g (BoxIntegral.Box.Icc I) volume := hg.congr_set_ae hae_cc.symm
  have h1 : ‖∫ t in BoxIntegral.Box.Icc I, g t ∂volume‖ₑ ≤
      eLpNorm g 1 (volume.restrict (BoxIntegral.Box.Icc I)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg_cc.aestronglyMeasurable]
    exact eNorm_integral_le_lintegral_eNorm _
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := g)
    (μ := volume.restrict (BoxIntegral.Box.Icc I)) hp zero_lt_one
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hholder
  exact h1.trans hholder

/-- Real-norm Hölder/Jensen bound for the alternating sum of `f` on `I` when `g ∈ L^p(Box.Icc I)`
for `1 ≤ p ≤ ∞`. -/
theorem norm_alternatingSum_box_le_eLpNorm {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : BoxIntegral.Box (Fin s))
    {f g : (Fin s → ℝ) → F} (hf : ContinuousOn f (BoxIntegral.Box.Icc I))
    (hweak : HasWeakMixedDerivOn volume ⟨BoxIntegral.Box.Ioo I, I.isOpen_Ioo⟩ f g Finset.univ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : MemLp g p (volume.restrict (BoxIntegral.Box.Icc I))) :
    ‖alternatingSum f I.lower I.upper‖ ≤
      (eLpNorm g p (volume.restrict (BoxIntegral.Box.Icc I))).toReal *
        volume.real (BoxIntegral.Box.Icc I) ^ (1 - 1 / p.toReal) := by
  have hg_int : IntegrableOn g (BoxIntegral.Box.Ioo I) volume := by
    have : Fact (volume (BoxIntegral.Box.Icc I) < ∞) :=
      ⟨BoxIntegral.Box.measure_Icc_lt_top I volume⟩
    exact IntegrableOn.mono_set (hg.integrable hp) I.Ioo_subset_Icc
  have he := enorm_alternatingSum_box_le_eLpNorm I hf hweak hg_int hp
  have hexp : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hp_ge1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top hp
      rw [sub_nonneg]
      exact div_le_self zero_le_one hp_ge1
  have hvol_ne : volume (BoxIntegral.Box.Icc I) ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (BoxIntegral.Box.measure_Icc_lt_top I volume).ne
  have hrhs_ne :
      eLpNorm g p (volume.restrict (BoxIntegral.Box.Icc I)) *
          volume (BoxIntegral.Box.Icc I) ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne hvol_ne
  have htoReal := ENNReal.toReal_mono hrhs_ne he
  rw [toReal_eNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htoReal
  simpa only [measureReal_def] using htoReal

/-- Integral-power form of `MixedWeakDeriv.norm_alternatingSum_box_le_eLpNorm` for finite real
exponents `1 ≤ p`. -/
theorem norm_alternatingSum_box_le_integral_rpow {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : BoxIntegral.Box (Fin s))
    {f g : (Fin s → ℝ) → F} (hf : ContinuousOn f (BoxIntegral.Box.Icc I))
    (hweak : HasWeakMixedDerivOn volume ⟨BoxIntegral.Box.Ioo I, I.isOpen_Ioo⟩ f g Finset.univ)
    {p : ℝ} (hp : 1 ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (BoxIntegral.Box.Icc I))) :
    ‖alternatingSum f I.lower I.upper‖ ≤
      (∫ x in BoxIntegral.Box.Icc I, ‖g x‖ ^ p ∂volume) ^ (1 / p) *
        volume.real (BoxIntegral.Box.Icc I) ^ (1 - 1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have hbound := norm_alternatingSum_box_le_eLpNorm I hf hweak hp1 hg
  have hp_nonneg : 0 ≤ p := by linarith
  have htoReal_p : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_nonneg
  have heLp :
      (eLpNorm g (ENNReal.ofReal p) (volume.restrict (BoxIntegral.Box.Icc I))).toReal =
        (∫ x in BoxIntegral.Box.Icc I, ‖g x‖ ^ p ∂volume) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      htoReal_p, ← ENNReal.toReal_rpow]
    have hlint :
        ∫⁻ x in BoxIntegral.Box.Icc I, ‖g x‖ₑ ^ p ∂volume =
          ∫⁻ x in BoxIntegral.Box.Icc I, ENNReal.ofReal (‖g x‖ ^ p) ∂volume :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_nonneg]
    rw [hlint, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((Real.continuous_rpow_const (q := p) hp_nonneg).comp_aestronglyMeasurable
        hg.aestronglyMeasurable.norm)]
  rwa [heLp, htoReal_p] at hbound

end BoxLpBounds

/-! ### Partition non-vacuity sanity check on the 2D kinked witness -/

section WitnessCheck

/-- Partition additivity sanity check on `MixedWeakDeriv.kink2D`: splitting `[0, 1]^2` along the
kink hyperplanes `x₀ = 1/4` and `x₁ = 1/4` yields four subboxes whose alternating sums add to
`1/4` and whose squared `L²` norms of `kinkMixedDeriv2D` add to `1`. -/
theorem kink2D_partition_sanity_check :
    let I : BoxIntegral.Box (Fin 2) := ⟨0, 1, fun _ ↦ zero_lt_one⟩
    let π := BoxIntegral.Prepartition.splitMany I {(0, 1 / 4), (1, 1 / 4)}
    (∑ J ∈ π.boxes, alternatingSum kink2D J.lower J.upper) = 1 / 4 ∧
      (∑ J ∈ π.boxes, (eLpNorm kinkMixedDeriv2D 2
        (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ (2 : ℝ)) = 1 := by
  intro I π
  have hπ : π.IsPartition := BoxIntegral.Prepartition.isPartition_splitMany I _
  have halt : (∑ J ∈ π.boxes, alternatingSum kink2D J.lower J.upper) = 1 / 4 := by
    rw [← alternatingSum_eq_sum_partition kink2D hπ]
    exact alternatingSum_kink2D.1
  have hmeas : AEStronglyMeasurable kinkMixedDeriv2D (volume.restrict (BoxIntegral.Box.Icc I)) := by
    have hm1D : Measurable kinkDeriv1D := by
      have heq : kinkDeriv1D = fun t ↦ if t < 1 / 4 then -1 else 1 := funext kinkDeriv1D_def
      rw [heq]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    have h2D : kinkMixedDeriv2D = fun x ↦ kinkDeriv1D (x 0) * kinkDeriv1D (x 1) :=
      funext kinkMixedDeriv2D_def
    rw [h2D]
    exact ((hm1D.comp (measurable_pi_apply 0)).mul
      (hm1D.comp (measurable_pi_apply 1))).aestronglyMeasurable
  have hmem : MemLp kinkMixedDeriv2D 2 (volume.restrict (BoxIntegral.Box.Icc I)) := by
    have : Fact (volume (BoxIntegral.Box.Icc I) < ∞) :=
      ⟨BoxIntegral.Box.measure_Icc_lt_top I volume⟩
    refine MemLp.of_bound hmeas 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [kinkMixedDeriv2D_def, kinkDeriv1D_def, kinkDeriv1D_def, Real.norm_eq_abs, abs_mul]
    split_ifs <;> norm_num
  have hl2 :
      (∑ J ∈ π.boxes, (eLpNorm kinkMixedDeriv2D 2
        (volume.restrict (BoxIntegral.Box.Icc J))).toReal ^ (2 : ℝ)) = 1 := by
    have hpart := sum_toReal_eLpNorm_rpow_partition hπ (p := (2 : ℝ≥0∞))
      (by simp) (by simp) hmem
    simp only [ENNReal.toReal_ofNat] at hpart
    rw [← hpart]
    have hnorm1 : ∀ᵐ x ∂(volume.restrict (BoxIntegral.Box.Icc I)),
        ‖kinkMixedDeriv2D x‖ₑ = 1 := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [← ofReal_norm, Real.norm_eq_abs, kinkMixedDeriv2D_def,
        kinkDeriv1D_def, kinkDeriv1D_def, abs_mul]
      split_ifs <;> norm_num
    have heLp : eLpNorm kinkMixedDeriv2D 2 (volume.restrict (BoxIntegral.Box.Icc I)) = 1 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hmeas]
      have hlint :
          ∫⁻ x in BoxIntegral.Box.Icc I, ‖kinkMixedDeriv2D x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume =
            ∫⁻ _ in BoxIntegral.Box.Icc I, (1 : ℝ≥0∞) ∂volume :=
        lintegral_congr_ae (hnorm1.mono fun x hx ↦ by simp [hx])
      rw [hlint, lintegral_const, Measure.restrict_apply_univ]
      have hvol : volume (BoxIntegral.Box.Icc I) = 1 := by
        rw [← closedBoxPi_eq_boxIcc, volume_closedBoxPi]
        simp [I]
      simp [hvol]
    rw [heLp, ENNReal.toReal_one, Real.one_rpow]
  exact ⟨halt, hl2⟩

end WitnessCheck

end MixedWeakDeriv
