/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Inversion-Weighted `L^p` Spaces and Complex Hölder Embeddings

This module equips `TauCeti.HolderSpace` with its complex normed vector space structure and
scalar-tower compatibility over `ℝ` and `ℂ`, defines the planar half-planes and inner/outer
half-disks with their Lebesgue measure and complex-inversion properties, and constructs the
inversion-weighted Lebesgue Banach space `PaperLib.VekuaCauchyTransform.InvWeightedLp p ν E`
together with the bounded complex-linear embedding from global Hölder spaces `HolderSpace α ℂ E`.

## Main declarations

* `PaperLib.HolderSpace.instSMulComplex`, `PaperLib.HolderSpace.instModuleComplex`,
  `PaperLib.HolderSpace.instNormedSpaceComplex`, `PaperLib.HolderSpace.instIsScalarTowerComplex`,
  `PaperLib.HolderSpace.smul_complex_apply`, `PaperLib.HolderSpace.toContinuousLinearMapComplex`,
  `PaperLib.HolderSpace.toContinuousLinearMapComplex_apply`,
  `PaperLib.HolderSpace.norm_toContinuousLinearMapComplex`: complex normed space structure and
  complexification of `ℝ`-continuous linear maps on `TauCeti.HolderSpace`.
* `PaperLib.VekuaCauchyTransform.unitClosedDisk`, `PaperLib.VekuaCauchyTransform.upperHalfPlane`,
  `PaperLib.VekuaCauchyTransform.lowerHalfPlane`,
  `PaperLib.VekuaCauchyTransform.upperInnerHalfDisk`,
  `PaperLib.VekuaCauchyTransform.lowerInnerHalfDisk`,
  `PaperLib.VekuaCauchyTransform.upperOuterHalfDisk`,
  `PaperLib.VekuaCauchyTransform.lowerOuterHalfDisk`: closed unit disk, open upper and lower
  half-planes, and inner and outer half-disks, with `@[simp]` membership predicates, measurability,
  boundedness, `PaperLib.VekuaCauchyTransform.volume_unitClosedDisk`,
  `PaperLib.VekuaCauchyTransform.image_inv_upperOuterHalfDisk_ae_eq`, and
  `PaperLib.VekuaCauchyTransform.image_inv_lowerOuterHalfDisk_ae_eq`.
* `PaperLib.VekuaCauchyTransform.invWeight`, `PaperLib.VekuaCauchyTransform.invWeight_def`:
  inversion-weighted pullback `k ↦ ‖k‖ ^ (-ν) • f k⁻¹`.
* `PaperLib.VekuaCauchyTransform.InvWeightedLp`: the complex Banach space of functions on `ℂ` whose
  restriction to `unitClosedDisk` and inversion-weighted pullback to `unitClosedDisk` belong to
  `L^p`, equipped with the `ℓ¹`-sum norm `‖f‖ = ‖f.inner‖ + ‖f.outer‖`
  (`PaperLib.VekuaCauchyTransform.InvWeightedLp.norm_def`),
  half-plane seminorms `PaperLib.VekuaCauchyTransform.InvWeightedLp.upperHalfNorm` and
  `PaperLib.VekuaCauchyTransform.InvWeightedLp.lowerHalfNorm`, canonical representative
  `PaperLib.VekuaCauchyTransform.InvWeightedLp.toFun`,
  and constructor `PaperLib.VekuaCauchyTransform.InvWeightedLp.ofMemLp`.
* `PaperLib.HolderSpace.toInvWeightedLpCLM`: bounded `ℂ`-linear embedding of `HolderSpace α ℂ E`
  into `InvWeightedLp p 0 E` with operator norm bound `2 * Real.pi ^ (1 / p.toReal)`
  (`PaperLib.HolderSpace.norm_toInvWeightedLpCLM_le`).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Complex normed space structure on `HolderSpace` -/

namespace PaperLib.VekuaCauchyTransform
end PaperLib.VekuaCauchyTransform

namespace PaperLib.HolderSpace

open TauCeti TauCeti.HolderSpace

section ComplexNormedSpace

variable {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]

/-- Complex scalar multiplication on bounded global `α`-Hölder functions. -/
@[expose, instance_reducible]
def instSMulComplex : SMul ℂ (HolderSpace α X Y) where
  smul c f :=
    ofBoundedContinuousFunction (c • f.toBoundedContinuousFunction) f.memHolder.smul

scoped[PaperLib.VekuaCauchyTransform] attribute [instance] PaperLib.HolderSpace.instSMulComplex

section
open scoped PaperLib.VekuaCauchyTransform

theorem toBoundedContinuousFunction_smul_complex (c : ℂ) (f : HolderSpace α X Y) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction :=
  toBoundedContinuousFunction_ofBoundedContinuousFunction (c • f.toBoundedContinuousFunction)
    f.memHolder.smul

scoped[PaperLib.VekuaCauchyTransform] attribute [simp]
  PaperLib.HolderSpace.toBoundedContinuousFunction_smul_complex

theorem smul_complex_apply (c : ℂ) (f : HolderSpace α X Y) (x : X) :
    (c • f) x = c • f x := by
  rw [← toBoundedContinuousFunction_apply (c • f) x,
    toBoundedContinuousFunction_smul_complex, _root_.smul_apply,
    toBoundedContinuousFunction_apply]

scoped[PaperLib.VekuaCauchyTransform] attribute [simp] PaperLib.HolderSpace.smul_complex_apply

/-- Complex vector space structure on bounded global `α`-Hölder functions. -/
@[expose, instance_reducible]
def instModuleComplex : Module ℂ (HolderSpace α X Y) :=
  Function.Injective.module ℂ
    ({ toFun := toBoundedContinuousFunction
       map_zero' := toBoundedContinuousFunction_zero
       map_add' := toBoundedContinuousFunction_add } : HolderSpace α X Y →+ (X →ᵇ Y))
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_smul_complex

end

scoped[PaperLib.VekuaCauchyTransform] attribute [instance] PaperLib.HolderSpace.instModuleComplex

section
open scoped PaperLib.VekuaCauchyTransform

/-- Complex normed space structure on bounded global `α`-Hölder functions. -/
@[expose, instance_reducible]
def instNormedSpaceComplex : NormedSpace ℂ (HolderSpace α X Y) :=
  { toModule := inferInstance
    norm_smul_le := fun c f ↦ by
      rw [norm_eq_holderNorm, norm_eq_holderNorm, toBoundedContinuousFunction_smul_complex]
      exact (holderNorm_smul c f.toBoundedContinuousFunction).le }

theorem const_smul_complex (c : ℂ) (d : Y) :
    const (α := α) (X := X) (c • d) = c • const d := by
  ext x
  simp only [const_apply, smul_complex_apply]

scoped[PaperLib.VekuaCauchyTransform] attribute [simp] PaperLib.HolderSpace.const_smul_complex

end

scoped[PaperLib.VekuaCauchyTransform] attribute [instance]
  PaperLib.HolderSpace.instNormedSpaceComplex

end ComplexNormedSpace

section ComplexTower

section
open scoped PaperLib.VekuaCauchyTransform

/-- Compatibility of real and complex scalar multiplication on `HolderSpace α X Y`. -/
theorem instIsScalarTowerComplex {α : ℝ≥0} {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] :
    IsScalarTower ℝ ℂ (HolderSpace α X Y) where
  smul_assoc r c f := by
    ext x
    simp only [TauCeti.HolderSpace.smul_apply, smul_complex_apply, smul_assoc]

end

scoped[PaperLib.VekuaCauchyTransform] attribute [instance]
  PaperLib.HolderSpace.instIsScalarTowerComplex

section
open scoped PaperLib.VekuaCauchyTransform

/-- Promote an `ℝ`-continuous linear map into `HolderSpace α X Y` that commutes with complex
scalar multiplication to a `ℂ`-continuous linear map. -/
def toContinuousLinearMapComplex {α : ℝ≥0} {X Y E : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (T : E →L[ℝ] HolderSpace α X Y) (hmap : ∀ c : ℂ, ∀ x, T (c • x) = c • T x) :
    E →L[ℂ] HolderSpace α X Y :=
  LinearMap.mkContinuous
    { toFun := T
      map_add' := T.map_add
      map_smul' := hmap } ‖T‖ fun x ↦ T.le_opNorm x

@[simp]
theorem toContinuousLinearMapComplex_apply {α : ℝ≥0} {X Y E : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (T : E →L[ℝ] HolderSpace α X Y) (hmap : ∀ c : ℂ, ∀ x, T (c • x) = c • T x) (x : E) :
    toContinuousLinearMapComplex T hmap x = T x := (rfl)

@[simp]
theorem norm_toContinuousLinearMapComplex {α : ℝ≥0} {X Y E : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (T : E →L[ℝ] HolderSpace α X Y) (hmap : ∀ c : ℂ, ∀ x, T (c • x) = c • T x) :
    ‖toContinuousLinearMapComplex T hmap‖ = ‖T‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    simpa only [toContinuousLinearMapComplex_apply] using
      (toContinuousLinearMapComplex T hmap).le_opNorm x

end

end ComplexTower

end PaperLib.HolderSpace

namespace PaperLib.VekuaCauchyTransform

/-! ### Planar half-planes and inner/outer half-disks -/

/-- The closed unit disk `{k : ℂ | ‖k‖ ≤ 1}` in the complex plane. -/
def unitClosedDisk : Set ℂ := Metric.closedBall 0 1

/-- The open upper half-plane `{k : ℂ | 0 < k.im}` in the complex plane. -/
def upperHalfPlane : Set ℂ := {k : ℂ | 0 < k.im}

/-- The open lower half-plane `{k : ℂ | k.im < 0}` in the complex plane. -/
def lowerHalfPlane : Set ℂ := {k : ℂ | k.im < 0}

/-- The upper inner half-disk `{k : ℂ | ‖k‖ ≤ 1 ∧ 0 < k.im}` in the complex plane. -/
def upperInnerHalfDisk : Set ℂ := {k : ℂ | ‖k‖ ≤ 1 ∧ 0 < k.im}

/-- The lower inner half-disk `{k : ℂ | ‖k‖ ≤ 1 ∧ k.im < 0}` in the complex plane. -/
def lowerInnerHalfDisk : Set ℂ := {k : ℂ | ‖k‖ ≤ 1 ∧ k.im < 0}

/-- The upper outer half-disk `{k : ℂ | 1 < ‖k‖ ∧ 0 < k.im}` in the complex plane. -/
def upperOuterHalfDisk : Set ℂ := {k : ℂ | 1 < ‖k‖ ∧ 0 < k.im}

/-- The lower outer half-disk `{k : ℂ | 1 < ‖k‖ ∧ k.im < 0}` in the complex plane. -/
def lowerOuterHalfDisk : Set ℂ := {k : ℂ | 1 < ‖k‖ ∧ k.im < 0}

@[simp]
theorem mem_unitClosedDisk {k : ℂ} : k ∈ unitClosedDisk ↔ ‖k‖ ≤ 1 :=
  mem_closedBall_zero_iff

@[simp]
theorem mem_upperHalfPlane {k : ℂ} : k ∈ upperHalfPlane ↔ 0 < k.im := Iff.rfl

@[simp]
theorem mem_lowerHalfPlane {k : ℂ} : k ∈ lowerHalfPlane ↔ k.im < 0 := Iff.rfl

@[simp]
theorem mem_upperInnerHalfDisk {k : ℂ} :
    k ∈ upperInnerHalfDisk ↔ ‖k‖ ≤ 1 ∧ 0 < k.im := Iff.rfl

@[simp]
theorem mem_lowerInnerHalfDisk {k : ℂ} :
    k ∈ lowerInnerHalfDisk ↔ ‖k‖ ≤ 1 ∧ k.im < 0 := Iff.rfl

@[simp]
theorem mem_upperOuterHalfDisk {k : ℂ} :
    k ∈ upperOuterHalfDisk ↔ 1 < ‖k‖ ∧ 0 < k.im := Iff.rfl

@[simp]
theorem mem_lowerOuterHalfDisk {k : ℂ} :
    k ∈ lowerOuterHalfDisk ↔ 1 < ‖k‖ ∧ k.im < 0 := Iff.rfl

theorem upperInnerHalfDisk_subset_unitClosedDisk : upperInnerHalfDisk ⊆ unitClosedDisk :=
  fun _ hk ↦ mem_unitClosedDisk.mpr hk.1

theorem lowerInnerHalfDisk_subset_unitClosedDisk : lowerInnerHalfDisk ⊆ unitClosedDisk :=
  fun _ hk ↦ mem_unitClosedDisk.mpr hk.1

theorem upperInnerHalfDisk_subset_upperHalfPlane : upperInnerHalfDisk ⊆ upperHalfPlane :=
  fun _ hk ↦ hk.2

theorem lowerInnerHalfDisk_subset_lowerHalfPlane : lowerInnerHalfDisk ⊆ lowerHalfPlane :=
  fun _ hk ↦ hk.2

theorem upperOuterHalfDisk_subset_upperHalfPlane : upperOuterHalfDisk ⊆ upperHalfPlane :=
  fun _ hk ↦ hk.2

theorem lowerOuterHalfDisk_subset_lowerHalfPlane : lowerOuterHalfDisk ⊆ lowerHalfPlane :=
  fun _ hk ↦ hk.2

theorem upperInnerHalfDisk_eq_inter :
    upperInnerHalfDisk = unitClosedDisk ∩ upperHalfPlane := by
  ext k
  simp

theorem lowerInnerHalfDisk_eq_inter :
    lowerInnerHalfDisk = unitClosedDisk ∩ lowerHalfPlane := by
  ext k
  simp

theorem disjoint_upperHalfPlane_lowerHalfPlane : Disjoint upperHalfPlane lowerHalfPlane :=
  Set.disjoint_left.mpr fun _ hk₁ hk₂ ↦
    lt_asymm (mem_upperHalfPlane.mp hk₁) (mem_lowerHalfPlane.mp hk₂)

theorem disjoint_upperInnerHalfDisk_lowerInnerHalfDisk :
    Disjoint upperInnerHalfDisk lowerInnerHalfDisk :=
  Set.disjoint_left.mpr fun _ hk₁ hk₂ ↦ lt_asymm hk₁.2 hk₂.2

theorem disjoint_upperOuterHalfDisk_lowerOuterHalfDisk :
    Disjoint upperOuterHalfDisk lowerOuterHalfDisk :=
  Set.disjoint_left.mpr fun _ hk₁ hk₂ ↦ lt_asymm hk₁.2 hk₂.2

theorem disjoint_unitClosedDisk_upperOuterHalfDisk :
    Disjoint unitClosedDisk upperOuterHalfDisk :=
  Set.disjoint_left.mpr fun _ hk₁ hk₂ ↦ not_lt_of_ge (mem_unitClosedDisk.mp hk₁) hk₂.1

theorem disjoint_unitClosedDisk_lowerOuterHalfDisk :
    Disjoint unitClosedDisk lowerOuterHalfDisk :=
  Set.disjoint_left.mpr fun _ hk₁ hk₂ ↦ not_lt_of_ge (mem_unitClosedDisk.mp hk₁) hk₂.1

theorem measurableSet_unitClosedDisk : MeasurableSet unitClosedDisk :=
  measurableSet_closedBall

theorem measurableSet_upperHalfPlane : MeasurableSet upperHalfPlane :=
  measurableSet_lt measurable_const Complex.continuous_im.measurable

theorem measurableSet_lowerHalfPlane : MeasurableSet lowerHalfPlane :=
  measurableSet_lt Complex.continuous_im.measurable measurable_const

theorem measurableSet_upperInnerHalfDisk : MeasurableSet upperInnerHalfDisk :=
  (measurableSet_le continuous_norm.measurable measurable_const).inter measurableSet_upperHalfPlane

theorem measurableSet_lowerInnerHalfDisk : MeasurableSet lowerInnerHalfDisk :=
  (measurableSet_le continuous_norm.measurable measurable_const).inter measurableSet_lowerHalfPlane

theorem measurableSet_upperOuterHalfDisk : MeasurableSet upperOuterHalfDisk :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter measurableSet_upperHalfPlane

theorem measurableSet_lowerOuterHalfDisk : MeasurableSet lowerOuterHalfDisk :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter measurableSet_lowerHalfPlane

theorem isBounded_unitClosedDisk : Bornology.IsBounded unitClosedDisk :=
  Metric.isBounded_closedBall

theorem isBounded_upperInnerHalfDisk : Bornology.IsBounded upperInnerHalfDisk :=
  isBounded_unitClosedDisk.subset upperInnerHalfDisk_subset_unitClosedDisk

theorem isBounded_lowerInnerHalfDisk : Bornology.IsBounded lowerInnerHalfDisk :=
  isBounded_unitClosedDisk.subset lowerInnerHalfDisk_subset_unitClosedDisk

theorem measure_unitClosedDisk_lt_top : MeasureTheory.volume unitClosedDisk < ⊤ :=
  isBounded_unitClosedDisk.measure_lt_top

/-- The Lebesgue area measure of the closed unit disk `unitClosedDisk` is `π`. -/
theorem volume_unitClosedDisk : MeasureTheory.volume unitClosedDisk = ENNReal.ofReal Real.pi := by
  rw [unitClosedDisk, Complex.volume_closedBall]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ← NNReal.coe_real_pi,
    ENNReal.ofReal_coe_nnreal]

theorem inv_mem_lowerInnerHalfDisk_of_mem_upperOuterHalfDisk {k : ℂ}
    (hk : k ∈ upperOuterHalfDisk) : k⁻¹ ∈ lowerInnerHalfDisk := by
  rcases hk with ⟨hnorm, him⟩
  have hk0 : k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hnorm)
  refine ⟨?_, ?_⟩
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ hnorm.le
  · rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos him) (Complex.normSq_pos.mpr hk0)

theorem inv_mem_upperInnerHalfDisk_of_mem_lowerOuterHalfDisk {k : ℂ}
    (hk : k ∈ lowerOuterHalfDisk) : k⁻¹ ∈ upperInnerHalfDisk := by
  rcases hk with ⟨hnorm, him⟩
  have hk0 : k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hnorm)
  refine ⟨?_, ?_⟩
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ hnorm.le
  · rw [Complex.inv_im]
    exact div_pos (neg_pos_of_neg him) (Complex.normSq_pos.mpr hk0)

/-- Complex inversion maps the upper outer half-disk onto the lower inner half-disk up to a
Lebesgue-null subset of the unit circle. -/
theorem image_inv_upperOuterHalfDisk_ae_eq :
    (Inv.inv '' upperOuterHalfDisk : Set ℂ) =ᵐ[MeasureTheory.volume] lowerInnerHalfDisk := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hempty : (Inv.inv '' upperOuterHalfDisk) \ lowerInnerHalfDisk = ∅ :=
      Set.sdiff_eq_empty.mpr fun w ⟨k, hk, hwk⟩ ↦
        hwk ▸ inv_mem_lowerInnerHalfDisk_of_mem_upperOuterHalfDisk hk
    rw [hempty, measure_empty]
  · refine measure_mono_null (fun w ⟨hw, hw_not⟩ ↦ ?_)
      (Measure.addHaar_sphere MeasureTheory.volume (0 : ℂ) 1)
    rcases hw with ⟨hnorm, him⟩
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at him
    have hnot : ¬ (1 < ‖w⁻¹‖ ∧ 0 < (w⁻¹).im) := fun h ↦
      hw_not ⟨w⁻¹, h, inv_inv w⟩
    have him_inv : 0 < (w⁻¹).im := by
      rw [Complex.inv_im]
      exact div_pos (neg_pos_of_neg him) (Complex.normSq_pos.mpr hw0)
    have hnorm_le : ‖w⁻¹‖ ≤ 1 := not_lt.mp fun h ↦ hnot ⟨h, him_inv⟩
    rw [norm_inv, inv_le_one_iff₀] at hnorm_le
    rcases hnorm_le with hle0 | hge1
    · exact absurd hle0 (not_le_of_gt (norm_pos_iff.mpr hw0))
    · simp [le_antisymm hnorm hge1]

/-- Complex inversion maps the lower outer half-disk onto the upper inner half-disk up to a
Lebesgue-null subset of the unit circle. -/
theorem image_inv_lowerOuterHalfDisk_ae_eq :
    (Inv.inv '' lowerOuterHalfDisk : Set ℂ) =ᵐ[MeasureTheory.volume] upperInnerHalfDisk := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hempty : (Inv.inv '' lowerOuterHalfDisk) \ upperInnerHalfDisk = ∅ :=
      Set.sdiff_eq_empty.mpr fun w ⟨k, hk, hwk⟩ ↦
        hwk ▸ inv_mem_upperInnerHalfDisk_of_mem_lowerOuterHalfDisk hk
    rw [hempty, measure_empty]
  · refine measure_mono_null (fun w ⟨hw, hw_not⟩ ↦ ?_)
      (Measure.addHaar_sphere MeasureTheory.volume (0 : ℂ) 1)
    rcases hw with ⟨hnorm, him⟩
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at him
    have hnot : ¬ (1 < ‖w⁻¹‖ ∧ (w⁻¹).im < 0) := fun h ↦
      hw_not ⟨w⁻¹, h, inv_inv w⟩
    have him_inv : (w⁻¹).im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos him) (Complex.normSq_pos.mpr hw0)
    have hnorm_le : ‖w⁻¹‖ ≤ 1 := not_lt.mp fun h ↦ hnot ⟨h, him_inv⟩
    rw [norm_inv, inv_le_one_iff₀] at hnorm_le
    rcases hnorm_le with hle0 | hge1
    · exact absurd hle0 (not_le_of_gt (norm_pos_iff.mpr hw0))
    · simp [le_antisymm hnorm hge1]

/-! ### Inversion weight and `InvWeightedLp` Banach space -/

/-- Inversion-weighted pullback `k ↦ ‖k‖ ^ (-ν) • f k⁻¹` of a function on `ℂ`. -/
def invWeight {E : Type*} [SMul ℂ E] (ν : ℝ) (f : ℂ → E) (k : ℂ) : E :=
  ((‖k‖ ^ (-ν) : ℝ) : ℂ) • f k⁻¹

/-- Defining formula for `invWeight`. -/
theorem invWeight_def {E : Type*} [SMul ℂ E] (ν : ℝ) (f : ℂ → E) (k : ℂ) :
    invWeight ν f k = ((‖k‖ ^ (-ν) : ℝ) : ℂ) • f k⁻¹ := (rfl)

theorem invWeight_eq_real_smul {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E]
    [IsScalarTower ℝ ℂ E] (ν : ℝ) (f : ℂ → E) (k : ℂ) :
    invWeight ν f k = (‖k‖ ^ (-ν)) • f k⁻¹ := by
  rw [invWeight_def, ← algebraMap_smul ℂ (‖k‖ ^ (-ν)) (f k⁻¹)]
  rfl

@[simp]
theorem invWeight_zero {E : Type*} [AddCommMonoid E] [Module ℂ E] (ν : ℝ) (k : ℂ) :
    invWeight ν (0 : ℂ → E) k = 0 := by
  simp [invWeight_def]

@[simp]
theorem invWeight_add {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (ν : ℝ) (f g : ℂ → E) (k : ℂ) :
    invWeight ν (f + g) k = invWeight ν f k + invWeight ν g k := by
  simp [invWeight_def, smul_add]

@[simp]
theorem invWeight_neg {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ν : ℝ) (f : ℂ → E) (k : ℂ) :
    invWeight ν (-f) k = -invWeight ν f k := by
  simp [invWeight_def, smul_neg]

@[simp]
theorem invWeight_sub {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ν : ℝ) (f g : ℂ → E) (k : ℂ) :
    invWeight ν (f - g) k = invWeight ν f k - invWeight ν g k := by
  simp [invWeight_def, smul_sub]

@[simp]
theorem invWeight_smul {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ν : ℝ) (c : ℂ) (f : ℂ → E) (k : ℂ) :
    invWeight ν (c • f) k = c • invWeight ν f k := by
  rw [invWeight_def, invWeight_def, Pi.smul_apply, smul_comm]

@[simp]
theorem invWeight_zero_exponent {E : Type*} [MulAction ℂ E] (f : ℂ → E) (k : ℂ) :
    invWeight 0 f k = f k⁻¹ := by
  rw [invWeight_def, neg_zero, Real.rpow_zero, Complex.ofReal_one, one_smul]

theorem invWeight_invWeight_of_ne_zero {E : Type*} [MulAction ℂ E]
    (ν : ℝ) (f : ℂ → E) {k : ℂ} (hk : k ≠ 0) :
    invWeight ν (invWeight ν f) k = f k := by
  have hnorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hpow : ‖k‖ ^ (-ν) * ‖k⁻¹‖ ^ (-ν) = 1 := by
    rw [norm_inv, Real.inv_rpow hnorm.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hnorm (-ν)).ne']
  rw [invWeight_def, invWeight_def, inv_inv, smul_smul, ← Complex.ofReal_mul, hpow,
    Complex.ofReal_one, one_smul]

/-- The inversion-weighted Lebesgue space `L^{p,ν}(ℂ; E)` consisting of pairs `(f.inner, f.outer)`
representing `f|_{unitClosedDisk}` and `(invWeight ν f)|_{unitClosedDisk}` in `L^p(unitClosedDisk)`,
equipped with the `ℓ¹`-direct-sum norm `‖f‖ = ‖f.inner‖ + ‖f.outer‖`. -/
structure InvWeightedLp (p : ℝ≥0∞) (ν : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)] where
  /-- The underlying `ℓ¹`-product of inner and inversion-weighted outer `L^p` components on the
  closed unit disk. -/
  toPair : WithLp 1
    (MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk) ×
      MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk))

namespace InvWeightedLp

section Instances

variable {p : ℝ≥0∞} {ν : ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)]

/-- The inner component `f|_{unitClosedDisk}` in `L^p(unitClosedDisk; E)`. -/
def inner (f : InvWeightedLp p ν E) :
    MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk) :=
  f.toPair.fst

/-- The inversion-weighted outer component `(invWeight ν f)|_{unitClosedDisk}` in
`L^p(unitClosedDisk; E)`. -/
def outer (f : InvWeightedLp p ν E) :
    MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk) :=
  f.toPair.snd

@[simp]
theorem inner_mk (x) : (⟨x⟩ : InvWeightedLp p ν E).inner = x.fst := (rfl)

@[simp]
theorem outer_mk (x) : (⟨x⟩ : InvWeightedLp p ν E).outer = x.snd := (rfl)

/-- Two elements of `InvWeightedLp p ν E` are equal if and only if their inner and outer
components agree in `L^p(unitClosedDisk; E)`. -/
@[ext]
theorem ext {f g : InvWeightedLp p ν E}
    (hinner : f.inner = g.inner) (houter : f.outer = g.outer) : f = g := by
  cases f with
  | mk fp =>
    cases g with
    | mk gp =>
      congr 1
      exact (WithLp.equiv 1 _).injective (Prod.ext hinner houter)

theorem toPair_injective :
    Function.Injective (toPair : InvWeightedLp p ν E →
      WithLp 1 (MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk) ×
        MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk))) :=
  fun _ _ h ↦ ext (congrArg WithLp.fst h) (congrArg WithLp.snd h)

instance : Zero (InvWeightedLp p ν E) := ⟨⟨0⟩⟩

instance : Add (InvWeightedLp p ν E) := ⟨fun f g ↦ ⟨f.toPair + g.toPair⟩⟩

instance : Neg (InvWeightedLp p ν E) := ⟨fun f ↦ ⟨-f.toPair⟩⟩

instance : Sub (InvWeightedLp p ν E) := ⟨fun f g ↦ ⟨f.toPair - g.toPair⟩⟩

instance : SMul ℕ (InvWeightedLp p ν E) := ⟨fun n f ↦ ⟨n • f.toPair⟩⟩

instance : SMul ℤ (InvWeightedLp p ν E) := ⟨fun n f ↦ ⟨n • f.toPair⟩⟩

instance : SMul ℂ (InvWeightedLp p ν E) := ⟨fun c f ↦ ⟨c • f.toPair⟩⟩

@[simp]
theorem toPair_zero : (0 : InvWeightedLp p ν E).toPair = 0 := (rfl)

@[simp]
theorem toPair_add (f g : InvWeightedLp p ν E) :
    (f + g).toPair = f.toPair + g.toPair := (rfl)

@[simp]
theorem toPair_neg (f : InvWeightedLp p ν E) : (-f).toPair = -f.toPair := (rfl)

@[simp]
theorem toPair_sub (f g : InvWeightedLp p ν E) :
    (f - g).toPair = f.toPair - g.toPair := (rfl)

@[simp]
theorem toPair_smul (c : ℂ) (f : InvWeightedLp p ν E) :
    (c • f).toPair = c • f.toPair := (rfl)

@[simp]
theorem toPair_nsmul (n : ℕ) (f : InvWeightedLp p ν E) :
    (n • f).toPair = n • f.toPair := (rfl)

@[simp]
theorem toPair_zsmul (n : ℤ) (f : InvWeightedLp p ν E) :
    (n • f).toPair = n • f.toPair := (rfl)

@[simp]
theorem inner_zero : (0 : InvWeightedLp p ν E).inner = 0 := (rfl)

@[simp]
theorem outer_zero : (0 : InvWeightedLp p ν E).outer = 0 := (rfl)

@[simp]
theorem inner_add (f g : InvWeightedLp p ν E) : (f + g).inner = f.inner + g.inner := (rfl)

@[simp]
theorem outer_add (f g : InvWeightedLp p ν E) : (f + g).outer = f.outer + g.outer := (rfl)

@[simp]
theorem inner_neg (f : InvWeightedLp p ν E) : (-f).inner = -f.inner := (rfl)

@[simp]
theorem outer_neg (f : InvWeightedLp p ν E) : (-f).outer = -f.outer := (rfl)

@[simp]
theorem inner_sub (f g : InvWeightedLp p ν E) : (f - g).inner = f.inner - g.inner := (rfl)

@[simp]
theorem outer_sub (f g : InvWeightedLp p ν E) : (f - g).outer = f.outer - g.outer := (rfl)

@[simp]
theorem inner_smul (c : ℂ) (f : InvWeightedLp p ν E) : (c • f).inner = c • f.inner := (rfl)

@[simp]
theorem outer_smul (c : ℂ) (f : InvWeightedLp p ν E) : (c • f).outer = c • f.outer := (rfl)

instance instAddCommGroup : AddCommGroup (InvWeightedLp p ν E) :=
  Function.Injective.addCommGroup toPair toPair_injective toPair_zero toPair_add
    toPair_neg toPair_sub (fun f n ↦ toPair_nsmul n f) (fun f n ↦ toPair_zsmul n f)

instance instModuleComplex : Module ℂ (InvWeightedLp p ν E) :=
  Function.Injective.module ℂ
    ({ toFun := toPair
       map_zero' := toPair_zero
       map_add' := toPair_add } : InvWeightedLp p ν E →+ _)
    toPair_injective toPair_smul

instance instNorm : Norm (InvWeightedLp p ν E) := ⟨fun f ↦ ‖f.toPair‖⟩

instance instNormedAddCommGroup : NormedAddCommGroup (InvWeightedLp p ν E) :=
  let core : NormedSpace.Core ℂ (InvWeightedLp p ν E) :=
    { norm_nonneg := fun f ↦ norm_nonneg f.toPair
      norm_smul := fun c f ↦ norm_smul c f.toPair
      norm_triangle := fun f g ↦ norm_add_le f.toPair g.toPair
      norm_eq_zero_iff := fun f ↦ by
        rw [show ‖f‖ = ‖f.toPair‖ from rfl, norm_eq_zero]
        exact ⟨fun h ↦ toPair_injective h, fun h ↦ by simp [h]⟩ }
  NormedAddCommGroup.ofCore core

instance instNormedSpaceComplex : NormedSpace ℂ (InvWeightedLp p ν E) :=
  { toModule := inferInstance
    norm_smul_le := fun c f ↦ norm_smul_le c f.toPair }

private def toPairIsometryEquiv :
    InvWeightedLp p ν E ≃ᵢ WithLp 1
      (MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk) ×
        MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk)) where
  toFun := toPair
  invFun := mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  isometry_toFun f g := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← toPair_sub]
    rfl

instance instCompleteSpace : CompleteSpace (InvWeightedLp p ν E) :=
  toPairIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- The norm on `InvWeightedLp p ν E` is the sum of the `L^p` norms of its inner and outer
components on `unitClosedDisk`. -/
theorem norm_def (f : InvWeightedLp p ν E) : ‖f‖ = ‖f.inner‖ + ‖f.outer‖ :=
  WithLp.prod_norm_eq_of_L1 f.toPair

theorem norm_inner_le (f : InvWeightedLp p ν E) : ‖f.inner‖ ≤ ‖f‖ :=
  WithLp.norm_fst_le _ f.toPair

theorem norm_outer_le (f : InvWeightedLp p ν E) : ‖f.outer‖ ≤ ‖f‖ :=
  WithLp.norm_snd_le _ f.toPair

/-! ### Half-plane norms, canonical representative, and `ofMemLp` -/

/-- The upper half-plane `L^p` norm of `f : InvWeightedLp p ν E`, summing the `L^p` norm of
`f.inner` on `upperInnerHalfDisk` and `f.outer` on `lowerInnerHalfDisk`. -/
def upperHalfNorm (f : InvWeightedLp p ν E) : ℝ :=
  (MeasureTheory.eLpNorm (f.inner : ℂ → E) p
    (MeasureTheory.volume.restrict upperInnerHalfDisk)).toReal +
  (MeasureTheory.eLpNorm (f.outer : ℂ → E) p
    (MeasureTheory.volume.restrict lowerInnerHalfDisk)).toReal

/-- The lower half-plane `L^p` norm of `f : InvWeightedLp p ν E`, summing the `L^p` norm of
`f.inner` on `lowerInnerHalfDisk` and `f.outer` on `upperInnerHalfDisk`. -/
def lowerHalfNorm (f : InvWeightedLp p ν E) : ℝ :=
  (MeasureTheory.eLpNorm (f.inner : ℂ → E) p
    (MeasureTheory.volume.restrict lowerInnerHalfDisk)).toReal +
  (MeasureTheory.eLpNorm (f.outer : ℂ → E) p
    (MeasureTheory.volume.restrict upperInnerHalfDisk)).toReal

theorem upperHalfNorm_def (f : InvWeightedLp p ν E) :
    f.upperHalfNorm =
      (MeasureTheory.eLpNorm (f.inner : ℂ → E) p
        (MeasureTheory.volume.restrict upperInnerHalfDisk)).toReal +
      (MeasureTheory.eLpNorm (f.outer : ℂ → E) p
        (MeasureTheory.volume.restrict lowerInnerHalfDisk)).toReal := (rfl)

theorem lowerHalfNorm_def (f : InvWeightedLp p ν E) :
    f.lowerHalfNorm =
      (MeasureTheory.eLpNorm (f.inner : ℂ → E) p
        (MeasureTheory.volume.restrict lowerInnerHalfDisk)).toReal +
      (MeasureTheory.eLpNorm (f.outer : ℂ → E) p
        (MeasureTheory.volume.restrict upperInnerHalfDisk)).toReal := (rfl)

theorem upperHalfNorm_nonneg (f : InvWeightedLp p ν E) : 0 ≤ f.upperHalfNorm :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem lowerHalfNorm_nonneg (f : InvWeightedLp p ν E) : 0 ≤ f.lowerHalfNorm :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

omit [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)] in
private theorem eLpNorm_restrict_toReal_le_norm
    (u : MeasureTheory.Lp E p (MeasureTheory.volume.restrict unitClosedDisk))
    {s : Set ℂ} (hs : s ⊆ unitClosedDisk) :
    (MeasureTheory.eLpNorm (u : ℂ → E) p (MeasureTheory.volume.restrict s)).toReal ≤ ‖u‖ := by
  rw [MeasureTheory.Lp.norm_def]
  refine ENNReal.toReal_mono (MeasureTheory.Lp.eLpNorm_ne_top u) ?_
  exact MeasureTheory.eLpNorm_mono_measure (u : ℂ → E) (Measure.restrict_mono hs le_rfl)

/-- The upper half-plane `L^p` norm is bounded by the full `InvWeightedLp` norm. -/
theorem upperHalfNorm_le_norm (f : InvWeightedLp p ν E) : f.upperHalfNorm ≤ ‖f‖ := by
  rw [upperHalfNorm_def, norm_def]
  exact add_le_add
    (eLpNorm_restrict_toReal_le_norm f.inner upperInnerHalfDisk_subset_unitClosedDisk)
    (eLpNorm_restrict_toReal_le_norm f.outer lowerInnerHalfDisk_subset_unitClosedDisk)

/-- The lower half-plane `L^p` norm is bounded by the full `InvWeightedLp` norm. -/
theorem lowerHalfNorm_le_norm (f : InvWeightedLp p ν E) : f.lowerHalfNorm ≤ ‖f‖ := by
  rw [lowerHalfNorm_def, norm_def]
  exact add_le_add
    (eLpNorm_restrict_toReal_le_norm f.inner lowerInnerHalfDisk_subset_unitClosedDisk)
    (eLpNorm_restrict_toReal_le_norm f.outer upperInnerHalfDisk_subset_unitClosedDisk)

/-- Canonical planar function representative of `f : InvWeightedLp p ν E`, agreeing with `f.inner`
on `unitClosedDisk` and `k ↦ ‖k‖ ^ (-ν) • f.outer k⁻¹` outside `unitClosedDisk`. -/
def toFun (f : InvWeightedLp p ν E) : ℂ → E := by
  classical
  exact unitClosedDisk.piecewise f.inner (fun k ↦ ((‖k‖ ^ (-ν) : ℝ) : ℂ) • f.outer k⁻¹)

@[simp]
theorem toFun_apply_of_mem (f : InvWeightedLp p ν E) {k : ℂ} (hk : k ∈ unitClosedDisk) :
    f.toFun k = f.inner k := by
  classical
  exact Set.piecewise_eq_of_mem unitClosedDisk f.inner _ hk

@[simp]
theorem toFun_apply_of_notMem (f : InvWeightedLp p ν E) {k : ℂ} (hk : k ∉ unitClosedDisk) :
    f.toFun k = ((‖k‖ ^ (-ν) : ℝ) : ℂ) • f.outer k⁻¹ := by
  classical
  exact Set.piecewise_eq_of_notMem unitClosedDisk f.inner _ hk

theorem toFun_def (f : InvWeightedLp p ν E) [∀ k : ℂ, Decidable (k ∈ unitClosedDisk)] :
    f.toFun = unitClosedDisk.piecewise f.inner
      (fun k ↦ ((‖k‖ ^ (-ν) : ℝ) : ℂ) • f.outer k⁻¹) := by
  ext k
  by_cases hk : k ∈ unitClosedDisk
  · rw [f.toFun_apply_of_mem hk, Set.piecewise_eq_of_mem unitClosedDisk f.inner _ hk]
  · rw [f.toFun_apply_of_notMem hk, Set.piecewise_eq_of_notMem unitClosedDisk f.inner _ hk]

/-- On `unitClosedDisk`, `f.toFun` agrees almost everywhere with `f.inner`. -/
theorem toFun_ae_eq_inner (f : InvWeightedLp p ν E) :
    f.toFun =ᵐ[MeasureTheory.volume.restrict unitClosedDisk] f.inner := by
  filter_upwards [ae_restrict_mem measurableSet_unitClosedDisk] with k hk
  exact f.toFun_apply_of_mem hk

/-- On `unitClosedDisk`, the inversion-weighted pullback `invWeight ν f.toFun` agrees almost
everywhere with `f.outer`. -/
theorem invWeight_toFun_ae_eq_outer (f : InvWeightedLp p ν E) :
    invWeight ν f.toFun =ᵐ[MeasureTheory.volume.restrict unitClosedDisk] f.outer := by
  have hnull : MeasureTheory.volume (({0} : Set ℂ) ∪ Metric.sphere (0 : ℂ) 1) = 0 :=
    measure_union_null (measure_singleton 0)
      (Measure.addHaar_sphere MeasureTheory.volume (0 : ℂ) 1)
  have hae : ∀ᵐ k ∂MeasureTheory.volume, k ∉ ({0} : Set ℂ) ∪ Metric.sphere (0 : ℂ) 1 :=
    measure_mono_null (fun _ hk ↦ not_not.mp hk) hnull
  filter_upwards [ae_restrict_mem measurableSet_unitClosedDisk, ae_restrict_of_ae hae]
    with k hk hnot
  have hk0 : k ≠ 0 := fun h ↦ hnot (Or.inl h)
  have hnorm_ne : ‖k‖ ≠ 1 := fun h ↦ hnot (Or.inr (by simp [h]))
  have hnorm_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hnorm_lt : ‖k‖ < 1 := lt_of_le_of_ne (mem_unitClosedDisk.mp hk) hnorm_ne
  have hinv_not : k⁻¹ ∉ unitClosedDisk := by
    rw [mem_unitClosedDisk, norm_inv, not_le]
    exact one_lt_inv₀ hnorm_pos |>.mpr hnorm_lt
  rw [invWeight_def, f.toFun_apply_of_notMem hinv_not, inv_inv, smul_smul, ← Complex.ofReal_mul]
  have hpow : ‖k‖ ^ (-ν) * ‖k⁻¹‖ ^ (-ν) = 1 := by
    rw [norm_inv, Real.inv_rpow hnorm_pos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hnorm_pos (-ν)).ne']
  rw [hpow, Complex.ofReal_one, one_smul]

/-- Construct an element of `InvWeightedLp p ν E` from a function `g : ℂ → E` whose restriction
and inversion-weighted pullback belong to `L^p(unitClosedDisk; E)`. -/
def ofMemLp (g : ℂ → E)
    (hg₁ : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict unitClosedDisk))
    (hg₂ : MeasureTheory.MemLp (invWeight ν g) p
      (MeasureTheory.volume.restrict unitClosedDisk)) :
    InvWeightedLp p ν E :=
  ⟨WithLp.toLp 1 (hg₁.toLp g, hg₂.toLp (invWeight ν g))⟩

@[simp]
theorem inner_ofMemLp (g : ℂ → E)
    (hg₁ : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict unitClosedDisk))
    (hg₂ : MeasureTheory.MemLp (invWeight ν g) p
      (MeasureTheory.volume.restrict unitClosedDisk)) :
    (ofMemLp g hg₁ hg₂).inner = hg₁.toLp g := (rfl)

@[simp]
theorem outer_ofMemLp (g : ℂ → E)
    (hg₁ : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict unitClosedDisk))
    (hg₂ : MeasureTheory.MemLp (invWeight ν g) p
      (MeasureTheory.volume.restrict unitClosedDisk)) :
    (ofMemLp g hg₁ hg₂).outer = hg₂.toLp (invWeight ν g) := (rfl)

theorem inner_ofMemLp_ae_eq (g : ℂ → E)
    (hg₁ : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict unitClosedDisk))
    (hg₂ : MeasureTheory.MemLp (invWeight ν g) p
      (MeasureTheory.volume.restrict unitClosedDisk)) :
    ((ofMemLp g hg₁ hg₂).inner : ℂ → E) =ᵐ[MeasureTheory.volume.restrict unitClosedDisk] g :=
  hg₁.coeFn_toLp

theorem outer_ofMemLp_ae_eq (g : ℂ → E)
    (hg₁ : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict unitClosedDisk))
    (hg₂ : MeasureTheory.MemLp (invWeight ν g) p
      (MeasureTheory.volume.restrict unitClosedDisk)) :
    ((ofMemLp g hg₁ hg₂).outer : ℂ → E) =ᵐ[MeasureTheory.volume.restrict unitClosedDisk]
      invWeight ν g :=
  hg₂.coeFn_toLp

theorem norm_ofMemLp (g : ℂ → E)
    (hg₁ : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict unitClosedDisk))
    (hg₂ : MeasureTheory.MemLp (invWeight ν g) p
      (MeasureTheory.volume.restrict unitClosedDisk)) :
    ‖ofMemLp g hg₁ hg₂‖ =
      (MeasureTheory.eLpNorm g p (MeasureTheory.volume.restrict unitClosedDisk)).toReal +
      (MeasureTheory.eLpNorm (invWeight ν g) p
        (MeasureTheory.volume.restrict unitClosedDisk)).toReal := by
  rw [norm_def, inner_ofMemLp, outer_ofMemLp, MeasureTheory.Lp.norm_toLp,
    MeasureTheory.Lp.norm_toLp]

end Instances

end InvWeightedLp

/-! ### Bounded embedding of `HolderSpace α ℂ E` into `InvWeightedLp p 0 E` -/

end PaperLib.VekuaCauchyTransform

namespace PaperLib.HolderSpace

open TauCeti TauCeti.HolderSpace
open PaperLib.VekuaCauchyTransform
open scoped PaperLib.VekuaCauchyTransform

section WeightedEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

private theorem isFiniteMeasure_unitClosedDisk :
    IsFiniteMeasure (MeasureTheory.volume.restrict unitClosedDisk) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using measure_unitClosedDisk_lt_top⟩

omit [NormedSpace ℂ E] in
private theorem memLp_unitClosedDisk_of_holder (α : ℝ≥0) (p : ℝ≥0∞) (f : HolderSpace α ℂ E) :
    MeasureTheory.MemLp (f : ℂ → E) p (MeasureTheory.volume.restrict unitClosedDisk) := by
  have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict unitClosedDisk) :=
    isFiniteMeasure_unitClosedDisk
  exact MeasureTheory.MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (.of_forall f.norm_apply_le)

private theorem memLp_invWeight_zero_of_holder (α : ℝ≥0) (p : ℝ≥0∞) (f : HolderSpace α ℂ E) :
    MeasureTheory.MemLp (invWeight 0 (f : ℂ → E)) p
      (MeasureTheory.volume.restrict unitClosedDisk) := by
  have hfin : IsFiniteMeasure (MeasureTheory.volume.restrict unitClosedDisk) :=
    isFiniteMeasure_unitClosedDisk
  have hsm : StronglyMeasurable (invWeight 0 (f : ℂ → E)) := by
    have heq : invWeight 0 (f : ℂ → E) = fun k : ℂ ↦ f k⁻¹ :=
      funext (invWeight_zero_exponent (f : ℂ → E))
    rw [heq]
    exact f.continuous.stronglyMeasurable.comp_measurable measurable_id.inv
  refine MeasureTheory.MemLp.of_bound hsm.aestronglyMeasurable ‖f‖ (.of_forall fun k ↦ ?_)
  rw [invWeight_zero_exponent]
  exact f.norm_apply_le k⁻¹

omit [NormedSpace ℝ E] [NormedSpace ℂ E] in
private theorem eLpNorm_toReal_le_of_bound {g : ℂ → E} (p : ℝ≥0∞)
    (hg : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict unitClosedDisk))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k : ℂ, ‖g k‖ ≤ C) :
    (MeasureTheory.eLpNorm g p (MeasureTheory.volume.restrict unitClosedDisk)).toReal ≤
      Real.pi ^ (1 / p.toReal) * C := by
  have hbound := MeasureTheory.eLpNorm_le_of_ae_bound (p := p) hg (.of_forall hC)
  rw [Measure.restrict_apply_univ, volume_unitClosedDisk] at hbound
  have hfin : ENNReal.ofReal Real.pi ^ p.toReal⁻¹ * ENNReal.ofReal C ≠ ⊤ := by
    finiteness
  have hreal := ENNReal.toReal_mono hfin hbound
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_ofReal hC0] at hreal
  rw [one_div]
  exact hreal

/-- Bounded complex-linear embedding of global `α`-Hölder functions `HolderSpace α ℂ E` into the
inversion-weighted space `InvWeightedLp p 0 E`. -/
def toInvWeightedLpCLM [CompleteSpace E]
    (α : ℝ≥0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (_hp : p ≠ ⊤) :
    HolderSpace α ℂ E →L[ℂ] InvWeightedLp p 0 E :=
  LinearMap.mkContinuous
    { toFun f := InvWeightedLp.ofMemLp (f : ℂ → E)
        (memLp_unitClosedDisk_of_holder α p f)
        (memLp_invWeight_zero_of_holder α p f)
      map_add' f₁ f₂ := by
        ext1
        · refine MeasureTheory.Lp.ext ?_
          filter_upwards [(memLp_unitClosedDisk_of_holder α p (f₁ + f₂)).coeFn_toLp,
            (memLp_unitClosedDisk_of_holder α p f₁).coeFn_toLp,
            (memLp_unitClosedDisk_of_holder α p f₂).coeFn_toLp,
            MeasureTheory.Lp.coeFn_add
              ((memLp_unitClosedDisk_of_holder α p f₁).toLp (f₁ : ℂ → E))
              ((memLp_unitClosedDisk_of_holder α p f₂).toLp (f₂ : ℂ → E))]
            with k hk₁₂ hk₁ hk₂ hadd
          simp only [InvWeightedLp.inner_ofMemLp, InvWeightedLp.inner_add] at *
          rw [hk₁₂, hadd, Pi.add_apply, hk₁, hk₂, TauCeti.HolderSpace.add_apply]
        · refine MeasureTheory.Lp.ext ?_
          filter_upwards [(memLp_invWeight_zero_of_holder α p (f₁ + f₂)).coeFn_toLp,
            (memLp_invWeight_zero_of_holder α p f₁).coeFn_toLp,
            (memLp_invWeight_zero_of_holder α p f₂).coeFn_toLp,
            MeasureTheory.Lp.coeFn_add
              ((memLp_invWeight_zero_of_holder α p f₁).toLp (invWeight 0 (f₁ : ℂ → E)))
              ((memLp_invWeight_zero_of_holder α p f₂).toLp (invWeight 0 (f₂ : ℂ → E)))]
            with k hk₁₂ hk₁ hk₂ hadd
          simp only [InvWeightedLp.outer_ofMemLp, InvWeightedLp.outer_add] at *
          rw [hk₁₂, hadd, Pi.add_apply, hk₁, hk₂, invWeight_zero_exponent,
            invWeight_zero_exponent, invWeight_zero_exponent, TauCeti.HolderSpace.add_apply]
      map_smul' c f := by
        ext1
        · refine MeasureTheory.Lp.ext ?_
          filter_upwards [(memLp_unitClosedDisk_of_holder α p (c • f)).coeFn_toLp,
            (memLp_unitClosedDisk_of_holder α p f).coeFn_toLp,
            MeasureTheory.Lp.coeFn_smul c
              ((memLp_unitClosedDisk_of_holder α p f).toLp (f : ℂ → E))]
            with k hcf hf hsmul
          simp only [InvWeightedLp.inner_ofMemLp, InvWeightedLp.inner_smul,
            RingHom.id_apply] at *
          rw [hcf, hsmul, Pi.smul_apply, hf, smul_complex_apply]
        · refine MeasureTheory.Lp.ext ?_
          filter_upwards [(memLp_invWeight_zero_of_holder α p (c • f)).coeFn_toLp,
            (memLp_invWeight_zero_of_holder α p f).coeFn_toLp,
            MeasureTheory.Lp.coeFn_smul c
              ((memLp_invWeight_zero_of_holder α p f).toLp (invWeight 0 (f : ℂ → E)))]
            with k hcf hf hsmul
          simp only [InvWeightedLp.outer_ofMemLp, InvWeightedLp.outer_smul,
            RingHom.id_apply] at *
          rw [hcf, hsmul, Pi.smul_apply, hf, invWeight_zero_exponent,
            invWeight_zero_exponent, smul_complex_apply] }
    (2 * Real.pi ^ (1 / p.toReal))
    fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, InvWeightedLp.norm_ofMemLp]
      have h₁ : (MeasureTheory.eLpNorm (f : ℂ → E) p
          (MeasureTheory.volume.restrict unitClosedDisk)).toReal ≤
          Real.pi ^ (1 / p.toReal) * ‖f‖ :=
        eLpNorm_toReal_le_of_bound p f.continuous.aestronglyMeasurable
          (norm_nonneg f) f.norm_apply_le
      have h₂ : (MeasureTheory.eLpNorm (invWeight 0 (f : ℂ → E)) p
          (MeasureTheory.volume.restrict unitClosedDisk)).toReal ≤
          Real.pi ^ (1 / p.toReal) * ‖f‖ := by
        refine eLpNorm_toReal_le_of_bound p
          (memLp_invWeight_zero_of_holder α p f).aestronglyMeasurable (norm_nonneg f)
          fun k ↦ ?_
        rw [invWeight_zero_exponent]
        exact f.norm_apply_le k⁻¹
      calc
        _ ≤ Real.pi ^ (1 / p.toReal) * ‖f‖ + Real.pi ^ (1 / p.toReal) * ‖f‖ :=
          add_le_add h₁ h₂
        _ = 2 * Real.pi ^ (1 / p.toReal) * ‖f‖ := by ring

/-- The inner component of `toInvWeightedLpCLM α p hp f` agrees almost everywhere on
`unitClosedDisk` with `f`. -/
@[simp]
theorem toInvWeightedLpCLM_inner_ae_eq [CompleteSpace E]
    (α : ℝ≥0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : HolderSpace α ℂ E) :
    ((toInvWeightedLpCLM (E := E) α p hp f).inner : ℂ → E) =ᵐ[
      MeasureTheory.volume.restrict unitClosedDisk] f :=
  (memLp_unitClosedDisk_of_holder α p f).coeFn_toLp

/-- The outer component of `toInvWeightedLpCLM α p hp f` agrees almost everywhere on
`unitClosedDisk` with `k ↦ f k⁻¹`. -/
theorem toInvWeightedLpCLM_outer_ae_eq [CompleteSpace E]
    (α : ℝ≥0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : HolderSpace α ℂ E) :
    ((toInvWeightedLpCLM (E := E) α p hp f).outer : ℂ → E) =ᵐ[
      MeasureTheory.volume.restrict unitClosedDisk] fun k : ℂ ↦ f k⁻¹ := by
  filter_upwards [(memLp_invWeight_zero_of_holder α p f).coeFn_toLp] with k hk
  simpa only [toInvWeightedLpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, InvWeightedLp.outer_ofMemLp, invWeight_zero_exponent] using hk

/-- Operator norm bound for the embedding of `HolderSpace α ℂ E` into `InvWeightedLp p 0 E`. -/
theorem norm_toInvWeightedLpCLM_le [CompleteSpace E]
    (α : ℝ≥0) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ‖PaperLib.HolderSpace.toInvWeightedLpCLM (E := E) α p hp‖ ≤ 2 * Real.pi ^ (1 / p.toReal) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end WeightedEmbedding

end PaperLib.HolderSpace
