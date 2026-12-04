/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.VekuaCauchyTransform.WeightedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.Complex.VekuaCauchyTransform.SingularKernel

/-!
# Half-Plane Oscillatory Cauchy-Green Operators and Trace Functionals

This module develops the half-plane Cauchy-Green integral operator
`PaperLib.VekuaCauchyTransform.halfPlaneCauchy upper e B ψ W k =`
`  π⁻¹ • ∫ z in halfPlane upper, (k - z)⁻¹ • (e z • B (ψ z) (W z))`
and its companion half-plane trace functional
`PaperLib.VekuaCauchyTransform.halfPlaneTrace upper e B ψ W =`
`  -(π⁻¹ : ℂ) • ∫ z in halfPlane upper, e z • B (ψ z) (W z)`
on inversion-weighted Lebesgue spaces `PaperLib.VekuaCauchyTransform.InvWeightedLp`.

## Main declarations

* `PaperLib.VekuaCauchyTransform.halfPlane`,
  `PaperLib.VekuaCauchyTransform.innerHalfDisk`,
  `PaperLib.VekuaCauchyTransform.outerHalfDisk`: Boolean-indexed upper/lower half-planes and
  inner/outer half-disks, with inversion pullbacks
  `PaperLib.VekuaCauchyTransform.integrableOn_outerHalfDisk_iff`
  and `PaperLib.VekuaCauchyTransform.integral_outerHalfDisk_eq`.
* `PaperLib.VekuaCauchyTransform.InvWeightedLp.halfPlaneNorm`,
  `PaperLib.VekuaCauchyTransform.InvWeightedLp.lowerWeight`,
  `PaperLib.VekuaCauchyTransform.InvWeightedLp.mulSpectral`: half-plane seminorms,
  weight-monotonicity embedding, and multiplication by the spectral variable `k ↦ k • f k`.
* `PaperLib.VekuaCauchyTransform.halfPlaneCauchy`,
  `PaperLib.VekuaCauchyTransform.halfPlaneTrace`,
  `PaperLib.VekuaCauchyTransform.halfPlaneCauchy_id_mul`: half-plane Cauchy-Green integral,
  trace functional, and the spectral-multiplication identity
  `(z • W) T_H(k) = k • (W T_H)(k) + ⟨W⟩_H`.
-/

public section

noncomputable section

namespace PaperLib.VekuaCauchyTransform

open TauCeti

open _root_.Complex MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal Real

/-! ### Boolean-indexed half-planes, inner/outer half-disks, and inversion -/

/-- Upper (`upper = true`) or lower (`upper = false`) open complex half-plane. -/
def halfPlane (upper : Bool) : Set ℂ :=
  if upper then upperHalfPlane else lowerHalfPlane

/-- Inner half-disk `unitClosedDisk ∩ halfPlane upper`. -/
def innerHalfDisk (upper : Bool) : Set ℂ :=
  if upper then upperInnerHalfDisk else lowerInnerHalfDisk

/-- Outer half-disk `{k : 1 < ‖k‖} ∩ halfPlane upper`. -/
def outerHalfDisk (upper : Bool) : Set ℂ :=
  if upper then upperOuterHalfDisk else lowerOuterHalfDisk

@[simp]
theorem halfPlane_true : halfPlane true = upperHalfPlane := (rfl)

@[simp]
theorem halfPlane_false : halfPlane false = lowerHalfPlane := (rfl)

@[simp]
theorem innerHalfDisk_true : innerHalfDisk true = upperInnerHalfDisk := (rfl)

@[simp]
theorem innerHalfDisk_false : innerHalfDisk false = lowerInnerHalfDisk := (rfl)

@[simp]
theorem outerHalfDisk_true : outerHalfDisk true = upperOuterHalfDisk := (rfl)

@[simp]
theorem outerHalfDisk_false : outerHalfDisk false = lowerOuterHalfDisk := (rfl)

theorem measurableSet_halfPlane (upper : Bool) : MeasurableSet (halfPlane upper) := by
  cases upper <;> simp [measurableSet_upperHalfPlane, measurableSet_lowerHalfPlane]

theorem measurableSet_innerHalfDisk (upper : Bool) : MeasurableSet (innerHalfDisk upper) := by
  cases upper <;> simp [measurableSet_upperInnerHalfDisk, measurableSet_lowerInnerHalfDisk]

theorem measurableSet_outerHalfDisk (upper : Bool) : MeasurableSet (outerHalfDisk upper) := by
  cases upper <;> simp [measurableSet_upperOuterHalfDisk, measurableSet_lowerOuterHalfDisk]

theorem isBounded_innerHalfDisk (upper : Bool) : Bornology.IsBounded (innerHalfDisk upper) := by
  cases upper <;> simp [isBounded_upperInnerHalfDisk, isBounded_lowerInnerHalfDisk]

theorem innerHalfDisk_subset_unitClosedDisk (upper : Bool) :
    innerHalfDisk upper ⊆ unitClosedDisk := by
  cases upper <;>
    simp [upperInnerHalfDisk_subset_unitClosedDisk, lowerInnerHalfDisk_subset_unitClosedDisk]

theorem innerHalfDisk_subset_halfPlane (upper : Bool) :
    innerHalfDisk upper ⊆ halfPlane upper := by
  cases upper <;>
    simp [upperInnerHalfDisk_subset_upperHalfPlane, lowerInnerHalfDisk_subset_lowerHalfPlane]

theorem outerHalfDisk_subset_halfPlane (upper : Bool) :
    outerHalfDisk upper ⊆ halfPlane upper := by
  cases upper <;>
    simp [upperOuterHalfDisk_subset_upperHalfPlane, lowerOuterHalfDisk_subset_lowerHalfPlane]

theorem outerHalfDisk_subset_compl_zero (upper : Bool) :
    outerHalfDisk upper ⊆ {(0 : ℂ)}ᶜ := fun z hz h0 ↦ by
  rw [mem_singleton_iff] at h0
  subst h0
  cases upper <;> simp at hz

theorem disjoint_innerHalfDisk_outerHalfDisk (upper : Bool) :
    Disjoint (innerHalfDisk upper) (outerHalfDisk upper) :=
  Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    cases upper
    · exact not_lt_of_ge (mem_lowerInnerHalfDisk.mp hz₁).1 (mem_lowerOuterHalfDisk.mp hz₂).1
    · exact not_lt_of_ge (mem_upperInnerHalfDisk.mp hz₁).1 (mem_upperOuterHalfDisk.mp hz₂).1

theorem innerHalfDisk_union_outerHalfDisk_ae_eq (upper : Bool) :
    (innerHalfDisk upper ∪ outerHalfDisk upper : Set ℂ) =ᵐ[volume] halfPlane upper := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hempty : (innerHalfDisk upper ∪ outerHalfDisk upper) \ halfPlane upper = ∅ :=
      Set.sdiff_eq_empty.mpr fun z hz ↦
        hz.elim (fun h ↦ innerHalfDisk_subset_halfPlane upper h)
          (fun h ↦ outerHalfDisk_subset_halfPlane upper h)
    rw [hempty, measure_empty]
  · refine measure_mono_null (fun z ⟨hzH, hz_not⟩ ↦ ?_) (Measure.addHaar_sphere volume (0 : ℂ) 1)
    rw [mem_sphere_zero_iff_norm]
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · exfalso
      apply hz_not
      left
      cases upper
      · exact mem_lowerInnerHalfDisk.mpr ⟨hlt.le, mem_lowerHalfPlane.mp hzH⟩
      · exact mem_upperInnerHalfDisk.mpr ⟨hlt.le, mem_upperHalfPlane.mp hzH⟩
    · exact heq
    · exfalso
      apply hz_not
      right
      cases upper
      · exact mem_lowerOuterHalfDisk.mpr ⟨hgt, mem_lowerHalfPlane.mp hzH⟩
      · exact mem_upperOuterHalfDisk.mpr ⟨hgt, mem_upperHalfPlane.mp hzH⟩

theorem image_inv_outerHalfDisk_ae_eq (upper : Bool) :
    (Inv.inv '' outerHalfDisk upper : Set ℂ) =ᵐ[volume] innerHalfDisk (!upper) := by
  cases upper
  · simpa using image_inv_lowerOuterHalfDisk_ae_eq
  · simpa using image_inv_upperOuterHalfDisk_ae_eq

theorem im_pos_of_mem_halfPlane_true {z : ℂ} (hz : z ∈ halfPlane true) : 0 < z.im :=
  mem_upperHalfPlane.mp hz

theorem im_neg_of_mem_halfPlane_false {z : ℂ} (hz : z ∈ halfPlane false) : z.im < 0 :=
  mem_lowerHalfPlane.mp hz

theorem im_inv_ge_neg_im_of_mem_lowerInnerHalfDisk {w : ℂ} (hw : w ∈ lowerInnerHalfDisk) :
    -w.im ≤ (w⁻¹).im := by
  rcases mem_lowerInnerHalfDisk.mp hw with ⟨hnorm, him⟩
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at him
  rw [Complex.inv_im]
  have hsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have hsq_le : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  exact (le_div_iff₀ hsq_pos).mpr (mul_le_of_le_one_right (neg_pos.mpr him).le hsq_le)

theorem neg_im_inv_ge_im_of_mem_upperInnerHalfDisk {w : ℂ} (hw : w ∈ upperInnerHalfDisk) :
    w.im ≤ -(w⁻¹).im := by
  rcases mem_upperInnerHalfDisk.mp hw with ⟨hnorm, him⟩
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at him
  rw [Complex.inv_im, neg_div, neg_neg]
  have hsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
  have hsq_le : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  exact (le_div_iff₀ hsq_pos).mpr (mul_le_of_le_one_right him.le hsq_le)

/-- Half-plane `L^{p,ν}` seminorm `‖f‖_{L^{p,ν}(H)} = ‖f‖_{L^p(innerHalfDisk upper)} +
‖f_{(ν)}‖_{L^p(innerHalfDisk (!upper))}`. -/
def InvWeightedLp.halfPlaneNorm {p : ℝ≥0∞} {ν : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)]
    (upper : Bool) (f : InvWeightedLp p ν E) : ℝ :=
  if upper then f.upperHalfNorm else f.lowerHalfNorm

@[simp]
theorem InvWeightedLp.halfPlaneNorm_true {p : ℝ≥0∞} {ν : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)]
    (f : InvWeightedLp p ν E) :
    f.halfPlaneNorm true = f.upperHalfNorm := (rfl)

@[simp]
theorem InvWeightedLp.halfPlaneNorm_false {p : ℝ≥0∞} {ν : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)]
    (f : InvWeightedLp p ν E) :
    f.halfPlaneNorm false = f.lowerHalfNorm := (rfl)

theorem InvWeightedLp.halfPlaneNorm_eq {p : ℝ≥0∞} {ν : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)]
    (upper : Bool) (f : InvWeightedLp p ν E) :
    f.halfPlaneNorm upper =
      (eLpNorm (f.inner : ℂ → E) p (volume.restrict (innerHalfDisk upper))).toReal +
      (eLpNorm (f.outer : ℂ → E) p (volume.restrict (innerHalfDisk (!upper)))).toReal := by
  cases upper <;>
    simp [InvWeightedLp.halfPlaneNorm, InvWeightedLp.upperHalfNorm_def,
      InvWeightedLp.lowerHalfNorm_def]

theorem InvWeightedLp.halfPlaneNorm_nonneg {p : ℝ≥0∞} {ν : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)]
    (upper : Bool) (f : InvWeightedLp p ν E) :
    0 ≤ f.halfPlaneNorm upper := by
  cases upper
  · exact f.lowerHalfNorm_nonneg
  · exact f.upperHalfNorm_nonneg

theorem InvWeightedLp.halfPlaneNorm_le_norm {p : ℝ≥0∞} {ν : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Fact (1 ≤ p)]
    (upper : Bool) (f : InvWeightedLp p ν E) :
    f.halfPlaneNorm upper ≤ ‖f‖ := by
  cases upper
  · exact f.lowerHalfNorm_le_norm
  · exact f.upperHalfNorm_le_norm

/-! ### Weight-lowering and spectral-multiplication embeddings on `InvWeightedLp` -/

section Embeddings

variable {q : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [Fact (1 ≤ q)]

private theorem memLp_invWeight_of_le {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂) (f : InvWeightedLp q ν₂ E) :
    MemLp (invWeight ν₁ f.toFun) q (volume.restrict unitClosedDisk) := by
  have houter : MemLp (f.outer : ℂ → E) q (volume.restrict unitClosedDisk) := Lp.memLp f.outer
  have hsm : AEStronglyMeasurable (invWeight ν₂ f.toFun) (volume.restrict unitClosedDisk) :=
    houter.aestronglyMeasurable.congr f.invWeight_toFun_ae_eq_outer.symm
  have hpow : Measurable (fun k : ℂ ↦ ((‖k‖ ^ (ν₂ - ν₁) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const _)
  have hae0 : ∀ᵐ k ∂(volume : Measure ℂ), k ≠ 0 := by
    rw [ae_iff]
    push Not
    exact measure_singleton 0
  have heq : invWeight ν₁ f.toFun =ᵐ[volume.restrict unitClosedDisk]
      fun k ↦ ((‖k‖ ^ (ν₂ - ν₁) : ℝ) : ℂ) • invWeight ν₂ f.toFun k := by
    filter_upwards [ae_restrict_of_ae hae0] with k hk0
    have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
    have hexp : -ν₁ = (ν₂ - ν₁) + -ν₂ := by ring
    rw [invWeight_def, invWeight_def, smul_smul, ← Complex.ofReal_mul, hexp, Real.rpow_add hk_pos]
  have haesm : AEStronglyMeasurable (invWeight ν₁ f.toFun) (volume.restrict unitClosedDisk) :=
    (hpow.aestronglyMeasurable.smul hsm).congr heq.symm
  refine houter.mono haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_unitClosedDisk, f.invWeight_toFun_ae_eq_outer,
    ae_restrict_of_ae hae0] with k hk hfae hk0
  rw [← hfae, invWeight_def, invWeight_def, norm_smul, norm_smul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _)]
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hk_le : ‖k‖ ≤ 1 := mem_unitClosedDisk.mp hk
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hk_pos hk_le (neg_le_neg hν)) (norm_nonneg _)

/-- Lower the inversion decay exponent from `ν₂` to `ν₁ ≤ ν₂` on `InvWeightedLp`. -/
def InvWeightedLp.lowerWeight {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂) (f : InvWeightedLp q ν₂ E) :
    InvWeightedLp q ν₁ E :=
  InvWeightedLp.ofMemLp f.toFun
    (by
      rw [memLp_iff, eLpNorm_congr_ae f.toFun_ae_eq_inner]
      exact Lp.eLpNorm_lt_top f.inner)
    (memLp_invWeight_of_le hν f)

private theorem volume_image_inv_diff_zero {N : Set ℂ} (hNm : MeasurableSet N)
    (hN0 : volume N = 0) :
    volume (Inv.inv '' (N \ {(0 : ℂ)})) = 0 := by
  rw [← setLIntegral_one, PaperLib.Complex.lintegral_image_inv_eq
    (hNm.diff (measurableSet_singleton (0 : ℂ))) (fun _ h ↦ h.2) (fun _ ↦ 1)]
  have hrestrict0 : (volume.restrict (N \ {(0 : ℂ)})) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_mono_null Set.sdiff_subset hN0)
  simp [hrestrict0]

theorem InvWeightedLp.toFun_ae_eq_of_ae_eq {ν : ℝ}
    (h : InvWeightedLp q ν E) (g : ℂ → E)
    (hin : h.toFun =ᵐ[volume.restrict unitClosedDisk] g)
    (hout : invWeight ν h.toFun =ᵐ[volume.restrict unitClosedDisk] invWeight ν g) :
    h.toFun =ᵐ[volume] g := by
  rw [EventuallyEq, ae_iff]
  have hsplit : {k : ℂ | h.toFun k ≠ g k} ⊆
      ({k ∈ unitClosedDisk | h.toFun k ≠ g k}) ∪ ({0} : Set ℂ) ∪
      (Inv.inv '' {w ∈ unitClosedDisk | invWeight ν h.toFun w ≠ invWeight ν g w}) := fun k hk ↦ by
    by_cases hk1 : k ∈ unitClosedDisk
    · exact Or.inl (Or.inl ⟨hk1, hk⟩)
    · have hk0 : k ≠ 0 := fun h0 ↦ hk1 (by simp [h0])
      have hk_inv1 : k⁻¹ ∈ unitClosedDisk := by
        rw [mem_unitClosedDisk, not_le] at hk1
        rw [mem_unitClosedDisk, norm_inv]
        exact inv_le_one_of_one_le₀ hk1.le
      refine Or.inr ⟨k⁻¹, ⟨hk_inv1, fun hinv ↦ hk ?_⟩, inv_inv k⟩
      have h1 := congrArg (fun x ↦ ((‖k‖ ^ (-ν) : ℝ) : ℂ) • x) hinv
      simp only [invWeight_def, norm_inv, inv_inv, smul_smul, ← Complex.ofReal_mul] at h1
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
      have hpow : ‖k‖ ^ (-ν) * (‖k‖⁻¹) ^ (-ν) = 1 := by
        rw [Real.inv_rpow hk_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hk_pos (-ν)).ne']
      simpa only [hpow, Complex.ofReal_one, one_smul] using h1
  have hnull_in : volume ({k ∈ unitClosedDisk | h.toFun k ≠ g k}) = 0 := by
    have heq : {k ∈ unitClosedDisk | h.toFun k ≠ g k} =
        {k | h.toFun k ≠ g k} ∩ unitClosedDisk := by
      ext k
      simp [and_comm]
    rw [heq, ← Measure.restrict_apply' measurableSet_unitClosedDisk, ← ae_iff]
    exact hin
  have hnull_out : volume ({w | invWeight ν h.toFun w ≠ invWeight ν g w} ∩ unitClosedDisk) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_unitClosedDisk, ← ae_iff]
    exact hout
  obtain ⟨N, hsubN, hNm, hN0⟩ := exists_measurable_superset_of_null hnull_out
  have himg0 : volume (Inv.inv '' (N \ {(0 : ℂ)})) = 0 := volume_image_inv_diff_zero hNm hN0
  refine measure_mono_null hsplit (measure_union_null
    (measure_union_null hnull_in (measure_singleton (0 : ℂ)))
    (measure_mono_null (fun k hk ↦ ?_) (measure_union_null (measure_singleton (0 : ℂ)) himg0)))
  rcases hk with ⟨w, ⟨hw1, hw2⟩, rfl⟩
  by_cases hw0 : w = 0
  · exact Or.inl (by simp [hw0])
  · exact Or.inr ⟨w, ⟨hsubN ⟨hw2, hw1⟩, hw0⟩, rfl⟩

theorem InvWeightedLp.lowerWeight_toFun_ae_eq {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂)
    (f : InvWeightedLp q ν₂ E) :
    (f.lowerWeight hν).toFun =ᵐ[volume] f.toFun :=
  InvWeightedLp.toFun_ae_eq_of_ae_eq (f.lowerWeight hν) f.toFun
    ((f.lowerWeight hν).toFun_ae_eq_inner.trans (inner_ofMemLp_ae_eq _ _ _))
    ((f.lowerWeight hν).invWeight_toFun_ae_eq_outer.trans (outer_ofMemLp_ae_eq _ _ _))

theorem InvWeightedLp.halfPlaneNorm_lowerWeight_le {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂)
    (upper : Bool) (f : InvWeightedLp q ν₂ E) :
    (f.lowerWeight hν).halfPlaneNorm upper ≤ f.halfPlaneNorm upper := by
  rw [InvWeightedLp.halfPlaneNorm_eq, InvWeightedLp.halfPlaneNorm_eq]
  refine add_le_add ?_ ?_
  · have hae : ((f.lowerWeight hν).inner : ℂ → E) =ᵐ[volume.restrict (innerHalfDisk upper)]
        (f.inner : ℂ → E) :=
      ae_restrict_of_ae_restrict_of_subset (innerHalfDisk_subset_unitClosedDisk upper)
        ((f.lowerWeight hν).toFun_ae_eq_inner.symm.trans
          ((f.lowerWeight_toFun_ae_eq hν).restrict.trans f.toFun_ae_eq_inner))
    rw [eLpNorm_congr_ae hae]
  · have houter_eq :
        ((f.lowerWeight hν).outer : ℂ → E) =ᵐ[volume.restrict unitClosedDisk]
          invWeight ν₁ f.toFun :=
      outer_ofMemLp_ae_eq f.toFun _ (memLp_invWeight_of_le hν f)
    have h1 : ((f.lowerWeight hν).outer : ℂ → E) =ᵐ[volume.restrict (unitClosedDisk \ {(0 : ℂ)})]
        fun k ↦ ((‖k‖ ^ (ν₂ - ν₁) : ℝ) : ℂ) • (f.outer : ℂ → E) k := by
      have hae0 : ∀ᵐ k ∂(volume : Measure ℂ), k ≠ 0 := by
        rw [ae_iff]
        push Not
        exact measure_singleton 0
      filter_upwards [ae_restrict_of_ae hae0,
        ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset houter_eq,
        ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset f.invWeight_toFun_ae_eq_outer]
        with k hk0 hL hR
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
      have hexp : -ν₁ = (ν₂ - ν₁) + -ν₂ := by ring
      rw [hL, ← hR, invWeight_def, invWeight_def, smul_smul, ← Complex.ofReal_mul,
        hexp, Real.rpow_add hk_pos]
    have hsub : innerHalfDisk (!upper) ⊆ unitClosedDisk \ {(0 : ℂ)} := fun k hk ↦ by
      refine ⟨innerHalfDisk_subset_unitClosedDisk (!upper) hk, fun h0 ↦ ?_⟩
      rw [mem_singleton_iff] at h0
      subst h0
      cases upper <;> simp at hk
    have h2 : ∀ᵐ k ∂(volume.restrict (innerHalfDisk (!upper))),
        ‖((f.lowerWeight hν).outer : ℂ → E) k‖ ≤ ‖(f.outer : ℂ → E) k‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_innerHalfDisk (!upper)),
        ae_restrict_of_ae_restrict_of_subset hsub h1] with k hk hkeq
      rw [hkeq, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.rpow_le_one (norm_nonneg k) (mem_unitClosedDisk.mp (hsub hk).1) (sub_nonneg.mpr hν))
    have hmono :
        eLpNorm ((f.lowerWeight hν).outer : ℂ → E) q (volume.restrict (innerHalfDisk (!upper))) ≤
          eLpNorm (f.outer : ℂ → E) q (volume.restrict (innerHalfDisk (!upper))) :=
      eLpNorm_mono_ae
        ((Lp.memLp ((f.lowerWeight hν).outer)).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk (!upper))
            (le_rfl (a := (volume : Measure ℂ)))))
        h2
    exact ENNReal.toReal_mono
      (eLpNorm_mono_measure (f.outer : ℂ → E)
        (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk (!upper))
          (le_rfl (a := (volume : Measure ℂ)))) |>.trans_lt (Lp.eLpNorm_lt_top f.outer)).ne hmono

theorem InvWeightedLp.toFun_add_ae_eq {ν : ℝ} (f g : InvWeightedLp q ν E) :
    (f + g).toFun =ᵐ[volume] f.toFun + g.toFun := by
  refine InvWeightedLp.toFun_ae_eq_of_ae_eq (f + g) (f.toFun + g.toFun) ?_ ?_
  · filter_upwards [(f + g).toFun_ae_eq_inner, Lp.coeFn_add f.inner g.inner,
      f.toFun_ae_eq_inner, g.toFun_ae_eq_inner] with k hfg hadd hf hg
    simp only [InvWeightedLp.inner_add, Pi.add_apply] at *
    rw [hfg, hadd, hf, hg]
  · filter_upwards [(f + g).invWeight_toFun_ae_eq_outer, Lp.coeFn_add f.outer g.outer,
      f.invWeight_toFun_ae_eq_outer, g.invWeight_toFun_ae_eq_outer] with k hfg hadd hf hg
    simp only [InvWeightedLp.outer_add, invWeight_add, Pi.add_apply] at *
    rw [hfg, hadd, hf, hg]

theorem InvWeightedLp.toFun_neg_ae_eq {ν : ℝ} (f : InvWeightedLp q ν E) :
    (-f).toFun =ᵐ[volume] -f.toFun := by
  refine InvWeightedLp.toFun_ae_eq_of_ae_eq (-f) (-f.toFun) ?_ ?_
  · filter_upwards [(-f).toFun_ae_eq_inner, Lp.coeFn_neg f.inner, f.toFun_ae_eq_inner]
      with k hnf hneg hf
    simp only [InvWeightedLp.inner_neg, Pi.neg_apply] at *
    rw [hnf, hneg, hf]
  · filter_upwards [(-f).invWeight_toFun_ae_eq_outer, Lp.coeFn_neg f.outer,
      f.invWeight_toFun_ae_eq_outer] with k hnf hneg hf
    simp only [InvWeightedLp.outer_neg, invWeight_neg, Pi.neg_apply] at *
    rw [hnf, hneg, hf]

theorem InvWeightedLp.toFun_sub_ae_eq {ν : ℝ} (f g : InvWeightedLp q ν E) :
    (f - g).toFun =ᵐ[volume] f.toFun - g.toFun := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (InvWeightedLp.toFun_add_ae_eq f (-g)).trans
    (EventuallyEq.rfl.add (InvWeightedLp.toFun_neg_ae_eq g))

theorem InvWeightedLp.toFun_smul_ae_eq {ν : ℝ} (c : ℂ) (f : InvWeightedLp q ν E) :
    (c • f).toFun =ᵐ[volume] c • f.toFun := by
  refine InvWeightedLp.toFun_ae_eq_of_ae_eq (c • f) (c • f.toFun) ?_ ?_
  · filter_upwards [(c • f).toFun_ae_eq_inner, Lp.coeFn_smul c f.inner, f.toFun_ae_eq_inner]
      with k hcf hsmul hf
    simp only [InvWeightedLp.inner_smul, Pi.smul_apply] at *
    rw [hcf, hsmul, hf]
  · filter_upwards [(c • f).invWeight_toFun_ae_eq_outer, Lp.coeFn_smul c f.outer,
      f.invWeight_toFun_ae_eq_outer] with k hcf hsmul hf
    simp only [InvWeightedLp.outer_smul, invWeight_smul, Pi.smul_apply] at *
    rw [hcf, hsmul, hf]

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem eLpNorm_restrict_add_toReal_le
    (u v : MeasureTheory.Lp E q (MeasureTheory.volume.restrict unitClosedDisk))
    {S : Set ℂ} (hs : S ⊆ unitClosedDisk) :
    (eLpNorm ((u + v : MeasureTheory.Lp E q (volume.restrict unitClosedDisk)) : ℂ → E) q
        (volume.restrict S)).toReal ≤
      (eLpNorm (u : ℂ → E) q (volume.restrict S)).toReal +
        (eLpNorm (v : ℂ → E) q (volume.restrict S)).toReal := by
  have hae : ((u + v : MeasureTheory.Lp E q (volume.restrict unitClosedDisk)) : ℂ → E) =ᵐ[
      volume.restrict S] (u : ℂ → E) + (v : ℂ → E) :=
    ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_add u v)
  have hu_lt : eLpNorm (u : ℂ → E) q (volume.restrict S) < ⊤ :=
    (eLpNorm_mono_measure (u : ℂ → E) (Measure.restrict_mono hs le_rfl)).trans_lt
      (Lp.eLpNorm_lt_top u)
  have hv_lt : eLpNorm (v : ℂ → E) q (volume.restrict S) < ⊤ :=
    (eLpNorm_mono_measure (v : ℂ → E) (Measure.restrict_mono hs le_rfl)).trans_lt
      (Lp.eLpNorm_lt_top v)
  have hle : eLpNorm ((u + v : MeasureTheory.Lp E q (volume.restrict unitClosedDisk)) : ℂ → E) q
        (volume.restrict S) ≤
      eLpNorm (u : ℂ → E) q (volume.restrict S) +
        eLpNorm (v : ℂ → E) q (volume.restrict S) := by
    rw [eLpNorm_congr_ae hae]
    have hu_m : AEStronglyMeasurable (u : ℂ → E) (volume.restrict S) :=
      (Lp.memLp u).aestronglyMeasurable.mono_measure (Measure.restrict_mono hs le_rfl)
    have hv_m : AEStronglyMeasurable (v : ℂ → E) (volume.restrict S) :=
      (Lp.memLp v).aestronglyMeasurable.mono_measure (Measure.restrict_mono hs le_rfl)
    exact eLpNorm_add_le Fact.out
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu_lt.ne, hv_lt.ne⟩) hle).trans_eq
    (ENNReal.toReal_add hu_lt.ne hv_lt.ne)

theorem InvWeightedLp.halfPlaneNorm_add_le {ν : ℝ} (upper : Bool)
    (f g : InvWeightedLp q ν E) :
    (f + g).halfPlaneNorm upper ≤ f.halfPlaneNorm upper + g.halfPlaneNorm upper := by
  rw [InvWeightedLp.halfPlaneNorm_eq, InvWeightedLp.halfPlaneNorm_eq,
    InvWeightedLp.halfPlaneNorm_eq, InvWeightedLp.inner_add, InvWeightedLp.outer_add]
  have h1 := eLpNorm_restrict_add_toReal_le f.inner g.inner
    (innerHalfDisk_subset_unitClosedDisk upper)
  have h2 := eLpNorm_restrict_add_toReal_le f.outer g.outer
    (innerHalfDisk_subset_unitClosedDisk (!upper))
  linarith

@[simp]
theorem InvWeightedLp.halfPlaneNorm_neg {ν : ℝ} (upper : Bool) (f : InvWeightedLp q ν E) :
    (-f).halfPlaneNorm upper = f.halfPlaneNorm upper := by
  rw [InvWeightedLp.halfPlaneNorm_eq, InvWeightedLp.halfPlaneNorm_eq,
    InvWeightedLp.inner_neg, InvWeightedLp.outer_neg]
  have hae1 : ((-f.inner : MeasureTheory.Lp E q (volume.restrict unitClosedDisk)) : ℂ → E) =ᵐ[
      volume.restrict (innerHalfDisk upper)] (-(f.inner : ℂ → E)) :=
    ae_restrict_of_ae_restrict_of_subset (innerHalfDisk_subset_unitClosedDisk upper)
      (Lp.coeFn_neg f.inner)
  have hae2 : ((-f.outer : MeasureTheory.Lp E q (volume.restrict unitClosedDisk)) : ℂ → E) =ᵐ[
      volume.restrict (innerHalfDisk (!upper))] (-(f.outer : ℂ → E)) :=
    ae_restrict_of_ae_restrict_of_subset (innerHalfDisk_subset_unitClosedDisk (!upper))
      (Lp.coeFn_neg f.outer)
  rw [eLpNorm_congr_ae hae1, eLpNorm_neg, eLpNorm_congr_ae hae2, eLpNorm_neg]

theorem InvWeightedLp.halfPlaneNorm_sub_le {ν : ℝ} (upper : Bool)
    (f g : InvWeightedLp q ν E) :
    (f - g).halfPlaneNorm upper ≤ f.halfPlaneNorm upper + g.halfPlaneNorm upper := by
  rw [sub_eq_add_neg]
  exact (InvWeightedLp.halfPlaneNorm_add_le upper f (-g)).trans_eq (by simp)

private theorem memLp_inner_mulSpectral {ν : ℝ} (f : InvWeightedLp q ν E) :
    MemLp (fun k : ℂ ↦ k • f.toFun k) q (volume.restrict unitClosedDisk) := by
  have hae : (fun k : ℂ ↦ k • f.toFun k) =ᵐ[volume.restrict unitClosedDisk]
      fun k : ℂ ↦ k • (f.inner : ℂ → E) k :=
    f.toFun_ae_eq_inner.mono fun k hk ↦ by simp [hk]
  have haesm : AEStronglyMeasurable (fun k : ℂ ↦ k • f.toFun k)
      (volume.restrict unitClosedDisk) :=
    (continuous_id.aestronglyMeasurable.smul (Lp.memLp f.inner).aestronglyMeasurable).congr hae.symm
  refine (Lp.memLp f.inner).mono haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_unitClosedDisk, hae] with k hk hkeq
  rw [hkeq, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mem_unitClosedDisk.mp hk)

private def unitSpectralFactor (w : ℂ) : ℂ :=
  if w = 0 then 0 else w⁻¹ * (‖w‖ : ℂ)

private theorem measurable_unitSpectralFactor : Measurable unitSpectralFactor :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.inv.mul (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))

private theorem norm_unitSpectralFactor_le_one (w : ℂ) : ‖unitSpectralFactor w‖ ≤ 1 := by
  dsimp [unitSpectralFactor]
  split_ifs with hw
  · simp
  · simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

private theorem invWeight_mulSpectral_ae_eq {ν : ℝ} (f : InvWeightedLp q ν E) :
    invWeight (ν - 1) (fun k : ℂ ↦ k • f.toFun k) =ᵐ[volume.restrict unitClosedDisk]
      fun w ↦ unitSpectralFactor w • (f.outer : ℂ → E) w := by
  have hae0 : ∀ᵐ w ∂(volume : Measure ℂ), w ≠ 0 := by
    rw [ae_iff]
    push Not
    exact measure_singleton 0
  filter_upwards [ae_restrict_of_ae hae0, f.invWeight_toFun_ae_eq_outer] with w hw houter
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [invWeight_def, ← houter, invWeight_def]
  dsimp [unitSpectralFactor]
  split_ifs with h0
  · exact absurd h0 hw
  rw [← Complex.coe_smul (‖w‖ ^ (-(ν - 1))), ← Complex.coe_smul (‖w‖ ^ (-ν)),
    smul_smul, smul_smul]
  congr 1
  have h1 : ((‖w‖ ^ (-(ν - 1)) : ℝ) : ℂ) = (‖w‖ : ℂ) * ((‖w‖ ^ (-ν) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    nth_rw 2 [← Real.rpow_one ‖w‖]
    rw [← Real.rpow_add hw_pos, show (1 : ℝ) + -ν = -(ν - 1) by ring]
  rw [h1]
  ring

private theorem memLp_outer_mulSpectral {ν : ℝ} (f : InvWeightedLp q ν E) :
    MemLp (invWeight (ν - 1) (fun k : ℂ ↦ k • f.toFun k)) q (volume.restrict unitClosedDisk) := by
  have hae := invWeight_mulSpectral_ae_eq f
  have haesm : AEStronglyMeasurable (invWeight (ν - 1) (fun k : ℂ ↦ k • f.toFun k))
      (volume.restrict unitClosedDisk) :=
    (measurable_unitSpectralFactor.aestronglyMeasurable.smul
      (Lp.memLp f.outer).aestronglyMeasurable).congr hae.symm
  refine (Lp.memLp f.outer).mono haesm ?_
  filter_upwards [hae] with w hweq
  rw [hweq, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_unitSpectralFactor_le_one w)

/-- Multiplication by the spectral variable `k ↦ k • f k`, mapping `InvWeightedLp q ν E`
into `InvWeightedLp q (ν - 1) E`. -/
def InvWeightedLp.mulSpectral {ν : ℝ} (f : InvWeightedLp q ν E) :
    InvWeightedLp q (ν - 1) E :=
  InvWeightedLp.ofMemLp (fun k : ℂ ↦ k • f.toFun k)
    (memLp_inner_mulSpectral f) (memLp_outer_mulSpectral f)

theorem InvWeightedLp.mulSpectral_toFun_ae_eq {ν : ℝ} (f : InvWeightedLp q ν E) :
    f.mulSpectral.toFun =ᵐ[volume] fun k : ℂ ↦ k • f.toFun k :=
  InvWeightedLp.toFun_ae_eq_of_ae_eq f.mulSpectral (fun k : ℂ ↦ k • f.toFun k)
    (f.mulSpectral.toFun_ae_eq_inner.trans
      (InvWeightedLp.inner_ofMemLp_ae_eq _ (memLp_inner_mulSpectral f)
        (memLp_outer_mulSpectral f)))
    (f.mulSpectral.invWeight_toFun_ae_eq_outer.trans
      (InvWeightedLp.outer_ofMemLp_ae_eq _ (memLp_inner_mulSpectral f)
        (memLp_outer_mulSpectral f)))

theorem InvWeightedLp.halfPlaneNorm_mulSpectral_le {ν : ℝ}
    (upper : Bool) (f : InvWeightedLp q ν E) :
    f.mulSpectral.halfPlaneNorm upper ≤ f.halfPlaneNorm upper := by
  rw [InvWeightedLp.halfPlaneNorm_eq, InvWeightedLp.halfPlaneNorm_eq]
  refine add_le_add ?_ ?_
  · have hae : (f.mulSpectral.inner : ℂ → E) =ᵐ[volume.restrict (innerHalfDisk upper)]
        fun k : ℂ ↦ k • (f.inner : ℂ → E) k :=
      ae_restrict_of_ae_restrict_of_subset (innerHalfDisk_subset_unitClosedDisk upper)
        ((InvWeightedLp.inner_ofMemLp_ae_eq _ (memLp_inner_mulSpectral f)
          (memLp_outer_mulSpectral f)).trans
          (f.toFun_ae_eq_inner.mono fun k hk ↦ by simp [hk]))
    have hle : ∀ᵐ k ∂(volume.restrict (innerHalfDisk upper)),
        ‖(f.mulSpectral.inner : ℂ → E) k‖ ≤ ‖(f.inner : ℂ → E) k‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_innerHalfDisk upper), hae] with k hk hkeq
      rw [hkeq, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (mem_unitClosedDisk.mp (innerHalfDisk_subset_unitClosedDisk upper hk))
    have hmono : eLpNorm (f.mulSpectral.inner : ℂ → E) q (volume.restrict (innerHalfDisk upper)) ≤
        eLpNorm (f.inner : ℂ → E) q (volume.restrict (innerHalfDisk upper)) :=
      eLpNorm_mono_ae
        ((Lp.memLp f.mulSpectral.inner).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk upper)
            (le_rfl (a := (volume : Measure ℂ)))))
        hle
    exact ENNReal.toReal_mono
      ((eLpNorm_mono_measure (f.inner : ℂ → E)
        (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk upper)
          (le_rfl (a := (volume : Measure ℂ))))).trans_lt (Lp.eLpNorm_lt_top f.inner)).ne hmono
  · have hae : (f.mulSpectral.outer : ℂ → E) =ᵐ[volume.restrict (innerHalfDisk (!upper))]
        fun w ↦ unitSpectralFactor w • (f.outer : ℂ → E) w :=
      ae_restrict_of_ae_restrict_of_subset (innerHalfDisk_subset_unitClosedDisk (!upper))
        ((InvWeightedLp.outer_ofMemLp_ae_eq _ (memLp_inner_mulSpectral f)
          (memLp_outer_mulSpectral f)).trans (invWeight_mulSpectral_ae_eq f))
    have hle : ∀ᵐ w ∂(volume.restrict (innerHalfDisk (!upper))),
        ‖(f.mulSpectral.outer : ℂ → E) w‖ ≤ ‖(f.outer : ℂ → E) w‖ := by
      filter_upwards [hae] with w hweq
      rw [hweq, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_unitSpectralFactor_le_one w)
    have hmono :
        eLpNorm (f.mulSpectral.outer : ℂ → E) q (volume.restrict (innerHalfDisk (!upper))) ≤
          eLpNorm (f.outer : ℂ → E) q (volume.restrict (innerHalfDisk (!upper))) :=
      eLpNorm_mono_ae
        ((Lp.memLp f.mulSpectral.outer).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk (!upper))
            (le_rfl (a := (volume : Measure ℂ)))))
        hle
    exact ENNReal.toReal_mono
      ((eLpNorm_mono_measure (f.outer : ℂ → E)
        (Measure.restrict_mono (innerHalfDisk_subset_unitClosedDisk (!upper))
          (le_rfl (a := (volume : Measure ℂ))))).trans_lt (Lp.eLpNorm_lt_top f.outer)).ne hmono

end Embeddings

/-! ### Complex inversion on `outerHalfDisk` and half-plane operators -/

section HalfPlaneIntegrals

theorem image_inv_innerHalfDisk_ae_eq (upper : Bool) :
    (Inv.inv '' innerHalfDisk (!upper) : Set ℂ) =ᵐ[volume] outerHalfDisk upper := by
  have h1 : (Inv.inv '' outerHalfDisk upper : Set ℂ) =ᵐ[volume] innerHalfDisk (!upper) :=
    image_inv_outerHalfDisk_ae_eq upper
  rw [ae_eq_set] at h1 ⊢
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (fun z hz ↦ ?_) (Measure.addHaar_sphere volume (0 : ℂ) 1)
    rcases hz with ⟨hw_img, hz_not⟩
    rcases hw_img with ⟨w, hw_in, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    have hw_ne0 : w ≠ 0 := fun h ↦ by cases upper <;> simp [h] at hw_in
    have hz_ge1 : 1 ≤ ‖w⁻¹‖ := by
      rw [norm_inv]
      exact one_le_inv₀ (norm_pos_iff.mpr hw_ne0) |>.mpr
        (mem_unitClosedDisk.mp (innerHalfDisk_subset_unitClosedDisk (!upper) hw_in))
    rcases eq_or_lt_of_le hz_ge1 with heq | hgt
    · exact heq.symm
    · exfalso
      apply hz_not
      cases upper
      · refine mem_lowerOuterHalfDisk.mpr ⟨hgt, ?_⟩
        rw [Complex.inv_im]
        exact div_neg_of_neg_of_pos
          (neg_neg_of_pos (mem_upperInnerHalfDisk.mp hw_in).2) (Complex.normSq_pos.mpr hw_ne0)
      · refine mem_upperOuterHalfDisk.mpr ⟨hgt, ?_⟩
        rw [Complex.inv_im]
        exact div_pos
          (neg_pos_of_neg (mem_lowerInnerHalfDisk.mp hw_in).2) (Complex.normSq_pos.mpr hw_ne0)
  · obtain ⟨N, hsubN, hNm, hN0⟩ := exists_measurable_superset_of_null h1.1
    refine measure_mono_null (fun z ⟨hz_out, hz_not⟩ ↦ ?_) (volume_image_inv_diff_zero hNm hN0)
    have hz0 : z ≠ 0 := outerHalfDisk_subset_compl_zero upper hz_out
    have hinv_mem : z⁻¹ ∈ (Inv.inv '' outerHalfDisk upper) \ innerHalfDisk (!upper) :=
      ⟨⟨z, hz_out, rfl⟩, fun hmem ↦ hz_not ⟨z⁻¹, hmem, inv_inv z⟩⟩
    exact ⟨z⁻¹, ⟨hsubN hinv_mem, inv_ne_zero hz0⟩, inv_inv z⟩

theorem innerHalfDisk_subset_compl_zero (upper : Bool) :
    innerHalfDisk upper ⊆ {(0 : ℂ)}ᶜ := fun w hw h0 ↦ by
  rw [mem_singleton_iff] at h0
  subst h0
  cases upper <;> simp at hw

theorem integrableOn_outerHalfDisk_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (upper : Bool) (g : ℂ → F) :
    IntegrableOn g (outerHalfDisk upper) volume ↔
      IntegrableOn (fun w ↦ (‖w‖ ^ (-4 : ℝ)) • g w⁻¹) (innerHalfDisk (!upper)) volume := by
  have hcongr : volume.restrict (outerHalfDisk upper) =
      volume.restrict (Inv.inv '' innerHalfDisk (!upper)) :=
    Measure.restrict_congr_set (image_inv_innerHalfDisk_ae_eq upper).symm
  rw [IntegrableOn, hcongr]
  exact PaperLib.Complex.integrableOn_image_inv_iff
    (measurableSet_innerHalfDisk (!upper)) (innerHalfDisk_subset_compl_zero (!upper)) g

theorem integral_outerHalfDisk_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (upper : Bool) (g : ℂ → F) :
    ∫ z in outerHalfDisk upper, g z =
      ∫ w in innerHalfDisk (!upper), (‖w‖ ^ (-4 : ℝ)) • g w⁻¹ := by
  have hcongr : volume.restrict (outerHalfDisk upper) =
      volume.restrict (Inv.inv '' innerHalfDisk (!upper)) :=
    Measure.restrict_congr_set (image_inv_innerHalfDisk_ae_eq upper).symm
  rw [hcongr]
  exact PaperLib.Complex.integral_image_inv_eq
    (measurableSet_innerHalfDisk (!upper)) (innerHalfDisk_subset_compl_zero (!upper)) g

theorem integrableOn_halfPlane_iff_inner_outer {F : Type*} [NormedAddCommGroup F]
    (upper : Bool) (g : ℂ → F) :
    IntegrableOn g (halfPlane upper) volume ↔
      IntegrableOn g (innerHalfDisk upper) volume ∧
        IntegrableOn g (outerHalfDisk upper) volume := by
  have hcongr : volume.restrict (halfPlane upper) =
      volume.restrict (innerHalfDisk upper ∪ outerHalfDisk upper) :=
    Measure.restrict_congr_set (innerHalfDisk_union_outerHalfDisk_ae_eq upper).symm
  rw [IntegrableOn, hcongr]
  exact integrableOn_union

theorem integral_halfPlane_eq_inner_add_outer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (upper : Bool) {g : ℂ → F}
    (hg₁ : IntegrableOn g (innerHalfDisk upper) volume)
    (hg₂ : IntegrableOn g (outerHalfDisk upper) volume) :
    ∫ z in halfPlane upper, g z =
      (∫ z in innerHalfDisk upper, g z) + ∫ z in outerHalfDisk upper, g z := by
  have hcongr : volume.restrict (halfPlane upper) =
      volume.restrict (innerHalfDisk upper ∪ outerHalfDisk upper) :=
    Measure.restrict_congr_set (innerHalfDisk_union_outerHalfDisk_ae_eq upper).symm
  rw [hcongr]
  exact setIntegral_union (disjoint_innerHalfDisk_outerHalfDisk upper)
    (measurableSet_outerHalfDisk upper) hg₁ hg₂

/-- Normalized half-plane Cauchy-Green integral operator:
`halfPlaneCauchy upper e B ψ W k =`
`  π⁻¹ • ∫ z in halfPlane upper, (k - z)⁻¹ • (e z • B (ψ z) (W z))`. -/
@[expose] def halfPlaneCauchy {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : ℂ → E₁) (W : ℂ → E₂) (k : ℂ) : E₃ :=
  (Real.pi : ℂ)⁻¹ • ∫ z in halfPlane upper, (k - z)⁻¹ • (e z • B (ψ z) (W z))

/-- Normalized half-plane trace functional:
`halfPlaneTrace upper e B ψ W = -(π⁻¹ : ℂ) • ∫ z in halfPlane upper, e z • B (ψ z) (W z)`. -/
@[expose] def halfPlaneTrace {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : ℂ → E₁) (W : ℂ → E₂) : E₃ :=
  -(Real.pi : ℂ)⁻¹ • ∫ z in halfPlane upper, e z • B (ψ z) (W z)

theorem halfPlaneCauchy_def {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : ℂ → E₁) (W : ℂ → E₂) (k : ℂ) :
    halfPlaneCauchy upper e B ψ W k =
      (Real.pi : ℂ)⁻¹ • ∫ z in halfPlane upper, (k - z)⁻¹ • (e z • B (ψ z) (W z)) :=
  rfl

theorem halfPlaneTrace_def {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : ℂ → E₁) (W : ℂ → E₂) :
    halfPlaneTrace upper e B ψ W =
      -(Real.pi : ℂ)⁻¹ • ∫ z in halfPlane upper, e z • B (ψ z) (W z) :=
  rfl

theorem halfPlaneCauchy_id_mul {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (upper : Bool) (e : ℂ → ℂ) (B : E₁ →L[ℂ] E₂ →L[ℂ] E₃)
    (ψ : ℂ → E₁) (W : ℂ → E₂) (k : ℂ)
    (h1 : IntegrableOn (fun z ↦ (k - z)⁻¹ • (e z • B (ψ z) (W z))) (halfPlane upper))
    (h2 : IntegrableOn (fun z ↦ e z • B (ψ z) (W z)) (halfPlane upper)) :
    halfPlaneCauchy upper e B ψ (fun z ↦ z • W z) k =
      k • halfPlaneCauchy upper e B ψ W k + halfPlaneTrace upper e B ψ W := by
  have hne : ∀ᵐ z ∂(volume.restrict (halfPlane upper)), z ≠ k := by
    rw [ae_iff]
    push Not
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton k).le) bot_le
  have hid :
      (fun z ↦ (k - z)⁻¹ • (e z • B (ψ z) (z • W z))) =ᵐ[volume.restrict (halfPlane upper)]
        (fun z ↦ k • ((k - z)⁻¹ • (e z • B (ψ z) (W z))) - e z • B (ψ z) (W z)) := by
    filter_upwards [hne] with z hz
    have hkz : k - z ≠ 0 := sub_ne_zero.mpr hz.symm
    rw [(B (ψ z)).map_smul z (W z), smul_comm (e z) z, smul_smul, smul_smul]
    have hfrac : (k - z)⁻¹ * z = k * (k - z)⁻¹ - 1 := by
      field_simp
      ring
    rw [hfrac, sub_mul, one_mul, sub_smul, mul_assoc k (k - z)⁻¹ (e z),
      mul_smul k ((k - z)⁻¹ * e z) _, mul_smul ((k - z)⁻¹) (e z) _]
  rw [halfPlaneCauchy_def, integral_congr_ae hid,
    integral_sub (f := fun z ↦ k • ((k - z)⁻¹ • (e z • B (ψ z) (W z)))) (h1.smul k) h2,
    integral_smul, smul_sub, smul_comm (Real.pi : ℂ)⁻¹ k,
    ← halfPlaneCauchy_def, sub_eq_add_neg]
  congr 1
  rw [halfPlaneTrace_def, neg_smul]

end HalfPlaneIntegrals

end PaperLib.VekuaCauchyTransform

