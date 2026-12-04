module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.LocalWeilDistribution
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.NumberField.Global.Places.Connected
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Archimedean local Weil principal value distribution

This module formalizes the Archimedean local Weil principal value distribution at real and complex
infinite places `w` of a number field `K`, including the canonical multiplicative Haar measure on
`w.Completionˣ`, local singularity integrability, explicit continuity bounds, cutoff independence,
and a concrete witness at the real place of `ℚ`.

## Main declarations

* **Normalizations and integrands**: `archWeilConst`, `archNorm`, `canonicalArchCutoff`,
  `archWeilIntegrand`, `archWeilIntegral`.
* **Canonical multiplicative Haar measure**: `canonicalArchMulMeasure`,
  `isHaarMeasure_canonicalArchMulMeasure`, `isMulLeftInvariant_canonicalArchMulMeasure`.
* **Analytic properties**: `integrable_archWeilIntegrand`, `archWeilIntegral_add`,
  `archWeilIntegral_smul`, `norm_archWeilIntegral_le`, `archWeilIntegral_change_cutoff`.
* **Concrete witness on `ℚ`**: `rat_real_place_witness`.
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory Set Filter Topology
open TauCeti.GlobalNumberFields
open scoped NNReal ENNReal NumberField Pointwise

namespace NumberTheory.HeckeAnalytic

/-! ## Section 1: Archimedean local Weil principal value (real and complex places) -/

section Archimedean

variable {K : Type*} [Field K]

/-- The archimedean Weil normalizing constant: `2` at a real place and `2π` at a complex place. -/
def archWeilConst (w : InfinitePlace K) : ℝ := by
  classical exact if w.IsReal then 2 else 2 * Real.pi

/-- At a real place, `archWeilConst w = 2`. -/
theorem archWeilConst_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    archWeilConst w = 2 := by unfold archWeilConst; classical simp [hw]

/-- At a complex place, `archWeilConst w = 2 * Real.pi`. -/
theorem archWeilConst_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) :
    archWeilConst w = 2 * Real.pi := by
  unfold archWeilConst; classical simp [not_isReal_iff_isComplex.mpr hw]

/-- The archimedean Weil normalizing constant is strictly positive. -/
theorem archWeilConst_pos (w : InfinitePlace K) : 0 < archWeilConst w := by
  unfold archWeilConst; classical split_ifs <;> positivity

/-- The normalized archimedean absolute value `|x|_w = ‖x‖ ^ w.mult` on `w.Completion`. -/
def archNorm (w : InfinitePlace K) (x : w.Completion) : ℝ := ‖x‖ ^ w.mult

@[simp] theorem archNorm_one (w : InfinitePlace K) : archNorm w 1 = 1 := by
  simp [archNorm]

/-- `archNorm w x` is nonnegative. -/
private lemma archNorm_nonneg (w : InfinitePlace K) (x : w.Completion) : 0 ≤ archNorm w x :=
  pow_nonneg (norm_nonneg _) _

/-- `archNorm w` agrees with `completionNormalizedAbsValue w`. -/
theorem archNorm_eq_completionNormalizedAbsValue (w : InfinitePlace K) (x : w.Completion) :
    archNorm w x = completionNormalizedAbsValue w x :=
  (completionNormalizedAbsValue_apply w x).symm

/-- At a real place, `archNorm w x = ‖x‖`. -/
theorem archNorm_of_isReal {w : InfinitePlace K} (hw : w.IsReal) (x : w.Completion) :
    archNorm w x = ‖x‖ := by rw [archNorm, hw.mult_eq_one, pow_one]

/-- At a complex place, `archNorm w x = ‖x‖ ^ 2`. -/
theorem archNorm_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) (x : w.Completion) :
    archNorm w x = ‖x‖ ^ 2 := by rw [archNorm, hw.mult_eq_two]

/-- The canonical archimedean cutoff function `1_{‖u - 1‖ < 1/2}` on `w.Completionˣ`. -/
def canonicalArchCutoff (w : InfinitePlace K) : w.Completionˣ → ℝ :=
  Set.indicator {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ < 1 / 2} (fun _ ↦ 1)

@[simp] theorem canonicalArchCutoff_one (w : InfinitePlace K) :
    canonicalArchCutoff w 1 = 1 := by
  simp [canonicalArchCutoff]

/-- The regularized archimedean Weil principal value integrand
`(φ u * |u|_w^{1/2} - φ 1 * α₀ u) / |1 - u|_w`. -/
def archWeilIntegrand (w : InfinitePlace K) (α₀ : w.Completionˣ → ℝ)
    (φ : w.Completionˣ → ℂ) (u : w.Completionˣ) : ℂ :=
  (φ u * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
    φ 1 * (α₀ u : ℂ)) / ((archNorm w (1 - (u : w.Completion)) : ℝ) : ℂ)

@[simp] theorem archWeilIntegrand_zero (w : InfinitePlace K) (α₀ : w.Completionˣ → ℝ)
    (u : w.Completionˣ) :
    archWeilIntegrand w α₀ 0 u = 0 := by
  simp [archWeilIntegrand]

/-- The archimedean Weil principal value integral with cutoff `α₀` and measure `μ`. -/
def archWeilIntegral (w : InfinitePlace K) [MeasurableSpace w.Completionˣ]
    (α₀ : w.Completionˣ → ℝ) (μ : Measure w.Completionˣ) (φ : w.Completionˣ → ℂ) : ℂ :=
  ∫ u, archWeilIntegrand w α₀ φ u ∂μ

@[simp] theorem archWeilIntegral_zero (w : InfinitePlace K) [MeasurableSpace w.Completionˣ]
    (α₀ : w.Completionˣ → ℝ) (μ : Measure w.Completionˣ) :
    archWeilIntegral w α₀ μ 0 = 0 := by
  simp [archWeilIntegral]

/-! ### Unified multiplicative Haar measure on `ℝˣ`, `ℂˣ`, and `w.Completionˣ` -/

/-- The units group of a normed field carries the Borel σ-algebra. -/
private lemma borelSpace_units (F : Type*) [NormedField F] [MeasurableSpace F] [BorelSpace F] :
    BorelSpace Fˣ := by
  refine ⟨?_⟩
  change MeasurableSpace.comap (Units.val : Fˣ → F) _ = borel Fˣ
  rw [BorelSpace.measurable_eq (α := F), ← borel_comap,
    ← Units.isOpenEmbedding_val.isInducing.eq_induced]

/-- Change of variables for `∫⁻` against `ν.comap Units.val`. -/
private lemma setLIntegral_comap_units {F : Type*} [NormedField F] [MeasurableSpace F]
    [BorelSpace F] (ν : Measure F) (f : F → ℝ≥0∞)
    {s : Set Fˣ} (hs : MeasurableSet s) :
    ∫⁻ u in s, f (u : F) ∂(ν.comap (Units.val : Fˣ → F)) =
      ∫⁻ x in (Units.val : Fˣ → F) '' s, f x ∂ν := by
  let _ : BorelSpace Fˣ := borelSpace_units F
  have hemb : MeasurableEmbedding (Units.val : Fˣ → F) :=
    Units.isOpenEmbedding_val.measurableEmbedding
  have hmap : (ν.comap (Units.val : Fˣ → F)).map Units.val =
      ν.restrict (Set.range (Units.val : Fˣ → F)) := by
    ext t ht
    rw [Measure.map_apply hemb.measurable ht, Measure.restrict_apply ht, hemb.comap_apply,
      Set.image_preimage_eq_inter_range]
  rw [← lintegral_indicator hs, ← lintegral_indicator (hemb.measurableSet_image.mpr hs)]
  have hind : s.indicator (fun u : Fˣ ↦ f (u : F)) =
      fun u : Fˣ ↦ ((Units.val : Fˣ → F) '' s).indicator f (u : F) := by
    ext u; by_cases hu : u ∈ s <;> simp [hu, hemb.injective.mem_set_image]
  rw [hind, ← hemb.lintegral_map (((Units.val : Fˣ → F) '' s).indicator f), hmap,
    lintegral_indicator (hemb.measurableSet_image.mpr hs),
    Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
    lintegral_indicator (hemb.measurableSet_image.mpr hs)]

/-- Canonical multiplicative Haar measure `‖x‖⁻ᵈ dx` (`d = dim_ℝ F`) on `Fˣ` for `F = ℝ` or `ℂ`. -/
private def mulVolume (F : Type*) [NormedField F] [NormedSpace ℝ F] [MeasureSpace F] :
    Measure Fˣ :=
  (volume.comap (Units.val : Fˣ → F)).withDensity
    fun u ↦ ENNReal.ofReal (‖(u : F)‖ ^ Module.finrank ℝ F)⁻¹

/-- `mulVolume F` is a multiplicative Haar measure when `|det (lmul ℝ F a)| = ‖a‖ ^ dim_ℝ F`. -/
private lemma isHaarMeasure_mulVolume (F : Type*) [NormedField F] [NormedAlgebra ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddHaarMeasure]
    (hdet : ∀ a : F, |LinearMap.det (Algebra.lmul ℝ F a)| = ‖a‖ ^ Module.finrank ℝ F) :
    (mulVolume F).IsHaarMeasure := by
  let _ : BorelSpace Fˣ := borelSpace_units F
  set d := Module.finrank ℝ F
  have hemb : MeasurableEmbedding (Units.val : Fˣ → F) :=
    Units.isOpenEmbedding_val.measurableEmbedding
  have hmeas_dens : Measurable fun x : F ↦ ENNReal.ofReal (‖x‖ ^ d)⁻¹ :=
    ((continuous_norm.pow d).measurable.inv).ennreal_ofReal
  let _ : (mulVolume F).IsMulLeftInvariant := ⟨fun a ↦ by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs, mulVolume,
      withDensity_apply _ (measurable_const_mul a hs), withDensity_apply _ hs,
      setLIntegral_comap_units volume (fun x : F ↦ ENNReal.ofReal (‖x‖ ^ d)⁻¹)
        (measurable_const_mul a hs),
      setLIntegral_comap_units volume (fun x : F ↦ ENNReal.ofReal (‖x‖ ^ d)⁻¹) hs]
    let L : F ≃ₗ[ℝ] F := LinearEquiv.ofBijective (Algebra.lmul ℝ F (a : F))
      ⟨fun _ _ h ↦ mul_left_cancel₀ a.ne_zero h, fun y ↦ ⟨(a : F)⁻¹ * y, by simp [a.ne_zero]⟩⟩
    have hLmeas : Measurable (L : F → F) := L.toContinuousLinearEquiv.continuous.measurable
    have himg : (Units.val : Fˣ → F) '' ((a * ·) ⁻¹' s) = L ⁻¹' ((Units.val : Fˣ → F) '' s) := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨a * u, hu, rfl⟩
      · rintro ⟨u, hu, hz⟩
        refine ⟨a⁻¹ * u, by simpa using hu, mul_left_cancel₀ a.ne_zero ?_⟩
        simpa [L, Units.val_mul] using hz
    have hLsymm : (L.symm : F →ₗ[ℝ] F) = Algebra.lmul ℝ F (a : F)⁻¹ := by
      ext x; apply mul_left_cancel₀ a.ne_zero
      exact (L.apply_symm_apply x).trans (mul_inv_cancel_left₀ a.ne_zero x).symm
    have hmap : volume.map L = ENNReal.ofReal (‖(a : F)‖ ^ d)⁻¹ • (volume : Measure F) := by
      ext t ht
      rw [Measure.map_apply hLmeas ht, Measure.addHaar_preimage_linearEquiv volume L t,
        hLsymm, hdet (a : F)⁻¹, norm_inv, inv_pow, _root_.smul_apply, smul_eq_mul]
    rw [himg]
    have hmf : Measurable fun y : F ↦ ENNReal.ofReal (‖(a : F)⁻¹ * y‖ ^ d)⁻¹ :=
      ((continuous_const.mul continuous_id).norm.pow d).measurable.inv.ennreal_ofReal
    have hint : ∫⁻ z in L ⁻¹' ((Units.val : Fˣ → F) '' s), ENNReal.ofReal (‖z‖ ^ d)⁻¹ ∂volume =
        ∫⁻ y in (Units.val : Fˣ → F) '' s,
          ENNReal.ofReal (‖(a : F)⁻¹ * y‖ ^ d)⁻¹ ∂(volume.map L) := by
      rw [setLIntegral_map (hemb.measurableSet_image.mpr hs) hmf hLmeas]
      refine setLIntegral_congr_fun ((hemb.measurableSet_image.mpr hs).preimage hLmeas) fun z _ ↦ ?_
      simp [L]
    rw [hint, hmap, Measure.restrict_smul, lintegral_smul_measure]
    have heq : ∀ y : F, ENNReal.ofReal (‖(a : F)⁻¹ * y‖ ^ d)⁻¹ =
        ENNReal.ofReal (‖(a : F)‖ ^ d) * ENNReal.ofReal (‖y‖ ^ d)⁻¹ := fun y ↦ by
      rw [norm_mul, norm_inv, mul_pow, inv_pow, mul_inv, inv_inv,
        ENNReal.ofReal_mul (by positivity)]
    simp_rw [heq]
    have ha0 : ‖(a : F)‖ ^ d ≠ 0 := pow_ne_zero d (norm_ne_zero_iff.mpr a.ne_zero)
    rw [lintegral_const_mul _ hmeas_dens, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ ha0, ENNReal.ofReal_one, one_mul]⟩
  let _ : IsFiniteMeasureOnCompacts (mulVolume F) := ⟨fun K hK ↦ by
    rw [mulVolume, withDensity_apply _ hK.isClosed.measurableSet]
    have hcont : Continuous fun u : Fˣ ↦ (‖(u : F)‖ ^ d)⁻¹ :=
      ((continuous_norm.comp Units.continuous_val).pow d).inv₀ fun u ↦
        pow_ne_zero d (norm_ne_zero_iff.mpr u.ne_zero)
    obtain ⟨C, hC⟩ := (hK.image hcont).bddAbove
    refine (setLIntegral_mono' hK.isClosed.measurableSet fun u hu ↦
      ENNReal.ofReal_le_ofReal (hC ⟨u, hu, rfl⟩)).trans_lt ?_
    rw [setLIntegral_const, hemb.comap_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.image Units.continuous_val).measure_lt_top⟩
  let _ : Measure.IsOpenPosMeasure (mulVolume F) := ⟨fun U hUo hUne h0 ↦ by
    rw [mulVolume, withDensity_apply _ hUo.measurableSet] at h0
    have hae := (setLIntegral_eq_zero_iff' hUo.measurableSet
      (hmeas_dens.comp Units.continuous_val.measurable).aemeasurable).mp h0
    have hsub : U ⊆ {u ∈ U | ENNReal.ofReal (‖(u : F)‖ ^ d)⁻¹ ≠ 0} := fun u hu ↦
      ⟨hu, (ENNReal.ofReal_pos.mpr
        (inv_pos.mpr (pow_pos (norm_pos_iff.mpr u.ne_zero) d))).ne'⟩
    have hnull : (volume.comap (Units.val : Fˣ → F)) U = 0 :=
      measure_mono_null hsub (by simpa [ae_iff] using hae)
    rw [hemb.comap_apply] at hnull
    exact (Units.isOpenEmbedding_val.isOpenMap _ hUo).measure_ne_zero volume (hUne.image _) hnull⟩
  exact ⟨⟩

/-- Determinant formula on `ℝ`. -/
private lemma abs_det_lmul_real (a : ℝ) :
    |LinearMap.det (Algebra.lmul ℝ ℝ a)| = ‖a‖ ^ Module.finrank ℝ ℝ := by
  rw [← Algebra.norm_apply, Algebra.norm_self, MonoidHom.id_apply, Module.finrank_self,
    pow_one, Real.norm_eq_abs]

/-- Determinant formula on `ℂ`. -/
private lemma abs_det_lmul_complex (a : ℂ) :
    |LinearMap.det (Algebra.lmul ℝ ℂ a)| = ‖a‖ ^ Module.finrank ℝ ℂ := by
  rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq,
    Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg _)]

/-- Topological group isomorphism `w.Completionˣ ≃ₜ* ℝˣ` at a real infinite place. -/
private def unitsEquivRealOfIsReal {w : InfinitePlace K} (hw : w.IsReal) :
    w.Completionˣ ≃ₜ* ℝˣ :=
  let e := Completion.continuousMulEquivRealOfIsReal hw
  { toMulEquiv := Units.mapEquiv e.toMulEquiv
    continuous_toFun := e.continuous.units_map _
    continuous_invFun := e.symm.continuous.units_map _ }

/-- Topological group isomorphism `w.Completionˣ ≃ₜ* ℂˣ` at a complex infinite place. -/
private def unitsEquivComplexOfIsComplex {w : InfinitePlace K} (hw : w.IsComplex) :
    w.Completionˣ ≃ₜ* ℂˣ :=
  let e := Completion.continuousMulEquivComplexOfIsComplex hw
  { toMulEquiv := Units.mapEquiv e.toMulEquiv
    continuous_toFun := e.continuous.units_map _
    continuous_invFun := e.symm.continuous.units_map _ }

/-- The canonical multiplicative Haar measure on `w.Completionˣ`, obtained by transporting
`|x|⁻¹ dx` from `ℝˣ` at a real place and `‖z‖⁻² dz` from `ℂˣ` at a complex place. -/
def canonicalArchMulMeasure (w : InfinitePlace K) [MeasurableSpace w.Completionˣ] :
    Measure w.Completionˣ := by
  classical
  exact if hw : w.IsReal then (mulVolume ℝ).map (unitsEquivRealOfIsReal hw).symm
    else (mulVolume ℂ).map (unitsEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).symm

/-- `canonicalArchMulMeasure w` is a Haar measure on `w.Completionˣ`. -/
instance isHaarMeasure_canonicalArchMulMeasure (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    (canonicalArchMulMeasure w).IsHaarMeasure := by
  unfold canonicalArchMulMeasure; classical split_ifs with hw
  · let _ : BorelSpace ℝˣ := borelSpace_units ℝ
    let _ : (mulVolume ℝ).IsHaarMeasure := isHaarMeasure_mulVolume ℝ abs_det_lmul_real
    exact (unitsEquivRealOfIsReal hw).symm.isHaarMeasure_map (mulVolume ℝ)
  · let _ : BorelSpace ℂˣ := borelSpace_units ℂ
    let _ : (mulVolume ℂ).IsHaarMeasure := isHaarMeasure_mulVolume ℂ abs_det_lmul_complex
    exact (unitsEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).symm.isHaarMeasure_map
      (mulVolume ℂ)

/-- `canonicalArchMulMeasure w` is left-invariant under multiplication on `w.Completionˣ`. -/
theorem isMulLeftInvariant_canonicalArchMulMeasure (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    (canonicalArchMulMeasure w).IsMulLeftInvariant := inferInstance

/-- `w.Completionˣ` is second countable. -/
private lemma secondCountableTopology_completion_units (w : InfinitePlace K) :
    SecondCountableTopology w.Completionˣ := by
  by_cases hw : w.IsReal
  · let _ : SecondCountableTopology ℝˣ := Units.isOpenEmbedding_val.secondCountableTopology
    exact (unitsEquivRealOfIsReal hw).toHomeomorph.isInducing.secondCountableTopology
  · let _ : SecondCountableTopology ℂˣ := Units.isOpenEmbedding_val.secondCountableTopology
    exact (unitsEquivComplexOfIsComplex
      (not_isReal_iff_isComplex.mp hw)).toHomeomorph.isInducing.secondCountableTopology

/-- `w.Completionˣ` is locally compact. -/
private lemma locallyCompactSpace_completion_units (w : InfinitePlace K) :
    LocallyCompactSpace w.Completionˣ := Units.isOpenEmbedding_val.locallyCompactSpace

/-- Any singleton in `w.Completionˣ` has measure `0` under `canonicalArchMulMeasure w`. -/
private lemma canonicalArchMulMeasure_singleton (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] (u : w.Completionˣ) :
    canonicalArchMulMeasure w {u} = 0 := by
  have hsingle : ∀ (F : Type) [NormedField F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
      [NullSingletonClass (volume : Measure F)] (x : Fˣ), mulVolume F {x} = 0 := by
    intro F _ _ _ _ _ x
    let _ : BorelSpace Fˣ := borelSpace_units F
    rw [mulVolume, withDensity_apply _ (measurableSet_singleton x)]
    have h0 : (volume.comap (Units.val : Fˣ → F)) {x} = 0 := by
      rw [Units.isOpenEmbedding_val.measurableEmbedding.comap_apply, Set.image_singleton]
      exact measure_singleton _
    simp [Measure.restrict_eq_zero.mpr h0]
  unfold canonicalArchMulMeasure; classical split_ifs with hw
  · let _ : BorelSpace ℝˣ := borelSpace_units ℝ
    set e := unitsEquivRealOfIsReal hw
    have hm : Measurable (e.symm : ℝˣ → w.Completionˣ) := e.symm.continuous.measurable
    rw [Measure.map_apply hm (measurableSet_singleton u),
      show e.symm ⁻¹' {u} = {e u} by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩]
    exact hsingle ℝ (e u)
  · let _ : BorelSpace ℂˣ := borelSpace_units ℂ
    set e := unitsEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)
    have hm : Measurable (e.symm : ℂˣ → w.Completionˣ) := e.symm.continuous.measurable
    rw [Measure.map_apply hm (measurableSet_singleton u),
      show e.symm ⁻¹' {u} = {e u} by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩]
    exact hsingle ℂ (e u)

/-- Almost everywhere on any set `s`, `u ≠ 1` under any multiplicative Haar measure `μ`. -/
private lemma ae_ne_one_restrict (w : InfinitePlace K) [MeasurableSpace w.Completionˣ]
    [BorelSpace w.Completionˣ] (μ : Measure w.Completionˣ) [μ.IsHaarMeasure]
    (s : Set w.Completionˣ) : ∀ᵐ u ∂(μ.restrict s), u ≠ 1 := by
  let _ : SecondCountableTopology w.Completionˣ := secondCountableTopology_completion_units w
  let _ : LocallyCompactSpace w.Completionˣ := locallyCompactSpace_completion_units w
  have hμ1 : μ {1} = 0 := by
    rw [Measure.isMulLeftInvariant_eq_smul μ (canonicalArchMulMeasure w), _root_.smul_apply,
      canonicalArchMulMeasure_singleton, smul_zero]
  rw [ae_iff]
  have h0 : μ.restrict s {1} = 0 :=
    le_antisymm ((Measure.restrict_le_self (s := s) {1}).trans_eq hμ1) bot_le
  exact measure_mono_null (s := {u | ¬ u ≠ 1}) (t := {1}) (fun u hu ↦ by simpa using hu) h0

/-- Key local singularity integrability: `(‖u - 1‖ ^ (w.mult - 1))⁻¹` is integrable on
`{u | ‖u - 1‖ ≤ δ}` (`0 < δ ≤ 1/2`) against any Haar measure `μ` on `w.Completionˣ`. -/
private lemma integrableOn_inv_norm_sub_one_pow (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ]
    (μ : Measure w.Completionˣ) [μ.IsHaarMeasure]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    IntegrableOn (fun u : w.Completionˣ ↦ (‖(u : w.Completion) - 1‖ ^ (w.mult - 1))⁻¹)
      {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ} μ := by
  let _ : SecondCountableTopology w.Completionˣ := secondCountableTopology_completion_units w
  let _ : LocallyCompactSpace w.Completionˣ := locallyCompactSpace_completion_units w
  have hB_compact : IsCompact {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ} := by
    refine (isCompact_setOf_norm_le_completion w 2).of_isClosed_subset
      (isClosed_le (Units.continuous_val.sub continuous_const).norm continuous_const) fun u hu ↦ ?_
    have hu' : ‖(u : w.Completion) - 1‖ ≤ δ := hu
    have h1 : ‖(u : w.Completion)‖ - 1 ≤ ‖(u : w.Completion) - 1‖ := by
      simpa using norm_sub_norm_le (u : w.Completion) 1
    have h2 : 1 - ‖(u : w.Completion)‖ ≤ ‖(u : w.Completion) - 1‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (1 : w.Completion) (u : w.Completion)
    have hpos : 0 < ‖(u : w.Completion)‖ := by linarith
    refine ⟨by linarith, ?_⟩
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact (inv_le_comm₀ hpos (by norm_num)).mpr (by linarith)
  by_cases hw : w.IsReal
  · simp only [hw.mult_eq_one, Nat.sub_self, pow_zero, inv_one]
    exact integrableOn_const (hs := hB_compact.measure_lt_top.ne)
  · have hwc : w.IsComplex := not_isReal_iff_isComplex.mp hw
    simp only [hwc.mult_eq_two, show 2 - 1 = 1 from rfl, pow_one]
    rw [Measure.isMulLeftInvariant_eq_smul μ (canonicalArchMulMeasure w), IntegrableOn,
      Measure.restrict_smul]
    refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
    let _ : BorelSpace ℂˣ := borelSpace_units ℂ
    set e := unitsEquivComplexOfIsComplex hwc
    have hcanon : canonicalArchMulMeasure w = (mulVolume ℂ).map e.symm := by
      unfold canonicalArchMulMeasure; classical simp [not_isReal_iff_isComplex.mpr hwc, e]
    have hnorm_e : ∀ z : ℂˣ,
        ‖((e.symm z : w.Completionˣ) : w.Completion) - 1‖ = ‖(z : ℂ) - 1‖ := fun z ↦ by
      have hnorm := (Completion.isometryEquivComplexOfIsComplex hwc).isometry.norm_map_of_map_zero
        (map_zero (Completion.ringEquivComplexOfIsComplex hwc))
        (((e.symm z : w.Completionˣ) : w.Completion) - 1)
      rw [Completion.isometryEquivComplexOfIsComplex_apply, map_sub, map_one] at hnorm
      have hz : Completion.extensionEmbedding w ((e.symm z : w.Completionˣ) : w.Completion) =
          (z : ℂ) :=
        Completion.extensionEmbedding_continuousMulEquivComplexOfIsComplex_symm hwc (z : ℂ)
      rw [← hnorm, hz]
    rw [← IntegrableOn, hcanon]
    change IntegrableOn _ _ ((mulVolume ℂ).map e.symm.toHomeomorph.toMeasurableEquiv)
    rw [e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integrableOn_map_iff]
    have hpre_eq : e.symm ⁻¹' {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ} =
        {z : ℂˣ | ‖(z : ℂ) - 1‖ ≤ δ} := by ext z; simp [hnorm_e z]
    change IntegrableOn (fun z : ℂˣ ↦ ‖((e.symm z : w.Completionˣ) : w.Completion) - 1‖⁻¹)
      (e.symm ⁻¹' {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ}) (mulVolume ℂ)
    rw [hpre_eq]
    simp_rw [hnorm_e]
    have hBall_int : IntegrableOn (fun ζ : ℂ ↦ ‖ζ‖⁻¹) (Metric.ball (0 : ℂ) (δ + 1)) volume := by
      rw [integrableOn_fun_norm_addHaar volume (f := fun r : ℝ ↦ r⁻¹), Complex.finrank_real_complex]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).congr_fun
        (fun y hy ↦ by simp [pow_one, smul_eq_mul, mul_inv_cancel₀ hy.1.ne']) measurableSet_Ioo
    have hShift_int : IntegrableOn (fun z : ℂ ↦ ‖z - 1‖⁻¹)
        (Metric.closedBall (1 : ℂ) δ) volume := by
      have htrans : IntegrableOn (fun z : ℂ ↦ ‖z - 1‖⁻¹)
          ((· + (-1 : ℂ)) ⁻¹' Metric.ball (0 : ℂ) (δ + 1)) volume := by
        simpa [sub_eq_add_neg, Function.comp_def] using
          ((measurePreserving_add_right (volume : Measure ℂ) (-1 : ℂ)).integrableOn_comp_preimage
            (MeasurableEquiv.addRight (-1 : ℂ)).measurableEmbedding
            (f := fun ζ : ℂ ↦ ‖ζ‖⁻¹) (s := Metric.ball (0 : ℂ) (δ + 1))).mpr hBall_int
      refine htrans.mono_set fun z hz ↦ ?_
      simp only [Metric.mem_closedBall, dist_eq_norm] at hz
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, ← sub_eq_add_neg]; linarith
    have hemb : MeasurableEmbedding (Units.val : ℂˣ → ℂ) :=
      Units.isOpenEmbedding_val.measurableEmbedding
    have hcomap_int : IntegrableOn (fun z : ℂˣ ↦ ‖(z : ℂ) - 1‖⁻¹)
        {z : ℂˣ | ‖(z : ℂ) - 1‖ ≤ δ} (volume.comap Units.val) := by
      have hsub : Units.val ⁻¹' Metric.closedBall (1 : ℂ) δ = {z : ℂˣ | ‖(z : ℂ) - 1‖ ≤ δ} := by
        ext z; simp [Metric.mem_closedBall, dist_eq_norm]
      rw [← hsub, ← integrable_indicator_iff
        (Metric.isClosed_closedBall.measurableSet.preimage hemb.measurable)]
      have hcomp : (Metric.closedBall (1 : ℂ) δ).indicator (fun z : ℂ ↦ ‖z - 1‖⁻¹) ∘ Units.val =
          (Units.val ⁻¹' Metric.closedBall (1 : ℂ) δ).indicator (fun z : ℂˣ ↦ ‖(z : ℂ) - 1‖⁻¹) := by
        ext z; by_cases hz : (z : ℂ) ∈ Metric.closedBall (1 : ℂ) δ <;> simp [hz]
      rw [← hcomp]
      have hint_ind := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        hShift_int
      have hmap : (volume.comap (Units.val : ℂˣ → ℂ)).map Units.val =
          volume.restrict (Set.range (Units.val : ℂˣ → ℂ)) := by
        ext t ht
        rw [Measure.map_apply hemb.measurable ht, Measure.restrict_apply ht, hemb.comap_apply,
          Set.image_preimage_eq_inter_range]
      exact hemb.integrable_map_iff.mp (by rw [hmap]; exact hint_ind.restrict)
    have hmeasB : MeasurableSet {z : ℂˣ | ‖(z : ℂ) - 1‖ ≤ δ} :=
      (isClosed_le (Units.continuous_val.sub continuous_const).norm continuous_const).measurableSet
    have hmeas_d : Measurable fun z : ℂˣ ↦ ENNReal.ofReal (‖(z : ℂ)‖ ^ 2)⁻¹ :=
      (((continuous_norm.comp Units.continuous_val).pow 2).measurable.inv).ennreal_ofReal
    rw [mulVolume, Complex.finrank_real_complex, IntegrableOn, restrict_withDensity hmeasB,
      integrable_withDensity_iff_integrable_smul' hmeas_d
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hcomap_int.const_mul (4 : ℝ)).mono'
      ((hmeas_d.ennreal_toReal.smul
        ((Units.continuous_val.sub continuous_const).norm.measurable.inv)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hmeasB] with z hz
    have h1 : 1 - ‖(z : ℂ)‖ ≤ ‖(z : ℂ) - 1‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) (z : ℂ)
    have hz_ge : (1 / 2 : ℝ) ≤ ‖(z : ℂ)‖ := by linarith [show ‖(z : ℂ) - 1‖ ≤ δ from hz]
    have hdens : (‖(z : ℂ)‖ ^ 2)⁻¹ ≤ 4 :=
      (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by nlinarith)
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_right hdens (inv_nonneg.mpr (norm_nonneg _))

/-- Pointwise bound `| |x|_w^{1/2} - 1 | ≤ ‖x - 1‖`. -/
private lemma abs_archNorm_rpow_half_sub_one_le (w : InfinitePlace K) (x : w.Completion) :
    |archNorm w x ^ (1 / 2 : ℝ) - 1| ≤ ‖x - 1‖ := by
  by_cases hw : w.IsReal
  · rw [archNorm_of_isReal hw, ← Real.sqrt_eq_rpow]
    have hmul : |Real.sqrt ‖x‖ - 1| * (Real.sqrt ‖x‖ + 1) = |‖x‖ - 1| := by
      rw [← abs_of_pos (by linarith [Real.sqrt_nonneg ‖x‖] : 0 < Real.sqrt ‖x‖ + 1), ← abs_mul]
      congr 1; nlinarith [Real.sq_sqrt (norm_nonneg x)]
    calc |Real.sqrt ‖x‖ - 1|
        ≤ |Real.sqrt ‖x‖ - 1| * (Real.sqrt ‖x‖ + 1) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg ‖x‖])
      _ = |‖x‖ - 1| := hmul
      _ ≤ ‖x - 1‖ := by simpa using abs_norm_sub_norm_le x 1
  · rw [archNorm_of_isComplex (not_isReal_iff_isComplex.mp hw), ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg x)]
    norm_num; simpa using abs_norm_sub_norm_le x 1

/-- Pointwise bound on `archWeilIntegrand` inside `{u | ‖u - 1‖ ≤ δ}` (`0 < δ ≤ 1/2`). -/
private lemma norm_archWeilIntegrand_le_near (w : InfinitePlace K) {α₀ : w.Completionˣ → ℝ}
    {φ : w.Completionˣ → ℂ} {δ L M : ℝ} (hδ : δ ≤ 1 / 2) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hφ1_le : ‖φ 1‖ ≤ M)
    (hlip : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ →
      ‖φ u - φ 1‖ ≤ L * ‖(u : w.Completion) - 1‖)
    (hα₁ : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ → α₀ u = 1)
    {u : w.Completionˣ} (hu : ‖(u : w.Completion) - 1‖ ≤ δ) (hu1 : u ≠ 1) :
    ‖archWeilIntegrand w α₀ φ u‖ ≤
      (3 / 2 * L + M) * (‖(u : w.Completion) - 1‖ ^ (w.mult - 1))⁻¹ := by
  have hu_le : ‖(u : w.Completion)‖ ≤ 3 / 2 := by
    have h1 : ‖(u : w.Completion)‖ - 1 ≤ ‖(u : w.Completion) - 1‖ := by
      simpa using norm_sub_norm_le (u : w.Completion) 1
    linarith
  have harch_half : archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    by_cases hw : w.IsReal
    · rw [archNorm_of_isReal hw, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hu_le).trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    · rw [archNorm_of_isComplex (not_isReal_iff_isComplex.mp hw), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]; norm_num; exact hu_le
  have hnum : ‖φ u * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
      φ 1 * (α₀ u : ℂ)‖ ≤ (3 / 2 * L + M) * ‖(u : w.Completion) - 1‖ := by
    rw [hα₁ u hu, Complex.ofReal_one, mul_one]
    have hsplit : φ u * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ) - φ 1 =
        (φ u - φ 1) * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ) +
        φ 1 * (((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) - 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [hsplit]
    calc ‖_‖ ≤ ‖(φ u - φ 1) * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ +
            ‖φ 1 * (((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) - 1 : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖φ u - φ 1‖ * archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) +
            ‖φ 1‖ * |archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) - 1| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (archNorm_nonneg w _) _), Real.norm_eq_abs]
      _ ≤ (L * ‖(u : w.Completion) - 1‖) * (3 / 2) + M * ‖(u : w.Completion) - 1‖ :=
          add_le_add (mul_le_mul (hlip u hu) harch_half
              (Real.rpow_nonneg (archNorm_nonneg w _) _) (by positivity))
            (mul_le_mul hφ1_le (abs_archNorm_rpow_half_sub_one_le w u) (abs_nonneg _) hM)
      _ = (3 / 2 * L + M) * ‖(u : w.Completion) - 1‖ := by ring
  have hpos : 0 < ‖(u : w.Completion) - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hu1 (Units.ext h))
  rw [archWeilIntegrand, norm_div, Complex.norm_real, Real.norm_of_nonneg (archNorm_nonneg w _),
    show archNorm w (1 - (u : w.Completion)) = ‖(u : w.Completion) - 1‖ ^ w.mult by
      rw [archNorm, norm_sub_rev]]
  have hden : ‖(u : w.Completion) - 1‖ ^ w.mult =
      ‖(u : w.Completion) - 1‖ * ‖(u : w.Completion) - 1‖ ^ (w.mult - 1) := by
    have h1 : 1 ≤ w.mult := Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_comm]
  rw [hden, div_mul_eq_div_div]
  calc _ ≤ ((3 / 2 * L + M) * ‖(u : w.Completion) - 1‖) / ‖(u : w.Completion) - 1‖ /
          ‖(u : w.Completion) - 1‖ ^ (w.mult - 1) := by gcongr
    _ = (3 / 2 * L + M) * (‖(u : w.Completion) - 1‖ ^ (w.mult - 1))⁻¹ := by
        rw [mul_div_cancel_right₀ _ hpos.ne', div_eq_mul_inv]

/-- Pointwise bound on `archWeilIntegrand` outside `{u | ‖u - 1‖ ≤ δ}`. -/
private lemma norm_archWeilIntegrand_le_far (w : InfinitePlace K) {α₀ : w.Completionˣ → ℝ}
    {φ : w.Completionˣ → ℂ} {δ M : ℝ} (hδ0 : 0 < δ) (hM : 0 ≤ M)
    (hφ_bdd : ∀ u : w.Completionˣ, ‖φ u‖ ≤ M)
    {u : w.Completionˣ} (hu : δ < ‖(u : w.Completion) - 1‖) :
    ‖archWeilIntegrand w α₀ φ u‖ ≤
      M * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|) / δ ^ w.mult) := by
  rw [archWeilIntegrand, norm_div, Complex.norm_real, Real.norm_of_nonneg (archNorm_nonneg w _),
    show archNorm w (1 - (u : w.Completion)) = ‖(u : w.Completion) - 1‖ ^ w.mult by
      rw [archNorm, norm_sub_rev]]
  have hnum : ‖φ u * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
      φ 1 * (α₀ u : ℂ)‖ ≤ M * (archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|) := by
    calc ‖_‖ ≤ ‖φ u * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ +
            ‖φ 1 * (α₀ u : ℂ)‖ := norm_sub_le _ _
      _ = ‖φ u‖ * archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + ‖φ 1‖ * |α₀ u| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (archNorm_nonneg w _) _), Real.norm_eq_abs]
      _ ≤ M * archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + M * |α₀ u| :=
          add_le_add (mul_le_mul_of_nonneg_right (hφ_bdd u)
              (Real.rpow_nonneg (archNorm_nonneg w _) _))
            (mul_le_mul_of_nonneg_right (hφ_bdd 1) (abs_nonneg _))
      _ = M * (archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|) := by ring
  have hnn : 0 ≤ archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u| :=
    add_nonneg (Real.rpow_nonneg (archNorm_nonneg w _) _) (abs_nonneg _)
  calc ‖φ u * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ) -
          φ 1 * (α₀ u : ℂ)‖ / ‖(u : w.Completion) - 1‖ ^ w.mult
      ≤ (M * (archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|)) / δ ^ w.mult :=
        div_le_div₀ (mul_nonneg hM hnn) hnum (pow_pos hδ0 _)
          (pow_le_pow_left₀ hδ0.le hu.le w.mult)
    _ = M * ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|) / δ ^ w.mult) := by ring

/-- **Integrability of the archimedean Weil principal value integrand** on both real and complex
places for any multiplicative Haar measure `μ`, compactly supported continuous `φ` locally
Lipschitz at `1`, and bounded compactly supported measurable cutoff `α₀` equal to `1` near `1`. -/
theorem integrable_archWeilIntegrand (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ]
    (μ : Measure w.Completionˣ) [μ.IsHaarMeasure]
    {α₀ : w.Completionˣ → ℝ} {φ : w.Completionˣ → ℂ} {δ L M₀ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hL : 0 ≤ L)
    (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hlip : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ →
      ‖φ u - φ 1‖ ≤ L * ‖(u : w.Completion) - 1‖)
    (hα_meas : Measurable α₀) (hα_cs : HasCompactSupport α₀)
    (hα_bdd : ∀ u : w.Completionˣ, |α₀ u| ≤ M₀)
    (hα_one : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ → α₀ u = 1) :
    Integrable (archWeilIntegrand w α₀ φ) μ := by
  let B : Set w.Completionˣ := {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ}
  have hB_meas : MeasurableSet B :=
    (isClosed_le (Units.continuous_val.sub continuous_const).norm continuous_const).measurableSet
  have haesm : AEStronglyMeasurable (archWeilIntegrand w α₀ φ) μ := by
    unfold archWeilIntegrand
    have hm1 : Measurable fun u : w.Completionˣ ↦
        ((archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        (((continuous_norm.comp Units.continuous_val).pow w.mult).rpow_const
          (fun _ ↦ by right; norm_num)).measurable
    have hm2 : Measurable fun u : w.Completionˣ ↦
        ((archNorm w (1 - (u : w.Completion)) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_const.sub Units.continuous_val).norm.pow w.mult).measurable
    exact ((hφ_cont.measurable.mul hm1).sub
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hα_meas))).div hm2
      |>.aestronglyMeasurable
  have hB_int : IntegrableOn (archWeilIntegrand w α₀ φ) B μ := by
    refine ((integrableOn_inv_norm_sub_one_pow w μ hδ0 hδ).const_mul (3 / 2 * L + ‖φ 1‖)).mono'
      haesm.restrict ?_
    filter_upwards [ae_restrict_mem hB_meas, ae_ne_one_restrict w μ B] with u hu hu1
    exact norm_archWeilIntegrand_le_near w hδ hL (norm_nonneg _) le_rfl hlip hα_one hu hu1
  have hK_comp : IsCompact (tsupport φ ∪ tsupport α₀) := hφ_cs.union hα_cs
  obtain ⟨Mφ, hMφ⟩ := (hφ_cs.image hφ_cont.norm).bddAbove
  have hφ_bdd : ∀ u : w.Completionˣ, ‖φ u‖ ≤ max Mφ 0 := fun u ↦ by
    by_cases hu : u ∈ tsupport φ
    · exact (hMφ ⟨u, hu, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hu, norm_zero]; exact le_max_right _ _
  have hcont_arch : Continuous fun u : w.Completionˣ ↦
      archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) :=
    ((continuous_norm.comp Units.continuous_val).pow w.mult).rpow_const fun _ ↦ by right; norm_num
  obtain ⟨C₁, hC₁⟩ := (hK_comp.image hcont_arch).bddAbove
  set C := max Mφ 0 * ((max C₁ 0 + max M₀ 0) / δ ^ w.mult)
  have hBc_int : IntegrableOn (archWeilIntegrand w α₀ φ) Bᶜ μ := by
    have hind : IntegrableOn ((tsupport φ ∪ tsupport α₀).indicator fun _ ↦ C) Bᶜ μ :=
      ((integrable_indicator_iff hK_comp.isClosed.measurableSet).mpr
        (integrableOn_const (hs := hK_comp.measure_lt_top.ne))).integrableOn
    refine hind.mono' haesm.restrict ?_
    filter_upwards [ae_restrict_mem hB_meas.compl] with u hu
    by_cases huK : u ∈ tsupport φ ∪ tsupport α₀
    · rw [Set.indicator_of_mem huK]
      refine (norm_archWeilIntegrand_le_far w hδ0 (le_max_right _ _) hφ_bdd
        (lt_of_not_ge hu)).trans ?_
      dsimp only [C]
      gcongr
      · exact (hC₁ ⟨u, huK, rfl⟩).trans (le_max_left _ _)
      · exact (hα_bdd u).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem huK]
      have hφ0 : φ u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ huK (Or.inl h)
      have hα0 : α₀ u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ huK (Or.inr h)
      simp [archWeilIntegrand, hφ0, hα0]
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  exact hB_int.union hBc_int

/-- Additivity of `archWeilIntegral`. -/
theorem archWeilIntegral_add (w : InfinitePlace K) [MeasurableSpace w.Completionˣ]
    (α₀ : w.Completionˣ → ℝ) (μ : Measure w.Completionˣ)
    {φ₁ φ₂ : w.Completionˣ → ℂ}
    (h1 : Integrable (archWeilIntegrand w α₀ φ₁) μ)
    (h2 : Integrable (archWeilIntegrand w α₀ φ₂) μ) :
    archWeilIntegral w α₀ μ (φ₁ + φ₂) =
      archWeilIntegral w α₀ μ φ₁ + archWeilIntegral w α₀ μ φ₂ := by
  unfold archWeilIntegral; rw [← integral_add h1 h2]; congr 1; ext u
  simp only [archWeilIntegrand, Pi.add_apply]; ring

/-- Complex scalar homogeneity of `archWeilIntegral`. -/
theorem archWeilIntegral_smul (w : InfinitePlace K) [MeasurableSpace w.Completionˣ]
    (α₀ : w.Completionˣ → ℝ) (μ : Measure w.Completionˣ)
    (c : ℂ) (φ : w.Completionˣ → ℂ) :
    archWeilIntegral w α₀ μ (c • φ) = c * archWeilIntegral w α₀ μ φ := by
  unfold archWeilIntegral; rw [← integral_const_mul]; congr 1; ext u
  simp only [archWeilIntegrand, Pi.smul_apply, smul_eq_mul]; ring

/-- **Explicit continuity bound for `archWeilIntegral`**: linear bound in the local Lipschitz
constant `L` near `1` and the sup-norm `M`, with constants independent of `φ`. -/
theorem norm_archWeilIntegral_le (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ]
    (μ : Measure w.Completionˣ) [μ.IsHaarMeasure]
    {α₀ : w.Completionˣ → ℝ} {φ : w.Completionˣ → ℂ} {δ L M M₀ : ℝ}
    {Ksupp : Set w.Completionˣ} (hKsupp : IsCompact Ksupp)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ Ksupp)
    (hφ_bdd : ∀ u : w.Completionˣ, ‖φ u‖ ≤ M)
    (hlip : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ →
      ‖φ u - φ 1‖ ≤ L * ‖(u : w.Completion) - 1‖)
    (hα_meas : Measurable α₀) (hα_cs : HasCompactSupport α₀)
    (hα_bdd : ∀ u : w.Completionˣ, |α₀ u| ≤ M₀)
    (hα_one : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ → α₀ u = 1) :
    ‖archWeilIntegral w α₀ μ φ‖ ≤
      (3 / 2 * L + M) *
        (∫ u in {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ},
          (‖(u : w.Completion) - 1‖ ^ (w.mult - 1))⁻¹ ∂μ) +
      M * (∫ u in (Ksupp ∪ tsupport α₀) \ {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ},
          (archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|) / δ ^ w.mult ∂μ) := by
  let B : Set w.Completionˣ := {u : w.Completionˣ | ‖(u : w.Completion) - 1‖ ≤ δ}
  have hB_meas : MeasurableSet B :=
    (isClosed_le (Units.continuous_val.sub continuous_const).norm continuous_const).measurableSet
  have hint := integrable_archWeilIntegrand w μ hδ0 hδ hL hφ_cont
    (hKsupp.of_isClosed_subset (isClosed_tsupport φ) hφ_supp) hlip hα_meas hα_cs hα_bdd hα_one
  have hsplit : archWeilIntegral w α₀ μ φ =
      (∫ u in B, archWeilIntegrand w α₀ φ u ∂μ) + (∫ u in Bᶜ, archWeilIntegrand w α₀ φ u ∂μ) := by
    unfold archWeilIntegral; rw [← integral_add_compl hB_meas hint]
  have hnear : ‖∫ u in B, archWeilIntegrand w α₀ φ u ∂μ‖ ≤
      (3 / 2 * L + M) * ∫ u in B, (‖(u : w.Completion) - 1‖ ^ (w.mult - 1))⁻¹ ∂μ := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm.integrableOn
      ((integrableOn_inv_norm_sub_one_pow w μ hδ0 hδ).const_mul _) ?_)
    filter_upwards [ae_restrict_mem hB_meas, ae_ne_one_restrict w μ B] with u hu hu1
    exact norm_archWeilIntegrand_le_near w hδ hL hM (hφ_bdd 1) hlip hα_one hu hu1
  have hK_comp : IsCompact (Ksupp ∪ tsupport α₀) := hKsupp.union hα_cs
  have hfar_int : IntegrableOn
      (fun u : w.Completionˣ ↦
        (archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|) / δ ^ w.mult)
      ((Ksupp ∪ tsupport α₀) \ B) μ := by
    have h1 : IntegrableOn (fun u : w.Completionˣ ↦ archNorm w (u : w.Completion) ^ (1 / 2 : ℝ))
        (Ksupp ∪ tsupport α₀) μ :=
      (((continuous_norm.comp Units.continuous_val).pow w.mult).rpow_const fun _ ↦ by
        right; norm_num).continuousOn.integrableOn_compact hK_comp
    have h2 : IntegrableOn (fun u : w.Completionˣ ↦ |α₀ u|) (Ksupp ∪ tsupport α₀) μ := by
      refine (integrableOn_const (C := max M₀ 0) (hs := hK_comp.measure_lt_top.ne)).mono'
        (continuous_abs.measurable.comp hα_meas).aestronglyMeasurable.restrict ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact (hα_bdd u).trans (le_max_left _ _)
    exact IntegrableOn.mono_set (show IntegrableOn _ (Ksupp ∪ tsupport α₀) μ from
      (h1.add h2).div_const (δ ^ w.mult)) Set.sdiff_subset
  have hrestrict : ∫ u in Bᶜ, archWeilIntegrand w α₀ φ u ∂μ =
      ∫ u in (Ksupp ∪ tsupport α₀) \ B, archWeilIntegrand w α₀ φ u ∂μ := by
    rw [← integral_indicator hB_meas.compl,
      ← integral_indicator (hK_comp.isClosed.measurableSet.diff hB_meas)]
    congr 1; ext u
    by_cases huB : u ∈ B
    · simp [huB]
    · by_cases huK : u ∈ Ksupp ∪ tsupport α₀
      · simp [huB, huK]
      · have hφ0 : φ u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ huK (Or.inl (hφ_supp h))
        have hα0 : α₀ u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ huK (Or.inr h)
        simp [huB, huK, archWeilIntegrand, hφ0, hα0]
  have hfar : ‖∫ u in Bᶜ, archWeilIntegrand w α₀ φ u ∂μ‖ ≤
      M * ∫ u in (Ksupp ∪ tsupport α₀) \ B,
        (archNorm w (u : w.Completion) ^ (1 / 2 : ℝ) + |α₀ u|) / δ ^ w.mult ∂μ := by
    rw [hrestrict, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm.integrableOn
      (hfar_int.const_mul M) ?_)
    filter_upwards [ae_restrict_mem (hK_comp.isClosed.measurableSet.diff hB_meas)] with u hu
    exact norm_archWeilIntegrand_le_far w hδ0 hM hφ_bdd (lt_of_not_ge hu.2)
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hnear hfar)

/-- **Change of cutoff identity**: changing the archimedean cutoff from `α₀` to `α₁` shifts
`archWeilIntegral` by a fixed constant (independent of `φ`) times `φ 1`. -/
theorem archWeilIntegral_change_cutoff (w : InfinitePlace K)
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ]
    (μ : Measure w.Completionˣ) [μ.IsHaarMeasure]
    {α₀ α₁ : w.Completionˣ → ℝ} {φ : w.Completionˣ → ℂ} {δ L M₀ M₁ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hL : 0 ≤ L)
    (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hlip : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ →
      ‖φ u - φ 1‖ ≤ L * ‖(u : w.Completion) - 1‖)
    (hα₀_meas : Measurable α₀) (hα₀_cs : HasCompactSupport α₀)
    (hα₀_bdd : ∀ u : w.Completionˣ, |α₀ u| ≤ M₀)
    (hα₀_one : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ → α₀ u = 1)
    (hα₁_meas : Measurable α₁) (hα₁_cs : HasCompactSupport α₁)
    (hα₁_bdd : ∀ u : w.Completionˣ, |α₁ u| ≤ M₁)
    (hα₁_one : ∀ u : w.Completionˣ, ‖(u : w.Completion) - 1‖ ≤ δ → α₁ u = 1) :
    archWeilIntegral w α₀ μ φ - archWeilIntegral w α₁ μ φ =
      φ 1 * ((∫ u, (α₁ u - α₀ u) / archNorm w (1 - (u : w.Completion)) ∂μ : ℝ) : ℂ) := by
  have hint0 := integrable_archWeilIntegrand w μ hδ0 hδ hL hφ_cont hφ_cs hlip
    hα₀_meas hα₀_cs hα₀_bdd hα₀_one
  have hint1 := integrable_archWeilIntegrand w μ hδ0 hδ hL hφ_cont hφ_cs hlip
    hα₁_meas hα₁_cs hα₁_bdd hα₁_one
  unfold archWeilIntegral
  rw [← integral_sub hint0 hint1]
  have hfun : (fun u : w.Completionˣ ↦
      archWeilIntegrand w α₀ φ u - archWeilIntegrand w α₁ φ u) =
      fun u : w.Completionˣ ↦
        φ 1 * (((α₁ u - α₀ u) / archNorm w (1 - (u : w.Completion)) : ℝ) : ℂ) := by
    ext u; simp only [archWeilIntegrand]; push_cast; ring
  rw [hfun, integral_const_mul]
  congr 1
  exact integral_ofReal (𝕜 := ℂ)

end Archimedean

/-! ## Section 2: Concrete real-place witness over `ℚ` -/

section RatWitness

/-- Concrete witness over `ℚ`: at the unique real place `Rat.infinitePlace`, the archimedean
normalizing constant is `2`, `archNorm` is the ordinary norm, and `ℚ_∞ˣ → C_ℚ` is a closed
embedding. -/
theorem rat_real_place_witness :
    archWeilConst Rat.infinitePlace = 2 ∧
      (∀ x : Rat.infinitePlace.Completion, archNorm Rat.infinitePlace x = ‖x‖) ∧
      IsClosedEmbedding (IdeleClassGroup.ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace) :=
  ⟨archWeilConst_of_isReal Rat.isReal_infinitePlace,
   fun x ↦ archNorm_of_isReal Rat.isReal_infinitePlace x,
   isClosedEmbedding_ofCompletion_ideleClass Rat.infinitePlace⟩

end RatWitness

end NumberTheory.HeckeAnalytic
