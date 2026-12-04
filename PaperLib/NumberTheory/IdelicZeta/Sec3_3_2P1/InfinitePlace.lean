/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ComplexFourier
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.ModulatedGroup
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RealZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RhoFactor
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.NumberTheory.NumberField.Global.Places.Connected
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Archimedean Completions: Schwartz Spaces, Tamagawa Measures, and Local $\rho$-Factors

This module develops the canonical local-field infrastructure on the completion $F_v$ of a number
field (or arbitrary field) $F$ at an archimedean place $v : \mathrm{InfinitePlace}\ F$:

1. **Canonical real normed vector space structure on $F_v$**: induced by the canonical real
   embedding `NumberField.InfinitePlace.Completion.ofReal v : ℝ →+* v.Completion`, yielding
   explicit $\mathbb{R}$-linear isometries $F_v \simeq_{\ell i} \mathbb{R}$ (when $v$ is real)
   and $F_v \simeq_{\ell i} \mathbb{C}$ (when $v$ is complex), together with continuous
   $\mathbb{C}$-linear Schwartz-space equivalences
   $\mathcal{S}(F_v, \mathbb{C}) \simeq \mathcal{S}(\mathbb{R}, \mathbb{C})$ and
   $\mathcal{S}(F_v, \mathbb{C}) \simeq \mathcal{S}(\mathbb{C}, \mathbb{C})$.
2. **Multiplicative Tamagawa Haar measure on $F_v^\times$**: transported from $\mathbb{R}^\times$
   and $\mathbb{C}^\times$ with left-multiplication invariance (`Measure.IsMulLeftInvariant`).
3. **Self-dual local Fourier transform on $\mathcal{S}(F_v, \mathbb{C})$**: matching
   $\mathcal{F}^{-1}$ at real places and Tate's complex Fourier transform at complex places,
   satisfying double-Fourier reflection $\widehat{\widehat{f}}(x) = f(-x)$.
4. **Classification of quasi-characters $\Omega(F_v^\times)$ and local $\rho$-factor $\rho_v(c)$**:
   unique connected-component parametrization of $\Omega(F_v^\times)$, duality $\hat{c}$, positive
   half-plane characterization, and exact simple-pole loci and closed-form residues of $\rho_v$
   at every real and complex archimedean place.

## Main definitions

* `NumberField.IdelicZeta.completionLinearIsometryEquivReal`,
  `completionLinearIsometryEquivComplex`: canonical $\mathbb{R}$-linear isometries of $F_v$ with
  $\mathbb{R}$ and $\mathbb{C}$.
* `NumberField.IdelicZeta.schwartzEquivReal`, `schwartzEquivComplex`: canonical $\mathbb{C}$-linear
  homeomorphisms of $\mathcal{S}(F_v, \mathbb{C})$ with $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and
  $\mathcal{S}(\mathbb{C}, \mathbb{C})$.
* `NumberField.IdelicZeta.infinitePlaceMulTamagawaMeasure`: the multiplicative Tamagawa Haar
  measure $\mu_v$ on $F_v^\times$.
* `NumberField.IdelicZeta.infinitePlaceFourier`: the self-dual local Fourier transform on
  $\mathcal{S}(F_v, \mathbb{C})$.
* `NumberField.IdelicZeta.realPlaceQuasiChar`, `complexPlaceQuasiChar`,
  `infinitePlaceRealEvenPoleChar`, `infinitePlaceRealOddPoleChar`,
  `infinitePlaceComplexPoleChar`: component and pole quasi-characters on $F_v^\times$.
* `NumberField.IdelicZeta.rhoInfinitePlace`: the local Tate $\rho$-factor $\rho_v(c)$ on
  $\Omega(F_v^\times)$.

## Main results

* `NumberField.IdelicZeta.isMulLeftInvariant_infinitePlaceMulTamagawaMeasure`: left-invariance of
  $\mu_v$ on $F_v^\times$.
* `NumberField.IdelicZeta.existsUnique_realPlaceQuasiChar`,
  `existsUnique_complexPlaceQuasiChar`: unique parametrization of $\Omega(F_v^\times)$.
* `NumberField.IdelicZeta.meromorphicOrderAt_rhoInfinitePlace_realEven_eq_neg_one_iff`,
  `meromorphicOrderAt_rhoInfinitePlace_realOdd_eq_neg_one_iff`,
  `meromorphicOrderAt_rhoInfinitePlace_complex_eq_neg_one_iff`: exact pole classification of
  $\rho_v$.
* `NumberField.IdelicZeta.residue_rhoInfinitePlace_realEven`,
  `residue_rhoInfinitePlace_realOdd`, `residue_rhoInfinitePlace_complex`: exact residues of
  $\rho_v$.
-/

public section
noncomputable section

open Complex MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion TauCeti.Contour
open scoped FourierTransform NNReal SchwartzMap

namespace NumberField.IdelicZeta

open PaperLib.IdelicZeta

/-! ### Canonical Real Normed Space Structure and Linear Isometries on `v.Completion` -/

/-- Canonical `ℝ`-algebra structure on an archimedean completion `v.Completion` induced by
`NumberField.InfinitePlace.Completion.ofReal v : ℝ →+* v.Completion`. -/
scoped instance instAlgebraRealInfinitePlaceCompletion {K : Type*} [Field K]
    (v : InfinitePlace K) : Algebra ℝ v.Completion :=
  (Completion.ofReal v).toAlgebra

/-- Scalar multiplication by `r : ℝ` on `v.Completion` equals multiplication by `ofReal v r`. -/
theorem smul_eq_ofReal_mul {K : Type*} [Field K] (v : InfinitePlace K) (r : ℝ)
    (x : v.Completion) : r • x = Completion.ofReal v r * x := by
  rfl

/-- Canonical `NormedSpace ℝ v.Completion` instance on an archimedean completion. -/
scoped instance instNormedSpaceRealInfinitePlaceCompletion {K : Type*} [Field K]
    (v : InfinitePlace K) : NormedSpace ℝ v.Completion where
  norm_smul_le r x := by
    rw [smul_eq_ofReal_mul, norm_mul, Completion.norm_ofReal, Real.norm_eq_abs]

/-- Canonical `ℝ`-linear isometry `v.Completion ≃ₗᵢ[ℝ] ℝ` at a real infinite place `v`. -/
def completionLinearIsometryEquivReal {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal) :
    v.Completion ≃ₗᵢ[ℝ] ℝ where
  toEquiv := (ringEquivRealOfIsReal hv).toEquiv
  map_add' := map_add (ringEquivRealOfIsReal hv)
  map_smul' r x := by
    change ringEquivRealOfIsReal hv (Completion.ofReal v r * x) = r * ringEquivRealOfIsReal hv x
    rw [map_mul, ringEquivRealOfIsReal_apply, extensionEmbeddingOfIsReal_ofReal hv r]
  norm_map' x := by
    change ‖isometryEquivRealOfIsReal hv x‖ = ‖x‖
    exact (isometryEquivRealOfIsReal hv).isometry.norm_map_of_map_zero
      (map_zero (ringEquivRealOfIsReal hv)) x

/-- Evaluating `completionLinearIsometryEquivReal hv` at `x` gives `ringEquivRealOfIsReal hv x`. -/
@[simp]
theorem completionLinearIsometryEquivReal_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (x : v.Completion) :
    completionLinearIsometryEquivReal hv x = ringEquivRealOfIsReal hv x := by
  rfl

/-- Evaluating `(completionLinearIsometryEquivReal hv).symm` at `r` gives
`(ringEquivRealOfIsReal hv).symm r`. -/
@[simp]
theorem completionLinearIsometryEquivReal_symm_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (r : ℝ) :
    (completionLinearIsometryEquivReal hv).symm r = (ringEquivRealOfIsReal hv).symm r := by
  rfl

/-- Canonical `ℝ`-linear isometry `v.Completion ≃ₗᵢ[ℝ] ℂ` at a complex infinite place `v`. -/
def completionLinearIsometryEquivComplex {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) : v.Completion ≃ₗᵢ[ℝ] ℂ where
  toEquiv := (ringEquivComplexOfIsComplex hv).toEquiv
  map_add' := map_add (ringEquivComplexOfIsComplex hv)
  map_smul' r x := by
    change ringEquivComplexOfIsComplex hv (Completion.ofReal v r * x) =
      r • ringEquivComplexOfIsComplex hv x
    rw [map_mul, ringEquivComplexOfIsComplex_apply, extensionEmbedding_ofReal v r,
      Complex.real_smul]
  norm_map' x := by
    change ‖isometryEquivComplexOfIsComplex hv x‖ = ‖x‖
    exact (isometryEquivComplexOfIsComplex hv).isometry.norm_map_of_map_zero
      (map_zero (ringEquivComplexOfIsComplex hv)) x

/-- Evaluating `completionLinearIsometryEquivComplex hv` at `x` gives
`ringEquivComplexOfIsComplex hv x`. -/
@[simp]
theorem completionLinearIsometryEquivComplex_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (x : v.Completion) :
    completionLinearIsometryEquivComplex hv x = ringEquivComplexOfIsComplex hv x := by
  rfl

/-- Evaluating `(completionLinearIsometryEquivComplex hv).symm` at `z` gives
`(ringEquivComplexOfIsComplex hv).symm z`. -/
@[simp]
theorem completionLinearIsometryEquivComplex_symm_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (z : ℂ) :
    (completionLinearIsometryEquivComplex hv).symm z = (ringEquivComplexOfIsComplex hv).symm z := by
  rfl

/-! ### Canonical Schwartz Space Equivalences on `v.Completion` -/

/-- Continuous `ℂ`-linear equivalence `𝓢(v.Completion, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ)` at a real place `v`. -/
def schwartzEquivReal {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal) :
    𝓢(v.Completion, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (completionLinearIsometryEquivReal hv).symm.toContinuousLinearEquiv)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (completionLinearIsometryEquivReal hv).toContinuousLinearEquiv)
    (fun f ↦ by
      ext x
      exact congrArg f ((ringEquivRealOfIsReal hv).symm_apply_apply x))
    (fun g ↦ by
      ext x
      exact congrArg g ((ringEquivRealOfIsReal hv).apply_symm_apply x))

/-- Evaluating `schwartzEquivReal hv f` at `x : ℝ` gives
`f ((ringEquivRealOfIsReal hv).symm x)`. -/
@[simp]
theorem schwartzEquivReal_apply {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal)
    (f : 𝓢(v.Completion, ℂ)) (x : ℝ) :
    schwartzEquivReal hv f x = f ((ringEquivRealOfIsReal hv).symm x) := by
  rfl

/-- Evaluating `(schwartzEquivReal hv).symm g` at `x : v.Completion` gives
`g (ringEquivRealOfIsReal hv x)`. -/
@[simp]
theorem schwartzEquivReal_symm_apply {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal)
    (g : 𝓢(ℝ, ℂ)) (x : v.Completion) :
    (schwartzEquivReal hv).symm g x = g (ringEquivRealOfIsReal hv x) := by
  rfl

/-- `schwartzEquivReal hv` acts as `SchwartzMap.compCLMOfContinuousLinearEquiv` along
`(completionLinearIsometryEquivReal hv).symm`. -/
theorem schwartzEquivReal_eq_compCLM {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal)
    (f : 𝓢(v.Completion, ℂ)) :
    schwartzEquivReal hv f =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (completionLinearIsometryEquivReal hv).symm.toContinuousLinearEquiv f := by
  rfl

/-- Continuous `ℂ`-linear equivalence `𝓢(v.Completion, ℂ) ≃L[ℂ] 𝓢(ℂ, ℂ)` at a complex place `v`. -/
def schwartzEquivComplex {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsComplex) :
    𝓢(v.Completion, ℂ) ≃L[ℂ] 𝓢(ℂ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (completionLinearIsometryEquivComplex hv).symm.toContinuousLinearEquiv)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (completionLinearIsometryEquivComplex hv).toContinuousLinearEquiv)
    (fun f ↦ by
      ext x
      exact congrArg f ((ringEquivComplexOfIsComplex hv).symm_apply_apply x))
    (fun g ↦ by
      ext z
      exact congrArg g ((ringEquivComplexOfIsComplex hv).apply_symm_apply z))

/-- Evaluating `schwartzEquivComplex hv f` at `z : ℂ` gives
`f ((ringEquivComplexOfIsComplex hv).symm z)`. -/
@[simp]
theorem schwartzEquivComplex_apply {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsComplex)
    (f : 𝓢(v.Completion, ℂ)) (z : ℂ) :
    schwartzEquivComplex hv f z = f ((ringEquivComplexOfIsComplex hv).symm z) := by
  rfl

/-- Evaluating `(schwartzEquivComplex hv).symm g` at `x : v.Completion` gives
`g (ringEquivComplexOfIsComplex hv x)`. -/
@[simp]
theorem schwartzEquivComplex_symm_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (g : 𝓢(ℂ, ℂ)) (x : v.Completion) :
    (schwartzEquivComplex hv).symm g x = g (ringEquivComplexOfIsComplex hv x) := by
  rfl

/-! ### Multiplicative Tamagawa Haar Measure on `v.Completionˣ` -/

/-- Borel measurable space on `v.Completion` induced by its topology. -/
scoped instance instMeasurableSpaceInfinitePlaceCompletion {K : Type*} [Field K]
    (v : InfinitePlace K) : MeasurableSpace v.Completion :=
  borel v.Completion

/-- `BorelSpace` instance for `v.Completion`. -/
scoped instance instBorelSpaceInfinitePlaceCompletion {K : Type*} [Field K]
    (v : InfinitePlace K) : BorelSpace v.Completion :=
  ⟨rfl⟩

/-- `BorelSpace` instance for `v.Completionˣ` compatible with Mathlib's
`Units.instMeasurableSpace`. -/
scoped instance instBorelSpaceUnitsInfinitePlace {K : Type*} [Field K]
    (v : InfinitePlace K) : BorelSpace v.Completionˣ := ⟨by
  change MeasurableSpace.comap (Units.val : v.Completionˣ → v.Completion) inferInstance =
    borel v.Completionˣ
  rw [BorelSpace.measurable_eq (α := v.Completion), ← borel_comap,
    Units.isEmbedding_val₀.eq_induced]⟩

/-- Continuous multiplicative isomorphism `v.Completionˣ ≃ₜ* ℝˣ` at a real place `v`. -/
def unitsContinuousMulEquivReal {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal) :
    v.Completionˣ ≃ₜ* ℝˣ :=
  Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal hv)

/-- Underlying field-value compatibility of `unitsContinuousMulEquivReal`. -/
@[simp]
theorem coe_unitsContinuousMulEquivReal_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (u : v.Completionˣ) :
    ((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ) =
      ringEquivRealOfIsReal hv (u : v.Completion) := by
  rw [unitsContinuousMulEquivReal, ringEquivRealOfIsReal_apply]
  exact continuousMulEquivRealOfIsReal_apply hv (u : v.Completion)

/-- Underlying field-value compatibility of `(unitsContinuousMulEquivReal hv).symm`. -/
@[simp]
theorem coe_unitsContinuousMulEquivReal_symm_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (x : ℝˣ) :
    (((unitsContinuousMulEquivReal hv).symm x : v.Completionˣ) : v.Completion) =
      (ringEquivRealOfIsReal hv).symm (x : ℝ) := by
  apply (ringEquivRealOfIsReal hv).injective
  rw [RingEquiv.apply_symm_apply, ← coe_unitsContinuousMulEquivReal_apply hv,
    ContinuousMulEquiv.apply_symm_apply]

/-- Continuous multiplicative isomorphism `v.Completionˣ ≃ₜ* ℂˣ` at a complex place `v`. -/
def unitsContinuousMulEquivComplex {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsComplex) :
    v.Completionˣ ≃ₜ* ℂˣ :=
  Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex hv)

/-- Underlying field-value compatibility of `unitsContinuousMulEquivComplex`. -/
@[simp]
theorem coe_unitsContinuousMulEquivComplex_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (u : v.Completionˣ) :
    ((unitsContinuousMulEquivComplex hv u : ℂˣ) : ℂ) =
      ringEquivComplexOfIsComplex hv (u : v.Completion) := by
  rw [unitsContinuousMulEquivComplex, ringEquivComplexOfIsComplex_apply]
  exact continuousMulEquivComplexOfIsComplex_apply hv (u : v.Completion)

/-- Underlying field-value compatibility of `(unitsContinuousMulEquivComplex hv).symm`. -/
@[simp]
theorem coe_unitsContinuousMulEquivComplex_symm_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (z : ℂˣ) :
    (((unitsContinuousMulEquivComplex hv).symm z : v.Completionˣ) : v.Completion) =
      (ringEquivComplexOfIsComplex hv).symm (z : ℂ) := by
  apply (ringEquivComplexOfIsComplex hv).injective
  rw [RingEquiv.apply_symm_apply, ← coe_unitsContinuousMulEquivComplex_apply hv,
    ContinuousMulEquiv.apply_symm_apply]

/-- Helper: pushing a left-invariant Borel measure forward along a continuous group isomorphism
yields a left-invariant Borel measure. -/
private theorem isMulLeftInvariant_map_continuousMulEquiv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ContinuousMul G] [ContinuousMul H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (e : G ≃ₜ* H) (μ : Measure G) [Measure.IsMulLeftInvariant μ] :
    Measure.IsMulLeftInvariant (μ.map (e : G → H)) := by
  refine ⟨fun a ↦ ?_⟩
  have hmeas_e : Measurable (e : G → H) := e.continuous.measurable
  have hmeas_aH : Measurable (fun h : H ↦ a * h) := (continuous_const.mul continuous_id).measurable
  have hmeas_aG : Measurable (fun g : G ↦ e.symm a * g) :=
    (continuous_const.mul continuous_id).measurable
  have hcomp : (fun h : H ↦ a * h) ∘ (e : G → H) = (e : G → H) ∘ (fun g : G ↦ e.symm a * g) := by
    ext g
    simp [map_mul]
  rw [Measure.map_map hmeas_aH hmeas_e, hcomp, ← Measure.map_map hmeas_e hmeas_aG,
    map_mul_left_eq_self μ (e.symm a)]

/-- The local multiplicative Tamagawa Haar measure `μ_v` on `v.Completionˣ`: transported from
`realMulTamagawaMeasure` (`dx / |x|`) at real places and `complexMulTamagawaMeasure`
(`2 dx dy / ‖z‖²`) at complex places. -/
def infinitePlaceMulTamagawaMeasure {K : Type*} [Field K] (v : InfinitePlace K) :
    Measure v.Completionˣ := by
  classical
  exact if hv : v.IsReal then
    realMulTamagawaMeasure.map (unitsContinuousMulEquivReal hv).symm
  else
    complexMulTamagawaMeasure.map
      (unitsContinuousMulEquivComplex (not_isReal_iff_isComplex.mp hv)).symm

/-- At a real place `v`, `infinitePlaceMulTamagawaMeasure v` is the pushforward of
`realMulTamagawaMeasure`. -/
theorem infinitePlaceMulTamagawaMeasure_of_isReal {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) :
    infinitePlaceMulTamagawaMeasure v =
      realMulTamagawaMeasure.map (unitsContinuousMulEquivReal hv).symm := by
  classical
  simp [infinitePlaceMulTamagawaMeasure, hv]

/-- At a complex place `v`, `infinitePlaceMulTamagawaMeasure v` is the pushforward of
`complexMulTamagawaMeasure`. -/
theorem infinitePlaceMulTamagawaMeasure_of_isComplex {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) :
    infinitePlaceMulTamagawaMeasure v =
      complexMulTamagawaMeasure.map (unitsContinuousMulEquivComplex hv).symm := by
  classical
  have hnr : ¬ v.IsReal := not_isReal_iff_isComplex.mpr hv
  simp [infinitePlaceMulTamagawaMeasure, hnr]

/-- `infinitePlaceMulTamagawaMeasure v` is a left-multiplication invariant Haar measure on
`v.Completionˣ`. -/
instance isMulLeftInvariant_infinitePlaceMulTamagawaMeasure {K : Type*} [Field K]
    (v : InfinitePlace K) : Measure.IsMulLeftInvariant (infinitePlaceMulTamagawaMeasure v) := by
  by_cases hv : v.IsReal
  · rw [infinitePlaceMulTamagawaMeasure_of_isReal hv]
    exact isMulLeftInvariant_map_continuousMulEquiv (unitsContinuousMulEquivReal hv).symm
      realMulTamagawaMeasure
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    rw [infinitePlaceMulTamagawaMeasure_of_isComplex hvc]
    exact isMulLeftInvariant_map_continuousMulEquiv (unitsContinuousMulEquivComplex hvc).symm
      complexMulTamagawaMeasure

/-- Integrating against `infinitePlaceMulTamagawaMeasure v` at a real place reduces to
`realMulTamagawaMeasure`. -/
theorem integral_infinitePlaceMulTamagawaMeasure_of_isReal {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (F : v.Completionˣ → ℂ) :
    ∫ u : v.Completionˣ, F u ∂infinitePlaceMulTamagawaMeasure v =
      ∫ x : ℝˣ, F ((unitsContinuousMulEquivReal hv).symm x) ∂realMulTamagawaMeasure := by
  rw [infinitePlaceMulTamagawaMeasure_of_isReal hv]
  have hemb : MeasurableEmbedding ((unitsContinuousMulEquivReal hv).symm : ℝˣ → v.Completionˣ) :=
    (unitsContinuousMulEquivReal hv).symm.toHomeomorph.measurableEmbedding
  exact hemb.integral_map (g := F)

/-- Integrating against `infinitePlaceMulTamagawaMeasure v` at a complex place reduces to
`complexMulTamagawaMeasure`. -/
theorem integral_infinitePlaceMulTamagawaMeasure_of_isComplex {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (F : v.Completionˣ → ℂ) :
    ∫ u : v.Completionˣ, F u ∂infinitePlaceMulTamagawaMeasure v =
      ∫ z : ℂˣ, F ((unitsContinuousMulEquivComplex hv).symm z) ∂complexMulTamagawaMeasure := by
  rw [infinitePlaceMulTamagawaMeasure_of_isComplex hv]
  have hemb : MeasurableEmbedding ((unitsContinuousMulEquivComplex hv).symm : ℂˣ → v.Completionˣ) :=
    (unitsContinuousMulEquivComplex hv).symm.toHomeomorph.measurableEmbedding
  exact hemb.integral_map (g := F)

/-! ### Self-Dual Local Fourier Transform on `𝓢(v.Completion, ℂ)` -/

/-- The self-dual local Fourier transform `f ↦ f̂` on `𝓢(v.Completion, ℂ)`: transported from
`𝓕⁻` at real places and `complexFourier` at complex places. -/
def infinitePlaceFourier {K : Type*} [Field K] (v : InfinitePlace K) :
    𝓢(v.Completion, ℂ) →L[ℂ] 𝓢(v.Completion, ℂ) := by
  classical
  exact if hv : v.IsReal then
    (schwartzEquivReal hv).symm.toContinuousLinearMap.comp
      ((FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, ℂ)).comp
        (schwartzEquivReal hv).toContinuousLinearMap)
  else
    let hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    (schwartzEquivComplex hvc).symm.toContinuousLinearMap.comp
      (complexFourier.comp (schwartzEquivComplex hvc).toContinuousLinearMap)

/-- At a real place `v`, `schwartzEquivReal hv` intertwines `infinitePlaceFourier v` with `𝓕⁻`. -/
@[simp]
theorem schwartzEquivReal_infinitePlaceFourier {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (f : 𝓢(v.Completion, ℂ)) :
    schwartzEquivReal hv (infinitePlaceFourier v f) = 𝓕⁻ (schwartzEquivReal hv f) := by
  classical
  simp [infinitePlaceFourier, hv]

/-- At a complex place `v`, `schwartzEquivComplex hv` intertwines `infinitePlaceFourier v` with
`complexFourier`. -/
@[simp]
theorem schwartzEquivComplex_infinitePlaceFourier {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (f : 𝓢(v.Completion, ℂ)) :
    schwartzEquivComplex hv (infinitePlaceFourier v f) =
      complexFourier (schwartzEquivComplex hv f) := by
  classical
  have hnr : ¬ v.IsReal := not_isReal_iff_isComplex.mpr hv
  simp [infinitePlaceFourier, hnr]

/-- Fourier inversion on `𝓢(v.Completion, ℂ)`: applying `infinitePlaceFourier v` twice reflects
the argument, `f̂̂(x) = f(-x)`. -/
theorem infinitePlaceFourier_infinitePlaceFourier_apply {K : Type*} [Field K] (v : InfinitePlace K)
    (f : 𝓢(v.Completion, ℂ)) (x : v.Completion) :
    infinitePlaceFourier v (infinitePlaceFourier v f) x = f (-x) := by
  by_cases hv : v.IsReal
  · have h1 := congrArg (fun φ : 𝓢(ℝ, ℂ) ↦ φ (ringEquivRealOfIsReal hv x))
      (schwartzEquivReal_infinitePlaceFourier hv (infinitePlaceFourier v f))
    rw [schwartzEquivReal_infinitePlaceFourier hv f, schwartzEquivReal_apply,
      RingEquiv.symm_apply_apply] at h1
    rw [h1, SchwartzMap.fourierInv_apply_eq_fourier_neg,
      FourierTransform.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)),
      schwartzEquivReal_apply, map_neg, RingEquiv.symm_apply_apply]
  · have hvc : v.IsComplex := not_isReal_iff_isComplex.mp hv
    have h1 := congrArg (fun φ : 𝓢(ℂ, ℂ) ↦ φ (ringEquivComplexOfIsComplex hvc x))
      (schwartzEquivComplex_infinitePlaceFourier hvc (infinitePlaceFourier v f))
    rw [schwartzEquivComplex_infinitePlaceFourier hvc f, schwartzEquivComplex_apply,
      RingEquiv.symm_apply_apply] at h1
    rw [h1, complexFourier_complexFourier_apply, schwartzEquivComplex_apply, map_neg,
      RingEquiv.symm_apply_apply]

/-! ### Quasi-Characters and Local $\rho$-Factor on `Ω(v.Completionˣ)` -/

/-- The quasi-character `x ↦ |x|_v ^ s * sgn(x) ^ ε` on `v.Completionˣ` at a real place `v`. -/
def realPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal) (ε : ZMod 2)
    (s : ℂ) : QuasiCharacter v.Completionˣ :=
  (TauCeti.realUnitsCharacter s ε).comp (unitsContinuousMulEquivReal hv)

/-- Evaluating `realPlaceQuasiChar hv ε s` at `u : v.Completionˣ` transports to `ℝˣ`. -/
@[simp]
theorem realPlaceQuasiChar_apply {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal)
    (ε : ZMod 2) (s : ℂ) (u : v.Completionˣ) :
    realPlaceQuasiChar hv ε s u =
      TauCeti.realUnitsCharacter s ε (unitsContinuousMulEquivReal hv u) := by
  rfl

/-- **Classification of `Ω(v.Completionˣ)` at a real place `v`**: every continuous quasi-character
`c : v.Completionˣ →ₜ* ℂˣ` is uniquely of the form `realPlaceQuasiChar hv ε s`. -/
theorem existsUnique_realPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal)
    (c : QuasiCharacter v.Completionˣ) :
    ∃! p : ZMod 2 × ℂ, c = realPlaceQuasiChar hv p.1 p.2 := by
  let cℝ : QuasiCharacter ℝˣ := c.comp (unitsContinuousMulEquivReal hv).symm
  obtain ⟨s, ε, hc⟩ := TauCeti.exists_eq_realUnitsCharacter cℝ
  refine ⟨(ε, s), ?_, ?_⟩
  · ext u
    have hu := congrArg (fun f : QuasiCharacter ℝˣ ↦ (f (unitsContinuousMulEquivReal hv u) : ℂ)) hc
    simpa [cℝ, realPlaceQuasiChar] using hu
  · rintro ⟨ε', s'⟩ h'
    have heq : TauCeti.realUnitsCharacter s' ε' = TauCeti.realUnitsCharacter s ε := by
      ext x
      have hx := congrArg (fun f : QuasiCharacter v.Completionˣ ↦
        (f ((unitsContinuousMulEquivReal hv).symm x) : ℂ)) h'
      have hx' := congrArg (fun f : QuasiCharacter ℝˣ ↦ (f x : ℂ)) hc
      simpa [cℝ, realPlaceQuasiChar] using hx.symm.trans hx'
    obtain ⟨hs, hε⟩ := TauCeti.realUnitsCharacter_inj.mp heq
    exact Prod.ext hε hs

/-- Helper: norm compatibility of `unitsContinuousMulEquivReal hv`. -/
private lemma norm_units_eq_abs_unitsContinuousMulEquivReal {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (u : v.Completionˣ) :
    ‖(u : v.Completion)‖ = |((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ)| := by
  rw [coe_unitsContinuousMulEquivReal_apply, ringEquivRealOfIsReal_apply,
    ← isometryEquivRealOfIsReal_apply hv, ← Real.norm_eq_abs]
  exact ((isometryEquivRealOfIsReal hv).isometry.norm_map_of_map_zero
    (map_zero (ringEquivRealOfIsReal hv)) (u : v.Completion)).symm

/-- The dual of `realPlaceQuasiChar hv ε s` under `realModulatedGroupInfinitePlace v` is
`realPlaceQuasiChar hv ε (1 - s)`. -/
@[simp]
theorem dualQuasiChar_realPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (ε : ZMod 2) (s : ℂ) :
    (realModulatedGroupInfinitePlace v).dualQuasiChar (realPlaceQuasiChar hv ε s) =
      realPlaceQuasiChar hv ε (1 - s) := by
  ext u
  rw [ModulatedGroup.coe_dualQuasiChar_apply, realModulatedGroupInfinitePlace_norm_apply,
    realPlaceQuasiChar_apply, realPlaceQuasiChar_apply]
  have hnorm : ((‖(u : v.Completion)‖₊ ^ v.mult : ℝ≥0) : ℝ) =
      |((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ)| := by
    rw [NNReal.coe_pow, coe_nnNorm, hv.mult_eq_one, pow_one]
    exact norm_units_eq_abs_unitsContinuousMulEquivReal hv u
  rw [hnorm]
  have hdual := congrArg
    (fun f : QuasiCharacter ℝˣ ↦ (f (unitsContinuousMulEquivReal hv u) : ℂ))
    (dualQuasiChar_realUnitsCharacter s ε)
  rw [ModulatedGroup.coe_dualQuasiChar_apply, realModulatedGroupReal_norm_apply] at hdual
  exact hdual

/-- `realPlaceQuasiChar hv ε s` lies in the positive half-plane `Ω(F_vˣ)_{>0}` iff `0 < s.re`. -/
@[simp]
theorem isPositiveHalfPlane_realPlaceQuasiChar_iff {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (ε : ZMod 2) (s : ℂ) :
    (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane (realPlaceQuasiChar hv ε s) ↔
      0 < s.re := by
  let M := realModulatedGroupInfinitePlace v
  have hdecomp : realPlaceQuasiChar hv ε s =
      M.componentChar (M.componentUnitary (realPlaceQuasiChar hv ε s)) s := by
    let incl : M.normOneSubgroup →ₜ* v.Completionˣ :=
      ⟨M.normOneSubgroup.subtype, continuous_subtype_val⟩
    let ω : QuasiCharacter M.normOneSubgroup := (realPlaceQuasiChar hv ε s).comp incl
    suffices h : realPlaceQuasiChar hv ε s = M.componentChar ω s by
      have hω : M.componentUnitary (realPlaceQuasiChar hv ε s) = ω := by
        rw [h, M.componentUnitary_componentChar]
      rwa [hω]
    ext u
    rw [M.coe_componentChar_apply, realPlaceQuasiChar_apply]
    have hnorm : ((M.norm u : ℝ≥0) : ℝ) = |((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ)| := by
      rw [show ((M.norm u : ℝ≥0) : ℝ) = ((‖(u : v.Completion)‖₊ ^ v.mult : ℝ≥0) : ℝ) from
        congrArg NNReal.toReal (realModulatedGroupInfinitePlace_norm_apply v u)]
      rw [NNReal.coe_pow, coe_nnNorm, hv.mult_eq_one, pow_one]
      exact norm_units_eq_abs_unitsContinuousMulEquivReal hv u
    have hproj : ((unitsContinuousMulEquivReal hv (M.normOneProj u : v.Completionˣ) : ℝˣ) : ℝ) =
        ((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ) *
          |((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ)|⁻¹ := by
      rw [M.coe_normOneProj_apply, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      congr 2
      rw [coe_unitsContinuousMulEquivReal_apply, realModulatedGroupInfinitePlace_sectionHom,
        coe_completionNormSection, ringEquivRealOfIsReal_apply,
        extensionEmbeddingOfIsReal_ofReal hv, hv.mult_eq_one]
      simp [hnorm]
    have hsign_eq : SignType.sign ((unitsContinuousMulEquivReal hv (M.normOneProj u : v.Completionˣ)
        : ℝˣ) : ℝ) = SignType.sign ((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ) := by
      rw [hproj, sign_mul,
        sign_pos (inv_pos.mpr (abs_pos.mpr (unitsContinuousMulEquivReal hv u).ne_zero)), mul_one]
    have habs_one :
        |((unitsContinuousMulEquivReal hv (M.normOneProj u : v.Completionˣ) : ℝˣ) : ℝ)| = 1 := by
      rw [hproj, abs_mul, abs_inv, abs_abs,
        mul_inv_cancel₀ (abs_ne_zero.mpr (unitsContinuousMulEquivReal hv u).ne_zero)]
    have hω_eval : (ω (M.normOneProj u) : ℂ) =
        (SignType.sign ((unitsContinuousMulEquivReal hv u : ℝˣ) : ℝ) : ℂ) ^ ε.val := by
      change (realPlaceQuasiChar hv ε s (M.normOneProj u : v.Completionˣ) : ℂ) = _
      rw [realPlaceQuasiChar_apply, TauCeti.coe_realUnitsCharacter_apply, habs_one, hsign_eq,
        ofReal_one, one_cpow, one_mul]
    rw [hω_eval, hnorm, TauCeti.coe_realUnitsCharacter_apply]
    ring
  rw [hdecomp, M.isPositiveHalfPlane_componentChar_iff]

/-- The quasi-character `z ↦ (z / |z|)^r * |z|_v ^ s` on `v.Completionˣ` at a complex place `v`. -/
def complexPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsComplex) (r : ℤ)
    (s : ℂ) : QuasiCharacter v.Completionˣ :=
  (complexPlaceChar r s).comp (unitsContinuousMulEquivComplex hv)

/-- Evaluating `complexPlaceQuasiChar hv r s` at `u : v.Completionˣ` transports to `ℂˣ`. -/
@[simp]
theorem complexPlaceQuasiChar_apply {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsComplex)
    (r : ℤ) (s : ℂ) (u : v.Completionˣ) :
    complexPlaceQuasiChar hv r s u =
      complexPlaceChar r s (unitsContinuousMulEquivComplex hv u) := by
  rfl

/-- **Classification of `Ω(v.Completionˣ)` at a complex place `v`**: every continuous
quasi-character `c : v.Completionˣ →ₜ* ℂˣ` is uniquely of the form
`complexPlaceQuasiChar hv r s`. -/
theorem existsUnique_complexPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (c : QuasiCharacter v.Completionˣ) :
    ∃! p : ℤ × ℂ, c = complexPlaceQuasiChar hv p.1 p.2 := by
  let cℂ : QuasiCharacter ℂˣ := c.comp (unitsContinuousMulEquivComplex hv).symm
  obtain ⟨s₂, r, hc⟩ := TauCeti.exists_eq_complexUnitsCharacter cℂ
  refine ⟨(r, s₂ / 2), ?_, ?_⟩
  · ext u
    have hu := congrArg (fun f : QuasiCharacter ℂˣ ↦ (f (unitsContinuousMulEquivComplex hv u) : ℂ))
      hc
    have hs2 : 2 * (s₂ / 2) = s₂ := by ring
    rw [complexPlaceQuasiChar_apply, coe_complexPlaceChar_apply, hs2]
    simpa [cℂ, TauCeti.coe_complexUnitsCharacter_apply] using hu
  · rintro ⟨r', s'⟩ h'
    have heq : TauCeti.complexUnitsCharacter (2 * s') r' = TauCeti.complexUnitsCharacter s₂ r := by
      ext z
      have hz := congrArg (fun f : QuasiCharacter v.Completionˣ ↦
        (f ((unitsContinuousMulEquivComplex hv).symm z) : ℂ)) h'
      have hz' := congrArg (fun f : QuasiCharacter ℂˣ ↦ (f z : ℂ)) hc
      rw [complexPlaceQuasiChar_apply, ContinuousMulEquiv.apply_symm_apply,
        coe_complexPlaceChar_apply] at hz
      simpa [cℂ, TauCeti.coe_complexUnitsCharacter_apply] using hz.symm.trans hz'
    obtain ⟨hs, hr⟩ := TauCeti.complexUnitsCharacter_inj.mp heq
    refine Prod.ext hr ?_
    linear_combination hs / 2

/-- Helper: norm compatibility of `unitsContinuousMulEquivComplex hv`. -/
private lemma norm_units_eq_norm_unitsContinuousMulEquivComplex {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (u : v.Completionˣ) :
    ‖(u : v.Completion)‖ = ‖((unitsContinuousMulEquivComplex hv u : ℂˣ) : ℂ)‖ := by
  rw [coe_unitsContinuousMulEquivComplex_apply, ringEquivComplexOfIsComplex_apply,
    ← isometryEquivComplexOfIsComplex_apply hv]
  exact ((isometryEquivComplexOfIsComplex hv).isometry.norm_map_of_map_zero
    (map_zero (ringEquivComplexOfIsComplex hv)) (u : v.Completion)).symm

/-- The dual of `complexPlaceQuasiChar hv r s` under `realModulatedGroupInfinitePlace v` is
`complexPlaceQuasiChar hv (-r) (1 - s)`. -/
@[simp]
theorem dualQuasiChar_complexPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    (realModulatedGroupInfinitePlace v).dualQuasiChar (complexPlaceQuasiChar hv r s) =
      complexPlaceQuasiChar hv (-r) (1 - s) := by
  ext u
  rw [ModulatedGroup.coe_dualQuasiChar_apply, realModulatedGroupInfinitePlace_norm_apply,
    complexPlaceQuasiChar_apply, complexPlaceQuasiChar_apply]
  have hnorm : ((‖(u : v.Completion)‖₊ ^ v.mult : ℝ≥0) : ℝ) =
      ‖((unitsContinuousMulEquivComplex hv u : ℂˣ) : ℂ)‖ ^ 2 := by
    rw [NNReal.coe_pow, coe_nnNorm, hv.mult_eq_two,
      norm_units_eq_norm_unitsContinuousMulEquivComplex hv u]
  rw [hnorm]
  have hdual := congrArg
    (fun f : QuasiCharacter ℂˣ ↦ (f (unitsContinuousMulEquivComplex hv u) : ℂ))
    (dualQuasiChar_complexPlaceChar r s)
  rw [ModulatedGroup.coe_dualQuasiChar_apply, realModulatedGroupComplex_norm_apply] at hdual
  exact hdual

/-- `complexPlaceQuasiChar hv r s` lies in the positive half-plane `Ω(F_vˣ)_{>0}` iff `0 < s.re`. -/
@[simp]
theorem isPositiveHalfPlane_complexPlaceQuasiChar_iff {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    (realModulatedGroupInfinitePlace v).IsPositiveHalfPlane (complexPlaceQuasiChar hv r s) ↔
      0 < s.re := by
  let M := realModulatedGroupInfinitePlace v
  have hdecomp : complexPlaceQuasiChar hv r s =
      M.componentChar (M.componentUnitary (complexPlaceQuasiChar hv r s)) s := by
    let incl : M.normOneSubgroup →ₜ* v.Completionˣ :=
      ⟨M.normOneSubgroup.subtype, continuous_subtype_val⟩
    let ω : QuasiCharacter M.normOneSubgroup := (complexPlaceQuasiChar hv r s).comp incl
    suffices h : complexPlaceQuasiChar hv r s = M.componentChar ω s by
      have hω : M.componentUnitary (complexPlaceQuasiChar hv r s) = ω := by
        rw [h, M.componentUnitary_componentChar]
      rwa [hω]
    ext u
    rw [M.coe_componentChar_apply, complexPlaceQuasiChar_apply]
    set z : ℂ := ((unitsContinuousMulEquivComplex hv u : ℂˣ) : ℂ)
    have hz_ne : z ≠ 0 := (unitsContinuousMulEquivComplex hv u).ne_zero
    have hnorm_u : ‖(u : v.Completion)‖ = ‖z‖ :=
      norm_units_eq_norm_unitsContinuousMulEquivComplex hv u
    have hnorm : ((M.norm u : ℝ≥0) : ℝ) = ‖z‖ ^ 2 := by
      rw [show ((M.norm u : ℝ≥0) : ℝ) = ((‖(u : v.Completion)‖₊ ^ v.mult : ℝ≥0) : ℝ) from
        congrArg NNReal.toReal (realModulatedGroupInfinitePlace_norm_apply v u)]
      rw [NNReal.coe_pow, coe_nnNorm, hv.mult_eq_two, hnorm_u]
    have hsec : ((unitsContinuousMulEquivComplex hv (M.sectionHom (M.norm u)) : ℂˣ) : ℂ) =
        (‖z‖ : ℂ) := by
      rw [coe_unitsContinuousMulEquivComplex_apply, realModulatedGroupInfinitePlace_sectionHom,
        coe_completionNormSection, ringEquivComplexOfIsComplex_apply, extensionEmbedding_ofReal v]
      congr 1
      rw [hv.mult_eq_two, NNReal.coe_rpow, hnorm, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg z)]
      norm_num
    have hproj : ((unitsContinuousMulEquivComplex hv (M.normOneProj u : v.Completionˣ) : ℂˣ) : ℂ) =
        z / (‖z‖ : ℂ) := by
      rw [M.coe_normOneProj_apply, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        hsec, div_eq_mul_inv]
    have hproj_norm : ‖((unitsContinuousMulEquivComplex hv (M.normOneProj u : v.Completionˣ) : ℂˣ)
        : ℂ)‖ = 1 := by
      rw [hproj, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz_ne)]
    have hcpow : (((‖z‖ ^ 2 : ℝ) : ℂ) ^ s) = (‖z‖ : ℂ) ^ (2 * s) := by
      have hzn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
      rw [ofReal_pow, sq, Complex.mul_cpow_ofReal_nonneg (norm_nonneg z) (norm_nonneg z),
        ← Complex.cpow_add _ _ hzn, two_mul]
    have hω_eval : (ω (M.normOneProj u) : ℂ) = (z / (‖z‖ : ℂ)) ^ r := by
      change (complexPlaceQuasiChar hv r s (M.normOneProj u : v.Completionˣ) : ℂ) = _
      rw [complexPlaceQuasiChar_apply, coe_complexPlaceChar_apply, hproj_norm, hproj, ofReal_one,
        one_cpow, one_mul, div_one]
    rw [hω_eval, hnorm, hcpow, coe_complexPlaceChar_apply]
    ring
  rw [hdecomp, M.isPositiveHalfPlane_componentChar_iff]

/-- Even real pole quasi-character `c_{0, 2k}` on `v.Completionˣ` (`|x|_v ^ (-2k)`). -/
def infinitePlaceRealEvenPoleChar {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal)
    (k : ℕ) : QuasiCharacter v.Completionˣ :=
  realPlaceQuasiChar hv 0 (-((2 * k : ℕ) : ℂ))

/-- Unfolding formula for `infinitePlaceRealEvenPoleChar`. -/
theorem infinitePlaceRealEvenPoleChar_def {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) :
    infinitePlaceRealEvenPoleChar hv k = realPlaceQuasiChar hv 0 (-((2 * k : ℕ) : ℂ)) := by
  rfl

/-- Odd real pole quasi-character `c_{1, 2k}` on `v.Completionˣ` (`sgn(x) |x|_v ^ (-2k - 1)`). -/
def infinitePlaceRealOddPoleChar {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsReal)
    (k : ℕ) : QuasiCharacter v.Completionˣ :=
  realPlaceQuasiChar hv 1 (-((2 * k + 1 : ℕ) : ℂ))

/-- Unfolding formula for `infinitePlaceRealOddPoleChar`. -/
theorem infinitePlaceRealOddPoleChar_def {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) :
    infinitePlaceRealOddPoleChar hv k = realPlaceQuasiChar hv 1 (-((2 * k + 1 : ℕ) : ℂ)) := by
  rfl

/-- Complex pole quasi-character `c_{r, m}` on `v.Completionˣ` (`χ_r |z|_v ^ (-|r|/2 - m)`). -/
def infinitePlaceComplexPoleChar {K : Type*} [Field K] {v : InfinitePlace K} (hv : v.IsComplex)
    (r : ℤ) (m : ℕ) : QuasiCharacter v.Completionˣ :=
  complexPlaceQuasiChar hv r (-(r.natAbs : ℂ) / 2 - (m : ℂ))

/-- Unfolding formula for `infinitePlaceComplexPoleChar`. -/
theorem infinitePlaceComplexPoleChar_def {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (m : ℕ) :
    infinitePlaceComplexPoleChar hv r m =
      complexPlaceQuasiChar hv r (-(r.natAbs : ℂ) / 2 - (m : ℂ)) := by
  rfl

/-- The local Tate $\rho$-factor $\rho_v(c)$ defined on all of $\Omega(F_v^\times)$ for an
archimedean place $v$ of a field $K$. -/
def rhoInfinitePlace {K : Type*} [Field K] (v : InfinitePlace K)
    (c : QuasiCharacter v.Completionˣ) : ℂ := by
  classical
  exact if hv : v.IsReal then
    let p := (existsUnique_realPlaceQuasiChar hv c).choose
    rhoReal p.1 p.2
  else
    let hvc := not_isReal_iff_isComplex.mp hv
    let p := (existsUnique_complexPlaceQuasiChar hvc c).choose
    rhoComplex p.1 p.2

/-- Evaluating `rhoInfinitePlace v` on `realPlaceQuasiChar hv ε s` gives `rhoReal ε s`. -/
@[simp]
theorem rhoInfinitePlace_realPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (ε : ZMod 2) (s : ℂ) :
    rhoInfinitePlace v (realPlaceQuasiChar hv ε s) = rhoReal ε s := by
  classical
  simp only [rhoInfinitePlace, hv, ↓reduceDIte]
  have huniq := (existsUnique_realPlaceQuasiChar hv (realPlaceQuasiChar hv ε s)).choose_spec.2
    (ε, s) rfl
  rw [← huniq]

/-- Evaluating `rhoInfinitePlace v` on `complexPlaceQuasiChar hv r s` gives `rhoComplex r s`. -/
@[simp]
theorem rhoInfinitePlace_complexPlaceQuasiChar {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    rhoInfinitePlace v (complexPlaceQuasiChar hv r s) = rhoComplex r s := by
  classical
  have hnr : ¬ v.IsReal := not_isReal_iff_isComplex.mpr hv
  simp only [rhoInfinitePlace, hnr, ↓reduceDIte]
  have huniq := (existsUnique_complexPlaceQuasiChar hv (complexPlaceQuasiChar hv r s)).choose_spec.2
    (r, s) rfl
  rw [← huniq]

/-- At a complex place `v`, `rhoInfinitePlace v` is invariant under replacing `r` by `-r`
(corresponding to swapping the two complex conjugate embeddings defining `v`). -/
theorem rhoInfinitePlace_complexPlaceQuasiChar_neg {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    rhoInfinitePlace v (complexPlaceQuasiChar hv (-r) s) =
      rhoInfinitePlace v (complexPlaceQuasiChar hv r s) := by
  rw [rhoInfinitePlace_complexPlaceQuasiChar, rhoInfinitePlace_complexPlaceQuasiChar,
    rhoComplex_neg]

/-- Exact simple-pole classification of `rhoInfinitePlace v` on the even real component
`Ω(F_vˣ)(1)`. -/
theorem meromorphicOrderAt_rhoInfinitePlace_realEven_eq_neg_one_iff {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (s : ℂ) :
    meromorphicOrderAt (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 0 z)) s = -1 ↔
      ∃ k : ℕ, s = -((2 * k : ℕ) : ℂ) := by
  have hfun : (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 0 z)) = rhoRealEven :=
    funext fun z ↦ by rw [rhoInfinitePlace_realPlaceQuasiChar, rhoReal_zero]
  rw [hfun, meromorphicOrderAt_rhoRealEven_eq_neg_one_iff]

/-- Exact simple-pole classification of `rhoInfinitePlace v` on the odd real component
`Ω(F_vˣ)(sgn)`. -/
theorem meromorphicOrderAt_rhoInfinitePlace_realOdd_eq_neg_one_iff {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (s : ℂ) :
    meromorphicOrderAt (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 1 z)) s = -1 ↔
      ∃ k : ℕ, s = -((2 * k + 1 : ℕ) : ℂ) := by
  have hfun : (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 1 z)) = rhoRealOdd :=
    funext fun z ↦ by rw [rhoInfinitePlace_realPlaceQuasiChar, rhoReal_one]
  rw [hfun, meromorphicOrderAt_rhoRealOdd_eq_neg_one_iff]

/-- Exact simple-pole classification of `rhoInfinitePlace v` on the complex component
`Ω(F_vˣ)(χ_r)`. -/
theorem meromorphicOrderAt_rhoInfinitePlace_complex_eq_neg_one_iff {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsComplex) (r : ℤ) (s : ℂ) :
    meromorphicOrderAt (fun z ↦ rhoInfinitePlace v (complexPlaceQuasiChar hv r z)) s = -1 ↔
      ∃ m : ℕ, s = -(r.natAbs : ℂ) / 2 - (m : ℂ) := by
  have hfun : (fun z ↦ rhoInfinitePlace v (complexPlaceQuasiChar hv r z)) = rhoComplex r :=
    funext fun z ↦ rhoInfinitePlace_complexPlaceQuasiChar hv r z
  rw [hfun, meromorphicOrderAt_rhoComplex_eq_neg_one_iff]

/-- Closed-form residue of `rhoInfinitePlace v` at the even real pole `c_{0, 2k}`. -/
theorem residue_rhoInfinitePlace_realEven {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) :
    residue (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 0 z)) (-((2 * k : ℕ) : ℂ)) =
      (2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k /
        ((2 * k).factorial : ℂ) := by
  have hfun : (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 0 z)) = rhoRealEven :=
    funext fun z ↦ by rw [rhoInfinitePlace_realPlaceQuasiChar, rhoReal_zero]
  rw [hfun, residue_rhoRealEven_neg_two_mul]

/-- Closed-form residue of `rhoInfinitePlace v` at the odd real pole `c_{1, 2k}`. -/
theorem residue_rhoInfinitePlace_realOdd {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (k : ℕ) :
    residue (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 1 z)) (-((2 * k + 1 : ℕ) : ℂ)) =
      -I * ((2 : ℂ) ^ (2 * k + 2) * (Real.pi : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ k /
        ((2 * k + 1).factorial : ℂ)) := by
  have hfun : (fun z ↦ rhoInfinitePlace v (realPlaceQuasiChar hv 1 z)) = rhoRealOdd :=
    funext fun z ↦ by rw [rhoInfinitePlace_realPlaceQuasiChar, rhoReal_one]
  rw [hfun, residue_rhoRealOdd_neg_two_mul_sub_one]

/-- Closed-form residue of `rhoInfinitePlace v` at the complex pole `c_{r, m}`. -/
theorem residue_rhoInfinitePlace_complex {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (r : ℤ) (m : ℕ) :
    residue (fun z ↦ rhoInfinitePlace v (complexPlaceQuasiChar hv r z))
        (-(r.natAbs : ℂ) / 2 - (m : ℂ)) =
      (-I) ^ r.natAbs * (2 * Real.pi : ℂ) ^ (1 + r.natAbs + 2 * m) *
        ((-1 : ℂ) ^ m / (Gamma ((1 + r.natAbs + m : ℕ) : ℂ) * (m.factorial : ℂ))) := by
  have hfun : (fun z ↦ rhoInfinitePlace v (complexPlaceQuasiChar hv r z)) = rhoComplex r :=
    funext fun z ↦ rhoInfinitePlace_complexPlaceQuasiChar hv r z
  rw [hfun, residue_rhoComplex_neg_half_abs_sub]

end NumberField.IdelicZeta
