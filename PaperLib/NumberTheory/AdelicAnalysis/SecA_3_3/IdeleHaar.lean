/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.FundamentalDomain
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.IdeleTopology
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.ModulatedHaar
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.PosRealHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Canonical multiplicative Haar measure on the ideles and Tate's volume formula

This module constructs the canonical Borel multiplicative Haar measure on the idele group
`IdeleGroup (𝓞 K) K` of a number field `K` and computes the exact covolume of the compact
norm-one idele class group `IdeleClassGroup.normOne K` (Tate's volume formula).

## Normalization

Under the topological group isomorphism
`IdeleGroup (𝓞 K) K ≃ₜ* (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ`,
the canonical Haar measure `ideleMulHaar K` is the product of:

1. **Archimedean factor `infiniteIdeleMulHaar K`**: transported from `(mixedSpace K)ˣ` (an open
   subset of the Minkowski mixed space `ℝ^r₁ × ℂ^r₂`), where the multiplicative Haar measure is
   `mixedUnitsMulHaar K = ((volume : Measure (mixedSpace K)).withDensity (|·|_∞⁻¹)).comap Units.val`
   scaled by `2 ^ nrComplexPlaces K`. Because Lebesgue measure on `ℂ` is `dx dy` while the
   normalized complex Haar measure in Tate's thesis is `2 dx dy = |d(z)|`, the scaling factor
   `2 ^ nrComplexPlaces K` ensures that `mixedSpace K` carries the standard product of real
   Lebesgue measures `dx` and complex measures `2 dx dy`.
2. **Nonarchimedean factor `finiteIdeleMulHaar K`**: the unique Haar measure on the locally compact
   finite idele group `(FiniteAdeleRing (𝓞 K) K)ˣ` normalized so that the compact open subgroup
   `FiniteAdeleRing.integralUnits (𝓞 K) K` (`∏_{v < ∞} 𝒪_vˣ`) has measure `1`.

## Exact volume computation

Pulling back the shell `[1, T] · E_K¹` along `canonicalIdeleNormSection K` for any `T ≥ 1`:
* The finite component of `s([1, T]) · baseNormOneCell K` is `FiniteAdeleRing.integralUnits`, which
  has `finiteIdeleMulHaar K`-measure `1`.
* The infinite component in `mixedSpace K` is
  `{x ∈ unitMixedDomain K | 1 ≤ mixedEmbedding.norm x ≤ T}`.
* Integrating `(mixedEmbedding.norm x)⁻¹` over this cone shell via the layercake formula and the
  dilation law
  `volume (unitMixedDomain K ∩ {norm ≤ r}) = r * volume (unitMixedDomain K ∩ {norm ≤ 1})`
  yields `log T * volume (unitMixedDomain K ∩ {norm ≤ 1})`.
* Summing over the `classNumber K` pairwise disjoint translates by `classGroupNormOneRep K c`
  (each preserving the Haar measure) and multiplying by `2 ^ nrComplexPlaces K` gives:
  ```
  ideleMulHaar K (s([1, T]) · E_K¹) =
    log T * (2 ^ r₁ * (2π) ^ r₂ * R_K * h_K / w_K).
  ```
* Dividing by `Real.sqrt |discr K|` gives the Tamagawa-normalized Haar measure
  `tamagawaIdeleHaar K`, for which the covolume of `C_K¹` is precisely `dedekindZeta_residue K`.

## Main definitions

* `NumberField.IdeleClassHaar.mixedUnitsMulHaar`: multiplicative Haar measure on `(mixedSpace K)ˣ`.
* `NumberField.IdeleClassHaar.infiniteIdeleMulHaar`: canonical multiplicative Haar measure on
  `(InfiniteAdeleRing K)ˣ` (`∏_{w real} |dx_w|/|x_w| × ∏_{w complex} 2|dx_w dy_w|/|x_w|²`).
* `NumberField.IdeleClassHaar.finiteIdeleMulHaar`: canonical multiplicative Haar measure on
  `(FiniteAdeleRing (𝓞 K) K)ˣ` giving mass `1` to `FiniteAdeleRing.integralUnits (𝓞 K) K`.
* `NumberField.IdeleClassHaar.ideleMulHaar`: the product multiplicative Haar measure on
  `IdeleGroup (𝓞 K) K`.
* `NumberField.IdeleClassHaar.tamagawaIdeleHaar`: `(|d_K|⁻¹/²) • ideleMulHaar K`, whose norm-one
  idele class covolume is `NumberField.dedekindZeta_residue K`.

## Main results

* `NumberField.IdeleClassHaar.ideleMulHaar_canonicalSection_Icc_mul_fundamentalDomain`:
  for every `T : ℝ≥0ˣ` with `1 ≤ T`,
  `ideleMulHaar K ((canonicalIdeleNormSection K '' Set.Icc 1 T) * E_K¹) =`
  `ENNReal.ofReal (Real.log T) * ENNReal.ofReal (2 ^ r₁ * (2π) ^ r₂ * R_K * h_K / w_K)`.
* `NumberField.IdeleClassHaar.inducedNormOneHaar_ideleMulHaar_fundamentalDomain`:
  the induced norm-one Haar measure of `normOneIdeleFundamentalDomain K` equals
  `2 ^ r₁ * (2π) ^ r₂ * R_K * h_K / w_K`.
* `NumberField.IdeleClassHaar.inducedNormOneHaar_tamagawaIdeleHaar_fundamentalDomain`:
  under `tamagawaIdeleHaar K`, the induced norm-one Haar measure of `E_K¹` equals
  `ENNReal.ofReal (NumberField.dedekindZeta_residue K)`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory MeasureTheory.ModulatedHaar
  Measure NumberField NumberField.InfinitePlace NumberField.Units NumberField.mixedEmbedding Set
  TauCeti.GlobalNumberFields
open scoped Pointwise NumberField NNReal ENNReal

namespace NumberField.IdeleClassHaar

variable (K : Type*) [Field K] [NumberField K]

/-! ### Multiplicative Haar measure on `(mixedSpace K)ˣ` and `(InfiniteAdeleRing K)ˣ` -/

/-- The coercion `(mixedSpace K)ˣ → mixedSpace K` is an open embedding. -/
private theorem isOpenEmbedding_mixedSpace_units_val :
    Topology.IsOpenEmbedding (Units.val : (mixedSpace K)ˣ → mixedSpace K) := by
  let _ : Fintype {w : InfinitePlace K // IsReal w} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // IsComplex w} := Fintype.ofFinite _
  have h1 : Topology.IsOpenEmbedding
      (Units.val : ({w : InfinitePlace K // IsReal w} → ℝ)ˣ →
        ({w : InfinitePlace K // IsReal w} → ℝ)) := by
    have hcomp : (Units.val : ({w : InfinitePlace K // IsReal w} → ℝ)ˣ → _) =
        (fun f w ↦ (f w : ℝ)) ∘ (ContinuousMulEquiv.piUnits :
          ({w : InfinitePlace K // IsReal w} → ℝ)ˣ ≃ₜ*
            ((w : {w : InfinitePlace K // IsReal w}) → ℝˣ)) := by
      funext u
      rfl
    rw [hcomp]
    exact (Topology.IsOpenEmbedding.piMap fun _ ↦ Units.isOpenEmbedding_val (R := ℝ)).comp
      ContinuousMulEquiv.piUnits.toHomeomorph.isOpenEmbedding
  have h2 : Topology.IsOpenEmbedding
      (Units.val : ({w : InfinitePlace K // IsComplex w} → ℂ)ˣ →
        ({w : InfinitePlace K // IsComplex w} → ℂ)) := by
    have hcomp : (Units.val : ({w : InfinitePlace K // IsComplex w} → ℂ)ˣ → _) =
        (fun f w ↦ (f w : ℂ)) ∘ (ContinuousMulEquiv.piUnits :
          ({w : InfinitePlace K // IsComplex w} → ℂ)ˣ ≃ₜ*
            ((w : {w : InfinitePlace K // IsComplex w}) → ℂˣ)) := by
      funext u
      rfl
    rw [hcomp]
    exact (Topology.IsOpenEmbedding.piMap fun _ ↦ Units.isOpenEmbedding_val (R := ℂ)).comp
      ContinuousMulEquiv.piUnits.toHomeomorph.isOpenEmbedding
  have hprod : (Units.val : (mixedSpace K)ˣ → mixedSpace K) =
      Prod.map Units.val Units.val ∘ Homeomorph.prodUnits := by
    funext u
    rfl
  rw [hprod]
  exact (h1.prodMap h2).comp Homeomorph.prodUnits.isOpenEmbedding

/-- The Borel measurable space on `(mixedSpace K)ˣ` matches Mathlib's
`Units.instMeasurableSpace`. -/
theorem borelSpace_mixedSpace_units : BorelSpace (mixedSpace K)ˣ := by
  have hemb := isOpenEmbedding_mixedSpace_units_val K
  refine ⟨?_⟩
  rw [hemb.isEmbedding.isInducing.eq_induced, borel_comap]
  exact congrArg (MeasurableSpace.comap Units.val) (BorelSpace.measurable_eq (α := mixedSpace K))

/-- `(mixedSpace K)ˣ` is locally compact. -/
private theorem locallyCompactSpace_mixedSpace_units :
    LocallyCompactSpace (mixedSpace K)ˣ :=
  (isOpenEmbedding_mixedSpace_units_val K).locallyCompactSpace

/-- `(mixedSpace K)ˣ` is second-countable. -/
private theorem secondCountableTopology_mixedSpace_units :
    SecondCountableTopology (mixedSpace K)ˣ :=
  (isOpenEmbedding_mixedSpace_units_val K).isEmbedding.secondCountableTopology

/-- Every subset of `(mixedSpace K)ˣ` maps to a measurable subset of `mixedSpace K`. -/
private theorem measurableEmbedding_mixedSpace_units_val :
    MeasurableEmbedding (Units.val : (mixedSpace K)ˣ → mixedSpace K) := by
  have _ : BorelSpace (mixedSpace K)ˣ := borelSpace_mixedSpace_units K
  exact (isOpenEmbedding_mixedSpace_units_val K).measurableEmbedding

/-- The multiplicative Haar measure `|dx| / |x|_∞` on `(mixedSpace K)ˣ`, scaled by
`2 ^ nrComplexPlaces K` so each complex place carries `2 dx dy / |z|²`. -/
def mixedUnitsMulHaar : Measure (mixedSpace K)ˣ :=
  let _ : Fintype {w : InfinitePlace K // IsReal w} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // IsComplex w} := Fintype.ofFinite _
  ((2 : ℝ≥0∞) ^ nrComplexPlaces K) •
    ((volume : Measure (mixedSpace K)).withDensity
      (fun x ↦ ENNReal.ofReal (mixedEmbedding.norm x)⁻¹)).comap Units.val

/-- Evaluation of `mixedUnitsMulHaar K` on any measurable subset of `(mixedSpace K)ˣ`. -/
theorem mixedUnitsMulHaar_apply {s : Set (mixedSpace K)ˣ} (hs : MeasurableSet s)
    [hR : Fintype {w : InfinitePlace K // IsReal w}]
    [hC : Fintype {w : InfinitePlace K // IsComplex w}] :
    mixedUnitsMulHaar K s =
      ((2 : ℝ≥0∞) ^ nrComplexPlaces K) *
        ∫⁻ x in (Units.val '' s : Set (mixedSpace K)),
          ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ∂volume := by
  have hsubR : hR = Fintype.ofFinite _ := Subsingleton.elim _ _
  have hsubC : hC = Fintype.ofFinite _ := Subsingleton.elim _ _
  subst hsubR hsubC
  have hemb := measurableEmbedding_mixedSpace_units_val K
  have himg : MeasurableSet (Units.val '' s : Set (mixedSpace K)) :=
    hemb.measurableSet_image.mpr hs
  rw [mixedUnitsMulHaar, _root_.smul_apply, smul_eq_mul,
    Measure.comap_apply _ Units.val_injective (fun t ht ↦ hemb.measurableSet_image.mpr ht) _ hs,
    withDensity_apply _ himg]

/-- `mixedUnitsMulHaar K` is invariant under left multiplication in `(mixedSpace K)ˣ`. -/
instance instIsMulLeftInvariantMixedUnitsMulHaar :
    (mixedUnitsMulHaar K).IsMulLeftInvariant := by
  classical
  let _ : Fintype {w : InfinitePlace K // IsReal w} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // IsComplex w} := Fintype.ofFinite _
  have _ : BorelSpace (mixedSpace K)ˣ := borelSpace_mixedSpace_units K
  refine ⟨fun u ↦ ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_const_mul u) hs,
    mixedUnitsMulHaar_apply K (measurable_const_mul u hs),
    mixedUnitsMulHaar_apply K hs]
  congr 1
  have hu_norm_pos : 0 < mixedEmbedding.norm (u : mixedSpace K) :=
    lt_of_le_of_ne (mixedEmbedding.norm_nonneg _)
      (Ne.symm (TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp u.isUnit))
  have himg_eq :
      Units.val '' ((u * ·) ⁻¹' s) =
        (((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) * ·) '' (Units.val '' s) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(u * v : mixedSpace K), ⟨u * v, hv, rfl⟩, ?_⟩
      simp [← mul_assoc]
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨u⁻¹ * v, ?_, rfl⟩
      simpa using hv
  rw [himg_eq]
  let e : mixedSpace K ≃L[ℝ] mixedSpace K :=
    (u⁻¹.mulLeftLinearEquiv ℝ (mixedSpace K)).toContinuousLinearEquiv
  have he_fn : (e : mixedSpace K → mixedSpace K) =
      (((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) * ·) :=
    rfl
  have hnorm_inv :
      mixedEmbedding.norm ((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) =
        (mixedEmbedding.norm (u : mixedSpace K))⁻¹ := by
    have h1 : mixedEmbedding.norm ((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) *
        mixedEmbedding.norm (u : mixedSpace K) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    exact eq_inv_of_mul_eq_one_left h1
  have hmap : Measure.map (e : mixedSpace K → mixedSpace K) (volume : Measure (mixedSpace K)) =
      ENNReal.ofReal (mixedEmbedding.norm (u : mixedSpace K)) •
        (volume : Measure (mixedSpace K)) := by
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA, _root_.smul_apply, smul_eq_mul]
    have hpre : (e : mixedSpace K → mixedSpace K) ⁻¹' A = ((u : mixedSpace K) * ·) '' A := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, he_fn]
      constructor
      · intro hx
        refine ⟨((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) * x, hx, ?_⟩
        simp [← mul_assoc]
      · rintro ⟨y, hy, rfl⟩
        simpa [← mul_assoc] using hy
    rw [hpre]
    convert mixedEmbedding.volume_image_mul_left (u : mixedSpace K) A
  have hmeas_s : MeasurableSet (Units.val '' s : Set (mixedSpace K)) :=
    (measurableEmbedding_mixedSpace_units_val K).measurableSet_image.mpr hs
  have hmeas_es : MeasurableSet ((e : mixedSpace K → mixedSpace K) '' (Units.val '' s)) :=
    e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hmeas_s
  have hdens_meas :
      Measurable (fun x : mixedSpace K ↦ ENNReal.ofReal (mixedEmbedding.norm x)⁻¹) :=
    ENNReal.measurable_ofReal.comp
      (measurable_inv.comp (mixedEmbedding.continuous_norm K).measurable)
  have hchange := MeasureTheory.setLIntegral_map (μ := (volume : Measure (mixedSpace K)))
    hmeas_es hdens_meas e.continuous.measurable
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    Set.preimage_image_eq _ e.injective] at hchange
  have hrhs :
      ∫⁻ x in (Units.val '' s : Set (mixedSpace K)),
          ENNReal.ofReal (mixedEmbedding.norm (e x))⁻¹ ∂volume =
        ENNReal.ofReal (mixedEmbedding.norm (u : mixedSpace K)) *
          ∫⁻ x in (Units.val '' s : Set (mixedSpace K)),
            ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ∂volume := by
    rw [← lintegral_const_mul _ hdens_meas]
    refine setLIntegral_congr_fun hmeas_s fun x _ ↦ ?_
    rw [he_fn, map_mul, hnorm_inv, mul_inv, inv_inv, ENNReal.ofReal_mul hu_norm_pos.le]
  rw [hrhs] at hchange
  have hc0 : ENNReal.ofReal (mixedEmbedding.norm (u : mixedSpace K)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hu_norm_pos).ne'
  rw [← he_fn]
  exact (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).mp hchange

/-- `mixedUnitsMulHaar K` is a Haar measure on `(mixedSpace K)ˣ`. -/
instance instIsHaarMeasureMixedUnitsMulHaar : IsHaarMeasure (mixedUnitsMulHaar K) := by
  let _ : Fintype {w : InfinitePlace K // IsReal w} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // IsComplex w} := Fintype.ofFinite _
  have _ : BorelSpace (mixedSpace K)ˣ := borelSpace_mixedSpace_units K
  have h2_ne_zero : ((2 : ℝ≥0∞) ^ nrComplexPlaces K) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have h2_ne_top : ((2 : ℝ≥0∞) ^ nrComplexPlaces K) ≠ ⊤ :=
    ENNReal.pow_ne_top (by norm_num)
  refine
    { lt_top_of_isCompact := fun C hC ↦ ?_
      open_pos := fun U hU hUne ↦ ?_ }
  · have hC_img : IsCompact (Units.val '' C : Set (mixedSpace K)) :=
      hC.image Units.continuous_val
    have hnorm_cont : ContinuousOn (fun x : mixedSpace K ↦ (mixedEmbedding.norm x)⁻¹)
        (Units.val '' C) := by
      refine ((mixedEmbedding.continuous_norm K).continuousOn).inv₀ ?_
      rintro _ ⟨u, _, rfl⟩
      exact TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp u.isUnit
    obtain ⟨M, hM⟩ := hC_img.exists_bound_of_continuousOn hnorm_cont
    have hle : mixedUnitsMulHaar K C ≤
        ((2 : ℝ≥0∞) ^ nrComplexPlaces K) * (ENNReal.ofReal M * volume (Units.val '' C)) := by
      rw [mixedUnitsMulHaar_apply K hC.measurableSet]
      gcongr
      calc ∫⁻ x in (Units.val '' C : Set (mixedSpace K)),
              ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ∂volume
          ≤ ∫⁻ _ in (Units.val '' C : Set (mixedSpace K)), ENNReal.ofReal M ∂volume := by
            refine setLIntegral_mono_ae (measurable_const.aemeasurable) (ae_of_all _ fun x hx ↦ ?_)
            exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x hx))
        _ = ENNReal.ofReal M * volume (Units.val '' C) := setLIntegral_const _ _
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top h2_ne_top.lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_img.measure_lt_top))
  · rw [mixedUnitsMulHaar_apply K hU.measurableSet]
    refine mul_ne_zero h2_ne_zero ?_
    have hU_open : IsOpen (Units.val '' U : Set (mixedSpace K)) :=
      (isOpenEmbedding_mixedSpace_units_val K).isOpenMap U hU
    have hU_ne : (Units.val '' U : Set (mixedSpace K)).Nonempty :=
      hUne.image Units.val
    have hvol_pos : (volume : Measure (mixedSpace K)) (Units.val '' U) ≠ 0 :=
      (hU_open.measure_pos volume hU_ne).ne'
    intro hzero
    have hae : ∀ᵐ x ∂((volume : Measure (mixedSpace K)).restrict (Units.val '' U)),
        ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ = 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
        ((mixedEmbedding.continuous_norm K).measurable.inv))).mp hzero
    have hpos_all : ∀ᵐ x ∂((volume : Measure (mixedSpace K)).restrict (Units.val '' U)),
        0 < ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ := by
      rw [ae_restrict_iff' hU_open.measurableSet]
      refine ae_of_all _ fun x hx ↦ ?_
      rcases hx with ⟨u, _, rfl⟩
      have hpos : 0 < mixedEmbedding.norm (u : mixedSpace K) :=
        lt_of_le_of_ne (mixedEmbedding.norm_nonneg _)
          (Ne.symm (TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp u.isUnit))
      exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hpos)
    have hbot : ∀ᵐ x ∂((volume : Measure (mixedSpace K)).restrict (Units.val '' U)), False := by
      filter_upwards [hae, hpos_all] with x hx0 hxp
      rw [hx0] at hxp
      exact lt_irrefl 0 hxp
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hbot
    exact hvol_pos hbot

/-- The canonical Borel measurable space on `IdeleGroup (𝓞 K) K`. -/
instance instMeasurableSpaceIdeleGroup : MeasurableSpace (IdeleGroup (𝓞 K) K) :=
  borel (IdeleGroup (𝓞 K) K)

/-- `IdeleGroup (𝓞 K) K` carries its Borel σ-algebra. -/
instance instBorelSpaceIdeleGroup : BorelSpace (IdeleGroup (𝓞 K) K) :=
  ⟨rfl⟩

/-- `IdeleClassGroup (𝓞 K) K` carries the quotient measurable space, which equals its Borel
σ-algebra because `IdeleGroup (𝓞 K) K` is Polish. -/
instance instBorelSpaceIdeleClassGroup : BorelSpace (IdeleClassGroup (𝓞 K) K) :=
  QuotientGroup.borelSpace

/-- `normOneIdeleGroup K` carries the subtype Borel σ-algebra. -/
instance instBorelSpaceNormOneIdeleGroup : BorelSpace (normOneIdeleGroup K) :=
  Subtype.borelSpace _

/-- `normOneIdeleGroup K ⧸ principalNormOneSubgroup K` carries the Borel σ-algebra. -/
instance instBorelSpaceNormOneIdeleQuotient :
    BorelSpace (normOneIdeleGroup K ⧸ principalNormOneSubgroup K) :=
  QuotientGroup.borelSpace

/-- `IdeleClassGroup.normOne K` carries the subtype Borel σ-algebra. -/
instance instBorelSpaceIdeleClassNormOne : BorelSpace (IdeleClassGroup.normOne K) :=
  Subtype.borelSpace _

/-- **Canonical multiplicative Haar measure on `(InfiniteAdeleRing K)ˣ`**: the pullback of
`mixedUnitsMulHaar K` along `infiniteIdelesEquivMixedUnits K`. -/
def infiniteIdeleMulHaar [MeasurableSpace (InfiniteAdeleRing K)ˣ] :
    Measure (InfiniteAdeleRing K)ˣ :=
  (mixedUnitsMulHaar K).map (infiniteIdelesEquivMixedUnits K).symm

/-- `infiniteIdeleMulHaar K` is a Haar measure on `(InfiniteAdeleRing K)ˣ`. -/
theorem isHaarMeasure_infiniteIdeleMulHaar [MeasurableSpace (InfiniteAdeleRing K)ˣ]
    [BorelSpace (InfiniteAdeleRing K)ˣ] :
    IsHaarMeasure (infiniteIdeleMulHaar K) := by
  have _ : BorelSpace (mixedSpace K)ˣ := borelSpace_mixedSpace_units K
  exact (infiniteIdelesEquivMixedUnits K).symm.isHaarMeasure_map (mixedUnitsMulHaar K)

/-! ### Canonical multiplicative Haar measure on finite ideles -/

/-- `FiniteAdeleRing.integralUnits (𝓞 K) K` packaged as a `PositiveCompacts` of the finite idele
group. -/
def integralUnitsPositiveCompacts :
    TopologicalSpace.PositiveCompacts (FiniteAdeleRing (𝓞 K) K)ˣ where
  carrier := (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ)
  isCompact' := TauCeti.isCompact_integralUnits (𝓞 K) K
  interior_nonempty' := by
    rw [(TauCeti.isOpen_integralUnits (𝓞 K) K).interior_eq]
    exact ⟨1, one_mem _⟩

/-- The underlying carrier of `integralUnitsPositiveCompacts K` is
`FiniteAdeleRing.integralUnits (𝓞 K) K`. -/
@[simp]
theorem coe_integralUnitsPositiveCompacts :
    (integralUnitsPositiveCompacts K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
      (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  rw [integralUnitsPositiveCompacts]
  rfl

/-- `(FiniteAdeleRing (𝓞 K) K)ˣ` is locally compact. -/
private theorem locallyCompactSpace_finiteIdeles :
    LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K)ˣ := by
  have heq : (IdeleGroup (𝓞 K) K) ≃ₜ*
      (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ :=
    ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  have _ : LocallyCompactSpace ((InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    heq.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  have hcl : Topology.IsClosedEmbedding
      (fun x : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ ((1 : (InfiniteAdeleRing K)ˣ), x)) := by
    refine ⟨isEmbedding_prodMkRight (1 : (InfiniteAdeleRing K)ˣ), ?_⟩
    have hrange :
        Set.range (fun x : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ ((1 : (InfiniteAdeleRing K)ˣ), x)) =
          Prod.fst ⁻¹' {(1 : (InfiniteAdeleRing K)ˣ)} := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [hrange]
    exact isClosed_singleton.preimage continuous_fst
  exact hcl.locallyCompactSpace

/-- `(FiniteAdeleRing (𝓞 K) K)ˣ` is second-countable. -/
private theorem secondCountableTopology_finiteIdeles :
    SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ := by
  have heq : (IdeleGroup (𝓞 K) K) ≃ₜ*
      (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ :=
    ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)
  have _ : SecondCountableTopology ((InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    heq.toHomeomorph.symm.secondCountableTopology
  exact (isEmbedding_prodMkRight (1 : (InfiniteAdeleRing K)ˣ)).secondCountableTopology

/-- **Canonical multiplicative Haar measure on `(FiniteAdeleRing (𝓞 K) K)ˣ`**: the unique Haar
measure giving mass `1` to the compact open subgroup `FiniteAdeleRing.integralUnits (𝓞 K) K`
(`∏_{v < ∞} 𝒪_vˣ`). -/
def finiteIdeleMulHaar [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    [BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ] :
    Measure (FiniteAdeleRing (𝓞 K) K)ˣ :=
  haarMeasure (integralUnitsPositiveCompacts K)

/-- `finiteIdeleMulHaar K` gives mass `1` to `FiniteAdeleRing.integralUnits (𝓞 K) K`. -/
@[simp]
theorem finiteIdeleMulHaar_integralUnits [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    [BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ] :
    finiteIdeleMulHaar K
      (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) = 1 := by
  have _ : LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K)ˣ := locallyCompactSpace_finiteIdeles K
  rw [finiteIdeleMulHaar, ← coe_integralUnitsPositiveCompacts K]
  exact haarMeasure_self

/-- `finiteIdeleMulHaar K` is a Haar measure on `(FiniteAdeleRing (𝓞 K) K)ˣ`. -/
theorem isHaarMeasure_finiteIdeleMulHaar [MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ]
    [BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ] :
    IsHaarMeasure (finiteIdeleMulHaar K) := by
  have _ : LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K)ˣ := locallyCompactSpace_finiteIdeles K
  exact isHaarMeasure_haarMeasure (integralUnitsPositiveCompacts K)

/-! ### Canonical product Haar measure on `IdeleGroup (𝓞 K) K` -/

/-- The topological group isomorphism
`IdeleGroup (𝓞 K) K ≃ₜ* (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ`. -/
def ideleProdUnitsEquiv :
    IdeleGroup (𝓞 K) K ≃ₜ* (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ :=
  ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)

/-- The first coordinate of `ideleProdUnitsEquiv K x` is `toInfiniteIdeleHom K x`. -/
@[simp]
theorem ideleProdUnitsEquiv_fst (x : IdeleGroup (𝓞 K) K) :
    (ideleProdUnitsEquiv K x).1 = toInfiniteIdeleHom K x := by
  apply Units.ext
  rw [coe_toInfiniteIdeleHom]
  rfl

/-- The second coordinate of `ideleProdUnitsEquiv K x` is `IdeleGroup.toFiniteIdele (𝓞 K) K x`. -/
@[simp]
theorem ideleProdUnitsEquiv_snd (x : IdeleGroup (𝓞 K) K) :
    (ideleProdUnitsEquiv K x).2 = IdeleGroup.toFiniteIdele (𝓞 K) K x := by
  apply Units.ext
  rw [IdeleGroup.coe_toFiniteIdele]
  rfl

/-- **Canonical multiplicative Haar measure `μ_K` on `IdeleGroup (𝓞 K) K`**: the product of
`infiniteIdeleMulHaar K` and `finiteIdeleMulHaar K` transported along `ideleProdUnitsEquiv K`.
Under this normalization, the norm-one idele class group has covolume
`2 ^ r₁ * (2π) ^ r₂ * R_K * h_K / w_K`. -/
def ideleMulHaar : Measure (IdeleGroup (𝓞 K) K) :=
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ := borel _
  have _ : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ := ⟨rfl⟩
  ((infiniteIdeleMulHaar K).prod (finiteIdeleMulHaar K)).map (ideleProdUnitsEquiv K).symm

/-- **Tamagawa-normalized multiplicative Haar measure on `IdeleGroup (𝓞 K) K`**:
`(|discr K| ^ (-1/2)) • ideleMulHaar K`. Its induced covolume on `C_K¹` is precisely
`NumberField.dedekindZeta_residue K`. -/
def tamagawaIdeleHaar : Measure (IdeleGroup (𝓞 K) K) :=
  ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|)⁻¹ • ideleMulHaar K

/-- `ideleMulHaar K` is a Haar measure on `IdeleGroup (𝓞 K) K`. -/
instance instIsHaarMeasureIdeleMulHaar : IsHaarMeasure (ideleMulHaar K) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ := borel _
  have _ : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ := ⟨rfl⟩
  have _ : LocallyCompactSpace (mixedSpace K)ˣ := locallyCompactSpace_mixedSpace_units K
  have _ : SecondCountableTopology (mixedSpace K)ˣ := secondCountableTopology_mixedSpace_units K
  have _ : LocallyCompactSpace (InfiniteAdeleRing K)ˣ :=
    (infiniteIdelesEquivMixedUnits K).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ˣ :=
    (infiniteIdelesEquivMixedUnits K).toHomeomorph.secondCountableTopology
  have _ : LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K)ˣ := locallyCompactSpace_finiteIdeles K
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ :=
    secondCountableTopology_finiteIdeles K
  have _ : IsHaarMeasure (infiniteIdeleMulHaar K) := isHaarMeasure_infiniteIdeleMulHaar K
  have _ : IsHaarMeasure (finiteIdeleMulHaar K) := isHaarMeasure_finiteIdeleMulHaar K
  have _ : IsHaarMeasure ((infiniteIdeleMulHaar K).prod (finiteIdeleMulHaar K)) :=
    Measure.prod.instIsHaarMeasure (infiniteIdeleMulHaar K) (finiteIdeleMulHaar K)
  exact (ideleProdUnitsEquiv K).symm.isHaarMeasure_map _

/-- `tamagawaIdeleHaar K` is a Haar measure on `IdeleGroup (𝓞 K) K`. -/
instance instIsHaarMeasureTamagawaIdeleHaar : IsHaarMeasure (tamagawaIdeleHaar K) := by
  have hsqrt_pos : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  exact IsHaarMeasure.smul (ideleMulHaar K)
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hsqrt_pos)).ne' ENNReal.ofReal_ne_top

/-! ### Layercake volume calculation on cone shells in `mixedSpace K` -/

/-- Scaling the unit-norm slice `unitMixedDomain K ∩ {norm ≤ 1}` by `r ^ (1 / [K : ℚ])` gives
`unitMixedDomain K ∩ {norm ≤ r}` for every `r > 0`. -/
private theorem smul_unitMixedDomain_normLeOne {r : ℝ} (hr : 0 < r) :
    (r ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) =
      unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ r} := by
  have hc_pos : 0 < r ^ (Module.finrank ℚ K : ℝ)⁻¹ := Real.rpow_pos_of_pos hr _
  have hc_pow : (r ^ (Module.finrank ℚ K : ℝ)⁻¹) ^ Module.finrank ℚ K = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), Real.rpow_one]
  ext y
  simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hc_pos.ne', Set.mem_inter_iff, Set.mem_ofPred_eq,
    smul_mem_unitMixedDomain_iff (inv_pos.mpr hc_pos), mixedEmbedding.norm_smul,
    abs_of_pos (inv_pos.mpr hc_pos), inv_pow, hc_pow]
  rw [inv_mul_le_iff₀ hr, mul_one]

/-- Exact Lebesgue volume of `unitMixedDomain K ∩ {norm ≤ r}` for `r > 0`: it scales linearly
with `r`. -/
private theorem volume_unitMixedDomain_normLe
    [hR : Fintype {w : InfinitePlace K // IsReal w}]
    [hC : Fintype {w : InfinitePlace K // IsComplex w}] {r : ℝ} (hr : 0 < r) :
    volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ r}) =
      ENNReal.ofReal r *
        volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) := by
  have hsubR : hR = @Subtype.fintype _ _ (Classical.decPred _) _ := Subsingleton.elim _ _
  have hsubC : hC = @Subtype.fintype _ _ (Classical.decPred _) _ := Subsingleton.elim _ _
  subst hsubR hsubC
  classical
  have hc_pos : 0 < r ^ (Module.finrank ℚ K : ℝ)⁻¹ := Real.rpow_pos_of_pos hr _
  have hc_pow : (r ^ (Module.finrank ℚ K : ℝ)⁻¹) ^ Module.finrank ℚ K = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), Real.rpow_one]
  rw [← smul_unitMixedDomain_normLeOne K hr, Measure.addHaar_smul_of_nonneg _ hc_pos.le,
    mixedEmbedding.finrank, hc_pow]

/-- Exact Lebesgue volume of the cone shell `unitMixedDomain K ∩ {a ≤ norm x ≤ b}` for
`0 < a ≤ b`: it equals `(b - a) * volume (unitMixedDomain K ∩ {norm ≤ 1})`. -/
private theorem volume_unitMixedDomain_normIcc
    [hR : Fintype {w : InfinitePlace K // IsReal w}]
    [hC : Fintype {w : InfinitePlace K // IsComplex w}] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    volume (unitMixedDomain K ∩ {x : mixedSpace K | a ≤ mixedEmbedding.norm x ∧
        mixedEmbedding.norm x ≤ b}) =
      ENNReal.ofReal (b - a) *
        volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) := by
  have hvol_lt : ∀ r > 0,
      volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x < r}) =
        ENNReal.ofReal r *
          volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) := by
    intro r hr
    let A : ℕ → Set (mixedSpace K) := fun n ↦
      unitMixedDomain K ∩ {x : mixedSpace K |
        mixedEmbedding.norm x ≤ r * (1 - ((n : ℝ) + 2)⁻¹)}
    have hmono : Monotone A := by
      intro m n hmn x hx
      simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx ⊢
      refine ⟨hx.1, hx.2.trans ?_⟩
      gcongr
    have hunion : (⋃ n : ℕ, A n) =
        unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x < r} := by
      ext x
      simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, hdom, hle⟩
        refine ⟨hdom, lt_of_le_of_lt hle ?_⟩
        have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        nlinarith
      · rintro ⟨hdom, hlt⟩
        have hdiff : 0 < r - mixedEmbedding.norm x := sub_pos.mpr hlt
        obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - mixedEmbedding.norm x))
        refine ⟨n, hdom, ?_⟩
        have h1 : r / (r - mixedEmbedding.norm x) < (n : ℝ) + 2 := by linarith
        have h2 : r < ((n : ℝ) + 2) * (r - mixedEmbedding.norm x) := by
          have h2' := (div_lt_iff₀ hdiff).mp h1
          linarith
        have h3 : r * ((n : ℝ) + 2)⁻¹ < r - mixedEmbedding.norm x := by
          rw [mul_inv_lt_iff₀ (by positivity)]
          linarith
        linarith
    rw [← hunion, hmono.measure_iUnion]
    have hterm : ∀ n : ℕ, volume (A n) =
        ENNReal.ofReal (r * (1 - ((n : ℝ) + 2)⁻¹)) *
          volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) := fun n ↦ by
      have hpos : 0 < r * (1 - ((n : ℝ) + 2)⁻¹) := by
        refine mul_pos hr ?_
        have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      exact volume_unitMixedDomain_normLe K hpos
    simp_rw [hterm]
    rw [← ENNReal.iSup_mul]
    congr 1
    apply le_antisymm
    · refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
      have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      nlinarith
    · have hsup_le : (⨆ k : ℕ, ENNReal.ofReal (r * (1 - ((k : ℝ) + 2)⁻¹))) ≤ ENNReal.ofReal r :=
        iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (by
          have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
          nlinarith)
      have hsup_ne_top : (⨆ k : ℕ, ENNReal.ofReal (r * (1 - ((k : ℝ) + 2)⁻¹))) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup_le
      rw [ENNReal.ofReal_le_iff_le_toReal hsup_ne_top]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (r / ε)
      have hle_sup : ENNReal.ofReal (r * (1 - ((n : ℝ) + 2)⁻¹)) ≤
          ⨆ k : ℕ, ENNReal.ofReal (r * (1 - ((k : ℝ) + 2)⁻¹)) :=
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal (r * (1 - ((k : ℝ) + 2)⁻¹))) n
      have hpos_n : 0 ≤ r * (1 - ((n : ℝ) + 2)⁻¹) := by
        refine mul_nonneg hr.le ?_
        have : ((n : ℝ) + 2)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (by linarith)).le
        linarith
      have htoReal : r * (1 - ((n : ℝ) + 2)⁻¹) ≤
          (⨆ k : ℕ, ENNReal.ofReal (r * (1 - ((k : ℝ) + 2)⁻¹))).toReal := by
        rw [← ENNReal.toReal_ofReal hpos_n]
        exact ENNReal.toReal_mono hsup_ne_top hle_sup
      have hsmall : r * ((n : ℝ) + 2)⁻¹ < ε := by
        rw [mul_inv_lt_iff₀ (by positivity)]
        have : r < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
        nlinarith
      linarith
  have hmeas_Icc : MeasurableSet
      (unitMixedDomain K ∩ {x : mixedSpace K | a ≤ mixedEmbedding.norm x ∧
        mixedEmbedding.norm x ≤ b}) :=
    measurableSet_unitMixedDomain.inter
      (measurableSet_Icc.preimage (mixedEmbedding.continuous_norm K).measurable)
  have hdisj : Disjoint
      (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x < a})
      (unitMixedDomain K ∩ {x : mixedSpace K | a ≤ mixedEmbedding.norm x ∧
        mixedEmbedding.norm x ≤ b}) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hx1 hx2
    linarith [hx1.2, hx2.2.1]
  have hunion :
      (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x < a}) ∪
      (unitMixedDomain K ∩ {x : mixedSpace K | a ≤ mixedEmbedding.norm x ∧
        mixedEmbedding.norm x ≤ b}) =
      unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ b} := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hd, hlt⟩ | ⟨hd, _, hle⟩)
      · exact ⟨hd, hlt.le.trans hab⟩
      · exact ⟨hd, hle⟩
    · rintro ⟨hd, hle⟩
      by_cases hlt : mixedEmbedding.norm x < a
      · exact Or.inl ⟨hd, hlt⟩
      · exact Or.inr ⟨hd, not_lt.mp hlt, hle⟩
  have hadd : volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ b}) =
      volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x < a}) +
      volume (unitMixedDomain K ∩ {x : mixedSpace K | a ≤ mixedEmbedding.norm x ∧
        mixedEmbedding.norm x ≤ b}) := by
    rw [← hunion, measure_union hdisj hmeas_Icc]
  have hb_pos : 0 < b := ha.trans_le hab
  rw [volume_unitMixedDomain_normLe K hb_pos, hvol_lt a ha] at hadd
  have hfin_a :
      ENNReal.ofReal a *
        volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) ≠ ⊤ := by
    rw [volume_unitMixedDomain_normLeOne K]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hba : ENNReal.ofReal b = ENNReal.ofReal a + ENNReal.ofReal (b - a) := by
    rw [← ENNReal.ofReal_add ha.le (sub_nonneg.mpr hab), add_sub_cancel]
  rw [hba, add_mul] at hadd
  exact (ENNReal.add_right_inj hfin_a).mp hadd.symm

/-- **Exact radial-density integral over a cone shell in `mixedSpace K`**: for every `T ≥ 1`,
`∫⁻ x in unitMixedDomain K ∩ {1 ≤ norm x ≤ T}, (norm x)⁻¹ ∂volume =`
`ENNReal.ofReal (Real.log T) * volume (unitMixedDomain K ∩ {norm x ≤ 1})`. -/
theorem setLIntegral_inv_norm_unitMixedDomain_shell
    [hR : Fintype {w : InfinitePlace K // IsReal w}]
    [hC : Fintype {w : InfinitePlace K // IsComplex w}] {T : ℝ} (hT : 1 ≤ T) :
    ∫⁻ x in (unitMixedDomain K ∩ {x : mixedSpace K | 1 ≤ mixedEmbedding.norm x ∧
        mixedEmbedding.norm x ≤ T}),
      ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ∂volume =
      ENNReal.ofReal (Real.log T) *
        volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1}) := by
  let S : Set (mixedSpace K) :=
    unitMixedDomain K ∩ {x : mixedSpace K | 1 ≤ mixedEmbedding.norm x ∧
      mixedEmbedding.norm x ≤ T}
  let V₁ : ℝ≥0∞ := volume (unitMixedDomain K ∩ {x : mixedSpace K | mixedEmbedding.norm x ≤ 1})
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hlayer := lintegral_eq_lintegral_meas_le (μ := (volume : Measure (mixedSpace K)).restrict S)
    (f := fun x : mixedSpace K ↦ (mixedEmbedding.norm x)⁻¹)
    (ae_of_all _ fun x ↦ inv_nonneg.mpr (mixedEmbedding.norm_nonneg x))
    ((mixedEmbedding.continuous_norm K).measurable.inv.aemeasurable)
  rw [hlayer]
  have hslice : ∀ t : ℝ, 0 < t →
      ((volume : Measure (mixedSpace K)).restrict S)
          {x : mixedSpace K | t ≤ (mixedEmbedding.norm x)⁻¹} =
        if t ≤ T⁻¹ then ENNReal.ofReal (T - 1) * V₁
        else if t ≤ 1 then ENNReal.ofReal (t⁻¹ - 1) * V₁
        else 0 := by
    intro t ht
    have hmeas_t : MeasurableSet {x : mixedSpace K | t ≤ (mixedEmbedding.norm x)⁻¹} :=
      measurableSet_le measurable_const
        (measurable_inv.comp (mixedEmbedding.continuous_norm K).measurable)
    rw [Measure.restrict_apply hmeas_t]
    split_ifs with h1 h2
    · have heq : {x : mixedSpace K | t ≤ (mixedEmbedding.norm x)⁻¹} ∩ S = S := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S, and_iff_right_iff_imp]
        rintro ⟨_, hx1, hxT⟩
        have hpos : 0 < mixedEmbedding.norm x := zero_lt_one.trans_le hx1
        exact h1.trans ((inv_le_inv₀ hT_pos hpos).mpr hxT)
      rw [heq]
      exact volume_unitMixedDomain_normIcc K one_pos hT
    · have h1_le_tinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr h2
      have htinv_le_T : t⁻¹ ≤ T := by
        have ht_gt : T⁻¹ < t := not_le.mp h1
        exact ((inv_lt_comm₀ hT_pos ht).mp ht_gt).le
      have heq : {x : mixedSpace K | t ≤ (mixedEmbedding.norm x)⁻¹} ∩ S =
          unitMixedDomain K ∩ {x : mixedSpace K | 1 ≤ mixedEmbedding.norm x ∧
            mixedEmbedding.norm x ≤ t⁻¹} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S]
        constructor
        · rintro ⟨htx, hdom, hx1, _⟩
          have hpos : 0 < mixedEmbedding.norm x := zero_lt_one.trans_le hx1
          exact ⟨hdom, hx1, (le_inv_comm₀ ht hpos).mp htx⟩
        · rintro ⟨hdom, hx1, hxt⟩
          have hpos : 0 < mixedEmbedding.norm x := zero_lt_one.trans_le hx1
          exact ⟨(le_inv_comm₀ hpos ht).mp hxt, hdom, hx1, hxt.trans htinv_le_T⟩
      rw [heq]
      exact volume_unitMixedDomain_normIcc K one_pos h1_le_tinv
    · have heq : {x : mixedSpace K | t ≤ (mixedEmbedding.norm x)⁻¹} ∩ S = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
        rintro ⟨htx, _, hx1, _⟩
        have hinv_le : (mixedEmbedding.norm x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
        linarith [not_le.mp h2]
      rw [heq, measure_empty]
  have hcongr :
      ∫⁻ t in Set.Ioi (0 : ℝ),
          ((volume : Measure (mixedSpace K)).restrict S)
            {x : mixedSpace K | t ≤ (mixedEmbedding.norm x)⁻¹} =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (if t ≤ T⁻¹ then ENNReal.ofReal (T - 1) * V₁
           else if t ≤ 1 then ENNReal.ofReal (t⁻¹ - 1) * V₁
           else 0) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hslice t ht
  rw [hcongr]
  have hTinv_pos : 0 < T⁻¹ := inv_pos.mpr hT_pos
  have hTinv_le : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 T⁻¹ ∪ (Set.Ioc T⁻¹ 1 ∪ Set.Ioi 1) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi hTinv_le, Set.Ioc_union_Ioi_eq_Ioi hTinv_pos.le]
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) T⁻¹) (Set.Ioc T⁻¹ 1 ∪ Set.Ioi 1) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi hTinv_le]
    exact Set.Ioc_disjoint_Ioi le_rfl
  have hdisj2 : Disjoint (Set.Ioc (T⁻¹ : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi le_rfl
  rw [hsplit, lintegral_union (measurableSet_Ioc.union measurableSet_Ioi) hdisj1,
    lintegral_union measurableSet_Ioi hdisj2]
  have hpart1 :
      ∫⁻ t in Set.Ioc (0 : ℝ) T⁻¹,
          (if t ≤ T⁻¹ then ENNReal.ofReal (T - 1) * V₁
           else if t ≤ 1 then ENNReal.ofReal (t⁻¹ - 1) * V₁
           else 0) =
        ENNReal.ofReal (1 - T⁻¹) * V₁ := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ ENNReal.ofReal (T - 1) * V₁)
        (fun t ht ↦ by simp [ht.2]),
      setLIntegral_const, Real.volume_Ioc, sub_zero, mul_right_comm,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hT)]
    congr 2
    field_simp [hT_pos.ne']
  have hpart3 :
      ∫⁻ t in Set.Ioi (1 : ℝ),
          (if t ≤ T⁻¹ then ENNReal.ofReal (T - 1) * V₁
           else if t ≤ 1 then ENNReal.ofReal (t⁻¹ - 1) * V₁
           else 0) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ≥0∞)) (fun t ht ↦ by
      have hgt1 : ¬t ≤ 1 := not_le.mpr ht
      have hgtT : ¬t ≤ T⁻¹ := not_le.mpr (hTinv_le.trans_lt ht)
      simp [hgtT, hgt1]), lintegral_zero]
  have hpart2 :
      ∫⁻ t in Set.Ioc (T⁻¹ : ℝ) 1,
          (if t ≤ T⁻¹ then ENNReal.ofReal (T - 1) * V₁
           else if t ≤ 1 then ENNReal.ofReal (t⁻¹ - 1) * V₁
           else 0) =
        ENNReal.ofReal (Real.log T - (1 - T⁻¹)) * V₁ := by
    rw [setLIntegral_congr_fun measurableSet_Ioc
        (g := fun t : ℝ ↦ ENNReal.ofReal (t⁻¹ - 1) * V₁) (fun t ht ↦ by
          have hgtT : ¬t ≤ T⁻¹ := not_le.mpr ht.1
          simp [hgtT, ht.2]),
      lintegral_mul_const (f := fun t : ℝ ↦ ENNReal.ofReal (t⁻¹ - 1)) V₁
        (ENNReal.measurable_ofReal.comp
          ((measurable_inv : Measurable (fun t : ℝ ↦ t⁻¹)).sub measurable_const))]
    congr 1
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume T⁻¹ 1 :=
      intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
        rw [Set.uIcc_of_le hTinv_le] at hx
        linarith [hx.1]) continuousOn_id
    have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹ - 1) (Set.Ioc T⁻¹ 1) volume := by
      have hsub := hint_inv.sub (intervalIntegrable_const (c := (1 : ℝ)))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hTinv_le).mp hsub
    have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioc T⁻¹ 1)), (0 : ℝ) ≤ t⁻¹ - 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun t ht ↦ ?_
      have ht_pos : 0 < t := hTinv_pos.trans ht.1
      exact sub_nonneg.mpr ((one_le_inv₀ ht_pos).mpr ht.2)
    have hEq := ofReal_integral_eq_lintegral_ofReal hint hnn
    rw [← hEq, ← intervalIntegral.integral_of_le hTinv_le,
      intervalIntegral.integral_sub hint_inv intervalIntegrable_const,
      integral_inv_of_pos hTinv_pos one_pos, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, div_inv_eq_mul, one_mul]
  rw [hpart1, hpart2, hpart3, add_zero, ← add_mul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hTinv_le) (by
      have hlog : 1 - T⁻¹ ≤ Real.log T := by
        have h := Real.add_one_le_exp (-Real.log T)
        rw [Real.exp_neg, Real.exp_log hT_pos] at h
        linarith
      linarith),
    add_sub_cancel]

/-! ### Exact measure of `s([1, T]) · E_K¹` under `ideleMulHaar K` and `tamagawaIdeleHaar K` -/

/-- Multiplying an idele by `canonicalIdeleNormSection K t` scales its mixed-space image by the
positive real scalar `t ^ (1 / [K : ℚ])`. -/
private theorem coe_mixed_canonicalIdeleNormSection_mul (t : ℝ≥0ˣ) (y : IdeleGroup (𝓞 K) K) :
    ((infiniteIdelesEquivMixedUnits K
        (toInfiniteIdeleHom K (canonicalIdeleNormSection K t * y)) : (mixedSpace K)ˣ) :
        mixedSpace K) =
      (((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        ((infiniteIdelesEquivMixedUnits K (toInfiniteIdeleHom K y) : (mixedSpace K)ˣ) :
          mixedSpace K) := by
  rw [map_mul, map_mul, Units.val_mul, coe_infiniteIdelesEquivMixedUnits, coe_toInfiniteIdeleHom]
  ext w
  · simp only [Prod.fst_mul, Pi.mul_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    have hw := coe_ideleInfiniteCoord_canonicalIdeleNormSection w.1 t
    rw [InfinitePlace.coe_ideleInfiniteCoord] at hw
    rw [hw, Completion.extensionEmbeddingOfIsReal_ofReal, NNReal.coe_rpow]
  · simp only [Prod.snd_mul, Pi.mul_apply, Prod.smul_snd, Pi.smul_apply, Complex.real_smul,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    have hw := coe_ideleInfiniteCoord_canonicalIdeleNormSection w.1 t
    rw [InfinitePlace.coe_ideleInfiniteCoord] at hw
    rw [hw, Completion.extensionEmbedding_ofReal, NNReal.coe_rpow]

/-- Exact image of `s([1, T]) · baseNormOneCell K` under `ideleProdUnitsEquiv K`, where
`s = canonicalIdeleNormSection K`: it is the Cartesian product of the infinite cone shell
`1 ≤ norm u ≤ T` inside `unitMixedDomain K` and `FiniteAdeleRing.integralUnits (𝓞 K) K`. -/
private theorem image_ideleProdUnitsEquiv_canonicalSection_baseCell (T : ℝ≥0ˣ) :
    ideleProdUnitsEquiv K ''
        ((canonicalIdeleNormSection K '' Set.Icc 1 T) *
          ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) '' baseNormOneCell K)) =
      ((infiniteIdelesEquivMixedUnits K).symm ''
          {u : (mixedSpace K)ˣ |
            (u : mixedSpace K) ∈ unitMixedDomain K ∧
              1 ≤ mixedEmbedding.norm (u : mixedSpace K) ∧
              mixedEmbedding.norm (u : mixedSpace K) ≤ ((T : ℝ≥0) : ℝ)}) ×ˢ
        (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  ext ⟨a, b⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_mul, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨_, ⟨t, ⟨h1t, htT⟩, rfl⟩, _, ⟨y, hy_cell, rfl⟩, rfl⟩, hxeq⟩
    have hy_cell' := mem_baseNormOneCell_iff.mp hy_cell
    have ha :
        a = toInfiniteIdeleHom K (canonicalIdeleNormSection K t * (y : IdeleGroup (𝓞 K) K)) := by
      have h1 := congrArg Prod.fst hxeq
      rw [ideleProdUnitsEquiv_fst] at h1
      exact h1.symm
    have hb : b = IdeleGroup.toFiniteIdele (𝓞 K) K
        (canonicalIdeleNormSection K t * (y : IdeleGroup (𝓞 K) K)) := by
      have h2 := congrArg Prod.snd hxeq
      rw [ideleProdUnitsEquiv_snd] at h2
      exact h2.symm
    have hb_mem : b ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
      rw [hb, map_mul, toFiniteIdele_canonicalIdeleNormSection, one_mul]
      exact hy_cell'.2
    have hnorm : mixedEmbedding.norm
        ((infiniteIdelesEquivMixedUnits K a : (mixedSpace K)ˣ) : mixedSpace K) =
        ((t : ℝ≥0) : ℝ) := by
      have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K
          (canonicalIdeleNormSection K t * (y : IdeleGroup (𝓞 K) K)) ∈
            FiniteAdeleRing.integralUnits (𝓞 K) K := by
        rw [← hb]; exact hb_mem
      have h1 := mixedEmbedding_norm_eq_ideleNorm (K := K) hfin
      rw [map_mul, ideleNorm_canonicalIdeleNormSection, mem_normOneIdeleGroup_iff.mp y.2,
        mul_one] at h1
      rw [ha, coe_infiniteIdelesEquivMixedUnits, coe_toInfiniteIdeleHom, h1]
    refine ⟨?_, hb_mem⟩
    refine ⟨infiniteIdelesEquivMixedUnits K a, ⟨?_, ?_, ?_⟩,
      (infiniteIdelesEquivMixedUnits K).symm_apply_apply a⟩
    · have ht_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt
      rw [ha, coe_mixed_canonicalIdeleNormSection_mul]
      exact (smul_mem_unitMixedDomain_iff (Real.rpow_pos_of_pos ht_pos _) _).mpr hy_cell'.1
    · rw [hnorm]
      exact h1t
    · rw [hnorm]
      exact htT
  · rintro ⟨⟨u, ⟨hu_dom, hu1, huT⟩, rfl⟩, hb_mem⟩
    let x : IdeleGroup (𝓞 K) K := (ideleProdUnitsEquiv K).symm
      ((infiniteIdelesEquivMixedUnits K).symm u, b)
    have hx_inf : toInfiniteIdeleHom K x = (infiniteIdelesEquivMixedUnits K).symm u := by
      rw [← ideleProdUnitsEquiv_fst, ContinuousMulEquiv.apply_symm_apply]
    have hx_fin : IdeleGroup.toFiniteIdele (𝓞 K) K x = b := by
      rw [← ideleProdUnitsEquiv_snd, ContinuousMulEquiv.apply_symm_apply]
    let t : ℝ≥0ˣ := ideleNorm x
    have ht_eq : ((t : ℝ≥0) : ℝ) = mixedEmbedding.norm (u : mixedSpace K) := by
      have h1 := mixedEmbedding_norm_eq_ideleNorm (K := K) (hx_fin.symm ▸ hb_mem)
      rw [← h1]
      congr 1
      rw [← coe_toInfiniteIdeleHom, hx_inf, ← coe_infiniteIdelesEquivMixedUnits,
        ContinuousMulEquiv.apply_symm_apply]
    have h1t : (1 : ℝ≥0ˣ) ≤ t := by
      change (1 : ℝ) ≤ ((t : ℝ≥0) : ℝ)
      rwa [ht_eq]
    have htT : t ≤ T := by
      change ((t : ℝ≥0) : ℝ) ≤ ((T : ℝ≥0) : ℝ)
      rwa [ht_eq]
    let y : normOneIdeleGroup K :=
      ⟨(canonicalIdeleNormSection K t)⁻¹ * x, by
        rw [mem_normOneIdeleGroup_iff, map_mul, map_inv, ideleNorm_canonicalIdeleNormSection]
        exact inv_mul_cancel t⟩
    have hy_cell : y ∈ baseNormOneCell K := by
      rw [mem_baseNormOneCell_iff]
      refine ⟨?_, ?_⟩
      · have ht_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt
        have hxy : canonicalIdeleNormSection K t * (y : IdeleGroup (𝓞 K) K) = x := by
          change canonicalIdeleNormSection K t * ((canonicalIdeleNormSection K t)⁻¹ * x) = x
          rw [mul_inv_cancel_left]
        have hmul :
            (((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
              ((infiniteIdelesEquivMixedUnits K (toInfiniteIdeleHom K (y : IdeleGroup (𝓞 K) K)) :
                (mixedSpace K)ˣ) : mixedSpace K) = (u : mixedSpace K) := by
          rw [← coe_mixed_canonicalIdeleNormSection_mul, hxy, hx_inf,
            ContinuousMulEquiv.apply_symm_apply]
        have hscale :
            ((infiniteIdelesEquivMixedUnits K (toInfiniteIdeleHom K (y : IdeleGroup (𝓞 K) K)) :
              (mixedSpace K)ˣ) : mixedSpace K) =
              ((((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹)⁻¹) • (u : mixedSpace K) := by
          rw [← hmul, inv_smul_smul₀ (Real.rpow_pos_of_pos ht_pos _).ne']
        rw [hscale]
        exact (smul_mem_unitMixedDomain_iff (inv_pos.mpr (Real.rpow_pos_of_pos ht_pos _)) _).mpr
          hu_dom
      · change IdeleGroup.toFiniteIdele (𝓞 K) K ((canonicalIdeleNormSection K t)⁻¹ * x) ∈
          FiniteAdeleRing.integralUnits (𝓞 K) K
        rw [map_mul, map_inv, toFiniteIdele_canonicalIdeleNormSection, inv_one, one_mul, hx_fin]
        exact hb_mem
    refine ⟨x, ⟨canonicalIdeleNormSection K t, ⟨t, ⟨h1t, htT⟩, rfl⟩,
      (y : IdeleGroup (𝓞 K) K), ⟨y, hy_cell, rfl⟩, ?_⟩, ?_⟩
    · change canonicalIdeleNormSection K t * ((canonicalIdeleNormSection K t)⁻¹ * x) = x
      rw [mul_inv_cancel_left]
    · exact (ideleProdUnitsEquiv K).apply_symm_apply _

/-- **Exact measure of `s([1, T]) · baseNormOneCell K`** under `ideleMulHaar K` for `1 ≤ T`:
`log T * (2 ^ r₁ * (2π) ^ r₂ * R_K / w_K)`. -/
theorem ideleMulHaar_canonicalSection_Icc_mul_baseCell {T : ℝ≥0ˣ} (hT : (1 : ℝ≥0ˣ) ≤ T) :
    ideleMulHaar K
        ((canonicalIdeleNormSection K '' Set.Icc 1 T) *
          ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) '' baseNormOneCell K)) =
      ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) *
        ENNReal.ofReal
          ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K /
            (torsionOrder K : ℝ)) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  let _ : MeasurableSpace (FiniteAdeleRing (𝓞 K) K)ˣ := borel _
  have _ : BorelSpace (FiniteAdeleRing (𝓞 K) K)ˣ := ⟨rfl⟩
  have _ : BorelSpace (mixedSpace K)ˣ := borelSpace_mixedSpace_units K
  let _ : Fintype {w : InfinitePlace K // IsReal w} := Fintype.ofFinite _
  let _ : Fintype {w : InfinitePlace K // IsComplex w} := Fintype.ofFinite _
  have _ : LocallyCompactSpace (mixedSpace K)ˣ := locallyCompactSpace_mixedSpace_units K
  have _ : SecondCountableTopology (mixedSpace K)ˣ := secondCountableTopology_mixedSpace_units K
  have _ : LocallyCompactSpace (InfiniteAdeleRing K)ˣ :=
    (infiniteIdelesEquivMixedUnits K).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ˣ :=
    (infiniteIdelesEquivMixedUnits K).toHomeomorph.secondCountableTopology
  have _ : LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K)ˣ := locallyCompactSpace_finiteIdeles K
  have _ : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K)ˣ :=
    secondCountableTopology_finiteIdeles K
  have _ : IsHaarMeasure (infiniteIdeleMulHaar K) := isHaarMeasure_infiniteIdeleMulHaar K
  have _ : IsHaarMeasure (finiteIdeleMulHaar K) := isHaarMeasure_finiteIdeleMulHaar K
  let A : Set (mixedSpace K)ˣ :=
    {u : (mixedSpace K)ˣ |
      (u : mixedSpace K) ∈ unitMixedDomain K ∧
        1 ≤ mixedEmbedding.norm (u : mixedSpace K) ∧
        mixedEmbedding.norm (u : mixedSpace K) ≤ ((T : ℝ≥0) : ℝ)}
  have hA_meas : MeasurableSet A :=
    (measurableSet_unitMixedDomain.preimage Units.continuous_val.measurable).inter
      (measurableSet_Icc.preimage
        ((mixedEmbedding.continuous_norm K).measurable.comp Units.continuous_val.measurable))
  have hemb_prod : MeasurableEmbedding
      ((ideleProdUnitsEquiv K).symm :
        (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ → IdeleGroup (𝓞 K) K) :=
    (ideleProdUnitsEquiv K).symm.toHomeomorph.measurableEmbedding
  have hset_eq :
      ((canonicalIdeleNormSection K '' Set.Icc 1 T) *
          ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) '' baseNormOneCell K)) =
        (ideleProdUnitsEquiv K).symm ''
          (((infiniteIdelesEquivMixedUnits K).symm '' A) ×ˢ
            (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) := by
    rw [← image_ideleProdUnitsEquiv_canonicalSection_baseCell K T,
      ← Set.image_comp]
    have hcomp : ((ideleProdUnitsEquiv K).symm : _ → _) ∘ (ideleProdUnitsEquiv K) = id :=
      funext fun x ↦ (ideleProdUnitsEquiv K).symm_apply_apply x
    rw [hcomp, Set.image_id]
  rw [hset_eq, ideleMulHaar, hemb_prod.map_apply,
    Set.preimage_image_eq _ (ideleProdUnitsEquiv K).symm.injective,
    Measure.prod_prod, finiteIdeleMulHaar_integralUnits K, mul_one]
  have hemb_inf : MeasurableEmbedding
      ((infiniteIdelesEquivMixedUnits K).symm : (mixedSpace K)ˣ → (InfiniteAdeleRing K)ˣ) :=
    (infiniteIdelesEquivMixedUnits K).symm.toHomeomorph.measurableEmbedding
  rw [infiniteIdeleMulHaar, hemb_inf.map_apply,
    Set.preimage_image_eq _ (infiniteIdelesEquivMixedUnits K).symm.injective,
    mixedUnitsMulHaar_apply K hA_meas]
  have hval_A : (Units.val '' A : Set (mixedSpace K)) =
      unitMixedDomain K ∩ {x : mixedSpace K | 1 ≤ mixedEmbedding.norm x ∧
        mixedEmbedding.norm x ≤ ((T : ℝ≥0) : ℝ)} := by
    ext x
    simp only [Set.mem_image, A, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hd, h1, h2⟩, rfl⟩
      exact ⟨hd, h1, h2⟩
    · rintro ⟨hd, h1, h2⟩
      have hu : IsUnit x := isUnit_of_mem_unitMixedDomain hd
      exact ⟨hu.unit, ⟨hd, h1, h2⟩, rfl⟩
  have hT_real : (1 : ℝ) ≤ ((T : ℝ≥0) : ℝ) := hT
  rw [hval_A, setLIntegral_inv_norm_unitMixedDomain_shell K hT_real,
    volume_unitMixedDomain_normLeOne K, mul_left_comm]
  congr 1
  have hden_pos : (0 : ℝ) < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos K)
  have h2_eq : ((2 : ℝ≥0∞) ^ nrComplexPlaces K) = ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [h2_eq, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow]
  ring

/-- **Exact Tate shell volume formula for `s([1, T]) · E_K¹`** under `ideleMulHaar K`:
for every `T : ℝ≥0ˣ` with `1 ≤ T`,
`ideleMulHaar K ((canonicalIdeleNormSection K '' Set.Icc 1 T) * E_K¹) =`
`log T * (2 ^ r₁ * (2π) ^ r₂ * R_K * h_K / w_K)`. -/
theorem ideleMulHaar_canonicalSection_Icc_mul_fundamentalDomain {T : ℝ≥0ˣ} (hT : (1 : ℝ≥0ˣ) ≤ T) :
    ideleMulHaar K
        ((canonicalIdeleNormSection K '' Set.Icc 1 T) *
          ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) ''
            normOneIdeleFundamentalDomain K)) =
      ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) *
        ENNReal.ofReal
          ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K *
            (classNumber K : ℝ) / (torsionOrder K : ℝ)) := by
  classical
  let cell (c : ClassGroup (𝓞 K)) : Set (IdeleGroup (𝓞 K) K) :=
    ((classGroupNormOneRep K c : IdeleGroup (𝓞 K) K) * ·) ''
      ((canonicalIdeleNormSection K '' Set.Icc 1 T) *
        ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) '' baseNormOneCell K))
  have hunion :
      (canonicalIdeleNormSection K '' Set.Icc 1 T) *
          ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) ''
            normOneIdeleFundamentalDomain K) =
        ⋃ c : ClassGroup (𝓞 K), cell c := by
    ext x
    simp only [Set.mem_mul, Set.mem_image, mem_normOneIdeleFundamentalDomain_iff,
      Set.mem_iUnion, cell]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨_, ⟨c, y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨c, canonicalIdeleNormSection K t * (y : IdeleGroup (𝓞 K) K),
        ⟨canonicalIdeleNormSection K t, ⟨t, ht, rfl⟩, (y : IdeleGroup (𝓞 K) K),
          ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      rw [Subgroup.coe_mul]
      ac_rfl
    · rintro ⟨c, _, ⟨_, ⟨t, ht, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨canonicalIdeleNormSection K t, ⟨t, ht, rfl⟩,
        ((classGroupNormOneRep K c * y : normOneIdeleGroup K) : IdeleGroup (𝓞 K) K),
        ⟨classGroupNormOneRep K c * y, ⟨c, y, hy, rfl⟩, rfl⟩, ?_⟩
      rw [Subgroup.coe_mul]
      ac_rfl
  have hdisj : Pairwise (Function.onFun Disjoint cell) := by
    intro c₁ c₂ hne
    change Disjoint (cell c₁) (cell c₂)
    rw [Set.disjoint_left]
    rintro x ⟨z₁, ⟨_, ⟨t₁, _, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, rfl⟩, rfl⟩
      ⟨z₂, ⟨_, ⟨t₂, _, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, h2⟩
    have hy₁' := mem_baseNormOneCell_iff.mp hy₁
    have hy₂' := mem_baseNormOneCell_iff.mp hy₂
    have hc1 : FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K
          ((classGroupNormOneRep K c₁ : IdeleGroup (𝓞 K) K) *
            (canonicalIdeleNormSection K t₁ * (y₁ : IdeleGroup (𝓞 K) K)))) = c₁ := by
      simp only [map_mul, toFiniteIdele_canonicalIdeleNormSection, one_mul,
        toClassGroup_classGroupNormOneRep]
      have hy_ker : IdeleGroup.toFiniteIdele (𝓞 K) K (y₁ : IdeleGroup (𝓞 K) K) ∈
          (FiniteAdeleRing.toClassGroup (𝓞 K) K).ker := by
        rw [FiniteAdeleRing.ker_toClassGroup]
        exact Subgroup.mem_sup_left hy₁'.2
      rw [MonoidHom.mem_ker.mp hy_ker, mul_one]
    have hc2 : FiniteAdeleRing.toClassGroup (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K
          ((classGroupNormOneRep K c₂ : IdeleGroup (𝓞 K) K) *
            (canonicalIdeleNormSection K t₂ * (y₂ : IdeleGroup (𝓞 K) K)))) = c₂ := by
      simp only [map_mul, toFiniteIdele_canonicalIdeleNormSection, one_mul,
        toClassGroup_classGroupNormOneRep]
      have hy_ker : IdeleGroup.toFiniteIdele (𝓞 K) K (y₂ : IdeleGroup (𝓞 K) K) ∈
          (FiniteAdeleRing.toClassGroup (𝓞 K) K).ker := by
        rw [FiniteAdeleRing.ker_toClassGroup]
        exact Subgroup.mem_sup_left hy₂'.2
      rw [MonoidHom.mem_ker.mp hy_ker, mul_one]
    dsimp only at h2
    rw [h2] at hc2
    exact hne (hc1.symm.trans hc2)
  have hmeas_base : MeasurableSet
      ((canonicalIdeleNormSection K '' Set.Icc 1 T) *
        ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) '' baseNormOneCell K)) := by
    let θ := ideleSectionEquiv (canonicalIdeleNormSection K)
      (ideleNorm_canonicalIdeleNormSection (K := K))
    have hemb : MeasurableEmbedding (θ : ℝ≥0ˣ × normOneIdeleGroup K → IdeleGroup (𝓞 K) K) :=
      θ.toHomeomorph.measurableEmbedding
    have hset :
        (canonicalIdeleNormSection K '' Set.Icc 1 T) *
            ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) '' baseNormOneCell K) =
          θ '' (Set.Icc 1 T ×ˢ baseNormOneCell K) := by
      ext x
      simp only [Set.mem_mul, Set.mem_image, Set.mem_prod, Prod.exists, θ,
        ideleSectionEquiv_apply]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨t, y, ⟨ht, hy⟩, rfl⟩
      · rintro ⟨t, y, ⟨ht, hy⟩, rfl⟩
        exact ⟨canonicalIdeleNormSection K t, ⟨t, ht, rfl⟩, y, ⟨y, hy, rfl⟩, rfl⟩
    rw [hset]
    exact hemb.measurableSet_image.mpr
      ((measurableSet_posReal_Icc 1 T).prod measurableSet_baseNormOneCell)
  have hmeas_cell : ∀ c : ClassGroup (𝓞 K), MeasurableSet (cell c) := fun c ↦
    (Homeomorph.mulLeft (classGroupNormOneRep K c : IdeleGroup (𝓞 K) K)).measurableEmbedding
      |>.measurableSet_image.mpr hmeas_base
  rw [hunion, measure_iUnion hdisj hmeas_cell]
  have hcell_eq : ∀ c : ClassGroup (𝓞 K),
      ideleMulHaar K (cell c) =
        ideleMulHaar K
          ((canonicalIdeleNormSection K '' Set.Icc 1 T) *
            ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) '' baseNormOneCell K)) :=
    fun c ↦ by
      have hpre : cell c =
          (((classGroupNormOneRep K c : IdeleGroup (𝓞 K) K)⁻¹) * ·) ⁻¹'
            ((canonicalIdeleNormSection K '' Set.Icc 1 T) *
              ((Subtype.val : normOneIdeleGroup K → IdeleGroup (𝓞 K) K) '' baseNormOneCell K)) := by
        ext x
        simp only [cell, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨(classGroupNormOneRep K c : IdeleGroup (𝓞 K) K)⁻¹ * x, hx, by simp⟩
      rw [hpre, measure_preimage_mul]
  simp_rw [hcell_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ideleMulHaar_canonicalSection_Icc_mul_baseCell K hT]
  have hcl_nat : Nat.card (ClassGroup (𝓞 K)) = classNumber K := by
    rw [classNumber, Nat.card_eq_fintype_card]
  have hcl : (Nat.card (ClassGroup (𝓞 K)) : ℝ≥0∞) = ENNReal.ofReal (classNumber K : ℝ) := by
    rw [hcl_nat, ENNReal.ofReal_natCast]
  rw [hcl, ← mul_assoc, mul_comm (ENNReal.ofReal (classNumber K : ℝ)), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  dsimp only [nrRealPlaces, nrComplexPlaces]
  simp only [Nat.card_eq_fintype_card]
  ring

/-- **Exact norm-one fundamental domain volume under `ideleMulHaar K`**:
the induced norm-one Haar measure of `normOneIdeleFundamentalDomain K` equals
`2 ^ r₁ * (2π) ^ r₂ * R_K * h_K / w_K`. -/
theorem inducedNormOneHaar_ideleMulHaar_fundamentalDomain :
    inducedNormOneHaar (ideleNormHom K) (canonicalIdeleNormSection K)
        (fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection])
        (ideleMulHaar K) (normOneIdeleFundamentalDomain K) =
      ENNReal.ofReal
        ((2 : ℝ) ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K *
          (classNumber K : ℝ) / (torsionOrder K : ℝ)) := by
  have hmeas : MeasurableSet
      (normOneIdeleFundamentalDomain K : Set (ideleNormHom K).toMonoidHom.ker) :=
    measurableSet_normOneIdeleFundamentalDomain
  have happly := inducedNormOneHaar_apply (ideleNormHom K) (canonicalIdeleNormSection K)
    (fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection])
    (ideleMulHaar K) hmeas
  have h := ideleMulHaar_canonicalSection_Icc_mul_fundamentalDomain K one_le_expOneUnits
  rw [coe_expOneUnits, Real.log_exp, ENNReal.ofReal_one, one_mul] at h
  exact happly.trans h

/-- **Exact norm-one fundamental domain volume under `tamagawaIdeleHaar K`**:
the induced norm-one Haar measure of `normOneIdeleFundamentalDomain K` equals
`ENNReal.ofReal (NumberField.dedekindZeta_residue K)`. -/
theorem inducedNormOneHaar_tamagawaIdeleHaar_fundamentalDomain :
    inducedNormOneHaar (ideleNormHom K) (canonicalIdeleNormSection K)
        (fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection])
        (tamagawaIdeleHaar K) (normOneIdeleFundamentalDomain K) =
      ENNReal.ofReal (NumberField.dedekindZeta_residue K) := by
  have hmeas : MeasurableSet
      (normOneIdeleFundamentalDomain K : Set (ideleNormHom K).toMonoidHom.ker) :=
    measurableSet_normOneIdeleFundamentalDomain
  have happly := inducedNormOneHaar_apply (ideleNormHom K) (canonicalIdeleNormSection K)
    (fun t ↦ by rw [ideleNormHom_apply, ideleNorm_canonicalIdeleNormSection])
    (tamagawaIdeleHaar K) hmeas
  have h := ideleMulHaar_canonicalSection_Icc_mul_fundamentalDomain K one_le_expOneUnits
  rw [coe_expOneUnits, Real.log_exp, ENNReal.ofReal_one, one_mul] at h
  refine happly.trans ?_
  rw [tamagawaIdeleHaar, _root_.smul_apply, smul_eq_mul]
  refine (congrArg (ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|)⁻¹ * ·) h).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), NumberField.dedekindZeta_residue_def]
  congr 1
  ring

end NumberField.IdeleClassHaar
