/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Archimedean zeta integrals of Hecke characters

For a number field `K`, the infinite ideles `(InfiniteAdeleRing K)ˣ` embed as an open dense
multiplicative subgroup of the Minkowski mixed space `mixedSpace K` whose complement has Lebesgue
measure zero. Pulling back `|x|⁻¹ dx` (where `|x| = mixedEmbedding.norm x`) along this open
embedding yields the canonical multiplicative Haar measure `infiniteMulHaar K` on
`(InfiniteAdeleRing K)ˣ` with respect to its Borel σ-algebra.

For a Hecke character `c` of `K` and a Schwartz function `f_∞ : 𝓢(mixedSpace K, ℂ)`, the
archimedean zeta integral `archimedeanZeta f_∞ c` integrates `f_∞(g) * c.infinitePart(g)` against
`infiniteMulHaar K`. It converges absolutely for `c.shift > 0`, is holomorphic on
`{s : ℂ | -χ.shift < s.re}` for the twist `χ * normPow K s`, and has strictly positive real part
on `(0, ∞)` for the standard archimedean Gaussian and `χ = 1`.

## Main declarations

* `HeckeCharacter.infinitePart`, `HeckeCharacter.infinitePart_apply_eq_prod`,
  `HeckeCharacter.norm_infinitePart_apply`, `HeckeCharacter.coe_infinitePart_mul_normPow`
* `infiniteUnitsToMixed`, `isOpenEmbedding_infiniteUnitsToMixed`, `range_infiniteUnitsToMixed`,
  `volume_compl_range_infiniteUnitsToMixed`
* `infiniteMulHaar`, `isHaarMeasure_infiniteMulHaar`, `integrable_infiniteMulHaar_iff`,
  `integral_infiniteMulHaar_comp`
* `archimedeanZeta`, `integrable_archimedeanZeta`, `differentiableOn_archimedeanZeta`,
  `analyticOnNhd_archimedeanZeta`
* `archimedeanZeta_archGaussian_re_pos`, `archimedeanZeta_archGaussian_ne_zero`
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Real Topology

attribute [local instance] Classical.propDecidable

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K]

/-! ### Open embedding of infinite ideles into the mixed space -/

variable (K) in
/-- The embedding of the infinite ideles `(InfiniteAdeleRing K)ˣ` into the Minkowski mixed space
`mixedSpace K`, sending a unit to the mixed-space image of its underlying infinite adele. -/
def infiniteUnitsToMixed :
    (NumberField.InfiniteAdeleRing K)ˣ → NumberField.mixedEmbedding.mixedSpace K :=
  fun g ↦ NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K
    (g : NumberField.InfiniteAdeleRing K)

/-- Defining formula for `infiniteUnitsToMixed K`. -/
theorem infiniteUnitsToMixed_apply (g : (NumberField.InfiniteAdeleRing K)ˣ) :
    infiniteUnitsToMixed K g =
      NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K
        (g : NumberField.InfiniteAdeleRing K) := by
  rfl

/-- `infiniteUnitsToMixed K` sends the identity unit to `1` in `mixedSpace K`. -/
@[simp]
theorem infiniteUnitsToMixed_one : infiniteUnitsToMixed K 1 = 1 :=
  map_one (InfiniteAdeleRing.ringEquiv_mixedSpace K)

/-- `infiniteUnitsToMixed K` is multiplicative. -/
@[simp]
theorem infiniteUnitsToMixed_mul (g h : (InfiniteAdeleRing K)ˣ) :
    infiniteUnitsToMixed K (g * h) =
      infiniteUnitsToMixed K g * infiniteUnitsToMixed K h :=
  map_mul (InfiniteAdeleRing.ringEquiv_mixedSpace K) (g : InfiniteAdeleRing K)
    (h : InfiniteAdeleRing K)

variable [NumberField K]

private lemma continuous_ofInfiniteIdele :
    Continuous (NumberField.IdeleGroup.ofInfiniteIdele (𝓞 K) K) := by
  have hc : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦
      ((IdeleGroup.ofInfiniteIdele (𝓞 K) K g : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) := by
    simp only [IdeleGroup.coe_ofInfiniteIdele]
    exact Units.continuous_val.prodMk continuous_const
  refine Units.continuous_iff.mpr ⟨hc, ?_⟩
  have hinv (g : (InfiniteAdeleRing K)ˣ) :
      ((IdeleGroup.ofInfiniteIdele (𝓞 K) K g)⁻¹ : IdeleGroup (𝓞 K) K) =
        IdeleGroup.ofInfiniteIdele (𝓞 K) K g⁻¹ :=
    (map_inv (IdeleGroup.ofInfiniteIdele (𝓞 K) K) g).symm
  simp only [hinv]; exact hc.comp continuous_inv

private lemma mixedEmbedding_norm_eq_ideleNorm_ofInfiniteIdele (g : (InfiniteAdeleRing K)ˣ) :
    mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K (g : InfiniteAdeleRing K)) =
      ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K g) : ℝ≥0) : ℝ) := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.ofInfiniteIdele (𝓞 K) K g) ∈
      IsDedekindDomain.FiniteAdeleRing.integralUnits (𝓞 K) K := by
    rw [IdeleGroup.toFiniteIdele_ofInfiniteIdele]; exact one_mem _
  simpa [IdeleGroup.coe_ofInfiniteIdele] using mixedEmbedding_norm_eq_ideleNorm hfin

/-! ### Infinite part of a Hecke character -/

namespace HeckeCharacter

/-- The **infinite part** of a Hecke character `c`: the continuous character of the infinite
ideles `(InfiniteAdeleRing K)ˣ` obtained by restricting `c` along the canonical embedding into the
idele class group. -/
def infinitePart (c : HeckeCharacter K) : (NumberField.InfiniteAdeleRing K)ˣ →ₜ* ℂˣ :=
  c.comp ((Subgroup.quotientMkContinuousMonoidHom _).comp
    ⟨NumberField.IdeleGroup.ofInfiniteIdele (𝓞 K) K, continuous_ofInfiniteIdele⟩)

/-- Evaluating `c.infinitePart` at an infinite idele `g` agrees with evaluating `c` on the idele
class of `ofInfiniteIdele g`. -/
@[simp]
theorem infinitePart_apply (c : HeckeCharacter K) (g : (NumberField.InfiniteAdeleRing K)ˣ) :
    c.infinitePart g =
      c ((IdeleGroup.ofInfiniteIdele (𝓞 K) K g : IdeleGroup (𝓞 K) K) :
        IdeleClassGroup (𝓞 K) K) := by
  simp only [infinitePart, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.coe_mk, Subgroup.quotientMkContinuousMonoidHom_apply]

/-- The infinite part of a Hecke character factors as the product of its local components over
all infinite places of `K`. -/
theorem infinitePart_apply_eq_prod (c : HeckeCharacter K)
    (g : (NumberField.InfiniteAdeleRing K)ˣ) :
    c.infinitePart g =
      ∏ w : NumberField.InfinitePlace K,
        c.infiniteComponent w
          (w.ideleInfiniteCoord (NumberField.IdeleGroup.ofInfiniteIdele (𝓞 K) K g)) := by
  have hprod : ∏ w : NumberField.InfinitePlace K,
        IdeleGroup.ofCompletion (𝓞 K) K w
          (w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K g)) =
      IdeleGroup.ofInfiniteIdele (𝓞 K) K g := by
    simpa [IdeleGroup.toFiniteIdele_ofInfiniteIdele] using
      IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele
        (R := 𝓞 K) (K := K) (IdeleGroup.ofInfiniteIdele (𝓞 K) K g)
  rw [infinitePart_apply]; conv_lhs => rw [← hprod]
  change c (QuotientGroup.mk' _ _) = _
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun w _ ↦ by
    rw [infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]; rfl

/-- The modulus of the infinite part of a Hecke character `c` at `g` is the `c.shift`-th power of
the mixed norm of `g`. -/
theorem norm_infinitePart_apply (c : HeckeCharacter K)
    (g : (NumberField.InfiniteAdeleRing K)ˣ) :
    ‖(c.infinitePart g : ℂ)‖ =
      NumberField.mixedEmbedding.norm
        (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K
          (g : NumberField.InfiniteAdeleRing K)) ^ c.shift := by
  rw [infinitePart_apply, norm_apply_eq_rpow_shift, ideleClassNorm_mk,
    mixedEmbedding_norm_eq_ideleNorm_ofInfiniteIdele]

/-- Twisting a Hecke character `χ` by `normPow K s` multiplies its infinite part at `g` by
`mixedEmbedding.norm(g) ^ s`. -/
theorem coe_infinitePart_mul_normPow (χ : HeckeCharacter K) (s : ℂ)
    (g : (NumberField.InfiniteAdeleRing K)ˣ) :
    ((χ * HeckeCharacter.normPow K s).infinitePart g : ℂ) =
      (χ.infinitePart g : ℂ) *
        (NumberField.mixedEmbedding.norm
          (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K
            (g : NumberField.InfiniteAdeleRing K)) : ℂ) ^ s := by
  rw [infinitePart_apply, infinitePart_apply, ContinuousMonoidHom.mul_apply, Units.val_mul,
    normPow_apply, ideleClassNorm_mk, mixedEmbedding_norm_eq_ideleNorm_ofInfiniteIdele]

end HeckeCharacter

/-! ### Multiplicative Haar measure on the infinite ideles -/

variable (K) in
/-- The embedding `infiniteUnitsToMixed K` of the infinite ideles into the Minkowski mixed space
is an open embedding. -/
theorem isOpenEmbedding_infiniteUnitsToMixed :
    Topology.IsOpenEmbedding (infiniteUnitsToMixed K) := by
  have hcomp : Topology.IsOpenEmbedding
      ((InfiniteAdeleRing.homeomorphMixedSpace K : InfiniteAdeleRing K → mixedSpace K) ∘
        Units.val) :=
    (InfiniteAdeleRing.homeomorphMixedSpace K).isOpenEmbedding.comp
      (IsOpenUnits.isOpenEmbedding_unitsVal (M := (v : InfinitePlace K) → v.Completion))
  have heq :
      ((InfiniteAdeleRing.homeomorphMixedSpace K : InfiniteAdeleRing K → mixedSpace K) ∘
        Units.val) = infiniteUnitsToMixed K := by
    ext g
    · exact congrFun (congrArg Prod.fst
        (InfiniteAdeleRing.homeomorphMixedSpace_apply K (g : InfiniteAdeleRing K))) _
    · exact congrFun (congrArg Prod.snd
        (InfiniteAdeleRing.homeomorphMixedSpace_apply K (g : InfiniteAdeleRing K))) _
  rwa [heq] at hcomp

variable (K) in
omit [NumberField K] in
/-- The range of `infiniteUnitsToMixed K` consists precisely of the units of `mixedSpace K`. -/
theorem range_infiniteUnitsToMixed :
    Set.range (infiniteUnitsToMixed K) =
      {x : NumberField.mixedEmbedding.mixedSpace K | IsUnit x} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, infiniteUnitsToMixed]
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.isUnit.map (InfiniteAdeleRing.ringEquiv_mixedSpace K), fun hx ↦ ?_⟩
  have hinv : IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x) :=
    hx.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  exact ⟨hinv.unit, by rw [IsUnit.unit_spec, RingEquiv.apply_symm_apply]⟩

variable (K) in
/-- The complement of the range of `infiniteUnitsToMixed K` in `mixedSpace K` has Lebesgue
measure zero. -/
theorem volume_compl_range_infiniteUnitsToMixed :
    MeasureTheory.volume (Set.range (infiniteUnitsToMixed K))ᶜ = 0 := by
  rw [range_infiniteUnitsToMixed]
  have hcompl :
      ({x : mixedSpace K | IsUnit x} : Set (mixedSpace K))ᶜ =
        (⋃ w : {w : InfinitePlace K // w.IsReal}, {x : mixedSpace K | x.1 w = 0}) ∪
        (⋃ w : {w : InfinitePlace K // w.IsComplex}, {x : mixedSpace K | x.2 w = 0}) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero, not_not,
      mixedEmbedding.norm_eq_zero_iff]
    constructor
    · rintro ⟨w, hw⟩
      rcases w.isReal_or_isComplex with hr | hc
      · exact Or.inl ⟨⟨w, hr⟩, by simpa [normAtPlace_apply_of_isReal hr] using hw⟩
      · exact Or.inr ⟨⟨w, hc⟩, by simpa [normAtPlace_apply_of_isComplex hc] using hw⟩
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
      · exact ⟨w.1, by simp [normAtPlace_apply_of_isReal w.2, hw]⟩
      · exact ⟨w.1, by simp [normAtPlace_apply_of_isComplex w.2, hw]⟩
  rw [hcompl]
  refine measure_union_null (measure_iUnion_null fun w ↦ ?_) (measure_iUnion_null fun w ↦ ?_)
  · let L : mixedSpace K →ₗ[ℝ] ℝ := (LinearMap.proj w).comp (LinearMap.fst ℝ _ _)
    refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
    have h1 : (1 : mixedSpace K) ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    simp [L] at h1
  · let L : mixedSpace K →ₗ[ℝ] ℂ := (LinearMap.proj w).comp (LinearMap.snd ℝ _ _)
    refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
    have h1 : (1 : mixedSpace K) ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    simp [L] at h1

private lemma ae_norm_pos_mixedSpace :
    ∀ᵐ x : mixedSpace K ∂volume, 0 < mixedEmbedding.norm x := by
  have hmem : ∀ᵐ x : mixedSpace K ∂volume, x ∈ Set.range (infiniteUnitsToMixed K) :=
    mem_ae_iff.mpr (volume_compl_range_infiniteUnitsToMixed K)
  filter_upwards [hmem] with x hx
  rw [range_infiniteUnitsToMixed] at hx
  exact lt_of_le_of_ne (mixedEmbedding.norm_nonneg x)
    (TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp hx).symm

variable (K) in
private def mixedNormInvDensity : mixedSpace K → ℝ≥0∞ :=
  fun x ↦ ENNReal.ofReal (mixedEmbedding.norm x)⁻¹

private lemma measurable_mixedNormInvDensity : Measurable (mixedNormInvDensity K) :=
  ((mixedEmbedding.continuous_norm K).measurable.inv).ennreal_ofReal

variable (K) in
/-- The canonical multiplicative Haar measure on `(InfiniteAdeleRing K)ˣ`, defined on the Borel
σ-algebra as the pullback along `infiniteUnitsToMixed K` of `|x|⁻¹ dx` on `mixedSpace K`. -/
def infiniteMulHaar :
    @MeasureTheory.Measure (NumberField.InfiniteAdeleRing K)ˣ (borel _) :=
  @MeasureTheory.Measure.comap _ _ (borel _) _ (infiniteUnitsToMixed K)
    (MeasureTheory.volume.withDensity fun x ↦
      ENNReal.ofReal (NumberField.mixedEmbedding.norm x)⁻¹)

private lemma measurableEmbedding_infiniteUnitsToMixed :
    @MeasurableEmbedding _ _ (borel _) _ (infiniteUnitsToMixed K) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  exact (isOpenEmbedding_infiniteUnitsToMixed K).measurableEmbedding

private lemma norm_infiniteUnitsToMixed_pos (g : (InfiniteAdeleRing K)ˣ) :
    0 < mixedEmbedding.norm (infiniteUnitsToMixed K g) :=
  lt_of_le_of_ne (mixedEmbedding.norm_nonneg _)
    (TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero.mp
      (g.isUnit.map (InfiniteAdeleRing.ringEquiv_mixedSpace K))).symm

private lemma withDensity_mixedNormInv_mul_left (c : mixedSpace K)
    (hc : mixedEmbedding.norm c ≠ 0) {s : Set (mixedSpace K)} (hs : MeasurableSet s) :
    (volume.withDensity (mixedNormInvDensity K)) ((c * ·) ⁻¹' s) =
      (volume.withDensity (mixedNormInvDensity K)) s := by
  have hdet : LinearMap.det (Algebra.lmul ℝ (mixedSpace K) c) ≠ 0 := by
    rw [← Algebra.norm_apply, ← abs_ne_zero, mixedEmbedding.abs_algebraNorm]; exact hc
  have hmap : Measure.map (c * ·) volume =
      ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ • (volume : Measure (mixedSpace K)) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
    rwa [abs_inv, ← Algebra.norm_apply, mixedEmbedding.abs_algebraNorm] at h
  have hpre : MeasurableSet ((c * ·) ⁻¹' s) := hs.preimage (continuous_const_mul c).measurable
  rw [withDensity_apply _ hpre, withDensity_apply _ hs, ← lintegral_indicator hpre,
    ← lintegral_indicator hs]
  have hcomp : ∫⁻ x, s.indicator (mixedNormInvDensity K) (c * x) =
      ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ *
        ∫⁻ x, s.indicator (mixedNormInvDensity K) x := by
    have h := lintegral_map (measurable_mixedNormInvDensity.indicator hs)
      (continuous_const_mul c).measurable (μ := volume)
    rw [hmap, lintegral_smul_measure] at h; exact h.symm
  have hpt (x : mixedSpace K) :
      s.indicator (mixedNormInvDensity K) (c * x) =
        ENNReal.ofReal (mixedEmbedding.norm c)⁻¹ *
          ((c * ·) ⁻¹' s).indicator (mixedNormInvDensity K) x := by
    by_cases hx : c * x ∈ s
    · have hx' : x ∈ (c * ·) ⁻¹' s := hx
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx', mixedNormInvDensity,
        map_mul, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr (mixedEmbedding.norm_nonneg c))]
    · have hx' : x ∉ (c * ·) ⁻¹' s := hx
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  simp_rw [hpt] at hcomp
  rw [lintegral_const_mul _ (measurable_mixedNormInvDensity.indicator hpre)] at hcomp
  have hcpos : 0 < mixedEmbedding.norm c := lt_of_le_of_ne (mixedEmbedding.norm_nonneg c) hc.symm
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (inv_pos.mpr hcpos)).ne'
    ENNReal.ofReal_ne_top).mp hcomp

private lemma map_infiniteUnitsToMixed_infiniteMulHaar :
    @Measure.map _ _ (borel _) _ (infiniteUnitsToMixed K) (infiniteMulHaar K) =
      volume.withDensity (mixedNormInvDensity K) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have hrange_ae : Set.range (infiniteUnitsToMixed K) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]; exact volume_compl_range_infiniteUnitsToMixed K
  have hrange_ae' :=
    (withDensity_absolutelyContinuous volume (mixedNormInvDensity K)) hrange_ae
  rw [infiniteMulHaar, measurableEmbedding_infiniteUnitsToMixed.map_comap]
  change (volume.withDensity (mixedNormInvDensity K)).restrict
      (Set.range (infiniteUnitsToMixed K)) =
    volume.withDensity (mixedNormInvDensity K)
  rw [Measure.restrict_congr_set hrange_ae', Measure.restrict_univ]

variable (K) in
/-- The measure `infiniteMulHaar K` is a multiplicative Haar measure on `(InfiniteAdeleRing K)ˣ`
with respect to its Borel σ-algebra. -/
theorem isHaarMeasure_infiniteMulHaar :
    @MeasureTheory.Measure.IsHaarMeasure
      (NumberField.InfiniteAdeleRing K)ˣ _ _ (borel _) (infiniteMulHaar K) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have hemb := measurableEmbedding_infiniteUnitsToMixed (K := K)
  have hopen := isOpenEmbedding_infiniteUnitsToMixed K
  have _ : Measure.IsMulLeftInvariant (infiniteMulHaar K) := by
    refine ⟨fun g ↦ ?_⟩
    ext s hs
    rw [Measure.map_apply (continuous_const_mul g).measurable hs, infiniteMulHaar,
      hemb.comap_apply, hemb.comap_apply]
    have himg : infiniteUnitsToMixed K '' ((g * ·) ⁻¹' s) =
        (infiniteUnitsToMixed K g * ·) ⁻¹' (infiniteUnitsToMixed K '' s) := by
      ext x
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨g * h, hh, infiniteUnitsToMixed_mul g h⟩
      · rintro ⟨h, hh, hx⟩
        refine ⟨g⁻¹ * h, by simpa [Set.mem_preimage] using hh, ?_⟩
        dsimp only at hx
        rw [infiniteUnitsToMixed_mul, hx, ← mul_assoc, ← infiniteUnitsToMixed_mul,
          inv_mul_cancel, infiniteUnitsToMixed_one, one_mul]
    rw [himg]
    exact withDensity_mixedNormInv_mul_left (infiniteUnitsToMixed K g)
      (norm_infiniteUnitsToMixed_pos g).ne' (hemb.measurableSet_image.mpr hs)
  have _ : IsFiniteMeasureOnCompacts (infiniteMulHaar K) := by
    refine ⟨fun C hC ↦ ?_⟩
    rw [infiniteMulHaar, hemb.comap_apply]
    have hCimg : IsCompact (infiniteUnitsToMixed K '' C) := hC.image hopen.continuous
    rw [withDensity_apply _ hCimg.measurableSet]
    have hcont : ContinuousOn (fun x ↦ (mixedEmbedding.norm x)⁻¹)
        (infiniteUnitsToMixed K '' C) := by
      refine ContinuousOn.inv₀ (mixedEmbedding.continuous_norm K).continuousOn ?_
      rintro _ ⟨g, -, rfl⟩; exact (norm_infiniteUnitsToMixed_pos g).ne'
    obtain ⟨M, hM⟩ := hCimg.exists_bound_of_continuousOn hcont
    have hle : ∫⁻ x in infiniteUnitsToMixed K '' C, ENNReal.ofReal (mixedEmbedding.norm x)⁻¹ ≤
        ENNReal.ofReal M * volume (infiniteUnitsToMixed K '' C) := by
      calc ∫⁻ x in infiniteUnitsToMixed K '' C, ENNReal.ofReal (mixedEmbedding.norm x)⁻¹
          ≤ ∫⁻ _ in infiniteUnitsToMixed K '' C, ENNReal.ofReal M :=
            setLIntegral_mono_ae measurable_const.aemeasurable
              (Filter.Eventually.of_forall fun x hx ↦
                ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x hx)))
        _ = ENNReal.ofReal M * volume (infiniteUnitsToMixed K '' C) := by
            rw [setLIntegral_const]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCimg.measure_lt_top)
  have _ : Measure.IsOpenPosMeasure (infiniteMulHaar K) := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    rw [infiniteMulHaar, hemb.comap_apply]
    have hUimg : IsOpen (infiniteUnitsToMixed K '' U) := hopen.isOpenMap U hU
    rw [withDensity_apply _ hUimg.measurableSet]
    intro h0
    have hae := (setLIntegral_eq_zero_iff' hUimg.measurableSet
      measurable_mixedNormInvDensity.aemeasurable).mp h0
    rw [ae_iff] at hae
    have hsub : infiniteUnitsToMixed K '' U ⊆
        {x | ¬ (x ∈ infiniteUnitsToMixed K '' U → mixedNormInvDensity K x = 0)} := by
      rintro _ ⟨g, hg, rfl⟩ h
      exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (norm_infiniteUnitsToMixed_pos g))).ne'
        (h ⟨g, hg, rfl⟩)
    exact hUimg.measure_ne_zero volume (hUne.image _) (measure_mono_null hsub hae)
  exact ⟨⟩

/-- A composition `g ↦ G (infiniteUnitsToMixed K g)` is integrable with respect to
`infiniteMulHaar K` if and only if `x ↦ (mixedEmbedding.norm x)⁻¹ • G x` is integrable with
respect to Lebesgue measure on `mixedSpace K`. -/
theorem integrable_infiniteMulHaar_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : NumberField.mixedEmbedding.mixedSpace K → E) :
    @MeasureTheory.Integrable _ _ _ _ (borel _)
        (fun g ↦ G (infiniteUnitsToMixed K g)) (infiniteMulHaar K) ↔
      MeasureTheory.Integrable
        (fun x : NumberField.mixedEmbedding.mixedSpace K ↦
          (NumberField.mixedEmbedding.norm x)⁻¹ • G x)
        MeasureTheory.volume := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have h1 : Integrable (fun g ↦ G (infiniteUnitsToMixed K g)) (infiniteMulHaar K) ↔
      Integrable G (volume.withDensity (mixedNormInvDensity K)) := by
    rw [← map_infiniteUnitsToMixed_infiniteMulHaar]
    exact (measurableEmbedding_infiniteUnitsToMixed.integrable_map_iff
      (μ := infiniteMulHaar K) (g := G)).symm
  rw [h1, integrable_withDensity_iff_integrable_smul' measurable_mixedNormInvDensity
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [mixedNormInvDensity,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mixedEmbedding.norm_nonneg x))]

/-- Integrating a composition `g ↦ G (infiniteUnitsToMixed K g)` against `infiniteMulHaar K`
equals integrating `x ↦ (mixedEmbedding.norm x)⁻¹ • G x` against Lebesgue measure on
`mixedSpace K`. -/
theorem integral_infiniteMulHaar_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : NumberField.mixedEmbedding.mixedSpace K → E) :
    @MeasureTheory.integral _ _ _ _ (borel _) (infiniteMulHaar K)
        (fun g ↦ G (infiniteUnitsToMixed K g)) =
      ∫ x : NumberField.mixedEmbedding.mixedSpace K,
        (NumberField.mixedEmbedding.norm x)⁻¹ • G x := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  rw [← measurableEmbedding_infiniteUnitsToMixed.integral_map (μ := infiniteMulHaar K) G,
    map_infiniteUnitsToMixed_infiniteMulHaar,
    integral_withDensity_eq_integral_toReal_smul measurable_mixedNormInvDensity
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [mixedNormInvDensity,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mixedEmbedding.norm_nonneg x))]

/-! ### Integrability of radial power weights on `ℝ`, `ℂ`, and `mixedSpace K` -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma mul_rpow_eq_rpow_add_one {t y : ℝ} (ht : 0 < t) :
    t * t ^ y = t ^ (y + 1) := calc
  t * t ^ y = t ^ (1 : ℝ) * t ^ y := by rw [Real.rpow_one]
  _ = t ^ (1 + y) := (Real.rpow_add ht 1 y).symm
  _ = t ^ (y + 1) := by rw [add_comm]

private lemma inv_mul_rpow_eq_rpow_sub_one {t y : ℝ} (ht : 0 < t) :
    t⁻¹ * t ^ y = t ^ (y - 1) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add ht, add_comm (-1 : ℝ), sub_eq_add_neg]

private lemma integrable_real_abs_rpow_mul_inv_one_add_sq {α : ℝ} (hα : 0 < α) (N : ℕ)
    (hN : α < 2 * (N : ℝ)) :
    Integrable (fun x : ℝ ↦ |x| ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ))) := by
  have hcont_pos : ContinuousOn (fun x : ℝ ↦ x ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ))) (Set.Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').mul
      (ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_id.pow 2))
        fun _ _ ↦ Or.inl (by positivity))
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ))) (Set.Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := α - 1) zero_lt_one).mpr
      (by linarith)).mono' ((hcont_pos.mono Set.Ioo_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioo) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h2 : (1 + x ^ 2) ^ (-(N : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    have hnn : 0 ≤ x ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hx.1.le _) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    nlinarith [Real.rpow_nonneg hx.1.le (α - 1)]
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := α - 1 - 2 * (N : ℝ)) (by linarith) zero_lt_one).mono'
      ((hcont_pos.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := zero_lt_one.trans hx
    have h2 : (1 + x ^ 2) ^ (-(N : ℝ)) ≤ x ^ (-(2 * (N : ℝ))) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hxpos.le, Real.rpow_natCast,
        show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
      exact inv_anti₀ (pow_pos (sq_pos_of_pos hxpos) N)
        (pow_le_pow_left₀ (sq_nonneg x) (by linarith) N)
    have hnn : 0 ≤ x ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hxpos.le _) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    calc x ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ))
        ≤ x ^ (α - 1) * x ^ (-(2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (α - 1 - 2 * (N : ℝ)) := by rw [← Real.rpow_add hxpos]; ring_nf
  have hint_pos : IntegrableOn (fun x : ℝ ↦ |x| ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ)))
      (Set.Ioi 0) := by
    have hunion : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
      have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := mem_ae_iff.mpr (by simp)
      filter_upwards [hne1] with x hx
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ zero_lt_one.trans h'),
        fun h0 ↦ (lt_or_gt_of_ne hx).imp (fun hlt ↦ ⟨h0, hlt⟩) id⟩
    exact ((hint_Ioo.union hint_Ioi).congr_set_ae hunion.symm).congr_fun
      (fun x hx ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun x : ℝ ↦ |x| ^ (α - 1) * (1 + x ^ 2) ^ (-(N : ℝ)))
      (Set.Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def] using hint_pos
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hint_neg, hint_pos⟩

private lemma integrable_complex_norm_rpow_mul_inv_one_add_sq {α : ℝ} (hα : 0 < α) (N : ℕ)
    (hN : α < (N : ℝ)) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ (2 * α - 2) * (1 + ‖z‖ ^ 2) ^ (-(N : ℝ))) := by
  refine ⟨((continuous_norm.measurable.pow_const _).mul
      ((measurable_const.add
        (continuous_norm.measurable.pow_const 2)).pow_const _)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hl : ∫⁻ z : ℂ, ENNReal.ofReal ‖‖z‖ ^ (2 * α - 2) * (1 + ‖z‖ ^ 2) ^ (-(N : ℝ))‖ =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 * ENNReal.ofReal (p.1 ^ (2 * α - 2) * (1 + p.1 ^ 2) ^ (-(N : ℝ))) := by
    rw [← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp ↦ ?_
    have hp1 : 0 < p.1 := hp.1
    have hnn : 0 ≤ p.1 ^ (2 * α - 2) * (1 + p.1 ^ 2) ^ (-(N : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hp1.le _) (by positivity)
    simp only [smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hp1, Real.norm_of_nonneg hnn]
  rw [hl, Complex.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_r : Measurable fun r : ℝ ↦
      ENNReal.ofReal (r ^ (2 * α - 1) * (1 + r ^ 2) ^ (-(N : ℝ))) :=
    ((measurable_id.pow_const _).mul
      ((measurable_const.add (measurable_id.pow_const 2)).pow_const _)).ennreal_ofReal
  have hmem : ∀ᵐ p ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioo (-π) π))), p.1 ∈ Set.Ioi (0 : ℝ) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr <|
      (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ Filter.Eventually.of_forall fun _ ↦ hr
  have hcongr :
      ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal p.1 * ENNReal.ofReal (p.1 ^ (2 * α - 2) * (1 + p.1 ^ 2) ^ (-(N : ℝ)))
          ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-π) π))) =
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (p.1 ^ (2 * α - 1) * (1 + p.1 ^ 2) ^ (-(N : ℝ))) * 1
          ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-π) π))) := by
    refine lintegral_congr_ae (hmem.mono fun p hp ↦ ?_)
    dsimp only; have hp1 : 0 < p.1 := hp
    rw [mul_one, ← ENNReal.ofReal_mul hp1.le, ← mul_assoc, mul_rpow_eq_rpow_add_one hp1]; ring_nf
  rw [hcongr, lintegral_prod_mul hmeas_r.aemeasurable measurable_const.aemeasurable,
    lintegral_one, Measure.restrict_apply_univ]
  have hint_r : IntegrableOn (fun r : ℝ ↦ r ^ (2 * α - 1) * (1 + r ^ 2) ^ (-(N : ℝ))) (Set.Ioi 0) :=
    (integrable_real_abs_rpow_mul_inv_one_add_sq (α := 2 * α) (by linarith) N
      (by linarith)).integrableOn.congr_fun (fun r hr ↦ by simp [abs_of_pos hr]) measurableSet_Ioi
  have hfin_r : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * α - 1) * (1 + r ^ 2) ^ (-(N : ℝ))) < ∞ := by
    have h := hint_r.2; rw [hasFiniteIntegral_iff_norm] at h
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_) h
    have hnn : 0 ≤ r ^ (2 * α - 1) * (1 + r ^ 2) ^ (-(N : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hr.le _) (by positivity)
    rw [Real.norm_of_nonneg hnn]
  exact ENNReal.mul_lt_top hfin_r (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

private lemma integrable_mixedSpace_norm_rpow_mul_decay {α : ℝ} (hα : 0 < α) (N : ℕ)
    (hN : α < (N : ℝ)) :
    Integrable (fun x : mixedSpace K ↦
      mixedEmbedding.norm x ^ (α - 1) *
        (∏ w : {w : InfinitePlace K // w.IsReal}, (1 + (x.1 w) ^ 2) ^ (-(N : ℝ))) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, (1 + ‖x.2 w‖ ^ 2) ^ (-(N : ℝ)))) := by
  have hreal : Integrable (fun y : {w : InfinitePlace K // w.IsReal} → ℝ ↦
      ∏ w, |y w| ^ (α - 1) * (1 + (y w) ^ 2) ^ (-(N : ℝ))) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod
      (f := fun (_ : {w : InfinitePlace K // w.IsReal}) (t : ℝ) ↦
        |t| ^ (α - 1) * (1 + t ^ 2) ^ (-(N : ℝ)))
      (μ := fun _ ↦ (volume : Measure ℝ))
      fun _ ↦ integrable_real_abs_rpow_mul_inv_one_add_sq hα N (by linarith)
  have hcplx : Integrable (fun z : {w : InfinitePlace K // w.IsComplex} → ℂ ↦
      ∏ w, ‖z w‖ ^ (2 * α - 2) * (1 + ‖z w‖ ^ 2) ^ (-(N : ℝ))) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod
      (f := fun (_ : {w : InfinitePlace K // w.IsComplex}) (z : ℂ) ↦
        ‖z‖ ^ (2 * α - 2) * (1 + ‖z‖ ^ 2) ^ (-(N : ℝ)))
      (μ := fun _ ↦ (volume : Measure ℂ))
      fun _ ↦ integrable_complex_norm_rpow_mul_inv_one_add_sq hα N hN
  have hprod : Integrable (fun x : mixedSpace K ↦
      (∏ w : {w : InfinitePlace K // w.IsReal},
        |x.1 w| ^ (α - 1) * (1 + (x.1 w) ^ 2) ^ (-(N : ℝ))) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        ‖x.2 w‖ ^ (2 * α - 2) * (1 + ‖x.2 w‖ ^ 2) ^ (-(N : ℝ)))) := by
    rw [Measure.volume_eq_prod ({w : InfinitePlace K // w.IsReal} → ℝ)
      ({w : InfinitePlace K // w.IsComplex} → ℂ)]
    exact hreal.mul_prod hcplx
  refine hprod.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnorm_split :
      mixedEmbedding.norm x ^ (α - 1) =
        (∏ w : {w : InfinitePlace K // w.IsReal}, |x.1 w| ^ (α - 1)) *
          ∏ w : {w : InfinitePlace K // w.IsComplex}, ‖x.2 w‖ ^ (2 * α - 2) := by
    rw [mixedEmbedding.norm_apply, InfinitePlace.prod_eq_prod_mul_prod,
      Real.mul_rpow (Finset.prod_nonneg fun w _ ↦ pow_nonneg (normAtPlace_nonneg _ _) _)
        (Finset.prod_nonneg fun w _ ↦ pow_nonneg (normAtPlace_nonneg _ _) _),
      finset_prod_rpow _ _ _ (fun w _ ↦ pow_nonneg (normAtPlace_nonneg _ _) _),
      finset_prod_rpow _ _ _ (fun w _ ↦ pow_nonneg (normAtPlace_nonneg _ _) _)]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      simp [normAtPlace_apply_of_isReal w.2, InfinitePlace.mult, w.2]
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hc : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.2
      rw [normAtPlace_apply_of_isComplex w.2, InfinitePlace.mult, ite_eq_right hc,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
  dsimp only
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnorm_split]
  ring

private lemma prod_one_add_sq_pow_le_one_add_norm_sq_pow (N : ℕ) (x : mixedSpace K) :
    (1 + ‖x‖ ^ 2) ^ (-(N : ℝ) * (Fintype.card (InfinitePlace K) : ℝ)) ≤
      (∏ w : {w : InfinitePlace K // w.IsReal}, (1 + (x.1 w) ^ 2) ^ (-(N : ℝ))) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, (1 + ‖x.2 w‖ ^ 2) ^ (-(N : ℝ))) := by
  have hcard :
      Fintype.card {w : InfinitePlace K // w.IsReal} +
        Fintype.card {w : InfinitePlace K // w.IsComplex} =
        Fintype.card (InfinitePlace K) := by
    have heq := Fintype.card_subtype_compl (fun w : InfinitePlace K ↦ w.IsReal)
    have hle := Fintype.card_subtype_le (fun w : InfinitePlace K ↦ w.IsReal)
    have hcompl : Fintype.card {w : InfinitePlace K // ¬ w.IsReal} =
        Fintype.card {w : InfinitePlace K // w.IsComplex} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex)
    omega
  have hr (w : {w : InfinitePlace K // w.IsReal}) :
      (1 + ‖x‖ ^ 2) ^ (-(N : ℝ)) ≤ (1 + (x.1 w) ^ 2) ^ (-(N : ℝ)) := by
    have hle : |x.1 w| ≤ ‖x‖ := by
      have h1 : ‖x.1 w‖ ≤ ‖x.1‖ := norm_le_pi_norm x.1 w
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left ‖x.1‖ ‖x.2‖)
    have hsq : (x.1 w) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) N)
  have hc (w : {w : InfinitePlace K // w.IsComplex}) :
      (1 + ‖x‖ ^ 2) ^ (-(N : ℝ)) ≤ (1 + ‖x.2 w‖ ^ 2) ^ (-(N : ℝ)) := by
    have hsq : ‖x.2 w‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x.2 w).trans (le_max_right ‖x.1‖ ‖x.2‖)) 2
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) N)
  calc (1 + ‖x‖ ^ 2) ^ (-(N : ℝ) * (Fintype.card (InfinitePlace K) : ℝ))
      = ((1 + ‖x‖ ^ 2) ^ (-(N : ℝ))) ^ Fintype.card (InfinitePlace K) := by
          rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ = ((1 + ‖x‖ ^ 2) ^ (-(N : ℝ))) ^ Fintype.card {w : InfinitePlace K // w.IsReal} *
          ((1 + ‖x‖ ^ 2) ^ (-(N : ℝ))) ^ Fintype.card {w : InfinitePlace K // w.IsComplex} := by
          rw [← pow_add, hcard]
    _ = (∏ _w : {w : InfinitePlace K // w.IsReal}, (1 + ‖x‖ ^ 2) ^ (-(N : ℝ))) *
          (∏ _w : {w : InfinitePlace K // w.IsComplex}, (1 + ‖x‖ ^ 2) ^ (-(N : ℝ))) := by simp
    _ ≤ (∏ w : {w : InfinitePlace K // w.IsReal}, (1 + (x.1 w) ^ 2) ^ (-(N : ℝ))) *
          (∏ w : {w : InfinitePlace K // w.IsComplex}, (1 + ‖x.2 w‖ ^ 2) ^ (-(N : ℝ))) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ hr w)
          (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ hc w)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma integrable_schwartz_mul_norm_rpow (f_inf : SchwartzMap (mixedSpace K) ℂ)
    {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : mixedSpace K ↦ ‖f_inf x‖ * mixedEmbedding.norm x ^ (α - 1)) := by
  let N : ℕ := ⌈α⌉₊ + 1
  have hN : α < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil α) (by exact_mod_cast Nat.lt_succ_self _)
  let d : ℕ := Fintype.card (InfinitePlace K)
  let k : ℕ := 2 * N * d
  obtain ⟨C, hC⟩ := f_inf.decay' k 0
  have hC0 : 0 ≤ C := by
    have h0 := hC 0; simp only [norm_iteratedFDeriv_zero] at h0
    exact (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans h0
  obtain ⟨C₀, hC₀⟩ := f_inf.decay' 0 0
  have hC₀0 : 0 ≤ C₀ := by
    have h0 := hC₀ 0; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
    exact (norm_nonneg _).trans h0
  let M : ℝ := 2 ^ (N * d) * (C₀ + C)
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (add_nonneg hC₀0 hC0)
  have hbound (x : mixedSpace K) :
      ‖f_inf x‖ ≤ M * (1 + ‖x‖ ^ 2) ^ (-(N : ℝ) * (d : ℝ)) := by
    have hpow : (1 + ‖x‖ ^ 2) ^ (N * d) ≤ 2 ^ (N * d) * (1 + ‖x‖ ^ k) := by
      by_cases hx : ‖x‖ ≤ 1
      · calc (1 + ‖x‖ ^ 2) ^ (N * d)
            ≤ 2 ^ (N * d) := pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg x]) _
          _ ≤ 2 ^ (N * d) * (1 + ‖x‖ ^ k) := by
              have hle1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ k := le_add_of_nonneg_right (by positivity)
              nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (N * d)]
      · push Not at hx
        calc (1 + ‖x‖ ^ 2) ^ (N * d)
            ≤ (2 * ‖x‖ ^ 2) ^ (N * d) := pow_le_pow_left₀ (by positivity) (by nlinarith) _
          _ = 2 ^ (N * d) * ‖x‖ ^ k := by
              rw [mul_pow, ← pow_mul]; congr 2; dsimp only [k]; ring
          _ ≤ 2 ^ (N * d) * (1 + ‖x‖ ^ k) := by gcongr; linarith
    have hdecay : (1 + ‖x‖ ^ k) * ‖f_inf x‖ ≤ C₀ + C := by
      have h0 : ‖f_inf x‖ ≤ C₀ := by
        have h := hC₀ x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h; exact h
      have hk : ‖x‖ ^ k * ‖f_inf x‖ ≤ C := by
        have h := hC x; simp only [norm_iteratedFDeriv_zero] at h; exact h
      linarith
    have h1 : (1 + ‖x‖ ^ 2) ^ (N * d) * ‖f_inf x‖ ≤ M := by
      calc (1 + ‖x‖ ^ 2) ^ (N * d) * ‖f_inf x‖
          ≤ (2 ^ (N * d) * (1 + ‖x‖ ^ k)) * ‖f_inf x‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = 2 ^ (N * d) * ((1 + ‖x‖ ^ k) * ‖f_inf x‖) := by ring
        _ ≤ M := mul_le_mul_of_nonneg_left hdecay (by positivity)
    have hexp : (1 + ‖x‖ ^ 2) ^ (-(N : ℝ) * (d : ℝ)) = ((1 + ‖x‖ ^ 2) ^ (N * d))⁻¹ := by
      rw [neg_mul, Real.rpow_neg (by positivity), ← Nat.cast_mul, Real.rpow_natCast]
    rw [hexp, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact h1
  have hdom := (integrable_mixedSpace_norm_rpow_mul_decay (K := K) hα N hN).const_mul M
  refine hdom.mono' ((f_inf.continuous.norm.measurable.mul
    ((mixedEmbedding.continuous_norm K).measurable.pow_const _)).aestronglyMeasurable) ?_
  filter_upwards with x
  have hnn : 0 ≤ ‖f_inf x‖ * mixedEmbedding.norm x ^ (α - 1) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mixedEmbedding.norm_nonneg x) _)
  rw [Real.norm_of_nonneg hnn]
  calc ‖f_inf x‖ * mixedEmbedding.norm x ^ (α - 1)
      ≤ (M * (1 + ‖x‖ ^ 2) ^ (-(N : ℝ) * (d : ℝ))) * mixedEmbedding.norm x ^ (α - 1) :=
        mul_le_mul_of_nonneg_right (hbound x) (Real.rpow_nonneg (mixedEmbedding.norm_nonneg x) _)
    _ ≤ (M * ((∏ w : {w : InfinitePlace K // w.IsReal}, (1 + (x.1 w) ^ 2) ^ (-(N : ℝ))) *
          (∏ w : {w : InfinitePlace K // w.IsComplex}, (1 + ‖x.2 w‖ ^ 2) ^ (-(N : ℝ))))) *
          mixedEmbedding.norm x ^ (α - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (prod_one_add_sq_pow_le_one_add_norm_sq_pow N x) hM0)
          (Real.rpow_nonneg (mixedEmbedding.norm_nonneg x) _)
    _ = M * (mixedEmbedding.norm x ^ (α - 1) *
          (∏ w : {w : InfinitePlace K // w.IsReal}, (1 + (x.1 w) ^ 2) ^ (-(N : ℝ))) *
          (∏ w : {w : InfinitePlace K // w.IsComplex}, (1 + ‖x.2 w‖ ^ 2) ^ (-(N : ℝ)))) := by
        ring

/-! ### Archimedean zeta integral -/

/-- The **archimedean zeta integral** of an archimedean Schwartz function `f_inf` and a Hecke
character `c`: the integral of `f_inf(g) * c.infinitePart(g)` over the infinite ideles
`(InfiniteAdeleRing K)ˣ` against the canonical multiplicative Haar measure `infiniteMulHaar K`. -/
def archimedeanZeta (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ)
    (c : HeckeCharacter K) : ℂ :=
  @MeasureTheory.integral _ _ _ _ (borel _) (infiniteMulHaar K)
    fun g ↦ f_inf (infiniteUnitsToMixed K g) * (c.infinitePart g : ℂ)

/-- Defining integral formula for `archimedeanZeta`. -/
theorem archimedeanZeta_def (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ)
    (c : HeckeCharacter K) :
    archimedeanZeta f_inf c =
      @MeasureTheory.integral _ _ _ _ (borel _) (infiniteMulHaar K)
        fun g ↦ f_inf (infiniteUnitsToMixed K g) * (c.infinitePart g : ℂ) := by
  rfl

/-- The archimedean zeta integrand of a Schwartz function `f_inf` and a Hecke character `c` is
integrable with respect to `infiniteMulHaar K` whenever `0 < c.shift`. -/
theorem integrable_archimedeanZeta (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ)
    {c : HeckeCharacter K} (hc : 0 < c.shift) :
    @MeasureTheory.Integrable _ _ _ _ (borel _)
      (fun g ↦ f_inf (infiniteUnitsToMixed K g) * (c.infinitePart g : ℂ))
      (infiniteMulHaar K) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have hcont : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦
      f_inf (infiniteUnitsToMixed K g) * (c.infinitePart g : ℂ) :=
    (f_inf.continuous.comp (isOpenEmbedding_infiniteUnitsToMixed K).continuous).mul
      (Units.continuous_val.comp c.infinitePart.continuous)
  let G : mixedSpace K → ℝ := fun x ↦ ‖f_inf x‖ * mixedEmbedding.norm x ^ c.shift
  have hG_int : Integrable (fun g ↦ G (infiniteUnitsToMixed K g)) (infiniteMulHaar K) := by
    rw [integrable_infiniteMulHaar_iff G]
    refine (integrable_schwartz_mul_norm_rpow f_inf hc).congr ?_
    filter_upwards [ae_norm_pos_mixedSpace (K := K)] with x hpos
    simp only [G, smul_eq_mul]
    rw [mul_left_comm, inv_mul_rpow_eq_rpow_sub_one hpos]
  refine hG_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [G, norm_mul, HeckeCharacter.norm_infinitePart_apply, infiniteUnitsToMixed]
  exact le_rfl

private lemma abs_log_mul_rpow_le {t σ a b : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hσa : a ≤ σ) (hσb : σ ≤ b) :
    |Real.log t| * t ^ (σ - 1) ≤ (2 / a) * t ^ (a / 2 - 1) + t ^ b := by
  by_cases h1 : t ≤ 1
  · have hlog_le : |Real.log t| ≤ (2 / a) * t ^ (-(a / 2)) := by
      rw [abs_of_nonpos (Real.log_nonpos ht.le h1), ← Real.log_inv]
      have hpos : 0 < a / 2 := half_pos ha
      have haux : Real.log (t⁻¹ ^ (a / 2)) ≤ t⁻¹ ^ (a / 2) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr ht) _)).trans
          (by linarith)
      rw [Real.log_rpow (inv_pos.mpr ht), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at haux
      have hmul := mul_le_mul_of_nonneg_left haux (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel_left₀ hpos.ne', inv_div] at hmul
    calc |Real.log t| * t ^ (σ - 1)
        ≤ (2 / a * t ^ (-(a / 2))) * t ^ (a - 1) :=
          mul_le_mul hlog_le (Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith))
            (Real.rpow_nonneg ht.le _) (by positivity)
      _ = (2 / a) * (t ^ (-(a / 2)) * t ^ (a - 1)) := by ring
      _ = (2 / a) * t ^ (a / 2 - 1) := by rw [← Real.rpow_add ht]; congr 2; ring
      _ ≤ (2 / a) * t ^ (a / 2 - 1) + t ^ b :=
          le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)
  · push Not at h1
    have hlog_le : |Real.log t| ≤ t := by
      rw [abs_of_nonneg (Real.log_nonneg h1.le)]
      exact (Real.log_le_sub_one_of_pos ht).trans (by linarith)
    calc |Real.log t| * t ^ (σ - 1)
        ≤ t * t ^ (b - 1) :=
          mul_le_mul hlog_le (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith))
            (Real.rpow_nonneg ht.le _) ht.le
      _ = t ^ b := by rw [mul_rpow_eq_rpow_add_one ht]; ring_nf
      _ ≤ (2 / a) * t ^ (a / 2 - 1) + t ^ b :=
          le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le _))

/-- For any Schwartz function `f_inf` and Hecke character `χ`, the map
`s ↦ archimedeanZeta f_inf (χ * normPow K s)` is complex differentiable on the half-plane
`{s : ℂ | -χ.shift < s.re}`. -/
theorem differentiableOn_archimedeanZeta
    (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ) (χ : HeckeCharacter K) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ archimedeanZeta f_inf (χ * HeckeCharacter.normPow K s))
      {s : ℂ | -χ.shift < s.re} := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  let F : ℂ → (InfiniteAdeleRing K)ˣ → ℂ := fun s g ↦
    f_inf (infiniteUnitsToMixed K g) * (χ.infinitePart g : ℂ) *
      (mixedEmbedding.norm (infiniteUnitsToMixed K g) : ℂ) ^ s
  let F' : ℂ → (InfiniteAdeleRing K)ˣ → ℂ := fun s g ↦
    f_inf (infiniteUnitsToMixed K g) * (χ.infinitePart g : ℂ) *
      ((mixedEmbedding.norm (infiniteUnitsToMixed K g) : ℂ) ^ s *
        Complex.log (mixedEmbedding.norm (infiniteUnitsToMixed K g) : ℂ))
  have hFeq (s : ℂ) :
      archimedeanZeta f_inf (χ * HeckeCharacter.normPow K s) =
        ∫ g, F s g ∂(infiniteMulHaar K) := by
    simp only [archimedeanZeta, F, HeckeCharacter.coe_infinitePart_mul_normPow,
      infiniteUnitsToMixed, mul_assoc]
  have hnorm_cont : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦
      (mixedEmbedding.norm (infiniteUnitsToMixed K g) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((mixedEmbedding.continuous_norm K).comp (isOpenEmbedding_infiniteUnitsToMixed K).continuous)
  have hpre_cont : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦
      f_inf (infiniteUnitsToMixed K g) * (χ.infinitePart g : ℂ) :=
    (f_inf.continuous.comp (isOpenEmbedding_infiniteUnitsToMixed K).continuous).mul
      (Units.continuous_val.comp χ.infinitePart.continuous)
  intro s₀ hs₀
  have hre₀ : 0 < χ.shift + s₀.re := by linarith [hs₀.out]
  let ε : ℝ := (χ.shift + s₀.re) / 2
  have hε : 0 < ε := half_pos hre₀
  let a : ℝ := ε
  let b : ℝ := χ.shift + s₀.re + ε
  have ha : 0 < a := hε
  let B : mixedSpace K → ℝ := fun x ↦
    ‖f_inf x‖ * ((2 / a) * mixedEmbedding.norm x ^ (a / 2) + mixedEmbedding.norm x ^ (b + 1))
  have hF_meas (s : ℂ) : AEStronglyMeasurable (F s) (infiniteMulHaar K) :=
    (hpre_cont.mul (hnorm_cont.cpow continuous_const fun g ↦
      Complex.ofReal_mem_slitPlane.mpr (norm_infiniteUnitsToMixed_pos g))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s₀) (infiniteMulHaar K) := by
    have hlog : Continuous fun g : (InfiniteAdeleRing K)ˣ ↦
        Complex.log (mixedEmbedding.norm (infiniteUnitsToMixed K g) : ℂ) :=
      continuous_iff_continuousAt.mpr fun g ↦
        ContinuousAt.comp (g := Complex.log)
          (f := fun g : (InfiniteAdeleRing K)ˣ ↦
            (mixedEmbedding.norm (infiniteUnitsToMixed K g) : ℂ))
          (_root_.continuousAt_clog
            (Complex.ofReal_mem_slitPlane.mpr (norm_infiniteUnitsToMixed_pos g)))
          hnorm_cont.continuousAt
    exact (hpre_cont.mul ((hnorm_cont.cpow continuous_const fun g ↦
      Complex.ofReal_mem_slitPlane.mpr (norm_infiniteUnitsToMixed_pos g)).mul
      hlog)).aestronglyMeasurable
  have hF_int : Integrable (F s₀) (infiniteMulHaar K) := by
    have hshift : 0 < (χ * HeckeCharacter.normPow K s₀).shift := by
      simp [HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow]; linarith
    refine (integrable_archimedeanZeta f_inf hshift).congr (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [F, HeckeCharacter.coe_infinitePart_mul_normPow, infiniteUnitsToMixed, mul_assoc]
  have hbound_int : Integrable (fun g ↦ B (infiniteUnitsToMixed K g)) (infiniteMulHaar K) := by
    rw [integrable_infiniteMulHaar_iff B]
    have h1 := (integrable_schwartz_mul_norm_rpow f_inf (α := a / 2) (half_pos ha)).const_mul
      (2 / a)
    have h2 := integrable_schwartz_mul_norm_rpow f_inf (α := b + 1) (by dsimp only [b, ε]; linarith)
    refine (h1.add h2).congr ?_
    filter_upwards [ae_norm_pos_mixedSpace (K := K)] with x hpos
    simp only [B, smul_eq_mul, Pi.add_apply]
    rw [← inv_mul_rpow_eq_rpow_sub_one hpos, ← inv_mul_rpow_eq_rpow_sub_one hpos]
    ring
  have h_bound : ∀ᵐ g ∂(infiniteMulHaar K), ∀ s ∈ Metric.ball s₀ ε,
      ‖F' s g‖ ≤ B (infiniteUnitsToMixed K g) := by
    refine Filter.Eventually.of_forall fun g s hs ↦ ?_
    set t : ℝ := mixedEmbedding.norm (infiniteUnitsToMixed K g) with ht_def
    have ht : 0 < t := norm_infiniteUnitsToMixed_pos g
    have hdist : |s.re - s₀.re| < ε :=
      (Complex.abs_re_le_norm (s - s₀)).trans_lt
        (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hs)
    have hσa : a ≤ χ.shift + s.re := by
      have := (abs_lt.mp hdist).1; dsimp only [a, ε] at *; linarith
    have hσb : χ.shift + s.re ≤ b := by
      have := (abs_lt.mp hdist).2; dsimp only [b, ε] at *; linarith
    have hnorm_F' : ‖F' s g‖ = ‖f_inf (infiniteUnitsToMixed K g)‖ *
        (|Real.log t| * t ^ (χ.shift + s.re)) := by
      have h1 : ‖(χ.infinitePart g : ℂ)‖ = t ^ χ.shift := HeckeCharacter.norm_infinitePart_apply χ g
      have h2 : ‖(t : ℂ) ^ s‖ = t ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos ht s
      have h3 : ‖Complex.log (t : ℂ)‖ = |Real.log t| := by
        rw [← Complex.ofReal_log ht.le, Complex.norm_real, Real.norm_eq_abs]
      simp only [F', norm_mul, ← ht_def, h1, h2, h3]; rw [Real.rpow_add ht]; ring
    rw [hnorm_F']
    have hmul : |Real.log t| * t ^ (χ.shift + s.re) ≤ (2 / a) * t ^ (a / 2) + t ^ (b + 1) := by
      have h1 := mul_le_mul_of_nonneg_left (abs_log_mul_rpow_le ht ha hσa hσb) ht.le
      have hl : t * (|Real.log t| * t ^ (χ.shift + s.re - 1)) =
          |Real.log t| * t ^ (χ.shift + s.re) := by
        rw [mul_left_comm, mul_rpow_eq_rpow_add_one ht, sub_add_cancel]
      have hr : t * ((2 / a) * t ^ (a / 2 - 1) + t ^ b) =
          (2 / a) * t ^ (a / 2) + t ^ (b + 1) := by
        rw [mul_add, mul_left_comm, mul_rpow_eq_rpow_add_one ht, sub_add_cancel,
          mul_rpow_eq_rpow_add_one ht]
      rwa [hl, hr] at h1
    exact mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
  have h_diff : ∀ᵐ g ∂(infiniteMulHaar K), ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (F · g) (F' s g) s :=
    Filter.Eventually.of_forall fun g s _ ↦
      ((Complex.hasStrictDerivAt_const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr
        (norm_infiniteUnitsToMixed_pos g).ne'))).hasDerivAt).const_mul _
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hε) (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hderiv' : HasDerivAt (fun s : ℂ ↦ archimedeanZeta f_inf (χ * HeckeCharacter.normPow K s))
      (∫ g, F' s₀ g ∂(infiniteMulHaar K)) s₀ := by simpa only [← hFeq] using hderiv
  exact hderiv'.differentiableAt.differentiableWithinAt

/-- When `χ` is unitary (`χ.shift = 0`), the archimedean zeta integral
`s ↦ archimedeanZeta f_inf (χ * normPow K s)` is analytic on the open right half-plane
`{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_archimedeanZeta
    (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ) {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ archimedeanZeta f_inf (χ * HeckeCharacter.normPow K s))
      {s : ℂ | 0 < s.re} := by
  refine (Complex.analyticOnNhd_iff_differentiableOn
    (isOpen_lt continuous_const Complex.continuous_re)).mpr ?_
  simpa [hχ] using differentiableOn_archimedeanZeta f_inf χ

/-! ### Non-vacuity witness: standard archimedean Gaussian -/

/-- For every positive real number `s`, the real part of the archimedean zeta integral of the
standard archimedean Gaussian against `normPow K s` is strictly positive. -/
theorem archimedeanZeta_archGaussian_re_pos (s : ℝ) (hs : 0 < s) :
    0 < (archimedeanZeta
      (TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))
      (HeckeCharacter.normPow K (s : ℂ))).re := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  let f_inf := TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)
  have hint := integrable_archimedeanZeta f_inf (c := HeckeCharacter.normPow K (s : ℂ))
    (by simpa [HeckeCharacter.shift_normPow] using hs)
  let H : mixedSpace K → ℝ := fun x ↦
    Real.exp (-π * ∑ w : InfinitePlace K, normAtPlace w x ^ 2) * mixedEmbedding.norm x ^ s
  have hcongr : (fun g ↦ Complex.reCLM (f_inf (infiniteUnitsToMixed K g) *
      ((HeckeCharacter.normPow K (s : ℂ)).infinitePart g : ℂ))) =
      fun g ↦ H (infiniteUnitsToMixed K g) := by
    ext g
    have hnp := HeckeCharacter.coe_infinitePart_mul_normPow (1 : HeckeCharacter K) (s : ℂ) g
    rw [one_mul, show ((1 : HeckeCharacter K).infinitePart g : ℂ) = 1 from rfl, one_mul] at hnp
    simp only [Complex.reCLM_apply, hnp, f_inf, TauCeti.LFunctions.archGaussianSchwartz_apply,
      TauCeti.LFunctions.archGaussian_apply, Pi.one_apply, one_mul, infiniteUnitsToMixed, H]
    rw [← Complex.ofReal_cpow (mixedEmbedding.norm_nonneg _) s, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hre : (archimedeanZeta f_inf (HeckeCharacter.normPow K (s : ℂ))).re =
      ∫ x : mixedSpace K, (mixedEmbedding.norm x)⁻¹ * H x := by
    change Complex.reCLM (archimedeanZeta f_inf (HeckeCharacter.normPow K (s : ℂ))) = _
    rw [archimedeanZeta, ← Complex.reCLM.integral_comp_comm hint, hcongr]
    simpa [smul_eq_mul] using integral_infiniteMulHaar_comp (K := K) H
  rw [hre]
  have hH_int : Integrable (fun x : mixedSpace K ↦ (mixedEmbedding.norm x)⁻¹ * H x) := by
    have hre_int := Complex.reCLM.integrable_comp hint
    rw [hcongr, integrable_infiniteMulHaar_iff H] at hre_int
    simpa [smul_eq_mul] using hre_int
  have hnonneg : ∀ x : mixedSpace K, 0 ≤ (mixedEmbedding.norm x)⁻¹ * H x := fun x ↦
    mul_nonneg (inv_nonneg.mpr (mixedEmbedding.norm_nonneg x))
      (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mixedEmbedding.norm_nonneg x) _))
  rw [integral_pos_iff_support_of_nonneg hnonneg hH_int]
  have hrange_sub : Set.range (infiniteUnitsToMixed K) ⊆
      Function.support (fun x : mixedSpace K ↦ (mixedEmbedding.norm x)⁻¹ * H x) := by
    rintro _ ⟨g, rfl⟩
    simp only [Function.mem_support, H]
    exact (mul_pos (inv_pos.mpr (norm_infiniteUnitsToMixed_pos g))
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (norm_infiniteUnitsToMixed_pos g) _))).ne'
  exact lt_of_lt_of_le
    ((isOpenEmbedding_infiniteUnitsToMixed K).isOpen_range.measure_pos volume
      ⟨infiniteUnitsToMixed K 1, 1, rfl⟩)
    (measure_mono hrange_sub)

/-- For every positive real number `s`, the archimedean zeta integral of the standard archimedean
Gaussian against `normPow K s` is nonzero. -/
theorem archimedeanZeta_archGaussian_ne_zero (s : ℝ) (hs : 0 < s) :
    archimedeanZeta
      (TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))
      (HeckeCharacter.normPow K (s : ℂ)) ≠ 0 := fun h0 ↦ by
  have hpos := archimedeanZeta_archGaussian_re_pos (K := K) s hs
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end TauCeti.GlobalNumberFields
