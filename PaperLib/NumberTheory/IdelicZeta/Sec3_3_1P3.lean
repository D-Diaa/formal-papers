/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.SLocalRho

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.IsOpenUnits
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# `S`-Local Idelic `Z`-Functions, Functional Equations, and Vertical Strip Bounds

Let `F` be a number field and `S_f` a finite set of finite places of `F` (`S = S_∞ ∪ S_f`). This
module assembles the `S`-local idelic `Z`-function theory of Section 3.3.1 (Part 3/3) on top of
`PaperLib.NumberTheory.IdelicZeta.Sec3_3_1P3.SLocalRho` under standard Lean axioms:

* **`S`-local idelic Haar measure and `Z`-integral `(3.3.1.27)`:** `archIdeleMeasure`,
  `sLocalIdeleMeasure`, `sLocalIdeleToAdele`, and `sLocalZetaIntegral`.
* **Pure-tensor factorization `(3.3.1.33)` and box-sum decomposition `(3.3.1.34)`:**
  `integrable_sLocalZetaIntegrand_sLocalPureTensor`, `sLocalZetaIntegral_sLocalPureTensor`,
  `sLocalZetaIntegral_unramifiedPureTensor_archGaussian`, and
  `exists_finset_box_sum_sLocalZetaIntegral`.
* **Integrability and holomorphicity (`Lemma 3.3.1.7(1)`):**
  `integrable_sLocalZetaIntegrand_of_re_pos`, additivity/linearity, and
  `analyticOnNhd_sLocalZetaIntegral_re_pos` on `{s : ℂ | 0 < s.re}`.
* **Entire quotient `Z_S / L_S` and global functional equation (`Lemma 3.3.1.7(2)`):**
  `sLocalZetaDivEuler`, `differentiable_sLocalZetaDivEuler`,
  `analyticOnNhd_sLocalZetaDivEuler`, `sLocalZetaDivEuler_sLocalPureTensor`,
  `exists_finset_box_sum_sLocalZetaDivEuler`, and `sLocalZetaDivEuler_functional_eq`.
* **Vertical-strip derivative decay (`Lemma 3.3.1.7(3)`):**
  `exists_strip_schwartz_mul_exp_sLocalZetaDivEuler` and
  `exists_strip_schwartz_sLocalZetaIntegral`.
* **Intended-domain non-vacuity witness:** `exists_sLocalZeta_rat_prime_two_witness` on `F = ℚ`
  with nontrivial finite place set `{v}` (`Ideal.absNorm v.asIdeal = 2`).

## Main declarations

* `IdelicZeta.archIdeleMeasure`, `IdelicZeta.sLocalIdeleMeasure`,
  `IdelicZeta.sLocalIdeleToAdele`, `IdelicZeta.sLocalZetaIntegral`
* `IdelicZeta.sLocalZetaIntegral_sLocalPureTensor`,
  `IdelicZeta.sLocalZetaIntegral_unramifiedPureTensor_archGaussian`
* `IdelicZeta.integrable_sLocalZetaIntegrand_of_re_pos`,
  `IdelicZeta.analyticOnNhd_sLocalZetaIntegral_re_pos`
* `IdelicZeta.sLocalZetaDivEuler`, `IdelicZeta.differentiable_sLocalZetaDivEuler`,
  `IdelicZeta.sLocalZetaDivEuler_functional_eq`
* `IdelicZeta.exists_strip_schwartz_mul_exp_sLocalZetaDivEuler`,
  `IdelicZeta.exists_strip_schwartz_sLocalZetaIntegral`
* `IdelicZeta.exists_sLocalZeta_rat_prime_two_witness`
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.mixedEmbedding SchwartzMap Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.LFunctions Topology ValuativeRel
open scoped BigOperators ENNReal FourierTransform NNReal NNRat Pointwise Real Topology WithZero

namespace IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### 1. `S`-Local Idelic `Z`-Integrals and `Lemma 3.3.1.7` (`(3.3.1.27)`–`(3.3.1.34)`) -/

section SLocalZeta

/-- Canonical Haar measure on `(InfiniteAdeleRing F)ˣ`, normalized by `(2 / π)^{r₂}` times the
restriction of `archAdeleMeasure F` weighted by `|u|_{F,∞}⁻¹`, matching the product of normalized
local multiplicative Haar measures at all archimedean places. -/
def archIdeleMeasure (F : Type*) [Field F] [NumberField F]
    {S_f : Finset (HeightOneSpectrum (𝓞 F))}
    [MeasurableSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] : Measure (InfiniteAdeleRing F)ˣ :=
  (Real.toNNReal ((2 / Real.pi) ^ InfinitePlace.nrComplexPlaces F)) •
    (((archAdeleMeasure F).comap
        (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F)).withDensity
      (fun u : (InfiniteAdeleRing F)ˣ ↦
        ENNReal.ofReal
          (((sLocalNorm (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ)⁻¹)))

/-- Canonical `S`-local multiplicative Haar measure `d^× x` on `SLocalIdele F S_f`, defined as the
product of `archIdeleMeasure` on `(InfiniteAdeleRing F)ˣ` and `∏_{v ∈ S_f} localMulHaar F_v` on
`∀ v : S_f, (v.1.adicCompletion F)ˣ`. -/
def sLocalIdeleMeasure (F : Type*) [Field F] [NumberField F]
    (S_f : Finset (HeightOneSpectrum (𝓞 F)))
    [MeasurableSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] : Measure (SLocalIdele F S_f) :=
  (archIdeleMeasure F (S_f := S_f)).prod
    (Measure.pi fun v : S_f ↦ localMulHaar (v.1.adicCompletion F))

variable {F : Type*} [Field F] [NumberField F] {S_f : Finset (HeightOneSpectrum (𝓞 F))}

/-- Canonical embedding of `SLocalIdele F S_f` into `SLocalAdele F S_f`. -/
@[expose] def sLocalIdeleToAdele (u : SLocalIdele F S_f) : SLocalAdele F S_f :=
  ((u.1 : InfiniteAdeleRing F), fun v ↦ (u.2 v : v.1.adicCompletion F))

/-- **Equation `(3.3.1.27)` (`S`-local idelic `Z`-integral):**
`Z_S(f, χ, s) = ∫_{J_{F,S}} f(x) χ(x) |x|_{F,S}^s d^× x`. -/
@[expose] def sLocalZetaIntegral
    (f : SLocalAdele F S_f → ℂ) (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [MeasurableSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    (s : ℂ) : ℂ :=
  ∫ u : SLocalIdele F S_f,
    f (sLocalIdeleToAdele u) * (χ u : ℂ) * (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s
    ∂(sLocalIdeleMeasure F S_f)

/-- Defining integral formula `(3.3.1.27)` for `sLocalZetaIntegral`. -/
theorem sLocalZetaIntegral_def
    (f : SLocalAdele F S_f → ℂ) (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [MeasurableSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    (s : ℂ) :
    sLocalZetaIntegral f χ s =
      ∫ u : SLocalIdele F S_f,
        f (sLocalIdeleToAdele u) * (χ u : ℂ) * (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s
        ∂(sLocalIdeleMeasure F S_f) :=
  rfl

private lemma ae_mem_range_mixedSpace_units :
    ∀ᵐ x : mixedSpace F, x ∈ Set.range (Units.val : (mixedSpace F)ˣ → mixedSpace F) := by
  have heq : (Set.range (Units.val : (mixedSpace F)ˣ → mixedSpace F))ᶜ =
      (⋃ w : {w : InfinitePlace F // w.IsReal}, {x : mixedSpace F | x.1 w = 0}) ∪
      (⋃ w : {w : InfinitePlace F // w.IsComplex}, {x : mixedSpace F | x.2 w = 0}) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hnot; by_contra hboth; push Not at hboth
      refine hnot ⟨{
        val := x, inv := (fun w ↦ (x.1 w)⁻¹, fun w ↦ (x.2 w)⁻¹),
        val_inv := Prod.ext (funext fun w ↦ mul_inv_cancel₀ (hboth.1 w))
          (funext fun w ↦ mul_inv_cancel₀ (hboth.2 w)),
        inv_val := Prod.ext (funext fun w ↦ inv_mul_cancel₀ (hboth.1 w))
          (funext fun w ↦ inv_mul_cancel₀ (hboth.2 w)) }, rfl⟩
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩) ⟨u, rfl⟩
      · have h1 : ((u * u⁻¹ : (mixedSpace F)ˣ) : mixedSpace F).1 w = 1 := by simp
        change u.1.1 w * (u⁻¹ : (mixedSpace F)ˣ).1.1 w = 1 at h1
        rw [hw, zero_mul] at h1; exact zero_ne_one h1
      · have h1 : ((u * u⁻¹ : (mixedSpace F)ˣ) : mixedSpace F).2 w = 1 := by simp
        change u.1.2 w * (u⁻¹ : (mixedSpace F)ˣ).1.2 w = 1 at h1
        rw [hw, zero_mul] at h1; exact zero_ne_one h1
  rw [ae_iff,
    show {x : mixedSpace F | x ∉ Set.range (Units.val : (mixedSpace F)ˣ → mixedSpace F)} =
      (Set.range (Units.val : (mixedSpace F)ˣ → mixedSpace F))ᶜ from rfl, heq]
  refine measure_union_null (measure_iUnion_null fun w ↦ ?_) (measure_iUnion_null fun w ↦ ?_)
  · have hset : {x : mixedSpace F | x.1 w = 0} =
        (Set.univ.pi (Function.update (fun _ : {w : InfinitePlace F // w.IsReal} ↦ Set.univ)
          w {0})) ×ˢ Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_prod, mem_univ, and_true, Set.mem_pi]
      refine ⟨fun hx i _ ↦ ?_, fun h ↦ by simpa using h w (mem_univ w)⟩
      by_cases hi : i = w <;> simp [hi, hx]
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi_pi,
      Finset.prod_eq_zero (Finset.mem_univ w) (by simp), zero_mul]
  · have hset : {x : mixedSpace F | x.2 w = 0} =
        Set.univ ×ˢ (Set.univ.pi (Function.update
          (fun _ : {w : InfinitePlace F // w.IsComplex} ↦ Set.univ) w {0})) := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_prod, mem_univ, true_and, Set.mem_pi]
      refine ⟨fun hx i _ ↦ ?_, fun h ↦ by simpa using h w (mem_univ w)⟩
      by_cases hi : i = w <;> simp [hi, hx]
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi_pi,
      Finset.prod_eq_zero (Finset.mem_univ w) (by simp), mul_zero]

private lemma isOpenEmbedding_adele_unitsVal :
    Topology.IsOpenEmbedding (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F) := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let he := infiniteAdeleRingHomeomorphMixedSpace F
  let eu : (InfiniteAdeleRing F)ˣ ≃ₜ* (mixedSpace F)ˣ :=
    Units.mapContinuousMulEquiv
      { toMulEquiv := e.toMulEquiv, continuous_toFun := he.continuous,
        continuous_invFun := he.symm.continuous }
  have hcomp : (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F) =
      he.symm ∘ (Units.val : (mixedSpace F)ˣ → mixedSpace F) ∘ eu := by
    funext u; exact (e.symm_apply_apply (u : InfiniteAdeleRing F)).symm
  rw [hcomp]
  exact he.symm.isOpenEmbedding.comp
    ((IsOpenUnits.isOpenEmbedding_unitsVal (M := mixedSpace F)).comp
      eu.toHomeomorph.isOpenEmbedding)

private lemma finitePlace_norm_eq_normalizedAbsoluteValue (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) :
    ‖(u : v.adicCompletion F)‖ =
      ((normalizedAbsoluteValue (v.adicCompletion F) (u : v.adicCompletion F) : ℚ≥0) : ℝ) := by
  rw [FinitePlace.norm_def, normalizedAbsoluteValue_coe]
  have hval : Valued.v (u : v.adicCompletion F) =
      WithZero.exp (-(normalizedValuation (v.adicCompletion F) u).toAdd) := by
    have h1 := v.normalizedValuationWithZero_adicCompletion (u : v.adicCompletion F)
    rw [TauCeti.normalizedValuationWithZero_coe] at h1
    have h1' : Valued.v (u : v.adicCompletion F) =
        ((normalizedValuation (v.adicCompletion F) u : ℤᵐ⁰))⁻¹ :=
      (inv_eq_iff_eq_inv.mp h1.symm)
    rw [h1', ← WithZero.coe_inv]
    rfl
  rw [hval, WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v)
      WithZero.exp_ne_zero,
    WithZero.log_exp]
  rw [show (((Nat.card 𝓀[v.adicCompletion F] : ℚ≥0) ^
        (-(normalizedValuation (v.adicCompletion F) u).toAdd) : ℚ≥0) : ℝ) =
      ((Nat.card 𝓀[v.adicCompletion F] : ℝ)) ^
        (-(normalizedValuation (v.adicCompletion F) u).toAdd) by
      rw [NNRat.cast_zpow, NNRat.cast_natCast]]
  rw [NNReal.coe_zpow, NNReal.coe_natCast, v.natCard_residueField_adicCompletion_eq_absNorm]

private lemma sLocalIdele_char_norm_split (χ : SLocalUnitaryChar F S_f) (s : ℂ)
    (u : SLocalIdele F S_f) :
    (χ u : ℂ) * (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s =
      ((χ (u.1, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) *
        (((sLocalNorm (u.1, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ) : ℂ) ^ s) *
      ∏ v : S_f,
        (χ.finiteComponent v (u.2 v) : ℂ) *
          ((normalizedAbsoluteValue (v.1.adicCompletion F) (u.2 v) : ℝ) : ℂ) ^ s := by
  have hu_split : u = (u.1, 1) * (1, u.2) := by ext <;> simp
  have hnorm_mul : ((sLocalNorm u : ℝ≥0) : ℝ) =
      ((sLocalNorm (u.1, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ) *
        ((sLocalNorm ((1 : (InfiniteAdeleRing F)ˣ), u.2) : ℝ≥0) : ℝ) := by
    conv_lhs => rw [hu_split]
    rw [map_mul, Units.val_mul, NNReal.coe_mul]
  have hchar_mul : (χ u : ℂ) = (χ (u.1, 1) : ℂ) * (χ (1, u.2) : ℂ) := by
    conv_lhs => rw [hu_split]
    rw [map_mul, Circle.coe_mul]
  have hnorm_fin : ((sLocalNorm ((1 : (InfiniteAdeleRing F)ˣ), u.2) : ℝ≥0) : ℝ) =
      ∏ v : S_f, ((normalizedAbsoluteValue (v.1.adicCompletion F) (u.2 v) : ℚ≥0) : ℝ) := by
    rw [coe_sLocalNorm]
    have hinf1 : (∏ w : InfinitePlace F,
        completionNormalizedAbsValue w
          (((1 : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) w)) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by rw [Units.val_one, Pi.one_apply, map_one]
    rw [hinf1, one_mul]
    exact Finset.prod_congr rfl fun v _ ↦ finitePlace_norm_eq_normalizedAbsoluteValue v.1 (u.2 v)
  have hnorm_fin_cpow : (((sLocalNorm ((1 : (InfiniteAdeleRing F)ˣ), u.2) : ℝ≥0) : ℝ) : ℂ) ^ s =
      ∏ v : S_f, ((normalizedAbsoluteValue (v.1.adicCompletion F) (u.2 v) : ℝ) : ℂ) ^ s := by
    rw [hnorm_fin]
    have hprod_t : ∀ t : Finset S_f,
        ((∏ v ∈ t, ((normalizedAbsoluteValue (v.1.adicCompletion F) (u.2 v) : ℚ≥0) : ℝ) : ℝ) :
            ℂ) ^ s =
          ∏ v ∈ t, ((normalizedAbsoluteValue (v.1.adicCompletion F) (u.2 v) : ℝ) : ℂ) ^ s := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | @insert v t hv ih =>
        rw [Finset.prod_insert hv, Finset.prod_insert hv, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (by positivity)
            (Finset.prod_nonneg fun _ _ ↦ by positivity),
          ih]
    exact hprod_t Finset.univ
  have hchar_fin : (χ (1, u.2) : ℂ) = ∏ v : S_f, (χ.finiteComponent v (u.2 v) : ℂ) := by
    have heq_fin : ((1 : (InfiniteAdeleRing F)ˣ), u.2) = ∏ v : S_f, ofFinitePlace v (u.2 v) := by
      refine Prod.ext ?_ ?_
      · let proj1 : SLocalIdele F S_f →* (InfiniteAdeleRing F)ˣ := MonoidHom.fst _ _
        change (1 : (InfiniteAdeleRing F)ˣ) = proj1 (∏ v : S_f, ofFinitePlace v (u.2 v))
        rw [map_prod]
        exact (Finset.prod_eq_one fun v _ ↦ ofFinitePlace_apply_fst v (u.2 v)).symm
      · funext v₀
        let projv : SLocalIdele F S_f →* (v₀.1.adicCompletion F)ˣ :=
          (Pi.evalMonoidHom (fun v : S_f ↦ (v.1.adicCompletion F)ˣ) v₀).comp (MonoidHom.snd _ _)
        change u.2 v₀ = projv (∏ v : S_f, ofFinitePlace v (u.2 v))
        rw [map_prod, Finset.prod_eq_single v₀
          (fun v _ hv ↦ by
            change (ofFinitePlace v (u.2 v)).2 v₀ = 1
            exact ofFinitePlace_apply_snd_of_ne (Ne.symm hv) (u.2 v))
          (by simp)]
        exact (ofFinitePlace_apply_snd_self v₀ (u.2 v₀)).symm
    rw [heq_fin, map_prod]
    change Circle.coeHom (∏ v : S_f, χ (ofFinitePlace v (u.2 v))) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by
      change (χ (ofFinitePlace v (u.2 v)) : ℂ) = (χ.finiteComponent v (u.2 v) : ℂ)
      rw [SLocalUnitaryChar.finiteComponent_apply]
  rw [hchar_mul, hnorm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
    hchar_fin, hnorm_fin_cpow, mul_mul_mul_comm, ← Finset.prod_mul_distrib]

private lemma sigmaFinite_archIdeleMeasure
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ] :
    SigmaFinite (archIdeleMeasure F (S_f := S_f)) := by
  let j := isOpenEmbedding_adele_unitsVal (F := F)
  have hj_meas : MeasurableEmbedding (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F) :=
    j.measurableEmbedding
  let μ_comap : Measure (InfiniteAdeleRing F)ˣ :=
    (archAdeleMeasure F).comap (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F)
  have hmp_comap : MeasurePreserving (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F)
      μ_comap ((archAdeleMeasure F).restrict
        (Set.range (Units.val : (InfiniteAdeleRing F)ˣ → _))) := by
    refine ⟨hj_meas.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hj_meas.measurable hs, Measure.restrict_apply hs,
      hj_meas.comap_apply, Set.image_preimage_eq_inter_range]
  have _ : SigmaFinite μ_comap := hmp_comap.sigmaFinite
  have _ : SigmaFinite (μ_comap.withDensity fun u : (InfiniteAdeleRing F)ˣ ↦
      ENNReal.ofReal
        (((sLocalNorm (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ)⁻¹)) :=
    MeasureTheory.SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)
  rw [archIdeleMeasure]
  infer_instance

private lemma integral_archIdeleMeasure_eq_archProductZeta
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    (χ : SLocalUnitaryChar F S_f) (φ : ArchSLocalTestFn F) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun u : (InfiniteAdeleRing F)ˣ ↦
      φ (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)) *
        (χ (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) *
        (((sLocalNorm (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ) : ℂ) ^ s)
      (archIdeleMeasure F (S_f := S_f)) ∧
    (∫ u : (InfiniteAdeleRing F)ˣ,
        φ (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)) *
          (χ (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) *
          (((sLocalNorm (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ) : ℂ) ^ s
        ∂(archIdeleMeasure F (S_f := S_f))) =
      archProductZeta χ φ s := by
  let j := isOpenEmbedding_adele_unitsVal (F := F)
  have hj_meas : MeasurableEmbedding (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F) :=
    j.measurableEmbedding
  let μ_comap : Measure (InfiniteAdeleRing F)ˣ :=
    (archAdeleMeasure F).comap (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F)
  let w_dens : (InfiniteAdeleRing F)ˣ → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (((sLocalNorm (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ)⁻¹)
  have hw_meas : Measurable w_dens :=
    ENNReal.measurable_ofReal.comp
      ((((NNReal.continuous_coe.comp (Units.continuous_val.comp sLocalNorm.continuous)).comp
        (continuous_id.prodMk continuous_const)).inv₀
        (fun u ↦ NNReal.coe_ne_zero.mpr (sLocalNorm _).ne_zero)).measurable)
  have hw_lt_top : ∀ u : (InfiniteAdeleRing F)ˣ, w_dens u < ⊤ := fun _ ↦ ENNReal.ofReal_lt_top
  let G_mixed : mixedSpace F → ℂ := fun x ↦ φ x * archZetaWeight χ s x
  have hG_int_vol : Integrable G_mixed volume := integrable_archZetaIntegrand χ φ hs
  have hG_int_adele : Integrable (G_mixed ∘ InfiniteAdeleRing.ringEquiv_mixedSpace F)
      (archAdeleMeasure F) :=
    ((measurePreserving_ringEquiv_mixedSpace F).integrable_comp_emb
      (infiniteAdeleRingHomeomorphMixedSpace F).measurableEmbedding (g := G_mixed)).mpr hG_int_vol
  let F_int : (InfiniteAdeleRing F)ˣ → ℂ := fun u ↦
    φ (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)) *
      (χ (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) *
      (((sLocalNorm (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ) : ℂ) ^ s
  have hpt : ∀ u : (InfiniteAdeleRing F)ˣ, (w_dens u).toReal • F_int u =
      G_mixed (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)) := by
    intro u
    set r : ℝ := ((sLocalNorm (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ)
    have hr_pos : 0 < r := NNReal.coe_pos.mpr (sLocalNorm _).ne_zero.bot_lt
    have htoReal : (w_dens u).toReal = r⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr hr_pos.le)
    rw [htoReal, Complex.real_smul, Complex.ofReal_inv]
    dsimp only [F_int, G_mixed]
    rw [archZetaWeight_ringEquiv_mixedSpace_units χ s u]
    have hpow : (r : ℂ) ^ s * (r : ℂ)⁻¹ = (r : ℂ) ^ (s - 1) := by
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hr_ne, Complex.cpow_neg_one]
    linear_combination
      φ (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)) *
        (χ (u, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) * hpow
  have hmp_comap : MeasurePreserving (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F)
      μ_comap ((archAdeleMeasure F).restrict
        (Set.range (Units.val : (InfiniteAdeleRing F)ˣ → _))) := by
    refine ⟨hj_meas.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hj_meas.measurable hs, Measure.restrict_apply hs,
      hj_meas.comap_apply, Set.image_preimage_eq_inter_range]
  have h_int_comap : Integrable
      (fun u : (InfiniteAdeleRing F)ˣ ↦
        G_mixed (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)))
      μ_comap :=
    (hmp_comap.integrable_comp_emb hj_meas).mpr hG_int_adele.integrableOn
  have h_int_wd : Integrable F_int (μ_comap.withDensity w_dens) := by
    rw [integrable_withDensity_iff_integrable_smul' hw_meas (.of_forall hw_lt_top)]
    exact h_int_comap.congr (.of_forall fun u ↦ (hpt u).symm)
  refine ⟨h_int_wd.smul_measure ENNReal.coe_ne_top, ?_⟩
  have hsmul_int : (∫ u : (InfiniteAdeleRing F)ˣ, F_int u ∂(archIdeleMeasure F (S_f := S_f))) =
      Real.toNNReal ((2 / Real.pi) ^ InfinitePlace.nrComplexPlaces F) •
        ∫ u : (InfiniteAdeleRing F)ˣ, F_int u ∂(μ_comap.withDensity w_dens) :=
    integral_smul_nnreal_measure _ _
  rw [hsmul_int,
    integral_withDensity_eq_integral_toReal_smul hw_meas (.of_forall hw_lt_top),
    integral_congr_ae (.of_forall hpt)]
  have hint_eq1 := hmp_comap.integral_comp hj_meas
    (G_mixed ∘ InfiniteAdeleRing.ringEquiv_mixedSpace F)
  change (∫ u : (InfiniteAdeleRing F)ˣ,
      G_mixed (InfiniteAdeleRing.ringEquiv_mixedSpace F (u : InfiniteAdeleRing F)) ∂μ_comap) =
    ∫ a in Set.range (Units.val : (InfiniteAdeleRing F)ˣ → _),
      G_mixed (InfiniteAdeleRing.ringEquiv_mixedSpace F a) ∂(archAdeleMeasure F) at hint_eq1
  have hae_adele : ∀ᵐ a : InfiniteAdeleRing F ∂(archAdeleMeasure F),
      a ∈ Set.range (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F) := by
    have hpre : Set.range (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F) =
        (InfiniteAdeleRing.ringEquiv_mixedSpace F) ⁻¹'
          Set.range (Units.val : (mixedSpace F)ˣ → mixedSpace F) := by
      ext a
      simp only [Set.mem_range, Set.mem_preimage]
      exact ⟨fun ⟨u, hu⟩ ↦
          hu ▸ ⟨Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace F).toMonoidHom u, rfl⟩,
        fun ⟨v, hv⟩ ↦
          ⟨Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toMonoidHom v,
            by
              change (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (v : mixedSpace F) = a
              rw [hv]
              exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm_apply_apply a⟩⟩
    rw [ae_iff]
    have hmeas_compl : MeasurableSet
        {a : InfiniteAdeleRing F |
          a ∉ Set.range (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F)} :=
      (j.isOpen_range).measurableSet.compl
    rw [archAdeleMeasure_def, Measure.map_apply
      (infiniteAdeleRingHomeomorphMixedSpace F).symm.continuous.measurable hmeas_compl]
    have hset_eq : (infiniteAdeleRingHomeomorphMixedSpace F).symm ⁻¹'
        {a : InfiniteAdeleRing F |
          a ∉ Set.range (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F)} =
        {x : mixedSpace F | x ∉ Set.range (Units.val : (mixedSpace F)ˣ → mixedSpace F)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hpre]
      change ¬ ((InfiniteAdeleRing.ringEquiv_mixedSpace F)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm x) ∈
          Set.range (Units.val : (mixedSpace F)ˣ → mixedSpace F)) ↔ _
      rw [(InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x]
    rw [hset_eq]
    exact ae_iff.mp ae_mem_range_mixedSpace_units
  have hrest_eq : Measure.restrict (archAdeleMeasure F)
      (Set.range (Units.val : (InfiniteAdeleRing F)ˣ → InfiniteAdeleRing F)) =
      archAdeleMeasure F :=
    Measure.restrict_eq_self_of_ae_mem hae_adele
  rw [hint_eq1, hrest_eq]
  have hint_eq2 := (measurePreserving_ringEquiv_mixedSpace F).integral_comp
    (infiniteAdeleRingHomeomorphMixedSpace F).measurableEmbedding G_mixed
  change (∫ a : InfiniteAdeleRing F,
      G_mixed (InfiniteAdeleRing.ringEquiv_mixedSpace F a) ∂(archAdeleMeasure F)) =
    ∫ x : mixedSpace F, G_mixed x at hint_eq2
  rw [hint_eq2, archProductZeta_def, NNReal.smul_def, Complex.real_smul,
    Real.coe_toNNReal _ (pow_nonneg (by positivity) _)]
  push_cast
  rfl

/-- **Integrability on pure tensors `(3.3.1.33)`:** for `φ : ArchSLocalTestFn F`,
`f_v v ∈ localSchwartz (v.1.adicCompletion F)`, and `0 < s.re`, the `S`-local zeta integrand
of `sLocalPureTensor φ f_v` is integrable with respect to `sLocalIdeleMeasure`. -/
theorem integrable_sLocalZetaIntegrand_sLocalPureTensor
    (φ : ArchSLocalTestFn F)
    {f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ}
    (hf : ∀ v : S_f, f_v v ∈ localSchwartz (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun u : SLocalIdele F S_f ↦
      sLocalPureTensor φ f_v (sLocalIdeleToAdele u) * (χ u : ℂ) *
        (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s)
      (sLocalIdeleMeasure F S_f) := by
  let _ : SigmaFinite (archIdeleMeasure F (S_f := S_f)) := sigmaFinite_archIdeleMeasure
  let gA : (InfiniteAdeleRing F)ˣ → ℂ := fun u₁ ↦
    φ (InfiniteAdeleRing.ringEquiv_mixedSpace F (u₁ : InfiniteAdeleRing F)) *
      (χ (u₁, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) *
      (((sLocalNorm (u₁, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ) : ℂ) ^ s
  let gF : (∀ v : S_f, (v.1.adicCompletion F)ˣ) → ℂ := fun u₂ ↦
    ∏ v : S_f, f_v v (u₂ v : v.1.adicCompletion F) * (χ.finiteComponent v (u₂ v) : ℂ) *
      ((normalizedAbsoluteValue (v.1.adicCompletion F) (u₂ v) : ℝ) : ℂ) ^ s
  have heq : (fun u : SLocalIdele F S_f ↦
      sLocalPureTensor φ f_v (sLocalIdeleToAdele u) * (χ u : ℂ) *
        (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s) = fun u ↦ gA u.1 * gF u.2 := by
    ext u
    rw [sLocalIdeleToAdele, sLocalPureTensor_apply, mul_assoc, sLocalIdele_char_norm_split]
    dsimp only [gA, gF]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp_rw [mul_assoc]
  rw [heq, sLocalIdeleMeasure]
  have hgA : Integrable gA (archIdeleMeasure F (S_f := S_f)) :=
    (integral_archIdeleMeasure_eq_archProductZeta χ φ hs).1
  have hgF : Integrable gF (Measure.pi fun v : S_f ↦ localMulHaar (v.1.adicCompletion F)) := by
    change Integrable (fun u₂ : ∀ v : S_f, (v.1.adicCompletion F)ˣ ↦
      ∏ v : S_f, (fun z : (v.1.adicCompletion F)ˣ ↦
        f_v v (z : v.1.adicCompletion F) * (χ.finiteComponent v z : ℂ) *
          ((normalizedAbsoluteValue (v.1.adicCompletion F) z : ℝ) : ℂ) ^ s) (u₂ v))
      (Measure.pi fun v : S_f ↦ localMulHaar (v.1.adicCompletion F))
    exact Integrable.fintype_prod_dep fun v ↦
      integrable_nonArchZetaIntegrand_of_re_pos (hf v) (χ.finiteComponent v) hs
  exact hgA.mul_prod hgF

/-- **Equation `(3.3.1.33)` (Pure-tensor factorization of `Z_S`):** for `0 < s.re`,
`Z_S(φ ⊗ ∏_{v ∈ S_f} f_v, χ, s) = Z_{S_∞}(φ, χ, s) * ∏_{v ∈ S_f} Z_v(f_v, χ_v, s)`. -/
theorem sLocalZetaIntegral_sLocalPureTensor
    (φ : ArchSLocalTestFn F)
    {f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ}
    (_hf : ∀ v : S_f, f_v v ∈ localSchwartz (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] {s : ℂ} (hs : 0 < s.re) :
    sLocalZetaIntegral (sLocalPureTensor φ f_v) χ s =
      archProductZeta χ φ s * ∏ v : S_f, nonArchZetaIntegral (f_v v) (χ.finiteComponent v) s := by
  let gA : (InfiniteAdeleRing F)ˣ → ℂ := fun u₁ ↦
    φ (InfiniteAdeleRing.ringEquiv_mixedSpace F (u₁ : InfiniteAdeleRing F)) *
      (χ (u₁, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℂ) *
      (((sLocalNorm (u₁, (1 : ∀ v : S_f, (v.1.adicCompletion F)ˣ)) : ℝ≥0) : ℝ) : ℂ) ^ s
  let gF : (∀ v : S_f, (v.1.adicCompletion F)ˣ) → ℂ := fun u₂ ↦
    ∏ v : S_f, f_v v (u₂ v : v.1.adicCompletion F) * (χ.finiteComponent v (u₂ v) : ℂ) *
      ((normalizedAbsoluteValue (v.1.adicCompletion F) (u₂ v) : ℝ) : ℂ) ^ s
  have heq : (fun u : SLocalIdele F S_f ↦
      sLocalPureTensor φ f_v (sLocalIdeleToAdele u) * (χ u : ℂ) *
        (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s) = fun u ↦ gA u.1 * gF u.2 := by
    ext u
    rw [sLocalIdeleToAdele, sLocalPureTensor_apply, mul_assoc, sLocalIdele_char_norm_split]
    dsimp only [gA, gF]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp_rw [mul_assoc]
  rw [sLocalZetaIntegral_def, heq, sLocalIdeleMeasure]
  let _ : SigmaFinite (archIdeleMeasure F (S_f := S_f)) := sigmaFinite_archIdeleMeasure
  rw [integral_prod_mul gA gF, (integral_archIdeleMeasure_eq_archProductZeta χ φ hs).2]
  congr 1
  exact integral_fintype_prod_eq_prod
    (μ := fun v : S_f ↦ localMulHaar (v.1.adicCompletion F))
    (fun (v : S_f) (z : (v.1.adicCompletion F)ˣ) ↦
      f_v v (z : v.1.adicCompletion F) * (χ.finiteComponent v z : ℂ) *
        ((normalizedAbsoluteValue (v.1.adicCompletion F) z : ℝ) : ℂ) ^ s)

/-- Specialization of `(3.3.1.33)` to `sLocalUnramifiedPureTensor (archGaussian χ)` when `χ` is
unramified at every `v ∈ S_f`: `Z_S(Φ_χ ⊗ ∏ 1_{𝒪_v}, χ, s) = L_S(χ, s)` on `Re s > 0`. -/
theorem sLocalZetaIntegral_unramifiedPureTensor_archGaussian
    (χ : SLocalUnitaryChar F S_f)
    (hunram : ∀ v : S_f, IsUnramifiedLocalChar (χ.finiteComponent v))
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    {s : ℂ} (hs : 0 < s.re) :
    sLocalZetaIntegral (sLocalUnramifiedPureTensor (archGaussian χ)) χ s =
      sLocalEulerFactor χ s := by
  have hind : sLocalUnramifiedPureTensor (archGaussian χ) =
      sLocalPureTensor (archGaussian χ)
        (fun v : S_f ↦ (𝒪[v.1.adicCompletion F] : Set (v.1.adicCompletion F)).indicator 1) :=
    sLocalUnramifiedPureTensor_def (archGaussian χ)
  rw [hind,
    sLocalZetaIntegral_sLocalPureTensor (archGaussian χ)
      (f_v := fun v : S_f ↦ (𝒪[v.1.adicCompletion F] : Set (v.1.adicCompletion F)).indicator 1)
      (fun v ↦ localSchwartz_indicator_isCompact_isOpen
        (IsNonarchimedeanLocalField.isCompact_closedBall (v.1.adicCompletion F) 1)
        Valuation.isOpen_integer 1) χ hs,
    archProductZeta_archGaussian χ hs, sLocalEulerFactor_def]
  congr 1
  exact Finset.prod_congr rfl fun v _ ↦
    nonArchZetaIntegral_indicator_integer_of_isUnramified (hunram v) hs

private lemma boxIndicator_mem_localSchwartz {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (c : K) (N : ℤ) :
    ((c +ᵥ (valuationBall K N : Set K)).indicator (1 : K → ℂ)) ∈ localSchwartz K :=
  localSchwartz_indicator_isCompact_isOpen
    ((isCompact_valuationBall' N).image (Homeomorph.addLeft c).continuous)
    ((Homeomorph.addLeft c).isOpenMap _ (isOpen_valuationBall' N)) 1

/-- **Lemma 3.3.1.7(1a) (Integrability on `Re s > 0`):** for every `f ∈ SLocalSchwartz F S_f`
and `s : ℂ` with `0 < s.re`, the `S`-local idelic `Z`-integrand `(3.3.1.27)` is integrable with
respect to `sLocalIdeleMeasure`. -/
theorem integrable_sLocalZetaIntegrand_of_re_pos
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun u : SLocalIdele F S_f ↦
      f (sLocalIdeleToAdele u) * (χ u : ℂ) * (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s)
      (sLocalIdeleMeasure F S_f) := by
  obtain ⟨m, c, N, φ, hsum⟩ := exists_finset_box_sum_of_mem_sLocalSchwartz hf
  have hfun : (fun u : SLocalIdele F S_f ↦
        f (sLocalIdeleToAdele u) * (χ u : ℂ) * (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s) =
      fun u ↦ ∑ i : Fin m,
        sLocalPureTensor (φ i)
          (fun v ↦ (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1)
          (sLocalIdeleToAdele u) * (χ u : ℂ) * (((sLocalNorm u : ℝ≥0) : ℝ) : ℂ) ^ s := by
    ext u
    rw [hsum (sLocalIdeleToAdele u), Finset.sum_mul, Finset.sum_mul]
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
    integrable_sLocalZetaIntegrand_sLocalPureTensor (φ i)
      (fun v ↦ boxIndicator_mem_localSchwartz (c i v) N) χ hs

/-- Additivity of `sLocalZetaIntegral` on `SLocalSchwartz F S_f` for `0 < s.re`. -/
theorem sLocalZetaIntegral_add
    {f g : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (hg : g ∈ SLocalSchwartz F S_f) (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] {s : ℂ} (hs : 0 < s.re) :
    sLocalZetaIntegral (f + g) χ s = sLocalZetaIntegral f χ s + sLocalZetaIntegral g χ s := by
  rw [sLocalZetaIntegral_def, sLocalZetaIntegral_def, sLocalZetaIntegral_def]
  simp_rw [Pi.add_apply, add_mul]
  exact integral_add (integrable_sLocalZetaIntegrand_of_re_pos hf χ hs)
    (integrable_sLocalZetaIntegrand_of_re_pos hg χ hs)

/-- Scaling linearity of `sLocalZetaIntegral`. -/
theorem sLocalZetaIntegral_smul (c : ℂ) (f : SLocalAdele F S_f → ℂ)
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [MeasurableSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] (s : ℂ) :
    sLocalZetaIntegral (c • f) χ s = c * sLocalZetaIntegral f χ s := by
  rw [sLocalZetaIntegral_def, sLocalZetaIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Finite-sum linearity of `sLocalZetaIntegral` on `SLocalSchwartz F S_f` for `0 < s.re`. -/
theorem sLocalZetaIntegral_sum
    {κ : Type*} (t : Finset κ) (f : κ → SLocalAdele F S_f → ℂ)
    (hf : ∀ i ∈ t, f i ∈ SLocalSchwartz F S_f) (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] {s : ℂ} (hs : 0 < s.re) :
    sLocalZetaIntegral (∑ i ∈ t, f i) χ s = ∑ i ∈ t, sLocalZetaIntegral (f i) χ s := by
  induction t using Finset.induction with
  | empty => simp [sLocalZetaIntegral_def]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sLocalZetaIntegral_add (hf a (Finset.mem_insert_self a t))
        ((SLocalSchwartz F S_f).sum_mem fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) χ hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Equation `(3.3.1.34)` (Finite box-sum decomposition of `Z_S`):** every `f ∈ SLocalSchwartz`
has a finite `Fin m` decomposition into pure-tensor zeta products on `Re s > 0`. -/
theorem exists_finset_box_sum_sLocalZetaIntegral
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] :
    ∃ (m : ℕ) (c : Fin m → ∀ v : S_f, v.1.adicCompletion F) (N : ℤ)
      (φ : Fin m → ArchSLocalTestFn F),
      (∀ x : SLocalAdele F S_f, f x = ∑ i : Fin m,
        sLocalPureTensor (φ i)
          (fun v ↦ (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1) x) ∧
      ∀ (χ : SLocalUnitaryChar F S_f) {s : ℂ}, 0 < s.re →
        sLocalZetaIntegral f χ s = ∑ i : Fin m,
          archProductZeta χ (φ i) s *
            ∏ v : S_f, nonArchZetaIntegral
              ((c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1)
              (χ.finiteComponent v) s := by
  obtain ⟨m, c, N, φ, hsum⟩ := exists_finset_box_sum_of_mem_sLocalSchwartz hf
  refine ⟨m, c, N, φ, hsum, fun χ s hs ↦ ?_⟩
  let b : Fin m → ∀ v : S_f, v.1.adicCompletion F → ℂ := fun i v ↦
    (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1
  have hfeq : f = ∑ i : Fin m, sLocalPureTensor (φ i) (b i) := by
    ext x
    rw [hsum x, Finset.sum_apply]
  rw [hfeq, sLocalZetaIntegral_sum Finset.univ _
    (fun i _ ↦ sLocalPureTensor_mem (φ i) fun v ↦ boxIndicator_mem_localSchwartz (c i v) N) χ hs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sLocalZetaIntegral_sLocalPureTensor (φ i)
    (fun v ↦ boxIndicator_mem_localSchwartz (c i v) N) χ hs

private lemma analyticOnNhd_nonArchZetaIntegral_re_pos {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    {f : K → ℂ} (hf : f ∈ localSchwartz K) (χ : PontryaginDual Kˣ) :
    AnalyticOnNhd ℂ (nonArchZetaIntegral f χ) {s : ℂ | 0 < s.re} := by
  have han : AnalyticOnNhd ℂ (fun s ↦ nonArchZetaDivEuler f χ s * nonArchEulerFactor χ s)
      {s : ℂ | 0 < s.re} :=
    (((differentiable_nonArchZetaDivEuler hf χ).differentiableOn.analyticOnNhd isOpen_univ).mono
      (subset_univ _)).mul (analyticOnNhd_nonArchEulerFactor_re_pos χ)
  intro s₀ hs₀
  have hev : (fun s ↦ nonArchZetaDivEuler f χ s * nonArchEulerFactor χ s) =ᶠ[𝓝 s₀]
      nonArchZetaIntegral f χ :=
    eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀,
      fun z hz ↦ by
        dsimp only
        rw [nonArchZetaDivEuler_eq_div_of_re_pos hf χ hz,
          div_mul_cancel₀ _ (nonArchEulerFactor_ne_zero_of_re_pos χ hz)]⟩
  exact (han s₀ hs₀).congr hev

private lemma analyticOnNhd_finset_prod {ι : Type*} (t : Finset ι) {U : Set ℂ}
    (g : ι → ℂ → ℂ) (hg : ∀ i ∈ t, AnalyticOnNhd ℂ (g i) U) :
    AnalyticOnNhd ℂ (fun s ↦ ∏ i ∈ t, g i s) U := by
  induction t using Finset.induction with
  | empty => simpa using analyticOnNhd_const (v := (1 : ℂ)) (s := U)
  | @insert a t ha ih =>
    have heq : (fun s ↦ ∏ i ∈ insert a t, g i s) = fun s ↦ g a s * ∏ i ∈ t, g i s :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_finset_sum {ι : Type*} (t : Finset ι) {U : Set ℂ}
    (g : ι → ℂ → ℂ) (hg : ∀ i ∈ t, AnalyticOnNhd ℂ (g i) U) :
    AnalyticOnNhd ℂ (fun s ↦ ∑ i ∈ t, g i s) U := by
  induction t using Finset.induction with
  | empty => simpa using analyticOnNhd_const (v := (0 : ℂ)) (s := U)
  | @insert a t ha ih =>
    have heq : (fun s ↦ ∑ i ∈ insert a t, g i s) = fun s ↦ g a s + ∑ i ∈ t, g i s :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Lemma 3.3.1.7(1b) (Holomorphicity on `Re s > 0`):** for every `f ∈ SLocalSchwartz F S_f`,
`sLocalZetaIntegral f χ` is complex analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_sLocalZetaIntegral_re_pos
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] :
    AnalyticOnNhd ℂ (sLocalZetaIntegral f χ) {s : ℂ | 0 < s.re} := by
  obtain ⟨m, c, N, φ, -, heq⟩ := exists_finset_box_sum_sLocalZetaIntegral hf
  let G : ℂ → ℂ := fun s ↦ ∑ i : Fin m,
    archProductZeta χ (φ i) s *
      ∏ v : S_f, nonArchZetaIntegral
        ((c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1)
        (χ.finiteComponent v) s
  have hG_an : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re} :=
    analyticOnNhd_finset_sum Finset.univ _ fun i _ ↦
      (analyticOnNhd_archProductZeta_re_pos χ (φ i)).mul
        (analyticOnNhd_finset_prod Finset.univ _ fun v _ ↦
          analyticOnNhd_nonArchZetaIntegral_re_pos
            (boxIndicator_mem_localSchwartz (c i v) N) (χ.finiteComponent v))
  intro s₀ hs₀
  have hev : G =ᶠ[𝓝 s₀] sLocalZetaIntegral f χ :=
    eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀,
      fun z hz ↦ (heq χ hz).symm⟩
  exact (hG_an s₀ hs₀).congr hev

/-- Pure-tensor local functional equation quotient on `0 < s.re < 1`:
`Z_S(φ ⊗ ∏ f_v, χ, s) / L_S(χ, s) = ε_S(ψ, μ, χ, s) *`
`(Z_S(sLocalFourier ψ μ (φ ⊗ ∏ f_v), χ⁻¹, 1 - s) / L_S(χ⁻¹, 1 - s))`. -/
private theorem sLocalZetaIntegral_div_euler_pureTensor_functional_eq
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {μ : ∀ v : S_f, Measure (v.1.adicCompletion F)}
    (hμ : ∀ v : S_f, IsSelfDualAddHaar (ψ v) (μ v))
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    (φ : ArchSLocalTestFn F)
    {f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ}
    (hf : ∀ v : S_f, f_v v ∈ localSchwartz (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    sLocalZetaIntegral (sLocalPureTensor φ f_v) χ s / sLocalEulerFactor χ s =
      sLocalEpsilon ψ μ χ s *
        (sLocalZetaIntegral (sLocalFourier ψ μ (sLocalPureTensor φ f_v)) χ⁻¹ (1 - s) /
          sLocalEulerFactor χ⁻¹ (1 - s)) := by
  have _ : ∀ v : S_f, (μ v).IsAddHaarMeasure := fun v ↦ (hμ v).1
  have hs₁' : 0 < (1 - s).re := by simp [Complex.sub_re]; linarith
  rw [sLocalFourier_sLocalPureTensor μ ψ φ f_v,
    sLocalZetaIntegral_sLocalPureTensor φ hf χ hs₀,
    sLocalZetaIntegral_sLocalPureTensor (archFourier φ)
      (fun v ↦ nonArchFourier_mem_localSchwartz (hψ v) (μ v) (hf v)) χ⁻¹ hs₁',
    sLocalEulerFactor_def, sLocalEulerFactor_def, sLocalEpsilon_def]
  have harch := archProductZeta_div_euler_eq_functional_eq χ φ hs₀ hs₁
  have hfin : (∏ v : S_f, nonArchZetaIntegral (f_v v) (χ.finiteComponent v) s) /
        (∏ v : S_f, nonArchEulerFactor (χ.finiteComponent v) s) =
      (∏ v : S_f, nonArchLocalEpsilon (ψ v) (μ v) (χ.finiteComponent v) s) *
        ((∏ v : S_f, nonArchZetaIntegral (nonArchFourier (ψ v) (μ v) (f_v v))
            ((χ⁻¹).finiteComponent v) (1 - s)) /
          ∏ v : S_f, nonArchEulerFactor ((χ⁻¹).finiteComponent v) (1 - s)) := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hloc := nonArchZetaDivEuler_eq_epsilon_mul_fourier (hψ v) (hμ v) (hf v)
      (χ.finiteComponent v) s
    rw [nonArchZetaDivEuler_eq_div_of_re_pos (hf v) (χ.finiteComponent v) hs₀,
      nonArchZetaDivEuler_eq_div_of_re_pos
        (nonArchFourier_mem_localSchwartz (hψ v) (μ v) (hf v))
        (χ.finiteComponent v)⁻¹ hs₁'] at hloc
    rw [SLocalUnitaryChar.finiteComponent_inv]
    exact hloc
  rw [mul_div_mul_comm, harch, mul_div_mul_comm, hfin]
  ring

/-- **`S`-local functional equation of `Z_S / L_S` on `0 < s.re < 1`:** for every
`f ∈ SLocalSchwartz F S_f`, smooth unitary `(ψ_v)`, and self-dual Haar measures `(μ_v)`,
`Z_S(f, χ, s) / L_S(χ, s) = ε_S(ψ, μ, χ, s) * Z_S(𝓕_{ψ,μ} f, χ⁻¹, 1 - s) / L_S(χ⁻¹, 1 - s)`. -/
theorem sLocalZetaIntegral_div_euler_eq_functional_eq
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {μ : ∀ v : S_f, Measure (v.1.adicCompletion F)}
    (hμ : ∀ v : S_f, IsSelfDualAddHaar (ψ v) (μ v))
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    sLocalZetaIntegral f χ s / sLocalEulerFactor χ s =
      sLocalEpsilon ψ μ χ s *
        (sLocalZetaIntegral (sLocalFourier ψ μ f) χ⁻¹ (1 - s) /
          sLocalEulerFactor χ⁻¹ (1 - s)) := by
  have _ : ∀ v : S_f, (μ v).IsAddHaarMeasure := fun v ↦ (hμ v).1
  have hs₁' : 0 < (1 - s).re := by simp [Complex.sub_re]; linarith
  obtain ⟨m, c, N, φ, hsum⟩ := exists_finset_box_sum_of_mem_sLocalSchwartz hf
  let b : Fin m → ∀ v : S_f, v.1.adicCompletion F → ℂ := fun i v ↦
    (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1
  have hb_mem (i : Fin m) (v : S_f) : b i v ∈ localSchwartz (v.1.adicCompletion F) :=
    boxIndicator_mem_localSchwartz (c i v) N
  have hfeq : f = ∑ i : Fin m, sLocalPureTensor (φ i) (b i) := by
    ext x
    rw [hsum x, Finset.sum_apply]
  have hf_mem (i : Fin m) : sLocalPureTensor (φ i) (b i) ∈ SLocalSchwartz F S_f :=
    sLocalPureTensor_mem (φ i) (hb_mem i)
  have hfour_mem (i : Fin m) :
      sLocalFourier ψ μ (sLocalPureTensor (φ i) (b i)) ∈ SLocalSchwartz F S_f :=
    sLocalFourier_mem_sLocalSchwartz hψ μ (hf_mem i)
  rw [hfeq, sLocalZetaIntegral_sum Finset.univ _ (fun i _ ↦ hf_mem i) χ hs₀,
    sLocalFourier_sum_of_mem_sLocalSchwartz hψ μ Finset.univ _ (fun i _ ↦ hf_mem i),
    sLocalZetaIntegral_sum Finset.univ _ (fun i _ ↦ hfour_mem i) χ⁻¹ hs₁',
    Finset.sum_div, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sLocalZetaIntegral_div_euler_pureTensor_functional_eq hψ hμ (φ i) (hb_mem i) χ hs₀ hs₁

/-- **`S`-local functional equation of `Z_S` on `0 < s.re < 1`:**
`Z_S(f, χ, s) = ρ_S(ψ, μ, χ, s) * Z_S(sLocalFourier ψ μ f, χ⁻¹, 1 - s)`. -/
theorem sLocalZetaIntegral_functional_eq
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {μ : ∀ v : S_f, Measure (v.1.adicCompletion F)}
    (hμ : ∀ v : S_f, IsSelfDualAddHaar (ψ v) (μ v))
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    sLocalZetaIntegral f χ s =
      sLocalRho ψ μ χ s * sLocalZetaIntegral (sLocalFourier ψ μ f) χ⁻¹ (1 - s) := by
  have hfe := sLocalZetaIntegral_div_euler_eq_functional_eq hψ hμ hf χ hs₀ hs₁
  rw [div_eq_iff (sLocalEulerFactor_ne_zero_of_re_pos χ hs₀)] at hfe
  rw [hfe, sLocalRho_eq_epsilon_mul_euler_div]
  ring

/-- **Lemma 3.3.1.7(2) (Entire quotient `Z_S / L_S`):** the holomorphic continuation of
`s ↦ Z_S(f, χ, s) / L_S(χ, s)` to the entire complex plane `ℂ`, defined on `Re s ≤ 0` via the
canonical self-dual `S`-local Fourier transform `(defaultSmoothUnitaryAddChar, selfDualAddHaar)`.
-/
@[expose] def sLocalZetaDivEuler
    (f : SLocalAdele F S_f → ℂ) (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [MeasurableSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] (s : ℂ) : ℂ :=
  let ψ₀ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ :=
    fun v ↦ defaultSmoothUnitaryAddChar (v.1.adicCompletion F)
  let μ₀ : ∀ v : S_f, Measure (v.1.adicCompletion F) := fun v ↦ selfDualAddHaar (ψ₀ v)
  if 0 < s.re then sLocalZetaIntegral f χ s / sLocalEulerFactor χ s
  else sLocalEpsilon ψ₀ μ₀ χ s *
    (sLocalZetaIntegral (sLocalFourier ψ₀ μ₀ f) χ⁻¹ (1 - s) / sLocalEulerFactor χ⁻¹ (1 - s))

/-- On `{s : ℂ | 0 < s.re}`, `sLocalZetaDivEuler f χ s` agrees with
`sLocalZetaIntegral f χ s / sLocalEulerFactor χ s`. -/
theorem sLocalZetaDivEuler_eq_div_of_re_pos
    (f : SLocalAdele F S_f → ℂ) (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [MeasurableSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] {s : ℂ} (hs : 0 < s.re) :
    sLocalZetaDivEuler f χ s = sLocalZetaIntegral f χ s / sLocalEulerFactor χ s := by
  simp [sLocalZetaDivEuler, hs]

/-- **Entire continuation (`Lemma 3.3.1.7(2)`):** for every `f ∈ SLocalSchwartz F S_f`,
`sLocalZetaDivEuler f χ` is complex differentiable on all of `ℂ`. -/
theorem differentiable_sLocalZetaDivEuler
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] :
    Differentiable ℂ (sLocalZetaDivEuler f χ) := by
  let ψ₀ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ :=
    fun v ↦ defaultSmoothUnitaryAddChar (v.1.adicCompletion F)
  let μ₀ : ∀ v : S_f, Measure (v.1.adicCompletion F) := fun v ↦ selfDualAddHaar (ψ₀ v)
  have hψ₀ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ₀ v) :=
    fun v ↦ isSmoothUnitaryAddChar_defaultSmoothUnitaryAddChar (v.1.adicCompletion F)
  have hμ₀ : ∀ v : S_f, IsSelfDualAddHaar (ψ₀ v) (μ₀ v) :=
    fun v ↦ isSelfDualAddHaar_selfDualAddHaar (hψ₀ v)
  have _ : ∀ v : S_f, (μ₀ v).IsAddHaarMeasure := fun v ↦ (hμ₀ v).1
  let h₁ : ℂ → ℂ := fun s ↦ sLocalZetaIntegral f χ s / sLocalEulerFactor χ s
  let h₂ : ℂ → ℂ := fun s ↦ sLocalEpsilon ψ₀ μ₀ χ s *
    (sLocalZetaIntegral (sLocalFourier ψ₀ μ₀ f) χ⁻¹ (1 - s) / sLocalEulerFactor χ⁻¹ (1 - s))
  have hh₁ : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ h₁ s := fun s hs ↦ by
    have ha : DifferentiableAt ℂ (sLocalZetaIntegral f χ) s :=
      (analyticOnNhd_sLocalZetaIntegral_re_pos hf χ s hs).differentiableAt
    have hb : DifferentiableAt ℂ (fun z ↦ (sLocalEulerFactor χ z)⁻¹) s :=
      differentiable_inv_sLocalEulerFactor χ s
    exact (ha.mul hb).congr_of_eventuallyEq (.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
  have hh₂ : ∀ s : ℂ, s.re < 1 → DifferentiableAt ℂ h₂ s := fun s hs ↦ by
    have hs' : 0 < (1 - s).re := by simp [Complex.sub_re]; linarith
    have hfour_diff : DifferentiableAt ℂ
        (fun z ↦ sLocalZetaIntegral (sLocalFourier ψ₀ μ₀ f) χ⁻¹ (1 - z) /
          sLocalEulerFactor χ⁻¹ (1 - z)) s := by
      have ha : DifferentiableAt ℂ
          (sLocalZetaIntegral (sLocalFourier ψ₀ μ₀ f) χ⁻¹) (1 - s) :=
        (analyticOnNhd_sLocalZetaIntegral_re_pos
          (sLocalFourier_mem_sLocalSchwartz hψ₀ μ₀ hf) χ⁻¹ (1 - s) hs').differentiableAt
      have hb : DifferentiableAt ℂ (fun z ↦ (sLocalEulerFactor χ⁻¹ z)⁻¹) (1 - s) :=
        differentiable_inv_sLocalEulerFactor χ⁻¹ (1 - s)
      have hc : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - z) s :=
        (differentiableAt_const _).sub differentiableAt_id
      exact ((ha.mul hb).comp s hc).congr_of_eventuallyEq
        (.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
    exact (differentiable_sLocalEpsilon hψ₀ μ₀ χ s).mul hfour_diff
  intro s
  rcases lt_or_ge 0 s.re with hs | hs
  · have hev : sLocalZetaDivEuler f χ =ᶠ[𝓝 s] h₁ :=
      eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re},
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs,
        fun z (hz : 0 < z.re) ↦ by
          change (if 0 < z.re then sLocalZetaIntegral f χ z / sLocalEulerFactor χ z
            else sLocalEpsilon ψ₀ μ₀ χ z *
              (sLocalZetaIntegral (sLocalFourier ψ₀ μ₀ f) χ⁻¹ (1 - z) /
                sLocalEulerFactor χ⁻¹ (1 - z))) = h₁ z
          simp only [hz, ↓reduceIte]; rfl⟩
    exact (hh₁ s hs).congr_of_eventuallyEq hev
  · have hs1 : s.re < 1 := by linarith
    have hev : sLocalZetaDivEuler f χ =ᶠ[𝓝 s] h₂ :=
      eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | z.re < 1},
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs1,
        fun z (hz1 : z.re < 1) ↦ by
          change (if 0 < z.re then sLocalZetaIntegral f χ z / sLocalEulerFactor χ z
            else sLocalEpsilon ψ₀ μ₀ χ z *
              (sLocalZetaIntegral (sLocalFourier ψ₀ μ₀ f) χ⁻¹ (1 - z) /
                sLocalEulerFactor χ⁻¹ (1 - z))) = h₂ z
          by_cases hz0 : 0 < z.re
          · simp only [hz0, ↓reduceIte]
            exact sLocalZetaIntegral_div_euler_eq_functional_eq hψ₀ hμ₀ hf χ hz0 hz1
          · simp only [hz0, ↓reduceIte]; rfl⟩
    exact (hh₂ s hs1).congr_of_eventuallyEq hev

/-- `sLocalZetaDivEuler f χ` is complex analytic on `Set.univ`. -/
theorem analyticOnNhd_sLocalZetaDivEuler
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] :
    AnalyticOnNhd ℂ (sLocalZetaDivEuler f χ) Set.univ :=
  (differentiable_sLocalZetaDivEuler hf χ).differentiableOn.analyticOnNhd isOpen_univ

/-- Pure-tensor formula for `sLocalZetaDivEuler`: on all `s : ℂ`,
`sLocalZetaDivEuler (φ ⊗ ∏ f_v) χ s =`
`archZetaDivEuler χ φ s * ∏ v ∈ S_f, nonArchZetaDivEuler (f_v v) (χ_v) s`. -/
theorem sLocalZetaDivEuler_sLocalPureTensor
    (φ : ArchSLocalTestFn F)
    {f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ}
    (hf : ∀ v : S_f, f_v v ∈ localSchwartz (v.1.adicCompletion F))
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] (s : ℂ) :
    sLocalZetaDivEuler (sLocalPureTensor φ f_v) χ s =
      archZetaDivEuler χ φ s *
        ∏ v : S_f, nonArchZetaDivEuler (f_v v) (χ.finiteComponent v) s := by
  let Lhs := sLocalZetaDivEuler (sLocalPureTensor φ f_v) χ
  let Rhs := fun z : ℂ ↦
    archZetaDivEuler χ φ z * ∏ v : S_f, nonArchZetaDivEuler (f_v v) (χ.finiteComponent v) z
  have hL_an : AnalyticOnNhd ℂ Lhs Set.univ :=
    analyticOnNhd_sLocalZetaDivEuler (sLocalPureTensor_mem φ hf) χ
  have hR_an : AnalyticOnNhd ℂ Rhs Set.univ :=
    (analyticOnNhd_archZetaDivEuler χ φ).mul (analyticOnNhd_finset_prod Finset.univ _
      fun v _ ↦ ((differentiable_nonArchZetaDivEuler (hf v)
        (χ.finiteComponent v)).differentiableOn.analyticOnNhd isOpen_univ))
  have hev : Lhs =ᶠ[𝓝 (1 : ℂ)] Rhs := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp), fun z hz ↦ ?_⟩
    dsimp only [Lhs, Rhs]
    rw [sLocalZetaDivEuler_eq_div_of_re_pos _ χ hz,
      sLocalZetaIntegral_sLocalPureTensor φ hf χ hz, sLocalEulerFactor_def,
      archZetaDivEuler_eq_div_of_re_pos χ φ hz, mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦
      (nonArchZetaDivEuler_eq_div_of_re_pos (hf v) (χ.finiteComponent v) hz).symm
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an isPreconnected_univ
    (mem_univ (1 : ℂ)) hev (mem_univ s)

/-- Specialization of `sLocalZetaDivEuler_sLocalPureTensor` to unramified characters and
`sLocalUnramifiedPureTensor (archGaussian χ)`: `sLocalZetaDivEuler` is identically `1` on `ℂ`. -/
theorem sLocalZetaDivEuler_unramifiedPureTensor_archGaussian
    (χ : SLocalUnitaryChar F S_f)
    (hunram : ∀ v : S_f, IsUnramifiedLocalChar (χ.finiteComponent v))
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] (s : ℂ) :
    sLocalZetaDivEuler (sLocalUnramifiedPureTensor (archGaussian χ)) χ s = 1 := by
  have hL_an : AnalyticOnNhd ℂ
      (sLocalZetaDivEuler (sLocalUnramifiedPureTensor (archGaussian χ)) χ) Set.univ :=
    analyticOnNhd_sLocalZetaDivEuler
      (sLocalUnramifiedPureTensor_mem (archGaussian χ)) χ
  have hev : sLocalZetaDivEuler (sLocalUnramifiedPureTensor (archGaussian χ)) χ =ᶠ[𝓝 (1 : ℂ)]
      fun _ ↦ (1 : ℂ) := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp), fun z hz ↦ ?_⟩
    rw [sLocalZetaDivEuler_eq_div_of_re_pos _ χ hz,
      sLocalZetaIntegral_unramifiedPureTensor_archGaussian χ hunram hz,
      div_self (sLocalEulerFactor_ne_zero_of_re_pos χ hz)]
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (1 : ℂ)) (s := Set.univ))
    isPreconnected_univ (mem_univ (1 : ℂ)) hev (mem_univ s)

/-- **Box-sum expansion of `sLocalZetaDivEuler` on all `ℂ`:** -/
theorem exists_finset_box_sum_sLocalZetaDivEuler
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ] :
    ∃ (m : ℕ) (c : Fin m → ∀ v : S_f, v.1.adicCompletion F) (N : ℤ)
      (φ : Fin m → ArchSLocalTestFn F),
      (∀ x : SLocalAdele F S_f, f x = ∑ i : Fin m,
        sLocalPureTensor (φ i)
          (fun v ↦ (c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1) x) ∧
      ∀ (χ : SLocalUnitaryChar F S_f) (s : ℂ),
        sLocalZetaDivEuler f χ s = ∑ i : Fin m,
          archZetaDivEuler χ (φ i) s *
            ∏ v : S_f, nonArchZetaDivEuler
              ((c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1)
              (χ.finiteComponent v) s := by
  obtain ⟨m, c, N, φ, hsum, hZ⟩ := exists_finset_box_sum_sLocalZetaIntegral hf
  refine ⟨m, c, N, φ, hsum, fun χ s ↦ ?_⟩
  let Lhs := sLocalZetaDivEuler f χ
  let Rhs := fun z : ℂ ↦ ∑ i : Fin m,
    archZetaDivEuler χ (φ i) z *
      ∏ v : S_f, nonArchZetaDivEuler
        ((c i v +ᵥ (valuationBall (v.1.adicCompletion F) N : Set _)).indicator 1)
        (χ.finiteComponent v) z
  have hL_an : AnalyticOnNhd ℂ Lhs Set.univ := analyticOnNhd_sLocalZetaDivEuler hf χ
  have hR_an : AnalyticOnNhd ℂ Rhs Set.univ :=
    analyticOnNhd_finset_sum Finset.univ _ fun i _ ↦
      (analyticOnNhd_archZetaDivEuler χ (φ i)).mul
        (analyticOnNhd_finset_prod Finset.univ _ fun v _ ↦
          (differentiable_nonArchZetaDivEuler
            (boxIndicator_mem_localSchwartz (c i v) N)
            (χ.finiteComponent v)).differentiableOn.analyticOnNhd isOpen_univ)
  have hev : Lhs =ᶠ[𝓝 (1 : ℂ)] Rhs := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp), fun z hz ↦ ?_⟩
    dsimp only [Lhs, Rhs]
    rw [sLocalZetaDivEuler_eq_div_of_re_pos f χ hz, hZ χ hz, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sLocalEulerFactor_def, archZetaDivEuler_eq_div_of_re_pos χ (φ i) hz,
      mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦
      (nonArchZetaDivEuler_eq_div_of_re_pos
        (boxIndicator_mem_localSchwartz (c i v) N) (χ.finiteComponent v) hz).symm
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an isPreconnected_univ
    (mem_univ (1 : ℂ)) hev (mem_univ s)

/-- **Global `S`-local functional equation (`Lemma 3.3.1.7(2)`):** for any `f ∈ SLocalSchwartz`,
smooth unitary `(ψ_v)`, self-dual Haar measures `(μ_v)`, and any `s : ℂ`,
`sLocalZetaDivEuler f χ s =`
`sLocalEpsilon ψ μ χ s * sLocalZetaDivEuler (sLocalFourier ψ μ f) χ⁻¹ (1 - s)`. -/
theorem sLocalZetaDivEuler_functional_eq
    {ψ : ∀ v : S_f, AddChar (v.1.adicCompletion F) ℂ}
    (hψ : ∀ v : S_f, IsSmoothUnitaryAddChar (ψ v))
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    {μ : ∀ v : S_f, Measure (v.1.adicCompletion F)}
    (hμ : ∀ v : S_f, IsSelfDualAddHaar (ψ v) (μ v))
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f) (s : ℂ) :
    sLocalZetaDivEuler f χ s =
      sLocalEpsilon ψ μ χ s * sLocalZetaDivEuler (sLocalFourier ψ μ f) χ⁻¹ (1 - s) := by
  have _ : ∀ v : S_f, (μ v).IsAddHaarMeasure := fun v ↦ (hμ v).1
  have hL_an : AnalyticOnNhd ℂ (sLocalZetaDivEuler f χ) Set.univ :=
    analyticOnNhd_sLocalZetaDivEuler hf χ
  have hfour_an : AnalyticOnNhd ℂ
      (fun z ↦ sLocalZetaDivEuler (sLocalFourier ψ μ f) χ⁻¹ (1 - z)) Set.univ := by
    intro z _
    exact (analyticOnNhd_sLocalZetaDivEuler (sLocalFourier_mem_sLocalSchwartz hψ μ hf)
      χ⁻¹ (1 - z) (mem_univ _)).comp (analyticAt_const.sub analyticAt_id)
  have hR_an : AnalyticOnNhd ℂ
      (fun z ↦ sLocalEpsilon ψ μ χ z * sLocalZetaDivEuler (sLocalFourier ψ μ f) χ⁻¹ (1 - z))
      Set.univ :=
    ((differentiable_sLocalEpsilon hψ μ χ).differentiableOn.analyticOnNhd isOpen_univ).mul hfour_an
  have hev : sLocalZetaDivEuler f χ =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun z ↦ sLocalEpsilon ψ μ χ z * sLocalZetaDivEuler (sLocalFourier ψ μ f) χ⁻¹ (1 - z) := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re ∧ z.re < 1},
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by constructor <;> norm_num),
      fun z ⟨hz₀, hz₁⟩ ↦ ?_⟩
    have hz₁' : 0 < (1 - z).re := by simp [Complex.sub_re]; linarith
    dsimp only
    rw [sLocalZetaDivEuler_eq_div_of_re_pos f χ hz₀,
      sLocalZetaDivEuler_eq_div_of_re_pos (sLocalFourier ψ μ f) χ⁻¹ hz₁']
    exact sLocalZetaIntegral_div_euler_eq_functional_eq hψ hμ hf χ hz₀ hz₁
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an isPreconnected_univ
    (mem_univ (1 / 2 : ℂ)) hev (mem_univ s)

private lemma exists_strip_iteratedDeriv_finset_prod_nonArchZetaDivEuler_bound
    (χ : SLocalUnitaryChar F S_f)
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    (f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ)
    (hf : ∀ v : S_f, f_v v ∈ localSchwartz (v.1.adicCompletion F))
    {a b : ℝ} (hab : a ≤ b) :
    ∀ (t : Finset S_f) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k
        (fun z ↦ ∏ v ∈ t, nonArchZetaDivEuler (f_v v) (χ.finiteComponent v) z) s‖ ≤ C := by
  intro t
  induction t using Finset.induction with
  | empty =>
    intro k
    refine ⟨1, zero_le_one, fun s _ _ ↦ ?_⟩
    have heq : (fun z : ℂ ↦ ∏ v ∈ (∅ : Finset S_f),
        nonArchZetaDivEuler (f_v v) (χ.finiteComponent v) z) = fun _ ↦ 1 := by simp
    rw [heq]
    cases k with
    | zero => simp
    | succ k => simp [iteratedDeriv_succ']
  | @insert v t hv ih =>
    intro k
    have heq : (fun z : ℂ ↦ ∏ w ∈ insert v t,
          nonArchZetaDivEuler (f_v w) (χ.finiteComponent w) z) =
        fun z ↦ nonArchZetaDivEuler (f_v v) (χ.finiteComponent v) z *
          ∏ w ∈ t, nonArchZetaDivEuler (f_v w) (χ.finiteComponent w) z :=
      funext fun _ ↦ Finset.prod_insert hv
    rw [heq]
    have han_t : AnalyticOnNhd ℂ
        (fun z ↦ ∏ w ∈ t, nonArchZetaDivEuler (f_v w) (χ.finiteComponent w) z) Set.univ :=
      analyticOnNhd_finset_prod t _ fun w _ ↦
        (differentiable_nonArchZetaDivEuler (hf w)
          (χ.finiteComponent w)).differentiableOn.analyticOnNhd isOpen_univ
    exact exists_strip_iteratedDeriv_mul_bound (U := Set.univ) (fun _ _ _ ↦ mem_univ _)
      ((differentiable_nonArchZetaDivEuler (hf v)
        (χ.finiteComponent v)).differentiableOn.analyticOnNhd isOpen_univ)
      han_t
      (fun j ↦ exists_strip_iteratedDeriv_nonArchZetaDivEuler_bound
        (hf v) (χ.finiteComponent v) hab j)
      ih k

private lemma exists_strip_iteratedDeriv_finset_prod_nonArchZetaIntegral_bound
    (χ : SLocalUnitaryChar F S_f)
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    (f_v : ∀ v : S_f, v.1.adicCompletion F → ℂ)
    (hf : ∀ v : S_f, f_v v ∈ localSchwartz (v.1.adicCompletion F))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ (t : Finset S_f) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖iteratedDeriv k
        (fun z ↦ ∏ v ∈ t, nonArchZetaIntegral (f_v v) (χ.finiteComponent v) z) s‖ ≤ C := by
  intro t
  induction t using Finset.induction with
  | empty =>
    intro k
    refine ⟨1, zero_le_one, fun s _ _ ↦ ?_⟩
    have heq : (fun z : ℂ ↦ ∏ v ∈ (∅ : Finset S_f),
        nonArchZetaIntegral (f_v v) (χ.finiteComponent v) z) = fun _ ↦ 1 := by simp
    rw [heq]
    cases k with
    | zero => simp
    | succ k => simp [iteratedDeriv_succ']
  | @insert v t hv ih =>
    intro k
    have heq : (fun z : ℂ ↦ ∏ w ∈ insert v t,
          nonArchZetaIntegral (f_v w) (χ.finiteComponent w) z) =
        fun z ↦ nonArchZetaIntegral (f_v v) (χ.finiteComponent v) z *
          ∏ w ∈ t, nonArchZetaIntegral (f_v w) (χ.finiteComponent w) z :=
      funext fun _ ↦ Finset.prod_insert hv
    rw [heq]
    have han_t : AnalyticOnNhd ℂ
        (fun z ↦ ∏ w ∈ t, nonArchZetaIntegral (f_v w) (χ.finiteComponent w) z)
        {z : ℂ | 0 < z.re} :=
      analyticOnNhd_finset_prod t _ fun w _ ↦
        analyticOnNhd_nonArchZetaIntegral_re_pos (hf w) (χ.finiteComponent w)
    exact exists_strip_iteratedDeriv_mul_bound (U := {z : ℂ | 0 < z.re})
      (fun _ hsa _ ↦ ha.trans_le hsa)
      (analyticOnNhd_nonArchZetaIntegral_re_pos (hf v) (χ.finiteComponent v))
      han_t
      (fun j ↦ exists_strip_iteratedDeriv_nonArchZetaIntegral_bound
        (hf v) (χ.finiteComponent v) ha hab j)
      ih k

/-- **Lemma 3.3.1.7(3a) (Vertical-strip Schwartz-times-exponential decay of `sLocalZetaDivEuler`):**
for every `f ∈ SLocalSchwartz F S_f`, real interval `a ≤ b`, and `k N : ℕ`, there exists `C ≥ 0`
such that for all `σ ∈ [a, b]` and `t : ℝ`,
`(1 + |t|) ^ N * exp (-(([F : ℚ] * π / 4) * |t|)) *`
`‖iteratedDeriv k (sLocalZetaDivEuler f χ) (σ + t * I)‖ ≤ C`. -/
theorem exists_strip_schwartz_mul_exp_sLocalZetaDivEuler
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    {a b : ℝ} (hab : a ≤ b) (k N : ℕ) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N *
        Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
        ‖iteratedDeriv k (sLocalZetaDivEuler f χ) (σ + t * I)‖ ≤ C := by
  obtain ⟨m, c, R, φ, -, hsum_Z⟩ := exists_finset_box_sum_sLocalZetaDivEuler hf
  let b_box : Fin m → ∀ v : S_f, v.1.adicCompletion F → ℂ := fun i v ↦
    (c i v +ᵥ (valuationBall (v.1.adicCompletion F) R : Set _)).indicator 1
  have hb_mem (i : Fin m) (v : S_f) : b_box i v ∈ localSchwartz (v.1.adicCompletion F) :=
    boxIndicator_mem_localSchwartz (c i v) R
  let term : Fin m → ℂ → ℂ := fun i z ↦
    archZetaDivEuler χ (φ i) z *
      ∏ v : S_f, nonArchZetaDivEuler (b_box i v) (χ.finiteComponent v) z
  have hterm_cont (i : Fin m) (s : ℂ) : ContDiffAt ℂ k (term i) s :=
    ((analyticOnNhd_archZetaDivEuler χ (φ i) s (mem_univ _)).mul
      (analyticOnNhd_finset_prod Finset.univ _ (fun v _ ↦
        (differentiable_nonArchZetaDivEuler (hb_mem i v)
          (χ.finiteComponent v)).differentiableOn.analyticOnNhd isOpen_univ)
        s (mem_univ _))).contDiffAt.of_le le_top
  have hterm : ∀ i : Fin m, ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
        ‖iteratedDeriv k (term i) (σ + t * I)‖ ≤ C := by
    intro i
    choose C_A hC_A_nn hC_A using fun j : ℕ ↦
      exists_strip_schwartz_mul_exp_archZetaDivEuler χ (φ i) hab j N
    choose C_F hC_F_nn hC_F using fun j : ℕ ↦
      exists_strip_iteratedDeriv_finset_prod_nonArchZetaDivEuler_bound χ (b_box i)
        (hb_mem i) hab Finset.univ j
    refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * C_A j * C_F (k - j),
      Finset.sum_nonneg fun j _ ↦ by
        have := hC_A_nn j; have := hC_F_nn (k - j); positivity,
      fun σ hσ t ↦ ?_⟩
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    let A : ℂ → ℂ := archZetaDivEuler χ (φ i)
    let F_prod : ℂ → ℂ := fun z ↦ ∏ v : S_f, nonArchZetaDivEuler (b_box i v) (χ.finiteComponent v) z
    have hgA_cont : ContDiffAt ℂ k A s :=
      (analyticOnNhd_archZetaDivEuler χ (φ i) s (mem_univ _)).contDiffAt.of_le le_top
    have hgF_cont : ContDiffAt ℂ k F_prod s :=
      (analyticOnNhd_finset_prod Finset.univ _ (fun v _ ↦
        (differentiable_nonArchZetaDivEuler (hb_mem i v)
          (χ.finiteComponent v)).differentiableOn.analyticOnNhd isOpen_univ)
        s (mem_univ _)).contDiffAt.of_le le_top
    rw [show term i = A * F_prod from rfl, iteratedDeriv_mul hgA_cont hgF_cont]
    calc (1 + |t|) ^ N * Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
          ‖∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℂ) * iteratedDeriv j A s * iteratedDeriv (k - j) F_prod s‖
        ≤ ∑ j ∈ Finset.range (k + 1),
            (1 + |t|) ^ N * Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
              ‖(k.choose j : ℂ) * iteratedDeriv j A s * iteratedDeriv (k - j) F_prod s‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * C_A j * C_F (k - j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 := hC_A j σ hσ t
          rw [show -((Module.finrank ℚ F : ℝ) * Real.pi / 4 * |t|) =
              -((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t| by ring] at h1
          have h2 := hC_F (k - j) s (by simp [s, hσ.1]) (by simp [s, hσ.2])
          have hmul : (1 + |t|) ^ N *
                Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
                ((k.choose j : ℝ) * ‖iteratedDeriv j A s‖ * ‖iteratedDeriv (k - j) F_prod s‖) =
              (k.choose j : ℝ) * ((1 + |t|) ^ N *
                  Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
                  ‖iteratedDeriv j A s‖) * ‖iteratedDeriv (k - j) F_prod s‖ := by ring
          rw [hmul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC_A_nn j))
  choose C_i hC_i_nn hC_i using hterm
  refine ⟨∑ i : Fin m, C_i i, Finset.sum_nonneg fun i _ ↦ hC_i_nn i, fun σ hσ t ↦ ?_⟩
  have hfun : sLocalZetaDivEuler f χ = ∑ i : Fin m, term i := by
    ext z; rw [hsum_Z χ z, Finset.sum_apply]
  rw [hfun, iteratedDeriv_sum (fun i _ ↦ hterm_cont i _)]
  calc (1 + |t|) ^ N * Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
        ‖∑ i : Fin m, iteratedDeriv k (term i) ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ ∑ i : Fin m, (1 + |t|) ^ N *
          Real.exp (-((Module.finrank ℚ F : ℝ) * Real.pi / 4) * |t|) *
          ‖iteratedDeriv k (term i) ((σ : ℂ) + (t : ℂ) * I)‖ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ i : Fin m, C_i i := Finset.sum_le_sum fun i _ ↦ hC_i i σ hσ t

/-- **Lemma 3.3.1.7(3b) (Vertical-strip Schwartz decay of `sLocalZetaIntegral` on `Re s > 0`):**
for every `f ∈ SLocalSchwartz F S_f`, `0 < a ≤ b`, and `k N : ℕ`, there exists `C ≥ 0` such that
for all `σ ∈ [a, b]` and `t : ℝ`,
`(1 + |t|) ^ N * ‖iteratedDeriv k (sLocalZetaIntegral f χ) (σ + t * I)‖ ≤ C`. -/
theorem exists_strip_schwartz_sLocalZetaIntegral
    {f : SLocalAdele F S_f → ℂ} (hf : f ∈ SLocalSchwartz F S_f)
    (χ : SLocalUnitaryChar F S_f)
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (InfiniteAdeleRing F)ˣ] [BorelSpace (InfiniteAdeleRing F)ˣ]
    [∀ v : S_f, MeasurableSpace (v.1.adicCompletion F)ˣ]
    [∀ v : S_f, BorelSpace (v.1.adicCompletion F)ˣ]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (k N : ℕ) :
    ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * ‖iteratedDeriv k (sLocalZetaIntegral f χ) (σ + t * I)‖ ≤ C := by
  obtain ⟨m, c, R, φ, -, hsum_Z⟩ := exists_finset_box_sum_sLocalZetaIntegral hf
  let b_box : Fin m → ∀ v : S_f, v.1.adicCompletion F → ℂ := fun i v ↦
    (c i v +ᵥ (valuationBall (v.1.adicCompletion F) R : Set _)).indicator 1
  have hb_mem (i : Fin m) (v : S_f) : b_box i v ∈ localSchwartz (v.1.adicCompletion F) :=
    boxIndicator_mem_localSchwartz (c i v) R
  let term : Fin m → ℂ → ℂ := fun i z ↦
    archProductZeta χ (φ i) z *
      ∏ v : S_f, nonArchZetaIntegral (b_box i v) (χ.finiteComponent v) z
  have hterm_cont (i : Fin m) {s : ℂ} (hs_pos : 0 < s.re) : ContDiffAt ℂ k (term i) s :=
    ((analyticOnNhd_archProductZeta_re_pos χ (φ i) s hs_pos).mul
      (analyticOnNhd_finset_prod Finset.univ _ (fun v _ ↦
        analyticOnNhd_nonArchZetaIntegral_re_pos (hb_mem i v) (χ.finiteComponent v))
        s hs_pos)).contDiffAt.of_le le_top
  have hterm : ∀ i : Fin m, ∃ C ≥ 0, ∀ σ ∈ Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ N * ‖iteratedDeriv k (term i) (σ + t * I)‖ ≤ C := by
    intro i
    choose C_A hC_A_nn hC_A using fun j : ℕ ↦
      exists_strip_schwartz_archProductZeta χ (φ i) ha hab j N
    choose C_F hC_F_nn hC_F using fun j : ℕ ↦
      exists_strip_iteratedDeriv_finset_prod_nonArchZetaIntegral_bound χ (b_box i)
        (hb_mem i) ha hab Finset.univ j
    refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * C_A j * C_F (k - j),
      Finset.sum_nonneg fun j _ ↦ by
        have := hC_A_nn j; have := hC_F_nn (k - j); positivity,
      fun σ hσ t ↦ ?_⟩
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_pos : 0 < s.re := by simp [s, lt_of_lt_of_le ha hσ.1]
    let A : ℂ → ℂ := archProductZeta χ (φ i)
    let F_prod : ℂ → ℂ := fun z ↦ ∏ v : S_f, nonArchZetaIntegral (b_box i v) (χ.finiteComponent v) z
    have hgA_cont : ContDiffAt ℂ k A s :=
      (analyticOnNhd_archProductZeta_re_pos χ (φ i) s hs_pos).contDiffAt.of_le le_top
    have hgF_cont : ContDiffAt ℂ k F_prod s :=
      (analyticOnNhd_finset_prod Finset.univ _ (fun v _ ↦
        analyticOnNhd_nonArchZetaIntegral_re_pos (hb_mem i v) (χ.finiteComponent v))
        s hs_pos).contDiffAt.of_le le_top
    rw [show term i = A * F_prod from rfl, iteratedDeriv_mul hgA_cont hgF_cont]
    calc (1 + |t|) ^ N * ‖∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℂ) * iteratedDeriv j A s * iteratedDeriv (k - j) F_prod s‖
        ≤ ∑ j ∈ Finset.range (k + 1), (1 + |t|) ^ N *
            ‖(k.choose j : ℂ) * iteratedDeriv j A s * iteratedDeriv (k - j) F_prod s‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * C_A j * C_F (k - j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have h1 := hC_A j σ hσ t
          have h2 := hC_F (k - j) s (by simp [s, hσ.1]) (by simp [s, hσ.2])
          have hmul : (1 + |t|) ^ N *
                ((k.choose j : ℝ) * ‖iteratedDeriv j A s‖ * ‖iteratedDeriv (k - j) F_prod s‖) =
              (k.choose j : ℝ) * ((1 + |t|) ^ N * ‖iteratedDeriv j A s‖) *
                ‖iteratedDeriv (k - j) F_prod s‖ := by ring
          rw [hmul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC_A_nn j))
  choose C_i hC_i_nn hC_i using hterm
  refine ⟨∑ i : Fin m, C_i i, Finset.sum_nonneg fun i _ ↦ hC_i_nn i, fun σ hσ t ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_pos : 0 < s.re := by simp [s, lt_of_lt_of_le ha hσ.1]
  have hev : sLocalZetaIntegral f χ =ᶠ[𝓝 s] ∑ i : Fin m, term i :=
    eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | 0 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_pos,
      fun z hz ↦ by rw [hsum_Z χ hz, Finset.sum_apply]⟩
  rw [hev.iteratedDeriv_eq, iteratedDeriv_sum (fun i _ ↦ hterm_cont i hs_pos)]
  calc (1 + |t|) ^ N * ‖∑ i : Fin m, iteratedDeriv k (term i) s‖
      ≤ ∑ i : Fin m, (1 + |t|) ^ N * ‖iteratedDeriv k (term i) s‖ := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ i : Fin m, C_i i := Finset.sum_le_sum fun i _ ↦ hC_i i σ hσ t

end SLocalZeta

/-! ### 2. Intended-Domain Non-Vacuity Witness (`F = ℚ`, `S_f = {v₂}` with `N(v₂) = 2`) -/

section RatWitness

/-- **Intended-domain non-vacuity witness** on `F = ℚ` with a nonempty finite place set
`S_f = {v₂}` (`Ideal.absNorm v₂.asIdeal = 2`): for the trivial unitary character
`χ = 1 : SLocalUnitaryChar ℚ {v₂}`, the canonical eigen-test function
`f = sLocalUnramifiedPureTensor (archGaussian 1)` satisfies `f ∈ SLocalSchwartz ℚ {v₂}`,
`Z_S(f, 1, s) = L_S(1, s) ≠ 0` on `Re s > 0`, `sLocalZetaDivEuler f 1 s = 1` on `ℂ`, the global
Hecke `L`-series bridge holds (`S`-unit triviality), and
`‖ρ_S(1/2 + τ i)‖ = 1` for canonical self-dual non-archimedean data. -/
theorem exists_sLocalZeta_rat_prime_two_witness :
    let _ : MeasurableSpace (InfiniteAdeleRing ℚ) := borel (InfiniteAdeleRing ℚ)
    let _ : BorelSpace (InfiniteAdeleRing ℚ) := ⟨rfl⟩
    let _ : MeasurableSpace (InfiniteAdeleRing ℚ)ˣ := borel (InfiniteAdeleRing ℚ)ˣ
    let _ : BorelSpace (InfiniteAdeleRing ℚ)ˣ := ⟨rfl⟩
    let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ) :=
      fun v ↦ borel (v.adicCompletion ℚ)
    let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), BorelSpace (v.adicCompletion ℚ) := fun _ ↦ ⟨rfl⟩
    let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ :=
      fun v ↦ borel (v.adicCompletion ℚ)ˣ
    let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), BorelSpace (v.adicCompletion ℚ)ˣ := fun _ ↦ ⟨rfl⟩
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)),
      Ideal.absNorm v.asIdeal = 2 ∧
      let S_f : Finset (HeightOneSpectrum (𝓞 ℚ)) := {v}
      ∃ (χ : SLocalUnitaryChar ℚ S_f) (f : SLocalAdele ℚ S_f → ℂ),
        f ∈ SLocalSchwartz ℚ S_f ∧
        (∀ s : ℂ, 0 < s.re →
          sLocalZetaIntegral f χ s = sLocalEulerFactor χ s ∧ sLocalZetaIntegral f χ s ≠ 0) ∧
        (∀ s : ℂ, sLocalZetaDivEuler f χ s = 1) ∧
        (∀ a : ℚˣ,
          ∀ ha : IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ a ∈
            sIdeles ℚ (S_f : Set (HeightOneSpectrum (𝓞 ℚ))),
          χ (sIdelesToSLocalIdele ⟨IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ a, ha⟩) = 1) ∧
        (∀ w : S_f,
          IsSmoothUnitaryAddChar (defaultSmoothUnitaryAddChar (w.1.adicCompletion ℚ)) ∧
          IsSelfDualAddHaar (defaultSmoothUnitaryAddChar (w.1.adicCompletion ℚ))
            (selfDualAddHaar (defaultSmoothUnitaryAddChar (w.1.adicCompletion ℚ)))) ∧
        (∀ τ : ℝ, ‖sLocalRho
          (fun w : S_f ↦ defaultSmoothUnitaryAddChar (w.1.adicCompletion ℚ))
          (fun w : S_f ↦ selfDualAddHaar (defaultSmoothUnitaryAddChar (w.1.adicCompletion ℚ)))
          χ (1 / 2 + (τ : ℂ) * I)‖ = 1) := by
  let _ : MeasurableSpace (InfiniteAdeleRing ℚ) := borel (InfiniteAdeleRing ℚ)
  let _ : BorelSpace (InfiniteAdeleRing ℚ) := ⟨rfl⟩
  let _ : MeasurableSpace (InfiniteAdeleRing ℚ)ˣ := borel (InfiniteAdeleRing ℚ)ˣ
  let _ : BorelSpace (InfiniteAdeleRing ℚ)ˣ := ⟨rfl⟩
  let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ) :=
    fun v ↦ borel (v.adicCompletion ℚ)
  let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), BorelSpace (v.adicCompletion ℚ) := fun _ ↦ ⟨rfl⟩
  let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), MeasurableSpace (v.adicCompletion ℚ)ˣ :=
    fun v ↦ borel (v.adicCompletion ℚ)ˣ
  let _ : ∀ v : HeightOneSpectrum (𝓞 ℚ), BorelSpace (v.adicCompletion ℚ)ˣ := fun _ ↦ ⟨rfl⟩
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  refine ⟨v, hv, ?_⟩
  let S_f : Finset (HeightOneSpectrum (𝓞 ℚ)) := {v}
  have hunram : ∀ w : S_f,
      IsUnramifiedLocalChar ((1 : SLocalUnitaryChar ℚ S_f).finiteComponent w) := by
    intro w u _
    simp
  refine ⟨(1 : SLocalUnitaryChar ℚ S_f),
    sLocalUnramifiedPureTensor (archGaussian (1 : SLocalUnitaryChar ℚ S_f)),
    sLocalUnramifiedPureTensor_mem _,
    fun s hs ↦ ?_,
    fun s ↦ sLocalZetaDivEuler_unramifiedPureTensor_archGaussian (1 : SLocalUnitaryChar ℚ S_f)
      hunram s,
    fun _ _ ↦ rfl,
    fun w ↦ ⟨isSmoothUnitaryAddChar_defaultSmoothUnitaryAddChar _,
      isSelfDualAddHaar_selfDualAddHaar (isSmoothUnitaryAddChar_defaultSmoothUnitaryAddChar _)⟩,
    fun τ ↦ norm_sLocalRho_half
      (fun w ↦ isSmoothUnitaryAddChar_defaultSmoothUnitaryAddChar _)
      (fun w ↦ isSelfDualAddHaar_selfDualAddHaar
        (isSmoothUnitaryAddChar_defaultSmoothUnitaryAddChar _))
      (1 : SLocalUnitaryChar ℚ S_f) τ⟩
  have hZ := sLocalZetaIntegral_unramifiedPureTensor_archGaussian
    (1 : SLocalUnitaryChar ℚ S_f) hunram hs
  exact ⟨hZ, hZ.symm ▸ sLocalEulerFactor_ne_zero_of_re_pos 1 hs⟩

end RatWitness

end IdelicZeta

end
