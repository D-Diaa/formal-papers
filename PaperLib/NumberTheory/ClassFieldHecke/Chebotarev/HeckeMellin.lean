/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.HeckeCompletion
public import TauCeti.Analysis.MellinTransform.Basic

/-!
# Exact Mellin identity for primitive Hecke L-functions

This module evaluates the Mellin transform of the global Hecke kernel `heckeKernel ψ` on the
half-plane `1 < Re s`, proving
`completedHeckeL ψ s = D_ψ^(s/2) * heckeGammaFactor ψ s * heckeLSeries ψ s` and deducing
`heckeL ψ s = heckeLSeries ψ s`, the residue value `heckeLReg1 K 1 = dedekindZeta_residue K`,
and the nonvanishing of `entireHeckeL 1` at `s = 0` and `s = 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  Set TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate ComplexOrder ENNReal nonZeroDivisors NumberField Topology

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 4. Exact Mellin identity on `Re s > 1` -/

private theorem ae_multHaar_pos : ∀ᵐ t ∂multHaar, 0 < t := by
  rw [ae_iff]
  convert multHaar_Iic_zero using 2
  ext t
  simp

private theorem countable_ringOfIntegers (F : Type*) [Field F] [NumberField F] :
    Countable (𝓞 F) := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  exact Countable.of_equiv _ b.repr.toEquiv.symm

private theorem countable_nonZeroIdeals (F : Type*) [Field F] [NumberField F] :
    Countable (Ideal (𝓞 F))⁰ := by
  have : ∀ n : ℕ, Countable {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm (I : Ideal (𝓞 F)) = n} := by
    intro n
    have hfin : ({I : (Ideal (𝓞 F))⁰ | Ideal.absNorm (I : Ideal (𝓞 F)) = n}).Finite := by
      rcases eq_or_ne n 0 with rfl | hn
      · refine Set.Finite.subset Set.finite_empty fun I hI ↦ ?_
        exact (Ideal.absNorm_pos_of_nonZeroDivisors I).ne' hI
      · have hfn := Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 F) n
        exact (hfn.preimage (Subtype.val_injective.injOn)).subset fun I hI ↦ hI
    exact hfin.countable.to_subtype
  exact Countable.of_equiv (Σ n : ℕ, {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm (I : Ideal (𝓞 F)) = n})
    { toFun := fun p ↦ p.2.1
      invFun := fun I ↦ ⟨Ideal.absNorm (I : Ideal (𝓞 F)), ⟨I, rfl⟩⟩
      left_inv := fun ⟨n, ⟨I, hI⟩⟩ ↦ by subst hI; rfl
      right_inv := fun _ ↦ rfl }

/-- Helper: `twistedTheta ψ 𝔟 y - twistedThetaConst ψ` is the sum over nonzero elements of `𝔟`. -/
private theorem twistedTheta_sub_const_eq_tsum_ne_zero (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    twistedTheta ψ 𝔟 y - twistedThetaConst ψ =
      ∑' a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0},
        finiteCharExt ψ (a.1 : 𝓞 K) *
          twistedArchGaussian ψ.conductor.infinitePart y
            (mixedEmbedding K ((a.1 : 𝓞 K) : K)) := by
  classical
  have hsum := summable_twistedTheta ψ 𝔟 hy
  have h0 : finiteCharExt ψ ((0 : (𝔟 : Ideal (𝓞 K))) : 𝓞 K) *
      twistedArchGaussian ψ.conductor.infinitePart y
        (mixedEmbedding K (((0 : (𝔟 : Ideal (𝓞 K))) : 𝓞 K) : K)) =
      twistedThetaConst ψ := by
    simp only [ZeroMemClass.coe_zero, map_zero]
    rw [twistedThetaConst_eq_ite]
    by_cases h1 : ψ.conductor = Modulus.one K
    · simp only [h1, ↓reduceIte]
      have hfin : ψ.conductor.finitePart = ⊤ := by rw [h1, Modulus.one_finitePart]
      rw [finiteCharExt_zero_of_eq_top ψ hfin, twistedArchGaussian_def, Modulus.one_infinitePart]
      simp [archGaussian_apply]
    · simp only [h1, ↓reduceIte]
      by_cases hfin : ψ.conductor.finitePart = ⊤
      · have hinf : ψ.conductor.infinitePart.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact h1 (Modulus.ext (hfin.trans Modulus.one_finitePart.symm)
            (hemp.trans Modulus.one_infinitePart.symm))
        rw [twistedArchGaussian_zero_of_nonempty hinf, mul_zero]
      · rw [finiteCharExt_zero_of_ne_top ψ hfin, zero_mul]
  rw [twistedTheta_def, hsum.tsum_eq_add_tsum_ite (0 : (𝔟 : Ideal (𝓞 K))), h0,
    add_sub_cancel_left]
  rw [← tsum_subtype_eq_of_support_subset
    (s := {a : (𝔟 : Ideal (𝓞 K)) | a ≠ 0}) (fun a ha ↦ by
      simp only [Function.mem_support, ne_eq] at ha
      intro h0'; exact ha (by simp [h0']))]
  refine tsum_congr fun a ↦ ?_
  have hne : (a : (𝔟 : Ideal (𝓞 K))) ≠ 0 := a.2
  simp [hne]

/-- Norm integral of `twistedArchGaussian S y x * archNorm(y)^(s/2)` over `archHaar K`. -/
private theorem integral_norm_twistedArchGaussian_mul_archNorm_cpow
    (S : Finset {w : InfinitePlace K // w.IsReal}) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ y, ‖twistedArchGaussian S y x * (archNorm y : ℂ) ^ (s / 2)‖ ∂archHaar K =
      (Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
        Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
        Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
        (mixedEmbedding.norm x : ℂ) ^ (-(s.re : ℂ))).re := by
  let absX : mixedSpace K := (fun w ↦ |x.1 w|, x.2)
  have hnorm_place (w : InfinitePlace K) : normAtPlace w absX = normAtPlace w x := by
    rcases isReal_or_isComplex w with hw | hw
    · simp [absX, normAtPlace_apply_of_isReal hw]
    · simp [absX, normAtPlace_apply_of_isComplex hw]
  have hnorm_eq : mixedEmbedding.norm absX = mixedEmbedding.norm x := by
    simp only [mixedEmbedding.norm_apply, hnorm_place]
  have habs_ne : mixedEmbedding.norm absX ≠ 0 := hnorm_eq.symm ▸ hx
  have hsign (w : {w : InfinitePlace K // w.IsReal}) : Real.sign (absX.1 w) = 1 := by
    have hpos : 0 < |x.1 w| := by
      have hnw : normAtPlace w.1 x ≠ 0 := mixedEmbedding.norm_ne_zero_iff.mp hx w.1
      rw [normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs] at hnw
      exact (abs_nonneg _).lt_of_ne' hnw
    exact Real.sign_of_pos hpos
  have hint := integral_twistedArchGaussian_mul_archNorm_cpow S habs_ne (s := (s.re : ℂ))
    (by simpa using hs)
  have hsignProd : (∏ w ∈ S, Real.sign (absX.1 w) : ℝ) = 1 :=
    Finset.prod_eq_one fun w _ ↦ hsign w
  rw [hsignProd, Complex.ofReal_one, one_mul, hnorm_eq] at hint
  have hpt : ∀ᵐ y ∂archHaar K,
      ((‖twistedArchGaussian S y x * (archNorm y : ℂ) ^ (s / 2)‖ : ℝ) : ℂ) =
        twistedArchGaussian S y absX * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) := by
    filter_upwards [ae_archHaar_pos] with y hy
    have hNy : 0 < archNorm y := archNorm_pos hy
    have hG : archGaussian y absX = archGaussian y x := by
      simp only [archGaussian_apply, hnorm_place]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hNy, div_ofNat_re,
      twistedArchGaussian_def, twistedArchGaussian_def, hG, norm_mul, Complex.norm_real,
      archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Finset.abs_prod]
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), absX]
    have hcpow : ((archNorm y ^ (s.re / 2) : ℝ) : ℂ) = (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) := by
      rw [Complex.ofReal_cpow hNy.le]
      simp
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hcpow]
  have hre := congrArg Complex.re ((integral_congr_ae hpt).trans hint)
  have hofR : (∫ a, ((‖twistedArchGaussian S a x * (archNorm a : ℂ) ^ (s / 2)‖ : ℝ) : ℂ)
      ∂archHaar K) =
      ((∫ a, ‖twistedArchGaussian S a x * (archNorm a : ℂ) ^ (s / 2)‖ ∂archHaar K : ℝ) : ℂ) :=
    integral_ofReal
  rwa [hofR, Complex.ofReal_re] at hre

/-- Relation between Deligne's `Gammaℂ s` and `Gammaℝ (2 * s)`. -/
private theorem two_cpow_one_sub_mul_Gammaℝ_two_mul (s : ℂ) :
    (2 : ℂ) ^ (1 - s) * Gammaℝ (2 * s) = Gammaℂ s := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have h2pi : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-s)
  rw [Gammaℝ_def, Gammaℂ_def, mul_div_cancel_left₀ s h2, h2pi,
    Complex.cpow_sub _ _ h2, Complex.cpow_one, Complex.cpow_neg]
  field_simp [h2]

/-- For a nonzero element `a : 𝓞 K`, `mixedEmbedding.norm (mixedEmbedding K a) = absNorm (a)`. -/
private theorem mixedEmbedding_norm_coe_eq_absNorm (a : 𝓞 K) :
    mixedEmbedding.norm (mixedEmbedding K (a : K)) =
      (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  rw [mixedEmbedding.norm_eq_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int a,
    ← Int.cast_abs (R := ℚ), Rat.cast_intCast, Int.abs_eq_natAbs, Int.cast_natCast]

omit [NumberField K] in
/-- For a nonzero `a : 𝓞 K`, `∏ w ∈ S, Real.sign ((mixedEmbedding K a).1 w) = archSign S a`. -/
private theorem prod_sign_mixedEmbedding_eq_archSign
    (S : Finset {w : InfinitePlace K // w.IsReal}) (a : 𝓞 K) :
    (∏ w ∈ S, Real.sign ((mixedEmbedding K (a : K)).1 w)) = archSign S (a : K) := by
  rw [archSign_def]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [mixedEmbedding_apply_isReal]

/-- Continuity on `(0, ∞)` of the subtracted surface integral for a single ideal `𝔟`. -/
private theorem continuousOn_surface_twistedTheta_sub (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) :
    ContinuousOn (fun u : ℝ ↦
      ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
        (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / classScale ψ 𝔟 ^ 2)) -
          twistedThetaConst ψ) ∂surfaceHaar K) (Set.Ioi 0) := by
  intro u₀ hu₀
  replace hu₀ : 0 < u₀ := hu₀
  refine ContinuousAt.continuousWithinAt ?_
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  have hfm : IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
    isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD.isBounded).ne
  set V := classScale ψ 𝔟
  have hV2 : 0 < V ^ 2 := sq_pos_of_pos (classScale_pos ψ 𝔟)
  obtain ⟨C, _, hC⟩ := exists_forall_mem_Icc_of_isBounded hD.isBounded
  have hCpos : 0 < C := by
    obtain ⟨x, hx⟩ := hD.exists_unitScale_mem (fun _ ↦ 1)
      (mem_normOneSurface.mpr ⟨fun _ ↦ one_pos, by simp [archNorm_apply]⟩)
    have hmem := (unitScale_mem_normOneSurface x).mpr
      (mem_normOneSurface.mpr ⟨fun _ ↦ one_pos, by simp [archNorm_apply]⟩)
    have h1 := hC _ hx hmem (Classical.arbitrary _)
    linarith [h1.1, h1.2, (mem_normOneSurface.mp hmem).1 (Classical.arbitrary _)]
  set δ := C⁻¹ * (u₀ / 2 / V ^ 2) ^ (1 / (Module.finrank ℚ K : ℝ))
  have hδ : 0 < δ := by positivity
  refine continuousAt_of_dominated
    (bound := fun _ ↦ ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
      ((1 / 2 : ℝ) • fun _ ↦ δ)‖ + ‖twistedThetaConst ψ‖) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [Ioi_mem_nhds hu₀] with u (hu : 0 < u)
    refine ((continuous_iff_continuousAt.mpr fun x : normOneSurface K ↦
      (continuousAt_twistedTheta ψ 𝔟
        (surfaceScale_pos (mem_normOneSurface.mp x.2).1 (div_pos hu hV2))).comp
        (f := fun z : normOneSurface K ↦ surfaceScale (z : realSpace K) (u / V ^ 2))
        (continuous_surfaceScale.comp
          (continuous_subtype_val.prodMk continuous_const)).continuousAt).sub
      continuous_const).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self hu₀)] with u (hu : u₀ / 2 < u)
    filter_upwards [ae_restrict_mem (measurable_subtype_coe hD.measurableSet)] with x hx
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_twistedTheta_le_latticeTheta ψ 𝔟 (fun _ ↦ hδ) fun w ↦ by
      simp only [surfaceScale_apply]
      exact mul_le_mul (hC x hx x.2 w).1
        (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hu.le hV2.le) (by positivity))
        (by positivity) ((mem_normOneSurface.mp x.2).1 w).le
  · refine Filter.Eventually.of_forall fun x ↦ ContinuousAt.sub ?_ continuousAt_const
    exact (continuousAt_twistedTheta ψ 𝔟
      (surfaceScale_pos (mem_normOneSurface.mp x.2).1 (div_pos hu₀ hV2))).comp
      (f := fun u : ℝ ↦ surfaceScale (x : realSpace K) (u / V ^ 2))
      (continuous_surfaceScale.comp
        (continuous_const.prodMk (continuous_id.div_const _))).continuousAt

private theorem summable_absNorm_rpow_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-σ)) := by
  have h1 := (summable_idealTerm_of_unitary_of_one_lt_re (K := K) 1 (s := (σ : ℂ))
    (by simpa using hσ)).norm
  refine h1.congr fun I ↦ ?_
  have hpos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
  rw [idealTerm_def, UnitaryIdealWeight.toIdealArithmeticFunction_one, Pi.one_apply, one_div,
    norm_inv, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
    Complex.ofReal_re, Real.rpow_neg hpos.le]

private abbrev PrincipalMulIdeal (F : Type*) [Field F] (𝔟 : Ideal (𝓞 F)) :=
  {I : (Ideal (𝓞 F))⁰ // 𝔟 ∣ (I : Ideal (𝓞 F)) ∧ Submodule.IsPrincipal (I : Ideal (𝓞 F))}

private def principalGen {𝔟 : Ideal (𝓞 K)} (I : PrincipalMulIdeal K 𝔟) : 𝓞 K :=
  @Submodule.IsPrincipal.generator _ _ _ _ _ (I.1 : Ideal (𝓞 K)) I.2.2

omit [NumberField K] in
private theorem principalGen_span {𝔟 : Ideal (𝓞 K)} (I : PrincipalMulIdeal K 𝔟) :
    Ideal.span {principalGen I} = (I.1 : Ideal (𝓞 K)) :=
  @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ (I.1 : Ideal (𝓞 K)) I.2.2

omit [NumberField K] in
private theorem principalGen_ne {𝔟 : Ideal (𝓞 K)} (I : PrincipalMulIdeal K 𝔟) :
    principalGen I ≠ 0 := by
  intro h0
  have hbot : (I.1 : Ideal (𝓞 K)) = ⊥ := by
    rw [← principalGen_span I, h0, Ideal.span_singleton_eq_bot]
  exact nonZeroDivisors.coe_ne_zero I.1 hbot

private theorem principalGen_mem {𝔟 : Ideal (𝓞 K)} (I : PrincipalMulIdeal K 𝔟) :
    principalGen I ∈ 𝔟 :=
  (Ideal.dvd_iff_le.mp I.2.1) (principalGen_span I ▸ Ideal.subset_span (Set.mem_singleton _))

private def classSummandIntegrand (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) (s : ℂ) (I : PrincipalMulIdeal K (𝔟 : Ideal (𝓞 K)))
    (y : realSpace K) : ℂ :=
  finiteCharExt ψ (principalGen I) *
    twistedArchGaussian ψ.conductor.infinitePart y (mixedEmbedding K (principalGen I : K)) *
    (archNorm y : ℂ) ^ (s / 2)

/-- Fundamental-domain tiling for `classSummandIntegrand` (both `lintegral` and Bochner `integral`),
together with its `L¹` norm bound. -/
private theorem mellin_classSummand_tile (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {s : ℂ} (hs0 : 0 < s.re)
    (I : PrincipalMulIdeal K (𝔟 : Ideal (𝓞 K))) :
    let D := unitFundamentalDomain K
    let μ_D : Measure (normOneSurface K × ℝ) :=
      ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)).prod multHaar
    let Φ : normOneSurface K × ℝ → realSpace K := fun p ↦ surfaceScale (p.1 : realSpace K) p.2
    let H := classSummandIntegrand ψ 𝔟 s I
    let S := ψ.conductor.infinitePart
    let C_Γ : ℝ := (Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
        Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
        Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K).re
    Integrable H (archHaar K) ∧
      (∫ y, ‖H y‖ ∂archHaar K ≤ C_Γ * (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) ∧
      (∑' g : UnitModTorsion K, ∫⁻ p, ‖H (Φ (g • p.1, p.2))‖ₑ ∂μ_D =
        ∫⁻ y, ‖H y‖ₑ ∂archHaar K) ∧
      (∑' g : UnitModTorsion K, ∫ p, H (Φ (g • p.1, p.2)) ∂μ_D =
        ∫ y, H y ∂archHaar K) := by
  dsimp only
  set S := ψ.conductor.infinitePart
  set D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  have hFD : IsFundamentalDomain (UnitModTorsion K) (Subtype.val ⁻¹' D) (surfaceHaar K) :=
    isFundamentalDomain_of_isUnitFundamentalDomain hD
  set μ_D : Measure (normOneSurface K × ℝ) :=
    ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)).prod multHaar
  let Φ : normOneSurface K × ℝ → realSpace K := fun p ↦ surfaceScale (p.1 : realSpace K) p.2
  have hΦ_meas : Measurable Φ :=
    continuous_surfaceScale.measurable.comp (measurable_subtype_coe.prodMap measurable_id)
  set H := classSummandIntegrand ψ 𝔟 s I
  have hH_meas : Measurable H := by
    have h1 : Measurable (fun y : realSpace K ↦
        twistedArchGaussian S y (mixedEmbedding K (principalGen I : K))) :=
      (continuous_twistedArchGaussian_left S _).measurable
    have h2 : Measurable (fun y : realSpace K ↦ (archNorm y : ℂ) ^ (s / 2)) :=
      (Complex.continuous_ofReal_cpow_const (by simpa using half_pos hs0)).measurable.comp
        continuous_archNorm.measurable
    exact (measurable_const.mul h1).mul h2
  have hne : mixedEmbedding.norm (mixedEmbedding K (principalGen I : K)) ≠ 0 := by
    rw [mixedEmbedding_norm_coe_eq_absNorm, principalGen_span I]
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.1).ne'
  have hH_int : Integrable H (archHaar K) := by
    have heq : H = fun y ↦ finiteCharExt ψ (principalGen I) *
        (twistedArchGaussian S y (mixedEmbedding K (principalGen I : K)) *
          (archNorm y : ℂ) ^ (s / 2)) :=
      funext fun y ↦ by simp only [S, H, classSummandIntegrand, mul_assoc]
    rw [heq]
    exact (integrable_twistedArchGaussian_mul_archNorm_cpow S hne hs0).const_mul
      (finiteCharExt ψ (principalGen I))
  set C_Γ : ℝ := (Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
      Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
      Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K).re
  have hH_norm_le : ∫ y, ‖H y‖ ∂archHaar K ≤
      C_Γ * (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s.re) := by
    have hbd : ∀ y, ‖H y‖ ≤
        ‖twistedArchGaussian S y (mixedEmbedding K (principalGen I : K)) *
          (archNorm y : ℂ) ^ (s / 2)‖ := fun y ↦ by
      simp only [H, classSummandIntegrand, mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_finiteCharExt_le_one ψ (principalGen I))
    calc ∫ y, ‖H y‖ ∂archHaar K
        ≤ ∫ y, ‖twistedArchGaussian S y (mixedEmbedding K (principalGen I : K)) *
            (archNorm y : ℂ) ^ (s / 2)‖ ∂archHaar K :=
          integral_mono hH_int.norm
            (integrable_twistedArchGaussian_mul_archNorm_cpow S hne hs0).norm hbd
      _ = (Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
            Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
            Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
            (mixedEmbedding.norm (mixedEmbedding K (principalGen I : K)) : ℂ) ^ (-(s.re : ℂ))).re :=
          integral_norm_twistedArchGaussian_mul_archNorm_cpow S hne hs0
      _ = C_Γ * (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s.re) := by
          rw [mixedEmbedding_norm_coe_eq_absNorm, principalGen_span I]
          have hpow : ((Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) : ℂ) ^ (-(s.re : ℂ)) =
              (((Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]
          rw [hpow]
          simp [C_Γ]
  have hlint_tile :
      ∑' g : UnitModTorsion K, ∫⁻ p, ‖H (Φ (g • p.1, p.2))‖ₑ ∂μ_D =
        ∫⁻ y, ‖H y‖ₑ ∂archHaar K := by
    have hmeas_H : Measurable (fun y ↦ ‖H y‖ₑ) := hH_meas.eNorm
    have hg_meas (g : UnitModTorsion K) :
        Measurable (fun p : normOneSurface K × ℝ ↦ ‖H (Φ (g • p.1, p.2))‖ₑ) :=
      hmeas_H.comp (hΦ_meas.comp ((measurable_const_smul g).prodMap measurable_id))
    have h1 (g : UnitModTorsion K) :
        ∫⁻ p, ‖H (Φ (g • p.1, p.2))‖ₑ ∂μ_D =
          ∫⁻ t, ∫⁻ x in Subtype.val ⁻¹' D, ‖H (Φ (g • x, t))‖ₑ ∂surfaceHaar K ∂multHaar :=
      lintegral_prod_symm _ (hg_meas g).aemeasurable
    have hslice (g : UnitModTorsion K) :
        AEMeasurable (fun t : ℝ ↦
          ∫⁻ x in Subtype.val ⁻¹' D, ‖H (Φ (g • x, t))‖ₑ ∂surfaceHaar K) multHaar :=
      (hg_meas g).lintegral_prod_left'.aemeasurable
    simp_rw [h1]
    rw [← lintegral_tsum hslice]
    have h2 (t : ℝ) :
        ∑' g : UnitModTorsion K,
            ∫⁻ x in Subtype.val ⁻¹' D, ‖H (Φ (g • x, t))‖ₑ ∂surfaceHaar K =
          ∫⁻ x, ‖H (Φ (x, t))‖ₑ ∂surfaceHaar K :=
      (hFD.lintegral_eq_tsum'' (fun x ↦ ‖H (Φ (x, t))‖ₑ)).symm
    simp_rw [h2]
    rw [← lintegral_prod_symm (fun p : normOneSurface K × ℝ ↦ ‖H (Φ p)‖ₑ)
      (hmeas_H.comp hΦ_meas).aemeasurable, archHaar_eq_map, lintegral_map hmeas_H hΦ_meas]
  have hint_tile :
      ∑' g : UnitModTorsion K, ∫ p, H (Φ (g • p.1, p.2)) ∂μ_D =
        ∫ y, H y ∂archHaar K := by
    have hHΦ_int : Integrable (fun p : normOneSurface K × ℝ ↦ H (Φ p))
        ((surfaceHaar K).prod multHaar) := by
      have h1 := hH_int
      rw [archHaar_eq_map] at h1
      exact h1.comp_measurable hΦ_meas
    have hH_fin : ∫⁻ y, ‖H y‖ₑ ∂archHaar K < ⊤ := hH_int.hasFiniteIntegral
    have hg_meas (g : UnitModTorsion K) :
        Measurable (fun p : normOneSurface K × ℝ ↦ H (Φ (g • p.1, p.2))) :=
      hH_meas.comp (hΦ_meas.comp ((measurable_const_smul g).prodMap measurable_id))
    have hg_int (g : UnitModTorsion K) :
        Integrable (fun p : normOneSurface K × ℝ ↦ H (Φ (g • p.1, p.2))) μ_D :=
      ⟨(hg_meas g).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_eNorm]
        exact (le_tsum (f := fun g' : UnitModTorsion K ↦
          ∫⁻ p, ‖H (Φ (g' • p.1, p.2))‖ₑ ∂μ_D) g).trans_lt (hlint_tile ▸ hH_fin)⟩
    have hprod_g (g : UnitModTorsion K) :
        ∫ p, H (Φ (g • p.1, p.2)) ∂μ_D =
          ∫ t, (∫ x in Subtype.val ⁻¹' D, H (Φ (g • x, t)) ∂surfaceHaar K) ∂multHaar :=
      integral_prod_symm _ (hg_int g)
    simp_rw [hprod_g]
    have hslice_meas (g : UnitModTorsion K) :
        AEStronglyMeasurable
          (fun t : ℝ ↦ ∫ x in Subtype.val ⁻¹' D, H (Φ (g • x, t)) ∂surfaceHaar K) multHaar :=
      ((hg_meas g).stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    have hslice_fin : ∑' g : UnitModTorsion K,
        ∫⁻ t, ‖∫ x in Subtype.val ⁻¹' D, H (Φ (g • x, t)) ∂surfaceHaar K‖ₑ ∂multHaar ≠ ⊤ := by
      refine ne_of_lt ((tsum_le_tsum (fun g ↦ ?_)).trans_lt (hlint_tile ▸ hH_fin))
      calc ∫⁻ t, ‖∫ x in Subtype.val ⁻¹' D, H (Φ (g • x, t)) ∂surfaceHaar K‖ₑ ∂multHaar
          ≤ ∫⁻ t, ∫⁻ x in Subtype.val ⁻¹' D, ‖H (Φ (g • x, t))‖ₑ ∂surfaceHaar K ∂multHaar :=
            lintegral_mono fun t ↦ eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ p, ‖H (Φ (g • p.1, p.2))‖ₑ ∂μ_D :=
            (lintegral_prod_symm _ (hg_meas g).eNorm.aemeasurable).symm
    rw [← integral_tsum hslice_meas hslice_fin]
    have hae_int : ∀ᵐ t ∂multHaar, Integrable (fun x : normOneSurface K ↦ H (Φ (x, t)))
        (surfaceHaar K) := hHΦ_int.prod_left_ae
    have hcongr : ∫ t, (∑' g : UnitModTorsion K,
          ∫ x in Subtype.val ⁻¹' D, H (Φ (g • x, t)) ∂surfaceHaar K) ∂multHaar =
        ∫ t, (∫ x, H (Φ (x, t)) ∂surfaceHaar K) ∂multHaar := by
      refine integral_congr_ae ?_
      filter_upwards [hae_int] with t ht
      exact (hFD.integral_eq_tsum'' (fun x ↦ H (Φ (x, t))) ht).symm
    rw [hcongr, ← integral_prod_symm _ hHΦ_int, archHaar_eq_map,
      integral_map hΦ_meas.aemeasurable hH_meas.aestronglyMeasurable]
  exact ⟨hH_int, hH_norm_le, hlint_tile, hint_tile⟩

/-- Unfolding the theta Mellin integral over the unit fundamental domain into a sum over principal
ideals divisible by `𝔟`. -/
private theorem mellin_classSummand_unfold (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {s : ℂ} (hs : 1 < s.re) :
    ∫ t, (t : ℂ) ^ (s / 2) *
      (∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
        (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) t) -
          twistedThetaConst ψ) ∂surfaceHaar K) ∂multHaar =
    (Units.torsionOrder K : ℂ) *
      ∑' I : PrincipalMulIdeal K (𝔟 : Ideal (𝓞 K)),
        ∫ y, classSummandIntegrand ψ 𝔟 s I y ∂archHaar K := by
  classical
  have : Countable (𝓞 K) := countable_ringOfIntegers K
  have : Countable (Ideal (𝓞 K))⁰ := countable_nonZeroIdeals K
  set S := ψ.conductor.infinitePart
  set D := unitFundamentalDomain K
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  set μ_D : Measure (normOneSurface K × ℝ) :=
    ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)).prod multHaar
  let Φ : normOneSurface K × ℝ → realSpace K := fun p ↦ surfaceScale (p.1 : realSpace K) p.2
  have hΦ_meas : Measurable Φ :=
    continuous_surfaceScale.measurable.comp (measurable_subtype_coe.prodMap measurable_id)
  let G : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0} → normOneSurface K × ℝ → ℂ := fun a p ↦
    finiteCharExt ψ (a.1 : 𝓞 K) *
      twistedArchGaussian S (Φ p) (mixedEmbedding K ((a.1 : 𝓞 K) : K)) *
      (p.2 : ℂ) ^ (s / 2)
  have hG_meas (a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0}) : AEStronglyMeasurable (G a) μ_D := by
    have h1 : Measurable (fun p : normOneSurface K × ℝ ↦
        twistedArchGaussian S (Φ p) (mixedEmbedding K ((a.1 : 𝓞 K) : K))) :=
      (continuous_twistedArchGaussian_left S _).measurable.comp hΦ_meas
    have h2 : Measurable (fun p : normOneSurface K × ℝ ↦ (p.2 : ℂ) ^ (s / 2)) :=
      (Complex.continuous_ofReal_cpow_const (by simpa using half_pos hs0)).measurable.comp
        measurable_snd
    exact ((measurable_const.mul h1).mul h2).aestronglyMeasurable
  let P := PrincipalMulIdeal K (𝔟 : Ideal (𝓞 K))
  let repU (g : UnitModTorsion K) : (𝓞 K)ˣ := (UnitModTorsion.mkUnit_surjective g).choose
  have hrepU (g : UnitModTorsion K) : UnitModTorsion.mkUnit (repU g) = g :=
    (UnitModTorsion.mkUnit_surjective g).choose_spec
  let eU : UnitModTorsion K × NumberField.Units.torsion K ≃ (𝓞 K)ˣ :=
    { toFun := fun p ↦ repU p.1 * (p.2 : (𝓞 K)ˣ)
      invFun := fun u ↦
        ⟨UnitModTorsion.mkUnit u,
          ⟨(repU (UnitModTorsion.mkUnit u))⁻¹ * u,
            (UnitModTorsion.mkUnit_eq_iff _ _).mp (hrepU _)⟩⟩
      left_inv := fun ⟨g, ⟨ζ, hζ⟩⟩ ↦ by
        have hmk : UnitModTorsion.mkUnit (repU g * ζ) = g := by
          rw [UnitModTorsion.mkUnit_mul, hrepU,
            (UnitModTorsion.mkUnit_eq_iff ζ 1).mpr (by simpa using hζ),
            UnitModTorsion.mkUnit_one, mul_one]
        apply Prod.ext hmk
        apply Subtype.ext
        change (repU (UnitModTorsion.mkUnit (repU g * ζ)))⁻¹ * (repU g * ζ) = ζ
        rw [hmk, inv_mul_cancel_left]
      right_inv := fun u ↦ mul_inv_cancel_left _ u }
  let eA : P × (UnitModTorsion K × NumberField.Units.torsion K) ≃
      {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0} :=
    { toFun := fun p ↦
        ⟨⟨(eU p.2 : 𝓞 K) * principalGen p.1, Ideal.mul_mem_left _ _ (principalGen_mem p.1)⟩,
          fun h ↦ mul_ne_zero (Units.ne_zero _) (principalGen_ne p.1) (congrArg Subtype.val h)⟩
      invFun := fun a ↦
        have ha0 : (a.1 : 𝓞 K) ≠ 0 := fun h ↦ a.2 (Subtype.ext h)
        let I : P :=
          ⟨⟨Ideal.span {(a.1 : 𝓞 K)},
              mem_nonZeroDivisors_of_ne_zero (Ideal.span_singleton_eq_bot.not.mpr ha0)⟩,
            ⟨Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr a.1.2)),
              ⟨(a.1 : 𝓞 K), rfl⟩⟩⟩
        have hass : Associated (principalGen I) (a.1 : 𝓞 K) :=
          Ideal.span_singleton_eq_span_singleton.mp (principalGen_span I)
        ⟨I, eU.symm hass.choose⟩
      left_inv := fun ⟨I, q⟩ ↦ by
        dsimp only
        have h1 : ∀ (J : P) (_ : (J.1 : Ideal (𝓞 K)) = (I.1 : Ideal (𝓞 K))) (u : (𝓞 K)ˣ),
            principalGen J * (u : 𝓞 K) = (eU q : 𝓞 K) * principalGen I →
              (J, eU.symm u) = (I, q) := by
          intro J hJI u hu
          have hJI' : J = I := Subtype.ext (Subtype.ext hJI)
          subst hJI'
          have hu' : u = eU q := Units.ext (mul_right_cancel₀ (principalGen_ne J) (by
            simpa [mul_comm] using hu))
          simp [hu']
        refine h1 _ ?_ _
          (Ideal.span_singleton_eq_span_singleton.mp (principalGen_span _)).choose_spec
        change Ideal.span {((eU q : 𝓞 K) * principalGen I)} = (I.1 : Ideal (𝓞 K))
        rw [mul_comm, Ideal.span_singleton_mul_right_unit (eU q).isUnit, principalGen_span I]
      right_inv := fun a ↦ by
        apply Subtype.ext
        apply Subtype.ext
        change ((eU (eU.symm _)) : 𝓞 K) * principalGen _ = (a.1 : 𝓞 K)
        rw [Equiv.apply_symm_apply, mul_comm]
        exact (Ideal.span_singleton_eq_span_singleton.mp (principalGen_span _)).choose_spec }
  have hH_eq (I : P) (g : UnitModTorsion K) (ζ : NumberField.Units.torsion K) :
      ∀ᵐ p ∂μ_D, G (eA (I, (g, ζ))) p = classSummandIntegrand ψ 𝔟 s I (Φ (g • p.1, p.2)) := by
    have hpos : ∀ᵐ p : normOneSurface K × ℝ ∂μ_D, 0 < p.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
        (Filter.Eventually.of_forall fun _ ↦ ae_multHaar_pos)
    filter_upwards [hpos] with p hp
    set u : (𝓞 K)ˣ := eU (g, ζ)
    have hgu : UnitModTorsion.mkUnit u = g := by
      simp only [u, eU, Equiv.coe_fn_mk, UnitModTorsion.mkUnit_mul, hrepU,
        (UnitModTorsion.mkUnit_eq_iff (ζ : (𝓞 K)ˣ) 1).mpr (by simp [ζ.2]),
        UnitModTorsion.mkUnit_one, mul_one]
    have hsmul : Φ (g • p.1, p.2) = placeSq ((u : 𝓞 K) : K) * Φ p := by
      simp only [Φ]
      rw [← hgu, show ((UnitModTorsion.mkUnit u • p.1 : normOneSurface K) : realSpace K) =
        unitScale u (p.1 : realSpace K) from UnitModTorsion.mkUnit_smul u p.1,
        surfaceScale_unitScale]
      ext w
      simp [unitScale_apply, placeSq_apply, Pi.mul_apply]
    simp only [G, eA, Equiv.coe_fn_mk, classSummandIntegrand]
    change finiteCharExt ψ ((u : 𝓞 K) * principalGen I) *
        twistedArchGaussian S (Φ p) (mixedEmbedding K (((u : 𝓞 K) * principalGen I : 𝓞 K) : K)) *
        (p.2 : ℂ) ^ (s / 2) = _
    rw [finiteCharExt_mul,
      show (((u : 𝓞 K) * principalGen I : 𝓞 K) : K) = ((u : 𝓞 K) : K) * (principalGen I : K)
        from rfl,
      map_mul, twistedArchGaussian_mul_mixedEmbedding, ← hsmul]
    have hu1 : finiteCharExt ψ (u : 𝓞 K) * (archSign S ((u : 𝓞 K) : K) : ℂ) = 1 :=
      finiteCharExt_mul_archSign_unit ψ u
    rw [show archNorm (Φ (g • p.1, p.2)) = p.2 from
      archNorm_surfaceScale_of_mem_normOneSurface (g • p.1).2 hp.le]
    calc finiteCharExt ψ (u : 𝓞 K) * finiteCharExt ψ (principalGen I) *
          ((archSign S ((u : 𝓞 K) : K) : ℂ) *
            twistedArchGaussian S (Φ (g • p.1, p.2)) (mixedEmbedding K (principalGen I : K))) *
          (p.2 : ℂ) ^ (s / 2)
        = (finiteCharExt ψ (u : 𝓞 K) * (archSign S ((u : 𝓞 K) : K) : ℂ)) *
            finiteCharExt ψ (principalGen I) *
            twistedArchGaussian S (Φ (g • p.1, p.2)) (mixedEmbedding K (principalGen I : K)) *
            (p.2 : ℂ) ^ (s / 2) := by ring
      _ = _ := by rw [hu1, one_mul]
  have htile (I : P) := mellin_classSummand_tile ψ 𝔟 hs0 I
  set C_Γ : ℝ := (Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
      Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
      Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K).re
  have htsum_lint_ne_top : ∑' a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0},
      ∫⁻ p, ‖G a p‖ₑ ∂μ_D ≠ ⊤ := by
    rw [← eA.tsum_eq, tsum_prod']
    have hinner (I : P) :
        ∑' q : UnitModTorsion K × NumberField.Units.torsion K,
          ∫⁻ p, ‖G (eA (I, q)) p‖ₑ ∂μ_D =
        (Units.torsionOrder K : ℝ≥0∞) *
          ∫⁻ y, ‖classSummandIntegrand ψ 𝔟 s I y‖ₑ ∂archHaar K := by
      rw [tsum_prod', tsum_comm]
      have hterm (ζ : NumberField.Units.torsion K) :
          ∑' g : UnitModTorsion K, ∫⁻ p, ‖G (eA (I, (g, ζ))) p‖ₑ ∂μ_D =
            ∫⁻ y, ‖classSummandIntegrand ψ 𝔟 s I y‖ₑ ∂archHaar K := by
        rw [← (htile I).2.2.1]
        refine tsum_congr fun g ↦ lintegral_congr_ae ?_
        filter_upwards [hH_eq I g ζ] with p hp
        rw [hp]
      simp_rw [hterm]
      let eT := Finite.equivFin (NumberField.Units.torsion K)
      rw [← eT.symm.tsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Units.torsionOrder]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
    have hsum_I : Summable (fun I : P ↦
        C_Γ * (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) :=
      ((summable_absNorm_rpow_of_one_lt (K := K) hs).subtype _).mul_left C_Γ
    have hle_I (I : P) : ∫⁻ y, ‖classSummandIntegrand ψ 𝔟 s I y‖ₑ ∂archHaar K ≤
        ENNReal.ofReal (C_Γ * (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (htile I).1]
      exact ENNReal.ofReal_le_ofReal (htile I).2.1
    have hCΓ_nn : 0 ≤ C_Γ := by
      refine le_of_not_gt fun hneg ↦ ?_
      have hbot : (𝔟 : Ideal (𝓞 K)) ≠ ⊥ :=
        (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).1
      obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let I0 : P := ⟨⟨Ideal.span {a}, mem_nonZeroDivisors_of_ne_zero
        (Ideal.span_singleton_eq_bot.not.mpr ha0)⟩,
        ⟨Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)),
          ⟨a, rfl⟩⟩⟩
      have hposN : (0 : ℝ) < (Ideal.absNorm (I0.1 : Ideal (𝓞 K)) : ℝ) ^ (-s.re) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I0.1)) _
      have h0 := (integral_nonneg fun y ↦ norm_nonneg (classSummandIntegrand ψ 𝔟 s I0 y)).trans
        (htile I0).2.1
      linarith [mul_neg_of_neg_of_pos hneg hposN]
    refine ne_of_lt ((tsum_le_tsum hle_I).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun I ↦ mul_nonneg hCΓ_nn
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsum_I]
    exact ENNReal.ofReal_lt_top
  have hpos_prod : ∀ᵐ p : normOneSurface K × ℝ ∂μ_D, 0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).mpr
      (Filter.Eventually.of_forall fun _ ↦ ae_multHaar_pos)
  have hsum_eq_ae : ∀ᵐ p : normOneSurface K × ℝ ∂μ_D,
      (∑' a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0}, G a p) =
        (twistedTheta ψ 𝔟 (Φ p) - twistedThetaConst ψ) * (p.2 : ℂ) ^ (s / 2) := by
    filter_upwards [hpos_prod] with p hp
    have hy : ∀ w, 0 < Φ p w := surfaceScale_pos (mem_normOneSurface.mp p.1.2).1 hp
    rw [twistedTheta_sub_const_eq_tsum_ne_zero ψ 𝔟 hy, ← tsum_mul_right]
  have hint_sum : Integrable (fun p ↦ ∑' a, G a p) μ_D := by
    have hcont : ContinuousOn (fun p : normOneSurface K × ℝ ↦
        (twistedTheta ψ 𝔟 (Φ p) - twistedThetaConst ψ) * (p.2 : ℂ) ^ (s / 2))
        (Set.univ ×ˢ Set.Ioi 0) := fun p hp ↦ by
      have hp2 : 0 < p.2 := hp.2
      have h1 : ContinuousAt (fun q : normOneSurface K × ℝ ↦ twistedTheta ψ 𝔟 (Φ q)) p :=
        (continuousAt_twistedTheta ψ 𝔟
          (surfaceScale_pos (mem_normOneSurface.mp p.1.2).1 hp2)).comp (f := Φ)
          (continuous_surfaceScale.comp (continuous_subtype_val.prodMap continuous_id)).continuousAt
      have h2 : ContinuousAt (fun q : normOneSurface K × ℝ ↦ (q.2 : ℂ) ^ (s / 2)) p :=
        ((Complex.continuous_ofReal_cpow_const (by simpa using half_pos hs0)).comp
          continuous_snd).continuousAt
      exact ((h1.sub continuousAt_const).mul h2).continuousWithinAt
    have hmeas_rhs : AEStronglyMeasurable (fun p : normOneSurface K × ℝ ↦
        (twistedTheta ψ 𝔟 (Φ p) - twistedThetaConst ψ) * (p.2 : ℂ) ^ (s / 2)) μ_D := by
      have hmem : ∀ᵐ p ∂μ_D, p ∈ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
        filter_upwards [hpos_prod] with p hp using ⟨trivial, hp⟩
      rw [← Measure.restrict_eq_self_of_ae_mem hmem]
      exact hcont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
    refine ⟨hmeas_rhs.congr (hsum_eq_ae.mono fun _ h ↦ h.symm), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt ?_ htsum_lint_ne_top.lt_top
    calc ∫⁻ p, ‖∑' a, G a p‖ₑ ∂μ_D
        ≤ ∫⁻ p, ∑' a, ‖G a p‖ₑ ∂μ_D :=
          lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' a, ∫⁻ p, ‖G a p‖ₑ ∂μ_D :=
          lintegral_tsum fun a ↦ (hG_meas a).eNorm
  have hfubini :
      ∫ t, (t : ℂ) ^ (s / 2) *
        (∫ x in Subtype.val ⁻¹' D,
          (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) t) -
            twistedThetaConst ψ) ∂surfaceHaar K) ∂multHaar =
      ∑' a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0}, ∫ p, G a p ∂μ_D := by
    rw [← integral_tsum hG_meas htsum_lint_ne_top, integral_prod_symm _ hint_sum]
    refine integral_congr_ae ?_
    filter_upwards [ae_multHaar_pos] with t ht
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hy : ∀ w, 0 < surfaceScale (x : realSpace K) t w :=
      surfaceScale_pos (mem_normOneSurface.mp x.2).1 ht
    change (t : ℂ) ^ (s / 2) * (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) t) -
      twistedThetaConst ψ) = ∑' a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0}, G a (x, t)
    rw [twistedTheta_sub_const_eq_tsum_ne_zero ψ 𝔟 hy, ← tsum_mul_left]
    refine tsum_congr fun a ↦ ?_
    simp only [G, Φ]
    ring
  rw [hfubini]
  have hsum_G_norm : Summable (fun a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0} ↦
      ‖∫ p, G a p ∂μ_D‖) := by
    have hle (a : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0}) :
        ‖∫ p, G a p ∂μ_D‖ ≤ (∫⁻ p, ‖G a p‖ₑ ∂μ_D).toReal := by
      have ha_fin : ∫⁻ p, ‖G a p‖ₑ ∂μ_D ≠ ⊤ :=
        ne_top_of_le_ne_top htsum_lint_ne_top
          (le_tsum (f := fun b : {a : (𝔟 : Ideal (𝓞 K)) // a ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ ∂μ_D) a)
      have ha_int : Integrable (G a) μ_D :=
        ⟨hG_meas a, by rw [hasFiniteIntegral_iff_eNorm]; exact ha_fin.lt_top⟩
      rw [← ofReal_integral_norm_eq_lintegral_eNorm ha_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact norm_integral_le_integral_norm _
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
      (ENNReal.summable_toReal htsum_lint_ne_top)
  let fA : P × (UnitModTorsion K × NumberField.Units.torsion K) → ℂ :=
    fun p ↦ ∫ q, G (eA p) q ∂μ_D
  have hsum_eA : Summable fA := (eA.summable_iff.mpr hsum_G_norm).of_norm
  rw [← eA.tsum_eq, Summable.tsum_prod' hsum_eA fun I ↦ hsum_eA.comp_injective
    (fun _ _ h ↦ Prod.ext_iff.mp h |>.2)]
  rw [← tsum_mul_left]
  refine tsum_congr fun I ↦ ?_
  let fQ : UnitModTorsion K × NumberField.Units.torsion K → ℂ := fun q ↦ fA (I, q)
  have hsum_q : Summable fQ := hsum_eA.comp_injective (fun _ _ h ↦ Prod.ext_iff.mp h |>.2)
  have hsum_g (g : UnitModTorsion K) : Summable (fun ζ ↦ fQ (g, ζ)) :=
    hsum_q.comp_injective (fun _ _ h ↦ Prod.ext_iff.mp h |>.2)
  have hsum_ζ (ζ : NumberField.Units.torsion K) : Summable (fun g ↦ fQ (g, ζ)) :=
    hsum_q.comp_injective (fun _ _ h ↦ Prod.ext_iff.mp h |>.1)
  change ∑' q, fQ q = _
  rw [Summable.tsum_prod' hsum_q hsum_g,
    ← Summable.tsum_comm' (f := fun g ζ ↦ fQ (g, ζ)) hsum_q hsum_g hsum_ζ]
  have hζ_term (ζ : NumberField.Units.torsion K) :
      ∑' g : UnitModTorsion K, fQ (g, ζ) =
        ∫ y, classSummandIntegrand ψ 𝔟 s I y ∂archHaar K := by
    rw [← (htile I).2.2.2]
    refine tsum_congr fun g ↦ integral_congr_ae (hH_eq I g ζ)
  simp_rw [hζ_term]
  let eT := Finite.equivFin (NumberField.Units.torsion K)
  rw [← eT.symm.tsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Units.torsionOrder]

/-- The Mellin integral of one ideal-class summand `κ` on `Re s > 1`. -/
private theorem mellin_classSummand_eq (ψ : PrimitiveRayClassCharacter K)
    (𝔟 : integralIdealsPrimeTo ψ.conductor) {s : ℂ} (hs : 1 < s.re) :
    (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
      (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
      ∫ u, (u : ℂ) ^ (s / 2) *
        (∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
          (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / classScale ψ 𝔟 ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K) ∂multHaar =
      (analyticConductor ψ : ℂ) ^ (s / 2) * heckeGammaFactor ψ s *
        ∑' 𝔞 : {𝔞 : (Ideal (𝓞 K))⁰ //
            Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))},
          ψ.character.toMultiplicativeIdealWeight (𝔞.1 : Ideal (𝓞 K)) *
            (Ideal.absNorm (𝔞.1 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
  set S := ψ.conductor.infinitePart
  set D := unitFundamentalDomain K
  set V := classScale ψ 𝔟
  have hV : 0 < V := classScale_pos ψ 𝔟
  have hV2 : 0 < V ^ 2 := sq_pos_of_pos hV
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  let P := PrincipalMulIdeal K (𝔟 : Ideal (𝓞 K))
  -- Step 1: Change radial variable `u = V^2 * t` in `multHaar`.
  have hrad_sub :
      ∫ u, (u : ℂ) ^ (s / 2) *
        (∫ x in Subtype.val ⁻¹' D,
          (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K) ∂multHaar =
      (V : ℂ) ^ s *
        ∫ t, (t : ℂ) ^ (s / 2) *
          (∫ x in Subtype.val ⁻¹' D,
            (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) t) -
              twistedThetaConst ψ) ∂surfaceHaar K) ∂multHaar := by
    conv_lhs => rw [← map_multHaar_mul_left hV2]
    rw [integral_map (measurable_const_mul (V ^ 2)).aemeasurable]
    · rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_multHaar_pos] with t ht
      have hVs : ((V ^ 2 : ℝ) : ℂ) ^ (s / 2) = (V : ℂ) ^ s := by
        rw [Complex.ofReal_pow, ← Complex.cpow_natCast, ← Complex.cpow_mul]
        · congr 1; push_cast; ring
        · simp [Complex.log_im, Complex.arg_ofReal_of_nonneg hV.le, Real.pi_pos]
        · simp [Complex.log_im, Complex.arg_ofReal_of_nonneg hV.le, Real.pi_pos.le]
      have hpow : ((V ^ 2 * t : ℝ) : ℂ) ^ (s / 2) = (V : ℂ) ^ s * (t : ℂ) ^ (s / 2) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hV2.le ht.le, hVs]
      rw [hpow, mul_div_cancel_left₀ t hV2.ne', mul_assoc]
    · rw [map_multHaar_mul_left hV2]
      have h1 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (s / 2)) (Set.Ioi 0) := fun u hu ↦
        (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by exact_mod_cast hu))).continuousWithinAt
      have hcont := h1.mul (continuousOn_surface_twistedTheta_sub ψ 𝔟)
      rw [← Measure.restrict_eq_self_of_ae_mem (s := Set.Ioi (0 : ℝ)) ae_multHaar_pos]
      exact hcont.aestronglyMeasurable measurableSet_Ioi
  -- Step 2: Evaluate `∫ y, classSummandIntegrand ψ 𝔟 s I y ∂archHaar K`.
  have hH_val (I : P) :
      ∫ y, classSummandIntegrand ψ 𝔟 s I y ∂archHaar K =
        (Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
          Gammaℝ (2 * s) ^ nrComplexPlaces K) *
        (finiteCharExt ψ (principalGen I) * (archSign S (principalGen I : K) : ℂ) *
          (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
    have hne : mixedEmbedding.norm (mixedEmbedding K (principalGen I : K)) ≠ 0 := by
      rw [mixedEmbedding_norm_coe_eq_absNorm, principalGen_span I]
      exact Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I.1).ne'
    have h1 : ∫ y, classSummandIntegrand ψ 𝔟 s I y ∂archHaar K =
        finiteCharExt ψ (principalGen I) *
          ∫ y, twistedArchGaussian S y (mixedEmbedding K (principalGen I : K)) *
            (archNorm y : ℂ) ^ (s / 2) ∂archHaar K := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [S, classSummandIntegrand, mul_assoc]
    rw [h1, integral_twistedArchGaussian_mul_archNorm_cpow S hne hs0,
      prod_sign_mixedEmbedding_eq_archSign, mixedEmbedding_norm_coe_eq_absNorm,
      principalGen_span I, Complex.ofReal_natCast]
    ring
  -- Factor `V^s = N(𝔟)^s * 2^(-r₂ * s) * D_ψ^(s/2)`:
  have hVs : (V : ℂ) ^ s =
      (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ s * ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
        (analyticConductor ψ : ℂ) ^ (s / 2) := by
    have h𝔟_nn : (0 : ℝ) ≤ Ideal.absNorm (𝔟 : Ideal (𝓞 K)) := Nat.cast_nonneg _
    have h2_nn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ nrComplexPlaces K := by positivity
    have hD_nn : (0 : ℝ) ≤ (analyticConductor ψ : ℝ) := Nat.cast_nonneg _
    have hD_eq : (Ideal.absNorm ψ.conductor.finitePart : ℝ) * |(NumberField.discr K : ℝ)| =
        (analyticConductor ψ : ℝ) := by
      rw [analyticConductor_def, Nat.cast_mul]
      congr 1
      exact ((Int.cast_abs (R := ℝ)).symm.trans
        (congrArg (Int.cast : ℤ → ℝ) (Int.abs_eq_natAbs _))).trans (Int.cast_natCast _)
    rw [show V = (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K *
        √(analyticConductor ψ : ℝ) by simp only [V, classScale_def, hD_eq]]
    rw [Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (mul_nonneg h𝔟_nn h2_nn) (Real.sqrt_nonneg _),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h𝔟_nn h2_nn, Complex.ofReal_natCast]
    have h2pow : ∀ n : ℕ, (((2⁻¹ : ℝ) ^ n : ℝ) : ℂ) ^ s = ((2 : ℂ) ^ (-s)) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2⁻¹), ih]
        congr 1
        rw [Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.inv_cpow_eq_ite]
        simp [Complex.cpow_neg, Real.pi_ne_zero.symm]
    have hsqrt : ((√(analyticConductor ψ : ℝ) : ℝ) : ℂ) ^ s =
        (analyticConductor ψ : ℂ) ^ (s / 2) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hD_nn, Complex.ofReal_natCast,
        ← Complex.cpow_mul]
      · congr 1; push_cast; ring
      · simp [Complex.log_im, Real.pi_pos]
      · simp [Complex.log_im, Real.pi_pos.le]
    rw [h2pow, hsqrt]
  -- Combine `(2 : ℂ)^r₂ * (2^(-s))^r₂ * Gammaℝ(2s)^r₂ = Gammaℂ(s)^r₂`:
  have hGamma_match : (2 : ℂ) ^ nrComplexPlaces K * ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
      (Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
        Gammaℝ (2 * s) ^ nrComplexPlaces K) =
      heckeGammaFactor ψ s := by
    have h2s : (2 : ℂ) * (2 : ℂ) ^ (-s) * Gammaℝ (2 * s) = Gammaℂ s := by
      rw [← two_cpow_one_sub_mul_Gammaℝ_two_mul s]
      congr 1
      rw [Complex.cpow_sub _ _ (two_ne_zero), Complex.cpow_one, Complex.cpow_neg, div_eq_mul_inv]
    rw [heckeGammaFactor_def]
    calc (2 : ℂ) ^ nrComplexPlaces K * ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
          (Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
            Gammaℝ (2 * s) ^ nrComplexPlaces K)
        = Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
            (((2 : ℂ) * (2 : ℂ) ^ (-s) * Gammaℝ (2 * s)) ^ nrComplexPlaces K) := by
          rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [h2s]
  -- Bijection `eI : {𝔞 // IsPrincipal (𝔟 * 𝔞)} ≃ P`:
  let 𝔟₀ : (Ideal (𝓞 K))⁰ := ⟨(𝔟 : Ideal (𝓞 K)), mem_nonZeroDivisors_of_ne_zero
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔟.2)).1⟩
  let eI : {𝔞 : (Ideal (𝓞 K))⁰ //
        Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))} ≃ P :=
    { toFun := fun 𝔞 ↦ ⟨𝔟₀ * 𝔞.1, ⟨dvd_mul_right _ _, 𝔞.2⟩⟩
      invFun := fun I ↦
        ⟨⟨I.2.1.choose, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
          nonZeroDivisors.coe_ne_zero I.1 (by rw [I.2.1.choose_spec, h0, mul_zero])⟩,
          by simpa only [← I.2.1.choose_spec] using I.2.2⟩
      left_inv := fun 𝔞 ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hspec := (dvd_mul_right (𝔟 : Ideal (𝓞 K)) (𝔞.1 : Ideal (𝓞 K))).choose_spec
        exact mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero 𝔟₀) (by
          change (𝔟 : Ideal (𝓞 K)) * _ = (𝔟 : Ideal (𝓞 K)) * (𝔞.1 : Ideal (𝓞 K))
          exact hspec.symm)
      right_inv := fun I ↦ by
        apply Subtype.ext; apply Subtype.ext
        change (𝔟 : Ideal (𝓞 K)) * _ = (I.1 : Ideal (𝓞 K))
        exact I.2.1.choose_spec.symm }
  have hw0 : (Units.torsionOrder K : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)
  have h𝔟N0 : (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors 𝔟₀).ne'
  rw [hrad_sub, mellin_classSummand_unfold ψ 𝔟 hs]
  simp_rw [hH_val, tsum_mul_left, hVs]
  rw [← eI.tsum_eq]
  have hterm_eI (𝔞 : {𝔞 : (Ideal (𝓞 K))⁰ //
      Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))}) :
      (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ s *
        (finiteCharExt ψ (principalGen (eI 𝔞)) * (archSign S (principalGen (eI 𝔞) : K) : ℂ) *
          (Ideal.absNorm ((eI 𝔞).1 : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      ψ.character.toMultiplicativeIdealWeight (𝔞.1 : Ideal (𝓞 K)) *
        (Ideal.absNorm (𝔞.1 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    have hspan : Ideal.span {principalGen (eI 𝔞)} = (𝔟 : Ideal (𝓞 K)) * (𝔞.1 : Ideal (𝓞 K)) :=
      principalGen_span (eI 𝔞)
    have hwt := toMultiplicativeIdealWeight_of_span_eq_mul ψ 𝔟 (principalGen_ne (eI 𝔞)) hspan
    have hnorm : (Ideal.absNorm ((eI 𝔞).1 : Ideal (𝓞 K)) : ℂ) ^ (-s) =
        (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) *
          (Ideal.absNorm (𝔞.1 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
      change (Ideal.absNorm ((𝔟 : Ideal (𝓞 K)) * (𝔞.1 : Ideal (𝓞 K))) : ℂ) ^ (-s) = _
      rw [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    have hcancel : (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ s *
        (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
      rw [← Complex.cpow_add _ _ h𝔟N0, add_neg_cancel, Complex.cpow_zero]
    rw [hwt, hnorm]
    calc (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ s *
          (finiteCharExt ψ (principalGen (eI 𝔞)) * (archSign S (principalGen (eI 𝔞) : K) : ℂ) *
            ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) *
              (Ideal.absNorm (𝔞.1 : Ideal (𝓞 K)) : ℂ) ^ (-s)))
        = ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ s *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          ((ψ.character.onIdeals 𝔟 : ℂ)⁻¹ * finiteCharExt ψ (principalGen (eI 𝔞)) *
            (archSign S (principalGen (eI 𝔞) : K) : ℂ)) *
          (Ideal.absNorm (𝔞.1 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by ring
      _ = _ := by rw [hcancel, one_mul]
  calc (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
        (ψ.character.onIdeals 𝔟 : ℂ)⁻¹ *
        ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ s * ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
          (analyticConductor ψ : ℂ) ^ (s / 2) *
          ((Units.torsionOrder K : ℂ) *
            ((Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
              Gammaℝ (2 * s) ^ nrComplexPlaces K) *
              ∑' 𝔞 : {𝔞 : (Ideal (𝓞 K))⁰ //
                Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))},
                finiteCharExt ψ (principalGen (eI 𝔞)) *
                  (archSign S (principalGen (eI 𝔞) : K) : ℂ) *
                  (Ideal.absNorm ((eI 𝔞).1 : Ideal (𝓞 K)) : ℂ) ^ (-s))))
      = (analyticConductor ψ : ℂ) ^ (s / 2) *
          ((2 : ℂ) ^ nrComplexPlaces K * ((2 : ℂ) ^ (-s)) ^ nrComplexPlaces K *
            (Gammaℝ s ^ (nrRealPlaces K - S.card) * Gammaℝ (s + 1) ^ S.card *
              Gammaℝ (2 * s) ^ nrComplexPlaces K)) *
          ((ψ.character.onIdeals 𝔟 : ℂ)⁻¹ * (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ s *
            ∑' 𝔞 : {𝔞 : (Ideal (𝓞 K))⁰ //
              Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))},
              finiteCharExt ψ (principalGen (eI 𝔞)) *
                (archSign S (principalGen (eI 𝔞) : K) : ℂ) *
                (Ideal.absNorm ((eI 𝔞).1 : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
        field_simp [hw0]
    _ = (analyticConductor ψ : ℂ) ^ (s / 2) * heckeGammaFactor ψ s *
          ∑' 𝔞 : {𝔞 : (Ideal (𝓞 K))⁰ //
            Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))},
            ψ.character.toMultiplicativeIdealWeight (𝔞.1 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔞.1 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
        rw [hGamma_match, ← tsum_mul_left]
        congr 1
        exact tsum_congr hterm_eI

/-- **Exact Mellin identity for `completedHeckeL` on `Re s > 1`**:
`Λ(s, ψ) = D_ψ^(s/2) * γ_ψ(s) * L(s, ψ)`. -/
theorem completedHeckeL_eq_of_one_lt_re (ψ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 1 < s.re) :
    completedHeckeL ψ s =
      (analyticConductor ψ : ℂ) ^ (s / 2) * heckeGammaFactor ψ s * heckeLSeries ψ s := by
  classical
  cases nonempty_fintype (ClassGroup (𝓞 K))
  have hs2 : (heckeFEPair ψ).k < (s / 2).re := by
    simp only [heckeFEPair_k, div_ofNat_re]
    linarith
  have hm := ((heckeFEPair ψ).hasMellin hs2).2
  rw [completedHeckeL_def, ← hm, ← integral_multHaar_cpow_smul]
  have heq_int :
      ∫ u, (u : ℂ) ^ (s / 2) • ((heckeFEPair ψ).f u - (heckeFEPair ψ).f₀) ∂multHaar =
      ∫ u, ∑ κ : ClassGroup (𝓞 K),
        (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
          ((u : ℂ) ^ (s / 2) *
            ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
              (twistedTheta ψ (repIdeal ψ κ)
                (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
                twistedThetaConst ψ) ∂surfaceHaar K) ∂multHaar := by
    refine integral_congr_ae ?_
    filter_upwards [ae_multHaar_pos] with u hu
    simp only [heckeFEPair_f, heckeFEPair_f₀, smul_eq_mul, heckeKernel_sub_const_eq_sum ψ hu,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ by ring
  -- Each `κ`-term is `O(u^(-1/2))` at `0⁺` (by `classKernel_inv`) and rapidly decaying at `∞`.
  have hint_κ (κ : ClassGroup (𝓞 K)) :
      Integrable (fun u : ℝ ↦
        (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
          ((u : ℂ) ^ (s / 2) *
            ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
              (twistedTheta ψ (repIdeal ψ κ)
                (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
                twistedThetaConst ψ) ∂surfaceHaar K)) multHaar := by
    refine Integrable.const_mul ?_ _
    -- Use `integrable_multHaar_cpow_smul_iff`: Mellin convergent at `s / 2`!
    rw [show (fun u : ℝ ↦ (u : ℂ) ^ (s / 2) *
        ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
          (twistedTheta ψ (repIdeal ψ κ)
            (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K) =
      fun u : ℝ ↦ (u : ℂ) ^ (s / 2) •
        ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
          (twistedTheta ψ (repIdeal ψ κ)
            (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K from rfl]
    rw [integrable_multHaar_cpow_smul_iff]
    set 𝔟 := repIdeal ψ κ
    set V := classScale ψ 𝔟
    have hV : 0 < V := classScale_pos ψ 𝔟
    have hcont := continuousOn_surface_twistedTheta_sub ψ 𝔟
    -- Decay at `∞`: `O(u^r)` for any `r`, pick `r = -(s.re / 2 + 1)`
    have htop : (fun u : ℝ ↦
        ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
          (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K) =O[atTop]
        fun u : ℝ ↦ u ^ (-(s.re / 2 + 1)) := by
      have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
      obtain ⟨c₀, hc₀, C₀, hC₀, hdec⟩ := exists_norm_latticeTheta_surfaceScale_sub_one_le
        (idealLattice K (fractionalIdealOfPrimeTo 𝔟)) hD.isBounded hD.subset
      set α : ℝ := ((2 : ℝ) ^ Module.finrank ℚ K * V ^ 2)⁻¹
      have hα : 0 < α := by positivity
      have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) :=
        Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
      set c₁ : ℝ := c₀ * α ^ (Module.finrank ℚ K : ℝ)⁻¹
      have hc₁ : 0 < c₁ := by positivity
      apply TauCeti.isBigO_rpow_of_isBigO_exp_neg hc₁ (inv_pos.mpr hn_pos)
      apply Asymptotics.IsBigO.of_bound
        ((surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal * C₀)
      filter_upwards [(tendsto_id.const_mul_atTop hα).eventually hdec,
        eventually_gt_atTop (0 : ℝ)] with u hu_dec hu
      have hhalf_eq (x : realSpace K) :
          (1 / 2 : ℝ) • surfaceScale x (u / V ^ 2) = surfaceScale x (α * u) := by
        ext w
        simp only [Pi.smul_apply, smul_eq_mul, surfaceScale_apply, one_div]
        have h2pow : ((2 : ℝ) ^ Module.finrank ℚ K)⁻¹ ^ (Module.finrank ℚ K : ℝ)⁻¹ = 2⁻¹ := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
        have hα_rpow : (α * u) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
            2⁻¹ * (u / V ^ 2) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [show α * u = ((2 : ℝ) ^ Module.finrank ℚ K)⁻¹ * (u / V ^ 2) by
              simp only [α]; field_simp [hV.ne'],
            Real.mul_rpow (by positivity) (by positivity), h2pow]
        rw [hα_rpow]; ring
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (norm_setIntegral_le_of_norm_le_const (surfaceHaar_preimage_lt_top hD.isBounded)
        (C := C₀ * Real.exp (-c₁ * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) fun x hx ↦ ?_).trans_eq
        (by rw [Measure.real_def]; ring)
      calc ‖twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) -
              twistedThetaConst ψ‖
          ≤ ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
              ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) (u / V ^ 2)) - 1‖ :=
            norm_twistedTheta_sub_const_le ψ 𝔟
              (surfaceScale_pos (mem_normOneSurface.mp x.2).1 (by positivity))
        _ = ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
              (surfaceScale (x : realSpace K) (α * u)) - 1‖ := by rw [hhalf_eq]
        _ ≤ C₀ * Real.exp (-c₀ * (α * u) ^ (Module.finrank ℚ K : ℝ)⁻¹) := hu_dec x.1 hx
        _ = C₀ * Real.exp (-c₁ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
            rw [Real.mul_rpow hα.le hu.le]; congr 2; simp only [c₁]; ring
    -- Growth at `0⁺`: `O(u^(-1/2))` from `classKernel_inv`!
    have hzero : (fun u : ℝ ↦
        ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
          (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K) =O[𝓝[>] 0]
        fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)) := by
      obtain ⟨𝔠, δ, hT⟩ := exists_isComplementaryTriple ψ.conductor 𝔟
      have hD := isUnitFundamentalDomain_unitFundamentalDomain (K := K)
      have hfm : IsFiniteMeasure ((surfaceHaar K).restrict
          (Subtype.val ⁻¹' unitFundamentalDomain K)) :=
        isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD.isBounded).ne
      obtain ⟨c₀, hc₀, C₀, hC₀, hdec⟩ := exists_norm_latticeTheta_surfaceScale_sub_one_le
        (idealLattice K (fractionalIdealOfPrimeTo 𝔠)) hD.isBounded hD.subset
      have hinv_bd : ∀ᶠ u : ℝ in 𝓝[>] 0,
          ‖classKernel ψ (unitFundamentalDomain K) 𝔟 u‖ ≤
            (‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)‖ *
              (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal *
              (C₀ + 1)) * u ^ (-(1 / 2 : ℝ)) := by
        set V' := classScale ψ⁻¹ 𝔠
        have hV' : 0 < V' := classScale_pos ψ⁻¹ 𝔠
        set α' : ℝ := ((2 : ℝ) ^ Module.finrank ℚ K * V' ^ 2)⁻¹
        have hα' : 0 < α' := by positivity
        have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) :=
          Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
        have htend : Tendsto (fun u : ℝ ↦ α' * u⁻¹) (𝓝[>] 0) atTop :=
          (tendsto_id.const_mul_atTop hα').comp tendsto_inv_nhdsGT_zero
        filter_upwards [htend.eventually hdec, self_mem_nhdsWithin] with u hu_dec (hu : 0 < u)
        have hinv := classKernel_inv ψ hD hT (inv_pos.mpr hu)
        rw [inv_inv] at hinv
        rw [hinv, norm_mul, norm_mul, norm_rootNumber, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, classKernel_def, norm_mul, norm_mul,
          norm_inv, RayClassCharacter.onIdeals_apply, norm_rayClassCharacter_eq_one, inv_one,
          mul_one]
        have hhalf_eq (x : realSpace K) :
            (1 / 2 : ℝ) • surfaceScale x (u⁻¹ / V' ^ 2) = surfaceScale x (α' * u⁻¹) := by
          ext w
          simp only [Pi.smul_apply, smul_eq_mul, surfaceScale_apply, one_div]
          have h2pow : ((2 : ℝ) ^ Module.finrank ℚ K)⁻¹ ^ (Module.finrank ℚ K : ℝ)⁻¹ = 2⁻¹ := by
            rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
          have hα_rpow : (α' * u⁻¹) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
              2⁻¹ * (u⁻¹ / V' ^ 2) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
            rw [show α' * u⁻¹ = ((2 : ℝ) ^ Module.finrank ℚ K)⁻¹ * (u⁻¹ / V' ^ 2) by
                simp only [α']; field_simp [hV'.ne'],
              Real.mul_rpow (by positivity) (by positivity), h2pow]
          rw [hα_rpow]; ring
        have hint_le :
            ‖∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
              twistedTheta ψ⁻¹ 𝔠 (surfaceScale (x : realSpace K) (u⁻¹ / V' ^ 2))
                ∂surfaceHaar K‖ ≤
            (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal * (C₀ + 1) := by
          refine (norm_setIntegral_le_of_norm_le_const (surfaceHaar_preimage_lt_top hD.isBounded)
            (C := C₀ + 1) fun x hx ↦ ?_).trans_eq (by rw [Measure.real_def, mul_comm])
          have h1 := norm_twistedTheta_le_latticeTheta ψ⁻¹ 𝔠
            (surfaceScale_pos (mem_normOneSurface.mp x.2).1
              (div_pos (inv_pos.mpr hu) (sq_pos_of_pos hV')))
            (fun _ ↦ le_refl _)
          have h2 : ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔠))
              ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) (u⁻¹ / V' ^ 2))‖ ≤
              ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔠))
                ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) (u⁻¹ / V' ^ 2)) - 1‖ + 1 := by
            simpa using norm_le_norm_sub_add
              (latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔠))
                ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) (u⁻¹ / V' ^ 2))) 1
          have h3 : ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔠))
              (surfaceScale (x : realSpace K) (α' * u⁻¹)) - 1‖ ≤ C₀ := by
            refine (hu_dec x.1 hx).trans ?_
            exact mul_le_of_le_one_right hC₀ (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (α' * u⁻¹) ^ (Module.finrank ℚ K : ℝ)⁻¹ :=
                Real.rpow_nonneg (by positivity) _
              nlinarith))
          rw [hhalf_eq] at h1 h2
          linarith
        calc u ^ (-(1 / 2 : ℝ)) *
              (‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)‖ *
                ‖∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
                  twistedTheta ψ⁻¹ 𝔠 (surfaceScale (x : realSpace K) (u⁻¹ / V' ^ 2))
                    ∂surfaceHaar K‖)
            ≤ u ^ (-(1 / 2 : ℝ)) *
                (‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)‖ *
                  ((surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal * (C₀ + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hint_le (norm_nonneg _))
                (Real.rpow_nonneg hu.le _)
          _ = _ := by ring
      set c_k : ℂ := (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          (ψ.character.onIdeals 𝔟 : ℂ)⁻¹
      have hc_k0 : c_k ≠ 0 := mul_ne_zero
        (div_ne_zero (pow_ne_zero _ two_ne_zero)
          (Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)))
        (inv_ne_zero (Units.ne_zero _))
      set M_k := ‖c_k⁻¹‖ * (‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)‖ *
        (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal * (C₀ + 1)) +
        (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal *
          ‖twistedThetaConst ψ‖
      refine Asymptotics.IsBigO.of_bound M_k ?_
      filter_upwards [hinv_bd, Ioo_mem_nhdsGT zero_lt_one] with u hu_bd ⟨hu0, hu1⟩
      have hint_th : IntegrableOn (fun x : normOneSurface K ↦
          twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)))
          (Subtype.val ⁻¹' unitFundamentalDomain K) (surfaceHaar K) := by
        obtain ⟨C, _, hC⟩ := exists_forall_mem_Icc_of_isBounded hD.isBounded
        have hCpos : 0 < C := by
          obtain ⟨x, hx⟩ := hD.exists_unitScale_mem (fun _ ↦ 1)
            (mem_normOneSurface.mpr ⟨fun _ ↦ one_pos, by simp [archNorm_apply]⟩)
          have hmem := (unitScale_mem_normOneSurface x).mpr
            (mem_normOneSurface.mpr ⟨fun _ ↦ one_pos, by simp [archNorm_apply]⟩)
          have h1 := hC _ hx hmem (Classical.arbitrary _)
          linarith [h1.1, h1.2, (mem_normOneSurface.mp hmem).1 (Classical.arbitrary _)]
        set δ := C⁻¹ * (u / V ^ 2) ^ (1 / (Module.finrank ℚ K : ℝ))
        have hδ : 0 < δ := by positivity
        refine Integrable.mono' (integrable_const
          ‖latticeTheta (idealLattice K (fractionalIdealOfPrimeTo 𝔟))
            ((1 / 2 : ℝ) • fun _ ↦ δ)‖)
          (continuous_iff_continuousAt.mpr fun x : normOneSurface K ↦
            (continuousAt_twistedTheta ψ 𝔟
              (surfaceScale_pos (mem_normOneSurface.mp x.2).1
                (div_pos hu0 (sq_pos_of_pos hV)))).comp
              (f := fun z : normOneSurface K ↦ surfaceScale (z : realSpace K) (u / V ^ 2))
              (continuous_surfaceScale.comp
                (continuous_subtype_val.prodMk continuous_const)).continuousAt).aestronglyMeasurable
          ?_
        filter_upwards [ae_restrict_mem (measurable_subtype_coe hD.measurableSet)] with x hx
        exact norm_twistedTheta_le_latticeTheta ψ 𝔟 (fun _ ↦ hδ) fun w ↦ by
          simp only [surfaceScale_apply]
          exact mul_le_mul_of_nonneg_right (hC x hx x.2 w).1 (by positivity)
      have hsplit : ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
          (twistedTheta ψ 𝔟 (surfaceScale (x : realSpace K) (u / V ^ 2)) -
            twistedThetaConst ψ) ∂surfaceHaar K =
          c_k⁻¹ * classKernel ψ (unitFundamentalDomain K) 𝔟 u -
            ((surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal : ℂ) *
              twistedThetaConst ψ := by
        rw [integral_sub hint_th (integrable_const _), setIntegral_const, Measure.real_def,
          Complex.real_smul, classKernel_def, inv_mul_cancel_left₀ hc_k0]
      have hge1 : (1 : ℝ) ≤ u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hu0.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hu0 _)).mpr
          (Real.rpow_le_one hu0.le hu1.le (by norm_num))
      rw [hsplit, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
      calc ‖c_k⁻¹ * classKernel ψ (unitFundamentalDomain K) 𝔟 u -
            ((surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal : ℂ) *
              twistedThetaConst ψ‖
          ≤ ‖c_k⁻¹‖ * ‖classKernel ψ (unitFundamentalDomain K) 𝔟 u‖ +
              (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal *
                ‖twistedThetaConst ψ‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ‖c_k⁻¹‖ * ((‖(2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ)‖ *
              (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal * (C₀ + 1)) *
              u ^ (-(1 / 2 : ℝ))) +
            ((surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal *
              ‖twistedThetaConst ψ‖) * u ^ (-(1 / 2 : ℝ)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hu_bd (norm_nonneg _)) ?_
            exact le_mul_of_one_le_right (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hge1
        _ = M_k * u ^ (-(1 / 2 : ℝ)) := by simp only [M_k]; ring
    exact mellinConvergent_of_isBigO_rpow (hcont.locallyIntegrableOn measurableSet_Ioi)
      htop (by simp only [div_ofNat_re]; linarith)
      hzero (by simp only [div_ofNat_re]; linarith)
  rw [heq_int, integral_finsetSum Finset.univ fun κ _ ↦ hint_κ κ]
  have hsum_κ :
      ∑ κ : ClassGroup (𝓞 K),
        ∫ u, (2 : ℂ) ^ nrComplexPlaces K / (Units.torsionOrder K : ℂ) *
          (ψ.character.onIdeals (repIdeal ψ κ) : ℂ)⁻¹ *
          ((u : ℂ) ^ (s / 2) *
            ∫ x in Subtype.val ⁻¹' unitFundamentalDomain K,
              (twistedTheta ψ (repIdeal ψ κ)
                (surfaceScale (x : realSpace K) (u / classScale ψ (repIdeal ψ κ) ^ 2)) -
                twistedThetaConst ψ) ∂surfaceHaar K) ∂multHaar =
      (analyticConductor ψ : ℂ) ^ (s / 2) * heckeGammaFactor ψ s *
        ∑ κ : ClassGroup (𝓞 K),
          ∑' 𝔞 : {𝔞 : (Ideal (𝓞 K))⁰ //
            Submodule.IsPrincipal ((repIdeal ψ κ : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))},
            ψ.character.toMultiplicativeIdealWeight (𝔞.1 : Ideal (𝓞 K)) *
              (Ideal.absNorm (𝔞.1 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [integral_const_mul]
    exact mellin_classSummand_eq ψ (repIdeal ψ κ) hs
  rw [hsum_κ]
  congr 1
  -- Partition `(Ideal (𝓞 K))⁰` by ideal class `κ = (ClassGroup.mk0 𝔞)⁻¹`!
  have hsum_ideals :
      Summable (idealTerm K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s) :=
    summable_idealTerm_of_unitary_of_one_lt_re ψ.character.toUnitaryIdealWeight hs
  rw [heckeLSeries_def, LSeries_normCoeff K hsum_ideals]
  have hmk0_rep (κ : ClassGroup (𝓞 K)) :
      ClassGroup.mk0 (⟨(repIdeal ψ κ : Ideal (𝓞 K)),
        mem_nonZeroDivisors_of_ne_zero
          (Modulus.isCoprimeTo_iff_sup_eq_top.mp
            (Modulus.mem_integralIdealsPrimeTo.mp (repIdeal ψ κ).2)).1⟩ : (Ideal (𝓞 K))⁰) = κ := by
    rw [← ClassGroup.mk_mk0 (K := K)]
    have heq : FractionalIdeal.mk0 K (⟨(repIdeal ψ κ : Ideal (𝓞 K)),
        mem_nonZeroDivisors_of_ne_zero
          (Modulus.isCoprimeTo_iff_sup_eq_top.mp
            (Modulus.mem_integralIdealsPrimeTo.mp (repIdeal ψ κ).2)).1⟩ : (Ideal (𝓞 K))⁰) =
        fractionalIdealOfPrimeTo (repIdeal ψ κ) := by
      ext
      simp [coe_fractionalIdealOfPrimeTo]
    rw [heq, classGroup_mk_repIdeal]
  let ePart : (Σ κ : ClassGroup (𝓞 K),
      {𝔞 : (Ideal (𝓞 K))⁰ //
        Submodule.IsPrincipal ((repIdeal ψ κ : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))}) ≃
      (Ideal (𝓞 K))⁰ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun 𝔞 ↦
        ⟨(ClassGroup.mk0 𝔞)⁻¹,
          ⟨𝔞, by
            let 𝔟₀ : (Ideal (𝓞 K))⁰ := ⟨(repIdeal ψ (ClassGroup.mk0 𝔞)⁻¹ : Ideal (𝓞 K)),
              mem_nonZeroDivisors_of_ne_zero
                (Modulus.isCoprimeTo_iff_sup_eq_top.mp
                  (Modulus.mem_integralIdealsPrimeTo.mp (repIdeal ψ _).2)).1⟩
            have hmk : ClassGroup.mk0 (𝔟₀ * 𝔞) = 1 := by
              rw [map_mul, hmk0_rep, inv_mul_cancel]
            exact (ClassGroup.mk0_eq_one_iff (𝔟₀ * 𝔞).2).mp hmk⟩⟩
      left_inv := fun ⟨κ, ⟨𝔞, hprinc⟩⟩ ↦ by
        let 𝔟₀ : (Ideal (𝓞 K))⁰ := ⟨(repIdeal ψ κ : Ideal (𝓞 K)),
          mem_nonZeroDivisors_of_ne_zero
            (Modulus.isCoprimeTo_iff_sup_eq_top.mp
              (Modulus.mem_integralIdealsPrimeTo.mp (repIdeal ψ κ).2)).1⟩
        have h1 : ClassGroup.mk0 (𝔟₀ * 𝔞) = 1 :=
          (ClassGroup.mk0_eq_one_iff (𝔟₀ * 𝔞).2).mpr hprinc
        rw [map_mul, hmk0_rep] at h1
        have hκ : (ClassGroup.mk0 𝔞)⁻¹ = κ := inv_eq_of_mul_eq_one_left h1
        have hsig : ∀ (κ₁ κ₂ : ClassGroup (𝓞 K)) (h : κ₁ = κ₂)
            (a₁ : {𝔞 : (Ideal (𝓞 K))⁰ //
              Submodule.IsPrincipal ((repIdeal ψ κ₁ : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))})
            (a₂ : {𝔞 : (Ideal (𝓞 K))⁰ //
              Submodule.IsPrincipal ((repIdeal ψ κ₂ : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))})
            (ha : a₁.1 = a₂.1), (⟨κ₁, a₁⟩ : Σ κ : ClassGroup (𝓞 K),
              {𝔞 : (Ideal (𝓞 K))⁰ //
                Submodule.IsPrincipal ((repIdeal ψ κ : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))}) =
              ⟨κ₂, a₂⟩ := by
          rintro κ₁ _ rfl ⟨a₁, _⟩ ⟨_, _⟩ rfl; rfl
        exact hsig _ _ hκ _ _ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_sig : Summable (fun p : Σ κ : ClassGroup (𝓞 K),
      {𝔞 : (Ideal (𝓞 K))⁰ //
        Submodule.IsPrincipal ((repIdeal ψ κ : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K)))} ↦
      idealTerm K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s (ePart p)) :=
    ePart.summable_iff.mpr hsum_ideals
  rw [← ePart.tsum_eq, Summable.tsum_sigma' (fun κ ↦ hsum_sig.comp_injective sigma_mk_injective)
    hsum_sig, tsum_fintype]
  refine Finset.sum_congr rfl fun κ _ ↦ tsum_congr fun 𝔞 ↦ ?_
  rw [idealTerm_def, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
    RayClassCharacter.val_toUnitaryIdealWeight, Complex.cpow_neg, div_eq_mul_inv]
  rfl

/-- On `Re s > 1`, `heckeL ψ s = heckeLSeries ψ s`. -/
theorem heckeL_eq_heckeLSeries (ψ : PrimitiveRayClassCharacter K) {s : ℂ} (hs : 1 < s.re) :
    heckeL ψ s = heckeLSeries ψ s := by
  have hD : (analyticConductor ψ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (analyticConductor_pos ψ).ne'
  have hDs : (analyticConductor ψ : ℂ) ^ (s / 2) * (analyticConductor ψ : ℂ) ^ (-(s / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ hD, add_neg_cancel, Complex.cpow_zero]
  have hΓ : heckeGammaFactor ψ s ≠ 0 :=
    heckeGammaFactor_ne_zero_of_re_pos ψ (lt_trans zero_lt_one hs)
  rw [heckeL_def, completedHeckeL_eq_of_one_lt_re ψ hs]
  calc (analyticConductor ψ : ℂ) ^ (s / 2) * heckeGammaFactor ψ s * heckeLSeries ψ s *
        (analyticConductor ψ : ℂ) ^ (-(s / 2)) * (heckeGammaFactor ψ s)⁻¹
      = ((analyticConductor ψ : ℂ) ^ (s / 2) * (analyticConductor ψ : ℂ) ^ (-(s / 2))) *
        (heckeGammaFactor ψ s * (heckeGammaFactor ψ s)⁻¹) * heckeLSeries ψ s := by ring
    _ = heckeLSeries ψ s := by rw [hDs, mul_inv_cancel₀ hΓ, one_mul, one_mul]

/-- At `s = 1`, `heckeLReg1 K 1 = dedekindZeta_residue K ≠ 0`, hence `entireHeckeL 1 1 ≠ 0`
and `entireHeckeL 1 0 ≠ 0`. -/
theorem heckeLReg1_one :
    heckeLReg1 K 1 = (dedekindZeta_residue K : ℂ) := by
  have hlim2 : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * dedekindZeta K σ) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hcomp : Tendsto (fun σ : ℝ ↦ heckeLReg1 K σ) (𝓝[>] 1) (𝓝 (heckeLReg1 K 1)) :=
    ((differentiableAt_heckeLReg1 one_ne_zero).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have heq : (fun σ : ℝ ↦ heckeLReg1 K σ) =ᶠ[𝓝[>] 1]
      (fun σ : ℝ ↦ ((σ : ℂ) - 1) * dedekindZeta K σ) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have h0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one hσ).ne'
    have h1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
    rw [heckeLReg1_eq_sub_one_mul_heckeL h0 h1,
      heckeL_eq_heckeLSeries 1 (by simpa using hσ), heckeLSeries_one]
  exact tendsto_nhds_unique (hcomp.congr' heq) hlim2

theorem entireHeckeL_one_at_one_ne_zero :
    entireHeckeL (1 : PrimitiveRayClassCharacter K) 1 ≠ 0 := by
  intro h0
  have hreg : heckeLReg1 K 1 = 0 := by
    simp [heckeLReg1_def, h0]
  rw [heckeLReg1_one] at hreg
  exact dedekindZeta_residue_ne_zero K (Complex.ofReal_eq_zero.mp hreg)

theorem entireHeckeL_one_at_zero_ne_zero :
    entireHeckeL (1 : PrimitiveRayClassCharacter K) 0 ≠ 0 := by
  have h0 : entireHeckeL (1 : PrimitiveRayClassCharacter K) 0 =
      entireHeckeL (1 : PrimitiveRayClassCharacter K) 1 := by
    simp [entireHeckeL_one]
  rw [h0]
  exact entireHeckeL_one_at_one_ne_zero


end TauCeti.LFunctions
