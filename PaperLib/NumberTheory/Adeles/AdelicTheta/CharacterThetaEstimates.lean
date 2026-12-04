/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.AdelicFourier
public import PaperLib.NumberTheory.AdelicTheta.AdelicGaussian
public import PaperLib.NumberTheory.AdelicTheta.CharacterTheta
public import PaperLib.NumberTheory.AdelicTheta.ModulatedHardySobolev
public import PaperLib.NumberTheory.AdelicTheta.OneParamSubgroup
public import PaperLib.NumberTheory.AdelicTheta.UnramifiedCharacter
public import PaperLib.NumberTheory.AdelicTheta.SchwartzBruhat
public import PaperLib.NumberTheory.AdelicTheta.ThetaEstimates

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Character-Homogeneous Adelic Theta Estimates, Radial Schwartz Profiles, and Hardy–Sobolev Images

For a number field `K`, a Haar measure `μ₁` on `C_K¹ = IdeleClassGroup.normOne K`, a continuous
unitary character `ω : NormOneChar K`, and `f : AdelicSchwartz K`, this module establishes the
analytic estimates, radial Schwartz regularity, Hardy–Sobolev membership, and non-vacuity of the
character-homogeneous global adelic theta function `adelicThetaChar μ₁ ω f` on
`C_K = IdeleClassGroup (𝓞 K) K` under standard Lean axioms:

1. **Continuity, rapid decay, and asymptotics**: `continuous_adelicThetaChar`,
   `exists_uniform_norm_adelicThetaChar_le_of_one_le`,
   `exists_uniform_norm_adelicThetaChar_sub_asymptotic_le_of_le_one`, and uniform exponential
   decay `exists_uniform_norm_adelicThetaChar_le_exp_neg` when `ω ≠ 1` or
   `f ∈ AdelicSchwartz.vanishingSubmodule K`.
2. **One-parameter differentiation and uniform derivative estimates**:
   `hasDerivAt_adelicThetaChar_oneParamSubgroup`,
   `iteratedDeriv_adelicThetaChar_oneParamSubgroup`, `contDiff_adelicThetaChar_oneParamSubgroup`,
   uniform derivative bounds (`exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_of_one_le`,
   `exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_sub_asymptotic_le_of_le_one`,
   `exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_exp_neg`,
   `exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_exp_neg_of_one_le`), and threshold
   packaging `exists_uniform_adelicThetaChar_estimates_threshold`.
3. **Modulated splitting, radial Schwartz profile, and Hardy–Sobolev membership**:
   `adelicThetaCharRadial`, `adelicThetaChar_normOne_mul_radial`,
   `adelicThetaChar_eq_inv_mul_adelicThetaCharRadial`, `adelicThetaCharRadialSchwartz`,
   `memLp_hardySobolev_adelicTheta`, `memLp_hardySobolev_adelicThetaChar`, and
   `memLp_hardySobolevSmooth_adelicThetaChar`.
4. **Non-vacuity witnesses**: explicit nonzero functions `adelicThetaChar μ₁ 1 (adelicGaussian K)`
   and `adelicThetaChar μ₁ 1 (adelicVanishingGaussian K)`, together with nonzero Hardy–Sobolev
   classes `exists_nonzero_memLp_hardySobolev_adelicThetaChar` over every number field `K`.

## Main declarations

* `NumberField.AdelicTheta.Global.continuous_adelicThetaChar`,
  `NumberField.AdelicTheta.Global.exists_uniform_norm_adelicThetaChar_le_of_one_le`,
  `NumberField.AdelicTheta.Global.exists_uniform_norm_adelicThetaChar_sub_asymptotic_le_of_le_one`,
  `NumberField.AdelicTheta.Global.exists_uniform_norm_adelicThetaChar_le_exp_neg`: continuity,
  uniform rapid decay, asymptotics near `0`, and uniform exponential decay.
* `NumberField.AdelicTheta.Global.hasDerivAt_adelicThetaChar_oneParamSubgroup`,
  `NumberField.AdelicTheta.Global.iteratedDeriv_adelicThetaChar_oneParamSubgroup`,
  `NumberField.AdelicTheta.Global.contDiff_adelicThetaChar_oneParamSubgroup`,
  `NumberField.AdelicTheta.Global.exists_uniform_adelicThetaChar_estimates_threshold`:
  one-parameter differentiation, `C^∞` smoothness, and uniform threshold estimates.
* `NumberField.AdelicTheta.Global.adelicThetaCharRadial`,
  `NumberField.AdelicTheta.Global.adelicThetaCharRadialSchwartz`,
  `NumberField.AdelicTheta.Global.normOneCharExtendToUnitary_mul_adelicThetaChar`,
  `NumberField.AdelicTheta.Global.memLp_hardySobolev_adelicTheta`,
  `NumberField.AdelicTheta.Global.memLp_hardySobolev_adelicThetaChar`,
  `NumberField.AdelicTheta.Global.memLp_hardySobolevSmooth_adelicThetaChar`: radial Schwartz
  profile and Hardy–Sobolev membership.
* `NumberField.AdelicTheta.Global.adelicThetaChar_one_adelicGaussian_ne_zero`,
  `NumberField.AdelicTheta.Global.adelicThetaChar_one_adelicVanishingGaussian_ne_zero`,
  `NumberField.AdelicTheta.Global.exists_nonzero_memLp_hardySobolev_adelicThetaChar`: non-vacuity
  witnesses over every number field `K`.

## Source correspondence

* Textbook references: J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*
  (1950); A. Weil, *Basic Number Theory* (Springer, 1974), Ch. VII §§5–6.
* Blueprint labels: `prop:character-theta-estimates:continuity`,
  `thm:character-theta-estimates:decay-asymptotics`, `thm:character-theta-estimates:diff`,
  `thm:character-theta-estimates:uniform-derivs`,
  `thm:character-theta-estimates:radial-schwartz`,
  `thm:character-theta-estimates:hardy-sobolev`, `thm:character-theta-estimates:nonvacuity`.
-/

public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure Module NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open scoped ENNReal NNReal Real SchwartzMap nonZeroDivisors NumberField.AdeleRing
  NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

/-! ### 1. Estimates Over the Idele Classes for `adelicThetaChar` -/

section EstimatesII

variable {K : Type*} [Field K] [NumberField K]

/-- **Continuity on `IdeleClassGroup (𝓞 K) K`**:
for every Haar measure `μ₁` on `C_K¹`, every `ω : NormOneChar K`, and every `f : AdelicSchwartz K`,
the function `adelicThetaChar μ₁ ω f` is continuous on `IdeleClassGroup (𝓞 K) K`. -/
theorem continuous_adelicThetaChar
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K) :
    Continuous (adelicThetaChar μ₁ ω f) := by
  refine continuous_iff_continuousAt.mpr fun c₀ ↦ ?_
  obtain ⟨U, hU_comp, hU_nhds⟩ := exists_compact_mem_nhds c₀
  let Kprod : Set (IdeleClassGroup.normOne K × IdeleClassGroup (𝓞 K) K) := Set.univ ×ˢ U
  have hKprod : IsCompact Kprod := isCompact_univ.prod hU_comp
  let Gfun : IdeleClassGroup.normOne K × IdeleClassGroup (𝓞 K) K → ℝ :=
    fun p ↦ ‖adelicTheta f (p.1.1 * p.2) * (ω p.1 : ℂ)‖
  have hG_cont : Continuous Gfun :=
    (((continuous_adelicTheta f).comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).mul
      (continuous_subtype_val.comp (ω.continuous.comp continuous_fst))).norm
  obtain ⟨M, hM⟩ := hKprod.exists_bound_of_continuousOn hG_cont.continuousOn
  have hF_meas : ∀ᶠ c in 𝓝 c₀,
      AEStronglyMeasurable
        (fun h : IdeleClassGroup.normOne K ↦ adelicTheta f (h.1 * c) * (ω h : ℂ)) μ₁ :=
    Eventually.of_forall fun c ↦ (continuous_adelicThetaChar_integrand ω f c).aestronglyMeasurable
  have h_bound : ∀ᶠ c in 𝓝 c₀, ∀ᵐ h ∂μ₁,
      ‖adelicTheta f (h.1 * c) * (ω h : ℂ)‖ ≤ M := by
    filter_upwards [hU_nhds] with c hc
    refine Eventually.of_forall fun h ↦ ?_
    have hb := hM (h, c) ⟨Set.mem_univ h, hc⟩
    simpa only [Gfun, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hb
  have h_int_bound : Integrable (fun _ : IdeleClassGroup.normOne K ↦ M) μ₁ :=
    integrable_const M
  have h_cont : ∀ᵐ h ∂μ₁, ContinuousAt
      (fun c : IdeleClassGroup (𝓞 K) K ↦ adelicTheta f (h.1 * c) * (ω h : ℂ)) c₀ :=
    Eventually.of_forall fun h ↦
      (((continuous_adelicTheta f).comp (continuous_const.mul continuous_id)).mul
        continuous_const).continuousAt
  have heq : adelicThetaChar μ₁ ω f =
      fun c ↦ ∫ h : IdeleClassGroup.normOne K, adelicTheta f (h.1 * c) * (ω h : ℂ) ∂μ₁ :=
    funext (adelicThetaChar_def μ₁ ω f)
  rw [heq]
  exact continuousAt_of_dominated hF_meas h_bound h_int_bound h_cont

private lemma norm_adelicThetaChar_le_mul_sup
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K)
    {M : ℝ} (hbound : ∀ h : IdeleClassGroup.normOne K, ‖adelicTheta f (h.1 * c)‖ ≤ M) :
    ‖adelicThetaChar μ₁ ω f c‖ ≤ (μ₁ Set.univ).toReal * M := by
  rw [adelicThetaChar_def]
  have hle : ∀ h : IdeleClassGroup.normOne K, ‖adelicTheta f (h.1 * c) * (ω h : ℂ)‖ ≤ M := by
    intro h
    rw [norm_mul, Circle.norm_coe, mul_one]
    exact hbound h
  calc ‖∫ h : IdeleClassGroup.normOne K, adelicTheta f (h.1 * c) * (ω h : ℂ) ∂μ₁‖
      ≤ ∫ h : IdeleClassGroup.normOne K, ‖adelicTheta f (h.1 * c) * (ω h : ℂ)‖ ∂μ₁ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _h : IdeleClassGroup.normOne K, M ∂μ₁ :=
        integral_mono (integrable_adelicThetaChar_integrand μ₁ ω f c).norm (integrable_const M) hle
    _ = (μ₁ Set.univ).toReal * M := by
        rw [integral_const, Measure.real_def, smul_eq_mul]

/-- **Uniform Rapid Decay as `‖c‖ → +∞`**:
on any bounded subset `B ⊆ AdelicSchwartz K`, for every `N : ℕ` there exists `C > 0` such that
`‖adelicThetaChar μ₁ ω f c‖ ≤ C * ‖c‖ ^ (-N)` for all `f ∈ B`, all `ω : NormOneChar K`, and all
`c : IdeleClassGroup (𝓞 K) K` with `1 ≤ ‖c‖`. -/
theorem exists_uniform_norm_adelicThetaChar_le_of_one_le
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∀ ω : NormOneChar K, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖adelicThetaChar μ₁ ω f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_uniform_norm_adelicTheta_le_of_one_le hB N
  have hμ_pos : 0 < (μ₁ Set.univ).toReal :=
    ENNReal.toReal_pos
      (Measure.IsOpenPosMeasure.open_pos (μ := μ₁) Set.univ isOpen_univ Set.univ_nonempty)
      (measure_ne_top μ₁ Set.univ)
  refine ⟨(μ₁ Set.univ).toReal * C₀, mul_pos hμ_pos hC₀_pos, fun ω f hf c hc ↦ ?_⟩
  have hbound : ∀ h : IdeleClassGroup.normOne K,
      ‖adelicTheta f (h.1 * c)‖ ≤ C₀ * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
    intro h
    have hnorm : ideleClassNorm (h.1 * c) = ideleClassNorm c := by
      rw [map_mul, IdeleClassGroup.mem_normOne_iff.mp h.2, one_mul]
    simpa only [hnorm] using hC₀ f hf (h.1 * c) (by rwa [hnorm])
  calc ‖adelicThetaChar μ₁ ω f c‖
      ≤ (μ₁ Set.univ).toReal * (C₀ * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ))) :=
        norm_adelicThetaChar_le_mul_sup μ₁ ω f c hbound
    _ = ((μ₁ Set.univ).toReal * C₀) * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by ring

/-- **Uniform Asymptotics as `‖c‖ → 0`**:
on any bounded subset `B ⊆ AdelicSchwartz K`, for every `N : ℕ` there exists `C > 0` such that
`‖Φ_{K,ω}(f)(c) - (‖c‖⁻¹ · μ₁(C_K¹) · f̂(0) - μ₁(C_K¹) · f(0)) · δ_ω‖ ≤ C * ‖c‖ ^ N`
for all `ω : NormOneChar K`, all `f ∈ B`, and all `c` with `‖c‖ ≤ 1`. -/
theorem exists_uniform_norm_adelicThetaChar_sub_asymptotic_le_of_le_one
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∀ ω : NormOneChar K, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 →
        ‖adelicThetaChar μ₁ ω f c -
            ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * ((μ₁ Set.univ).toReal : ℂ) *
                adelicFourier f 0 -
              ((μ₁ Set.univ).toReal : ℂ) * f 0) * normOneCharDelta ω‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
  have hBhat := isBounded_adelicFourier_image hB
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicThetaChar_le_of_one_le μ₁ hBhat (N + 1)
  refine ⟨C, hC_pos, fun ω f hf c hc ↦ ?_⟩
  rw [adelicThetaChar_functional_eq μ₁ ω f c, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs]
  have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
  have hinv_eq : ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) = ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  have hinv_ge : 1 ≤ ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) := by
    rw [hinv_eq]
    exact (one_le_inv₀ hpos).mpr hc
  have hbound := hC ω⁻¹ (adelicFourier f) ⟨f, hf, rfl⟩ c⁻¹ hinv_ge
  rw [abs_of_pos hpos]
  calc ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ * ‖adelicThetaChar μ₁ ω⁻¹ (adelicFourier f) c⁻¹‖
      ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ *
          (C * ((ideleClassNorm c⁻¹ : ℝ≥0) : ℝ) ^ (-((N + 1 : ℕ) : ℤ))) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
    _ = C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
        rw [hinv_eq, zpow_neg, zpow_natCast, inv_pow, inv_inv, pow_succ']
        field_simp [hpos.ne']

/-- **Rapid Decay as `‖c‖ → +∞`** (single-function version). -/
theorem exists_norm_adelicThetaChar_le_of_one_le
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K) (N : ℕ) :
    ∃ C > 0, ∀ c : IdeleClassGroup (𝓞 K) K,
      1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖adelicThetaChar μ₁ ω f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_uniform_norm_adelicThetaChar_le_of_one_le μ₁ (AdelicSchwartz.isBounded_singleton f) N
  exact ⟨C, hC_pos, fun c hc ↦ hC ω f rfl c hc⟩

/-- **Asymptotics as `‖c‖ → 0`** (single-function version). -/
theorem exists_norm_adelicThetaChar_sub_asymptotic_le_of_le_one
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K) (N : ℕ) :
    ∃ C > 0, ∀ c : IdeleClassGroup (𝓞 K) K,
      ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 →
        ‖adelicThetaChar μ₁ ω f c -
            ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * ((μ₁ Set.univ).toReal : ℂ) *
                adelicFourier f 0 -
              ((μ₁ Set.univ).toReal : ℂ) * f 0) * normOneCharDelta ω‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicThetaChar_sub_asymptotic_le_of_le_one μ₁
    (AdelicSchwartz.isBounded_singleton f) N
  exact ⟨C, hC_pos, fun c hc ↦ hC ω f rfl c hc⟩

/-- **Uniform Exponential Decay** when either `ω ≠ 1` or every `f ∈ B` satisfies
`f 0 = 0 ∧ adelicFourier f 0 = 0`: for every `N : ℕ` there exists `C > 0` such that
`‖adelicThetaChar μ₁ ω f c‖ ≤ C * Real.exp (-N * |log ‖c‖|)` for all `f ∈ B` and all `c`. -/
theorem exists_uniform_norm_adelicThetaChar_le_exp_neg
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B)
    (hvan : (∀ f ∈ B, f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ‖adelicThetaChar μ₁ ω f c‖ ≤
        C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_uniform_norm_adelicThetaChar_le_of_one_le μ₁ hB N
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_uniform_norm_adelicThetaChar_sub_asymptotic_le_of_le_one μ₁ hB N
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun f hf c ↦ ?_⟩
  have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
  by_cases hc : 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)
  · have hlog_nn : 0 ≤ posRealLog (ideleClassNorm c) := by
      rw [posRealLog_eq_realLog]
      exact Real.log_nonneg hc
    have hexp : Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) =
        ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
      rw [abs_of_nonneg hlog_nn, posRealLog_eq_realLog, neg_mul, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hpos, zpow_neg, zpow_natCast]
    rw [hexp]
    exact (hC₁ ω f hf c hc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  · have hle : ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 := le_of_not_ge hc
    have hlog_np : posRealLog (ideleClassNorm c) ≤ 0 := by
      rw [posRealLog_eq_realLog]
      exact Real.log_nonpos hpos.le hle
    have hexp : Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) =
        ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
      rw [abs_of_nonpos hlog_np, posRealLog_eq_realLog,
        show -(N : ℝ) * -Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) =
            (N : ℝ) * Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) by ring,
        Real.exp_nat_mul, Real.exp_log hpos]
    have h0 : adelicThetaChar μ₁ ω f c -
        ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * ((μ₁ Set.univ).toReal : ℂ) *
            adelicFourier f 0 -
          ((μ₁ Set.univ).toReal : ℂ) * f 0) * normOneCharDelta ω =
        adelicThetaChar μ₁ ω f c := by
      rcases hvan with hf0 | hωne
      · rw [(hf0 f hf).1, (hf0 f hf).2]; ring
      · rw [normOneCharDelta_of_ne_one hωne]; ring
    rw [hexp, ← h0]
    exact (hC₂ ω f hf c hle).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hpos.le _))

/-- **Exponential Decay** when either `f 0 = 0 ∧ adelicFourier f 0 = 0` or `ω ≠ 1`
(single-function version). -/
theorem exists_norm_adelicThetaChar_le_exp_neg
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K)
    (hvan : (f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1) (N : ℕ) :
    ∃ C > 0, ∀ c : IdeleClassGroup (𝓞 K) K,
      ‖adelicThetaChar μ₁ ω f c‖ ≤
        C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) := by
  have hvan' : (∀ g ∈ ({f} : Set (AdelicSchwartz K)), g 0 = 0 ∧ adelicFourier g 0 = 0) ∨ ω ≠ 1 :=
    hvan.imp (fun h g hg ↦ by rwa [Set.mem_singleton_iff.mp hg]) id
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicThetaChar_le_exp_neg μ₁ ω
    (AdelicSchwartz.isBounded_singleton f) hvan' N
  exact ⟨C, hC_pos, fun c ↦ hC f rfl c⟩

/-! ### 2. Differentiation Along One-Parameter Subgroups -/

/-- **Differentiation along a continuous one-parameter subgroup**:
the derivative of `t ↦ adelicThetaChar μ₁ ω f (c * γ (exp t))` at `u` equals
`adelicThetaChar μ₁ ω (oneParamDeriv γ f) (c * γ (exp u))`. -/
theorem hasDerivAt_adelicThetaChar_oneParamSubgroup
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ adelicThetaChar μ₁ ω f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K)))
      (adelicThetaChar μ₁ ω (oneParamDeriv γ f)
        (c * (γ (posRealExp u) : IdeleClassGroup (𝓞 K) K))) u := by
  let F : ℝ → IdeleClassGroup.normOne K → ℂ := fun t h ↦
    adelicTheta f (h.1 * (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) * (ω h : ℂ)
  let F' : ℝ → IdeleClassGroup.normOne K → ℂ := fun t h ↦
    adelicTheta (oneParamDeriv γ f)
      (h.1 * (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) * (ω h : ℂ)
  let Kprod : Set (IdeleClassGroup.normOne K × ℝ) := Set.univ ×ˢ Metric.closedBall u 1
  have hKprod : IsCompact Kprod := isCompact_univ.prod (isCompact_closedBall u 1)
  let Gfun : IdeleClassGroup.normOne K × ℝ → ℝ := fun p ↦ ‖F' p.2 p.1‖
  have hG_cont : Continuous Gfun := by
    have harg : Continuous (fun p : IdeleClassGroup.normOne K × ℝ ↦
        p.1.1 * (c * (γ (posRealExp p.2) : IdeleClassGroup (𝓞 K) K))) :=
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.mul (QuotientGroup.continuous_mk.comp
          (γ.continuous.comp (continuous_posRealExp.comp continuous_snd))))
    exact (((continuous_adelicTheta (oneParamDeriv γ f)).comp harg).mul
      (continuous_subtype_val.comp (ω.continuous.comp continuous_fst))).norm
  obtain ⟨M, hM⟩ := hKprod.exists_bound_of_continuousOn hG_cont.continuousOn
  have hF_meas : ∀ᶠ t in 𝓝 u, AEStronglyMeasurable (F t) μ₁ :=
    Eventually.of_forall fun t ↦
      (continuous_adelicThetaChar_integrand ω f _).aestronglyMeasurable
  have hF_int : Integrable (F u) μ₁ :=
    integrable_adelicThetaChar_integrand μ₁ ω f _
  have hF'_meas : AEStronglyMeasurable (F' u) μ₁ :=
    (continuous_adelicThetaChar_integrand ω (oneParamDeriv γ f) _).aestronglyMeasurable
  have h_bound : ∀ᵐ h ∂μ₁, ∀ t ∈ Metric.ball u 1, ‖F' t h‖ ≤ M :=
    Eventually.of_forall fun h t ht ↦ by
      have hb := hM (h, t) ⟨Set.mem_univ h, Metric.ball_subset_closedBall ht⟩
      simpa only [Gfun, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hb
  have h_deriv : ∀ᵐ h ∂μ₁, ∀ t ∈ Metric.ball u 1, HasDerivAt (fun τ ↦ F τ h) (F' t h) t :=
    Eventually.of_forall fun h t _ ↦ by
      have h1 := (hasDerivAt_adelicTheta_oneParamSubgroup γ f (h.1 * c) t).mul_const (ω h : ℂ)
      simpa only [F, F', mul_assoc] using h1
  have h1 :
      (fun t : ℝ ↦ adelicThetaChar μ₁ ω f
        (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) =
      fun t : ℝ ↦ ∫ h : IdeleClassGroup.normOne K, F t h ∂μ₁ :=
    funext fun t ↦ adelicThetaChar_def μ₁ ω f _
  have h2 :
      adelicThetaChar μ₁ ω (oneParamDeriv γ f)
        (c * (γ (posRealExp u) : IdeleClassGroup (𝓞 K) K)) =
      ∫ h : IdeleClassGroup.normOne K, F' u h ∂μ₁ :=
    adelicThetaChar_def μ₁ ω (oneParamDeriv γ f) _
  rw [h1, h2]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const M) h_deriv).2

/-- Evaluating the derivative of `adelicThetaChar μ₁ ω f` along `γ` at `t = 0`. -/
theorem deriv_adelicThetaChar_oneParamSubgroup_zero
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    deriv (fun t : ℝ ↦
        adelicThetaChar μ₁ ω f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) 0 =
      adelicThetaChar μ₁ ω (oneParamDeriv γ f) c := by
  simpa [posRealExp_zero] using
    (hasDerivAt_adelicThetaChar_oneParamSubgroup μ₁ ω γ f c 0).deriv

/-- **Iterated derivatives along a continuous one-parameter subgroup**:
the `k`-th derivative of `t ↦ adelicThetaChar μ₁ ω f (c * γ (exp t))` at `u` is
`adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) (c * γ (exp u))`. -/
theorem iteratedDeriv_adelicThetaChar_oneParamSubgroup
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) (k : ℕ) (u : ℝ) :
    iteratedDeriv k
        (fun t : ℝ ↦
          adelicThetaChar μ₁ ω f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) u =
      adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f)
        (c * (γ (posRealExp u) : IdeleClassGroup (𝓞 K) K)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun t : ℝ ↦ adelicThetaChar μ₁ ω f
            (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) =
          fun t : ℝ ↦ adelicThetaChar μ₁ ω (oneParamDeriv γ f)
            (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K)) from
        funext fun t ↦ (hasDerivAt_adelicThetaChar_oneParamSubgroup μ₁ ω γ f c t).deriv,
      ih (oneParamDeriv γ f), pow_succ, mul_apply_eq_comp, oneParamDerivLM_apply]

/-- **Smoothness in Archimedean directions**:
for every continuous one-parameter subgroup `γ`, the function
`t ↦ adelicThetaChar μ₁ ω f (c * γ (exp t))` is `C^∞`. -/
theorem contDiff_adelicThetaChar_oneParamSubgroup
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (γ : OneParamSubgroup K)
    (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦
        adelicThetaChar μ₁ ω f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rw [show iteratedDeriv m
      (fun t : ℝ ↦ adelicThetaChar μ₁ ω f (c * (γ (posRealExp t) : IdeleClassGroup (𝓞 K) K))) =
      fun u : ℝ ↦ adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ m) f)
        (c * (γ (posRealExp u) : IdeleClassGroup (𝓞 K) K)) from
    funext fun u ↦ iteratedDeriv_adelicThetaChar_oneParamSubgroup μ₁ ω γ f c m u]
  exact fun u ↦ (hasDerivAt_adelicThetaChar_oneParamSubgroup μ₁ ω γ _ c u).differentiableAt

/-! ### 3. Packaged Uniformity, Modulated Splitting, Radial Schwartz, and Hardy–Sobolev -/

/-- **Uniform Estimates for One-Parameter Derivatives of `adelicThetaChar` as `‖c‖ → +∞`**:
for every bounded `B ⊆ AdelicSchwartz K`, every `γ : OneParamSubgroup K`, every `k : ℕ`,
and every `N : ℕ`, the `k`-th derivative along `γ` satisfies rapid decay as `‖c‖ → +∞`
uniformly for all `ω : NormOneChar K` and all `f ∈ B`. -/
theorem exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_of_one_le
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (γ : OneParamSubgroup K) (k : ℕ) {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∀ ω : NormOneChar K, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) →
        ‖adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicThetaChar_le_of_one_le μ₁
    (isBounded_oneParamDerivLM_pow_image γ k hB) N
  exact ⟨C, hC_pos, fun ω f hf c hc ↦ hC ω _ ⟨f, hf, rfl⟩ c hc⟩

/-- **Uniform Asymptotics for One-Parameter Derivatives of `adelicThetaChar` as `‖c‖ → 0`**:
for every bounded `B ⊆ AdelicSchwartz K`, every `γ : OneParamSubgroup K`, every `k : ℕ`,
and every `N : ℕ`, the `k`-th derivative along `γ` satisfies its asymptotic expansion as
`‖c‖ → 0` uniformly for all `ω : NormOneChar K` and all `f ∈ B`. -/
theorem exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_sub_asymptotic_le_of_le_one
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (γ : OneParamSubgroup K) (k : ℕ) {B : Set (AdelicSchwartz K)}
    (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∀ ω : NormOneChar K, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 →
        ‖adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c -
            ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * ((μ₁ Set.univ).toReal : ℂ) *
                adelicFourier ((oneParamDerivLM γ ^ k) f) 0 -
              ((μ₁ Set.univ).toReal : ℂ) * (oneParamDerivLM γ ^ k) f 0) *
              normOneCharDelta ω‖ ≤
          C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicThetaChar_sub_asymptotic_le_of_le_one μ₁
    (isBounded_oneParamDerivLM_pow_image γ k hB) N
  exact ⟨C, hC_pos, fun ω f hf c hc ↦ hC ω _ ⟨f, hf, rfl⟩ c hc⟩

/-- **Uniform exponential decay of one-parameter derivatives**:
when either `ω ≠ 1` or every `f ∈ B` satisfies `f 0 = 0 ∧ adelicFourier f 0 = 0`, for every
`γ : OneParamSubgroup K`, every `k : ℕ`, and every `N : ℕ`, there exists `C > 0` such that
`‖adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c‖ ≤ C * exp (-N * |log ‖c‖|)`
uniformly for all `f ∈ B` and all `c : IdeleClassGroup (𝓞 K) K`. -/
theorem exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_exp_neg
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (γ : OneParamSubgroup K) (k : ℕ)
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B)
    (hvan : (∀ f ∈ B, f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ‖adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c‖ ≤
        C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) := by
  have hvan' :
      (∀ g ∈ (oneParamDerivLM γ ^ k) '' B, g 0 = 0 ∧ adelicFourier g 0 = 0) ∨ ω ≠ 1 := by
    rcases hvan with hf0 | hωne
    · left
      rintro _ ⟨f, hf, rfl⟩
      rcases eq_or_ne k 0 with rfl | hk
      · simpa using hf0 f hf
      · refine ⟨oneParamDerivLM_pow_apply_zero γ k (Nat.pos_of_ne_zero hk) f, ?_⟩
        rw [adelicFourier_oneParamDerivLM_pow_zero, (hf0 f hf).2, mul_zero]
    · exact Or.inr hωne
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicThetaChar_le_exp_neg μ₁ ω
    (isBounded_oneParamDerivLM_pow_image γ k hB) hvan' N
  exact ⟨C, hC_pos, fun f hf c ↦ hC _ ⟨f, hf, rfl⟩ c⟩

/-- **Uniform exponential decay of positive-order one-parameter derivatives (`1 ≤ k`)**:
for `1 ≤ k`, `(oneParamDerivLM γ ^ k) f 0 = 0` holds automatically, so exponential decay of
`adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f)` requires only `adelicFourier f 0 = 0` for all
`f ∈ B` (when `ω = 1`) or `ω ≠ 1`. -/
theorem exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_exp_neg_of_one_le
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (γ : OneParamSubgroup K) {k : ℕ} (hk : 1 ≤ k)
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B)
    (hvan : (∀ f ∈ B, adelicFourier f 0 = 0) ∨ ω ≠ 1) (N : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
      ‖adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c‖ ≤
        C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) := by
  have hvan' :
      (∀ g ∈ (oneParamDerivLM γ ^ k) '' B, g 0 = 0 ∧ adelicFourier g 0 = 0) ∨ ω ≠ 1 := by
    rcases hvan with hf0 | hωne
    · left
      rintro _ ⟨f, hf, rfl⟩
      refine ⟨oneParamDerivLM_pow_apply_zero γ k
        (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)) f, ?_⟩
      rw [adelicFourier_oneParamDerivLM_pow_zero, hf0 f hf, mul_zero]
    · exact Or.inr hωne
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_exp_neg μ₁ ω
    γ 0 (isBounded_oneParamDerivLM_pow_image γ k hB) hvan' N
  refine ⟨C, hC_pos, fun f hf c ↦ ?_⟩
  have hCf := hC ((oneParamDerivLM γ ^ k) f) ⟨f, hf, rfl⟩ c
  rwa [pow_zero, one_apply_eq_self] at hCf

/-- **Packaged Uniformity with Logarithmic Threshold `T > 0`** for iterated one-parameter
derivatives `(oneParamDerivLM γ ^ k) f` of `adelicThetaChar` on any bounded subset
`B ⊆ AdelicSchwartz K`, uniform in `ω : NormOneChar K`. -/
theorem exists_uniform_adelicThetaChar_estimates_threshold
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (γ : OneParamSubgroup K) (k : ℕ)
    {B : Set (AdelicSchwartz K)} (hB : AdelicSchwartz.IsBounded B) (N : ℕ) :
    ∃ C > 0, ∃ T > 0,
      (∀ ω : NormOneChar K, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
        T < posRealLog (ideleClassNorm c) →
          ‖adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c‖ ≤
            C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ))) ∧
      (∀ ω : NormOneChar K, ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
        T < posRealLog (ideleClassNorm c⁻¹) →
          ‖adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c -
              ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * ((μ₁ Set.univ).toReal : ℂ) *
                  adelicFourier ((oneParamDerivLM γ ^ k) f) 0 -
                ((μ₁ Set.univ).toReal : ℂ) * (oneParamDerivLM γ ^ k) f 0) *
                normOneCharDelta ω‖ ≤
            C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N) ∧
      (∀ ω : NormOneChar K,
        (((∀ f ∈ B, (k = 0 → f 0 = 0) ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1) →
          ∀ f ∈ B, ∀ c : IdeleClassGroup (𝓞 K) K,
            T < |posRealLog (ideleClassNorm c)| →
              ‖adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c‖ ≤
                C * Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_of_one_le μ₁ γ k hB N
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_sub_asymptotic_le_of_le_one μ₁ γ k hB N
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, 1, zero_lt_one, ?_, ?_, ?_⟩
  · intro ω f hf c hT
    have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
    have hc : 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) := by
      have hlog : 0 ≤ Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) := by
        rw [← posRealLog_eq_realLog]
        linarith
      rw [← Real.exp_log hpos]
      exact Real.one_le_exp hlog
    exact (hC₁ ω f hf c hc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  · intro ω f hf c hT
    have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
    have hc : ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 := by
      have hlog : Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 0 := by
        rw [map_inv, posRealLog_inv] at hT
        rw [← posRealLog_eq_realLog]
        linarith
      rw [← Real.exp_log hpos]
      exact Real.exp_le_one_iff.mpr hlog
    exact (hC₂ ω f hf c hc).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hpos.le _))
  · intro ω hvan f hf c _
    have hpos : 0 < ((ideleClassNorm c : ℝ≥0) : ℝ) := coe_ideleClassNorm_pos c
    by_cases hc : 1 ≤ ((ideleClassNorm c : ℝ≥0) : ℝ)
    · have hlog_nn : 0 ≤ posRealLog (ideleClassNorm c) := by
        rw [posRealLog_eq_realLog]
        exact Real.log_nonneg hc
      have hexp : Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) =
          ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-(N : ℤ)) := by
        rw [abs_of_nonneg hlog_nn, posRealLog_eq_realLog, neg_mul, Real.exp_neg, Real.exp_nat_mul,
          Real.exp_log hpos, zpow_neg, zpow_natCast]
      rw [hexp]
      exact (hC₁ ω f hf c hc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
    · have hle : ((ideleClassNorm c : ℝ≥0) : ℝ) ≤ 1 := le_of_not_ge hc
      have hlog_np : posRealLog (ideleClassNorm c) ≤ 0 := by
        rw [posRealLog_eq_realLog]
        exact Real.log_nonpos hpos.le hle
      have hexp : Real.exp (-(N : ℝ) * |posRealLog (ideleClassNorm c)|) =
          ((ideleClassNorm c : ℝ≥0) : ℝ) ^ N := by
        rw [abs_of_nonpos hlog_np, posRealLog_eq_realLog,
          show -(N : ℝ) * -Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) =
              (N : ℝ) * Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) by ring,
          Real.exp_nat_mul, Real.exp_log hpos]
      have h0 : adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c -
          ((((ideleClassNorm c : ℝ≥0) : ℝ)⁻¹ : ℂ) * ((μ₁ Set.univ).toReal : ℂ) *
              adelicFourier ((oneParamDerivLM γ ^ k) f) 0 -
            ((μ₁ Set.univ).toReal : ℂ) * (oneParamDerivLM γ ^ k) f 0) *
            normOneCharDelta ω =
          adelicThetaChar μ₁ ω ((oneParamDerivLM γ ^ k) f) c := by
        rcases hvan with hf0 | hωne
        · rcases eq_or_ne k 0 with rfl | hk
          · have hf0_zero : f 0 = 0 := (hf0 f hf).1 rfl
            have hfhat0_zero : adelicFourier f 0 = 0 := (hf0 f hf).2
            rw [pow_zero, one_apply_eq_self, hf0_zero, hfhat0_zero]
            ring
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
            rw [oneParamDerivLM_pow_apply_zero γ k hk1 f,
              adelicFourier_oneParamDerivLM_pow_zero, (hf0 f hf).2, mul_zero]
            ring
        · rw [normOneCharDelta_of_ne_one hωne]; ring
      rw [hexp, ← h0]
      exact (hC₂ ω f hf c hle).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hpos.le _))

/-- The radial profile `u ↦ adelicThetaChar μ₁ ω f (radialIdeleClassSection K (exp u))` on `ℝ`,
representing `Φ_{K,ω}(f)` as a function of `u = log ‖c‖` along the canonical radial section. -/
def adelicThetaCharRadial (μ₁ : Measure (IdeleClassGroup.normOne K)) (ω : NormOneChar K)
    (f : AdelicSchwartz K) (u : ℝ) : ℂ :=
  adelicThetaChar μ₁ ω f (radialIdeleClassSection K (posRealExp u))

/-- Definitional expansion of `adelicThetaCharRadial`. -/
theorem adelicThetaCharRadial_def (μ₁ : Measure (IdeleClassGroup.normOne K)) (ω : NormOneChar K)
    (f : AdelicSchwartz K) (u : ℝ) :
    adelicThetaCharRadial μ₁ ω f u =
      adelicThetaChar μ₁ ω f (radialIdeleClassSection K (posRealExp u)) := by
  rw [adelicThetaCharRadial]

/-- Left-translation equivariance of `adelicThetaChar` evaluated on the modulated product
decomposition `h * radialIdeleClassSection K t`. -/
theorem adelicThetaChar_normOne_mul_radial
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K)
    (h : IdeleClassGroup.normOne K) (t : ℝ≥0ˣ) :
    adelicThetaChar μ₁ ω f (h.1 * radialIdeleClassSection K t) =
      ((ω h : ℂ)⁻¹) * adelicThetaChar μ₁ ω f (radialIdeleClassSection K t) :=
  adelicThetaChar_mul_left μ₁ ω f h (radialIdeleClassSection K t)

/-- Decomposition of `adelicThetaChar μ₁ ω f c` along the modulated splitting of `C_K` into
`C_K¹ × ℝ≥0ˣ`: `Φ_{K,ω}(f)(c) = ω(π₁ c)⁻¹ * adelicThetaCharRadial μ₁ ω f (log ‖c‖)`. -/
theorem adelicThetaChar_eq_inv_mul_adelicThetaCharRadial
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K) (c : IdeleClassGroup (𝓞 K) K) :
    adelicThetaChar μ₁ ω f c =
      ((ω (ideleClassNormOneProj K c) : ℂ)⁻¹) *
        adelicThetaCharRadial μ₁ ω f (posRealLog (ideleClassNorm c)) := by
  have hc : c = (ideleClassNormOneProj K c).1 *
      radialIdeleClassSection K (posRealExp (posRealLog (ideleClassNorm c))) := by
    rw [coe_ideleClassNormOneProj, ModulatedLCAGroup.coe_kerProdEquiv_fst, ideleClassModulated_norm,
      ideleClassModulated_sectionHom, posRealExp_posRealLog, inv_mul_cancel_right]
  conv_lhs => rw [hc]
  rw [adelicThetaChar_normOne_mul_radial, adelicThetaCharRadial_def]

/-- **Exponential decay of all derivatives of `adelicThetaCharRadial`**:
when either `f 0 = 0 ∧ adelicFourier f 0 = 0` or `ω ≠ 1`, every derivative
`iteratedDeriv k (adelicThetaCharRadial μ₁ ω f)` decays faster than `exp (-N * |u|)`. -/
theorem exists_norm_iteratedDeriv_adelicThetaCharRadial_le_exp_neg
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K)
    (hvan : (f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1) (k N : ℕ) :
    ∃ C > 0, ∀ u : ℝ,
      ‖iteratedDeriv k (adelicThetaCharRadial μ₁ ω f) u‖ ≤
        C * Real.exp (-(N : ℝ) * |u|) := by
  have hvan' : (∀ g ∈ ({f} : Set (AdelicSchwartz K)), g 0 = 0 ∧ adelicFourier g 0 = 0) ∨ ω ≠ 1 :=
    hvan.imp (fun h g hg ↦ by rwa [Set.mem_singleton_iff.mp hg]) id
  obtain ⟨C, hC_pos, hC⟩ := exists_uniform_norm_adelicThetaChar_oneParamDeriv_pow_le_exp_neg μ₁ ω
    (radialIdele K) k (AdelicSchwartz.isBounded_singleton f) hvan' N
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hfun : adelicThetaCharRadial μ₁ ω f =
      fun t : ℝ ↦ adelicThetaChar μ₁ ω f
        (1 * ((radialIdele K) (posRealExp t) : IdeleClassGroup (𝓞 K) K)) := by
    ext t
    rw [adelicThetaCharRadial_def, one_mul, radialIdeleClassSection_apply]
  rw [hfun, iteratedDeriv_adelicThetaChar_oneParamSubgroup, one_mul,
    ← radialIdeleClassSection_apply]
  have hlog : posRealLog (ideleClassNorm (radialIdeleClassSection K (posRealExp u))) = u := by
    rw [ideleClassNorm_radialIdeleClassSection, posRealLog_posRealExp]
  simpa only [hlog] using hC f rfl (radialIdeleClassSection K (posRealExp u))

private lemma pow_abs_mul_exp_neg_le (k : ℕ) (u : ℝ) :
    |u| ^ k * Real.exp (-|u|) ≤ (k.factorial : ℝ) := by
  have h1 : |u| ^ k / (k.factorial : ℝ) ≤ Real.exp |u| :=
    Real.pow_div_factorial_le_exp |u| (abs_nonneg u) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2 : |u| ^ k ≤ (k.factorial : ℝ) * Real.exp |u| := by
    simpa only [mul_comm] using (div_le_iff₀ hfac).mp h1
  calc |u| ^ k * Real.exp (-|u|)
      ≤ ((k.factorial : ℝ) * Real.exp |u|) * Real.exp (-|u|) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * (Real.exp |u| * Real.exp (-|u|)) := by ring
    _ = (k.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Real Schwartz Function Along `log ‖c‖`**:
when either `f 0 = 0 ∧ adelicFourier f 0 = 0` or `ω ≠ 1`, the radial profile
`u ↦ adelicThetaChar μ₁ ω f (radialIdeleClassSection K (exp u))` belongs to the Schwartz space
`𝓢(ℝ, ℂ)`. -/
def adelicThetaCharRadialSchwartz
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K)
    (hvan : (f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1) : 𝓢(ℝ, ℂ) where
  toFun := adelicThetaCharRadial μ₁ ω f
  smooth' := by
    have hfun : adelicThetaCharRadial μ₁ ω f =
        fun t : ℝ ↦ adelicThetaChar μ₁ ω f
          (1 * ((radialIdele K) (posRealExp t) : IdeleClassGroup (𝓞 K) K)) := by
      ext t
      rw [adelicThetaCharRadial_def, one_mul, radialIdeleClassSection_apply]
    rw [hfun]
    exact contDiff_adelicThetaChar_oneParamSubgroup μ₁ ω (radialIdele K) f 1
  decay' k n := by
    obtain ⟨C, hC_pos, hC⟩ :=
      exists_norm_iteratedDeriv_adelicThetaCharRadial_le_exp_neg μ₁ ω f hvan n 1
    refine ⟨C * (k.factorial : ℝ), fun u ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hcu := hC u
    rw [Nat.cast_one, neg_one_mul] at hcu
    calc |u| ^ k * ‖iteratedDeriv n (adelicThetaCharRadial μ₁ ω f) u‖
        ≤ |u| ^ k * (C * Real.exp (-|u|)) :=
          mul_le_mul_of_nonneg_left hcu (pow_nonneg (abs_nonneg u) k)
      _ = C * (|u| ^ k * Real.exp (-|u|)) := by ring
      _ ≤ C * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left (pow_abs_mul_exp_neg_le k u) hC_pos.le

/-- Pointwise evaluation of the radial Schwartz function `adelicThetaCharRadialSchwartz`. -/
@[simp]
theorem adelicThetaCharRadialSchwartz_apply
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K)
    (hvan : (f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1) (u : ℝ) :
    adelicThetaCharRadialSchwartz μ₁ ω f hvan u =
      adelicThetaChar μ₁ ω f (radialIdeleClassSection K (posRealExp u)) := by
  have h1 : adelicThetaCharRadialSchwartz μ₁ ω f hvan u = adelicThetaCharRadial μ₁ ω f u := by
    rw [adelicThetaCharRadialSchwartz]
    rfl
  rw [h1, adelicThetaCharRadial_def]

/-- Multiplying `adelicThetaChar μ₁ ω f c` by the canonical unitary extension
`normOneCharExtendToUnitary ω c` expresses `ω · Φ_{K,ω}(f)` directly as the radial Schwartz
function `adelicThetaCharRadialSchwartz μ₁ ω f hvan` evaluated at `log ‖c‖`. -/
theorem normOneCharExtendToUnitary_mul_adelicThetaChar
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K)
    (hvan : (f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1) (c : IdeleClassGroup (𝓞 K) K) :
    (normOneCharExtendToUnitary ω c : ℂ) * adelicThetaChar μ₁ ω f c =
      adelicThetaCharRadialSchwartz μ₁ ω f hvan (posRealLog (ideleClassNorm c)) := by
  rw [normOneCharExtendToUnitary_def, adelicThetaChar_eq_inv_mul_adelicThetaCharRadial μ₁ ω f c,
    adelicThetaCharRadialSchwartz_apply, ← adelicThetaCharRadial_def, ← mul_assoc]
  have hunit : (ω (ideleClassNormOneProj K c) : ℂ) *
      ((ω (ideleClassNormOneProj K c) : ℂ)⁻¹) = 1 :=
    mul_inv_cancel₀ (Circle.coe_ne_zero _)
  rw [hunit, one_mul]

/-- **Hardy–Sobolev Membership for `adelicTheta`**:
when `f ∈ AdelicSchwartz.vanishingSubmodule K`, `adelicTheta f` belongs to every weighted `L²`
Hardy–Sobolev space `W_{[-α,α]}^{s,2}(IdeleClassGroup (𝓞 K) K)` (`α ≥ 0`, `s : ℝ`) with respect
to any Haar measure `μ` on `IdeleClassGroup (𝓞 K) K`. -/
theorem memLp_hardySobolev_adelicTheta
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    {f : AdelicSchwartz K} (hf : f ∈ AdelicSchwartz.vanishingSubmodule K)
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    MemLp (adelicTheta f) 2 (hardySobolevMeasure (ideleClassModulated K) μ α s) := by
  rw [mem_vanishingSubmodule_iff] at hf
  refine memLp_hardySobolev_of_forall_exp_decay (ideleClassModulated K) μ
    (continuous_adelicTheta f).aestronglyMeasurable ?_ hα s
  intro N
  simpa only [ModulatedLCAGroup.logNorm_def, ideleClassModulated_norm] using
    exists_norm_adelicTheta_le_exp_neg f hf.1 hf.2 N

/-- **Hardy–Sobolev Membership for `adelicThetaChar`**:
when either `f ∈ AdelicSchwartz.vanishingSubmodule K` or `ω ≠ 1`, the `ω`-homogeneous global
adelic theta function `adelicThetaChar μ₁ ω f` belongs to every weighted `L²` Hardy–Sobolev space
`W_{[-α,α]}^{s,2}(IdeleClassGroup (𝓞 K) K)` (`α ≥ 0`, `s : ℝ`) with respect to any Haar measure
`μ` on `IdeleClassGroup (𝓞 K) K`. -/
theorem memLp_hardySobolev_adelicThetaChar
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K)
    (hvan : f ∈ AdelicSchwartz.vanishingSubmodule K ∨ ω ≠ 1)
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    MemLp (adelicThetaChar μ₁ ω f) 2 (hardySobolevMeasure (ideleClassModulated K) μ α s) := by
  have hvan' : (f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1 :=
    hvan.imp mem_vanishingSubmodule_iff.mp id
  refine memLp_hardySobolev_of_forall_exp_decay (ideleClassModulated K) μ
    (continuous_adelicThetaChar μ₁ ω f).aestronglyMeasurable ?_ hα s
  intro N
  simpa only [ModulatedLCAGroup.logNorm_def, ideleClassModulated_norm] using
    exists_norm_adelicThetaChar_le_exp_neg μ₁ ω f hvan' N

/-- **Smooth Hardy–Sobolev Membership for `adelicThetaChar`**. -/
theorem memLp_hardySobolevSmooth_adelicThetaChar
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    (ω : NormOneChar K) (f : AdelicSchwartz K)
    (hvan : f ∈ AdelicSchwartz.vanishingSubmodule K ∨ ω ≠ 1)
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    MemLp (adelicThetaChar μ₁ ω f) 2
      (hardySobolevSmoothMeasure (ideleClassModulated K) μ α s) := by
  have hvan' : (f 0 = 0 ∧ adelicFourier f 0 = 0) ∨ ω ≠ 1 :=
    hvan.imp mem_vanishingSubmodule_iff.mp id
  refine memLp_hardySobolevSmooth_of_forall_exp_decay (ideleClassModulated K) μ
    (continuous_adelicThetaChar μ₁ ω f).aestronglyMeasurable ?_ hα s
  intro N
  simpa only [ModulatedLCAGroup.logNorm_def, ideleClassModulated_norm] using
    exists_norm_adelicThetaChar_le_exp_neg μ₁ ω f hvan' N

end EstimatesII

/-! ### 4. Non-Vacuity Witnesses for `adelicThetaChar` and Hardy–Sobolev Images -/

section NonVacuity

variable {K : Type*} [Field K] [NumberField K]

/-- For every number field `K` and every Haar measure `μ₁` on `C_K¹`, the trivial-character
average `adelicThetaChar μ₁ 1 (adelicGaussian K)` is nonzero. -/
theorem adelicThetaChar_one_adelicGaussian_ne_zero
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure] :
    adelicThetaChar μ₁ 1 (adelicGaussian K) ≠ 0 := by
  have hre_pos : 0 < (adelicThetaChar μ₁ 1 (adelicGaussian K) 1).re := by
    rw [adelicThetaChar_def]
    have hre : (∫ h : IdeleClassGroup.normOne K,
          adelicTheta (adelicGaussian K) (h.1 * 1) * ((1 : NormOneChar K) h : ℂ) ∂μ₁).re =
        ∫ h : IdeleClassGroup.normOne K,
          (adelicTheta (adelicGaussian K) (h.1 * 1) * ((1 : NormOneChar K) h : ℂ)).re ∂μ₁ :=
      (Complex.reCLM.integral_comp_comm
        (integrable_adelicThetaChar_integrand μ₁ 1 (adelicGaussian K) 1)).symm
    rw [hre]
    have hpt_nonneg : ∀ h : IdeleClassGroup.normOne K,
        0 ≤ (adelicTheta (adelicGaussian K) (h.1 * 1) * ((1 : NormOneChar K) h : ℂ)).re := by
      intro h
      have h1 : ((1 : NormOneChar K) h : ℂ) = 1 := rfl
      rw [mul_one, h1, mul_one]
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective h.1
      rw [← hg, adelicTheta_mk, adelicThetaIdele_def]
      have hsum := summable_adelicThetaIdele (adelicGaussian K) g
      have hre_sum : (∑' x : Kˣ, adelicGaussian K
            (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K))).re =
          ∑' x : Kˣ, (adelicGaussian K
            (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K))).re :=
        Complex.reCLM.map_tsum hsum
      rw [hre_sum]
      refine tsum_nonneg fun x ↦ ?_
      rw [adelicGaussian_apply]
      by_cases hx : (algebraMap K (AdeleRing (𝓞 K) K) (x : K) * (g : AdeleRing (𝓞 K) K)).2 ∈
          (finiteIdealSubgroup K 1 : Set (FiniteAdeleRing (𝓞 K) K))
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        exact (TauCeti.LFunctions.archGaussian_re_pos 1 _).le
      · rw [Set.indicator_of_notMem hx, mul_zero, Complex.zero_re]
    have h1_pos : 0 < (adelicTheta (adelicGaussian K)
        ((1 : IdeleClassGroup.normOne K).1 * 1) *
          ((1 : NormOneChar K) 1 : ℂ)).re := by
      have h1val : ((1 : NormOneChar K) 1 : ℂ) = 1 := rfl
      have h1eq : (1 : IdeleClassGroup.normOne K).1 * 1 = radialIdeleClassSection K 1 := by
        rw [OneMemClass.coe_one, mul_one, map_one]
      rw [h1val, mul_one, h1eq]
      exact adelicTheta_adelicGaussian_radial_re_pos (K := K) 1
    have hcont_re : Continuous (fun h : IdeleClassGroup.normOne K ↦
        (adelicTheta (adelicGaussian K) (h.1 * 1) * ((1 : NormOneChar K) h : ℂ)).re) :=
      Complex.continuous_re.comp (continuous_adelicThetaChar_integrand 1 (adelicGaussian K) 1)
    have hInt_re : Integrable (fun h : IdeleClassGroup.normOne K ↦
        (adelicTheta (adelicGaussian K) (h.1 * 1) * ((1 : NormOneChar K) h : ℂ)).re) μ₁ :=
      hcont_re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_pos_iff_support_of_nonneg hpt_nonneg hInt_re]
    have hopen : IsOpen {h : IdeleClassGroup.normOne K |
        0 < (adelicTheta (adelicGaussian K) (h.1 * 1) * ((1 : NormOneChar K) h : ℂ)).re} :=
      isOpen_lt continuous_const hcont_re
    have hsub : {h : IdeleClassGroup.normOne K |
          0 < (adelicTheta (adelicGaussian K) (h.1 * 1) * ((1 : NormOneChar K) h : ℂ)).re} ⊆
        Function.support (fun h : IdeleClassGroup.normOne K ↦
          (adelicTheta (adelicGaussian K) (h.1 * 1) * ((1 : NormOneChar K) h : ℂ)).re) :=
      fun _ hpos ↦ ne_of_gt hpos
    exact lt_of_lt_of_le (hopen.measure_pos μ₁ ⟨1, h1_pos⟩) (measure_mono hsub)
  intro h0
  rw [h0, Pi.zero_apply, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- For every number field `K` and every Haar measure `μ₁` on `C_K¹`, the trivial-character
average of the vanishing Gaussian `adelicVanishingGaussian K` is nonzero (so the vanishing
Hardy–Sobolev theta image is nontrivial). -/
theorem adelicThetaChar_one_adelicVanishingGaussian_ne_zero
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure] :
    adelicThetaChar μ₁ 1 (adelicVanishingGaussian K) ≠ 0 := by
  intro h0
  let F : ℝ → ℂ := adelicThetaCharRadial μ₁ 1 (adelicGaussian K)
  have hF_deriv (u : ℝ) :
      HasDerivAt F (adelicThetaCharRadial μ₁ 1 (oneParamDeriv (radialIdele K) (adelicGaussian K)) u)
        u := by
    have h := hasDerivAt_adelicThetaChar_oneParamSubgroup μ₁ 1 (radialIdele K)
      (adelicGaussian K) 1 u
    have hfun : (fun t : ℝ ↦ adelicThetaChar μ₁ 1 (adelicGaussian K)
          (1 * ((radialIdele K) (posRealExp t) : IdeleClassGroup (𝓞 K) K))) = F := by
      ext t
      rw [one_mul, ← radialIdeleClassSection_apply]
      rfl
    rw [hfun, one_mul, ← radialIdeleClassSection_apply] at h
    exact h
  have hF'_deriv (u : ℝ) :
      HasDerivAt (adelicThetaCharRadial μ₁ 1 (oneParamDeriv (radialIdele K) (adelicGaussian K)))
        (adelicThetaCharRadial μ₁ 1
          (oneParamDeriv (radialIdele K) (oneParamDeriv (radialIdele K) (adelicGaussian K))) u)
        u := by
    have h := hasDerivAt_adelicThetaChar_oneParamSubgroup μ₁ 1 (radialIdele K)
      (oneParamDeriv (radialIdele K) (adelicGaussian K)) 1 u
    have hfun : (fun t : ℝ ↦ adelicThetaChar μ₁ 1 (oneParamDeriv (radialIdele K) (adelicGaussian K))
          (1 * ((radialIdele K) (posRealExp t) : IdeleClassGroup (𝓞 K) K))) =
        adelicThetaCharRadial μ₁ 1 (oneParamDeriv (radialIdele K) (adelicGaussian K)) := by
      ext t
      rw [one_mul, ← radialIdeleClassSection_apply]
      rfl
    rw [hfun, one_mul, ← radialIdeleClassSection_apply] at h
    exact h
  let G : ℝ → ℂ := fun u ↦
    F u + adelicThetaCharRadial μ₁ 1 (oneParamDeriv (radialIdele K) (adelicGaussian K)) u
  have hG_deriv (u : ℝ) : HasDerivAt G 0 u := by
    have hadd := (hF_deriv u).add (hF'_deriv u)
    have hsum0 : adelicThetaCharRadial μ₁ 1 (oneParamDeriv (radialIdele K) (adelicGaussian K)) u +
        adelicThetaCharRadial μ₁ 1
          (oneParamDeriv (radialIdele K) (oneParamDeriv (radialIdele K) (adelicGaussian K))) u =
        0 := by
      have hval := congrFun h0 (radialIdeleClassSection K (posRealExp u))
      rw [Pi.zero_apply] at hval
      rw [← hval, adelicVanishingGaussian_def, radialVanishingOperator_apply, adelicThetaChar_add,
        Pi.add_apply]
      rfl
    rwa [hsum0] at hadd
  have hG_const : ∀ u : ℝ, G u = G 0 := fun u ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hG_deriv x).differentiableAt)
      (fun x ↦ (hG_deriv x).deriv) u 0
  have hG_zero : ∀ u : ℝ, G u = 0 := by
    obtain ⟨C₁, _, hC₁⟩ := exists_norm_adelicThetaChar_le_of_one_le μ₁ 1 (adelicGaussian K) 1
    obtain ⟨C₂, _, hC₂⟩ := exists_norm_adelicThetaChar_le_of_one_le μ₁ 1
      (oneParamDeriv (radialIdele K) (adelicGaussian K)) 1
    have hG0 : G 0 = 0 := by
      have hle (u : ℝ) (hu : 0 ≤ u) : ‖G 0‖ ≤ (C₁ + C₂) * Real.exp (-u) := by
        rw [← hG_const u]
        have hnorm : ((ideleClassNorm (radialIdeleClassSection K (posRealExp u)) : ℝ≥0) : ℝ) =
            Real.exp u := by
          rw [ideleClassNorm_radialIdeleClassSection, coe_posRealExp]
        have h1le :
            1 ≤ ((ideleClassNorm (radialIdeleClassSection K (posRealExp u)) : ℝ≥0) : ℝ) := by
          rw [hnorm]; exact Real.one_le_exp hu
        have hb1 := hC₁ (radialIdeleClassSection K (posRealExp u)) h1le
        have hb2 := hC₂ (radialIdeleClassSection K (posRealExp u)) h1le
        rw [hnorm, Nat.cast_one, zpow_neg_one, ← Real.exp_neg] at hb1 hb2
        calc ‖G u‖ ≤ ‖F u‖ + ‖adelicThetaCharRadial μ₁ 1
              (oneParamDeriv (radialIdele K) (adelicGaussian K)) u‖ := norm_add_le _ _
          _ ≤ C₁ * Real.exp (-u) + C₂ * Real.exp (-u) := add_le_add hb1 hb2
          _ = (C₁ + C₂) * Real.exp (-u) := by ring
      have htend : Tendsto (fun u : ℝ ↦ (C₁ + C₂) * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (C₁ + C₂)
      have hnorm0 : ‖G 0‖ ≤ 0 :=
        ge_of_tendsto htend (eventually_ge_atTop (0 : ℝ) |>.mono fun u hu ↦ hle u hu)
      exact norm_le_zero_iff.mp hnorm0
    intro u
    rw [hG_const u, hG0]
  let H : ℝ → ℂ := fun u ↦ (Real.exp u : ℂ) * F u
  have hH_deriv (u : ℝ) : HasDerivAt H 0 u := by
    have hexp : HasDerivAt (fun t : ℝ ↦ (Real.exp t : ℂ)) (Real.exp u : ℂ) u :=
      (Real.hasDerivAt_exp u).ofReal_comp
    have hprod := hexp.mul (hF_deriv u)
    have hzero : (Real.exp u : ℂ) * F u + (Real.exp u : ℂ) *
        adelicThetaCharRadial μ₁ 1
          (oneParamDeriv (radialIdele K) (adelicGaussian K)) u = 0 := by
      rw [← mul_add]
      change (Real.exp u : ℂ) * G u = 0
      rw [hG_zero u, mul_zero]
    rwa [hzero] at hprod
  have hH_const : ∀ u : ℝ, H u = H 0 := fun u ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hH_deriv x).differentiableAt)
      (fun x ↦ (hH_deriv x).deriv) u 0
  obtain ⟨C, _, hC⟩ := exists_norm_adelicThetaChar_le_of_one_le μ₁ 1 (adelicGaussian K) 2
  have hH0 : H 0 = 0 := by
    have hle (u : ℝ) (hu : 0 ≤ u) : ‖H 0‖ ≤ C * Real.exp (-u) := by
      rw [← hH_const u]
      dsimp only [H]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
      have hnorm : ((ideleClassNorm (radialIdeleClassSection K (posRealExp u)) : ℝ≥0) : ℝ) =
          Real.exp u := by
        rw [ideleClassNorm_radialIdeleClassSection, coe_posRealExp]
      have h1le :
          1 ≤ ((ideleClassNorm (radialIdeleClassSection K (posRealExp u)) : ℝ≥0) : ℝ) := by
        rw [hnorm]; exact Real.one_le_exp hu
      have hb := hC (radialIdeleClassSection K (posRealExp u)) h1le
      rw [hnorm, zpow_neg, zpow_natCast] at hb
      calc Real.exp u * ‖F u‖
          ≤ Real.exp u * (C * (Real.exp u ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos u).le
        _ = C * Real.exp (-u) := by
            rw [Real.exp_neg, sq]
            field_simp [(Real.exp_pos u).ne']
    have htend : Tendsto (fun u : ℝ ↦ C * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    exact norm_le_zero_iff.mp
      (ge_of_tendsto htend (eventually_ge_atTop (0 : ℝ) |>.mono fun u hu ↦ hle u hu))
  apply adelicThetaChar_one_adelicGaussian_ne_zero (K := K) μ₁
  ext c
  let u : ℝ := posRealLog (ideleClassNorm c)
  let h : IdeleClassGroup.normOne K :=
    ⟨c * (radialIdeleClassSection K (ideleClassNorm c))⁻¹, by
      rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv,
        ideleClassNorm_radialIdeleClassSection, mul_inv_cancel]⟩
  have hc_eq : c = h.1 * radialIdeleClassSection K (posRealExp u) := by
    dsimp only [h, u]
    rw [posRealExp_posRealLog]
    group
  have h1val : ((1 : NormOneChar K) h : ℂ) = 1 := rfl
  rw [hc_eq, adelicThetaChar_mul_left, h1val, inv_one, one_mul, Pi.zero_apply]
  have hHu : H u = 0 := by rw [hH_const u, hH0]
  have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  exact (mul_eq_zero.mp hHu).resolve_left hexp_ne

/-- For every number field `K`, every Haar measure `μ` on `IdeleClassGroup (𝓞 K) K`, every
Haar measure `μ₁` on `IdeleClassGroup.normOne K`, and all Hardy–Sobolev parameters `α ≥ 0`
and `s : ℝ`, `adelicVanishingGaussian K ∈ AdelicSchwartz.vanishingSubmodule K` yields a nonzero
theta function `adelicThetaChar μ₁ 1 f ≠ 0` representing a nonzero element of
`HardySobolevSpace (ideleClassModulated K) μ α s`. -/
theorem exists_nonzero_memLp_hardySobolev_adelicThetaChar
    (μ : Measure (IdeleClassGroup (𝓞 K) K)) [μ.IsHaarMeasure]
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [μ₁.IsHaarMeasure]
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    ∃ f ∈ AdelicSchwartz.vanishingSubmodule K,
      ∃ hmem : MemLp (adelicThetaChar μ₁ 1 f) 2
        (hardySobolevMeasure (ideleClassModulated K) μ α s),
      adelicThetaChar μ₁ 1 f ≠ 0 ∧ hardySobolevOfMemLp hmem ≠ 0 := by
  refine ⟨adelicVanishingGaussian K, adelicVanishingGaussian_mem_vanishingSubmodule (K := K), ?_⟩
  have hmem := memLp_hardySobolev_adelicThetaChar μ μ₁ 1 (adelicVanishingGaussian K)
    (Or.inl (adelicVanishingGaussian_mem_vanishingSubmodule (K := K))) hα s
  have hne : adelicThetaChar μ₁ 1 (adelicVanishingGaussian K) ≠ 0 :=
    adelicThetaChar_one_adelicVanishingGaussian_ne_zero μ₁
  exact ⟨hmem, hne, hardySobolevOfMemLp_ne_zero_of_continuous (ideleClassModulated K) μ
    (continuous_adelicThetaChar μ₁ 1 (adelicVanishingGaussian K)) hne hmem⟩

end NonVacuity

end NumberField.AdelicTheta.Global
