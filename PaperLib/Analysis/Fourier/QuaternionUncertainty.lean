module

public import PaperLib.Analysis.Fourier.QuaternionCalculus
public import PaperLib.Analysis.Fourier.Uncertainty.BecknerLog
public import PaperLib.Analysis.Fourier.Uncertainty.Hardy
public import PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous

/-!
# Quaternionic Uncertainty Principles and Endpoint `L^p` Interpolation

This module establishes the three fundamental uncertainty principles for the two-sided
quaternion Fourier transform `Quaternion.twoSidedQFT` on `EuclideanSpace ℝ (Fin 2)` together with
sharp `(2, 2) → (2, ∞) → (2, p)` endpoint interpolation for `ℍ`-valued operators:

* `Quaternion.eLpNorm_le_rpow_mul_rpow_of_two_infty`: sharp `L² → L^p` (`2 ≤ p ≤ ∞`)
  interpolation from `(2, 2)` and `(2, ∞)` bounds for `ℍ`-valued maps.
* `Quaternion.heisenberg_uncertainty_twoSidedQFT` and
  `Quaternion.heisenberg_uncertainty_twoSidedQFT_schwartz`: the two-dimensional quaternionic
  Heisenberg–Pauli–Weyl uncertainty principle.
* `SchwartzMap.beckner_logarithmic_uncertainty_quat_finTwo` and
  `SchwartzMap.beckner_log_quat_gaussian_lt_at_one`: Beckner's sharp logarithmic uncertainty
  principle on `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)` and its Gaussian sharpness witness.
* `Quaternion.hardy_uncertainty_twoSidedQFT_gt`, `Quaternion.hardy_uncertainty_twoSidedQFT_eq`,
  and `Quaternion.exists_hardy_uncertainty_twoSidedQFT_lt`: Hardy's three-regime Gaussian
  uncertainty principle for `Quaternion.twoSidedQFT`.

## Main declarations

* `Quaternion.eLpNorm_le_rpow_mul_rpow_of_two_infty`: `(2, 2) + (2, ∞) ⟹ (2, p)` interpolation.
* `Quaternion.heisenberg_uncertainty_twoSidedQFT`,
  `Quaternion.heisenberg_uncertainty_twoSidedQFT_schwartz`: quaternionic Heisenberg–Weyl UP.
* `SchwartzMap.beckner_logarithmic_uncertainty_quat_finTwo`,
  `SchwartzMap.beckner_log_quat_gaussian_lt_at_one`: quaternionic Beckner logarithmic UP.
* `Quaternion.hardy_uncertainty_twoSidedQFT_gt`, `Quaternion.hardy_uncertainty_twoSidedQFT_eq`,
  `Quaternion.exists_hardy_uncertainty_twoSidedQFT_lt`: quaternionic Hardy UP (all 3 regimes).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion FourierTransform RealInnerProductSpace SchwartzMap ENNReal

namespace Quaternion

private lemma eq_of_split_eq' {q₁ q₂ : ℍ}
    (hp : splitPlusCLM q₁ = splitPlusCLM q₂) (hm : splitMinusCLM q₁ = splitMinusCLM q₂) :
    q₁ = q₂ := by
  rw [eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus q₁,
    eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus q₂, hp, hm]

/-! ### 1. Sharp `(2, 2) → (2, ∞) → (2, p)` interpolation for `ℍ`-valued maps -/

private lemma eLpNorm_le_eLpNorm_two_rpow_mul_top_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℍ} (hg : AEStronglyMeasurable g μ)
    {p : ℝ≥0∞} (hp2 : 2 < p) (hptop : p ≠ ∞) :
    eLpNorm g p μ ≤
      eLpNorm g 2 μ ^ (2 / p.toReal) * eLpNorm g ∞ μ ^ (1 - 2 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp2).ne'
  set r : ℝ := p.toReal
  have hr2 : 2 < r := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [← h2]
    exact (ENNReal.toReal_lt_toReal (by simp) hptop).2 hp2
  have hr0 : 0 < r := zero_lt_two.trans hr2
  have hae : ∀ᵐ ω ∂μ, ‖g ω‖ₑ ≤ eLpNorm g ∞ μ := by
    rw [eLpNorm_exponent_top]
    · exact ae_le_eLpNormEssSup (f := g) (μ := μ)
    · exact hg
  have hint_mono : (∫⁻ ω, ‖g ω‖ₑ ^ r ∂μ) ≤
      eLpNorm g ∞ μ ^ (r - 2) * ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [← lintegral_const_mul'']
    · refine lintegral_mono_ae (hae.mono fun ω hω ↦ ?_)
      have hsplit : ‖g ω‖ₑ ^ r = ‖g ω‖ₑ ^ (r - 2) * ‖g ω‖ₑ ^ (2 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_two, sub_add_cancel]
      rw [hsplit]
      gcongr
    · exact (hg.eNorm).pow_const (2 : ℝ)
  have heLp_p : eLpNorm g p μ = (∫⁻ ω, ‖g ω‖ₑ ^ r ∂μ) ^ (1 / r) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg
  have heLp_2 : eLpNorm g 2 μ = (∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by simp) hg]
    norm_num
  rw [heLp_p, heLp_2]
  calc (∫⁻ ω, ‖g ω‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ (eLpNorm g ∞ μ ^ (r - 2) * ∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hint_mono (by positivity)
    _ = (eLpNorm g ∞ μ ^ (r - 2)) ^ (1 / r) * (∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / r) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ((∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 / r) *
          eLpNorm g ∞ μ ^ (1 - 2 / r) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
        congr 1
        · congr 1; field_simp [hr0.ne']
        · congr 1; field_simp [hr0.ne']

/-- **Sharp `(2, 2) → (2, ∞) → (2, p)` endpoint interpolation for `ℍ`-valued operators**:
if `g : Ω → ℍ` satisfies `eLpNorm g 2 μ ≤ M₂ * B` and `eLpNorm g ∞ μ ≤ M_inf * B`, then for every
exponent `p ∈ [2, ∞]`, `eLpNorm g p μ ≤ M₂ ^ (2 / p.toReal) * M_inf ^ (1 - 2 / p.toReal) * B`. -/
theorem eLpNorm_le_rpow_mul_rpow_of_two_infty {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℍ} (hg : AEStronglyMeasurable g μ)
    {M₂ M_inf : ℝ} (hM₂ : 0 ≤ M₂) (hM_inf : 0 ≤ M_inf) {B : ℝ≥0∞}
    (h2 : eLpNorm g 2 μ ≤ ENNReal.ofReal M₂ * B)
    (hinf : eLpNorm g ∞ μ ≤ ENNReal.ofReal M_inf * B)
    {p : ℝ≥0∞} (hp : 2 ≤ p) :
    eLpNorm g p μ ≤
      ENNReal.ofReal (M₂ ^ (2 / p.toReal) * M_inf ^ (1 - 2 / p.toReal)) * B := by
  rcases hp.eq_or_lt with rfl | hp2
  · have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2r, div_self two_ne_zero, sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
    exact h2
  rcases eq_or_ne p ∞ with rfl | hptop
  · simp only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_zero, Real.rpow_one, one_mul]
    exact hinf
  set r : ℝ := p.toReal
  have hr2 : 2 < r := by
    have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [← h2r]
    exact (ENNReal.toReal_lt_toReal (by simp) hptop).2 hp2
  have hr0 : 0 < r := zero_lt_two.trans hr2
  have ha_nonneg : 0 ≤ 2 / r := by positivity
  have hb_nonneg : 0 ≤ 1 - 2 / r := by
    rw [sub_nonneg, div_le_one hr0]; exact hr2.le
  calc eLpNorm g p μ
      ≤ eLpNorm g 2 μ ^ (2 / r) * eLpNorm g ∞ μ ^ (1 - 2 / r) :=
        eLpNorm_le_eLpNorm_two_rpow_mul_top_rpow hg hp2 hptop
    _ ≤ (ENNReal.ofReal M₂ * B) ^ (2 / r) * (ENNReal.ofReal M_inf * B) ^ (1 - 2 / r) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h2 ha_nonneg) (ENNReal.rpow_le_rpow hinf hb_nonneg)
    _ = (ENNReal.ofReal M₂ ^ (2 / r) * ENNReal.ofReal M_inf ^ (1 - 2 / r)) *
          (B ^ (2 / r) * B ^ (1 - 2 / r)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha_nonneg, ENNReal.mul_rpow_of_nonneg _ _ hb_nonneg]
        ring
    _ = ENNReal.ofReal (M₂ ^ (2 / r) * M_inf ^ (1 - 2 / r)) * B := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM₂ ha_nonneg,
          ENNReal.ofReal_rpow_of_nonneg hM_inf hb_nonneg,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hM₂ _),
          ← ENNReal.rpow_add_of_nonneg _ _ ha_nonneg hb_nonneg, add_sub_cancel, ENNReal.rpow_one]

/-! ### 2. Two-dimensional quaternionic Heisenberg–Pauli–Weyl uncertainty principle -/

private lemma norm_splitPlusCLM_le (q : ℍ) : ‖splitPlusCLM q‖ ≤ ‖q‖ := by
  have h := norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq q
  nlinarith [norm_nonneg q, norm_nonneg (splitPlusCLM q), norm_nonneg (splitMinusCLM q)]

private lemma norm_splitMinusCLM_le (q : ℍ) : ‖splitMinusCLM q‖ ≤ ‖q‖ := by
  have h := norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq q
  nlinarith [norm_nonneg q, norm_nonneg (splitPlusCLM q), norm_nonneg (splitMinusCLM q)]

private lemma norm_coord_sq_le_norm_sq (x : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) :
    x l ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases l <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    simp only [Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma integrable_coord_sq_mul_split_sq {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (S : ℍ →L[ℝ] ℂ) (hS : ∀ q : ℍ, ‖S q‖ ≤ ‖q‖) (l : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪x - 0, EuclideanSpace.single l (1 : ℝ)⟫ ^ 2 * ‖S (f x)‖ ^ 2) volume := by
  refine hx.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ S (f x)) volume :=
      S.continuous.comp_aestronglyMeasurable hf_meas
    fun_prop
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), sub_zero]
    have hinner : ⟪x, EuclideanSpace.single l (1 : ℝ)⟫ = x l := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases l <;> simp
    rw [hinner]
    exact mul_le_mul (norm_coord_sq_le_norm_sq x l)
      (pow_le_pow_left₀ (norm_nonneg _) (hS (f x)) 2) (sq_nonneg _) (sq_nonneg _)

/-- **Two-dimensional quaternionic Heisenberg–Pauli–Weyl uncertainty principle**:
for any `f ∈ (L¹ ∩ L²)(ℝ², ℍ)` with finite spatial and frequency second moments,
`(∫ x, ‖f x‖^2)^2 ≤ 16 π^2 (∫ x, ‖x‖^2 ‖f x‖^2) (∫ ξ, ‖ξ‖^2 ‖twoSidedQFT f ξ‖^2)`. -/
theorem heisenberg_uncertainty_twoSidedQFT {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 * ‖twoSidedQFT f ξ‖ ^ 2) volume) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ 2 * ‖twoSidedQFT f ξ‖ ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hinner₀ (x : EuclideanSpace ℝ (Fin 2)) : ⟪x - 0, e₀⟫ = x 0 := by
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  let fP : EuclideanSpace ℝ (Fin 2) → ℂ := splitPlusCLM ∘ f
  let fM : EuclideanSpace ℝ (Fin 2) → ℂ := splitMinusCLM ∘ f
  have hfP₁ := splitPlusCLM.integrable_comp hf₁
  have hfP₂ := splitPlusCLM.comp_memLp' hf₂
  have hfM₁ := splitMinusCLM.integrable_comp hf₁
  have hfM₂ := splitMinusCLM.comp_memLp' hf₂
  have hxP := integrable_coord_sq_mul_split_sq hf₁.aestronglyMeasurable hx
    splitPlusCLM norm_splitPlusCLM_le 0
  have hxM := integrable_coord_sq_mul_split_sq hf₁.aestronglyMeasurable hx
    splitMinusCLM norm_splitMinusCLM_le 0
  have hF_meas : AEStronglyMeasurable (twoSidedQFT f) volume :=
    (continuous_twoSidedQFT hf₁).aestronglyMeasurable
  have hξP_refl := integrable_coord_sq_mul_split_sq hF_meas hξ
    splitPlusCLM norm_splitPlusCLM_le 0
  have hξM : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ - 0, e₀⟫ ^ 2 * ‖𝓕 fM ξ‖ ^ 2)
      volume := by
    have h := integrable_coord_sq_mul_split_sq hF_meas hξ splitMinusCLM norm_splitMinusCLM_le 0
    refine h.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [e₀, fM, Function.comp_apply]
    rw [splitMinusCLM_twoSidedQFT hf₁ ξ]
    rfl
  have hξP : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ - 0, e₀⟫ ^ 2 * ‖𝓕 fP ξ‖ ^ 2)
      volume := by
    refine (measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mp
        (hξP_refl.congr (Eventually.of_forall fun ξ ↦ ?_))
    dsimp only [Function.comp_apply]
    rw [hinner₀, hinner₀, reflectSnd_apply_zero, splitPlusCLM_twoSidedQFT hf₁ ξ]
    rfl
  have hHeisP := MeasureTheory.directional_heisenberg_uncertainty_of_integrable
    he₀ 0 0 hfP₁ hfP₂ hxP hξP
  have hHeisM := MeasureTheory.directional_heisenberg_uncertainty_of_integrable
    he₀ 0 0 hfM₁ hfM₂ hxM hξM
  set M_P := ∫ x : EuclideanSpace ℝ (Fin 2), ‖fP x‖ ^ 2
  set M_M := ∫ x : EuclideanSpace ℝ (Fin 2), ‖fM x‖ ^ 2
  set A_P := ∫ x : EuclideanSpace ℝ (Fin 2), ⟪x - 0, e₀⟫ ^ 2 * ‖fP x‖ ^ 2
  set A_M := ∫ x : EuclideanSpace ℝ (Fin 2), ⟪x - 0, e₀⟫ ^ 2 * ‖fM x‖ ^ 2
  set B_P := ∫ ξ : EuclideanSpace ℝ (Fin 2), ⟪ξ - 0, e₀⟫ ^ 2 * ‖𝓕 fP ξ‖ ^ 2
  set B_M := ∫ ξ : EuclideanSpace ℝ (Fin 2), ⟪ξ - 0, e₀⟫ ^ 2 * ‖𝓕 fM ξ‖ ^ 2
  have hM_sum : ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 = M_P + M_M := by
    have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖f x‖ ^ 2) =
        fun x ↦ ‖fP x‖ ^ 2 + ‖fM x‖ ^ 2 :=
      funext fun x ↦ norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)
    rw [hpt, integral_add (hfP₂.integrable_norm_pow two_ne_zero)
      (hfM₂.integrable_norm_pow two_ne_zero)]
  have hA_le : A_P + A_M ≤ ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ‖f x‖ ^ 2 := by
    have hxP' : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x - 0, e₀⟫ ^ 2 * ‖fP x‖ ^ 2)
        volume := hxP
    have hxM' : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x - 0, e₀⟫ ^ 2 * ‖fM x‖ ^ 2)
        volume := hxM
    change (∫ x : EuclideanSpace ℝ (Fin 2), ⟪x - 0, e₀⟫ ^ 2 * ‖fP x‖ ^ 2) +
      (∫ x : EuclideanSpace ℝ (Fin 2), ⟪x - 0, e₀⟫ ^ 2 * ‖fM x‖ ^ 2) ≤ _
    rw [← integral_add hxP' hxM']
    refine integral_mono (hxP'.add hxM') hx fun x ↦ ?_
    dsimp only [Pi.add_apply, fP, fM, Function.comp_apply]
    rw [hinner₀, ← mul_add, ← norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq]
    exact mul_le_mul_of_nonneg_right (norm_coord_sq_le_norm_sq x 0) (sq_nonneg _)
  have hB_P_eq : B_P =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ⟪ξ - 0, e₀⟫ ^ 2 * ‖splitPlusCLM (twoSidedQFT f ξ)‖ ^ 2 := by
    change (∫ ξ : EuclideanSpace ℝ (Fin 2), ⟪ξ - 0, e₀⟫ ^ 2 * ‖𝓕 fP ξ‖ ^ 2) = _
    have hcov := measurePreserving_reflectSnd.integral_comp
      reflectSnd.toHomeomorph.measurableEmbedding
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ - 0, e₀⟫ ^ 2 * ‖𝓕 fP ξ‖ ^ 2)
    rw [← hcov]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hinner₀, hinner₀, reflectSnd_apply_zero, splitPlusCLM_twoSidedQFT hf₁ ξ]
    rfl
  have hB_le : B_P + B_M ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ 2 * ‖twoSidedQFT f ξ‖ ^ 2 := by
    have hξP' : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ⟪ξ - 0, e₀⟫ ^ 2 * ‖splitPlusCLM (twoSidedQFT f ξ)‖ ^ 2) volume := hξP_refl
    rw [hB_P_eq]
    change (∫ ξ : EuclideanSpace ℝ (Fin 2),
        ⟪ξ - 0, e₀⟫ ^ 2 * ‖splitPlusCLM (twoSidedQFT f ξ)‖ ^ 2) +
      (∫ ξ : EuclideanSpace ℝ (Fin 2), ⟪ξ - 0, e₀⟫ ^ 2 * ‖𝓕 fM ξ‖ ^ 2) ≤ _
    rw [← integral_add hξP' hξM]
    refine integral_mono (hξP'.add hξM) hξ fun ξ ↦ ?_
    have hM : 𝓕 fM ξ = splitMinusCLM (twoSidedQFT f ξ) := by
      rw [splitMinusCLM_twoSidedQFT hf₁ ξ]; rfl
    dsimp only [Pi.add_apply]
    rw [hinner₀, hM, ← mul_add, ← norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq]
    exact mul_le_mul_of_nonneg_right (norm_coord_sq_le_norm_sq ξ 0) (sq_nonneg _)
  have hM_P0 : 0 ≤ M_P := integral_nonneg fun _ ↦ sq_nonneg _
  have hM_M0 : 0 ≤ M_M := integral_nonneg fun _ ↦ sq_nonneg _
  have hA_P0 : 0 ≤ A_P := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA_M0 : 0 ≤ A_M := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB_P0 : 0 ≤ B_P := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB_M0 : 0 ≤ B_M := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  set X : ℝ := 16 * Real.pi ^ 2 * A_P * B_M
  set Y : ℝ := 16 * Real.pi ^ 2 * A_M * B_P
  have hX0 : 0 ≤ X := by dsimp only [X]; positivity
  have hY0 : 0 ≤ Y := by dsimp only [Y]; positivity
  have hXY_sq : (2 * M_P * M_M) ^ 2 ≤ (X + Y) ^ 2 := by
    have hprod : M_P ^ 2 * M_M ^ 2 ≤ X * Y := by
      have hmul := mul_le_mul hHeisP hHeisM (sq_nonneg _) (by positivity)
      calc M_P ^ 2 * M_M ^ 2
          ≤ (16 * Real.pi ^ 2 * A_P * B_P) * (16 * Real.pi ^ 2 * A_M * B_M) := hmul
        _ = X * Y := by dsimp only [X, Y]; ring
    nlinarith [sq_nonneg (X - Y)]
  have hXY : 2 * M_P * M_M ≤ X + Y := by nlinarith [mul_nonneg hM_P0 hM_M0]
  have hHP : M_P ^ 2 ≤ 16 * Real.pi ^ 2 * A_P * B_P := hHeisP
  have hHM : M_M ^ 2 ≤ 16 * Real.pi ^ 2 * A_M * B_M := hHeisM
  have hsum_bound : (M_P + M_M) ^ 2 ≤ 16 * Real.pi ^ 2 * ((A_P + A_M) * (B_P + B_M)) := by
    have hexp : 16 * Real.pi ^ 2 * ((A_P + A_M) * (B_P + B_M)) =
        16 * Real.pi ^ 2 * A_P * B_P + 16 * Real.pi ^ 2 * A_M * B_M + (X + Y) := by
      dsimp only [X, Y]; ring
    linarith [show (M_P + M_M) ^ 2 = M_P ^ 2 + M_M ^ 2 + 2 * M_P * M_M by ring]
  rw [hM_sum, mul_assoc (16 * Real.pi ^ 2)]
  exact hsum_bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hA_le hB_le (add_nonneg hB_P0 hB_M0)
      (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (by positivity : (0 : ℝ) ≤ 16 * Real.pi ^ 2))

private lemma integrable_norm_sq_mul_schwartz (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ‖g x‖ ^ 2) volume := by
  obtain ⟨C, _, hC⟩ := g.decay 2 0
  refine ((g.integrable (μ := volume)).norm.const_mul C).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hmeas : AEStronglyMeasurable (⇑g) volume := g.continuous.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hx := hC x
    rw [norm_iteratedFDeriv_zero] at hx
    calc ‖x‖ ^ 2 * ‖g x‖ ^ 2 = (‖x‖ ^ 2 * ‖g x‖) * ‖g x‖ := by ring
      _ ≤ C * ‖g x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- **Two-dimensional quaternionic Heisenberg–Pauli–Weyl uncertainty principle on Schwartz space**:
for every `f ∈ 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`,
`(∫ x, ‖f x‖^2)^2 ≤ 16 π^2 (∫ x, ‖x‖^2 ‖f x‖^2) (∫ ξ, ‖ξ‖^2 ‖twoSidedQFT f ξ‖^2)`. -/
theorem heisenberg_uncertainty_twoSidedQFT_schwartz (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ 2 * ‖twoSidedQFT f ξ‖ ^ 2) := by
  have hF : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ 2 * ‖twoSidedQFT f ξ‖ ^ 2) =
      fun ξ ↦ ‖ξ‖ ^ 2 * ‖twoSidedQFTSchwartz f ξ‖ ^ 2 :=
    funext fun ξ ↦ by rw [twoSidedQFTSchwartz_apply]
  exact heisenberg_uncertainty_twoSidedQFT (f.integrable (μ := volume)) (f.memLp 2 volume)
    (integrable_norm_sq_mul_schwartz f)
    (hF ▸ integrable_norm_sq_mul_schwartz (twoSidedQFTSchwartz f))

end Quaternion

/-! ### 3. Two-dimensional quaternionic Beckner logarithmic uncertainty principle -/

namespace SchwartzMap

private lemma integrable_log_norm_mul_norm_sq_complex
    (u : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖ * ‖u x‖ ^ 2) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖ * ‖u x‖ ^ 2) volume :=
    (Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable.mul
      (by fun_prop)
  refine ⟨hmeas, ?_⟩
  obtain ⟨C₀, _, hC₀⟩ := u.decay 0 0
  obtain ⟨C₂, _, hC₂⟩ := u.decay 2 0
  let B : ℝ := (C₀ + C₂) ^ 2
  have hB0 : 0 ≤ B := sq_nonneg _
  have hbd (x : EuclideanSpace ℝ (Fin 2)) :
      (1 + ‖x‖ ^ 2) * ‖u x‖ ^ 2 ≤ B / (1 + ‖x‖ ^ 2) := by
    have h0 := hC₀ x; rw [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h0
    have h2 := hC₂ x; rw [norm_iteratedFDeriv_zero] at h2
    have hsum : (1 + ‖x‖ ^ 2) * ‖u x‖ ≤ C₀ + C₂ := by linarith
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [le_div_iff₀ hpos]
    calc ((1 + ‖x‖ ^ 2) * ‖u x‖ ^ 2) * (1 + ‖x‖ ^ 2)
        = ((1 + ‖x‖ ^ 2) * ‖u x‖) ^ 2 := by ring
      _ ≤ B := pow_le_pow_left₀ (by positivity) hsum 2
  have hpolar :
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|Real.log ‖x‖| * ‖u x‖ ^ 2)) ≤
        ENNReal.ofReal (2 * Real.pi * B) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 + r ^ 2)⁻¹) := by
    have hm_int : Measurable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (|Real.log ‖x‖| * ‖u x‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((Real.measurable_log.comp continuous_norm.measurable).norm.mul
          (u.continuous.norm.pow 2).measurable)
    rw [MeasureTheory.lintegral_eq_polar_euclideanFinTwo hm_int]
    have hstep :
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (|Real.log ‖MeasureTheory.polarVec2D r θ‖| *
              ‖u (MeasureTheory.polarVec2D r θ)‖ ^ 2)) ≤
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi * B) * ENNReal.ofReal ((1 + r ^ 2)⁻¹) := by
      refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      have hr_log : r * |Real.log r| ≤ 1 + r ^ 2 := by
        by_cases h1 : r ≤ 1
        · rw [abs_of_nonpos (Real.log_nonpos hr0.le h1), ← Real.log_inv]
          have hle : Real.log r⁻¹ ≤ r⁻¹ := (Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)).trans
            (by linarith)
          calc r * Real.log r⁻¹ ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left hle hr0.le
            _ = 1 := mul_inv_cancel₀ hr0.ne'
            _ ≤ 1 + r ^ 2 := by linarith [sq_nonneg r]
        · push Not at h1
          rw [abs_of_pos (Real.log_pos h1)]
          have hle : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
          calc r * Real.log r ≤ r * r := mul_le_mul_of_nonneg_left hle hr0.le
            _ = r ^ 2 := (sq r).symm
            _ ≤ 1 + r ^ 2 := by linarith
      have hinner :
          (∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (|Real.log ‖MeasureTheory.polarVec2D r θ‖| *
              ‖u (MeasureTheory.polarVec2D r θ)‖ ^ 2)) ≤
          ENNReal.ofReal (2 * Real.pi) *
            ENNReal.ofReal (|Real.log r| * (B / ((1 + r ^ 2) ^ 2))) := by
        calc (∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (|Real.log ‖MeasureTheory.polarVec2D r θ‖| *
                ‖u (MeasureTheory.polarVec2D r θ)‖ ^ 2))
            ≤ ∫⁻ _ in Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal (|Real.log r| * (B / ((1 + r ^ 2) ^ 2))) := by
              refine setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ ENNReal.ofReal_le_ofReal ?_
              rw [MeasureTheory.norm_polarVec2D_of_nonneg hr0.le]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 := hbd (MeasureTheory.polarVec2D r θ)
              rw [MeasureTheory.norm_polarVec2D_of_nonneg hr0.le] at h1
              have hpos : 0 < 1 + r ^ 2 := by positivity
              rw [le_div_iff₀ (sq_pos_of_pos hpos)]
              calc ‖u (MeasureTheory.polarVec2D r θ)‖ ^ 2 * (1 + r ^ 2) ^ 2
                  = ((1 + r ^ 2) * ‖u (MeasureTheory.polarVec2D r θ)‖ ^ 2) * (1 + r ^ 2) := by ring
                _ ≤ (B / (1 + r ^ 2)) * (1 + r ^ 2) :=
                    mul_le_mul_of_nonneg_right h1 hpos.le
                _ = B := div_mul_cancel₀ _ hpos.ne'
          _ = ENNReal.ofReal (|Real.log r| * (B / ((1 + r ^ 2) ^ 2))) *
                volume (Ioo (-Real.pi) Real.pi) := setLIntegral_const _ _
          _ = ENNReal.ofReal (2 * Real.pi) *
                ENNReal.ofReal (|Real.log r| * (B / ((1 + r ^ 2) ^ 2))) := by
              rw [Real.volume_Ioo, mul_comm, show Real.pi - -Real.pi = 2 * Real.pi by ring]
      calc ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (|Real.log ‖MeasureTheory.polarVec2D r θ‖| *
                ‖u (MeasureTheory.polarVec2D r θ)‖ ^ 2)
          ≤ ENNReal.ofReal r * (ENNReal.ofReal (2 * Real.pi) *
              ENNReal.ofReal (|Real.log r| * (B / ((1 + r ^ 2) ^ 2)))) := by gcongr
        _ = ENNReal.ofReal (2 * Real.pi * B) *
              ENNReal.ofReal ((r * |Real.log r|) / ((1 + r ^ 2) ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr0.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (2 * Real.pi * B) * ENNReal.ofReal ((1 + r ^ 2)⁻¹) := by
            gcongr
            have hpos : 0 < 1 + r ^ 2 := by positivity
            calc (r * |Real.log r|) / ((1 + r ^ 2) ^ 2)
                ≤ (1 + r ^ 2) / ((1 + r ^ 2) ^ 2) :=
                  div_le_div_of_nonneg_right hr_log (sq_nonneg _)
              _ = (1 + r ^ 2)⁻¹ := by field_simp [hpos.ne']
    have hmeas_inv : Measurable fun r : ℝ ↦ ENNReal.ofReal ((1 + r ^ 2)⁻¹) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.add (measurable_id.pow_const 2)).inv)
    exact hstep.trans_eq (lintegral_const_mul _ hmeas_inv)
  have hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 + r ^ 2)⁻¹)) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun _ ↦ Real.ofReal_le_eNorm _)
      integrable_inv_one_add_sq.integrableOn.2
  calc (∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖Real.log ‖x‖ * ‖u x‖ ^ 2‖ₑ)
      = ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (|Real.log ‖x‖| * ‖u x‖ ^ 2) := by
        refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖u x‖)]
    _ ≤ ENNReal.ofReal (2 * Real.pi * B) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 + r ^ 2)⁻¹) := hpolar
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- **Beckner's sharp two-dimensional logarithmic uncertainty principle for `twoSidedQFT`**:
for every `f ∈ 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`,
`(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log π) * ∫ x, ‖f x‖^2 ≤
  ∫ x, Real.log ‖x‖ * ‖f x‖^2 + ∫ ξ, Real.log ‖ξ‖ * ‖Quaternion.twoSidedQFT f ξ‖^2`. -/
theorem beckner_logarithmic_uncertainty_quat_finTwo (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log Real.pi) *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖Quaternion.twoSidedQFT f ξ‖ ^ 2) := by
  let fP : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM Quaternion.splitPlusCLM
  let fM : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM Quaternion.splitMinusCLM
  have hf := f.integrable (μ := volume)
  have hBP := beckner_logarithmic_uncertainty_finTwo fP
  have hBM := beckner_logarithmic_uncertainty_finTwo fM
  have hsq : (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) =
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖fP x‖ ^ 2) +
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖fM x‖ ^ 2 := by
    have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖f x‖ ^ 2) =
        fun x ↦ ‖fP x‖ ^ 2 + ‖fM x‖ ^ 2 :=
      funext fun x ↦ Quaternion.norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)
    rw [hpt, integral_add ((fP.memLp 2 volume).integrable_norm_pow two_ne_zero)
      ((fM.memLp 2 volume).integrable_norm_pow two_ne_zero)]
  have hlog_x : (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) =
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖fP x‖ ^ 2) +
        ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖fM x‖ ^ 2 := by
    have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖ * ‖f x‖ ^ 2) =
        fun x ↦ Real.log ‖x‖ * ‖fP x‖ ^ 2 + Real.log ‖x‖ * ‖fM x‖ ^ 2 :=
      funext fun x ↦ by
        rw [Quaternion.norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x), mul_add]; rfl
    rw [hpt, integral_add (integrable_log_norm_mul_norm_sq_complex fP)
      (integrable_log_norm_mul_norm_sq_complex fM)]
  have hlog_FP_eq : (∫ ξ : EuclideanSpace ℝ (Fin 2),
        Real.log ‖ξ‖ * ‖Quaternion.splitPlusCLM (Quaternion.twoSidedQFT f ξ)‖ ^ 2) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 fP ξ‖ ^ 2 := by
    have hcov := Quaternion.measurePreserving_reflectSnd.integral_comp
      Quaternion.reflectSnd.toHomeomorph.measurableEmbedding
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖ξ‖ * ‖𝓕 fP ξ‖ ^ 2)
    rw [← hcov]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [fP, Function.comp_apply]
    rw [Quaternion.norm_reflectSnd, Quaternion.splitPlusCLM_twoSidedQFT hf ξ]
    rfl
  have hlog_FM_eq : (∫ ξ : EuclideanSpace ℝ (Fin 2),
        Real.log ‖ξ‖ * ‖Quaternion.splitMinusCLM (Quaternion.twoSidedQFT f ξ)‖ ^ 2) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 fM ξ‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [fM, Function.comp_apply]
    rw [Quaternion.splitMinusCLM_twoSidedQFT hf ξ]
    rfl
  have hlog_ξ : (∫ ξ : EuclideanSpace ℝ (Fin 2),
        Real.log ‖ξ‖ * ‖Quaternion.twoSidedQFT f ξ‖ ^ 2) =
      (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 fP ξ‖ ^ 2) +
        ∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 fM ξ‖ ^ 2 := by
    have hintP : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          Real.log ‖ξ‖ * ‖Quaternion.splitPlusCLM (Quaternion.twoSidedQFT f ξ)‖ ^ 2) volume := by
      have h1 : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            Real.log ‖ξ‖ * ‖Quaternion.splitPlusCLM (Quaternion.twoSidedQFT f ξ)‖ ^ 2) =
          (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖ξ‖ * ‖𝓕 fP ξ‖ ^ 2) ∘
            Quaternion.reflectSnd :=
        funext fun ξ ↦ by
          dsimp only [fP, Function.comp_apply]
          rw [Quaternion.norm_reflectSnd, Quaternion.splitPlusCLM_twoSidedQFT hf ξ]; rfl
      rw [h1]
      exact (Quaternion.measurePreserving_reflectSnd.integrable_comp_emb
        Quaternion.reflectSnd.toHomeomorph.measurableEmbedding).mpr
        (integrable_log_norm_mul_norm_sq_complex (𝓕 fP))
    have hintM : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          Real.log ‖ξ‖ * ‖Quaternion.splitMinusCLM (Quaternion.twoSidedQFT f ξ)‖ ^ 2) volume :=
      (integrable_log_norm_mul_norm_sq_complex (𝓕 fM)).congr (Eventually.of_forall fun ξ ↦ by
        dsimp only [fM, Function.comp_apply]
        rw [Quaternion.splitMinusCLM_twoSidedQFT hf ξ]; rfl)
    have hpt : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          Real.log ‖ξ‖ * ‖Quaternion.twoSidedQFT f ξ‖ ^ 2) =
        fun ξ ↦ Real.log ‖ξ‖ * ‖Quaternion.splitPlusCLM (Quaternion.twoSidedQFT f ξ)‖ ^ 2 +
          Real.log ‖ξ‖ * ‖Quaternion.splitMinusCLM (Quaternion.twoSidedQFT f ξ)‖ ^ 2 :=
      funext fun ξ ↦ by
        rw [Quaternion.norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq
          (Quaternion.twoSidedQFT f ξ), mul_add]
    rw [hpt, integral_add hintP hintM, hlog_FP_eq, hlog_FM_eq]
  rw [hsq, mul_add, hlog_x, hlog_ξ]
  linarith

/-- Sharpness witness for `beckner_logarithmic_uncertainty_quat_finTwo`: the real-embedded 2D
Gaussian `g(x) = exp (-π ‖x‖²)` strictly beats `deriv Real.Gamma 1 / Real.Gamma 1 - Real.log π`,
confirming that the digamma evaluation at `1 / 2` cannot be replaced by `1`. -/
theorem beckner_log_quat_gaussian_lt_at_one :
    let gC : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
      gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
    let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
      gC.postcompCLM (Complex.reCLM.smulRight (1 : ℍ))
    (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖g x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖Quaternion.twoSidedQFT g ξ‖ ^ 2) <
      (deriv Real.Gamma 1 / Real.Gamma 1 - Real.log Real.pi) *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 := by
  intro gC g
  have hg_apply (x : EuclideanSpace ℝ (Fin 2)) :
      g x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
    change ((gC x).re : ℝ) • (1 : ℍ) = (algebraMap ℝ ℍ) (Real.exp (-Real.pi * ‖x‖ ^ 2))
    rw [Algebra.smul_def, mul_one]
    congr 1
    simp only [gC, gaussian_apply]
    have hre : -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hre, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hFg : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ Quaternion.twoSidedQFT g ξ) = ⇑g := by
    funext ξ
    have hfun : (⇑g : EuclideanSpace ℝ (Fin 2) → ℍ) =
        fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := funext hg_apply
    rw [hfun, Quaternion.twoSidedQFT_gaussian]
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) : ‖g x‖ ^ 2 = ‖gC x‖ ^ 2 := by
    rw [hg_apply]
    simp only [gC, gaussian_apply, Quaternion.norm_coe, Complex.norm_exp, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hre : (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2).re = -Real.pi * ‖x‖ ^ 2 := by
      rw [show -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by
          push_cast; ring,
        Complex.ofReal_re]
    rw [hre]
  simp_rw [hFg, hnorm]
  have hFgC : 𝓕 gC = gC := by
    ext ξ
    have h := fourier_gaussian_real_apply (E := EuclideanSpace ℝ (Fin 2)) Real.pi_pos ξ
    have hdiv1 : Real.pi / Real.pi = 1 := div_self Real.pi_ne_zero
    have hdiv2 : Real.pi ^ 2 / Real.pi = Real.pi := by field_simp [Real.pi_ne_zero]
    simp only [gC, gaussian_apply] at h ⊢
    rw [hdiv1, hdiv2] at h
    simpa using h
  have hlt := beckner_log_gaussian_lt_at_one
  dsimp only at hlt
  rwa [hFgC] at hlt

end SchwartzMap

/-! ### 4. Two-dimensional quaternionic Hardy uncertainty principle -/

namespace Quaternion

private noncomputable def e2D : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_e2D :
    MeasurePreserving e2D (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma e2D_symm_apply (p : ℝ × ℝ) :
    e2D.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i; fin_cases i <;> rfl

private lemma norm_toLp_finTwo_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp_finTwo (a b ξ₀ ξ₁ : ℝ) :
    inner ℝ (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![ξ₀, ξ₁]) =
      a * ξ₀ + b * ξ₁ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma integrable_cexp_neg_real_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ ↦ Real.exp (-α * x ^ 2)) volume := by
  have hq : Integrable (fun x : ℝ ↦ Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2 + 0 * x + 0)) volume :=
    integrable_cexp_quadratic (b := (α : ℂ)) (by simpa using hα) 0 0
  refine hq.norm.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Complex.norm_exp]; simp [sq]

private lemma integral_rexp_neg_real_sq {α : ℝ} (_hα : 0 < α) :
    ∫ x : ℝ, Real.exp (-α * x ^ 2) = Real.sqrt (Real.pi / α) := by
  simpa [neg_mul] using integral_gaussian α

private lemma fourier_cexp_neg_real_sq {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2)) ξ =
      (Real.sqrt (Real.pi / α) : ℂ) *
        Complex.exp (-((Real.pi ^ 2 / α : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
  have hb : 0 < ((α / Real.pi : ℝ) : ℂ).re := by simp [div_pos hα Real.pi_pos]
  have h := congrFun (fourier_gaussian_pi hb) ξ
  have hfn : (fun x : ℝ ↦ Complex.exp (-↑Real.pi * ((α / Real.pi : ℝ) : ℂ) * (x : ℂ) ^ 2)) =
      fun x : ℝ ↦ Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) := by
    ext x; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  rw [hfn] at h
  rw [h]
  have hdiv1 : (1 : ℂ) / ((α / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / α) : ℂ) := by
    have hnonneg : 0 ≤ α / Real.pi := div_nonneg hα.le Real.pi_pos.le
    have hreal : ((α / Real.pi) ^ (1 / 2 : ℝ))⁻¹ = Real.sqrt (Real.pi / α) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hα.le, Real.sqrt_div Real.pi_pos.le, inv_div]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, one_div,
      ← Complex.ofReal_cpow hnonneg, ← Complex.ofReal_inv, hreal]
  rw [hdiv1]
  congr 1; push_cast; field_simp [Real.pi_ne_zero, hα.ne']

private lemma fourier_cexp_neg_finTwo_sq {α : ℝ} (hα : 0 < α)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(α : ℂ) * ‖x‖ ^ 2)) ξ =
      ((Real.pi / α : ℝ) : ℂ) *
        Complex.exp (-((Real.pi ^ 2 / α : ℝ) : ℂ) * ‖ξ‖ ^ 2) := by
  have h := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2))
    (b := (α : ℂ)) (by simpa using hα) ξ
  rw [h]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hfin]
  have hpow : ((Real.pi : ℂ) / (α : ℂ)) ^ ((2 : ℕ) / 2 : ℂ) = ((Real.pi / α : ℝ) : ℂ) := by
    norm_num
  rw [hpow]
  congr 1; push_cast; field_simp [hα.ne']

private lemma fourier_ae_congr {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (h : u =ᵐ[volume] v)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 u ξ = 𝓕 v ξ := by
  simp only [Real.fourier_eq']
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma fourier_ae_congr_real {u v : ℝ → ℂ} (h : u =ᵐ[volume] v) (ξ : ℝ) :
    𝓕 u ξ = 𝓕 v ξ := by
  simp only [Real.fourier_eq']
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma fourier_zero_apply (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) ξ = 0 := by
  rw [Real.fourier_eq']; simp

private lemma fourier_zero_apply_real (ξ : ℝ) :
    𝓕 (0 : ℝ → ℂ) ξ = 0 := by
  rw [Real.fourier_eq']; simp

private lemma splitPlus_recombinePlus (z : ℂ) : splitPlusCLM (recombinePlusCLM z) = z := by
  suffices h : ∀ a : ℝ, (a * (Real.sqrt 2)⁻¹ + a * (Real.sqrt 2)⁻¹) / Real.sqrt 2 = a by
    rw [recombinePlusCLM_apply, splitPlusCLM_apply, basisPlus_def]
    apply Complex.ext <;> simp [quatK_def, h]
  intro a
  calc (a * (Real.sqrt 2)⁻¹ + a * (Real.sqrt 2)⁻¹) / Real.sqrt 2
      = a * (2 * (Real.sqrt 2 ^ 2)⁻¹) := by ring
    _ = a := by rw [Real.sq_sqrt zero_le_two]; norm_num

private lemma splitMinus_recombinePlus (z : ℂ) : splitMinusCLM (recombinePlusCLM z) = 0 := by
  rw [recombinePlusCLM_apply, splitMinusCLM_apply, basisPlus_def]
  apply Complex.ext <;> simp [quatK_def]

private lemma fourier_finTwo_ae_injective {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume)
    (hFu : Integrable (𝓕 u) volume) (hFv : Integrable (𝓕 v) volume)
    (heq : ∀ ξ : EuclideanSpace ℝ (Fin 2), 𝓕 u ξ = 𝓕 v ξ) :
    u =ᵐ[volume] v := by
  let fu : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ recombinePlusCLM (u x)
  let fv : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ recombinePlusCLM (v x)
  have hfu₁ : Integrable fu volume := recombinePlusCLM.integrable_comp hu
  have hfv₁ : Integrable fv volume := recombinePlusCLM.integrable_comp hv
  have hFu_eq : twoSidedQFT fu = fun ξ ↦ recombinePlusCLM (𝓕 u (reflectSnd ξ)) := by
    funext ξ
    refine eq_of_split_eq' ?_ ?_
    · rw [splitPlusCLM_twoSidedQFT hfu₁ ξ]
      have h1 : (fun x ↦ splitPlusCLM (fu x)) = u :=
        funext fun x ↦ splitPlus_recombinePlus (u x)
      rw [h1, splitPlus_recombinePlus]
    · rw [splitMinusCLM_twoSidedQFT hfu₁ ξ]
      have h0 : (fun x ↦ splitMinusCLM (fu x)) = 0 :=
        funext fun x ↦ splitMinus_recombinePlus (u x)
      rw [h0, fourier_zero_apply, splitMinus_recombinePlus]
  have hFv_eq : twoSidedQFT fv = fun ξ ↦ recombinePlusCLM (𝓕 v (reflectSnd ξ)) := by
    funext ξ
    refine eq_of_split_eq' ?_ ?_
    · rw [splitPlusCLM_twoSidedQFT hfv₁ ξ]
      have h1 : (fun x ↦ splitPlusCLM (fv x)) = v :=
        funext fun x ↦ splitPlus_recombinePlus (v x)
      rw [h1, splitPlus_recombinePlus]
    · rw [splitMinusCLM_twoSidedQFT hfv₁ ξ]
      have h0 : (fun x ↦ splitMinusCLM (fv x)) = 0 :=
        funext fun x ↦ splitMinus_recombinePlus (v x)
      rw [h0, fourier_zero_apply, splitMinus_recombinePlus]
  have hFfu₁ : Integrable (twoSidedQFT fu) volume := by
    rw [hFu_eq]
    exact recombinePlusCLM.integrable_comp
      ((measurePreserving_reflectSnd.integrable_comp_emb
        reflectSnd.toHomeomorph.measurableEmbedding).mpr hFu)
  have hFfv₁ : Integrable (twoSidedQFT fv) volume := by
    rw [hFv_eq]
    exact recombinePlusCLM.integrable_comp
      ((measurePreserving_reflectSnd.integrable_comp_emb
        reflectSnd.toHomeomorph.measurableEmbedding).mpr hFv)
  have hinv_eq : twoSidedQFTInv (twoSidedQFT fu) = twoSidedQFTInv (twoSidedQFT fv) := by
    congr 1; funext ξ; rw [hFu_eq, hFv_eq]; dsimp only; rw [heq (reflectSnd ξ)]
  filter_upwards [twoSidedQFTInv_twoSidedQFT_ae hfu₁ hFfu₁,
    twoSidedQFTInv_twoSidedQFT_ae hfv₁ hFfv₁] with x h1 h2
  have hbasis : fu x = fv x := by rw [← h1, hinv_eq, h2]
  have hsp : splitPlusCLM (recombinePlusCLM (u x)) = splitPlusCLM (recombinePlusCLM (v x)) :=
    congrArg splitPlusCLM hbasis
  rwa [splitPlus_recombinePlus, splitPlus_recombinePlus] at hsp

private lemma integrable_finTwo_of_gaussian {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu_meas : AEStronglyMeasurable u volume) {α C : ℝ} (hα : 0 < α) (_hC : 0 ≤ C)
    (hu : ∀ x : EuclideanSpace ℝ (Fin 2), ‖u x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2)) :
    Integrable u volume := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      C * (Real.exp (-α * p.1 ^ 2) * Real.exp (-α * p.2 ^ 2))) volume := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_cexp_neg_real_sq hα).mul_prod (integrable_cexp_neg_real_sq hα)).const_mul C
  refine ((measurePreserving_e2D.integrable_comp_emb e2D.measurableEmbedding).mpr hprod).mono'
    hu_meas (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  have hx_eq : e2D x = (x 0, x 1) := rfl
  rw [hx_eq]
  dsimp only
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hux := hu x
  rw [hn] at hux
  calc ‖u x‖ ≤ C * Real.exp (-α * (x 0 ^ 2 + x 1 ^ 2)) := hux
    _ = C * (Real.exp (-α * x 0 ^ 2) * Real.exp (-α * x 1 ^ 2)) := by
        rw [← Real.exp_add]; congr 2; ring

private noncomputable def hardySliceG (uc : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ₀ x₁ : ℝ) : ℂ :=
  ∫ x₀ : ℝ, Complex.exp (↑(-2 * Real.pi * (x₀ * ξ₀)) * Complex.I) •
    uc (WithLp.toLp 2 ![x₀, x₁])

private lemma hardySliceG_bd {uc : EuclideanSpace ℝ (Fin 2) → ℂ} (huc_meas : Measurable uc)
    {α C : ℝ} (hα : 0 < α)
    (huc_bd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖uc x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2))
    (ξ₀ x₁ : ℝ) :
    ‖hardySliceG uc ξ₀ x₁‖ ≤ (C * Real.sqrt (Real.pi / α)) * Real.exp (-α * x₁ ^ 2) := by
  have hm : Measurable (fun x₀ : ℝ ↦ uc (WithLp.toLp 2 ![x₀, x₁])) :=
    huc_meas.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> measurability))
  have hpt (x₀ : ℝ) :
      ‖Complex.exp (↑(-2 * Real.pi * (x₀ * ξ₀)) * Complex.I) •
        uc (WithLp.toLp 2 ![x₀, x₁])‖ ≤
      C * Real.exp (-α * x₁ ^ 2) * Real.exp (-α * x₀ ^ 2) := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hb := huc_bd (WithLp.toLp 2 ![x₀, x₁])
    rw [norm_toLp_finTwo_sq] at hb
    calc ‖uc (WithLp.toLp 2 ![x₀, x₁])‖
        ≤ C * Real.exp (-α * (x₀ ^ 2 + x₁ ^ 2)) := hb
      _ = C * Real.exp (-α * x₁ ^ 2) * Real.exp (-α * x₀ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hslice : Integrable (fun x₀ : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * (x₀ * ξ₀)) * Complex.I) •
        uc (WithLp.toLp 2 ![x₀, x₁])) volume :=
    ((integrable_cexp_neg_real_sq hα).const_mul (C * Real.exp (-α * x₁ ^ 2))).mono'
      ((Complex.measurable_exp.comp (by fun_prop)).smul hm).aestronglyMeasurable
      (Eventually.of_forall hpt)
  calc ‖hardySliceG uc ξ₀ x₁‖
      ≤ ∫ x₀ : ℝ, ‖Complex.exp (↑(-2 * Real.pi * (x₀ * ξ₀)) * Complex.I) •
          uc (WithLp.toLp 2 ![x₀, x₁])‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x₀ : ℝ, C * Real.exp (-α * x₁ ^ 2) * Real.exp (-α * x₀ ^ 2) :=
        integral_mono hslice.norm ((integrable_cexp_neg_real_sq hα).const_mul _) hpt
    _ = (C * Real.sqrt (Real.pi / α)) * Real.exp (-α * x₁ ^ 2) := by
        rw [integral_const_mul, integral_rexp_neg_real_sq hα]; ring

private lemma measurable_uncurry_toLp {uc : EuclideanSpace ℝ (Fin 2) → ℂ}
    (huc_meas : Measurable uc) :
    Measurable (fun p : ℝ × ℝ ↦ uc (WithLp.toLp 2 ![p.1, p.2])) :=
  huc_meas.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> measurability))

private lemma hardySliceG_fubini {uc : EuclideanSpace ℝ (Fin 2) → ℂ} (huc_meas : Measurable uc)
    (hu_int : Integrable uc volume) (ξ₀ ξ₁ : ℝ) :
    𝓕 (hardySliceG uc ξ₀) ξ₁ = 𝓕 uc (WithLp.toLp 2 ![ξ₀, ξ₁]) := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (↑(-2 * Real.pi * (p.1 * ξ₀ + p.2 * ξ₁)) * Complex.I) •
      uc (WithLp.toLp 2 ![p.1, p.2])
  have hcomp : Integrable (uc ∘ e2D.symm) volume :=
    (measurePreserving_e2D.symm.integrable_comp_emb e2D.symm.measurableEmbedding).mpr hu_int
  have hΦ_int : Integrable Φ volume := by
    refine hcomp.norm.mono'
      ((Complex.measurable_exp.comp (by fun_prop)).smul
        (measurable_uncurry_toLp huc_meas)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Φ, Function.comp_apply]
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, e2D_symm_apply]
  have h1 : 𝓕 (hardySliceG uc ξ₀) ξ₁ = ∫ p : ℝ × ℝ, Φ p := by
    rw [Real.fourier_eq', Measure.volume_eq_prod, integral_prod_symm _ hΦ_int]
    refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
    dsimp only [hardySliceG, Φ]
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
    dsimp only
    rw [smul_smul, ← Complex.exp_add]
    congr 2; rw [RCLike.inner_apply, conj_trivial]; push_cast; ring
  have h2 : 𝓕 uc (WithLp.toLp 2 ![ξ₀, ξ₁]) = ∫ p : ℝ × ℝ, Φ p := by
    rw [Real.fourier_eq', ← measurePreserving_e2D.symm.integral_comp
      e2D.symm.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Φ, Function.comp_apply]
    rw [e2D_symm_apply, inner_toLp_finTwo]
  exact h1.trans h2.symm

private lemma hardySliceG_int {uc : EuclideanSpace ℝ (Fin 2) → ℂ} (huc_meas : Measurable uc)
    (hu_int : Integrable uc volume) (ξ₀ : ℝ) :
    Integrable (hardySliceG uc ξ₀) volume := by
  have hcomp : Integrable (uc ∘ e2D.symm) volume :=
    (measurePreserving_e2D.symm.integrable_comp_emb e2D.symm.measurableEmbedding).mpr hu_int
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (↑(-2 * Real.pi * (p.1 * ξ₀)) * Complex.I) •
        uc (WithLp.toLp 2 ![p.1, p.2])) volume := by
    refine hcomp.norm.mono'
      ((Complex.measurable_exp.comp (by fun_prop)).smul
        (measurable_uncurry_toLp huc_meas)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, e2D_symm_apply]
  rw [Measure.volume_eq_prod] at hprod_int
  exact hprod_int.integral_prod_right

private lemma complex_hardy_finTwo_gt {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu_meas : AEStronglyMeasurable u volume) {α β C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : Real.pi ^ 2 < α * β)
    (hu : ∀ x : EuclideanSpace ℝ (Fin 2), ‖u x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2))
    (hFu : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 u ξ‖ ≤ C * Real.exp (-β * ‖ξ‖ ^ 2)) :
    u =ᵐ[volume] 0 := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℂ := hu_meas.mk u
  have hu₀_meas : Measurable u₀ := hu_meas.measurable_mk
  have hu_ae : u =ᵐ[volume] u₀ := hu_meas.ae_eq_mk
  let uc : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    if ‖u₀ x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2) then u₀ x else 0
  have huc_meas : Measurable uc :=
    hu₀_meas.ite (measurableSet_le hu₀_meas.norm (by fun_prop)) measurable_const
  have huc_bd (x : EuclideanSpace ℝ (Fin 2)) : ‖uc x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
    dsimp only [uc]; split_ifs with h
    · exact h
    · rw [norm_zero]; positivity
  have hu_uc : u =ᵐ[volume] uc := hu_ae.mono fun x hx ↦ by
    have hle : ‖u₀ x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := hx ▸ hu x
    rw [hx]; symm; dsimp only [uc]; rw [ite_eq_left_iff]; intro hnot; exact absurd hle hnot
  have hFuc_eq (ξ : EuclideanSpace ℝ (Fin 2)) : 𝓕 uc ξ = 𝓕 u ξ :=
    fourier_ae_congr hu_uc.symm ξ
  have hu_int := integrable_finTwo_of_gaussian huc_meas.aestronglyMeasurable hα hC huc_bd
  have hFu_int := integrable_finTwo_of_gaussian
    hu_int.continuous_fourier.aestronglyMeasurable hβ hC
    (fun ξ ↦ hFuc_eq ξ ▸ hFu ξ)
  let C₁ : ℝ := max (C * Real.sqrt (Real.pi / α)) C
  have hC₁ : 0 ≤ C₁ := le_max_of_le_right hC
  have hβ₁ : 0 < β / (4 * Real.pi ^ 2) := by positivity
  have hαβ₁ : 1 / 4 < α * (β / (4 * Real.pi ^ 2)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; linarith
  have hFu_zero (ξ : EuclideanSpace ℝ (Fin 2)) : 𝓕 uc ξ = 0 := by
    have hF_bd (w : ℝ) : ‖fourierTransformC (hardySliceG uc (ξ 0)) w‖ ≤
        C₁ * Real.exp (-(β / (4 * Real.pi ^ 2)) * w ^ 2) := by
      rw [fourierTransformC_ofReal, hardySliceG_fubini huc_meas hu_int]
      have hFu_pt := hFu (WithLp.toLp 2 ![ξ 0, -w / (2 * Real.pi)])
      rw [norm_toLp_finTwo_sq, ← hFuc_eq] at hFu_pt
      refine hFu_pt.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le hC₁)
      have hsq : (-w / (2 * Real.pi)) ^ 2 = w ^ 2 / (4 * Real.pi ^ 2) := by ring
      have hdiv : -(β / (4 * Real.pi ^ 2)) * w ^ 2 = -β * (w ^ 2 / (4 * Real.pi ^ 2)) := by ring
      rw [hsq, hdiv]
      nlinarith [sq_nonneg (ξ 0), hβ]
    have hg_zero : hardySliceG uc (ξ 0) =ᵐ[volume] 0 :=
      MeasureTheory.hardy_uncertainty_gt
        (hardySliceG_int huc_meas hu_int (ξ 0)).aestronglyMeasurable
        hα hβ₁ hC₁ hαβ₁
        (fun x₁ ↦ (hardySliceG_bd huc_meas hα huc_bd (ξ 0) x₁).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
        hF_bd
    have hξ_eq : ξ = WithLp.toLp 2 ![ξ 0, ξ 1] := by ext i; fin_cases i <;> rfl
    rw [hξ_eq, ← hardySliceG_fubini huc_meas hu_int (ξ 0) (ξ 1),
      fourier_ae_congr_real hg_zero (ξ 1), fourier_zero_apply_real]
  have hzero_ae : uc =ᵐ[volume] 0 :=
    fourier_finTwo_ae_injective hu_int (integrable_zero _ _ _) hFu_int
      (by
        have hz : 𝓕 (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0 := funext fourier_zero_apply
        rw [hz]; exact integrable_zero _ _ _)
      (fun ξ ↦ by rw [hFu_zero ξ, fourier_zero_apply])
  exact hu_uc.trans hzero_ae

private lemma complex_hardy_finTwo_eq {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu_meas : AEStronglyMeasurable u volume) {α β C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : α * β = Real.pi ^ 2)
    (hu : ∀ x : EuclideanSpace ℝ (Fin 2), ‖u x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2))
    (hFu : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 u ξ‖ ≤ C * Real.exp (-β * ‖ξ‖ ^ 2)) :
    ∃ A : ℂ, u =ᵐ[volume] fun x : EuclideanSpace ℝ (Fin 2) ↦
      A * Complex.exp (-(α : ℂ) * ‖x‖ ^ 2) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℂ := hu_meas.mk u
  have hu₀_meas : Measurable u₀ := hu_meas.measurable_mk
  have hu_ae : u =ᵐ[volume] u₀ := hu_meas.ae_eq_mk
  let uc : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    if ‖u₀ x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2) then u₀ x else 0
  have huc_meas : Measurable uc :=
    hu₀_meas.ite (measurableSet_le hu₀_meas.norm (by fun_prop)) measurable_const
  have huc_bd (x : EuclideanSpace ℝ (Fin 2)) : ‖uc x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
    dsimp only [uc]; split_ifs with h
    · exact h
    · rw [norm_zero]; positivity
  have hu_uc : u =ᵐ[volume] uc := hu_ae.mono fun x hx ↦ by
    have hle : ‖u₀ x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := hx ▸ hu x
    rw [hx]; symm; dsimp only [uc]; rw [ite_eq_left_iff]; intro hnot; exact absurd hle hnot
  have hFuc_eq (ξ : EuclideanSpace ℝ (Fin 2)) : 𝓕 uc ξ = 𝓕 u ξ :=
    fourier_ae_congr hu_uc.symm ξ
  have hu_int := integrable_finTwo_of_gaussian huc_meas.aestronglyMeasurable hα hC huc_bd
  have hFu_int := integrable_finTwo_of_gaussian
    hu_int.continuous_fourier.aestronglyMeasurable hβ hC
    (fun ξ ↦ hFuc_eq ξ ▸ hFu ξ)
  have hβ_eq : Real.pi ^ 2 / α = β := by rw [div_eq_iff hα.ne', mul_comm, hαβ]
  let C₁ : ℝ := max (C * Real.sqrt (Real.pi / α)) C
  have hC₁ : 0 ≤ C₁ := le_max_of_le_right hC
  have hβ₁ : 0 < β / (4 * Real.pi ^ 2) := by positivity
  have hαβ₁ : α * (β / (4 * Real.pi ^ 2)) = 1 / 4 := by
    rw [← mul_div_assoc, hαβ]; field_simp [Real.pi_ne_zero]
  have hfactor₁ (ξ₀ ξ₁ : ℝ) :
      𝓕 uc (WithLp.toLp 2 ![ξ₀, ξ₁]) =
        𝓕 uc (WithLp.toLp 2 ![ξ₀, 0]) *
          Complex.exp (-(β : ℂ) * (ξ₁ : ℂ) ^ 2) := by
    have hF_bd (w : ℝ) : ‖fourierTransformC (hardySliceG uc ξ₀) w‖ ≤
        C₁ * Real.exp (-(β / (4 * Real.pi ^ 2)) * w ^ 2) := by
      rw [fourierTransformC_ofReal, hardySliceG_fubini huc_meas hu_int]
      have hFu_pt := hFu (WithLp.toLp 2 ![ξ₀, -w / (2 * Real.pi)])
      rw [norm_toLp_finTwo_sq, ← hFuc_eq] at hFu_pt
      refine hFu_pt.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le hC₁)
      have hsq : (-w / (2 * Real.pi)) ^ 2 = w ^ 2 / (4 * Real.pi ^ 2) := by ring
      have hdiv : -(β / (4 * Real.pi ^ 2)) * w ^ 2 = -β * (w ^ 2 / (4 * Real.pi ^ 2)) := by ring
      rw [hsq, hdiv]
      nlinarith [sq_nonneg ξ₀, hβ]
    obtain ⟨A₀, hA₀⟩ := MeasureTheory.hardy_uncertainty_eq
      (hardySliceG_int huc_meas hu_int ξ₀).aestronglyMeasurable hα hβ₁ hC₁ hαβ₁
      (fun x₁ ↦ (hardySliceG_bd huc_meas hα huc_bd ξ₀ x₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      hF_bd
    have hEval (t : ℝ) : 𝓕 uc (WithLp.toLp 2 ![ξ₀, t]) =
        A₀ * (Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (-(β : ℂ) * (t : ℂ) ^ 2) := by
      have hsmul : (fun x : ℝ ↦ A₀ * Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2)) =
          A₀ • fun x : ℝ ↦ Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) := rfl
      rw [← hardySliceG_fubini huc_meas hu_int ξ₀ t,
        fourier_ae_congr_real hA₀ t, hsmul, Real.fourier_const_smul,
        Pi.smul_apply, smul_eq_mul, fourier_cexp_neg_real_sq hα t, hβ_eq, mul_assoc]
    rw [hEval ξ₁, hEval 0]
    simp [mul_assoc]
  let h : ℝ → ℂ := fun x₀ ↦ ∫ x₁ : ℝ, uc (WithLp.toLp 2 ![x₀, x₁])
  have hh_fubini (ξ₀ : ℝ) : 𝓕 h ξ₀ = 𝓕 uc (WithLp.toLp 2 ![ξ₀, 0]) := by
    rw [← hardySliceG_fubini huc_meas hu_int ξ₀ 0, Real.fourier_eq', Real.fourier_eq']
    let Ψ : ℝ × ℝ → ℂ := fun p ↦
      Complex.exp (↑(-2 * Real.pi * (p.1 * ξ₀)) * Complex.I) •
        uc (WithLp.toLp 2 ![p.1, p.2])
    have hcomp : Integrable (uc ∘ e2D.symm) volume :=
      (measurePreserving_e2D.symm.integrable_comp_emb e2D.symm.measurableEmbedding).mpr hu_int
    have hΨ_int : Integrable Ψ volume := by
      refine hcomp.norm.mono'
        ((Complex.measurable_exp.comp (by fun_prop)).smul
          (measurable_uncurry_toLp huc_meas)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Ψ, Function.comp_apply]
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, e2D_symm_apply]
    have hL : ∫ x₀ : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ x₀ ξ₀) * Complex.I) • h x₀ =
        ∫ p : ℝ × ℝ, Ψ p := by
      rw [Measure.volume_eq_prod, integral_prod _ hΨ_int]
      refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
      dsimp only [h, Ψ]
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
      rw [RCLike.inner_apply, conj_trivial, mul_comm ξ₀ x₀]
    have hR : ∫ x₁ : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ x₁ (0 : ℝ)) * Complex.I) •
        hardySliceG uc ξ₀ x₁ = ∫ p : ℝ × ℝ, Ψ p := by
      rw [Measure.volume_eq_prod, integral_prod_symm _ hΨ_int]
      refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
      dsimp only [hardySliceG, Ψ]
      simp
    exact hL.trans hR.symm
  have hh_int : Integrable h volume := by
    have hcomp : Integrable (fun p : ℝ × ℝ ↦ uc (WithLp.toLp 2 ![p.1, p.2]))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      have hc := (measurePreserving_e2D.symm.integrable_comp_emb
        e2D.symm.measurableEmbedding).mpr hu_int
      refine hc.congr (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_apply]; rw [e2D_symm_apply]
    exact hcomp.integral_prod_left
  have hh_bd (x₀ : ℝ) : ‖h x₀‖ ≤ (C * Real.sqrt (Real.pi / α)) * Real.exp (-α * x₀ ^ 2) := by
    have hm : Measurable (fun x₁ : ℝ ↦ uc (WithLp.toLp 2 ![x₀, x₁])) :=
      huc_meas.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ by
          fin_cases i
          · exact measurable_const
          · exact measurable_id))
    have hpt (x₁ : ℝ) :
        ‖uc (WithLp.toLp 2 ![x₀, x₁])‖ ≤ C * Real.exp (-α * x₀ ^ 2) * Real.exp (-α * x₁ ^ 2) := by
      have hb := huc_bd (WithLp.toLp 2 ![x₀, x₁])
      rw [norm_toLp_finTwo_sq] at hb
      calc ‖uc (WithLp.toLp 2 ![x₀, x₁])‖
          ≤ C * Real.exp (-α * (x₀ ^ 2 + x₁ ^ 2)) := hb
        _ = C * Real.exp (-α * x₀ ^ 2) * Real.exp (-α * x₁ ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hslice : Integrable (fun x₁ : ℝ ↦ uc (WithLp.toLp 2 ![x₀, x₁])) volume :=
      ((integrable_cexp_neg_real_sq hα).const_mul (C * Real.exp (-α * x₀ ^ 2))).mono'
        hm.aestronglyMeasurable (Eventually.of_forall hpt)
    calc ‖h x₀‖
        ≤ ∫ x₁ : ℝ, ‖uc (WithLp.toLp 2 ![x₀, x₁])‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x₁ : ℝ, C * Real.exp (-α * x₀ ^ 2) * Real.exp (-α * x₁ ^ 2) :=
          integral_mono hslice.norm ((integrable_cexp_neg_real_sq hα).const_mul _) hpt
      _ = (C * Real.sqrt (Real.pi / α)) * Real.exp (-α * x₀ ^ 2) := by
          rw [integral_const_mul, integral_rexp_neg_real_sq hα]; ring
  have hFh_bd (w : ℝ) : ‖fourierTransformC h w‖ ≤
      C₁ * Real.exp (-(β / (4 * Real.pi ^ 2)) * w ^ 2) := by
    rw [fourierTransformC_ofReal, hh_fubini]
    have hFu_pt := hFu (WithLp.toLp 2 ![-w / (2 * Real.pi), 0])
    rw [norm_toLp_finTwo_sq, ← hFuc_eq] at hFu_pt
    refine hFu_pt.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le hC₁)
    have hsq : (-w / (2 * Real.pi)) ^ 2 + 0 ^ 2 = w ^ 2 / (4 * Real.pi ^ 2) := by ring
    rw [hsq]
    have hle : -(β / (4 * Real.pi ^ 2)) * w ^ 2 = -β * (w ^ 2 / (4 * Real.pi ^ 2)) := by ring
    linarith
  obtain ⟨c₀, hc₀⟩ := MeasureTheory.hardy_uncertainty_eq hh_int.aestronglyMeasurable
    hα hβ₁ hC₁ hαβ₁
    (fun x₀ ↦ (hh_bd x₀).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    hFh_bd
  have hFu₀_eval (ξ₀ : ℝ) : 𝓕 uc (WithLp.toLp 2 ![ξ₀, 0]) =
      c₀ * (Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (-(β : ℂ) * (ξ₀ : ℂ) ^ 2) := by
    have hsmul : (fun x : ℝ ↦ c₀ * Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2)) =
        c₀ • fun x : ℝ ↦ Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) := rfl
    rw [← hh_fubini ξ₀, fourier_ae_congr_real hc₀ ξ₀, hsmul,
      Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
      fourier_cexp_neg_real_sq hα ξ₀, hβ_eq, mul_assoc]
  let A : ℂ := c₀ * (Real.sqrt (α / Real.pi) : ℂ)
  refine ⟨A, ?_⟩
  let gA : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ A * Complex.exp (-(α : ℂ) * ‖x‖ ^ 2)
  have hgA_int : Integrable gA volume := by
    refine integrable_finTwo_of_gaussian (by fun_prop) hα (norm_nonneg A) fun x ↦ ?_
    dsimp only [gA]; rw [norm_mul, Complex.norm_exp]; simp [sq]
  have hFgA_eq (ξ : EuclideanSpace ℝ (Fin 2)) : 𝓕 gA ξ = 𝓕 uc ξ := by
    have hξ_eq : ξ = WithLp.toLp 2 ![ξ 0, ξ 1] := by ext i; fin_cases i <;> rfl
    rw [hξ_eq, hfactor₁ (ξ 0) (ξ 1), hFu₀_eval (ξ 0)]
    dsimp only [gA]
    have hsmul : (fun x : EuclideanSpace ℝ (Fin 2) ↦ A * Complex.exp (-(α : ℂ) * ‖x‖ ^ 2)) =
        A • fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(α : ℂ) * ‖x‖ ^ 2) := rfl
    rw [hsmul, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
      fourier_cexp_neg_finTwo_sq hα, hβ_eq, ← hξ_eq]
    have hnorm : ((‖ξ‖ : ℂ) ^ 2) = ((ξ 0 ^ 2 + ξ 1 ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]; congr 1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    have hsqrt_prod : (Real.sqrt (α / Real.pi) : ℂ) * ((Real.pi / α : ℝ) : ℂ) =
        (Real.sqrt (Real.pi / α) : ℂ) := by
      have hp : Real.sqrt (α / Real.pi) * (Real.pi / α) = Real.sqrt (Real.pi / α) := by
        rw [Real.sqrt_div hα.le, Real.sqrt_div Real.pi_pos.le]
        field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr hα]
        rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hα.le]; ring
      exact_mod_cast hp
    calc A * (((Real.pi / α : ℝ) : ℂ) *
            Complex.exp (-(β : ℂ) * ((ξ 0 ^ 2 + ξ 1 ^ 2 : ℝ) : ℂ)))
        = c₀ * ((Real.sqrt (α / Real.pi) : ℂ) * ((Real.pi / α : ℝ) : ℂ)) *
            (Complex.exp (-(β : ℂ) * (ξ 0 : ℂ) ^ 2) *
              Complex.exp (-(β : ℂ) * (ξ 1 : ℂ) ^ 2)) := by
          dsimp only [A]
          rw [← Complex.exp_add, ← mul_assoc c₀, ← mul_assoc (c₀ * _)]
          refine congrArg (fun w ↦ c₀ * (Real.sqrt (α / Real.pi) : ℂ) *
            ((Real.pi / α : ℝ) : ℂ) * w) ?_
          congr 1; push_cast; ring
      _ = c₀ * (Real.sqrt (Real.pi / α) : ℂ) * Complex.exp (-(β : ℂ) * (ξ 0 : ℂ) ^ 2) *
            Complex.exp (-(β : ℂ) * (ξ 1 : ℂ) ^ 2) := by
          rw [hsqrt_prod]; ring
  have hFgA_int : Integrable (𝓕 gA) volume := by
    have heq : 𝓕 gA = 𝓕 uc := funext hFgA_eq
    rwa [heq]
  have huc_gA : uc =ᵐ[volume] gA :=
    fourier_finTwo_ae_injective hu_int hgA_int hFu_int hFgA_int (fun ξ ↦ (hFgA_eq ξ).symm)
  exact hu_uc.trans huc_gA

/-- **Two-dimensional quaternionic Hardy uncertainty principle (supercritical `α * β > π²`)**:
if `‖f x‖ ≤ C * exp (-α ‖x‖²)` and `‖twoSidedQFT f ξ‖ ≤ C * exp (-β * ‖ξ‖²)` with `α > 0`, `β > 0`,
and `α * β > π²`, then `f = 0` almost everywhere. -/
theorem hardy_uncertainty_twoSidedQFT_gt {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf_meas : AEStronglyMeasurable f volume) {α β C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : Real.pi ^ 2 < α * β)
    (hf : ∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2))
    (hFf : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖twoSidedQFT f ξ‖ ≤ C * Real.exp (-β * ‖ξ‖ ^ 2)) :
    f =ᵐ[volume] 0 := by
  have hf₁ : Integrable f volume := by
    have hP_int := integrable_finTwo_of_gaussian
      (splitPlusCLM.continuous.comp_aestronglyMeasurable hf_meas) hα hC
      (fun x ↦ (norm_splitPlusCLM_le (f x)).trans (hf x))
    have hM_int := integrable_finTwo_of_gaussian
      (splitMinusCLM.continuous.comp_aestronglyMeasurable hf_meas) hα hC
      (fun x ↦ (norm_splitMinusCLM_le (f x)).trans (hf x))
    have hrec : f = fun x ↦ recombinePlusCLM (splitPlusCLM (f x)) +
        recombineMinusCLM (splitMinusCLM (f x)) := funext fun x ↦ by
      rw [recombinePlusCLM_apply, recombineMinusCLM_apply,
        ← eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (f x)]
    rw [hrec]
    exact (recombinePlusCLM.integrable_comp hP_int).add (recombineMinusCLM.integrable_comp hM_int)
  have hP_zero : (splitPlusCLM ∘ f) =ᵐ[volume] 0 :=
    complex_hardy_finTwo_gt (splitPlusCLM.continuous.comp_aestronglyMeasurable hf_meas)
      hα hβ hC hαβ (fun x ↦ (norm_splitPlusCLM_le (f x)).trans (hf x)) fun ξ ↦ by
        have h : 𝓕 (splitPlusCLM ∘ f) ξ = splitPlusCLM (twoSidedQFT f (reflectSnd ξ)) := by
          rw [splitPlusCLM_twoSidedQFT hf₁ (reflectSnd ξ), reflectSnd_involutive]; rfl
        rw [h]
        calc ‖splitPlusCLM (twoSidedQFT f (reflectSnd ξ))‖
            ≤ ‖twoSidedQFT f (reflectSnd ξ)‖ := norm_splitPlusCLM_le _
          _ ≤ C * Real.exp (-β * ‖reflectSnd ξ‖ ^ 2) := hFf (reflectSnd ξ)
          _ = C * Real.exp (-β * ‖ξ‖ ^ 2) := by rw [norm_reflectSnd]
  have hM_zero : (splitMinusCLM ∘ f) =ᵐ[volume] 0 :=
    complex_hardy_finTwo_gt (splitMinusCLM.continuous.comp_aestronglyMeasurable hf_meas)
      hα hβ hC hαβ (fun x ↦ (norm_splitMinusCLM_le (f x)).trans (hf x)) fun ξ ↦ by
        have h : 𝓕 (splitMinusCLM ∘ f) ξ = splitMinusCLM (twoSidedQFT f ξ) := by
          rw [splitMinusCLM_twoSidedQFT hf₁ ξ]; rfl
        rw [h]
        exact (norm_splitMinusCLM_le _).trans (hFf ξ)
  filter_upwards [hP_zero, hM_zero] with x hPx hMx
  dsimp only [Function.comp_apply, Pi.zero_apply] at hPx hMx
  exact eq_of_split_eq' (hPx.trans (map_zero splitPlusCLM).symm)
    (hMx.trans (map_zero splitMinusCLM).symm)

/-- **Two-dimensional quaternionic Hardy uncertainty principle (critical regime `α * β = π²`)**:
if `‖f x‖ ≤ C * exp (-α ‖x‖²)` and `‖twoSidedQFT f ξ‖ ≤ C * exp (-β * ‖ξ‖²)` with `α > 0`, `β > 0`,
and `α * β = π²`, then there exists `A : ℍ` such that `f x = A * exp (-α ‖x‖²)` almost
everywhere. -/
theorem hardy_uncertainty_twoSidedQFT_eq {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf_meas : AEStronglyMeasurable f volume) {α β C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 ≤ C) (hαβ : α * β = Real.pi ^ 2)
    (hf : ∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2))
    (hFf : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖twoSidedQFT f ξ‖ ≤ C * Real.exp (-β * ‖ξ‖ ^ 2)) :
    ∃ A : ℍ, f =ᵐ[volume] fun x : EuclideanSpace ℝ (Fin 2) ↦
      A * (Real.exp (-α * ‖x‖ ^ 2) : ℍ) := by
  have hf₁ : Integrable f volume := by
    have hP_int := integrable_finTwo_of_gaussian
      (splitPlusCLM.continuous.comp_aestronglyMeasurable hf_meas) hα hC
      (fun x ↦ (norm_splitPlusCLM_le (f x)).trans (hf x))
    have hM_int := integrable_finTwo_of_gaussian
      (splitMinusCLM.continuous.comp_aestronglyMeasurable hf_meas) hα hC
      (fun x ↦ (norm_splitMinusCLM_le (f x)).trans (hf x))
    have hrec : f = fun x ↦ recombinePlusCLM (splitPlusCLM (f x)) +
        recombineMinusCLM (splitMinusCLM (f x)) := funext fun x ↦ by
      rw [recombinePlusCLM_apply, recombineMinusCLM_apply,
        ← eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (f x)]
    rw [hrec]
    exact (recombinePlusCLM.integrable_comp hP_int).add (recombineMinusCLM.integrable_comp hM_int)
  obtain ⟨AP, hAP⟩ := complex_hardy_finTwo_eq
    (splitPlusCLM.continuous.comp_aestronglyMeasurable hf_meas)
    hα hβ hC hαβ (fun x ↦ (norm_splitPlusCLM_le (f x)).trans (hf x)) fun ξ ↦ by
      have h : 𝓕 (splitPlusCLM ∘ f) ξ = splitPlusCLM (twoSidedQFT f (reflectSnd ξ)) := by
        rw [splitPlusCLM_twoSidedQFT hf₁ (reflectSnd ξ), reflectSnd_involutive]; rfl
      change ‖𝓕 (splitPlusCLM ∘ f) ξ‖ ≤ _
      rw [h]
      calc ‖splitPlusCLM (twoSidedQFT f (reflectSnd ξ))‖
          ≤ ‖twoSidedQFT f (reflectSnd ξ)‖ := norm_splitPlusCLM_le _
        _ ≤ C * Real.exp (-β * ‖reflectSnd ξ‖ ^ 2) := hFf (reflectSnd ξ)
        _ = C * Real.exp (-β * ‖ξ‖ ^ 2) := by rw [norm_reflectSnd]
  obtain ⟨AM, hAM⟩ := complex_hardy_finTwo_eq
    (splitMinusCLM.continuous.comp_aestronglyMeasurable hf_meas)
    hα hβ hC hαβ (fun x ↦ (norm_splitMinusCLM_le (f x)).trans (hf x)) fun ξ ↦ by
      have h : 𝓕 (splitMinusCLM ∘ f) ξ = splitMinusCLM (twoSidedQFT f ξ) := by
        rw [splitMinusCLM_twoSidedQFT hf₁ ξ]; rfl
      change ‖𝓕 (splitMinusCLM ∘ f) ξ‖ ≤ _
      rw [h]
      exact (norm_splitMinusCLM_le _).trans (hFf ξ)
  refine ⟨recombinePlusCLM AP + recombineMinusCLM AM, ?_⟩
  filter_upwards [hAP, hAM] with x hPx hMx
  have hexp_eq : Complex.exp (-(α : ℂ) * ‖x‖ ^ 2) =
      ((Real.exp (-α * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hP_val : splitPlusCLM (f x) = AP * ((Real.exp (-α * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    simpa [hexp_eq] using hPx
  have hM_val : splitMinusCLM (f x) = AM * ((Real.exp (-α * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    simpa [hexp_eq] using hMx
  rw [eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (f x), hP_val, hM_val,
    ← recombinePlusCLM_apply, ← recombineMinusCLM_apply]
  have hr_comm (q : ℍ) (r : ℝ) : q * (r : ℍ) = r • q := by
    rw [Algebra.smul_def, Algebra.commutes]; rfl
  rw [mul_comm AP, ← Complex.real_smul, recombinePlusCLM.map_smul,
    mul_comm AM, ← Complex.real_smul, recombineMinusCLM.map_smul,
    hr_comm _ (Real.exp (-α * ‖x‖ ^ 2)), smul_add]

/-- **Two-dimensional quaternionic Hardy uncertainty principle (subcritical existence regime
`α * β < π²`)**: whenever `α > 0`, `β > 0`, and `α * β < π²`, there exists a nonzero continuous
function `f : EuclideanSpace ℝ (Fin 2) → ℍ` satisfying both Gaussian decay bounds
`‖f x‖ ≤ C * exp (-α ‖x‖²)` and `‖twoSidedQFT f ξ‖ ≤ C * exp (-β * ‖ξ‖²)`. -/
theorem exists_hardy_uncertainty_twoSidedQFT_lt {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < Real.pi ^ 2) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℍ, Continuous f ∧ (∃ x, f x ≠ 0) ∧
      ∃ C > 0, (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2)) ∧
        (∀ ξ : EuclideanSpace ℝ (Fin 2), ‖twoSidedQFT f ξ‖ ≤ C * Real.exp (-β * ‖ξ‖ ^ 2)) := by
  let γ : ℝ := (α + Real.pi ^ 2 / β) / 2
  have h1 : α < Real.pi ^ 2 / β := (lt_div_iff₀ hβ).mpr hαβ
  have hlt : α < γ := by dsimp only [γ]; linarith
  have hγ : 0 < γ := hα.trans hlt
  have hβ_lt : β < Real.pi ^ 2 / γ := by
    have h2 : γ < Real.pi ^ 2 / β := by dsimp only [γ]; linarith
    rw [lt_div_iff₀ hβ] at h2
    exact (lt_div_iff₀ hγ).mpr (by linarith)
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ (Real.exp (-γ * ‖x‖ ^ 2) : ℍ)
  have hf_cont : Continuous f := (continuous_algebraMap ℝ ℍ).comp (by fun_prop)
  let C : ℝ := max 1 (Real.pi / γ)
  refine ⟨f, hf_cont, ⟨0, by simp [f]⟩, C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x ↦ ?_, fun ξ ↦ ?_⟩
  · rw [show ‖f x‖ = Real.exp (-γ * ‖x‖ ^ 2) by
      dsimp only [f]; rw [norm_coe, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
    exact (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖])).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · have hsp_real (r : ℝ) : splitPlusCLM (r : ℍ) = ((r / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [splitPlusCLM_apply]
      apply Complex.ext <;> simp
    have hsm_real (r : ℝ) : splitMinusCLM (r : ℍ) = ((r / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [splitMinusCLM_apply]
      apply Complex.ext <;> simp
    have hFf : twoSidedQFT f ξ =
        (((Real.pi / γ) * Real.exp (-(Real.pi ^ 2 / γ) * ‖ξ‖ ^ 2) : ℝ) : ℍ) := by
      have hf₁ : Integrable f volume := by
        have hP_int := integrable_finTwo_of_gaussian
          (splitPlusCLM.continuous.comp_aestronglyMeasurable hf_cont.aestronglyMeasurable)
          hγ zero_le_one fun x ↦ (norm_splitPlusCLM_le (f x)).trans (by
            dsimp only [f]; rw [norm_coe, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul])
        have hM_int := integrable_finTwo_of_gaussian
          (splitMinusCLM.continuous.comp_aestronglyMeasurable hf_cont.aestronglyMeasurable)
          hγ zero_le_one fun x ↦ (norm_splitMinusCLM_le (f x)).trans (by
            dsimp only [f]; rw [norm_coe, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul])
        have hrec : f = fun x ↦ recombinePlusCLM (splitPlusCLM (f x)) +
            recombineMinusCLM (splitMinusCLM (f x)) := funext fun x ↦ by
          rw [recombinePlusCLM_apply, recombineMinusCLM_apply,
            ← eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus (f x)]
        rw [hrec]
        exact (recombinePlusCLM.integrable_comp hP_int).add
          (recombineMinusCLM.integrable_comp hM_int)
      refine eq_of_split_eq' ?_ ?_
      · rw [splitPlusCLM_twoSidedQFT hf₁ ξ]
        have hfn : (fun x ↦ splitPlusCLM (f x)) =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) •
              fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(γ : ℂ) * ‖x‖ ^ 2) := by
          ext x
          have hexp : Complex.exp (-(γ : ℂ) * (‖x‖ : ℂ) ^ 2) =
              ((Real.exp (-γ * ‖x‖ ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          dsimp only [f, Pi.smul_apply, smul_eq_mul]
          rw [hsp_real, hexp, ← Complex.ofReal_mul, one_div_mul_eq_div]
        rw [hfn, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
          fourier_cexp_neg_finTwo_sq hγ, norm_reflectSnd]
        have hexp : Complex.exp (-((Real.pi ^ 2 / γ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
            ((Real.exp (-(Real.pi ^ 2 / γ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hsp_real, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, one_div_mul_eq_div]
      · rw [splitMinusCLM_twoSidedQFT hf₁ ξ]
        have hfn : (fun x ↦ splitMinusCLM (f x)) =
            ((1 / Real.sqrt 2 : ℝ) : ℂ) •
              fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-(γ : ℂ) * ‖x‖ ^ 2) := by
          ext x
          have hexp : Complex.exp (-(γ : ℂ) * (‖x‖ : ℂ) ^ 2) =
              ((Real.exp (-γ * ‖x‖ ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          dsimp only [f, Pi.smul_apply, smul_eq_mul]
          rw [hsm_real, hexp, ← Complex.ofReal_mul, one_div_mul_eq_div]
        rw [hfn, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
          fourier_cexp_neg_finTwo_sq hγ]
        have hexp : Complex.exp (-((Real.pi ^ 2 / γ : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
            ((Real.exp (-(Real.pi ^ 2 / γ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hsm_real, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, one_div_mul_eq_div]
    rw [hFf, norm_coe, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos Real.pi_pos hγ), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖ξ‖]))
      (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _))

end Quaternion
