module

public import PaperLib.Analysis.Fourier.QuaternionFourier
public import PaperLib.Analysis.Fourier.Uncertainty.BecknerLog
public import PaperLib.Analysis.Fourier.Uncertainty.BecknerPitt
public import PaperLib.Analysis.Fourier.Uncertainty.Heisenberg

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uncertainty Principles and Hausdorff–Young Bound for the Two-Sided QFT

This module establishes the foundational $L^p$ and uncertainty inequalities for the two-sided
Quaternionic Fourier Transform `Quaternion.twoSidedQFT` (and its unitary $L^2$ extension
`Quaternion.twoSidedQFTL2`) on `EuclideanSpace ℝ (Fin 2)` with values in `ℍ := Quaternion ℝ`
under standard Lean axioms:

* `Quaternion.eLpNorm_twoSidedQFT_le`: Hausdorff–Young bound
  `eLpNorm (twoSidedQFT f) p.conjExponent volume ≤ 2 * eLpNorm f p volume` for `f ∈ L¹(ℝ², ℍ)`
  and `1 ≤ p ≤ 2`.
* `Quaternion.beckner_pitt_twoSidedQFT`: Beckner's sharp 2D Pitt inequality for `twoSidedQFT` on
  `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)` for `0 ≤ α < 2`.
* `Quaternion.beckner_logarithmic_uncertainty_twoSidedQFT`: Beckner's sharp 2D logarithmic
  uncertainty principle for `twoSidedQFT` on `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`.
* `Quaternion.isotropic_heisenberg_uncertainty_twoSidedQFT`: isotropic 2D Heisenberg–Pauli–Weyl
  uncertainty principle for `twoSidedQFT` on `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`.
* `Quaternion.donoho_stark_twoSidedQFTL2`, `Quaternion.donoho_stark_twoSidedQFT`: quantitative
  Donoho–Stark / Matolcsi–Szűcs finite-measure concentration uncertainty for `twoSidedQFTL2` on
  `Lp ℍ 2 volume` and `twoSidedQFT` on `L¹ ∩ L²`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion FourierTransform RealInnerProductSpace SchwartzMap ENNReal Real

namespace Quaternion

/-! ### Section 1: Hausdorff–Young inequality for the two-sided QFT -/

private lemma norm_le_norm_splitPlus_add_norm_splitMinus (q : ℍ) :
    ‖q‖ ≤ ‖splitPlusCLM q‖ + ‖splitMinusCLM q‖ := by
  have hsq : ‖q‖ ^ 2 ≤ (‖splitPlusCLM q‖ + ‖splitMinusCLM q‖) ^ 2 := by
    rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq]
    nlinarith [norm_nonneg (splitPlusCLM q), norm_nonneg (splitMinusCLM q)]
  nlinarith [norm_nonneg q, norm_nonneg (splitPlusCLM q), norm_nonneg (splitMinusCLM q)]

/-- **Hausdorff–Young inequality for the two-sided Quaternionic Fourier Transform**: for every
integrable `f : EuclideanSpace ℝ (Fin 2) → ℍ` and every `1 ≤ p ≤ 2` (`p : ℝ≥0∞`),
`eLpNorm (twoSidedQFT f) p.conjExponent volume ≤ 2 * eLpNorm f p volume`. -/
theorem eLpNorm_twoSidedQFT_le {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (twoSidedQFT f) p.conjExponent volume ≤ 2 * eLpNorm f p volume := by
  have hq : 1 ≤ p.conjExponent := (ENNReal.HolderConjugate.conjExponent hp₁).symm.one_le
  have hpt : ∀ ω : EuclideanSpace ℝ (Fin 2),
      ‖twoSidedQFT f ω‖ ≤
        ‖splitPlusCLM (twoSidedQFT f ω)‖ + ‖splitMinusCLM (twoSidedQFT f ω)‖ :=
    fun ω ↦ norm_le_norm_splitPlus_add_norm_splitMinus (twoSidedQFT f ω)
  have hmP : AEStronglyMeasurable
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖splitPlusCLM (twoSidedQFT f ω)‖) volume :=
    (splitPlusCLM.continuous.comp (continuous_twoSidedQFT hf₁)).norm.aestronglyMeasurable
  have hmM : AEStronglyMeasurable
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖splitMinusCLM (twoSidedQFT f ω)‖) volume :=
    (splitMinusCLM.continuous.comp (continuous_twoSidedQFT hf₁)).norm.aestronglyMeasurable
  have hP_eq :
      eLpNorm (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖splitPlusCLM (twoSidedQFT f ω)‖)
        p.conjExponent volume =
      eLpNorm (𝓕 (fun x ↦ splitPlusCLM (f x))) p.conjExponent volume := by
    have hfun : (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖splitPlusCLM (twoSidedQFT f ω)‖) =
        fun ω ↦ ‖((𝓕 (fun x ↦ splitPlusCLM (f x))) ∘ reflectSnd) ω‖ :=
      funext fun ω ↦ by simp [splitPlusCLM_twoSidedQFT hf₁ ω]
    have hm_ref : AEStronglyMeasurable
        ((𝓕 (fun x ↦ splitPlusCLM (f x))) ∘ reflectSnd) volume :=
      ((splitPlusCLM.integrable_comp hf₁).continuous_fourier.comp
        reflectSnd.continuous).aestronglyMeasurable
    rw [hfun, eLpNorm_norm ((𝓕 (fun x ↦ splitPlusCLM (f x))) ∘ reflectSnd) hm_ref,
      eLpNorm_comp_measurePreserving
        ((splitPlusCLM.integrable_comp hf₁).continuous_fourier.aestronglyMeasurable)
        measurePreserving_reflectSnd]
  have hM_eq :
      eLpNorm (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖splitMinusCLM (twoSidedQFT f ω)‖)
        p.conjExponent volume =
      eLpNorm (𝓕 (fun x ↦ splitMinusCLM (f x))) p.conjExponent volume := by
    have hfun : (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖splitMinusCLM (twoSidedQFT f ω)‖) =
        fun ω ↦ ‖𝓕 (fun x ↦ splitMinusCLM (f x)) ω‖ :=
      funext fun ω ↦ by rw [splitMinusCLM_twoSidedQFT hf₁ ω]
    rw [hfun, eLpNorm_norm (𝓕 (fun x ↦ splitMinusCLM (f x)))
      ((splitMinusCLM.integrable_comp hf₁).continuous_fourier.aestronglyMeasurable)]
  have hP_le : eLpNorm (fun x ↦ splitPlusCLM (f x)) p volume ≤ eLpNorm f p volume := by
    refine eLpNorm_mono_eNorm
      (splitPlusCLM.continuous.comp_aestronglyMeasurable hf₁.aestronglyMeasurable) fun x ↦ ?_
    rw [eNorm_le_iff_norm_le]
    have hsq := norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)
    nlinarith [norm_nonneg (f x), norm_nonneg (splitPlusCLM (f x)),
      norm_nonneg (splitMinusCLM (f x))]
  have hM_le : eLpNorm (fun x ↦ splitMinusCLM (f x)) p volume ≤ eLpNorm f p volume := by
    refine eLpNorm_mono_eNorm
      (splitMinusCLM.continuous.comp_aestronglyMeasurable hf₁.aestronglyMeasurable) fun x ↦ ?_
    rw [eNorm_le_iff_norm_le]
    have hsq := norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)
    nlinarith [norm_nonneg (f x), norm_nonneg (splitPlusCLM (f x)),
      norm_nonneg (splitMinusCLM (f x))]
  calc eLpNorm (twoSidedQFT f) p.conjExponent volume
      ≤ eLpNorm (fun ω : EuclideanSpace ℝ (Fin 2) ↦
          ‖splitPlusCLM (twoSidedQFT f ω)‖ + ‖splitMinusCLM (twoSidedQFT f ω)‖)
          p.conjExponent volume :=
        eLpNorm_mono (continuous_twoSidedQFT hf₁).aestronglyMeasurable
          fun ω ↦ (hpt ω).trans (le_abs_self _)
    _ ≤ eLpNorm (fun ω ↦ ‖splitPlusCLM (twoSidedQFT f ω)‖) p.conjExponent volume +
          eLpNorm (fun ω ↦ ‖splitMinusCLM (twoSidedQFT f ω)‖) p.conjExponent volume :=
        eLpNorm_add_le hq
    _ = eLpNorm (𝓕 (fun x ↦ splitPlusCLM (f x))) p.conjExponent volume +
          eLpNorm (𝓕 (fun x ↦ splitMinusCLM (f x))) p.conjExponent volume := by
        rw [hP_eq, hM_eq]
    _ ≤ eLpNorm (fun x ↦ splitPlusCLM (f x)) p volume +
          eLpNorm (fun x ↦ splitMinusCLM (f x)) p volume :=
        add_le_add ((splitPlusCLM.integrable_comp hf₁).eLpNorm_fourier_le hp₁ hp₂)
          ((splitMinusCLM.integrable_comp hf₁).eLpNorm_fourier_le hp₁ hp₂)
    _ ≤ eLpNorm f p volume + eLpNorm f p volume := add_le_add hP_le hM_le
    _ = 2 * eLpNorm f p volume := (two_mul _).symm

/-! ### Section 2: Beckner's sharp 2D Pitt, logarithmic, and Heisenberg uncertainty principles -/

private lemma integrable_rpow_neg_mul_norm_sq_finTwo_qft
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) {α : ℝ} (hα_lo : -2 < α) (hα_hi : α < 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-α) * ‖g x‖ ^ 2) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  let C0 := SchwartzMap.seminorm ℝ 0 0 g
  let C2 := SchwartzMap.seminorm ℝ 2 0 g
  let C : ℝ := max 0 (max C0 C2)
  have hC : 0 ≤ C := le_max_left _ _
  have hbd0 (x : EuclideanSpace ℝ (Fin 2)) : ‖g x‖ ≤ C := by
    have h0 : ‖g x‖ ≤ C0 := by
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 g x
    exact h0.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hbd2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 * ‖g x‖ ≤ C := by
    have h2 : ‖x‖ ^ 2 * ‖g x‖ ≤ C2 := by
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 2 0 g x
    exact h2.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have hIoc : IntegrableOn (fun p : ℝ × ℝ ↦ C ^ 2 * p.1 ^ (1 - α))
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ C ^ 2 * r ^ (1 - α)) (Ioc (0 : ℝ) 1) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (show (-1 : ℝ) < 1 - α by linarith)
        (a := 0) (b := 1)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
      exact hi.const_mul _
    have hmul : Integrable (fun p : ℝ × ℝ ↦ (C ^ 2 * p.1 ^ (1 - α)) * (1 : ℝ))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hIoi : IntegrableOn (fun p : ℝ × ℝ ↦ C ^ 2 * p.1 ^ (-3 - α))
      (Ioi (1 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have h1 : IntegrableOn (fun r : ℝ ↦ C ^ 2 * r ^ (-3 - α)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (show (-3 - α : ℝ) < -1 by linarith) zero_lt_one).const_mul _
    have hmul : Integrable (fun p : ℝ × ℝ ↦ (C ^ 2 * p.1 ^ (-3 - α)) * (1 : ℝ))
        ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
      h1.mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hmul
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (‖polarVec2D p.1 p.2‖ ^ (-α) * ‖g (polarVec2D p.1 p.2)‖ ^ 2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ ‖polarVec2D p.1 p.2‖ ^ (-α) :=
      (continuous_norm.comp continuous_polarVec2D).measurable.pow_const _
    have h2 : Measurable fun p : ℝ × ℝ ↦ ‖g (polarVec2D p.1 p.2)‖ ^ 2 :=
      ((continuous_norm.comp (g.continuous.comp continuous_polarVec2D)).pow 2).measurable
    exact (measurable_fst.smul (h1.mul h2)).aestronglyMeasurable
  have hunion : Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi =
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) ∪ (Ioi (1 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [← union_prod, Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hunion, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine hIoc.mono' (hm.mono_set (by intro p hp; exact ⟨Ioc_subset_Ioi_self hp.1, hp.2⟩)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := hp.1.1
    rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity),
      ← mul_assoc]
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one p.1]
    rw [← Real.rpow_add hr, show (1 : ℝ) + (-α) = 1 - α by ring, mul_comm (p.1 ^ (1 - α))]
    gcongr
    exact hbd0 (polarVec2D p.1 p.2)
  · refine hIoi.mono' (hm.mono_set (by
        intro p hp; exact ⟨Ioi_subset_Ioi zero_le_one hp.1, hp.2⟩)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := zero_lt_one.trans hp.1
    rw [smul_eq_mul, norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)]
    have h2 := hbd2 (polarVec2D p.1 p.2)
    rw [norm_polarVec2D_of_nonneg hr.le] at h2
    have hsq : p.1 ^ 4 * ‖g (polarVec2D p.1 p.2)‖ ^ 2 ≤ C ^ 2 := by
      have hmul : (p.1 ^ 2 * ‖g (polarVec2D p.1 p.2)‖) ^ 2 ≤ C ^ 2 := by gcongr
      linarith [show (p.1 ^ 2 * ‖g (polarVec2D p.1 p.2)‖) ^ 2 =
        p.1 ^ 4 * ‖g (polarVec2D p.1 p.2)‖ ^ 2 by ring]
    have hpow : p.1 * p.1 ^ (-α) = p.1 ^ (-3 - α) * p.1 ^ 4 := by
      conv_lhs => arg 1; rw [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr, show p.1 ^ 4 = p.1 ^ (4 : ℝ) by norm_cast, ← Real.rpow_add hr]
      congr 1; ring
    calc p.1 * (p.1 ^ (-α) * ‖g (polarVec2D p.1 p.2)‖ ^ 2)
        = (p.1 * p.1 ^ (-α)) * ‖g (polarVec2D p.1 p.2)‖ ^ 2 := by ring
      _ = p.1 ^ (-3 - α) * (p.1 ^ 4 * ‖g (polarVec2D p.1 p.2)‖ ^ 2) := by rw [hpow]; ring
      _ ≤ p.1 ^ (-3 - α) * C ^ 2 := by gcongr
      _ = C ^ 2 * p.1 ^ (-3 - α) := by ring

private lemma integral_reflectSnd_comp {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    (∫ ω : EuclideanSpace ℝ (Fin 2), φ (reflectSnd ω)) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), φ ξ :=
  measurePreserving_reflectSnd.integral_comp reflectSnd.toHomeomorph.measurableEmbedding φ

/-- **Beckner's (1995) sharp two-dimensional Pitt inequality for the two-sided QFT**:
for every quaternionic Schwartz function `f ∈ 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)` and every
`0 ≤ α < 2`,
`∫ ω, ‖ω‖ ^ (-α) * ‖twoSidedQFT f ω‖ ^ 2 ≤
  π ^ α * (Real.Gamma ((2 - α) / 4) / Real.Gamma ((2 + α) / 4)) ^ 2 * ∫ x, ‖x‖ ^ α * ‖f x‖ ^ 2`. -/
theorem beckner_pitt_twoSidedQFT (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 2) :
    ∫ ω : EuclideanSpace ℝ (Fin 2), ‖ω‖ ^ (-α) * ‖twoSidedQFT f ω‖ ^ 2 ≤
      Real.pi ^ α * (Real.Gamma ((2 - α) / 4) / Real.Gamma ((2 + α) / 4)) ^ 2 *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ α * ‖f x‖ ^ 2 := by
  let fP : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM splitPlusCLM
  let fM : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM splitMinusCLM
  have hf_int := f.integrable (μ := volume)
  have hqft_split (ω : EuclideanSpace ℝ (Fin 2)) :
      ‖ω‖ ^ (-α) * ‖twoSidedQFT f ω‖ ^ 2 =
        ‖reflectSnd ω‖ ^ (-α) * ‖𝓕 fP (reflectSnd ω)‖ ^ 2 +
          ‖ω‖ ^ (-α) * ‖𝓕 fM ω‖ ^ 2 := by
    rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFT f ω),
      splitPlusCLM_twoSidedQFT hf_int ω, splitMinusCLM_twoSidedQFT hf_int ω,
      norm_reflectSnd]
    change ‖ω‖ ^ (-α) *
        (‖𝓕 (fP : EuclideanSpace ℝ (Fin 2) → ℂ) (reflectSnd ω)‖ ^ 2 +
          ‖𝓕 (fM : EuclideanSpace ℝ (Fin 2) → ℂ) ω‖ ^ 2) = _
    rw [← SchwartzMap.fourier_coe fP, ← SchwartzMap.fourier_coe fM]
    ring
  have hf_split (x : EuclideanSpace ℝ (Fin 2)) :
      ‖x‖ ^ α * ‖f x‖ ^ 2 = ‖x‖ ^ α * ‖fP x‖ ^ 2 + ‖x‖ ^ α * ‖fM x‖ ^ 2 := by
    rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)]
    change ‖x‖ ^ α * (‖fP x‖ ^ 2 + ‖fM x‖ ^ 2) = _
    ring
  have hint_FP : Integrable
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖reflectSnd ω‖ ^ (-α) * ‖𝓕 fP (reflectSnd ω)‖ ^ 2)
      volume :=
    (measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mpr
      (integrable_rpow_neg_mul_norm_sq_finTwo_qft (𝓕 fP) (by linarith) hα_lt)
  have hint_FM : Integrable
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ‖ω‖ ^ (-α) * ‖𝓕 fM ω‖ ^ 2) volume :=
    integrable_rpow_neg_mul_norm_sq_finTwo_qft (𝓕 fM) (by linarith) hα_lt
  have hint_fP : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ α * ‖fP x‖ ^ 2) volume := by
    simpa using integrable_rpow_neg_mul_norm_sq_finTwo_qft fP (α := -α) (by linarith) (by linarith)
  have hint_fM : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ α * ‖fM x‖ ^ 2) volume := by
    simpa using integrable_rpow_neg_mul_norm_sq_finTwo_qft fM (α := -α) (by linarith) (by linarith)
  rw [integral_congr_ae (Filter.Eventually.of_forall hqft_split), integral_add hint_FP hint_FM,
    integral_reflectSnd_comp (φ := fun ξ ↦ ‖ξ‖ ^ (-α) * ‖𝓕 fP ξ‖ ^ 2),
    integral_congr_ae (Filter.Eventually.of_forall hf_split), integral_add hint_fP hint_fM,
    mul_add]
  exact add_le_add (SchwartzMap.beckner_pitt_finTwo fP hα_nn hα_lt)
    (SchwartzMap.beckner_pitt_finTwo fM hα_nn hα_lt)

/-- **Beckner's (1995) sharp two-dimensional logarithmic uncertainty principle for the two-sided
QFT**: for every quaternionic Schwartz function `f ∈ 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`,
`(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log π) * ∫ ‖f‖² ≤
  ∫ log ‖x‖ * ‖f x‖² + ∫ log ‖ω‖ * ‖twoSidedQFT f ω‖²`. -/
theorem beckner_logarithmic_uncertainty_twoSidedQFT (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log Real.pi) *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ω : EuclideanSpace ℝ (Fin 2), Real.log ‖ω‖ * ‖twoSidedQFT f ω‖ ^ 2) := by
  let fP : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM splitPlusCLM
  let fM : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM splitMinusCLM
  have hf_int := f.integrable (μ := volume)
  have hf_sq_split (x : EuclideanSpace ℝ (Fin 2)) :
      ‖f x‖ ^ 2 = ‖fP x‖ ^ 2 + ‖fM x‖ ^ 2 :=
    norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)
  have hf_log_split (x : EuclideanSpace ℝ (Fin 2)) :
      Real.log ‖x‖ * ‖f x‖ ^ 2 = Real.log ‖x‖ * ‖fP x‖ ^ 2 + Real.log ‖x‖ * ‖fM x‖ ^ 2 := by
    rw [hf_sq_split]; ring
  have hqft_log_split (ω : EuclideanSpace ℝ (Fin 2)) :
      Real.log ‖ω‖ * ‖twoSidedQFT f ω‖ ^ 2 =
        Real.log ‖reflectSnd ω‖ * ‖𝓕 fP (reflectSnd ω)‖ ^ 2 +
          Real.log ‖ω‖ * ‖𝓕 fM ω‖ ^ 2 := by
    rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFT f ω),
      splitPlusCLM_twoSidedQFT hf_int ω, splitMinusCLM_twoSidedQFT hf_int ω,
      norm_reflectSnd]
    change Real.log ‖ω‖ *
        (‖𝓕 (fP : EuclideanSpace ℝ (Fin 2) → ℂ) (reflectSnd ω)‖ ^ 2 +
          ‖𝓕 (fM : EuclideanSpace ℝ (Fin 2) → ℂ) ω‖ ^ 2) = _
    rw [← SchwartzMap.fourier_coe fP, ← SchwartzMap.fourier_coe fM]
    ring
  have hint_sqP : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖fP x‖ ^ 2) volume := by
    simpa using fP.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have hint_sqM : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖fM x‖ ^ 2) volume := by
    simpa using fM.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have hint_FP : Integrable
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖reflectSnd ω‖ * ‖𝓕 fP (reflectSnd ω)‖ ^ 2)
      volume :=
    (measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mpr
      (SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo (𝓕 fP))
  rw [integral_congr_ae (Filter.Eventually.of_forall hf_sq_split), integral_add hint_sqP hint_sqM,
    integral_congr_ae (Filter.Eventually.of_forall hf_log_split),
    integral_add (SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo fP)
      (SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo fM),
    integral_congr_ae (Filter.Eventually.of_forall hqft_log_split),
    integral_add hint_FP (SchwartzMap.integrable_log_norm_mul_norm_sq_finTwo (𝓕 fM)),
    integral_reflectSnd_comp (φ := fun ξ ↦ Real.log ‖ξ‖ * ‖𝓕 fP ξ‖ ^ 2), mul_add]
  have hP := SchwartzMap.beckner_logarithmic_uncertainty_finTwo fP
  have hM := SchwartzMap.beckner_logarithmic_uncertainty_finTwo fM
  linarith

/-- **Isotropic 2D Heisenberg–Pauli–Weyl uncertainty principle for the two-sided QFT**:
for all spatial and frequency centers `x₀, ω₀ : EuclideanSpace ℝ (Fin 2)` and every quaternionic
Schwartz function `f ∈ 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`,
`4 * (∫ x, ‖f x‖ ^ 2) ^ 2 ≤
  16 * π ^ 2 * (∫ x, ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ω, ‖ω - ω₀‖ ^ 2 * ‖twoSidedQFT f ω‖ ^ 2)`. -/
theorem isotropic_heisenberg_uncertainty_twoSidedQFT
    (x₀ ω₀ : EuclideanSpace ℝ (Fin 2)) (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    4 * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ 2 ≤
      16 * Real.pi ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) *
        (∫ ω : EuclideanSpace ℝ (Fin 2), ‖ω - ω₀‖ ^ 2 * ‖twoSidedQFT f ω‖ ^ 2) := by
  let fP : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM splitPlusCLM
  let fM : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := f.postcompCLM splitMinusCLM
  have hf_int := f.integrable (μ := volume)
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) ^ 2 = 4 := by
    simp; norm_num
  have hP := SchwartzMap.isotropic_heisenberg_uncertainty x₀ (reflectSnd ω₀) fP
  have hM := SchwartzMap.isotropic_heisenberg_uncertainty x₀ ω₀ fM
  rw [hfin] at hP hM
  set AP : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), ‖fP x‖ ^ 2
  set AM : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), ‖fM x‖ ^ 2
  set BP : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - x₀‖ ^ 2 * ‖fP x‖ ^ 2
  set BM : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - x₀‖ ^ 2 * ‖fM x‖ ^ 2
  set CP : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ - reflectSnd ω₀‖ ^ 2 * ‖𝓕 fP ξ‖ ^ 2
  set CM : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ - ω₀‖ ^ 2 * ‖𝓕 fM ξ‖ ^ 2
  have hAP : 0 ≤ AP := integral_nonneg fun _ ↦ sq_nonneg _
  have hAM : 0 ≤ AM := integral_nonneg fun _ ↦ sq_nonneg _
  have hBP : 0 ≤ BP := integral_nonneg fun _ ↦ by positivity
  have hBM : 0 ≤ BM := integral_nonneg fun _ ↦ by positivity
  have hCP : 0 ≤ CP := integral_nonneg fun _ ↦ by positivity
  have hCM : 0 ≤ CM := integral_nonneg fun _ ↦ by positivity
  have hP_sqrt : 2 * AP ≤ 4 * Real.pi * (Real.sqrt BP * Real.sqrt CP) := by
    have hrhs : 16 * Real.pi ^ 2 * BP * CP =
        (4 * Real.pi * (Real.sqrt BP * Real.sqrt CP)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hBP, Real.sq_sqrt hCP]; ring
    have hs := Real.sqrt_le_sqrt hP
    have h4 : (4 : ℝ) * AP ^ 2 = (2 * AP) ^ 2 := by ring
    rw [h4, hrhs, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hs
    exact hs
  have hM_sqrt : 2 * AM ≤ 4 * Real.pi * (Real.sqrt BM * Real.sqrt CM) := by
    have hrhs : 16 * Real.pi ^ 2 * BM * CM =
        (4 * Real.pi * (Real.sqrt BM * Real.sqrt CM)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hBM, Real.sq_sqrt hCM]; ring
    have hs := Real.sqrt_le_sqrt hM
    have h4 : (4 : ℝ) * AM ^ 2 = (2 * AM) ^ 2 := by ring
    rw [h4, hrhs, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hs
    exact hs
  have hcs : (Real.sqrt BP * Real.sqrt CP + Real.sqrt BM * Real.sqrt CM) ^ 2 ≤
      (BP + BM) * (CP + CM) := by
    have hsq : 0 ≤ (Real.sqrt BP * Real.sqrt CM - Real.sqrt BM * Real.sqrt CP) ^ 2 := sq_nonneg _
    have hsqP : Real.sqrt BP ^ 2 = BP := Real.sq_sqrt hBP
    have hsqM : Real.sqrt BM ^ 2 = BM := Real.sq_sqrt hBM
    have hsqCP : Real.sqrt CP ^ 2 = CP := Real.sq_sqrt hCP
    have hsqCM : Real.sqrt CM ^ 2 = CM := Real.sq_sqrt hCM
    nlinarith
  have hsum_sq : 4 * (AP + AM) ^ 2 ≤ 16 * Real.pi ^ 2 * (BP + BM) * (CP + CM) := by
    have hsum_lin : 2 * (AP + AM) ≤
        4 * Real.pi * (Real.sqrt BP * Real.sqrt CP + Real.sqrt BM * Real.sqrt CM) := by
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hsum_lin 2
    calc 4 * (AP + AM) ^ 2 = (2 * (AP + AM)) ^ 2 := by ring
      _ ≤ (4 * Real.pi * (Real.sqrt BP * Real.sqrt CP + Real.sqrt BM * Real.sqrt CM)) ^ 2 := hpow
      _ = 16 * Real.pi ^ 2 * (Real.sqrt BP * Real.sqrt CP + Real.sqrt BM * Real.sqrt CM) ^ 2 := by
          ring
      _ ≤ 16 * Real.pi ^ 2 * ((BP + BM) * (CP + CM)) := by gcongr
      _ = 16 * Real.pi ^ 2 * (BP + BM) * (CP + CM) := by ring
  have hint_sqP : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖fP x‖ ^ 2) volume := by
    simpa using fP.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have hint_sqM : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖fM x‖ ^ 2) volume := by
    simpa using fM.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have hint_pos (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (c : EuclideanSpace ℝ (Fin 2)) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖ ^ 2 * ‖g x‖ ^ 2) volume := by
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ‖g x‖ ^ 2) volume :=
      g.integrable_norm_pow_mul_norm_sq (μ := volume) 2
    have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖g x‖ ^ 2) volume := by
      simpa using g.integrable_norm_pow_mul_norm_sq (μ := volume) 0
    refine ((h2.add (h0.const_mul (‖c‖ ^ 2))).const_mul 2).mono'
      ((((continuous_id.sub continuous_const).norm.pow 2).mul
        (g.continuous.norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : ‖x - c‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖c‖ ^ 2) := by
      have h1 : ‖x - c‖ ≤ ‖x‖ + ‖c‖ := norm_sub_le x c
      have h2' : (‖x - c‖) ^ 2 ≤ (‖x‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖x‖ - ‖c‖)]
    calc ‖x - c‖ ^ 2 * ‖g x‖ ^ 2 ≤ (2 * (‖x‖ ^ 2 + ‖c‖ ^ 2)) * ‖g x‖ ^ 2 := by gcongr
      _ = 2 * (‖x‖ ^ 2 * ‖g x‖ ^ 2 + ‖c‖ ^ 2 * ‖g x‖ ^ 2) := by ring
  have hA_eq : (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) = AP + AM := by
    have hpt (x : EuclideanSpace ℝ (Fin 2)) : ‖f x‖ ^ 2 = ‖fP x‖ ^ 2 + ‖fM x‖ ^ 2 :=
      norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hint_sqP hint_sqM]
  have hB_eq : (∫ x : EuclideanSpace ℝ (Fin 2), ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2) = BP + BM := by
    have hpt (x : EuclideanSpace ℝ (Fin 2)) :
        ‖x - x₀‖ ^ 2 * ‖f x‖ ^ 2 = ‖x - x₀‖ ^ 2 * ‖fP x‖ ^ 2 + ‖x - x₀‖ ^ 2 * ‖fM x‖ ^ 2 := by
      have hsq : ‖f x‖ ^ 2 = ‖fP x‖ ^ 2 + ‖fM x‖ ^ 2 :=
        norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (f x)
      rw [hsq]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (hint_pos fP x₀) (hint_pos fM x₀)]
  have hC_eq :
      (∫ ω : EuclideanSpace ℝ (Fin 2), ‖ω - ω₀‖ ^ 2 * ‖twoSidedQFT f ω‖ ^ 2) = CP + CM := by
    have hpt (ω : EuclideanSpace ℝ (Fin 2)) :
        ‖ω - ω₀‖ ^ 2 * ‖twoSidedQFT f ω‖ ^ 2 =
          ‖reflectSnd ω - reflectSnd ω₀‖ ^ 2 * ‖𝓕 fP (reflectSnd ω)‖ ^ 2 +
            ‖ω - ω₀‖ ^ 2 * ‖𝓕 fM ω‖ ^ 2 := by
      have h1 : ‖twoSidedQFT f ω‖ ^ 2 =
          ‖𝓕 fP (reflectSnd ω)‖ ^ 2 + ‖𝓕 fM ω‖ ^ 2 := by
        rw [norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFT f ω),
          splitPlusCLM_twoSidedQFT hf_int ω, splitMinusCLM_twoSidedQFT hf_int ω]
        rfl
      rw [h1, ← map_sub reflectSnd ω ω₀, norm_reflectSnd]
      ring
    have hint_ref : Integrable
        (fun ω : EuclideanSpace ℝ (Fin 2) ↦
          ‖reflectSnd ω - reflectSnd ω₀‖ ^ 2 * ‖𝓕 fP (reflectSnd ω)‖ ^ 2) volume :=
      (measurePreserving_reflectSnd.integrable_comp_emb
        reflectSnd.toHomeomorph.measurableEmbedding).mpr (hint_pos (𝓕 fP) (reflectSnd ω₀))
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add hint_ref (hint_pos (𝓕 fM) ω₀),
      integral_reflectSnd_comp (φ := fun ξ ↦ ‖ξ - reflectSnd ω₀‖ ^ 2 * ‖𝓕 fP ξ‖ ^ 2)]
  rw [hA_eq, hB_eq, hC_eq]
  exact hsum_sq

/-! ### Section 3: Donoho–Stark / Matolcsi–Szűcs finite-measure uncertainty for the two-sided QFT -/

private lemma integral_norm_sq_eq_lp_norm_sq' {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ‖f‖ = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
    congr 2; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  rw [h1, integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Real.rpow_two ‖f x‖),
    ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num

private lemma integral_norm_sq_add_compl {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    (∫ x in S, ‖f x‖ ^ 2) + (∫ x in Sᶜ, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖f x‖ ^ 2) volume := by
    simpa using (Lp.memLp f).integrable_norm_pow two_ne_zero
  rw [integral_add_compl hS hint, integral_norm_sq_eq_lp_norm_sq']

private lemma rpow_half_le_sq_le {a b : ℝ} (ha : 0 ≤ a)
    (h : a ^ (1 / 2 : ℝ) ≤ b) : a ≤ b ^ 2 := by
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg ha _) h 2
  rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hp

private lemma le_rpow_half_of_sq_le {a b : ℝ} (ha : 0 ≤ a)
    (h : a ^ 2 ≤ b) : a ≤ b ^ (1 / 2 : ℝ) := by
  have hs := Real.rpow_le_rpow (sq_nonneg a) h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← Real.rpow_natCast a 2, ← Real.rpow_mul ha,
    show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hs

private lemma setIntegral_norm_add_le_sqrt {E : Type*} [NormedAddCommGroup E]
    {u v : EuclideanSpace ℝ (Fin 2) → E} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    (∫ x in S, ‖u x + v x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫ x in S, ‖u x‖ ^ 2) ^ (1 / 2 : ℝ) + (∫ x in S, ‖v x‖ ^ 2) ^ (1 / 2 : ℝ) := by
  let uS := (hu.restrict S).toLp u
  let vS := (hv.restrict S).toLp v
  have hnorm_eq (w : EuclideanSpace ℝ (Fin 2) → E) (hw : MemLp w 2 volume) :
      (∫ x in S, ‖w x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖(hw.restrict S).toLp w‖ := by
    have h1 : ‖(hw.restrict S).toLp w‖ = (∫ x in S, ‖w x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        ((hw.restrict S).aestronglyMeasurable.norm.aemeasurable.pow
          aemeasurable_const).aestronglyMeasurable]
      congr 2
      refine lintegral_congr_ae ?_
      filter_upwards [(hw.restrict S).coeFn_toLp] with x hx
      rw [hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    rw [h1, setIntegral_congr_fun hS fun x _ ↦ Real.rpow_two ‖w x‖]
  have huv_eq : (∫ x in S, ‖u x + v x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖uS + vS‖ := by
    change (∫ x in S, ‖(u + v) x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖uS + vS‖
    rw [hnorm_eq (u + v) (hu.add hv)]
    congr 1
  rw [huv_eq, hnorm_eq u hu, hnorm_eq v hv]
  exact norm_add_le uS vS

/-- **Donoho–Stark quantitative finite-measure uncertainty principle for
`Quaternion.twoSidedQFTL2`**: if `f ∈ Lp ℍ 2 volume` is nonzero, `εΛ`-concentrated on a measurable
set `Λ`, and `twoSidedQFTL2 f` is `εΞ`-concentrated on a measurable set `Ξ` with `0 ≤ εΛ`,
`0 ≤ εΞ`, and `εΛ + εΞ < 1`, then `ENNReal.ofReal ((1 - εΛ - εΞ) ^ 2) ≤ volume Λ * volume Ξ`. -/
theorem donoho_stark_twoSidedQFTL2
    {f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))} (hf : f ≠ 0)
    {Λ Ξ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : MeasurableSet Λ) (hΞ : MeasurableSet Ξ)
    {εΛ εΞ : ℝ} (hεΛ : 0 ≤ εΛ) (hεΞ : 0 ≤ εΞ) (hε : εΛ + εΞ < 1)
    (hconcΛ : (∫ x in Λᶜ, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ εΛ * ‖f‖)
    (hconcΞ : (∫ ω in Ξᶜ, ‖twoSidedQFTL2 f ω‖ ^ 2) ^ (1 / 2 : ℝ) ≤ εΞ * ‖f‖) :
    ENNReal.ofReal ((1 - εΛ - εΞ) ^ 2) ≤ volume Λ * volume Ξ := by
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have h1m : 0 < 1 - εΛ - εΞ := by linarith
  have hΞ_pos : 0 < volume Ξ := by
    by_contra hΞ0
    rw [not_lt, nonpos_iff_eq_zero] at hΞ0
    have h_intΞ0 : ∫ ω in Ξ, ‖twoSidedQFTL2 f ω‖ ^ 2 = 0 := by
      rw [Measure.restrict_eq_zero.mpr hΞ0, integral_zero_measure]
    have h_split := integral_norm_sq_add_compl (twoSidedQFTL2 f) hΞ
    rw [h_intΞ0, zero_add, norm_twoSidedQFTL2] at h_split
    have h_compl_sq := rpow_half_le_sq_le (integral_nonneg fun _ ↦ sq_nonneg _) hconcΞ
    have hεΞ_sq : (εΞ * ‖f‖) ^ 2 = εΞ ^ 2 * ‖f‖ ^ 2 := by ring
    have hεΞ_lt1 : εΞ < 1 := by linarith
    have hlt : εΞ ^ 2 * ‖f‖ ^ 2 < 1 * ‖f‖ ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos hf_pos)
    linarith
  have hΛ_pos : 0 < volume Λ := by
    by_contra hΛ0
    rw [not_lt, nonpos_iff_eq_zero] at hΛ0
    have h_intΛ0 : ∫ x in Λ, ‖f x‖ ^ 2 = 0 := by
      rw [Measure.restrict_eq_zero.mpr hΛ0, integral_zero_measure]
    have h_split := integral_norm_sq_add_compl f hΛ
    rw [h_intΛ0, zero_add] at h_split
    have h_compl_sq := rpow_half_le_sq_le (integral_nonneg fun _ ↦ sq_nonneg _) hconcΛ
    have hεΛ_sq : (εΛ * ‖f‖) ^ 2 = εΛ ^ 2 * ‖f‖ ^ 2 := by ring
    have hεΛ_lt1 : εΛ < 1 := by linarith
    have hlt : εΛ ^ 2 * ‖f‖ ^ 2 < 1 * ‖f‖ ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos hf_pos)
    linarith
  by_cases hΛ_top : volume Λ = ⊤
  · rw [hΛ_top, ENNReal.top_mul hΞ_pos.ne']
    exact le_top
  by_cases hΞ_top : volume Ξ = ⊤
  · rw [hΞ_top, ENNReal.mul_top hΛ_pos.ne']
    exact le_top
  let g : EuclideanSpace ℝ (Fin 2) → ℍ := Λ.indicator f
  have hg_mem2 : MemLp g 2 volume := (Lp.memLp f).indicator hΛ.nullMeasurableSet
  have hfinΛ : IsFiniteMeasure (volume.restrict Λ) :=
    ⟨by simpa [lt_top_iff_ne_top] using hΛ_top⟩
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff hΛ).mpr (((Lp.memLp f).restrict Λ).integrable one_le_two)
  have hvolΛ_nn : 0 ≤ volume.real Λ := ENNReal.toReal_nonneg
  have hvolΞ_nn : 0 ≤ volume.real Ξ := ENNReal.toReal_nonneg
  have hg_L1_le : (∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖) ≤
      (volume.real Λ) ^ (1 / 2 : ℝ) * ‖f‖ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖g x‖) = Λ.indicator (fun x ↦ ‖f x‖) from
        funext fun x ↦ norm_indicator_eq_indicator_norm (f : EuclideanSpace ℝ (Fin 2) → ℍ) x,
      integral_indicator hΛ]
    have hfΛ_mem : MemLp (fun x ↦ ‖f x‖) (ENNReal.ofReal 2) (volume.restrict Λ) := by
      simpa using ((Lp.memLp f).restrict Λ).norm
    have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict Λ)
      Real.HolderConjugate.two_two (memLp_const (1 : ℝ)) hfΛ_mem
    have h1_eq : (∫ _ : EuclideanSpace ℝ (Fin 2) in Λ, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        (volume.real Λ) ^ (1 / 2 : ℝ) := by
      simp [Measure.real]
    have hfΛ_le :
        (∫ x : EuclideanSpace ℝ (Fin 2) in Λ, ‖‖f x‖‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖f‖ := by
      have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖f x‖ ^ 2) volume := by
        simpa using (Lp.memLp f).integrable_norm_pow two_ne_zero
      have hle : (∫ x in Λ, ‖‖f x‖‖ ^ (2 : ℝ)) ≤ ‖f‖ ^ 2 := by
        simp_rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.rpow_two]
        rw [← integral_norm_sq_eq_lp_norm_sq']
        exact setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hle
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← Real.rpow_natCast ‖f‖ 2, ← Real.rpow_mul (norm_nonneg f),
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hlhs : (∫ x in Λ, ‖f x‖) = ∫ x in Λ, ‖(1 : ℝ)‖ * ‖‖f x‖‖ := by
      refine setIntegral_congr_fun hΛ fun x _ ↦ ?_
      simp
    rw [h1_eq] at hcs
    exact (le_of_eq hlhs).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hfΛ_le (Real.rpow_nonneg hvolΛ_nn _)))
  let gLp : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hg_mem2.toLp g
  have hdiff_norm : ‖f - gLp‖ ≤ εΛ * ‖f‖ := by
    have hsq : ‖f - gLp‖ ^ 2 ≤ (εΛ * ‖f‖) ^ 2 := by
      rw [← integral_norm_sq_eq_lp_norm_sq']
      have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖(f - gLp) x‖ ^ 2) =ᵐ[volume]
          Λᶜ.indicator (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖f x‖ ^ 2) := by
        filter_upwards [Lp.coeFn_sub f gLp, hg_mem2.coeFn_toLp] with x hsub hgLp
        rw [hsub, Pi.sub_apply, hgLp]
        by_cases hx : x ∈ Λ <;> simp [g, hx]
      rw [integral_congr_ae hpt, integral_indicator hΛ.compl]
      exact rpow_half_le_sq_le (integral_nonneg fun _ ↦ sq_nonneg _) hconcΛ
    have h1 := le_rpow_half_of_sq_le (norm_nonneg _) hsq
    rwa [← Real.rpow_natCast (εΛ * ‖f‖) 2, ← Real.rpow_mul (mul_nonneg hεΛ hf_pos.le),
      show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hqft_diff_mem : MemLp (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      twoSidedQFTL2 f ω - twoSidedQFTL2 gLp ω) 2 volume :=
    (Lp.memLp (twoSidedQFTL2 f)).sub (Lp.memLp (twoSidedQFTL2 gLp))
  have hqft_diff_bound :
      (∫ ω in Ξ, ‖twoSidedQFTL2 f ω - twoSidedQFTL2 gLp ω‖ ^ 2) ^ (1 / 2 : ℝ) ≤ εΛ * ‖f‖ := by
    have hmono : (∫ ω in Ξ, ‖twoSidedQFTL2 f ω - twoSidedQFTL2 gLp ω‖ ^ 2) ≤
        ‖twoSidedQFTL2 (f - gLp)‖ ^ 2 := by
      rw [← integral_norm_sq_eq_lp_norm_sq']
      have hcongr : (∫ ω : EuclideanSpace ℝ (Fin 2), ‖twoSidedQFTL2 (f - gLp) ω‖ ^ 2) =
          ∫ ω : EuclideanSpace ℝ (Fin 2), ‖twoSidedQFTL2 f ω - twoSidedQFTL2 gLp ω‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [map_sub twoSidedQFTL2 f gLp ▸
          Lp.coeFn_sub (twoSidedQFTL2 f) (twoSidedQFTL2 gLp)] with ω hω
        rw [hω, Pi.sub_apply]
      rw [hcongr]
      exact setIntegral_le_integral (hqft_diff_mem.integrable_norm_pow two_ne_zero)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [norm_twoSidedQFTL2] at hmono
    have h1 : (∫ ω in Ξ, ‖twoSidedQFTL2 f ω - twoSidedQFTL2 gLp ω‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        ‖f - gLp‖ := by
      have h2 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hmono
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← Real.rpow_natCast ‖f - gLp‖ 2, ← Real.rpow_mul (norm_nonneg (f - gLp)),
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    exact h1.trans hdiff_norm
  have hqft_g_bound :
      (∫ ω in Ξ, ‖twoSidedQFTL2 gLp ω‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        (volume.real Ξ) ^ (1 / 2 : ℝ) * ((volume.real Λ) ^ (1 / 2 : ℝ) * ‖f‖) := by
    have hae : (∫ ω in Ξ, ‖twoSidedQFTL2 gLp ω‖ ^ 2) =
        ∫ ω in Ξ, ‖twoSidedQFT g ω‖ ^ 2 := by
      refine setIntegral_congr_ae hΞ ?_
      filter_upwards [coeFn_twoSidedQFTL2_toLp hg_int hg_mem2] with ω hω _
      rw [hω]
    rw [hae]
    set M : ℝ := (volume.real Λ) ^ (1 / 2 : ℝ) * ‖f‖
    have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hvolΛ_nn _) hf_pos.le
    have hpt_bd (ω : EuclideanSpace ℝ (Fin 2)) : ‖twoSidedQFT g ω‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_twoSidedQFT_le g ω).trans hg_L1_le) 2
    have hint_bd : (∫ ω in Ξ, ‖twoSidedQFT g ω‖ ^ 2) ≤ volume.real Ξ * M ^ 2 := by
      calc (∫ ω in Ξ, ‖twoSidedQFT g ω‖ ^ 2)
          ≤ ∫ _ in Ξ, M ^ 2 :=
            setIntegral_mono_on
              ((memLp_twoSidedQFT_two hg_int hg_mem2).integrable_norm_pow two_ne_zero).integrableOn
              (integrableOn_const (hs := hΞ_top)) hΞ fun ω _ ↦ hpt_bd ω
        _ = volume.real Ξ * M ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
    calc (∫ ω in Ξ, ‖twoSidedQFT g ω‖ ^ 2) ^ (1 / 2 : ℝ)
        ≤ (volume.real Ξ * M ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hint_bd (by norm_num)
      _ = (volume.real Ξ) ^ (1 / 2 : ℝ) * M := by
          rw [Real.mul_rpow hvolΞ_nn (sq_nonneg M),
            ← Real.rpow_natCast M 2, ← Real.rpow_mul hM_nn,
            show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hf_Ξ_low : (1 - εΞ) * ‖f‖ ≤ (∫ ω in Ξ, ‖twoSidedQFTL2 f ω‖ ^ 2) ^ (1 / 2 : ℝ) := by
    apply le_rpow_half_of_sq_le (by nlinarith)
    have h_split := integral_norm_sq_add_compl (twoSidedQFTL2 f) hΞ
    rw [norm_twoSidedQFTL2] at h_split
    have h_compl_sq := rpow_half_le_sq_le (integral_nonneg fun _ ↦ sq_nonneg _) hconcΞ
    have hsq_le : (1 - εΞ) ^ 2 ≤ 1 - εΞ ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg ‖f‖)
    nlinarith
  have htri := setIntegral_norm_add_le_sqrt (Lp.memLp (twoSidedQFTL2 gLp)) hqft_diff_mem hΞ
  simp_rw [add_sub_cancel] at htri
  have hlin : (1 - εΛ - εΞ) * ‖f‖ ≤
      ((volume.real Λ) ^ (1 / 2 : ℝ) * (volume.real Ξ) ^ (1 / 2 : ℝ)) * ‖f‖ := by
    linarith [show (volume.real Ξ) ^ (1 / 2 : ℝ) * ((volume.real Λ) ^ (1 / 2 : ℝ) * ‖f‖) =
      ((volume.real Λ) ^ (1 / 2 : ℝ) * (volume.real Ξ) ^ (1 / 2 : ℝ)) * ‖f‖ by ring]
  have hcancel : 1 - εΛ - εΞ ≤ (volume.real Λ) ^ (1 / 2 : ℝ) * (volume.real Ξ) ^ (1 / 2 : ℝ) :=
    le_of_mul_le_mul_right hlin hf_pos
  have hsq_real : (1 - εΛ - εΞ) ^ 2 ≤ volume.real Λ * volume.real Ξ := by
    have hp := pow_le_pow_left₀ h1m.le hcancel 2
    rw [mul_pow, ← Real.rpow_natCast (volume.real Λ ^ _) 2, ← Real.rpow_mul hvolΛ_nn,
      ← Real.rpow_natCast (volume.real Ξ ^ _) 2, ← Real.rpow_mul hvolΞ_nn,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hp
    exact hp
  rw [Measure.real, Measure.real, ← ENNReal.toReal_mul] at hsq_real
  exact (ENNReal.ofReal_le_ofReal hsq_real).trans ENNReal.ofReal_toReal_le

/-- **Donoho–Stark quantitative finite-measure uncertainty principle for `Quaternion.twoSidedQFT`**
on `L¹(ℝ², ℍ) ∩ L²(ℝ², ℍ)`. -/
theorem donoho_stark_twoSidedQFT {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_ne : ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 ≠ 0)
    {Λ Ξ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : MeasurableSet Λ) (hΞ : MeasurableSet Ξ)
    {εΛ εΞ : ℝ} (hεΛ : 0 ≤ εΛ) (hεΞ : 0 ≤ εΞ) (hε : εΛ + εΞ < 1)
    (hconcΛ : (∫ x in Λᶜ, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      εΛ * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ (1 / 2 : ℝ))
    (hconcΞ : (∫ ω in Ξᶜ, ‖twoSidedQFT f ω‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      εΞ * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) :
    ENNReal.ofReal ((1 - εΛ - εΞ) ^ 2) ≤ volume Λ * volume Ξ := by
  let fLp := hf₂.toLp f
  have hnorm_eq : (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖fLp‖ := by
    have h1 : (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) = ‖fLp‖ ^ 2 := by
      rw [← integral_norm_sq_eq_lp_norm_sq']
      exact integral_congr_ae (hf₂.coeFn_toLp.mono fun _ hx ↦ by dsimp; rw [hx])
    rw [h1, ← Real.rpow_natCast ‖fLp‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hfLp_ne : fLp ≠ 0 := by
    intro h0
    apply hf_ne
    rw [integral_congr_ae (hf₂.coeFn_toLp.mono fun _ hx ↦ congrArg (fun q : ℍ ↦ ‖q‖ ^ 2) hx.symm),
      integral_norm_sq_eq_lp_norm_sq']
    change ‖fLp‖ ^ 2 = 0
    rw [h0]
    simp
  have hconcΛ' : (∫ x in Λᶜ, ‖fLp x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ εΛ * ‖fLp‖ := by
    have hae : (∫ x in Λᶜ, ‖fLp x‖ ^ 2) = ∫ x in Λᶜ, ‖f x‖ ^ 2 := by
      refine setIntegral_congr_ae hΛ.compl ?_
      filter_upwards [hf₂.coeFn_toLp] with x hx _
      rw [hx]
    rwa [hae, ← hnorm_eq]
  have hconcΞ' : (∫ ω in Ξᶜ, ‖twoSidedQFTL2 fLp ω‖ ^ 2) ^ (1 / 2 : ℝ) ≤ εΞ * ‖fLp‖ := by
    have hae : (∫ ω in Ξᶜ, ‖twoSidedQFTL2 fLp ω‖ ^ 2) = ∫ ω in Ξᶜ, ‖twoSidedQFT f ω‖ ^ 2 := by
      refine setIntegral_congr_ae hΞ.compl ?_
      filter_upwards [coeFn_twoSidedQFTL2_toLp hf₁ hf₂] with ω hω _
      rw [hω]
    rwa [hae, ← hnorm_eq]
  exact donoho_stark_twoSidedQFTL2 hfLp_ne hΛ hΞ hεΛ hεΞ hε hconcΛ' hconcΞ'

end Quaternion
