module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.HighDimensional.MinimaxRisk

import PaperLib.Probability.Coupling.DoeblinMinorization
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Minimax Risk Lower Bounds: Le Cam, Fano, and Assouad

This module extends `PaperLib.Statistics.HighDimensional.MinimaxRisk` inside
`namespace ProbabilityTheory` with total-variation, Bretagnolle–Huber Kullback–Leibler, Hellinger,
and deterministic Bochner-integral forms of Le Cam's two-point method, generalized Fano's
inequality, and Assouad's hypercube lemma on arbitrary measurable spaces and finite index sets.

## Main declarations

* **Le Cam's two-point method**:
  `ProbabilityTheory.leCam_twoPoint_testing`,
  `ProbabilityTheory.leCam_twoPoint_testing_kernel`,
  `ProbabilityTheory.leCam_twoPoint_kernel_of_isLossSeparated`,
  `ProbabilityTheory.leCam_twoPoint_of_isLossSeparated`,
  `ProbabilityTheory.leCam_twoPoint_kernel`, `ProbabilityTheory.leCam_twoPoint`,
  `ProbabilityTheory.leCam_twoPoint_real`, `ProbabilityTheory.leCam_twoPoint_real_iSup`,
  `ProbabilityTheory.leCam_twoPoint_kl_of_isLossSeparated`,
  `ProbabilityTheory.leCam_twoPoint_kl`, `ProbabilityTheory.leCam_twoPoint_kl_exp`,
  `ProbabilityTheory.leCam_twoPoint_kl_real`, `ProbabilityTheory.leCam_twoPoint_kl_exp_real`,
  `ProbabilityTheory.leCam_twoPoint_hellinger`,
  `ProbabilityTheory.leCam_twoPoint_hellingerAffinity`,
  `ProbabilityTheory.leCam_twoPoint_hellingerAffinity_sq`,
  `ProbabilityTheory.leCam_twoPoint_sq_dist`, `ProbabilityTheory.leCam_twoPoint_sq_dist_real`.
* **Generalized Fano's inequality**:
  `ProbabilityTheory.fano_testing`,
  `ProbabilityTheory.fano_minimaxRisk_of_isPairwiseLossSeparated`,
  `ProbabilityTheory.fano_minimaxRisk`, `ProbabilityTheory.fano_minimaxRisk_of_le`,
  `ProbabilityTheory.fano_minimax`, `ProbabilityTheory.fano_minimax_sq_dist`.
* **Assouad's hypercube lemma**:
  `ProbabilityTheory.assouad_minimaxRisk_of_isLossSeparated`,
  `ProbabilityTheory.assouad_minimaxRisk_pinsker`,
  `ProbabilityTheory.assouad_minimaxRisk`, `ProbabilityTheory.assouad_minimaxRisk_kl`,
  `ProbabilityTheory.assouad_minimaxRisk_kl_exp`, `ProbabilityTheory.assouad_minimax`,
  `ProbabilityTheory.assouad_minimax_kl`, `ProbabilityTheory.assouad_minimax_kl_exp`.
* **Concrete non-vacuity and sharpness witnesses**:
  `ProbabilityTheory.exists_leCam_twoPoint_witness_bool`,
  `ProbabilityTheory.exists_fano_minimaxRisk_witness_fin3`,
  `ProbabilityTheory.exists_assouad_minimaxRisk_witness_fin2_bool`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Le Cam's two-point method -/

section LeCamTesting

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Le Cam's two-point testing inequality**: for probability measures `μ₀` and `μ₁` and any
measurable event `s`, `1 - tvDist μ₀ μ₁ / 2 ≤ μ₀.real sᶜ + μ₁.real s`. -/
theorem leCam_twoPoint_testing (μ₀ μ₁ : Measure 𝓧)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {s : Set 𝓧} (hs : MeasurableSet s) :
    1 - tvDist μ₀ μ₁ / 2 ≤ μ₀.real sᶜ + μ₁.real s := by
  have htv_event : μ₀ s ≤ μ₁ s + etvDist μ₀ μ₁ / 2 := by
    refine (etvDist_le_two_mul_iff (μ := μ₀) (ν := μ₁) (by simp)).mp ?_ s hs
    rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
  have hdiv_ne : etvDist μ₀ μ₁ / 2 ≠ ∞ :=
    ENNReal.div_ne_top (etvDist_ne_top μ₀ μ₁) (by norm_num)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ₁ s, hdiv_ne⟩)
    htv_event
  rw [ENNReal.toReal_add (measure_ne_top μ₁ s) hdiv_ne, ENNReal.toReal_div,
    ENNReal.toReal_ofNat] at hr
  linarith [probReal_compl_eq_one_sub (μ := μ₀) hs, show (μ₀ s).toReal = μ₀.real s from rfl,
    show (μ₁ s).toReal = μ₁.real s from rfl, show (etvDist μ₀ μ₁).toReal = tvDist μ₀ μ₁ from rfl]

/-- **Le Cam's randomized two-point testing inequality**: for probability measures `μ₀`, `μ₁` and
any Markov kernel `κ : Kernel 𝓧 Bool`,
`1 - tvDist μ₀ μ₁ / 2 ≤ (κ ∘ₘ μ₀).real {false} + (κ ∘ₘ μ₁).real {true}`. -/
theorem leCam_twoPoint_testing_kernel (μ₀ μ₁ : Measure 𝓧)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (κ : Kernel 𝓧 Bool) [IsMarkovKernel κ] :
    1 - tvDist μ₀ μ₁ / 2 ≤ (κ ∘ₘ μ₀).real {false} + (κ ∘ₘ μ₁).real {true} := by
  have hcompl : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
  have htest := leCam_twoPoint_testing (κ ∘ₘ μ₀) (κ ∘ₘ μ₁) (measurableSet_singleton true)
  rw [hcompl] at htest
  linarith [tvDist_comp_le (μ := μ₀) (μ' := μ₁) κ (by simp)]

end LeCamTesting

section LeCamHelpers

private lemma isLossSeparated_half_of_le_add {Θ 𝓨 : Type*} {ℓ : Θ → 𝓨 → ℝ≥0∞}
    {θ₀ θ₁ : Θ} {s : ℝ≥0∞} (hsep : ∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y) :
    IsLossSeparated ℓ (s / 2) θ₀ θ₁ := by
  refine isLossSeparated_iff.mpr fun y ↦ ?_
  rcases eq_or_ne s ∞ with rfl | _
  · simp only [ENNReal.top_div, ENNReal.ofNat_ne_top, ↓reduceIte]
    by_contra hlt
    rw [not_le] at hlt
    exact (ENNReal.add_lt_top.mpr
      ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩).not_ge (hsep y)
  · refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm, two_mul]
    exact (hsep y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))

private lemma leCam_pair_estimatorRisk_of_isLossSeparated {Θ 𝓧 𝓨 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧} [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀)) {L : ℝ≥0∞}
    (hsep : IsLossSeparated ℓ L θ₀ θ₁) (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    L * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2) ≤
      estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ := by
  let A : Set 𝓨 := {y | ℓ θ₀ y < L}
  have hA : MeasurableSet A := measurableSet_lt hℓ measurable_const
  have h0 : L * (κ ∘ₘ P θ₀) Aᶜ ≤ estimatorRisk ℓ P κ θ₀ := by
    rw [estimatorRisk_def, Kernel.comp_apply]
    exact (setLIntegral_const Aᶜ L).symm.le.trans
      ((setLIntegral_mono_ae' hA.compl (ae_of_all _ fun _ hy ↦ not_lt.mp hy)).trans
        (setLIntegral_le_lintegral Aᶜ (ℓ θ₀)))
  have h1 : L * (κ ∘ₘ P θ₁) A ≤ estimatorRisk ℓ P κ θ₁ := by
    rw [estimatorRisk_def, Kernel.comp_apply]
    exact (setLIntegral_const A L).symm.le.trans
      ((setLIntegral_mono_ae' hA (ae_of_all _ fun _ hy ↦ hsep.le_of_lt_left hy)).trans
        (setLIntegral_le_lintegral A (ℓ θ₁)))
  have htest := leCam_twoPoint_testing (κ ∘ₘ P θ₀) (κ ∘ₘ P θ₁) hA
  have htv : tvDist (κ ∘ₘ P θ₀) (κ ∘ₘ P θ₁) ≤ tvDist (P θ₀) (P θ₁) :=
    tvDist_comp_le κ (by simp)
  have hmass : ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2) ≤
      (κ ∘ₘ P θ₀) Aᶜ + (κ ∘ₘ P θ₁) A := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (κ ∘ₘ P θ₀) Aᶜ),
      ← ENNReal.ofReal_toReal (measure_ne_top (κ ∘ₘ P θ₁) A),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [show ((κ ∘ₘ P θ₀) Aᶜ).toReal = (κ ∘ₘ P θ₀).real Aᶜ from rfl,
        show ((κ ∘ₘ P θ₁) A).toReal = (κ ∘ₘ P θ₁).real A from rfl])
  calc L * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2)
      ≤ L * ((κ ∘ₘ P θ₀) Aᶜ + (κ ∘ₘ P θ₁) A) := by gcongr
    _ = L * (κ ∘ₘ P θ₀) Aᶜ + L * (κ ∘ₘ P θ₁) A := mul_add _ _ _
    _ ≤ estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ := add_le_add h0 h1

private lemma div_four_eq_half_div_two (s : ℝ≥0∞) : s / 4 = 2⁻¹ * (s / 2) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]

private lemma div_four_eq_div_two_div_two (s : ℝ≥0∞) : s / 4 = (s / 2) / 2 := by
  rw [div_four_eq_half_div_two, mul_comm, ← div_eq_mul_inv]

private lemma div_eight_eq_half_div_four (s : ℝ≥0∞) : s / 8 = 2⁻¹ * (s / 4) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, show (8 : ℝ≥0∞) = 2 * 4 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]

private lemma ennreal_ofReal_inv_two : ENNReal.ofReal (2⁻¹ : ℝ) = 2⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma sq_div_two_le_sq_add_sq {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b + c) :
    a ^ 2 / 2 ≤ b ^ 2 + c ^ 2 := by
  have h1 : a ^ 2 ≤ (b + c) ^ 2 := by nlinarith
  have h2 : (b + c) ^ 2 ≤ 2 * (b ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (b - c)]
  linarith

private lemma tvDist_div_two_le_bh {𝓧 : Type*} [MeasurableSpace 𝓧] (μ₀ μ₁ : Measure 𝓧)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (hfin : klDiv μ₀ μ₁ ≠ ∞) :
    tvDist μ₀ μ₁ / 2 ≤ √(1 - Real.exp (-(klDiv μ₀ μ₁).toReal)) := by
  have hnn : 0 ≤ 1 - Real.exp (-(klDiv μ₀ μ₁).toReal) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have hsq : tvDist μ₀ μ₁ ^ 2 ≤ (2 * √(1 - Real.exp (-(klDiv μ₀ μ₁).toReal))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact tvDist_sq_le_four_mul_one_sub_exp_neg_toReal_klDiv hfin
  linarith [le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]

private lemma tvDist_div_two_le_bh_of_le {𝓧 : Type*} [MeasurableSpace 𝓧] (μ₀ μ₁ : Measure 𝓧)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {γ : ℝ} (hγ : 0 ≤ γ)
    (hkl : klDiv μ₀ μ₁ ≤ ENNReal.ofReal γ) :
    tvDist μ₀ μ₁ ≤ 2 * (1 - (1 - √(1 - Real.exp (-γ)))) := by
  have hfin : klDiv μ₀ μ₁ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hexp : Real.exp (-γ) ≤ Real.exp (-(klDiv μ₀ μ₁).toReal) :=
    Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_le_of_le_ofReal hγ hkl))
  have hsqrt : √(1 - Real.exp (-(klDiv μ₀ μ₁).toReal)) ≤ √(1 - Real.exp (-γ)) :=
    Real.sqrt_le_sqrt (sub_le_sub_left hexp 1)
  linarith [tvDist_div_two_le_bh μ₀ μ₁ hfin]

private lemma half_exp_le_one_sub_sqrt_one_sub_exp {x : ℝ} (hx : 0 ≤ x) :
    2⁻¹ * Real.exp (-x) ≤ 1 - √(1 - Real.exp (-x)) := by
  set z := Real.exp (-x)
  have hz : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hsqrt : √(1 - z) ≤ 1 - 2⁻¹ * z := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - 2⁻¹ * z)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z])
  linarith

private lemma tvDist_div_two_le_hellinger {𝓧 : Type*} [MeasurableSpace 𝓧] (μ₀ μ₁ : Measure 𝓧)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    tvDist μ₀ μ₁ / 2 ≤ √(hellingerSq μ₀ μ₁ * (1 - hellingerSq μ₀ μ₁ / 4)) := by
  have h0 := hellingerSq_nonneg μ₀ μ₁; have h2 := hellingerSq_le_two μ₀ μ₁
  have hsq : tvDist μ₀ μ₁ ^ 2 ≤
      (2 * √(hellingerSq μ₀ μ₁ * (1 - hellingerSq μ₀ μ₁ / 4))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg h0 (by linarith))]
    calc tvDist μ₀ μ₁ ^ 2
        ≤ hellingerSq μ₀ μ₁ * (4 - hellingerSq μ₀ μ₁) :=
            tvDist_sq_le_hellingerSq_mul_four_sub μ₀ μ₁
      _ = 2 ^ 2 * (hellingerSq μ₀ μ₁ * (1 - hellingerSq μ₀ μ₁ / 4)) := by ring
  linarith [le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]

private lemma tvDist_div_two_le_hellingerAffinity {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ₀ μ₁ : Measure 𝓧) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    tvDist μ₀ μ₁ / 2 ≤ √(1 - hellingerAffinity μ₀ μ₁ ^ 2) := by
  have h0 := hellingerAffinity_nonneg μ₀ μ₁; have h1 := hellingerAffinity_le_one μ₀ μ₁
  have hsq : tvDist μ₀ μ₁ ^ 2 ≤ (2 * √(1 - hellingerAffinity μ₀ μ₁ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ₀ μ₁
  linarith [le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]

end LeCamHelpers

section LeCamMinimax

variable {Θ 𝓧 𝓨 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- **Le Cam's two-point kernel risk bound** under `ProbabilityTheory.IsLossSeparated`:
for any Markov estimator `κ : Kernel 𝓧 𝓨` and `IsLossSeparated ℓ L θ₀ θ₁` with
`Measurable (ℓ θ₀)`, `(L / 2) * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2)` is at most
`max (estimatorRisk ℓ P κ θ₀) (estimatorRisk ℓ P κ θ₁)`. -/
theorem leCam_twoPoint_kernel_of_isLossSeparated {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {L : ℝ≥0∞} (hsep : IsLossSeparated ℓ L θ₀ θ₁)
    (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    (L / 2) * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2) ≤
      max (estimatorRisk ℓ P κ θ₀) (estimatorRisk ℓ P κ θ₁) := by
  have htwo : 2 * ((L / 2) * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2)) ≤
      2 * max (estimatorRisk ℓ P κ θ₀) (estimatorRisk ℓ P κ θ₁) := by
    calc 2 * ((L / 2) * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2))
        = (2 * 2⁻¹) * (L * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2)) := by
            rw [div_eq_mul_inv]; ring
      _ = L * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2) := by
            rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ estimatorRisk ℓ P κ θ₀ + estimatorRisk ℓ P κ θ₁ :=
            leCam_pair_estimatorRisk_of_isLossSeparated hℓ hsep κ
      _ ≤ 2 * max (estimatorRisk ℓ P κ θ₀) (estimatorRisk ℓ P κ θ₁) := by
            rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp htwo

/-- **Le Cam's two-point minimax lower bound** in total variation under
`ProbabilityTheory.IsLossSeparated`. -/
theorem leCam_twoPoint_of_isLossSeparated {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {L : ℝ≥0∞} (hsep : IsLossSeparated ℓ L θ₀ θ₁) :
    (L / 2) * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2) ≤ minimaxRisk ℓ P :=
  le_minimaxRisk_iff.mpr fun κ _ ↦ (leCam_twoPoint_kernel_of_isLossSeparated hℓ hsep κ).trans
    (max_le (le_iSup _ θ₀) (le_iSup _ θ₁))

/-- **Le Cam's two-point kernel risk bound** for additively separated loss
`∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y`. -/
theorem leCam_twoPoint_kernel {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {s : ℝ≥0∞} (hsep : ∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y)
    (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    (s / 4) * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2) ≤
      max (estimatorRisk ℓ P κ θ₀) (estimatorRisk ℓ P κ θ₁) := by
  rw [div_four_eq_div_two_div_two]
  exact leCam_twoPoint_kernel_of_isLossSeparated hℓ (isLossSeparated_half_of_le_add hsep) κ

/-- **Le Cam's two-point minimax lower bound** in total variation. -/
theorem leCam_twoPoint {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {s : ℝ≥0∞} (hsep : ∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y) :
    (s / 4) * ENNReal.ofReal (1 - tvDist (P θ₀) (P θ₁) / 2) ≤ minimaxRisk ℓ P :=
  le_minimaxRisk_iff.mpr fun κ _ ↦
    (leCam_twoPoint_kernel hℓ hsep κ).trans (max_le (le_iSup _ θ₀) (le_iSup _ θ₁))

/-- **Le Cam's deterministic two-point bound** for nonnegative integrable real loss `L`. -/
theorem leCam_twoPoint_real {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {L : Θ → 𝓨 → ℝ} (hL₀_nn : ∀ y, 0 ≤ L θ₀ y) (hL₁_nn : ∀ y, 0 ≤ L θ₁ y)
    (hL₀ : Measurable (L θ₀)) {s : ℝ} (hs : 0 ≤ s) (hsep : ∀ y, s ≤ L θ₀ y + L θ₁ y)
    {T : 𝓧 → 𝓨} (hT : Measurable T)
    (hint₀ : Integrable (fun x ↦ L θ₀ (T x)) (P θ₀))
    (hint₁ : Integrable (fun x ↦ L θ₁ (T x)) (P θ₁)) :
    (s / 4) * (1 - tvDist (P θ₀) (P θ₁) / 2) ≤
      max (∫ x, L θ₀ (T x) ∂(P θ₀)) (∫ x, L θ₁ (T x) ∂(P θ₁)) := by
  have hmax_nn : 0 ≤ max (∫ x, L θ₀ (T x) ∂(P θ₀)) (∫ x, L θ₁ (T x) ∂(P θ₁)) :=
    (integral_nonneg fun x ↦ hL₀_nn (T x)).trans (le_max_left _ _)
  rcases le_or_gt (1 - tvDist (P θ₀) (P θ₁) / 2) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans hmax_nn
  · let ℓ_X : Θ → 𝓧 → ℝ≥0∞ := fun θ x ↦ ENNReal.ofReal (L θ (T x))
    have hsep_X : ∀ x, ENNReal.ofReal s ≤ ℓ_X θ₀ x + ℓ_X θ₁ x := fun x ↦ by
      rw [← ENNReal.ofReal_add (hL₀_nn (T x)) (hL₁_nn (T x))]
      exact ENNReal.ofReal_le_ofReal (hsep (T x))
    have hker := leCam_twoPoint_kernel (P := P) (ℓ := ℓ_X)
      ((hL₀.comp hT).ennreal_ofReal) hsep_X (Kernel.id : Kernel 𝓧 𝓧)
    have hrisk₀ : estimatorRisk ℓ_X P Kernel.id θ₀ = ENNReal.ofReal (∫ x, L θ₀ (T x) ∂(P θ₀)) := by
      rw [estimatorRisk_id_right]
      exact (ofReal_integral_eq_lintegral_ofReal hint₀ (ae_of_all _ fun x ↦ hL₀_nn (T x))).symm
    have hrisk₁ : estimatorRisk ℓ_X P Kernel.id θ₁ = ENNReal.ofReal (∫ x, L θ₁ (T x) ∂(P θ₁)) := by
      rw [estimatorRisk_id_right]
      exact (ofReal_integral_eq_lintegral_ofReal hint₁ (ae_of_all _ fun x ↦ hL₁_nn (T x))).symm
    have hdiv : ENNReal.ofReal s / 4 = ENNReal.ofReal (s / 4) := by
      rw [← ENNReal.ofReal_ofNat 4, ENNReal.ofReal_div_of_pos (by norm_num)]
    rw [hdiv, ← ENNReal.ofReal_mul (by positivity), hrisk₀, hrisk₁, ← ENNReal.ofReal_max] at hker
    exact (ENNReal.ofReal_le_ofReal_iff hmax_nn).mp hker

/-- **Le Cam's deterministic two-point supremum bound** for nonnegative real loss `L`. -/
theorem leCam_twoPoint_real_iSup {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {L : Θ → 𝓨 → ℝ} (hL₀_nn : ∀ y, 0 ≤ L θ₀ y) (hL₁_nn : ∀ y, 0 ≤ L θ₁ y)
    (hL₀ : Measurable (L θ₀)) {s : ℝ} (hs : 0 ≤ s) (hsep : ∀ y, s ≤ L θ₀ y + L θ₁ y)
    {T : 𝓧 → 𝓨} (hT : Measurable T)
    (hint₀ : Integrable (fun x ↦ L θ₀ (T x)) (P θ₀))
    (hint₁ : Integrable (fun x ↦ L θ₁ (T x)) (P θ₁))
    (hbdd : BddAbove (Set.range fun θ ↦ ∫ x, L θ (T x) ∂(P θ))) :
    (s / 4) * (1 - tvDist (P θ₀) (P θ₁) / 2) ≤ ⨆ θ, ∫ x, L θ (T x) ∂(P θ) :=
  (leCam_twoPoint_real hL₀_nn hL₁_nn hL₀ hs hsep hT hint₀ hint₁).trans
    (max_le (le_ciSup hbdd θ₀) (le_ciSup hbdd θ₁))

/-- **Bretagnolle–Huber KL form of Le Cam's two-point minimax lower bound** under
`ProbabilityTheory.IsLossSeparated` (sharper than Pinsker's bound
`ProbabilityTheory.le_cam_minimaxRisk_lower_bound` in the large-KL regime). -/
theorem leCam_twoPoint_kl_of_isLossSeparated {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    (hfin : klDiv (P θ₀) (P θ₁) ≠ ∞)
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {L : ℝ≥0∞} (hsep : IsLossSeparated ℓ L θ₀ θ₁) :
    (L / 2) * ENNReal.ofReal (1 - √(1 - Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal))) ≤
      minimaxRisk ℓ P := by
  refine le_trans ?_ (leCam_twoPoint_of_isLossSeparated hℓ hsep); gcongr
  exact tvDist_div_two_le_bh (P θ₀) (P θ₁) hfin

/-- **Bretagnolle–Huber KL form of Le Cam's two-point minimax lower bound**. -/
theorem leCam_twoPoint_kl {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    (hfin : klDiv (P θ₀) (P θ₁) ≠ ∞)
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {s : ℝ≥0∞} (hsep : ∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y) :
    (s / 4) * ENNReal.ofReal (1 - √(1 - Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal))) ≤
      minimaxRisk ℓ P := by
  rw [div_four_eq_div_two_div_two]
  exact leCam_twoPoint_kl_of_isLossSeparated hfin hℓ (isLossSeparated_half_of_le_add hsep)

/-- **Exponential KL form of Le Cam's two-point minimax lower bound**. -/
theorem leCam_twoPoint_kl_exp {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    (hfin : klDiv (P θ₀) (P θ₁) ≠ ∞)
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {s : ℝ≥0∞} (hsep : ∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y) :
    (s / 8) * ENNReal.ofReal (Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal)) ≤ minimaxRisk ℓ P := by
  have hle := half_exp_le_one_sub_sqrt_one_sub_exp ENNReal.toReal_nonneg
    (x := (klDiv (P θ₀) (P θ₁)).toReal)
  calc (s / 8) * ENNReal.ofReal (Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal))
      = (s / 4) * ENNReal.ofReal (2⁻¹ * Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal)) := by
          rw [div_eight_eq_half_div_four, ENNReal.ofReal_mul (by norm_num),
            ennreal_ofReal_inv_two]; ring
    _ ≤ (s / 4) * ENNReal.ofReal (1 - √(1 - Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal))) := by
          gcongr
    _ ≤ minimaxRisk ℓ P := leCam_twoPoint_kl hfin hℓ hsep

/-- **Bretagnolle–Huber KL deterministic two-point bound**. -/
theorem leCam_twoPoint_kl_real {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    (hfin : klDiv (P θ₀) (P θ₁) ≠ ∞)
    {L : Θ → 𝓨 → ℝ} (hL₀_nn : ∀ y, 0 ≤ L θ₀ y) (hL₁_nn : ∀ y, 0 ≤ L θ₁ y)
    (hL₀ : Measurable (L θ₀)) {s : ℝ} (hs : 0 ≤ s) (hsep : ∀ y, s ≤ L θ₀ y + L θ₁ y)
    {T : 𝓧 → 𝓨} (hT : Measurable T)
    (hint₀ : Integrable (fun x ↦ L θ₀ (T x)) (P θ₀))
    (hint₁ : Integrable (fun x ↦ L θ₁ (T x)) (P θ₁)) :
    (s / 4) * (1 - √(1 - Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal))) ≤
      max (∫ x, L θ₀ (T x) ∂(P θ₀)) (∫ x, L θ₁ (T x) ∂(P θ₁)) :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_left (tvDist_div_two_le_bh (P θ₀) (P θ₁) hfin) 1)
    (by linarith)).trans (leCam_twoPoint_real hL₀_nn hL₁_nn hL₀ hs hsep hT hint₀ hint₁)

/-- **Exponential KL deterministic two-point bound**. -/
theorem leCam_twoPoint_kl_exp_real {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    (hfin : klDiv (P θ₀) (P θ₁) ≠ ∞)
    {L : Θ → 𝓨 → ℝ} (hL₀_nn : ∀ y, 0 ≤ L θ₀ y) (hL₁_nn : ∀ y, 0 ≤ L θ₁ y)
    (hL₀ : Measurable (L θ₀)) {s : ℝ} (hs : 0 ≤ s) (hsep : ∀ y, s ≤ L θ₀ y + L θ₁ y)
    {T : 𝓧 → 𝓨} (hT : Measurable T)
    (hint₀ : Integrable (fun x ↦ L θ₀ (T x)) (P θ₀))
    (hint₁ : Integrable (fun x ↦ L θ₁ (T x)) (P θ₁)) :
    (s / 8) * Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal) ≤
      max (∫ x, L θ₀ (T x) ∂(P θ₀)) (∫ x, L θ₁ (T x) ∂(P θ₁)) := by
  have h1 := half_exp_le_one_sub_sqrt_one_sub_exp ENNReal.toReal_nonneg
    (x := (klDiv (P θ₀) (P θ₁)).toReal)
  have hmul : (s / 8) * Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal) ≤
      (s / 4) * (1 - √(1 - Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal))) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ s / 4); linarith
  exact hmul.trans (leCam_twoPoint_kl_real hfin hL₀_nn hL₁_nn hL₀ hs hsep hT hint₀ hint₁)

/-- **Squared Hellinger form of Le Cam's two-point minimax lower bound**. -/
theorem leCam_twoPoint_hellinger {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {s : ℝ≥0∞} (hsep : ∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y) :
    (s / 4) * ENNReal.ofReal
        (1 - √(hellingerSq (P θ₀) (P θ₁) * (1 - hellingerSq (P θ₀) (P θ₁) / 4))) ≤
      minimaxRisk ℓ P := by
  refine le_trans ?_ (leCam_twoPoint hℓ hsep); gcongr
  exact tvDist_div_two_le_hellinger (P θ₀) (P θ₁)

/-- **Hellinger affinity form of Le Cam's two-point minimax lower bound**. -/
theorem leCam_twoPoint_hellingerAffinity {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {s : ℝ≥0∞} (hsep : ∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y) :
    (s / 4) * ENNReal.ofReal (1 - √(1 - hellingerAffinity (P θ₀) (P θ₁) ^ 2)) ≤
      minimaxRisk ℓ P := by
  refine le_trans ?_ (leCam_twoPoint hℓ hsep); gcongr
  exact tvDist_div_two_le_hellingerAffinity (P θ₀) (P θ₁)

/-- **Quadratic Hellinger affinity form of Le Cam's two-point minimax lower bound**. -/
theorem leCam_twoPoint_hellingerAffinity_sq {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : Measurable (ℓ θ₀))
    {s : ℝ≥0∞} (hsep : ∀ y, s ≤ ℓ θ₀ y + ℓ θ₁ y) :
    (s / 8) * ENNReal.ofReal (hellingerAffinity (P θ₀) (P θ₁) ^ 2) ≤ minimaxRisk ℓ P := by
  set α := hellingerAffinity (P θ₀) (P θ₁)
  have h0 := hellingerAffinity_nonneg (P θ₀) (P θ₁)
  have h1 := hellingerAffinity_le_one (P θ₀) (P θ₁)
  have hsqrt : √(1 - α ^ 2) ≤ 1 - 2⁻¹ * α ^ 2 := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ 1 - 2⁻¹ * α ^ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (α ^ 2)])
  calc (s / 8) * ENNReal.ofReal (α ^ 2)
      = (s / 4) * ENNReal.ofReal (2⁻¹ * α ^ 2) := by
          rw [div_eight_eq_half_div_four, ENNReal.ofReal_mul (by norm_num),
            ennreal_ofReal_inv_two]; ring
    _ ≤ (s / 4) * ENNReal.ofReal (1 - √(1 - α ^ 2)) := by gcongr; linarith
    _ ≤ minimaxRisk ℓ P := leCam_twoPoint_hellingerAffinity hℓ hsep

/-- **Squared semimetric Le Cam two-point minimax lower bound**. -/
theorem leCam_twoPoint_sq_dist {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {d : Θ → Θ → ℝ} (hnn : 0 ≤ d θ₀ θ₁) (htri : ∀ y, d θ₀ θ₁ ≤ d θ₀ y + d θ₁ y)
    (hmeas : Measurable (d θ₀)) :
    ENNReal.ofReal (d θ₀ θ₁ ^ 2 / 8 * (1 - tvDist (P θ₀) (P θ₁) / 2)) ≤
      minimaxRisk (fun θ y ↦ ENNReal.ofReal (d θ y ^ 2)) P := by
  have hsep : IsLossSeparated (fun θ y ↦ ENNReal.ofReal (d θ y ^ 2))
      (ENNReal.ofReal (d θ₀ θ₁ ^ 2 / 4)) θ₀ θ₁ := isLossSeparated_iff.mpr fun y ↦ by
    have hmax_ge : d θ₀ θ₁ / 2 ≤ max (d θ₀ y) (d θ₁ y) := by
      linarith [le_max_left (d θ₀ y) (d θ₁ y), le_max_right (d θ₀ y) (d θ₁ y), htri y]
    have hsq : d θ₀ θ₁ ^ 2 / 4 ≤ max (d θ₀ y ^ 2) (d θ₁ y ^ 2) := by
      rcases le_max_iff.mp hmax_ge with h0 | h1
      · exact le_max_of_le_left (by nlinarith)
      · exact le_max_of_le_right (by nlinarith)
    rw [← ENNReal.ofReal_max]
    exact ENNReal.ofReal_le_ofReal hsq
  have hdiv : ENNReal.ofReal (d θ₀ θ₁ ^ 2 / 4) / 2 = ENNReal.ofReal (d θ₀ θ₁ ^ 2 / 8) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num), div_div]
    norm_num
  rw [ENNReal.ofReal_mul (by positivity), ← hdiv]
  exact leCam_twoPoint_of_isLossSeparated (hmeas.pow_const 2).ennreal_ofReal hsep

/-- **Squared semimetric deterministic Le Cam two-point bound** for measurable `T : 𝓧 → Θ`. -/
theorem leCam_twoPoint_sq_dist_real {θ₀ θ₁ : Θ} {P : Kernel Θ 𝓧}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ₁)]
    {d : Θ → Θ → ℝ} (hnn : 0 ≤ d θ₀ θ₁) (htri : ∀ y, d θ₀ θ₁ ≤ d θ₀ y + d θ₁ y)
    (hmeas : Measurable (d θ₀)) {T : 𝓧 → Θ} (hT : Measurable T)
    (hint₀ : Integrable (fun x ↦ d θ₀ (T x) ^ 2) (P θ₀))
    (hint₁ : Integrable (fun x ↦ d θ₁ (T x) ^ 2) (P θ₁)) :
    d θ₀ θ₁ ^ 2 / 8 * (1 - tvDist (P θ₀) (P θ₁) / 2) ≤
      max (∫ x, d θ₀ (T x) ^ 2 ∂(P θ₀)) (∫ x, d θ₁ (T x) ^ 2 ∂(P θ₁)) := by
  have hbound := leCam_twoPoint_real (L := fun θ y ↦ d θ y ^ 2) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ sq_nonneg _) (hmeas.pow_const 2) (by positivity)
    (fun y ↦ sq_div_two_le_sq_add_sq hnn (htri y)) hT hint₀ hint₁
  linarith

end LeCamMinimax

/-! ### Generalized Fano's inequality -/

section FanoHelpers

private lemma isPairwiseLossSeparated_half_of_le_add {ι Θ 𝓨 : Type*} {θ : ι → Θ}
    {ℓ : Θ → 𝓨 → ℝ≥0∞} {δ : ℝ≥0∞}
    (hsep : ∀ i j y, i ≠ j → δ ≤ ℓ (θ i) y + ℓ (θ j) y) :
    IsPairwiseLossSeparated (fun i y ↦ ℓ (θ i) y) (δ / 2) Set.univ :=
  isPairwiseLossSeparated_iff.mpr fun i _ j _ hij ↦
    isLossSeparated_iff.mp (isLossSeparated_half_of_le_add (hsep i j · hij))

private lemma minimaxRisk_comp_le_minimaxRisk {ι Θ 𝓧 𝓨 : Type*}
    [MeasurableSpace ι] [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : ι → Θ) (P : Kernel Θ 𝓧) (P' : Kernel ι 𝓧) (hP' : ∀ i, P' i = P (θ i))
    (ℓ : Θ → 𝓨 → ℝ≥0∞) :
    minimaxRisk (fun i y ↦ ℓ (θ i) y) P' ≤ minimaxRisk ℓ P := by
  refine le_minimaxRisk_iff.mpr fun κ _ ↦ ?_
  refine (minimaxRisk_le_iSup_estimatorRisk (fun i y ↦ ℓ (θ i) y) P' κ).trans (iSup_le fun i ↦ ?_)
  have hr : estimatorRisk (fun i y ↦ ℓ (θ i) y) P' κ i = estimatorRisk ℓ P κ (θ i) := by
    simp only [estimatorRisk_def, Kernel.comp_apply, hP']
  exact hr ▸ le_iSup (estimatorRisk ℓ P κ) (θ i)

end FanoHelpers

section Fano

/-- **Generalized Fano's testing inequality**: for `N = Fintype.card ι ≥ 2`, probability
measures `P i`, a reference probability `Q` with `klDiv (P i) Q ≠ ∞`, and Markov classifier
`κ : Kernel 𝓧 ι`,
`1 - (N⁻¹ * ∑ i, (klDiv (P i) Q).toReal + log 2) / log N ≤ 1 - N⁻¹ * ∑ i, (κ ∘ₘ P i).real {i}`.
Derived directly from `InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le`. -/
theorem fano_testing {ι 𝓧 : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace 𝓧]
    (hcard : 2 ≤ Fintype.card ι) (P : ι → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (P i)] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hfin : ∀ i, klDiv (P i) Q ≠ ∞) (κ : Kernel 𝓧 ι) [IsMarkovKernel κ] :
    1 - (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P i) Q).toReal) + Real.log 2) /
        Real.log (Fintype.card ι) ≤
      1 - (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (κ ∘ₘ P i).real {i} := by
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun i : ι ↦ ({i} : Set ι)) :=
    fun i _ j _ hij ↦ disjoint_singleton.mpr hij
  have hkl' : ∀ i ∈ (Finset.univ : Finset ι), klDiv (κ ∘ₘ P i) (κ ∘ₘ Q) ≠ ⊤ := fun i _ ↦
    ne_top_of_le_ne_top (hfin i) (klDiv_comp_right_le (P i) Q κ)
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le (I := Finset.univ)
    hcard hdisj (fun i _ ↦ measurableSet_singleton i) (fun _ _ ↦ inferInstance) (κ ∘ₘ Q) hkl'
  have hN : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 1 < Fintype.card ι)
  have hlogN : 0 < Real.log (Fintype.card ι) := Real.log_pos hN
  have havg_kl : (∑ i : ι, (klDiv (κ ∘ₘ P i) (κ ∘ₘ Q)).toReal) / Fintype.card ι ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P i) Q).toReal := by
    rw [div_eq_mul_inv, mul_comm _ ((Fintype.card ι : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ ENNReal.toReal_mono (hfin i) (klDiv_comp_right_le (P i) Q κ))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hfrac : (((∑ i : ι, (klDiv (κ ∘ₘ P i) (κ ∘ₘ Q)).toReal) / Fintype.card ι + Real.log 2) /
      Real.log (Fintype.card ι)) ≤
      (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P i) Q).toReal + Real.log 2) /
        Real.log (Fintype.card ι)) := by gcongr
  simp only [Finset.card_univ] at hfano
  rw [show (∑ i : ι, (κ ∘ₘ P i).real {i}) / Fintype.card ι =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (κ ∘ₘ P i).real {i} from by ring] at hfano
  linarith

/-- **Generalized Fano's minimax lower bound** under `ProbabilityTheory.IsPairwiseLossSeparated`,
derived from `ProbabilityTheory.fano_minimaxRisk_lower_bound`. -/
theorem fano_minimaxRisk_of_isPairwiseLossSeparated {ι Θ 𝓧 𝓨 : Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → Θ) (P : Kernel Θ 𝓧)
    [∀ i, IsProbabilityMeasure (P (θ i))] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hfin : ∀ i, klDiv (P (θ i)) Q ≠ ∞)
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : ∀ i, Measurable (ℓ (θ i)))
    {L : ℝ≥0∞} (hsep : IsPairwiseLossSeparated (fun i y ↦ ℓ (θ i) y) L Set.univ) :
    L * ENNReal.ofReal
        (1 - (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal) +
          Real.log 2) / Real.log (Fintype.card ι)) ≤
      minimaxRisk ℓ P := by
  let _ : MeasurableSpace ι := ⊤
  let P' : Kernel ι 𝓧 := Kernel.mk (fun i ↦ P (θ i)) Measurable.of_discrete
  have : IsMarkovKernel P' := ⟨fun i ↦ by dsimp [P']; infer_instance⟩
  let ℓ' : ι → 𝓨 → ℝ≥0∞ := fun i y ↦ ℓ (θ i) y
  have hmin : minimaxRisk ℓ' P' ≤ minimaxRisk ℓ P :=
    minimaxRisk_comp_le_minimaxRisk θ P P' (fun _ ↦ rfl) ℓ
  set c : ℝ := 1 - (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal) +
    Real.log 2) / Real.log (Fintype.card ι)
  have hfin_bound : ∀ {r : ℝ}, 0 ≤ r → ENNReal.ofReal r ≤ L →
      ENNReal.ofReal r * ENNReal.ofReal c ≤ minimaxRisk ℓ P := fun {r} hr hrL ↦ by
    have hsep_r : IsPairwiseLossSeparated ℓ' (ENNReal.ofReal r)
        ((Finset.univ : Finset ι) : Set ι) :=
      (Finset.coe_univ (α := ι) ▸ hsep).mono_left hrL
    have hf := ProbabilityTheory.fano_minimaxRisk_lower_bound (P := P') (ℓ := ℓ')
      (Finset.card_univ (α := ι) ▸ hcard) hr hsep_r (fun i _ ↦ hℓ i) Q (fun i _ ↦ hfin i)
    simp only [Finset.card_univ] at hf
    rw [show (∑ i : ι, (klDiv (P' i) Q).toReal) / Fintype.card ι =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal from by
          change (∑ i : ι, (klDiv (P (θ i)) Q).toReal) / Fintype.card ι = _
          rw [div_eq_inv_mul]] at hf
    have heq : ENNReal.ofReal (r * max c 0) = ENNReal.ofReal r * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    exact (heq ▸ hf).trans hmin
  rcases eq_or_ne L ∞ with rfl | hL_top
  · rcases le_or_gt c 0 with hc | hc
    · simp [ENNReal.ofReal_of_nonpos hc]
    · have hc_pos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
      have hnat : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal c ≤ minimaxRisk ℓ P := fun n ↦ by
        simpa only [ENNReal.ofReal_natCast] using hfin_bound (Nat.cast_nonneg n) le_top
      rcases eq_or_ne (minimaxRisk ℓ P) ∞ with htop | hfin_r
      · simp [htop]
      · exfalso
        have hdiv_fin : minimaxRisk ℓ P / ENNReal.ofReal c ≠ ∞ :=
          ENNReal.div_ne_top hfin_r hc_pos.ne'
        obtain ⟨n, hn⟩ := exists_nat_gt (minimaxRisk ℓ P / ENNReal.ofReal c).toReal
        have hlt : minimaxRisk ℓ P / ENNReal.ofReal c < (n : ℝ≥0∞) :=
          (ENNReal.lt_ofReal_iff_toReal_lt hdiv_fin).mpr hn |>.trans_eq (ENNReal.ofReal_natCast n)
        have hmul_lt : minimaxRisk ℓ P < (n : ℝ≥0∞) * ENNReal.ofReal c :=
          (ENNReal.div_lt_iff (Or.inl hc_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mp hlt
        exact hmul_lt.not_ge (hnat n)
  · simpa only [ENNReal.ofReal_toReal hL_top] using
      hfin_bound ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hL_top).le

/-- **Generalized Fano's minimax lower bound**. -/
theorem fano_minimaxRisk {ι Θ 𝓧 𝓨 : Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → Θ) (P : Kernel Θ 𝓧)
    [∀ i, IsProbabilityMeasure (P (θ i))] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hfin : ∀ i, klDiv (P (θ i)) Q ≠ ∞)
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : ∀ i, Measurable (ℓ (θ i)))
    {δ : ℝ≥0∞} (hsep : ∀ i j y, i ≠ j → δ ≤ ℓ (θ i) y + ℓ (θ j) y) :
    (δ / 2) * ENNReal.ofReal
        (1 - (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal) +
          Real.log 2) / Real.log (Fintype.card ι)) ≤
      minimaxRisk ℓ P :=
  fano_minimaxRisk_of_isPairwiseLossSeparated hcard θ P Q hfin hℓ
    (isPairwiseLossSeparated_half_of_le_add hsep)

/-- **Generalized Fano's minimax lower bound under a uniform KL cap**. -/
theorem fano_minimaxRisk_of_le {ι Θ 𝓧 𝓨 : Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → Θ) (P : Kernel Θ 𝓧)
    [∀ i, IsProbabilityMeasure (P (θ i))] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {β : ℝ} (hβ : 0 ≤ β) (hkl : ∀ i, klDiv (P (θ i)) Q ≤ ENNReal.ofReal β)
    {ℓ : Θ → 𝓨 → ℝ≥0∞} (hℓ : ∀ i, Measurable (ℓ (θ i)))
    {δ : ℝ≥0∞} (hsep : ∀ i j y, i ≠ j → δ ≤ ℓ (θ i) y + ℓ (θ j) y) :
    (δ / 2) * ENNReal.ofReal (1 - (β + Real.log 2) / Real.log (Fintype.card ι)) ≤
      minimaxRisk ℓ P := by
  have hfin : ∀ i, klDiv (P (θ i)) Q ≠ ∞ :=
    fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl i)
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (by omega)
  have havg : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal ≤ β := by
    have hsum := (Finset.sum_le_sum fun i _ ↦ ENNReal.toReal_le_of_le_ofReal hβ (hkl i)).trans_eq
      (by simp : ∑ _ : ι, β = (Fintype.card ι : ℝ) * β)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel_left₀ hpos.ne' β)
  have hlog : 0 ≤ Real.log (Fintype.card ι) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card ι))
  refine le_trans ?_ (fano_minimaxRisk hcard θ P Q hfin hℓ hsep); gcongr

/-- **Generalized Fano's deterministic minimax lower bound** for real loss `L`. -/
theorem fano_minimax {ι Θ 𝓧 𝓨 : Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → Θ) (P : Kernel Θ 𝓧)
    [∀ i, IsProbabilityMeasure (P (θ i))] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hfin : ∀ i, klDiv (P (θ i)) Q ≠ ∞)
    {L : Θ → 𝓨 → ℝ} (hL_nn : ∀ i y, 0 ≤ L (θ i) y) (hL_meas : ∀ i, Measurable (L (θ i)))
    {δ : ℝ} (hδ : 0 ≤ δ) (hsep : ∀ i j y, i ≠ j → δ ≤ L (θ i) y + L (θ j) y)
    {T : 𝓧 → 𝓨} (hT : Measurable T)
    (hint : ∀ i, Integrable (fun x ↦ L (θ i) (T x)) (P (θ i))) :
    (δ / 2) * (1 - (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal) +
        Real.log 2) / Real.log (Fintype.card ι)) ≤
      ⨆ i : ι, ∫ x, L (θ i) (T x) ∂(P (θ i)) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hbdd : BddAbove (Set.range fun i : ι ↦ ∫ x, L (θ i) (T x) ∂(P (θ i))) :=
    (Set.finite_range _).bddAbove
  obtain ⟨i₀⟩ := hne
  have hsup_nn : 0 ≤ ⨆ i : ι, ∫ x, L (θ i) (T x) ∂(P (θ i)) :=
    (integral_nonneg fun x ↦ hL_nn i₀ (T x)).trans (le_ciSup hbdd i₀)
  set c := 1 - (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal) +
    Real.log 2) / Real.log (Fintype.card ι)
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hc).trans hsup_nn
  · let _ : MeasurableSpace ι := ⊤
    let P' : Kernel ι 𝓧 := Kernel.mk (fun i ↦ P (θ i)) Measurable.of_discrete
    have : IsMarkovKernel P' := ⟨fun i ↦ by dsimp [P']; infer_instance⟩
    let ℓ_X : ι → 𝓧 → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal (L (θ i) (T x))
    have hsep_X : IsPairwiseLossSeparated ℓ_X (ENNReal.ofReal (δ / 2))
        ((Finset.univ : Finset ι) : Set ι) :=
      isPairwiseLossSeparated_iff.mpr fun i _ j _ hij x ↦ by
        have hmax : δ / 2 ≤ max (L (θ i) (T x)) (L (θ j) (T x)) := by
          linarith [le_max_left (L (θ i) (T x)) (L (θ j) (T x)),
            le_max_right (L (θ i) (T x)) (L (θ j) (T x)), hsep i j (T x) hij]
        rw [← ENNReal.ofReal_max]
        exact ENNReal.ofReal_le_ofReal hmax
    have hfano := ProbabilityTheory.fano_minimaxRisk_lower_bound (P := P') (ℓ := ℓ_X)
      (Finset.card_univ (α := ι) ▸ hcard) (by linarith) hsep_X
      (fun i _ ↦ ((hL_meas i).comp hT).ennreal_ofReal) Q (fun i _ ↦ hfin i)
    simp only [Finset.card_univ] at hfano
    rw [show (∑ i : ι, (klDiv (P' i) Q).toReal) / Fintype.card ι =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal from by
          change (∑ i : ι, (klDiv (P (θ i)) Q).toReal) / Fintype.card ι = _
          rw [div_eq_inv_mul]] at hfano
    change ENNReal.ofReal (δ / 2 * max c 0) ≤ minimaxRisk ℓ_X P' at hfano
    rw [max_eq_left hc.le] at hfano
    have hub : minimaxRisk ℓ_X P' ≤ ENNReal.ofReal (⨆ i : ι, ∫ x, L (θ i) (T x) ∂(P (θ i))) := by
      refine (minimaxRisk_le_iSup_estimatorRisk ℓ_X P' (Kernel.id : Kernel 𝓧 𝓧)).trans
        (iSup_le fun i ↦ ?_)
      rw [estimatorRisk_id_right]
      have hrisk : ∫⁻ x, ℓ_X i x ∂(P' i) = ENNReal.ofReal (∫ x, L (θ i) (T x) ∂(P (θ i))) :=
        (ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ fun x ↦ hL_nn i (T x))).symm
      exact hrisk ▸ ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)
    exact (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp (hfano.trans hub)

/-- **Squared semimetric Fano minimax lower bound** for deterministic measurable `T : 𝓧 → Θ`. -/
theorem fano_minimax_sq_dist {ι Θ 𝓧 : Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (hcard : 2 ≤ Fintype.card ι) (θ : ι → Θ) (P : Kernel Θ 𝓧)
    [∀ i, IsProbabilityMeasure (P (θ i))] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hfin : ∀ i, klDiv (P (θ i)) Q ≠ ∞)
    {d : Θ → Θ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hsep : ∀ i j, i ≠ j → δ ≤ d (θ i) (θ j))
    (htri : ∀ i j y, d (θ i) (θ j) ≤ d (θ i) y + d (θ j) y)
    (hmeas : ∀ i, Measurable (d (θ i))) {T : 𝓧 → Θ} (hT : Measurable T)
    (hint : ∀ i, Integrable (fun x ↦ d (θ i) (T x) ^ 2) (P (θ i))) :
    (δ ^ 2 / 4) * (1 - (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (klDiv (P (θ i)) Q).toReal) +
        Real.log 2) / Real.log (Fintype.card ι)) ≤
      ⨆ i : ι, ∫ x, d (θ i) (T x) ^ 2 ∂(P (θ i)) := by
  have hsep_sq : ∀ i j y, i ≠ j → δ ^ 2 / 2 ≤ d (θ i) y ^ 2 + d (θ j) y ^ 2 := fun i j y hij ↦
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ (hsep i j hij) 2) (by norm_num)).trans
      (sq_div_two_le_sq_add_sq (hδ.trans (hsep i j hij)) (htri i j y))
  have hf := fano_minimax hcard θ P Q hfin (L := fun t y ↦ d t y ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun i ↦ (hmeas i).pow_const 2) (by positivity) hsep_sq hT hint
  linarith

end Fano

/-! ### Assouad's hypercube lemma -/

section AssouadHelpers

private lemma sum_hypercube_update_pair_fin {d : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin d → Bool) → M) (j : Fin d) :
    ∑ u : Fin d → Bool, (g (Function.update u j false) + g (Function.update u j true)) =
      2 • ∑ u : Fin d → Bool, g u := by
  have hpair : ∀ u : Fin d → Bool,
      g (Function.update u j false) + g (Function.update u j true) =
        g u + g (hypercubeFlip u j) := fun u ↦ by
    cases hu : u j
    · rw [Function.update_eq_self_iff.mpr hu.symm, hypercubeFlip_def, hu, Bool.not_false]
    · rw [add_comm (g (Function.update u j false)), Function.update_eq_self_iff.mpr hu.symm,
        hypercubeFlip_def, hu, Bool.not_true]
  have hflip : ∑ u : Fin d → Bool, g (hypercubeFlip u j) = ∑ u : Fin d → Bool, g u :=
    Equiv.sum_comp (Equiv.ofBijective _ (hypercubeFlip_bijective j)) g
  simp_rw [hpair, Finset.sum_add_distrib]
  rw [hflip, two_nsmul]

private lemma piCongrLeft'_symm_update {ι : Type*} [DecidableEq ι] {d : ℕ} (e : ι ≃ Fin d)
    (u : Fin d → Bool) (k : Fin d) (b : Bool) :
    (Equiv.piCongrLeft' (fun _ ↦ Bool) e).symm (Function.update u k b) =
      Function.update ((Equiv.piCongrLeft' (fun _ ↦ Bool) e).symm u) (e.symm k) b := by
  ext i
  simp only [Equiv.piCongrLeft'_symm_apply]
  by_cases hi : i = e.symm k
  · subst hi; simp
  · have hei : e i ≠ k := fun h ↦ hi (e.symm_apply_eq.mpr h.symm).symm
    simp [Function.update_of_ne hi, Function.update_of_ne hei]

private lemma piCongrLeft'_symm_hypercubeFlip {ι : Type*} [DecidableEq ι] {d : ℕ} (e : ι ≃ Fin d)
    (u : Fin d → Bool) (k : Fin d) (huk : u k = false) :
    (Equiv.piCongrLeft' (fun _ ↦ Bool) e).symm (hypercubeFlip u k) =
      Function.update ((Equiv.piCongrLeft' (fun _ ↦ Bool) e).symm u) (e.symm k) true := by
  rw [hypercubeFlip_def, huk, Bool.not_false]
  exact piCongrLeft'_symm_update e u k true

private lemma sum_hypercube_update_pair {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (g : (ι → Bool) → M) (j : ι) :
    ∑ v : ι → Bool, (g (Function.update v j false) + g (Function.update v j true)) =
      2 • ∑ v : ι → Bool, g v := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : (ι → Bool) ≃ (Fin (Fintype.card ι) → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) e
  have hL : (∑ v : ι → Bool, (g (Function.update v j false) + g (Function.update v j true))) =
      ∑ u : Fin (Fintype.card ι) → Bool,
        (g (Φ.symm (Function.update u (e j) false)) +
          g (Φ.symm (Function.update u (e j) true))) := by
    refine (Equiv.sum_comp Φ.symm _).symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
    have hF := piCongrLeft'_symm_update e u (e j) false
    have hT := piCongrLeft'_symm_update e u (e j) true
    rw [e.symm_apply_apply] at hF hT
    rw [hF, hT]
  rw [hL, sum_hypercube_update_pair_fin (fun u ↦ g (Φ.symm u)) (e j), Equiv.sum_comp Φ.symm g]

end AssouadHelpers

section Assouad

/-- **Assouad's hypercube minimax lower bound** (total-variation form) under
`ProbabilityTheory.IsLossSeparated`. -/
theorem assouad_minimaxRisk_of_isLossSeparated {ι Θ 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : (ι → Bool) → Θ) (P : Kernel Θ 𝓧) [∀ v, IsProbabilityMeasure (P (θ v))]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} {c_loss : ι → Bool → 𝓨 → ℝ≥0∞}
    (hc_meas : ∀ j b, Measurable (c_loss j b))
    (hdecomp : ∀ v y, ∑ j : ι, c_loss j (v j) y ≤ ℓ (θ v) y)
    {L : ι → ℝ≥0∞} (hsep : ∀ j, IsLossSeparated (c_loss j) (L j) false true)
    {α : ℝ}
    (htv : ∀ v j, tvDist (P (θ (Function.update v j false)))
      (P (θ (Function.update v j true))) ≤ 2 * (1 - α)) :
    (∑ j : ι, L j / 2) * ENNReal.ofReal α ≤ minimaxRisk ℓ P := by
  let N : ℝ≥0∞ := (Fintype.card (ι → Bool) : ℝ≥0∞)
  have hN0 : N ≠ 0 := by simp [N]
  have hN_top : N ≠ ∞ := by simp [N]
  let _ : MeasurableSpace Bool := ⊤
  refine le_minimaxRisk_iff.mpr fun κ _ ↦ ?_
  set R : ℝ≥0∞ := ⨆ θ', estimatorRisk ℓ P κ θ'
  have hv_le : ∀ v : ι → Bool, ∑ j : ι, ∫⁻ y, c_loss j (v j) y ∂(κ ∘ₘ P (θ v)) ≤ R := fun v ↦
    calc ∑ j : ι, ∫⁻ y, c_loss j (v j) y ∂(κ ∘ₘ P (θ v))
        = ∫⁻ y, ∑ j : ι, c_loss j (v j) y ∂(κ ∘ₘ P (θ v)) :=
            (lintegral_finsetSum Finset.univ fun j _ ↦ hc_meas j (v j)).symm
      _ ≤ estimatorRisk ℓ P κ (θ v) := by
            rw [estimatorRisk_def, Kernel.comp_apply]
            exact lintegral_mono fun y ↦ hdecomp v y
      _ ≤ R := le_iSup (estimatorRisk ℓ P κ) (θ v)
  have havg_sum : ∑ j : ι, N⁻¹ * ∑ v : ι → Bool, ∫⁻ y, c_loss j (v j) y ∂(κ ∘ₘ P (θ v)) ≤ R := by
    have hsum_v : ∑ v : ι → Bool, ∑ j : ι, ∫⁻ y, c_loss j (v j) y ∂(κ ∘ₘ P (θ v)) ≤ N * R :=
      (Finset.sum_le_sum fun v _ ↦ hv_le v).trans_eq (by simp [N])
    rw [Finset.sum_comm] at hsum_v
    have hmul : N⁻¹ * ∑ j : ι, ∑ v : ι → Bool, ∫⁻ y, c_loss j (v j) y ∂(κ ∘ₘ P (θ v)) ≤
        N⁻¹ * (N * R) := by gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hN_top, one_mul] at hmul
    simpa only [Finset.mul_sum] using hmul
  have hj_lb : ∀ j : ι, (L j / 2) * ENNReal.ofReal α ≤
      N⁻¹ * ∑ v : ι → Bool, ∫⁻ y, c_loss j (v j) y ∂(κ ∘ₘ P (θ v)) := fun j ↦ by
    let g : (ι → Bool) → ℝ≥0∞ := fun v ↦ ∫⁻ y, c_loss j (v j) y ∂(κ ∘ₘ P (θ v))
    have hpair := sum_hypercube_update_pair g j
    rw [two_nsmul, ← two_mul] at hpair
    have hterm : ∀ v : ι → Bool, L j * ENNReal.ofReal α ≤
        g (Function.update v j false) + g (Function.update v j true) := fun v ↦ by
      let P_v : Kernel Bool 𝓧 :=
        Kernel.mk (fun b ↦ P (θ (Function.update v j b))) Measurable.of_discrete
      have : IsMarkovKernel P_v := ⟨fun b ↦ by dsimp [P_v]; infer_instance⟩
      have hcam := leCam_pair_estimatorRisk_of_isLossSeparated (P := P_v)
        (hc_meas j false) (hsep j) κ
      have hα : ENNReal.ofReal α ≤ ENNReal.ofReal (1 - tvDist (P_v false) (P_v true) / 2) :=
        ENNReal.ofReal_le_ofReal (by dsimp [P_v]; linarith [htv v j])
      calc L j * ENNReal.ofReal α
          ≤ L j * ENNReal.ofReal (1 - tvDist (P_v false) (P_v true) / 2) := by gcongr
        _ ≤ estimatorRisk (c_loss j) P_v κ false + estimatorRisk (c_loss j) P_v κ true := hcam
        _ = g (Function.update v j false) + g (Function.update v j true) := by
              simp [estimatorRisk_def, Kernel.comp_apply, P_v, g, Function.update_self]
    have hsum_j : N * (L j * ENNReal.ofReal α) ≤ 2 * ∑ v : ι → Bool, g v := by
      rw [← hpair]
      exact (by simp [N] : N * (L j * ENNReal.ofReal α) =
        ∑ _ : ι → Bool, L j * ENNReal.ofReal α).trans_le
        (Finset.sum_le_sum fun v _ ↦ hterm v)
    have hmul : (2 * N)⁻¹ * (N * (L j * ENNReal.ofReal α)) ≤
        (2 * N)⁻¹ * (2 * ∑ v : ι → Bool, g v) := by gcongr
    have hcancel_l : (2 * N)⁻¹ * (N * (L j * ENNReal.ofReal α)) =
        (L j / 2) * ENNReal.ofReal α := by
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), div_eq_mul_inv]
      calc 2⁻¹ * N⁻¹ * (N * (L j * ENNReal.ofReal α))
          = (N⁻¹ * N) * ((L j * 2⁻¹) * ENNReal.ofReal α) := by ring
        _ = (L j * 2⁻¹) * ENNReal.ofReal α := by
            rw [ENNReal.inv_mul_cancel hN0 hN_top, one_mul]
    have hcancel_r : (2 * N)⁻¹ * (2 * ∑ v : ι → Bool, g v) = N⁻¹ * ∑ v : ι → Bool, g v := by
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      calc 2⁻¹ * N⁻¹ * (2 * ∑ v : ι → Bool, g v)
          = N⁻¹ * (2⁻¹ * 2) * ∑ v : ι → Bool, g v := by ring
        _ = N⁻¹ * ∑ v : ι → Bool, g v := by
            rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    rwa [hcancel_l, hcancel_r] at hmul
  calc (∑ j : ι, L j / 2) * ENNReal.ofReal α
      = ∑ j : ι, (L j / 2) * ENNReal.ofReal α := Finset.sum_mul _ _ _
    _ ≤ ∑ j : ι, N⁻¹ * ∑ v : ι → Bool, ∫⁻ y, c_loss j (v j) y ∂(κ ∘ₘ P (θ v)) :=
        Finset.sum_le_sum fun j _ ↦ hj_lb j
    _ ≤ R := havg_sum

/-- **Assouad's Pinsker hypercube minimax lower bound** for an arbitrary finite index set `ι`,
derived directly from `ProbabilityTheory.assouad_minimaxRisk_lower_bound`. -/
theorem assouad_minimaxRisk_pinsker {ι Θ 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : (ι → Bool) → Θ) (P : Kernel Θ 𝓧) [∀ v, IsProbabilityMeasure (P (θ v))]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} {c_loss : ι → Bool → 𝓨 → ℝ≥0∞} {L : ℝ} (hL : 0 ≤ L) {β : ℝ≥0∞}
    (hdecomp : ∀ v y, ∑ j : ι, c_loss j (v j) y ≤ ℓ (θ v) y)
    (hc_meas : ∀ j, Measurable (c_loss j false))
    (hsep : ∀ j, IsLossSeparated (c_loss j) (ENNReal.ofReal L) false true)
    (hkl : ∀ v j, v j = false → klDiv (P (θ v)) (P (θ (Function.update v j true))) ≤ β) :
    ENNReal.ofReal ((Fintype.card ι : ℝ) * L / 2) * ((1 : ℝ≥0∞) - (β / 2) ^ (1 / 2 : ℝ)) ≤
      minimaxRisk ℓ P := by
  let d := Fintype.card ι
  let e : ι ≃ Fin d := Fintype.equivFin ι
  let Φ : (ι → Bool) ≃ (Fin d → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) e
  let _ : MeasurableSpace (Fin d → Bool) := ⊤
  let P' : Kernel (Fin d → Bool) 𝓧 := Kernel.mk (fun u ↦ P (θ (Φ.symm u))) Measurable.of_discrete
  have : IsMarkovKernel P' := ⟨fun u ↦ by dsimp [P']; infer_instance⟩
  let ℓ' : (Fin d → Bool) → 𝓨 → ℝ≥0∞ := fun u y ↦ ℓ (θ (Φ.symm u)) y
  let c' : Fin d → Bool → 𝓨 → ℝ≥0∞ := fun k b y ↦ c_loss (e.symm k) b y
  have hdecomp' : ∀ u y, ∑ k : Fin d, c' k (u k) y ≤ ℓ' u y := fun u y ↦ by
    have hsum : ∑ k : Fin d, c_loss (e.symm k) (u k) y =
        ∑ j : ι, c_loss j ((Φ.symm u) j) y := by
      have hs := Equiv.sum_comp e.symm (fun j ↦ c_loss j ((Φ.symm u) j) y)
      simpa [Φ, Equiv.piCongrLeft'_symm_apply] using hs
    exact hsum ▸ hdecomp (Φ.symm u) y
  have hkl' : ∀ k u, u k = false → klDiv (P' u) (P' (hypercubeFlip u k)) ≤ β := fun k u huk ↦ by
    have hv : (Φ.symm u) (e.symm k) = false := by
      simpa [Φ, Equiv.piCongrLeft'_symm_apply] using huk
    have hflip := piCongrLeft'_symm_hypercubeFlip e u k huk
    change klDiv (P (θ (Φ.symm u))) (P (θ (Φ.symm (hypercubeFlip u k)))) ≤ β
    rw [hflip]
    exact hkl (Φ.symm u) (e.symm k) hv
  have hass := ProbabilityTheory.assouad_minimaxRisk_lower_bound (d := d) (P := P') (θ := id)
    (ℓ := ℓ') (ℓCoord := c') hL hdecomp' (fun k ↦ hc_meas (e.symm k))
    (fun k y ↦ isLossSeparated_iff.mp (hsep (e.symm k)) y) hkl'
  have hmin : minimaxRisk ℓ' P' ≤ minimaxRisk ℓ P :=
    minimaxRisk_comp_le_minimaxRisk (fun u ↦ θ (Φ.symm u)) P P' (fun _ ↦ rfl) ℓ
  exact hass.trans hmin

/-- **Assouad's hypercube minimax lower bound** (total-variation form). -/
theorem assouad_minimaxRisk {ι Θ 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : (ι → Bool) → Θ) (P : Kernel Θ 𝓧) [∀ v, IsProbabilityMeasure (P (θ v))]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} {c_loss : ι → Bool → 𝓨 → ℝ≥0∞}
    (hc_meas : ∀ j b, Measurable (c_loss j b))
    (hdecomp : ∀ v y, ∑ j : ι, c_loss j (v j) y ≤ ℓ (θ v) y)
    {δ : ι → ℝ≥0∞} (hsep : ∀ j y, δ j ≤ c_loss j false y + c_loss j true y)
    {α : ℝ}
    (htv : ∀ v j, tvDist (P (θ (Function.update v j false)))
      (P (θ (Function.update v j true))) ≤ 2 * (1 - α)) :
    (∑ j : ι, δ j / 4) * ENNReal.ofReal α ≤ minimaxRisk ℓ P := by
  have hdiv : ∀ j : ι, (δ j / 2) / 2 = δ j / 4 :=
    fun j ↦ (div_four_eq_div_two_div_two (δ j)).symm
  simpa only [hdiv] using assouad_minimaxRisk_of_isLossSeparated θ P hc_meas hdecomp
    (fun j ↦ isLossSeparated_half_of_le_add (hsep j)) htv

/-- **Assouad's hypercube minimax lower bound** (Bretagnolle–Huber KL form). -/
theorem assouad_minimaxRisk_kl {ι Θ 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : (ι → Bool) → Θ) (P : Kernel Θ 𝓧) [∀ v, IsProbabilityMeasure (P (θ v))]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} {c_loss : ι → Bool → 𝓨 → ℝ≥0∞}
    (hc_meas : ∀ j b, Measurable (c_loss j b))
    (hdecomp : ∀ v y, ∑ j : ι, c_loss j (v j) y ≤ ℓ (θ v) y)
    {δ : ι → ℝ≥0∞} (hsep : ∀ j y, δ j ≤ c_loss j false y + c_loss j true y)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hkl : ∀ v j, klDiv (P (θ (Function.update v j false)))
      (P (θ (Function.update v j true))) ≤ ENNReal.ofReal γ) :
    (∑ j : ι, δ j / 4) * ENNReal.ofReal (1 - √(1 - Real.exp (-γ))) ≤ minimaxRisk ℓ P :=
  assouad_minimaxRisk θ P hc_meas hdecomp hsep fun v j ↦
    tvDist_div_two_le_bh_of_le _ _ hγ (hkl v j)

/-- **Assouad's hypercube minimax lower bound** (exponential KL form). -/
theorem assouad_minimaxRisk_kl_exp {ι Θ 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : (ι → Bool) → Θ) (P : Kernel Θ 𝓧) [∀ v, IsProbabilityMeasure (P (θ v))]
    {ℓ : Θ → 𝓨 → ℝ≥0∞} {c_loss : ι → Bool → 𝓨 → ℝ≥0∞}
    (hc_meas : ∀ j b, Measurable (c_loss j b))
    (hdecomp : ∀ v y, ∑ j : ι, c_loss j (v j) y ≤ ℓ (θ v) y)
    {δ : ι → ℝ≥0∞} (hsep : ∀ j y, δ j ≤ c_loss j false y + c_loss j true y)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hkl : ∀ v j, klDiv (P (θ (Function.update v j false)))
      (P (θ (Function.update v j true))) ≤ ENNReal.ofReal γ) :
    (∑ j : ι, δ j / 8) * ENNReal.ofReal (Real.exp (-γ)) ≤ minimaxRisk ℓ P := by
  have hsum_eq : ∑ j : ι, δ j / 8 = 2⁻¹ * ∑ j : ι, δ j / 4 := by
    rw [Finset.mul_sum]; congr 1 with j; exact div_eight_eq_half_div_four (δ j)
  have hle := half_exp_le_one_sub_sqrt_one_sub_exp hγ
  calc (∑ j : ι, δ j / 8) * ENNReal.ofReal (Real.exp (-γ))
      = (∑ j : ι, δ j / 4) * ENNReal.ofReal (2⁻¹ * Real.exp (-γ)) := by
          rw [hsum_eq, ENNReal.ofReal_mul (by norm_num), ennreal_ofReal_inv_two]; ring
    _ ≤ (∑ j : ι, δ j / 4) * ENNReal.ofReal (1 - √(1 - Real.exp (-γ))) := by gcongr
    _ ≤ minimaxRisk ℓ P := assouad_minimaxRisk_kl θ P hc_meas hdecomp hsep hγ hkl

/-- **Assouad's deterministic hypercube minimax bound** (total-variation form). -/
theorem assouad_minimax {ι Θ 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : (ι → Bool) → Θ) (P : Kernel Θ 𝓧) [∀ v, IsProbabilityMeasure (P (θ v))]
    {L : Θ → 𝓨 → ℝ} {c_loss : ι → Bool → 𝓨 → ℝ}
    (hc_nn : ∀ j b y, 0 ≤ c_loss j b y) (hc_meas : ∀ j b, Measurable (c_loss j b))
    (hdecomp : ∀ v y, ∑ j : ι, c_loss j (v j) y ≤ L (θ v) y)
    {δ : ι → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hsep : ∀ j y, δ j ≤ c_loss j false y + c_loss j true y)
    {T : 𝓧 → 𝓨} (hT : Measurable T)
    (hint : ∀ v, Integrable (fun x ↦ L (θ v) (T x)) (P (θ v)))
    {α : ℝ}
    (htv : ∀ v j, tvDist (P (θ (Function.update v j false)))
      (P (θ (Function.update v j true))) ≤ 2 * (1 - α)) :
    (∑ j : ι, δ j / 4) * α ≤ ⨆ v : ι → Bool, ∫ x, L (θ v) (T x) ∂(P (θ v)) := by
  have hbdd : BddAbove (Set.range fun v : ι → Bool ↦ ∫ x, L (θ v) (T x) ∂(P (θ v))) :=
    (Set.finite_range _).bddAbove
  let v₀ : ι → Bool := fun _ ↦ false
  have hL_nn : ∀ v y, 0 ≤ L (θ v) y := fun v y ↦
    (Finset.sum_nonneg fun j _ ↦ hc_nn j (v j) y).trans (hdecomp v y)
  have hsup_nn : 0 ≤ ⨆ v : ι → Bool, ∫ x, L (θ v) (T x) ∂(P (θ v)) :=
    (integral_nonneg fun x ↦ hL_nn v₀ (T x)).trans (le_ciSup hbdd v₀)
  rcases le_or_gt α 0 with hα | hα
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (Finset.sum_nonneg fun j _ ↦ by linarith [hδ j]) hα).trans hsup_nn
  · let _ : MeasurableSpace (ι → Bool) := ⊤
    let P' : Kernel (ι → Bool) 𝓧 := Kernel.mk (fun v ↦ P (θ v)) Measurable.of_discrete
    have : IsMarkovKernel P' := ⟨fun v ↦ by dsimp [P']; infer_instance⟩
    let ℓ_X : (ι → Bool) → 𝓧 → ℝ≥0∞ := fun v x ↦ ENNReal.ofReal (L (θ v) (T x))
    let c_X : ι → Bool → 𝓧 → ℝ≥0∞ := fun j b x ↦ ENNReal.ofReal (c_loss j b (T x))
    have hc_X : ∀ j b, Measurable (c_X j b) := fun j b ↦ ((hc_meas j b).comp hT).ennreal_ofReal
    have hdecomp_X : ∀ v x, ∑ j : ι, c_X j (v j) x ≤ ℓ_X v x := fun v x ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hc_nn j (v j) (T x))]
      exact ENNReal.ofReal_le_ofReal (hdecomp v (T x))
    have hsep_X : ∀ j x, ENNReal.ofReal (δ j) ≤ c_X j false x + c_X j true x := fun j x ↦ by
      rw [← ENNReal.ofReal_add (hc_nn j false (T x)) (hc_nn j true (T x))]
      exact ENNReal.ofReal_le_ofReal (hsep j (T x))
    have hass := assouad_minimaxRisk id P' hc_X hdecomp_X hsep_X htv
    have hlhs : (∑ j : ι, ENNReal.ofReal (δ j) / 4) * ENNReal.ofReal α =
        ENNReal.ofReal ((∑ j : ι, δ j / 4) * α) := by
      have hdiv : ∀ j : ι, ENNReal.ofReal (δ j) / 4 = ENNReal.ofReal (δ j / 4) := fun j ↦ by
        rw [← ENNReal.ofReal_ofNat 4, ENNReal.ofReal_div_of_pos (by norm_num)]
      simp_rw [hdiv]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by linarith [hδ j]),
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ ↦ by linarith [hδ j])]
    have hub : minimaxRisk ℓ_X P' ≤
        ENNReal.ofReal (⨆ v : ι → Bool, ∫ x, L (θ v) (T x) ∂(P (θ v))) := by
      refine (minimaxRisk_le_iSup_estimatorRisk ℓ_X P' (Kernel.id : Kernel 𝓧 𝓧)).trans
        (iSup_le fun v ↦ ?_)
      rw [estimatorRisk_id_right]
      have hrisk : ∫⁻ x, ℓ_X v x ∂(P' v) = ENNReal.ofReal (∫ x, L (θ v) (T x) ∂(P (θ v))) :=
        (ofReal_integral_eq_lintegral_ofReal (hint v)
          (ae_of_all _ fun x ↦ hL_nn v (T x))).symm
      exact hrisk ▸ ENNReal.ofReal_le_ofReal (le_ciSup hbdd v)
    exact (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp (hlhs ▸ hass.trans hub)

/-- **Assouad's deterministic hypercube minimax bound** (Bretagnolle–Huber KL form). -/
theorem assouad_minimax_kl {ι Θ 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : (ι → Bool) → Θ) (P : Kernel Θ 𝓧) [∀ v, IsProbabilityMeasure (P (θ v))]
    {L : Θ → 𝓨 → ℝ} {c_loss : ι → Bool → 𝓨 → ℝ}
    (hc_nn : ∀ j b y, 0 ≤ c_loss j b y) (hc_meas : ∀ j b, Measurable (c_loss j b))
    (hdecomp : ∀ v y, ∑ j : ι, c_loss j (v j) y ≤ L (θ v) y)
    {δ : ι → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hsep : ∀ j y, δ j ≤ c_loss j false y + c_loss j true y)
    {T : 𝓧 → 𝓨} (hT : Measurable T)
    (hint : ∀ v, Integrable (fun x ↦ L (θ v) (T x)) (P (θ v)))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hkl : ∀ v j, klDiv (P (θ (Function.update v j false)))
      (P (θ (Function.update v j true))) ≤ ENNReal.ofReal γ) :
    (∑ j : ι, δ j / 4) * (1 - √(1 - Real.exp (-γ))) ≤
      ⨆ v : ι → Bool, ∫ x, L (θ v) (T x) ∂(P (θ v)) :=
  assouad_minimax θ P hc_nn hc_meas hdecomp hδ hsep hT hint fun v j ↦
    tvDist_div_two_le_bh_of_le _ _ hγ (hkl v j)

/-- **Assouad's deterministic hypercube minimax bound** (exponential KL form). -/
theorem assouad_minimax_kl_exp {ι Θ 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    (θ : (ι → Bool) → Θ) (P : Kernel Θ 𝓧) [∀ v, IsProbabilityMeasure (P (θ v))]
    {L : Θ → 𝓨 → ℝ} {c_loss : ι → Bool → 𝓨 → ℝ}
    (hc_nn : ∀ j b y, 0 ≤ c_loss j b y) (hc_meas : ∀ j b, Measurable (c_loss j b))
    (hdecomp : ∀ v y, ∑ j : ι, c_loss j (v j) y ≤ L (θ v) y)
    {δ : ι → ℝ} (hδ : ∀ j, 0 ≤ δ j)
    (hsep : ∀ j y, δ j ≤ c_loss j false y + c_loss j true y)
    {T : 𝓧 → 𝓨} (hT : Measurable T)
    (hint : ∀ v, Integrable (fun x ↦ L (θ v) (T x)) (P (θ v)))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hkl : ∀ v j, klDiv (P (θ (Function.update v j false)))
      (P (θ (Function.update v j true))) ≤ ENNReal.ofReal γ) :
    (∑ j : ι, δ j / 8) * Real.exp (-γ) ≤ ⨆ v : ι → Bool, ∫ x, L (θ v) (T x) ∂(P (θ v)) := by
  have hle := half_exp_le_one_sub_sqrt_one_sub_exp hγ
  have hsum_nn : 0 ≤ ∑ j : ι, δ j / 4 := Finset.sum_nonneg fun j _ ↦ by linarith [hδ j]
  have hsum_eq : ∑ j : ι, δ j / 8 = 2⁻¹ * ∑ j : ι, δ j / 4 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmul : (∑ j : ι, δ j / 8) * Real.exp (-γ) ≤
      (∑ j : ι, δ j / 4) * (1 - √(1 - Real.exp (-γ))) := by
    calc (∑ j : ι, δ j / 8) * Real.exp (-γ)
        = (∑ j : ι, δ j / 4) * (2⁻¹ * Real.exp (-γ)) := by rw [hsum_eq]; ring
      _ ≤ (∑ j : ι, δ j / 4) * (1 - √(1 - Real.exp (-γ))) :=
            mul_le_mul_of_nonneg_left hle hsum_nn
  exact hmul.trans (assouad_minimax_kl θ P hc_nn hc_meas hdecomp hδ hsep hT hint hγ hkl)

end Assouad

/-! ### Active non-vacuity and sharpness witnesses -/

section Witnesses

private lemma bernoulliMeasure_tvDist_le_two_mul_abs (p q : unitInterval) :
    tvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≤
      2 * |(p : ℝ) - q| := by
  have hetv : etvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) ≤
      2 * ENNReal.ofReal |(p : ℝ) - q| := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun A _ ↦ ?_
    have hpT : (bernoulliMeasure true false p).real {true} = (p : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
    have hqT : (bernoulliMeasure true false q).real {true} = (q : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
    have hpF : (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl
    have hqF : (bernoulliMeasure true false q).real {false} = 1 - (q : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl
    have hdiff : (bernoulliMeasure true false p).real A -
        (bernoulliMeasure true false q).real A ≤ |(p : ℝ) - q| := by
      by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
      · have hA : A = Set.univ := by ext b; cases b <;> simp [ht, hf]
        simp [hA, abs_nonneg]
      · have hA : A = {true} := by ext b; cases b <;> simp [ht, hf]
        rw [hA, hpT, hqT]; exact le_abs_self _
      · have hA : A = {false} := by ext b; cases b <;> simp [ht, hf]
        rw [hA, hpF, hqF]; linarith [neg_le_abs ((p : ℝ) - q)]
      · have hA : A = ∅ := by ext b; cases b <;> simp [ht, hf]
        simp [hA, abs_nonneg]
    have he := ENNReal.ofReal_le_ofReal (by linarith : (bernoulliMeasure true false p).real A ≤
      (bernoulliMeasure true false q).real A + |(p : ℝ) - q|)
    rwa [ENNReal.ofReal_add measureReal_nonneg (abs_nonneg _), measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (abs_nonneg _)] at hr

/-- **Non-vacuity and sharpness witness for Le Cam's two-point method** on `Bool`. -/
theorem exists_leCam_twoPoint_witness_bool :
    ∃ (P : Kernel Bool Bool) (_ : IsMarkovKernel P) (ℓ : Bool → Bool → ℝ≥0∞),
      (∀ y, (1 : ℝ≥0∞) ≤ ℓ false y + ℓ true y) ∧
      klDiv (P false) (P true) ≠ ∞ ∧
      0 < klDiv (P false) (P true) ∧
      0 < hellingerSq (P false) (P true) ∧
      8⁻¹ ≤ minimaxRisk ℓ P ∧ minimaxRisk ℓ P ≤ 4⁻¹ := by
  let p₀ : unitInterval := ⟨4⁻¹, by norm_num, by norm_num⟩
  let p₁ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let P : Kernel Bool Bool :=
    Kernel.mk (fun b ↦ bernoulliMeasure true false (if b then p₁ else p₀)) Measurable.of_discrete
  have : IsMarkovKernel P := ⟨fun b ↦ by cases b <;> dsimp [P] <;> infer_instance⟩
  let ℓ : Bool → Bool → ℝ≥0∞ := fun θ y ↦ if θ = y then 0 else 1
  have hsep : ∀ y, (1 : ℝ≥0∞) ≤ ℓ false y + ℓ true y := fun y ↦ by cases y <;> simp [ℓ]
  have hP0 : P false = bernoulliMeasure true false p₀ := rfl
  have hP1 : P true = bernoulliMeasure true false p₁ := rfl
  have hkl_fin : klDiv (P false) (P true) ≠ ∞ := by
    rw [hP0, hP1, ← binaryKL_def]
    exact binaryKL_ne_top_of_pos_of_lt_one p₀ (by norm_num [p₁]) (by norm_num [p₁])
  have hkl_pos : 0 < klDiv (P false) (P true) := by
    rw [hP0, hP1, ← binaryKL_def, pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
    intro h; have hv := congrArg Subtype.val h; norm_num [p₀, p₁] at hv
  have hhell_pos : 0 < hellingerSq (P false) (P true) := by
    have hne : P false ≠ P true := fun h ↦ by
      have hv := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h
      rw [hP0, hP1, bernoulliMeasure_real_apply_of_mem_of_notMem p₀ (measurableSet_singleton true)
          rfl (by simp),
        bernoulliMeasure_real_apply_of_mem_of_notMem p₁ (measurableSet_singleton true)
          rfl (by simp)] at hv
      norm_num [p₀, p₁] at hv
    exact lt_of_le_of_ne (hellingerSq_nonneg _ _)
      (fun h0 ↦ hne (hellingerSq_eq_zero_iff.mp h0.symm))
  have htv : tvDist (P false) (P true) ≤ 1 := by
    rw [hP0, hP1]
    exact (bernoulliMeasure_tvDist_le_two_mul_abs p₀ p₁).trans (by norm_num [p₀, p₁])
  have hlb : 8⁻¹ ≤ minimaxRisk ℓ P := by
    have hcam := leCam_twoPoint (P := P) (θ₀ := false) (θ₁ := true) Measurable.of_discrete hsep
    have hhalf : (2⁻¹ : ℝ≥0∞) ≤ ENNReal.ofReal (1 - tvDist (P false) (P true) / 2) := by
      rw [← ennreal_ofReal_inv_two]; exact ENNReal.ofReal_le_ofReal (by linarith)
    calc (8⁻¹ : ℝ≥0∞) = (1 / 4) * 2⁻¹ := by
          rw [one_div, show (8 : ℝ≥0∞) = 4 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
      _ ≤ (1 / 4) * ENNReal.ofReal (1 - tvDist (P false) (P true) / 2) := by gcongr
      _ ≤ minimaxRisk ℓ P := hcam
  have hub : minimaxRisk ℓ P ≤ 4⁻¹ := by
    refine iInf₂_le_of_le Kernel.id inferInstance (iSup_le fun θ ↦ ?_)
    rw [Kernel.comp_apply, Measure.id_comp]
    cases θ
    · rw [hP0, lintegral_fintype, Fintype.sum_bool]
      simp only [ℓ, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
      rw [bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) p₀
          (measurableSet_singleton true) rfl (by simp),
        ENNReal.le_inv_iff_mul_le, show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
        ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, unitInterval.coe_toNNReal]
      norm_num [p₀]
    · rw [hP1, lintegral_fintype, Fintype.sum_bool]
      simp only [ℓ, Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, zero_add]
      rw [bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) p₁
          (measurableSet_singleton false) (by simp) rfl,
        ENNReal.le_inv_iff_mul_le, show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
        ← ENNReal.coe_mul, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, unitInterval.coe_toNNReal,
        unitInterval.coe_symm_eq]
      norm_num [p₁]
  exact ⟨P, inferInstance, ℓ, hsep, hkl_fin, hkl_pos, hhell_pos, hlb, hub⟩

/-- **Non-vacuity and sharpness witness for Fano's minimax bound** on `Fin 3`. -/
theorem exists_fano_minimaxRisk_witness_fin3 :
    ∃ (P : Kernel (Fin 3) Bool) (_ : IsMarkovKernel P) (Q : Measure Bool)
      (_ : IsProbabilityMeasure Q) (ℓ : Fin 3 → Fin 3 → ℝ≥0∞),
      (∀ i, klDiv (P i) Q ≠ ∞) ∧
      (∀ i j y, i ≠ j → (1 : ℝ≥0∞) ≤ ℓ i y + ℓ j y) ∧
      0 < (1 / 2 : ℝ≥0∞) * ENNReal.ofReal
          (1 - (((Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ i : Fin 3, (klDiv (P i) Q).toReal) +
            Real.log 2) / Real.log (Fintype.card (Fin 3))) ∧
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal
          (1 - (((Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ i : Fin 3, (klDiv (P i) Q).toReal) +
            Real.log 2) / Real.log (Fintype.card (Fin 3))) ≤ minimaxRisk ℓ P ∧
      minimaxRisk ℓ P ≤ 1 := by
  let q : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let p₁ : unitInterval := ⟨5 / 8, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨3 / 8, by norm_num, by norm_num⟩
  let param : Fin 3 → unitInterval := ![q, p₁, p₂]
  let P : Kernel (Fin 3) Bool :=
    Kernel.mk (fun i ↦ bernoulliMeasure true false (param i)) Measurable.of_discrete
  have : IsMarkovKernel P := ⟨fun i ↦ by dsimp [P]; infer_instance⟩
  let Q : Measure Bool := bernoulliMeasure true false q
  let ℓ : Fin 3 → Fin 3 → ℝ≥0∞ := fun i y ↦ if i = y then 0 else 1
  have hkl_fin : ∀ i : Fin 3, klDiv (P i) Q ≠ ∞ := fun i ↦ by
    dsimp [P, Q]; rw [← binaryKL_def]
    exact binaryKL_ne_top_of_pos_of_lt_one (param i) (by norm_num [q]) (by norm_num [q])
  have hsep : ∀ i j y : Fin 3, i ≠ j → (1 : ℝ≥0∞) ≤ ℓ i y + ℓ j y := fun i j y hij ↦ by
    by_cases hy : i = y
    · subst hy; simp [ℓ, hij.symm]
    · simp [ℓ, hy]
  have hkl_bound : ∀ i : Fin 3, (klDiv (P i) Q).toReal ≤ 1 / 16 := by
    have hbin1 : (binaryKL p₁ q).toReal ≤ 1 / 16 := by
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
      rw [binaryKL_of_pos_of_lt_one p₁ (by norm_num [q]) (by norm_num [q])]
      have hl1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (5 / 8) / 2⁻¹)
      have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 - 5 / 8) / (1 - 2⁻¹))
      refine ENNReal.ofReal_le_ofReal ?_
      change (5 / 8 : ℝ) * Real.log ((5 / 8 : ℝ) / 2⁻¹) +
          (1 - 5 / 8) * Real.log ((1 - 5 / 8) / (1 - 2⁻¹)) ≤ 1 / 16
      linarith
    intro i; fin_cases i
    · change (klDiv (P 0) Q).toReal ≤ 1 / 16
      have h0 : P 0 = Q := rfl
      rw [h0, klDiv_self, ENNReal.toReal_zero]; norm_num
    · simpa [P, Q, param, ← binaryKL_def] using hbin1
    · have hsymm : binaryKL p₂ q = binaryKL p₁ q := by
        rw [← binaryKL_symm p₂ q]; congr 1 <;> ext <;> norm_num [p₁, p₂, q]
      simpa [P, Q, param, ← binaryKL_def, hsymm] using hbin1
  have hlog32 : 1 / 3 ≤ Real.log (3 / 2) := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl; linarith
  have hpos_real : 0 < 1 - (((Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ i : Fin 3, (klDiv (P i) Q).toReal) +
      Real.log 2) / Real.log (Fintype.card (Fin 3)) := by
    have havg : (3 : ℝ)⁻¹ * ∑ i : Fin 3, (klDiv (P i) Q).toReal ≤ 1 / 16 := by
      have hsum : ∑ i : Fin 3, (klDiv (P i) Q).toReal ≤ 3 * (1 / 16) :=
        (Finset.sum_le_sum fun i _ ↦ hkl_bound i).trans_eq (by simp)
      linarith
    have hsub : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    exact sub_pos.mpr ((div_lt_one (Real.log_pos (by norm_num))).mpr (by linarith))
  have hpos : 0 < (1 / 2 : ℝ≥0∞) * ENNReal.ofReal
      (1 - (((Fintype.card (Fin 3) : ℝ)⁻¹ * ∑ i : Fin 3, (klDiv (P i) Q).toReal) +
        Real.log 2) / Real.log (Fintype.card (Fin 3))) :=
    ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr hpos_real).ne'
  have hlb := fano_minimaxRisk (by norm_num : 2 ≤ Fintype.card (Fin 3)) id P Q hkl_fin
    (fun _ ↦ Measurable.of_discrete) hsep
  have hub : minimaxRisk ℓ P ≤ 1 := by
    refine iInf₂_le_of_le (Kernel.const Bool (Measure.dirac 0)) inferInstance (iSup_le fun i ↦ ?_)
    rw [Kernel.comp_apply, Measure.const_comp]
    simp only [measure_univ, one_smul, lintegral_dirac' _ Measurable.of_discrete]
    by_cases hi : i = 0 <;> simp [ℓ, hi]
  exact ⟨P, inferInstance, Q, inferInstance, ℓ, hkl_fin, hsep, hpos, hlb, hub⟩

/-- **Non-vacuity and sharpness witness for Assouad's hypercube lemma** on `Fin 2 → Bool`. -/
theorem exists_assouad_minimaxRisk_witness_fin2_bool :
    ∃ (P : Kernel (Fin 2 → Bool) (Fin 2 → Bool)) (_ : IsMarkovKernel P)
      (ℓ : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ≥0∞)
      (c_loss : Fin 2 → Bool → (Fin 2 → Bool) → ℝ≥0∞),
      (∀ j b, Measurable (c_loss j b)) ∧
      (∀ v y, ∑ j : Fin 2, c_loss j (v j) y ≤ ℓ v y) ∧
      (∀ j y, (1 : ℝ≥0∞) ≤ c_loss j false y + c_loss j true y) ∧
      (∀ v j, tvDist (P (Function.update v j false)) (P (Function.update v j true)) ≤
        2 * (1 - (3 / 4 : ℝ))) ∧
      3 / 8 ≤ minimaxRisk ℓ P ∧ minimaxRisk ℓ P ≤ 2 := by
  let pF : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  let pT : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let marg : Bool → Measure Bool := fun b ↦ bernoulliMeasure true false (if b then pT else pF)
  have : ∀ b, IsProbabilityMeasure (marg b) := fun b ↦ by
    cases b <;> dsimp [marg] <;> infer_instance
  let P : Kernel (Fin 2 → Bool) (Fin 2 → Bool) :=
    Kernel.mk (fun v ↦ Measure.pi (fun j : Fin 2 ↦ marg (v j))) Measurable.of_discrete
  have : IsMarkovKernel P := ⟨fun v ↦ by dsimp [P]; infer_instance⟩
  let c_loss : Fin 2 → Bool → (Fin 2 → Bool) → ℝ≥0∞ := fun j b y ↦ if b = y j then 0 else 1
  let ℓ : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ≥0∞ := fun v y ↦ ∑ j : Fin 2, c_loss j (v j) y
  have hc_meas : ∀ j b, Measurable (c_loss j b) := fun _ _ ↦ Measurable.of_discrete
  have hdecomp : ∀ v y, ∑ j : Fin 2, c_loss j (v j) y ≤ ℓ v y := fun _ _ ↦ le_rfl
  have hsep : ∀ j y, (1 : ℝ≥0∞) ≤ c_loss j false y + c_loss j true y := fun j y ↦ by
    cases hy : y j <;> simp [c_loss, hy]
  have htv : ∀ v j, tvDist (P (Function.update v j false)) (P (Function.update v j true)) ≤
      2 * (1 - (3 / 4 : ℝ)) := fun v j ↦ by
    let k_other : Fin 2 := 1 - j
    let φ : Bool → Bool → Fin 2 → Bool := fun b₀ b' k ↦ if k = j then b₀ else b'
    let η : Kernel Bool (Fin 2 → Bool) :=
      Kernel.mk (fun b₀ ↦ (marg (v k_other)).map (φ b₀)) Measurable.of_discrete
    have : IsMarkovKernel η := ⟨fun b₀ ↦ by dsimp [η]; infer_instance⟩
    have hcomp : ∀ b : Bool, η ∘ₘ marg b = P (Function.update v j b) := fun b ↦ by
      refine Measure.ext_of_singleton fun w ↦ ?_
      rw [Measure.bind_apply (measurableSet_singleton w) η.aemeasurable, lintegral_fintype]
      have hη_eval : ∀ b₀ : Bool, η b₀ {w} =
          if b₀ = w j then marg (v k_other) {w k_other} else 0 := fun b₀ ↦ by
        have hpre : φ b₀ ⁻¹' {w} = if b₀ = w j then {w k_other} else ∅ := by
          ext x
          fin_cases j
          · by_cases hb : b₀ = w 0 <;>
              simp [φ, k_other, hb, funext_iff, Fin.forall_fin_two]
          · by_cases hb : b₀ = w 1 <;>
              simp [φ, k_other, hb, funext_iff, Fin.forall_fin_two]
        dsimp [η]
        rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w), hpre]
        split_ifs <;> simp
      simp_rw [hη_eval, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp [P]
      rw [Measure.pi_singleton, Fin.prod_univ_two]
      fin_cases j
      · simp only [k_other, Fin.isValue, Fin.zero_eta, sub_zero, Function.update_self, ne_eq,
          one_ne_zero, not_false_eq_true, Function.update_of_ne]
        rw [mul_comm]
      · simp [k_other]
    rw [← hcomp false, ← hcomp true]
    refine (tvDist_comp_le η (by simp only [measure_univ])).trans ?_
    simpa [marg] using (bernoulliMeasure_tvDist_le_two_mul_abs pF pT).trans (by norm_num [pF, pT])
  have hlb : (3 / 8 : ℝ≥0∞) ≤ minimaxRisk ℓ P := by
    have hass := assouad_minimaxRisk id P hc_meas hdecomp hsep htv
    have hlhs : (∑ _ : Fin 2, (1 : ℝ≥0∞) / 4) * ENNReal.ofReal (3 / 4 : ℝ) = 3 / 8 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        show (1 : ℝ≥0∞) / 4 = ENNReal.ofReal (1 / 4) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
        show (3 : ℝ≥0∞) / 8 = ENNReal.ofReal (3 / 8) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; norm_num
    exact hlhs ▸ hass
  have hub : minimaxRisk ℓ P ≤ 2 := by
    refine iInf₂_le_of_le (Kernel.const (Fin 2 → Bool) (Measure.dirac (fun _ ↦ false)))
      inferInstance (iSup_le fun v ↦ ?_)
    rw [Kernel.comp_apply, Measure.const_comp]
    simp only [measure_univ, one_smul, lintegral_dirac' _ Measurable.of_discrete]
    calc ℓ v (fun _ ↦ false) = ∑ j : Fin 2, c_loss j (v j) (fun _ ↦ false) := rfl
      _ ≤ ∑ _ : Fin 2, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ ↦ by
          dsimp [c_loss]; split_ifs <;> norm_num
      _ = 2 := by simp
  exact ⟨P, inferInstance, ℓ, c_loss, hc_meas, hdecomp, hsep, htv, hlb, hub⟩

end Witnesses

end ProbabilityTheory
