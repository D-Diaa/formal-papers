/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.TwoScaleHeatKernel.Defs
public import PaperLib.Probability.MarkovProcess.TwoScaleHeatKernel.ReflectedSplit

import PaperLib.Probability.MarkovProcess.TwoScaleHeatKernel.Euclidean

/-!
# Two-Scale Caloric Hölder Regularity and Weak Bakry–Émery Monotonicity

Caloric Hölder regularity theory (`ProbabilityTheory.SatisfiesWeakBE`) under standard Lean axioms
for symmetric conservative heat kernels on metric measure spaces:

* Downward monotonicity in the caloric Hölder exponents $(\kappa_1, \kappa_2)$ for any symmetric
  conservative heat kernel (`PaperLib.ProbabilityTheory.SatisfiesWeakBE.mono_exponents`).
* Single-scale ($\beta_1 = \beta_2 = \beta$, $\kappa_1 = \kappa_2 = \kappa$) and four-regime
  piecewise specializations of `ProbabilityTheory.SatisfiesWeakBE`
  (`PaperLib.ProbabilityTheory.SatisfiesWeakBE.singleScale_bound`,
  `PaperLib.ProbabilityTheory.SatisfiesWeakBE.piecewise_bound`).
* Sharpness of the two-sided lower heat kernel bound via the Neumann-split reflected Brownian
  kernel on $(\mathbb{R}, \mathrm{volume})$, which satisfies two-scale volume regularity
  $\mathrm{VR}(1, 1)$, symmetric conservative heat-kernel compatibility, and the two-scale Gaussian
  upper bound, yet fails `SatisfiesWeakBE` for all exponents $\kappa_1, \kappa_2 \in \mathbb{R}$
  (`PaperLib.ProbabilityTheory.splitHeatKernel_upperHKE_not_satisfiesWeakBE`).

## Main results

* `PaperLib.ProbabilityTheory.SatisfiesWeakBE.mono_exponents`,
  `PaperLib.ProbabilityTheory.SatisfiesWeakBE.singleScale_bound`,
  `PaperLib.ProbabilityTheory.SatisfiesWeakBE.piecewise_bound`
* `PaperLib.ProbabilityTheory.splitHeatKernel_upperHKE_not_satisfiesWeakBE`

## References

* Takashi Kumagai and Karl-Theodor Sturm, "Construction of diffusion processes on fractals,
  $d$-sets, and general metric measure spaces", *Kyoto Journal of Mathematics* 45 (2005), 307–327.
  DOI: `10.1215/kjm/1250281992`.
* Martin T. Barlow, Richard F. Bass, and Takashi Kumagai, "Stability of parabolic Harnack
  inequalities on metric measure spaces", *Journal of the Mathematical Society of Japan* 58 (2006),
  485–519. DOI: `10.2969/jmsj/1149166785`.
* Martin T. Barlow, Alexander Grigor'yan, and Takashi Kumagai, "On the equivalence of parabolic
  Harnack inequalities and heat kernel estimates", *Journal of the Mathematical Society of Japan*
  64 (2012), 1091–1146. DOI: `10.2969/jmsj/06441091`.
* Alexander Grigor'yan, *Heat Kernel and Analysis on Manifolds*, AMS/IP Studies in Advanced
  Mathematics 47, American Mathematical Society, 2009. DOI: `10.1090/amsip/047`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. `SatisfiesWeakBE` Monotonicity, Simplifications, and Sharpness -/

section CaloricHolderAPI

private lemma twoScaleProfile_ratio_mono_exponents
    {β₁ β₂ κ₁ κ₂ κ₁' κ₂' d t : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hκ₁ : 0 < κ₁) (hκ₁' : κ₁ ≤ κ₁') (hκ₂ : 0 < κ₂) (hκ₂' : κ₂ ≤ κ₂')
    (hd : 0 ≤ d) (ht : 0 < t)
    (hR : twoScaleProfile κ₁ κ₂ d / twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t < 1) :
    twoScaleProfile κ₁' κ₂' d / twoScaleProfile (κ₁' / β₁) (κ₂' / β₂) t ≤
      twoScaleProfile κ₁ κ₂ d / twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t := by
  rcases hd.eq_or_lt with rfl | hd_pos
  · simp
  by_cases hd1 : d ≤ 1
  · by_cases ht1 : t ≤ 1
    · rw [twoScaleProfile_of_mem_Ioc κ₁ κ₂ ⟨hd_pos, hd1⟩,
        twoScaleProfile_of_mem_Ioc (κ₁ / β₁) (κ₂ / β₂) ⟨ht, ht1⟩] at hR ⊢
      rw [twoScaleProfile_of_mem_Ioc κ₁' κ₂' ⟨hd_pos, hd1⟩,
        twoScaleProfile_of_mem_Ioc (κ₁' / β₁) (κ₂' / β₂) ⟨ht, ht1⟩]
      let q : ℝ := d / t ^ (1 / β₁)
      have hq_pos : 0 < q := div_pos hd_pos (Real.rpow_pos_of_pos ht _)
      have h_eq : ∀ {κ : ℝ}, d ^ κ / t ^ (κ / β₁) = q ^ κ := by
        intro κ
        have ht_rpow : t ^ (κ / β₁) = (t ^ (1 / β₁)) ^ κ := by
          rw [← Real.rpow_mul ht.le, one_div_mul_eq_div]
        rw [ht_rpow, ← Real.div_rpow hd_pos.le (Real.rpow_nonneg ht.le _)]
      rw [h_eq] at hR
      rw [h_eq (κ := κ₁'), h_eq (κ := κ₁)]
      have hq_lt1 : q < 1 := by
        by_contra hge
        push Not at hge
        exact not_lt.mpr (Real.one_le_rpow hge hκ₁.le) hR
      exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le hκ₁'
    · push Not at ht1
      rw [twoScaleProfile_of_mem_Ioc κ₁ κ₂ ⟨hd_pos, hd1⟩,
        twoScaleProfile_of_one_lt (κ₁ / β₁) (κ₂ / β₂) ht1,
        twoScaleProfile_of_mem_Ioc κ₁' κ₂' ⟨hd_pos, hd1⟩,
        twoScaleProfile_of_one_lt (κ₁' / β₁) (κ₂' / β₂) ht1]
      have hnum : d ^ κ₁' ≤ d ^ κ₁ := Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hκ₁'
      have hden : t ^ (κ₂ / β₂) ≤ t ^ (κ₂' / β₂) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (div_le_div_of_nonneg_right hκ₂' hβ₂.le)
      exact div_le_div₀ (Real.rpow_nonneg hd_pos.le _) hnum
        (Real.rpow_pos_of_pos ht _) hden
  · push Not at hd1
    by_cases ht1 : t ≤ 1
    · exfalso
      rw [twoScaleProfile_of_one_lt κ₁ κ₂ hd1,
        twoScaleProfile_of_mem_Ioc (κ₁ / β₁) (κ₂ / β₂) ⟨ht, ht1⟩] at hR
      have hnum1 : 1 < d ^ κ₂ := Real.one_lt_rpow hd1 hκ₂
      have hden1 : t ^ (κ₁ / β₁) ≤ 1 := Real.rpow_le_one ht.le ht1 (div_pos hκ₁ hβ₁).le
      have hge1 : 1 < d ^ κ₂ / t ^ (κ₁ / β₁) :=
        (lt_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by simpa using hden1.trans_lt hnum1)
      linarith
    · push Not at ht1
      rw [twoScaleProfile_of_one_lt κ₁ κ₂ hd1,
        twoScaleProfile_of_one_lt (κ₁ / β₁) (κ₂ / β₂) ht1] at hR ⊢
      rw [twoScaleProfile_of_one_lt κ₁' κ₂' hd1,
        twoScaleProfile_of_one_lt (κ₁' / β₁) (κ₂' / β₂) ht1]
      let q : ℝ := d / t ^ (1 / β₂)
      have hq_pos : 0 < q := div_pos hd_pos (Real.rpow_pos_of_pos ht _)
      have h_eq : ∀ {κ : ℝ}, d ^ κ / t ^ (κ / β₂) = q ^ κ := by
        intro κ
        have ht_rpow : t ^ (κ / β₂) = (t ^ (1 / β₂)) ^ κ := by
          rw [← Real.rpow_mul ht.le, one_div_mul_eq_div]
        rw [ht_rpow, ← Real.div_rpow hd_pos.le (Real.rpow_nonneg ht.le _)]
      rw [h_eq] at hR
      rw [h_eq (κ := κ₂'), h_eq (κ := κ₂)]
      have hq_lt1 : q < 1 := by
        by_contra hge
        push Not at hge
        exact not_lt.mpr (Real.one_le_rpow hge hκ₂.le) hR
      exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le hκ₂'

/-- Downward monotonicity of `SatisfiesWeakBE` in the caloric Hölder exponents
$(\kappa_1, \kappa_2)$: for any symmetric conservative heat kernel, $\mathrm{wBE}(\kappa_1',
\kappa_2')$ implies $\mathrm{wBE}(\kappa_1, \kappa_2)$ whenever $0 < \kappa_i \le \kappa_i'$. -/
theorem SatisfiesWeakBE.mono_exponents {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {T : SymmetricContractionSemigroup (Lp ℝ 2 μ)} {p : ℝ → X → X → ℝ}
    {β₁ β₂ κ₁ κ₂ κ₁' κ₂' : ℝ}
    (hker : IsSymmetricHeatKernel μ T p)
    (hwbe : SatisfiesWeakBE μ p β₁ β₂ κ₁' κ₂')
    (hκ₁ : 0 < κ₁) (hκ₁' : κ₁ ≤ κ₁') (hκ₂ : 0 < κ₂) (hκ₂' : κ₂ ≤ κ₂') :
    SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂ := by
  have hβ₁ := hwbe.beta_one_pos
  have hβ₂ := hwbe.beta_two_pos
  obtain ⟨C', hC', hbd⟩ := hwbe.exists_const
  refine ⟨hβ₁, hβ₂, hκ₁, hκ₂, max C' 2, lt_of_lt_of_le two_pos (le_max_right C' 2), ?_⟩
  intro f hf M hM0 hM t ht x y
  let R := twoScaleProfile κ₁ κ₂ (dist x y) / twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t
  by_cases hR : 1 ≤ R
  · have hx_le : |heatKernelOp p μ t f x| ≤ M :=
      hker.abs_heatKernelOp_le ht hf.aestronglyMeasurable hM x
    have hy_le : |heatKernelOp p μ t f y| ≤ M :=
      hker.abs_heatKernelOp_le ht hf.aestronglyMeasurable hM y
    have hdiff : |heatKernelOp p μ t f x - heatKernelOp p μ t f y| ≤ 2 * M := by
      calc |heatKernelOp p μ t f x - heatKernelOp p μ t f y|
          ≤ |heatKernelOp p μ t f x| + |heatKernelOp p μ t f y| := abs_sub _ _
        _ ≤ M + M := add_le_add hx_le hy_le
        _ = 2 * M := by ring
    have hfac : 2 * M ≤ max C' 2 * R * M := by
      have h2R : 2 ≤ max C' 2 * R := by
        calc (2 : ℝ) ≤ max C' 2 := le_max_right C' 2
          _ = max C' 2 * 1 := (mul_one _).symm
          _ ≤ max C' 2 * R := mul_le_mul_of_nonneg_left hR (le_trans zero_le_two (le_max_right _ _))
      exact mul_le_mul_of_nonneg_right h2R hM0
    exact hdiff.trans hfac
  · push Not at hR
    have hratio := twoScaleProfile_ratio_mono_exponents hβ₁ hβ₂ hκ₁ hκ₁' hκ₂ hκ₂'
      dist_nonneg ht hR
    have h_orig := hbd f hf M hM0 hM ht x y
    refine h_orig.trans ?_
    calc C' * (twoScaleProfile κ₁' κ₂' (dist x y) /
          twoScaleProfile (κ₁' / β₁) (κ₂' / β₂) t) * M
        ≤ max C' 2 * (twoScaleProfile κ₁' κ₂' (dist x y) /
            twoScaleProfile (κ₁' / β₁) (κ₂' / β₂) t) * M := by
          have hR'_nn : 0 ≤ twoScaleProfile κ₁' κ₂' (dist x y) /
              twoScaleProfile (κ₁' / β₁) (κ₂' / β₂) t :=
            div_nonneg (twoScaleProfile_nonneg _ _ _) (twoScaleProfile_nonneg _ _ _)
          gcongr
          exact le_max_left C' 2
      _ ≤ max C' 2 * R * M := by
          have hmax_nn : 0 ≤ max C' 2 := le_trans zero_le_two (le_max_right C' 2)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hmax_nn) hM0

/-- Single-scale uniform caloric Hölder bound extracted from `SatisfiesWeakBE` when both spatial
and temporal scale exponents coincide ($\beta_1 = \beta_2 = \beta$, $\kappa_1 = \kappa_2 = \kappa$).
-/
theorem SatisfiesWeakBE.singleScale_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ → X → X → ℝ} {β κ : ℝ}
    (hwbe : SatisfiesWeakBE μ p β β κ κ) :
    ∃ C > 0, ∀ f : X → ℝ, Measurable f → ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂μ, |f z| ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x y : X,
        |heatKernelOp p μ t f x - heatKernelOp p μ t f y| ≤
          C * (dist x y / t ^ (1 / β)) ^ κ * M := by
  have hβ := hwbe.beta_one_pos
  have hκ := hwbe.kappa_one_pos
  obtain ⟨C, hC, hbd⟩ := hwbe.exists_const
  refine ⟨C, hC, fun f hf M hM0 hM {t} ht x y ↦ ?_⟩
  have h := hbd f hf M hM0 hM ht x y
  have h_num : twoScaleProfile κ κ (dist x y) = dist x y ^ κ :=
    twoScaleProfile_self hκ.ne' dist_nonneg
  have h_den : twoScaleProfile (κ / β) (κ / β) t = (t ^ (1 / β)) ^ κ := by
    rw [twoScaleProfile_self (div_pos hκ hβ).ne' ht.le, ← Real.rpow_mul ht.le, one_div_mul_eq_div]
  rw [h_num, h_den, ← Real.div_rpow dist_nonneg (Real.rpow_nonneg ht.le _)] at h
  exact h

/-- Explicit four-regime piecewise form of `SatisfiesWeakBE` distinguishing unit-ball distances
($d(x, y) \le 1$ vs $1 < d(x, y)$) and unit times ($t \le 1$ vs $1 < t$). -/
theorem SatisfiesWeakBE.piecewise_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ → X → X → ℝ} {β₁ β₂ κ₁ κ₂ : ℝ}
    (hwbe : SatisfiesWeakBE μ p β₁ β₂ κ₁ κ₂) :
    ∃ C > 0, ∀ f : X → ℝ, Measurable f → ∀ M : ℝ, 0 ≤ M → (∀ᵐ z ∂μ, |f z| ≤ M) →
      ∀ {t : ℝ}, 0 < t → ∀ x y : X,
        |heatKernelOp p μ t f x - heatKernelOp p μ t f y| ≤
          C * ((if dist x y ≤ 1 then dist x y ^ κ₁ else dist x y ^ κ₂) /
            (if t ≤ 1 then t ^ (κ₁ / β₁) else t ^ (κ₂ / β₂))) * M := by
  have hβ₁ := hwbe.beta_one_pos
  have hβ₂ := hwbe.beta_two_pos
  have hκ₁ := hwbe.kappa_one_pos
  have hκ₂ := hwbe.kappa_two_pos
  obtain ⟨C, hC, hbd⟩ := hwbe.exists_const
  refine ⟨C, hC, fun f hf M hM0 hM {t} ht x y ↦ ?_⟩
  have h := hbd f hf M hM0 hM ht x y
  have hd_eq : twoScaleProfile κ₁ κ₂ (dist x y) =
      if dist x y ≤ 1 then dist x y ^ κ₁ else dist x y ^ κ₂ := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hd0 | hd_pos
    · rw [← hd0, twoScaleProfile_zero]
      simp [Real.zero_rpow hκ₁.ne']
    · by_cases hd1 : dist x y ≤ 1
      · simp [twoScaleProfile_of_mem_Ioc κ₁ κ₂ ⟨hd_pos, hd1⟩, hd1]
      · simp [twoScaleProfile_of_one_lt κ₁ κ₂ (not_le.mp hd1), hd1]
  have ht_eq : twoScaleProfile (κ₁ / β₁) (κ₂ / β₂) t =
      if t ≤ 1 then t ^ (κ₁ / β₁) else t ^ (κ₂ / β₂) := by
    by_cases ht1 : t ≤ 1
    · simp [twoScaleProfile_of_mem_Ioc (κ₁ / β₁) (κ₂ / β₂) ⟨ht, ht1⟩, ht1]
    · simp [twoScaleProfile_of_one_lt (κ₁ / β₁) (κ₂ / β₂) (not_le.mp ht1), ht1]
  rwa [hd_eq, ht_eq] at h

/-- Sharpness of the two-sided HKE lower bound: `splitHeatKernel` on $(\mathbb{R}, \mathrm{volume})$
satisfies `HasTwoScaleVolumeRegularity volume 1 1`, `IsSymmetricHeatKernel`, and the two-scale
Gaussian upper HKE bound, yet fails `SatisfiesWeakBE volume splitHeatKernel 2 2 κ₁ κ₂` for every
$\kappa_1, \kappa_2 \in \mathbb{R}$. -/
theorem splitHeatKernel_upperHKE_not_satisfiesWeakBE :
    HasTwoScaleVolumeRegularity (volume : Measure ℝ) 1 1 ∧
      IsSymmetricHeatKernel (volume : Measure ℝ) splitHeatSemigroup splitHeatKernel ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ {t : ℝ}, 0 < t → ∀ x y : ℝ,
          splitHeatKernel t x y ≤
            C₁ * (twoScaleProfile ((1 : ℝ) / 2) ((1 : ℝ) / 2) t)⁻¹ *
              Real.exp (-C₂ * t *
                twoScaleProfile ((2 : ℝ) / (2 - 1)) ((2 : ℝ) / (2 - 1)) (dist x y / t))) ∧
      ∀ κ₁ κ₂ : ℝ, ¬ SatisfiesWeakBE (volume : Measure ℝ) splitHeatKernel 2 2 κ₁ κ₂ :=
  ⟨by simpa using hasTwoScaleVolumeRegularity_euclidean ℝ,
   isSymmetricHeatKernel_splitHeatKernel,
   splitHeatKernel_upper_hke,
   not_satisfiesWeakBE_splitHeatKernel⟩

end CaloricHolderAPI

end PaperLib.ProbabilityTheory
