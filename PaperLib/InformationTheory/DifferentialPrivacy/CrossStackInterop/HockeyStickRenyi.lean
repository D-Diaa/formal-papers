module

public import PaperLib.InformationTheory.Divergence.Contraction.HockeyStick
public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism
public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.ZeroConcentrated
public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Defs
public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Cross-Stack Interoperability Bridge: Hockey-Stick Divergence, Rényi DP, zCDP, and Trade-Offs

This module establishes the core mathematical bridges connecting Hockey-stick ($E_\gamma$)
divergence, $(\varepsilon, \delta)$-approximate differential privacy, $(\alpha, \varepsilon)$-Rényi
differential privacy (RDP), $\rho$-zero-concentrated differential privacy (zCDP), Gaussian
mechanisms, and Wasserman--Zhou / Kairouz--Oh--Viswanath hypothesis-testing trade-off regions on
general measurable spaces under standard Lean axioms:

1. **Hockey-stick divergence and $(\varepsilon, \delta)$-differential privacy**: exact bidirectional
   equivalences between $(\varepsilon, \delta)$-approximate indistinguishability / differential
   privacy and two-sided Hockey-stick divergence bounds at order $\gamma = e^\varepsilon$, together
   with the inversion symmetry $E_\gamma(P \Vert Q) = \gamma E_{\gamma^{-1}}(Q \Vert P)$ for
   $\gamma > 0$.
2. **Data processing, joint convexity, post-processing, group privacy, and composition**:
   Markov-kernel and measurable-pushforward data-processing inequalities for $E_\gamma$,
   Markov-kernel post-processing invariance of $(\varepsilon, \delta)$-differential privacy deduced
   directly from Hockey-stick DPI, joint convexity of $E_\gamma$ in $(P, Q)$, $k$-step group
   privacy along `AdjChain`s, and independent, adaptive Markov-kernel, and finite-product
   composition bounds for Hockey-stick divergence via approximate-indistinguishability composition.
3. **Privacy amplification by subsampling**: Balle--Barthe--Gaboardi amplification bound showing
   that $q$-subsampled mixtures satisfy
   $(\ln(1 + q(e^\varepsilon - 1)), q \delta)$-approximate indistinguishability.
4. **Rényi DP, zCDP, adaptive composition, and Gaussian mechanisms**: Mironov conversion from
   $(\alpha, \varepsilon_{\mathrm{RDP}})$-RDP ($\alpha > 1$) to
   $(\varepsilon_{\mathrm{RDP}} + \ln(1/\delta)/(\alpha - 1), \delta)$-DP, two-step and $T$-step
   adaptive sequential composition for $(\alpha, \varepsilon)$-RDP, and unified scalar and
   Euclidean Gaussian mechanism guarantees across zCDP, RDP, and $(\varepsilon, \delta)$-DP.
5. **Hypothesis-testing trade-off equivalence**: Wasserman--Zhou / Kairouz--Oh--Viswanath
   characterization of $(\varepsilon, \delta)$-indistinguishability via randomized test powers
   and the resulting piecewise-linear lower bound on `InformationTheory.tradeoff`.
6. **Non-vacuity and sharpness witnesses**: concrete Boolean randomized-response, deterministic
   failure, and Gaussian RDP-to-DP witnesses.

## Main declarations

* `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_pos_eq_mul_inv`,
  `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_le_iff_forall_measurableSet`,
  `InformationTheory.DiffPrivacyInterop.isApproxIndistinguishable_iff_hockeyStickDivReal_le`,
  `InformationTheory.DiffPrivacyInterop.approxDP_iff_hockeyStickDivReal_le`,
  `InformationTheory.DiffPrivacyInterop.approxDP_iff_hockeyStickDiv_le`:
  inversion symmetry and exact equivalences between $(\varepsilon, \delta)$-DP and Hockey-stick
  divergence.
* `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_comp_le`,
  `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_map_le`,
  `InformationTheory.DiffPrivacyInterop.dp_postProcessing_via_hockeyStick_dpi`,
  `InformationTheory.DiffPrivacyInterop.dp_postProcessing_map_via_hockeyStick_dpi`,
  `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_jointConvex`,
  `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_adjChain_le`,
  `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_prod_le`,
  `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_compProd_le`,
  `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_pi_le`:
  Hockey-stick data-processing inequalities, post-processing invariance, joint convexity,
  $k$-step adjacency-chain group privacy, and product / adaptive-kernel composition.
* `InformationTheory.DiffPrivacyInterop.hockeyStickDivReal_subsampling_le`,
  `InformationTheory.DiffPrivacyInterop.privacyAmplification_by_subsampling_hockeyStick`:
  Balle--Barthe--Gaboardi privacy amplification by subsampling.
* `InformationTheory.DiffPrivacyInterop.isApproxIndistinguishable_of_renyiDiv_le`,
  `InformationTheory.DiffPrivacyInterop.renyiDP_to_approxDP_mironov`,
  `InformationTheory.DiffPrivacyInterop.isRenyiDP_compProd`,
  `InformationTheory.DiffPrivacyInterop.isRenyiDP_comp_bind`,
  `InformationTheory.DiffPrivacyInterop.isRenyiDP_adaptiveTranscriptMeasure`,
  `InformationTheory.DiffPrivacyInterop.isRenyiDP_adaptiveTranscriptMeasure_uniform`,
  `InformationTheory.DiffPrivacyInterop.zcdp_gaussianMechanism_to_approxDP`,
  `InformationTheory.DiffPrivacyInterop.zcdp_gaussianEuclidean_to_approxDP`:
  Mironov RDP-to-DP conversion, adaptive RDP composition, and unified Gaussian mechanism privacy
  guarantees.
* `InformationTheory.DiffPrivacyInterop.kairouzOhViswanath_hypothesisTesting_region`,
  `InformationTheory.DiffPrivacyInterop.tradeoff_ge_of_isApproxIndistinguishable`:
  Kairouz--Oh--Viswanath hypothesis-testing region equivalence and trade-off function lower bound.
* `InformationTheory.DiffPrivacyInterop.exists_hockeyStick_approxDP_witness`,
  `InformationTheory.DiffPrivacyInterop.exists_not_hockeyStick_approxDP_witness`,
  `InformationTheory.DiffPrivacyInterop.exists_mironov_rdp_to_approxDP_witness`:
  non-vacuity and sharpness witnesses.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

open PaperLib.InformationTheory

namespace InformationTheory.DiffPrivacyInterop

/-! ### Private algebraic, total-variation, and layer-cake helpers -/

section PrivateHelpers

private lemma measureReal_smul_ofReal_apply {Y : Type*} [MeasurableSpace Y]
    {γ : ℝ} (hγ : 0 ≤ γ) (Q : Measure Y) (E : Set Y) :
    (ENNReal.ofReal γ • Q).real E = γ * Q.real E := by
  rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ]
  rfl

private lemma isProbabilityMeasure_smul_add_smul {Y : Type*} [MeasurableSpace Y]
    (P₁ P₀ : Measure Y) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₀]
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₀) := by
  refine ⟨?_⟩
  have h1 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  simp [← ENNReal.ofReal_add hq.1 h1]

private lemma measureReal_smul_add_smul_apply {Y : Type*} [MeasurableSpace Y]
    (P₁ P₀ : Measure Y) [IsFiniteMeasure P₁] [IsFiniteMeasure P₀]
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (E : Set Y) :
    (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₀).real E =
      q * P₁.real E + (1 - q) * P₀.real E := by
  have h1 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal q • P₁) := P₁.smul_finite ENNReal.ofReal_ne_top
  have hfin0 : IsFiniteMeasure (ENNReal.ofReal (1 - q) • P₀) :=
    P₀.smul_finite ENNReal.ofReal_ne_top
  rw [measureReal_add_apply, measureReal_smul_ofReal_apply hq.1,
    measureReal_smul_ofReal_apply h1]

private lemma etvDist_smul_left_eq_mul {Y : Type*} [MeasurableSpace Y]
    {c : ℝ} (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) = ENNReal.ofReal c * etvDist μ ν := by
  have _ : IsFiniteMeasure (ENNReal.ofReal c • μ) := μ.smul_finite ENNReal.ofReal_ne_top
  have _ : IsFiniteMeasure (ENNReal.ofReal c • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub, mul_add]
  have h1 : (⨆ (A : Set Y) (_ : MeasurableSet A),
      (ENNReal.ofReal c • μ) A - (ENNReal.ofReal c • ν) A) =
      ENNReal.ofReal c * ⨆ (A : Set Y) (_ : MeasurableSet A), μ A - ν A := by
    simp_rw [smul_apply, smul_eq_mul, ← ENNReal.mul_sub (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun A ↦ ?_
    rw [ENNReal.mul_iSup]
  have h2 : (⨆ (A : Set Y) (_ : MeasurableSet A),
      (ENNReal.ofReal c • ν) A - (ENNReal.ofReal c • μ) A) =
      ENNReal.ofReal c * ⨆ (A : Set Y) (_ : MeasurableSet A), ν A - μ A := by
    simp_rw [smul_apply, smul_eq_mul, ← ENNReal.mul_sub (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun A ↦ ?_
    rw [ENNReal.mul_iSup]
  rw [h1, h2]

private lemma tvDist_smul_left_eq_mul {Y : Type*} [MeasurableSpace Y]
    {c : ℝ} (hc : 0 < c) (μ ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (ENNReal.ofReal c • μ) (ENNReal.ofReal c • ν) = c * tvDist μ ν := by
  rw [tvDist, tvDist, etvDist_smul_left_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]

private lemma etvDist_smul_prob_eq_of_one_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : 1 ≤ γ) :
    etvDist P (ENNReal.ofReal γ • Q) =
      2 * (⨆ (A : Set Y) (_ : MeasurableSet A), P A - (ENNReal.ofReal γ • Q) A) +
        ENNReal.ofReal (γ - 1) := by
  let ν : Measure Y := ENNReal.ofReal γ • Q
  have _ : IsFiniteMeasure ν := Q.smul_finite ENNReal.ofReal_ne_top
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hν_univ : ν Set.univ = ENNReal.ofReal γ := by
    simp [ν, smul_apply, smul_eq_mul]
  have hγ_split : ENNReal.ofReal γ = ENNReal.ofReal (γ - 1) + 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hγ) zero_le_one, sub_add_cancel]
  let S₁ : ℝ≥0∞ := ⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A
  let S₂ : ℝ≥0∞ := ⨆ (A : Set Y) (_ : MeasurableSet A), ν A - P A
  have huniv_le_S₂ : ENNReal.ofReal (γ - 1) ≤ S₂ := by
    have h0 : ν Set.univ - P Set.univ ≤ S₂ :=
      le_iSup_of_le Set.univ
        (le_iSup (fun _ : MeasurableSet (Set.univ : Set Y) ↦ ν Set.univ - P Set.univ)
          MeasurableSet.univ)
    rw [hν_univ, measure_univ, hγ_split, ENNReal.add_sub_cancel_right (by norm_num)] at h0
    exact h0
  have hS₂_eq : S₂ = ENNReal.ofReal (γ - 1) + S₁ := by
    apply le_antisymm
    · refine iSup_le fun A ↦ iSup_le fun hA ↦ ?_
      have hP_comp : P A + P Aᶜ = 1 := by
        rw [measure_add_measure_compl hA, measure_univ]
      have hν_comp : ν A + ν Aᶜ = ENNReal.ofReal γ := by
        rw [measure_add_measure_compl hA, hν_univ]
      have hνAc_top : ν Aᶜ ≠ ⊤ := by
        have hle : ν Aᶜ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
        rw [hν_univ] at hle
        exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
      rw [tsub_le_iff_right, ← ENNReal.add_le_add_iff_right hνAc_top]
      calc ν A + ν Aᶜ = ENNReal.ofReal (γ - 1) + (P A + P Aᶜ) := by rw [hν_comp, hγ_split, hP_comp]
        _ ≤ ENNReal.ofReal (γ - 1) + (P A + ((P Aᶜ - ν Aᶜ) + ν Aᶜ)) :=
            add_le_add_right (add_le_add_right le_tsub_add _) _
        _ = ENNReal.ofReal (γ - 1) + (P Aᶜ - ν Aᶜ) + P A + ν Aᶜ := by ac_rfl
        _ ≤ ENNReal.ofReal (γ - 1) + S₁ + P A + ν Aᶜ := by
            have hleS : P Aᶜ - ν Aᶜ ≤ S₁ :=
              le_iSup_of_le Aᶜ (le_iSup (fun _ : MeasurableSet Aᶜ ↦ P Aᶜ - ν Aᶜ) hA.compl)
            gcongr
    · by_cases hS₁ : S₁ = 0
      · rw [hS₁, add_zero]
        exact huniv_le_S₂
      · rw [ENNReal.add_iSup]
        refine iSup_le fun A ↦ ?_
        by_cases hA : MeasurableSet A
        · rw [ciSup_pos hA]
          rcases le_or_gt (P A) (ν A) with hle | hgt
          · rw [tsub_eq_zero_of_le hle, add_zero]
            exact huniv_le_S₂
          · have hP_comp : P A + P Aᶜ = 1 := by
              rw [measure_add_measure_compl hA, measure_univ]
            have hν_comp : ν A + ν Aᶜ = ENNReal.ofReal γ := by
              rw [measure_add_measure_compl hA, hν_univ]
            have hν_top : ν A ≠ ⊤ := (lt_of_lt_of_le hgt le_top).ne
            have hPAc_top : P Aᶜ ≠ ⊤ := measure_ne_top P Aᶜ
            have hPAc_le : P Aᶜ ≤ ν Aᶜ := by
              rw [← ENNReal.add_le_add_iff_left hν_top, hν_comp, hγ_split]
              have h1 : ν A + P Aᶜ ≤ P A + P Aᶜ := add_le_add_left hgt.le _
              rw [hP_comp] at h1
              exact h1.trans le_add_self
            have hsub_eq : ENNReal.ofReal (γ - 1) + (P A - ν A) = ν Aᶜ - P Aᶜ := by
              rw [← ENNReal.add_left_inj hPAc_top, tsub_add_cancel_of_le hPAc_le]
              rw [← ENNReal.add_left_inj hν_top]
              calc ENNReal.ofReal (γ - 1) + (P A - ν A) + P Aᶜ + ν A
                  = ENNReal.ofReal (γ - 1) + ((P A - ν A) + ν A) + P Aᶜ := by ac_rfl
                _ = ENNReal.ofReal (γ - 1) + P A + P Aᶜ := by rw [tsub_add_cancel_of_le hgt.le]
                _ = ENNReal.ofReal (γ - 1) + (P A + P Aᶜ) := by ac_rfl
                _ = ENNReal.ofReal γ := by rw [hP_comp, hγ_split]
                _ = ν Aᶜ + ν A := by rw [add_comm, hν_comp]
            rw [hsub_eq]
            exact le_iSup_of_le Aᶜ (le_iSup (fun _ : MeasurableSet Aᶜ ↦ ν Aᶜ - P Aᶜ) hA.compl)
        · simp only [ciSup_neg hA, _root_.sSup_empty, bot_eq_zero, add_zero]
          exact huniv_le_S₂
  rw [etvDist_eq_iSup_sub_add_iSup_sub]
  change S₁ + S₂ = 2 * S₁ + ENNReal.ofReal (γ - 1)
  rw [hS₂_eq, two_mul]
  ac_rfl

private lemma integral_eq_setIntegral_Ioc_measureReal_lt {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {f : Y → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ 1) :
    ∫ y, f y ∂μ = ∫ t in Set.Ioc (0 : ℝ) 1, μ.real {y | t < f y} := by
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all μ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn y)]
    exact hf_le y
  have hofReal : ENNReal.ofReal (∫ y, f y ∂μ) = ∫⁻ y, ENNReal.ofReal (f y) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all μ hf_nn)
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all μ hf_nn) hf_meas.aemeasurable] at hofReal
  have hIoi_eq : ∫⁻ t in Set.Ioi (0 : ℝ), μ {y | t < f y} =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {y | t < f y} := by
    rw [← lintegral_indicator measurableSet_Ioi (fun t ↦ μ {y | t < f y}),
      ← lintegral_indicator measurableSet_Ioc (fun t ↦ μ {y | t < f y})]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht0 : 0 < t
    · by_cases ht1 : t ≤ 1
      · have hmem1 : t ∈ Set.Ioi (0 : ℝ) := ht0
        have hmem2 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
        rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
      · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht1 h.2
        have hemp : {y | t < f y} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (hf_le y).trans (le_of_not_ge ht1)
        rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht0),
          Set.indicator_of_notMem hnot, hemp, measure_empty]
    · have hnot1 : t ∉ Set.Ioi (0 : ℝ) := ht0
      have hnot2 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht0 h.1
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  rw [hIoi_eq] at hofReal
  have hint_t : Integrable (fun t : ℝ ↦ μ.real {y | t < f y}) (volume.restrict (Set.Ioc 0 1)) := by
    have hanti : Antitone fun t : ℝ ↦ μ.real {y | t < f y} := fun t₁ t₂ hle ↦
      measureReal_mono fun y hy ↦ lt_of_le_of_lt hle hy
    have hfin_ioc : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hofReal_t : ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, μ.real {y | t < f y}) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ {y | t < f y} := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    refine lintegral_congr fun t ↦ ?_
    exact ofReal_measureReal
  have hlhs_nn : 0 ≤ ∫ y, f y ∂μ := integral_nonneg hf_nn
  have hrhs_nn : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, μ.real {y | t < f y} :=
    integral_nonneg fun _ ↦ measureReal_nonneg
  have heq_enn : ENNReal.ofReal (∫ y, f y ∂μ) =
      ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, μ.real {y | t < f y}) :=
    hofReal.trans hofReal_t.symm
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp heq_enn

private lemma integrable_Ioc_measureReal_lt {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (f : Y → ℝ) :
    Integrable (fun t : ℝ ↦ μ.real {y | t < f y}) (volume.restrict (Set.Ioc 0 1)) := by
  have hfin_ioc : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hanti : Antitone fun t : ℝ ↦ μ.real {y | t < f y} := fun t₁ t₂ hle ↦
    measureReal_mono fun y hy ↦ lt_of_le_of_lt hle hy
  refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma subsampling_scalar_excess_bound {a b c q γ δ : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hγ : 1 ≤ γ)
    (hab : a ≤ γ * b + δ) (hac : a ≤ γ * c + δ) :
    q * a + (1 - q) * c ≤ (1 + q * (γ - 1)) * (q * b + (1 - q) * c) + q * δ := by
  have hq0 : 0 ≤ q := hq.1
  have h1q0 : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  have hγ1 : 0 ≤ γ - 1 := sub_nonneg.mpr hγ
  have ha_le : a ≤ (1 + q * (γ - 1)) * b + (1 - q) * (γ - 1) * c + δ := by
    rcases le_total b c with hbc | hcb
    · have hmul : (1 - q) * (γ - 1) * b ≤ (1 - q) * (γ - 1) * c :=
        mul_le_mul_of_nonneg_left hbc (mul_nonneg h1q0 hγ1)
      linarith
    · have hmul : q * (γ - 1) * c ≤ q * (γ - 1) * b :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg hq0 hγ1)
      linarith
  have hqa : q * a ≤ q * ((1 + q * (γ - 1)) * b + (1 - q) * (γ - 1) * c + δ) :=
    mul_le_mul_of_nonneg_left ha_le hq0
  have hid : q * ((1 + q * (γ - 1)) * b + (1 - q) * (γ - 1) * c + δ) + (1 - q) * c =
      (1 + q * (γ - 1)) * (q * b + (1 - q) * c) + q * δ := by ring
  linarith

private lemma measureReal_le_exp_mul_add_of_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε_rdp δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε_rdp) (hδ : 0 < δ)
    (hPQ : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε_rdp)
    {E : Set Y} (hE : MeasurableSet E) :
    P.real E ≤ Real.exp (ε_rdp + Real.log (1 / δ) / (α - 1)) * Q.real E + δ := by
  set ε : ℝ := ε_rdp + Real.log (1 / δ) / (α - 1)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  by_cases hδ1 : 1 ≤ δ
  · have hP1 : P.real E ≤ 1 := (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
    have hQnn : 0 ≤ Real.exp ε * Q.real E := mul_nonneg (Real.exp_pos ε).le measureReal_nonneg
    linarith
  push Not at hδ1
  have hfin : renyiDiv (ENNReal.ofReal α) P Q ≠ ∞ :=
    (lt_of_le_of_lt hPQ ENNReal.ofReal_lt_top).ne
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα0).ne'
  have hα_ne1 : ENNReal.ofReal α ≠ 1 := by
    intro h
    have h1 : α = 1 := by
      have := congrArg ENNReal.toReal h
      simpa [ENNReal.toReal_ofReal hα0.le] using this
    exact hα.ne' h1
  have hPQ_ac : P ≪ Q := by
    by_contra hnot
    have hH := hellingerIntegral_of_one_lt_of_not_ac hα hnot
    have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) hα_ne0 hα_ne1 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα0.le, hH, EReal.exp_eq_top_iff] at hexp
    have hcoe : (renyiDiv (ENNReal.ofReal α) P Q : EReal) =
        ((renyiDiv (ENNReal.ofReal α) P Q).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hcoe, ← EReal.coe_mul] at hexp
    exact EReal.coe_ne_top _ hexp
  have hH_le : hellingerIntegral α P Q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε_rdp)) := by
    have hexp := exp_mul_renyiDiv (μ := P) (ν := Q) hα_ne0 hα_ne1 ENNReal.ofReal_ne_top
    have hcoe : (renyiDiv (ENNReal.ofReal α) P Q : EReal) =
        ((renyiDiv (ENNReal.ofReal α) P Q).toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [ENNReal.toReal_ofReal hα0.le, hcoe, ← EReal.coe_mul, EReal.exp_coe] at hexp
    rw [← hexp]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have htr : (renyiDiv (ENNReal.ofReal α) P Q).toReal ≤ ε_rdp := by
      simpa [ENNReal.toReal_ofReal hε] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hPQ
    exact mul_le_mul_of_nonneg_left htr hα1.le
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  let A : Set Y := E ∩ {y | P.rnDeriv Q y ≤ c}
  let B : Set Y := E ∩ {y | c < P.rnDeriv Q y}
  have hA : MeasurableSet A :=
    hE.inter (measurableSet_le (Measure.measurable_rnDeriv P Q) measurable_const)
  have hB : MeasurableSet B :=
    hE.inter (measurableSet_lt measurable_const (Measure.measurable_rnDeriv P Q))
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt_of_ge (show P.rnDeriv Q _ ≤ c from h1.2) (show c < P.rnDeriv Q _ from h2.2)
  have hunion : A ∪ B = E := by
    ext y
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases le_or_gt (P.rnDeriv Q y) c with hle | hlt
      · exact Or.inl ⟨hy, hle⟩
      · exact Or.inr ⟨hy, hlt⟩
  have hPA : P A ≤ c * Q E := by
    calc P A = ∫⁻ y in A, P.rnDeriv Q y ∂Q := (Measure.setLIntegral_rnDeriv hPQ_ac A).symm
      _ ≤ ∫⁻ _ in A, c ∂Q := setLIntegral_mono' hA fun _ hy ↦ hy.2
      _ = c * Q A := by rw [setLIntegral_const]
      _ ≤ c * Q E := mul_le_mul_right (measure_mono Set.inter_subset_left) c
  have hct_eq : c ^ (α - 1) = ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
    rw [show c = ENNReal.ofReal (Real.exp ε) from rfl,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε), ← Real.exp_mul, mul_comm ε]
  have hPB_mul : c ^ (α - 1) * P B ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε_rdp)) := by
    calc c ^ (α - 1) * P B
        = c ^ (α - 1) * ∫⁻ y in B, P.rnDeriv Q y ∂Q := by
          rw [Measure.setLIntegral_rnDeriv hPQ_ac B]
      _ = ∫⁻ y in B, c ^ (α - 1) * P.rnDeriv Q y ∂Q :=
          (lintegral_const_mul _ (Measure.measurable_rnDeriv P Q)).symm
      _ ≤ ∫⁻ y in B, P.rnDeriv Q y ^ α ∂Q := by
          refine setLIntegral_mono' hB fun y hy ↦ ?_
          have hpow : c ^ (α - 1) ≤ P.rnDeriv Q y ^ (α - 1) :=
            ENNReal.rpow_le_rpow (le_of_lt hy.2) hα1.le
          have hmul : P.rnDeriv Q y ^ (α - 1) * P.rnDeriv Q y = P.rnDeriv Q y ^ α := by
            rcases eq_or_ne (P.rnDeriv Q y) 0 with hr0 | hr0
            · rw [hr0, ENNReal.zero_rpow_of_pos hα1, ENNReal.zero_rpow_of_pos hα0, zero_mul]
            rcases eq_or_ne (P.rnDeriv Q y) ∞ with hrtop | hrtop
            · rw [hrtop, ENNReal.top_rpow_of_pos hα1, ENNReal.top_rpow_of_pos hα0,
                ENNReal.top_mul_top]
            · conv_lhs => arg 2; rw [← ENNReal.rpow_one (P.rnDeriv Q y)]
              rw [← ENNReal.rpow_add (α - 1) 1 hr0 hrtop, sub_add_cancel]
          exact (mul_le_mul_left hpow _).trans_eq hmul
      _ ≤ ∫⁻ y, P.rnDeriv Q y ^ α ∂Q := setLIntegral_le_lintegral B _
      _ = hellingerIntegral α P Q := (hellingerIntegral_of_one_lt_of_ac hα hPQ_ac).symm
      _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε_rdp)) := hH_le
  have hPB : P B ≤ ENNReal.ofReal δ := by
    have hct_pos : c ^ (α - 1) ≠ 0 := by
      rw [hct_eq]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hct_top : c ^ (α - 1) ≠ ∞ := by rw [hct_eq]; exact ENNReal.ofReal_ne_top
    have hinv : (c ^ (α - 1))⁻¹ = ENNReal.ofReal (Real.exp (-((α - 1) * ε))) := by
      rw [hct_eq, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]
    have hexp_δ : Real.exp (-((α - 1) * ε)) * Real.exp ((α - 1) * ε_rdp) = δ := by
      rw [← Real.exp_add]
      have harg : -((α - 1) * ε) + (α - 1) * ε_rdp = Real.log δ := by
        dsimp only [ε]
        have hmul : (α - 1) * (Real.log (1 / δ) / (α - 1)) = Real.log (1 / δ) :=
          mul_div_cancel₀ _ hα1.ne'
        rw [mul_add, hmul, one_div, Real.log_inv]
        ring
      rw [harg, Real.exp_log hδ]
    calc P B = (c ^ (α - 1))⁻¹ * (c ^ (α - 1) * P B) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hct_pos hct_top, one_mul]
      _ ≤ (c ^ (α - 1))⁻¹ * ENNReal.ofReal (Real.exp ((α - 1) * ε_rdp)) :=
          mul_le_mul_right hPB_mul _
      _ = ENNReal.ofReal δ := by
          rw [hinv, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp_δ]
  have hPE : P E ≤ c * Q E + ENNReal.ofReal δ := by
    conv_lhs => rw [← hunion]
    rw [measure_union hdisj hB]
    exact add_le_add hPA hPB
  have hRHS_ne_top : c * Q E + ENNReal.ofReal δ ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E), ENNReal.ofReal_ne_top⟩
  have htoReal := ENNReal.toReal_mono hRHS_ne_top hPE
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q E))
    ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le,
    ENNReal.toReal_ofReal hδ.le] at htoReal
  exact htoReal

end PrivateHelpers

/-! ### Equivalence between $(\varepsilon, \delta)$-DP and Hockey-stick divergence -/

section HockeyStickEquivalence

/-- **Positive-order inversion symmetry**: for any real order $\gamma > 0$ and measures $P, Q$,
$E_\gamma(P \Vert Q) = \gamma E_{\gamma^{-1}}(Q \Vert P)$. -/
theorem hockeyStickDivReal_pos_eq_mul_inv {Y : Type*} [MeasurableSpace Y]
    {γ : ℝ} (hγ : 0 < γ) (P Q : Measure Y) :
    hockeyStickDivReal γ P Q = γ * hockeyStickDivReal γ⁻¹ Q P := by
  have hγ_inv : 0 < γ⁻¹ := inv_pos.mpr hγ
  rw [hockeyStickDivReal_of_nonneg hγ.le, hockeyStickDivReal_of_nonneg hγ_inv.le]
  have hsmul : ENNReal.ofReal γ • (ENNReal.ofReal γ⁻¹ • P) = P := by
    rw [smul_smul, ← ENNReal.ofReal_mul hγ.le, mul_inv_cancel₀ hγ.ne', ENNReal.ofReal_one, one_smul]
  have htv : tvDist P (ENNReal.ofReal γ • Q) = γ * tvDist Q (ENNReal.ofReal γ⁻¹ • P) := by
    by_cases hfin : IsFiniteMeasure P ∧ IsFiniteMeasure Q
    · obtain ⟨_, _⟩ := hfin
      have _ : IsFiniteMeasure (ENNReal.ofReal γ⁻¹ • P) := P.smul_finite ENNReal.ofReal_ne_top
      calc tvDist P (ENNReal.ofReal γ • Q)
          = tvDist (ENNReal.ofReal γ • (ENNReal.ofReal γ⁻¹ • P)) (ENNReal.ofReal γ • Q) := by
            rw [hsmul]
        _ = γ * tvDist (ENNReal.ofReal γ⁻¹ • P) Q := tvDist_smul_left_eq_mul hγ _ _
        _ = γ * tvDist Q (ENNReal.ofReal γ⁻¹ • P) := by rw [tvDist_comm]
    · have hnot1 : ¬ (IsFiniteMeasure P ∧ IsFiniteMeasure (ENNReal.ofReal γ • Q)) := by
        rintro ⟨hP, hQγ⟩
        refine hfin ⟨hP, ⟨?_⟩⟩
        have huniv : (ENNReal.ofReal γ • Q) Set.univ < ∞ := hQγ.measure_univ_lt_top
        rw [smul_apply, smul_eq_mul, ENNReal.mul_lt_top_iff] at huniv
        rcases huniv with ⟨_, hQ⟩ | h0 | hQ0
        · exact hQ
        · exact absurd h0 (ENNReal.ofReal_pos.mpr hγ).ne'
        · rw [hQ0]; exact ENNReal.zero_lt_top
      have hnot2 : ¬ (IsFiniteMeasure Q ∧ IsFiniteMeasure (ENNReal.ofReal γ⁻¹ • P)) := by
        rintro ⟨hQ, hPγ⟩
        refine hfin ⟨⟨?_⟩, hQ⟩
        have huniv : (ENNReal.ofReal γ⁻¹ • P) Set.univ < ∞ := hPγ.measure_univ_lt_top
        rw [smul_apply, smul_eq_mul, ENNReal.mul_lt_top_iff] at huniv
        rcases huniv with ⟨_, hP⟩ | h0 | hP0
        · exact hP
        · exact absurd h0 (ENNReal.ofReal_pos.mpr hγ_inv).ne'
        · rw [hP0]; exact ENNReal.zero_lt_top
      rw [tvDist_of_not_isFiniteMeasure hnot1, tvDist_of_not_isFiniteMeasure hnot2, mul_zero]
  have habs : |1 - γ| = γ * |1 - γ⁻¹| := by
    rcases le_total γ 1 with hγ1 | hγ1
    · have h1 : 1 ≤ γ⁻¹ := one_le_inv₀ hγ |>.mpr hγ1
      rw [abs_of_nonneg (sub_nonneg.mpr hγ1), abs_of_nonpos (sub_nonpos.mpr h1)]
      field_simp [hγ.ne']
      ring
    · have h1 : γ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ1
      rw [abs_of_nonpos (sub_nonpos.mpr hγ1), abs_of_nonneg (sub_nonneg.mpr h1)]
      field_simp [hγ.ne']
      ring
  rw [htv, habs]
  ring

/-- **Eventwise characterization of Hockey-stick divergence**: for probability measures $P, Q$ on
$Y$ and order $\gamma \ge 1$, $E_\gamma(P \Vert Q) \le \delta$ if and only if
$P(E) \le \gamma Q(E) + \delta$ for every measurable event $E \subseteq Y$. -/
theorem hockeyStickDivReal_le_iff_forall_measurableSet {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ δ : ℝ} (hγ : 1 ≤ γ) :
    hockeyStickDivReal γ P Q ≤ δ ↔
      ∀ E : Set Y, MeasurableSet E → P.real E ≤ γ * Q.real E + δ := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  let ν : Measure Y := ENNReal.ofReal γ • Q
  have hν_fin : IsFiniteMeasure ν := Q.smul_finite ENNReal.ofReal_ne_top
  rw [hockeyStickDivReal_of_nonneg hγ0, abs_of_nonpos (sub_nonpos.mpr hγ), neg_sub]
  have htv_eq : tvDist P ν =
      2 * (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A).toReal + (γ - 1) := by
    rw [tvDist, etvDist_smul_prob_eq_of_one_le hγ]
    have hsup_ne_top : (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A) ≠ ⊤ := by
      have hle : (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A) ≤ 1 := by
        refine iSup_le fun A ↦ iSup_le fun _ ↦ ?_
        exact tsub_le_self.trans (measure_mono (Set.subset_univ A) |>.trans_eq measure_univ)
      exact (lt_of_le_of_lt hle ENNReal.one_lt_top).ne
    have h2_ne_top : 2 * (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) hsup_ne_top
    rw [ENNReal.toReal_add h2_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ)]
  rw [htv_eq]
  have hdiv_simp : ((2 * (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A).toReal + (γ - 1)) -
      (γ - 1)) / 2 = (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A).toReal := by ring
  rw [hdiv_simp]
  have hsup_ne_top : (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A) ≠ ⊤ := by
    have hle : (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A) ≤ 1 := by
      refine iSup_le fun A ↦ iSup_le fun _ ↦ ?_
      exact tsub_le_self.trans (measure_mono (Set.subset_univ A) |>.trans_eq measure_univ)
    exact (lt_of_le_of_lt hle ENNReal.one_lt_top).ne
  constructor
  · intro hle E hE
    have hδ : 0 ≤ δ := ENNReal.toReal_nonneg.trans hle
    have hsub : P E - ν E ≤ ⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A :=
      le_iSup_of_le E (le_iSup (fun _ : MeasurableSet E ↦ P E - ν E) hE)
    have hsub_real : (P E - ν E).toReal ≤ δ :=
      (ENNReal.toReal_mono hsup_ne_top hsub).trans hle
    have hsub_enn : P E - ν E ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top P E))]
      exact ENNReal.ofReal_le_ofReal hsub_real
    have hPE_le : P E ≤ ν E + ENNReal.ofReal δ := by
      rw [add_comm]
      exact tsub_le_iff_right.mp hsub_enn
    have hRHS_top : ν E + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top ν E, ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono hRHS_top hPE_le
    rw [ENNReal.toReal_add (measure_ne_top ν E) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ, ← measureReal_def, ← measureReal_def] at hreal
    dsimp only [ν] at hreal
    rwa [measureReal_smul_ofReal_apply hγ0 Q E] at hreal
  · intro hall
    by_cases hδ : 0 ≤ δ
    · have hsup_le : (⨆ (A : Set Y) (_ : MeasurableSet A), P A - ν A) ≤ ENNReal.ofReal δ := by
        refine iSup_le fun E ↦ iSup_le fun hE ↦ ?_
        rw [tsub_le_iff_right]
        have hreal : P.real E ≤ γ * Q.real E + δ := hall E hE
        have hof := ENNReal.ofReal_le_ofReal hreal
        rw [ofReal_measureReal, ENNReal.ofReal_add (mul_nonneg hγ0 measureReal_nonneg) hδ,
          ENNReal.ofReal_mul hγ0, ofReal_measureReal] at hof
        simpa [ν, smul_apply, smul_eq_mul, add_comm] using hof
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le).trans_eq
        (ENNReal.toReal_ofReal hδ)
    · have h0 := hall ∅ MeasurableSet.empty
      simp only [measureReal_empty, mul_zero, zero_add] at h0
      exact False.elim (hδ h0)

/-- **Approximate indistinguishability via Hockey-stick divergence**: for probability measures
$P, Q$ on $Y$ and $\varepsilon \ge 0$, $P \approx_{\varepsilon, \delta} Q$ if and only if
$\max\bigl(E_{e^\varepsilon}(P \Vert Q), E_{e^\varepsilon}(Q \Vert P)\bigr) \le \delta$. -/
theorem isApproxIndistinguishable_iff_hockeyStickDivReal_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hε : 0 ≤ ε) :
    IsApproxIndistinguishable ε δ P Q ↔
      max (hockeyStickDivReal (Real.exp ε) P Q) (hockeyStickDivReal (Real.exp ε) Q P) ≤ δ := by
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  rw [isApproxIndistinguishable_iff_forall, max_le_iff,
    hockeyStickDivReal_le_iff_forall_measurableSet hexp1,
    hockeyStickDivReal_le_iff_forall_measurableSet hexp1]
  simp_rw [approxIndistinguishableReal_iff, forall_and]

/-- **Measure-theoretic $(\varepsilon, \delta)$-DP via real Hockey-stick divergence**: for a
probability mechanism $M : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ and $\varepsilon \ge 0$,
`IsDifferentiallyPrivate M ε δ` holds if and only if
$\max\bigl(E_{e^\varepsilon}(M(S) \Vert M(S')), E_{e^\varepsilon}(M(S') \Vert M(S))\bigr) \le
\delta$
for all adjacent datasets $S, S'$. -/
theorem approxDP_iff_hockeyStickDivReal_le {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {ε δ : ℝ} (hε : 0 ≤ ε) :
    IsDifferentiallyPrivate M ε δ ↔
      ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
        max (hockeyStickDivReal (Real.exp ε) (M S) (M S'))
          (hockeyStickDivReal (Real.exp ε) (M S') (M S)) ≤ δ := by
  rw [isDifferentiallyPrivate_iff]
  refine ⟨fun h S S' hAdj ↦
      (isApproxIndistinguishable_iff_hockeyStickDivReal_le hε).mp (h S S' hAdj),
    fun h S S' hAdj ↦
      (isApproxIndistinguishable_iff_hockeyStickDivReal_le hε).mpr (h hAdj)⟩

/-- **Measure-theoretic $(\varepsilon, \delta)$-DP via extended Hockey-stick divergence**: for a
probability mechanism $M : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ and
$\varepsilon, \delta \ge 0$, `IsDifferentiallyPrivate M ε δ` holds if and only if
$\max\bigl(E_{e^\varepsilon}(M(S) \Vert M(S')), E_{e^\varepsilon}(M(S') \Vert M(S))\bigr) \le
\mathrm{ENNReal.ofReal}(\delta)$ for all adjacent datasets $S, S'$. -/
theorem approxDP_iff_hockeyStickDiv_le {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsDifferentiallyPrivate M ε δ ↔
      ∀ ⦃S S' : Fin n → Z⦄, AdjacentDatasets S S' →
        max (hockeyStickDiv (Real.exp ε) (M S) (M S'))
          (hockeyStickDiv (Real.exp ε) (M S') (M S)) ≤ ENNReal.ofReal δ := by
  rw [approxDP_iff_hockeyStickDivReal_le hε]
  refine forall₃_congr fun S S' _ ↦ ?_
  rw [max_le_iff, max_le_iff, hockeyStickDiv_def, hockeyStickDiv_def,
    ENNReal.ofReal_le_ofReal_iff hδ, ENNReal.ofReal_le_ofReal_iff hδ]

end HockeyStickEquivalence

/-! ### Hockey-stick DPI, joint convexity, post-processing, and group privacy -/

section HockeyStickDPIAndConvexity

private lemma hockeyStickDivReal_comp_le_of_one_le {Y Y' : Type*}
    [MeasurableSpace Y] [MeasurableSpace Y']
    (κ : Kernel Y Y') [IsMarkovKernel κ]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : 1 ≤ γ) :
    hockeyStickDivReal γ (κ ∘ₘ P) (κ ∘ₘ Q) ≤ hockeyStickDivReal γ P Q := by
  rw [hockeyStickDivReal_le_iff_forall_measurableSet hγ]
  intro E' hE'
  let f : Y → ℝ := fun y ↦ (κ y).real E'
  have hf_meas : Measurable f := (Kernel.measurable_coe κ hE').ennreal_toReal
  have hf_nn : ∀ y, 0 ≤ f y := fun _ ↦ measureReal_nonneg
  have hf_le : ∀ y, f y ≤ 1 := fun y ↦
    (measureReal_mono (Set.subset_univ E')).trans_eq probReal_univ
  have hbind_real : ∀ μ : Measure Y, [IsProbabilityMeasure μ] →
      (κ ∘ₘ μ).real E' = ∫ y, f y ∂μ := by
    intro μ _
    have hf_int : Integrable f μ := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all μ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (hf_nn y)]
      exact hf_le y
    have hof : ENNReal.ofReal (∫ y, f y ∂μ) = (κ ∘ₘ μ) E' := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all μ hf_nn),
        Measure.bind_apply hE' (Kernel.aemeasurable κ)]
      refine lintegral_congr fun y ↦ ?_
      exact ofReal_measureReal
    rw [measureReal_def, ← hof, ENNReal.toReal_ofReal (integral_nonneg hf_nn)]
  rw [hbind_real P, hbind_real Q,
    integral_eq_setIntegral_Ioc_measureReal_lt P hf_meas hf_nn hf_le,
    integral_eq_setIntegral_Ioc_measureReal_lt Q hf_meas hf_nn hf_le]
  have hint_P := integrable_Ioc_measureReal_lt P f
  have hint_Q := integrable_Ioc_measureReal_lt Q f
  have hpt : ∀ t : ℝ,
      P.real {y | t < f y} ≤ γ * Q.real {y | t < f y} + hockeyStickDivReal γ P Q := by
    intro t
    exact (hockeyStickDivReal_le_iff_forall_measurableSet hγ).mp le_rfl {y | t < f y}
      (measurableSet_lt measurable_const hf_meas)
  calc ∫ t in Set.Ioc (0 : ℝ) 1, P.real {y | t < f y}
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (γ * Q.real {y | t < f y} + hockeyStickDivReal γ P Q) :=
        integral_mono hint_P ((hint_Q.const_mul γ).add (integrable_const _)) hpt
    _ = (∫ t in Set.Ioc (0 : ℝ) 1, γ * Q.real {y | t < f y}) +
          ∫ _ in Set.Ioc (0 : ℝ) 1, hockeyStickDivReal γ P Q :=
        integral_add (hint_Q.const_mul γ) (integrable_const _)
    _ = γ * (∫ t in Set.Ioc (0 : ℝ) 1, Q.real {y | t < f y}) + hockeyStickDivReal γ P Q := by
        rw [integral_const_mul, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
          zero_le_one, sub_zero, one_mul]

/-- **Data-processing inequality for Hockey-stick divergence under Markov kernels**: for any
Markov kernel $\kappa : Y \rightsquigarrow Y'$, probability measures $P, Q$ on $Y$, and order
$\gamma \ge 0$, $E_\gamma(\kappa \circ P \Vert \kappa \circ Q) \le E_\gamma(P \Vert Q)$. -/
theorem hockeyStickDivReal_comp_le {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    (κ : Kernel Y Y') [IsMarkovKernel κ]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : 0 ≤ γ) :
    hockeyStickDivReal γ (κ ∘ₘ P) (κ ∘ₘ Q) ≤ hockeyStickDivReal γ P Q := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp
  rcases le_or_gt 1 γ with hγ1 | hγ1
  · exact hockeyStickDivReal_comp_le_of_one_le κ P Q hγ1
  · have hγ_inv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ_pos).mpr hγ1.le
    rw [hockeyStickDivReal_pos_eq_mul_inv hγ_pos (κ ∘ₘ P) (κ ∘ₘ Q),
      hockeyStickDivReal_pos_eq_mul_inv hγ_pos P Q]
    exact mul_le_mul_of_nonneg_left (hockeyStickDivReal_comp_le_of_one_le κ Q P hγ_inv) hγ_pos.le

/-- **Data-processing inequality for Hockey-stick divergence under measurable maps**: for any
measurable map $f : Y \to Y'$, probability measures $P, Q$ on $Y$, and order $\gamma \ge 0$,
$E_\gamma(f_* P \Vert f_* Q) \le E_\gamma(P \Vert Q)$. -/
theorem hockeyStickDivReal_map_le {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y']
    {f : Y → Y'} (hf : Measurable f)
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {γ : ℝ} (hγ : 0 ≤ γ) :
    hockeyStickDivReal γ (P.map f) (Q.map f) ≤ hockeyStickDivReal γ P Q := by
  rw [← Measure.deterministic_comp_eq_map hf, ← Measure.deterministic_comp_eq_map hf]
  exact hockeyStickDivReal_comp_le (Kernel.deterministic f hf) P Q hγ

/-- **Markov-kernel post-processing invariance of $(\varepsilon, \delta)$-DP via Hockey-stick
DPI**: if $M : (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ is an $(\varepsilon, \delta)$-DP
probability mechanism ($\varepsilon \ge 0$) and $\kappa : Y \rightsquigarrow Y'$ is a Markov
kernel, then $S \mapsto \kappa \circ M(S)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem dp_postProcessing_via_hockeyStick_dpi {Z Y Y' : Type*}
    [MeasurableSpace Y] [MeasurableSpace Y'] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hM : IsDifferentiallyPrivate M ε δ)
    (κ : Kernel Y Y') [IsMarkovKernel κ] :
    IsDifferentiallyPrivate (fun S ↦ κ ∘ₘ M S) ε δ := by
  rw [approxDP_iff_hockeyStickDivReal_le hε] at hM ⊢
  intro S S' hAdj
  have h1 := (hockeyStickDivReal_comp_le κ (M S) (M S') (Real.exp_nonneg ε)).trans
    (le_trans (le_max_left _ _) (hM hAdj))
  have h2 := (hockeyStickDivReal_comp_le κ (M S') (M S) (Real.exp_nonneg ε)).trans
    (le_trans (le_max_right _ _) (hM hAdj))
  exact max_le h1 h2

/-- **Measurable-pushforward post-processing invariance of $(\varepsilon, \delta)$-DP via
Hockey-stick DPI**: if $M$ is an $(\varepsilon, \delta)$-DP probability mechanism
($\varepsilon \ge 0$) and $f : Y \to Y'$ is measurable, then $S \mapsto f_* M(S)$ is
$(\varepsilon, \delta)$-differentially private. -/
theorem dp_postProcessing_map_via_hockeyStick_dpi {Z Y Y' : Type*}
    [MeasurableSpace Y] [MeasurableSpace Y'] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hM : IsDifferentiallyPrivate M ε δ)
    {f : Y → Y'} (hf : Measurable f) :
    IsDifferentiallyPrivate (fun S ↦ (M S).map f) ε δ := by
  have heq : (fun S ↦ (M S).map f) = fun S ↦ Kernel.deterministic f hf ∘ₘ M S := by
    funext S
    rw [Measure.deterministic_comp_eq_map hf]
  rw [heq]
  exact dp_postProcessing_via_hockeyStick_dpi hε hM (Kernel.deterministic f hf)

/-- **Joint convexity of Hockey-stick divergence**: for $\gamma \ge 0$, probability measures
$P_0, P_1, Q_0, Q_1$ on $Y$, and mixture weight $q \in [0, 1]$,
$E_\gamma(q P_1 + (1 - q) P_0 \Vert q Q_1 + (1 - q) Q_0) \le
q E_\gamma(P_1 \Vert Q_1) + (1 - q) E_\gamma(P_0 \Vert Q_0)$. -/
theorem hockeyStickDivReal_jointConvex {Y : Type*} [MeasurableSpace Y]
    {γ : ℝ} (hγ : 0 ≤ γ)
    (P₀ P₁ Q₀ Q₁ : Measure Y) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    hockeyStickDivReal γ (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₀)
      (ENNReal.ofReal q • Q₁ + ENNReal.ofReal (1 - q) • Q₀) ≤
      q * hockeyStickDivReal γ P₁ Q₁ + (1 - q) * hockeyStickDivReal γ P₀ Q₀ := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
  let Pq : Measure Y := ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₀
  let Qq : Measure Y := ENNReal.ofReal q • Q₁ + ENNReal.ofReal (1 - q) • Q₀
  have _ : IsProbabilityMeasure Pq := isProbabilityMeasure_smul_add_smul P₁ P₀ hq
  have _ : IsProbabilityMeasure Qq := isProbabilityMeasure_smul_add_smul Q₁ Q₀ hq
  let νq : Measure Y := ENNReal.ofReal γ • Qq
  let ν₁ : Measure Y := ENNReal.ofReal γ • Q₁
  let ν₀ : Measure Y := ENNReal.ofReal γ • Q₀
  have _ : IsFiniteMeasure νq := Qq.smul_finite ENNReal.ofReal_ne_top
  have _ : IsFiniteMeasure ν₁ := Q₁.smul_finite ENNReal.ofReal_ne_top
  have _ : IsFiniteMeasure ν₀ := Q₀.smul_finite ENNReal.ofReal_ne_top
  have htv : tvDist Pq νq ≤ q * tvDist P₁ ν₁ + (1 - q) * tvDist P₀ ν₀ := by
    rw [tvDist_eq_iSup_finPartition_abs]
    refine ciSup_le fun part ↦ ?_
    have hcell : ∀ p ∈ part.parts,
        |Pq.real p - νq.real p| ≤
          q * |P₁.real p - ν₁.real p| + (1 - q) * |P₀.real p - ν₀.real p| := by
      intro p _
      rw [measureReal_smul_add_smul_apply P₁ P₀ hq,
        measureReal_smul_ofReal_apply hγ Qq,
        measureReal_smul_add_smul_apply Q₁ Q₀ hq,
        measureReal_smul_ofReal_apply hγ Q₁,
        measureReal_smul_ofReal_apply hγ Q₀]
      have hlin : q * P₁.real p + (1 - q) * P₀.real p -
          γ * (q * Q₁.real p + (1 - q) * Q₀.real p) =
          q * (P₁.real p - γ * Q₁.real p) + (1 - q) * (P₀.real p - γ * Q₀.real p) := by ring
      rw [hlin]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hq.1, abs_of_nonneg h1q]
    have hsum_le : ∀ μ ξ : Measure Y, [IsFiniteMeasure μ] → [IsFiniteMeasure ξ] →
        ∑ p ∈ part.parts, |μ.real p - ξ.real p| ≤ tvDist μ ξ := by
      intro μ ξ _ _
      have hle : ∑ p ∈ part.parts, ‖μ.real p - ξ.real p‖ₑ ≤ etvDist μ ξ := by
        rw [etvDist_eq_iSup_finPartition_eNorm]
        exact le_iSup
          (fun part' : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := Y))) ↦
            ∑ p ∈ part'.parts, ‖μ.real p - ξ.real p‖ₑ) part
      have hreal := ENNReal.toReal_mono (etvDist_ne_top μ ξ) hle
      rw [ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top)] at hreal
      rw [tvDist]
      simpa only [toReal_eNorm, Real.norm_eq_abs] using hreal
    calc ∑ p ∈ part.parts, |Pq.real p - νq.real p|
        ≤ ∑ p ∈ part.parts,
            (q * |P₁.real p - ν₁.real p| + (1 - q) * |P₀.real p - ν₀.real p|) :=
          Finset.sum_le_sum hcell
      _ = q * (∑ p ∈ part.parts, |P₁.real p - ν₁.real p|) +
            (1 - q) * (∑ p ∈ part.parts, |P₀.real p - ν₀.real p|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ q * tvDist P₁ ν₁ + (1 - q) * tvDist P₀ ν₀ :=
          add_le_add (mul_le_mul_of_nonneg_left (hsum_le P₁ ν₁) hq.1)
            (mul_le_mul_of_nonneg_left (hsum_le P₀ ν₀) h1q)
  rw [hockeyStickDivReal_of_nonneg hγ, hockeyStickDivReal_of_nonneg hγ,
    hockeyStickDivReal_of_nonneg hγ]
  have habs_split : |1 - γ| = q * |1 - γ| + (1 - q) * |1 - γ| := by ring
  linarith

/-- **$k$-step group privacy for Hockey-stick divergence**: if $M$ is an
$(\varepsilon, \delta)$-differentially private probability mechanism ($\varepsilon \ge 0$)
and $S_0, S_k$ are connected by a $k$-step `AdjacentDatasets` chain, then
$E_{e^{k \varepsilon}}(M(S_0) \Vert M(S_k)) \le
\bigl(\sum_{i < k} e^{i \varepsilon}\bigr) \delta$. -/
theorem hockeyStickDivReal_adjChain_le {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hM : IsDifferentiallyPrivate M ε δ)
    {k : ℕ} {S₀ Sₖ : Fin n → Z} (hChain : AdjChain AdjacentDatasets k S₀ Sₖ) :
    hockeyStickDivReal (Real.exp ((k : ℝ) * ε)) (M S₀) (M Sₖ) ≤
      (∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε)) * δ := by
  induction hChain with
  | zero S =>
    simp
  | @succ k S₀ Sₖ S' _ hAdj ih =>
    have hk1 : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * ε) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hε)
    have hk : 1 ≤ Real.exp ((k : ℝ) * ε) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hε)
    rw [hockeyStickDivReal_le_iff_forall_measurableSet hk1]
    intro E hE
    have hprev := (hockeyStickDivReal_le_iff_forall_measurableSet hk).mp ih E hE
    have hstep :=
      (((isDifferentiallyPrivate_iff M ε δ).mp hM Sₖ S' hAdj).approxIndistinguishableReal hE).1
    have hexp_mul : Real.exp ((k : ℝ) * ε) * Real.exp ε =
        Real.exp (((k + 1 : ℕ) : ℝ) * ε) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    calc (M S₀).real E
        ≤ Real.exp ((k : ℝ) * ε) * (M Sₖ).real E +
            (∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε)) * δ := hprev
      _ ≤ Real.exp ((k : ℝ) * ε) * (Real.exp ε * (M S').real E + δ) +
            (∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε)) * δ :=
          add_le_add_left
            (mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)) _
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * ε) * (M S').real E +
            (∑ i ∈ Finset.range (k + 1), Real.exp ((i : ℝ) * ε)) * δ := by
          rw [Finset.sum_range_succ, ← hexp_mul]
          ring

private lemma compProd_eq_bindProd {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (P : Measure Y₁) [IsProbabilityMeasure P] (κ : Kernel Y₁ Y₂) [IsMarkovKernel κ] :
    P ⊗ₘ κ = P.bind fun y ↦ (κ y).map (Prod.mk y) := by
  have hm : Measurable fun y ↦ (κ y).map (Prod.mk y) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hE]
    exact Kernel.measurable_kernel_prodMk_left hE
  ext E hE
  rw [Measure.compProd_apply hE, Measure.bind_apply hE hm.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [Measure.map_apply measurable_prodMk_left hE]

/-- **Independent binary product composition for Hockey-stick divergence**: if probability measures
$P_1, Q_1$ on $Y_1$ and $P_2, Q_2$ on $Y_2$ satisfy two-sided Hockey-stick bounds at orders
$e^{\varepsilon_1}, e^{\varepsilon_2}$ ($\varepsilon_1, \varepsilon_2 \ge 0$) with additive slacks
$\delta_1, \delta_2$, then their product measures satisfy
$\max\bigl(E_{e^{\varepsilon_1 + \varepsilon_2}}(P_1 \otimes P_2 \Vert Q_1 \otimes Q_2),\,
E_{e^{\varepsilon_1 + \varepsilon_2}}(Q_1 \otimes Q_2 \Vert P_1 \otimes P_2)\bigr) \le
\delta_1 + \delta_2$. -/
theorem hockeyStickDivReal_prod_le {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {P₁ Q₁ : Measure Y₁} {P₂ Q₂ : Measure Y₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h₁ : max (hockeyStickDivReal (Real.exp ε₁) P₁ Q₁)
      (hockeyStickDivReal (Real.exp ε₁) Q₁ P₁) ≤ δ₁)
    (h₂ : max (hockeyStickDivReal (Real.exp ε₂) P₂ Q₂)
      (hockeyStickDivReal (Real.exp ε₂) Q₂ P₂) ≤ δ₂) :
    max (hockeyStickDivReal (Real.exp (ε₁ + ε₂)) (P₁.prod P₂) (Q₁.prod Q₂))
      (hockeyStickDivReal (Real.exp (ε₁ + ε₂)) (Q₁.prod Q₂) (P₁.prod P₂)) ≤ δ₁ + δ₂ := by
  have h1' : IsApproxIndistinguishable ε₁ δ₁ P₁ Q₁ :=
    (isApproxIndistinguishable_iff_hockeyStickDivReal_le hε₁).mpr h₁
  have h2' : IsApproxIndistinguishable ε₂ δ₂ P₂ Q₂ :=
    (isApproxIndistinguishable_iff_hockeyStickDivReal_le hε₂).mpr h₂
  exact (isApproxIndistinguishable_iff_hockeyStickDivReal_le (add_nonneg hε₁ hε₂)).mp
    (h1'.prod_of_isProbabilityMeasure h2')

/-- **Adaptive Markov-kernel composition for Hockey-stick divergence**: if probability measures
$P_1, Q_1$ on $Y_1$ satisfy two-sided Hockey-stick bounds at order $e^{\varepsilon_1}$ with slack
$\delta_1$ and Markov kernels $\kappa_1, \kappa_2 : Y_1 \rightsquigarrow Y_2$ satisfy uniform
pointwise two-sided Hockey-stick bounds at order $e^{\varepsilon_2}$ with slack $\delta_2$
($\varepsilon_1, \varepsilon_2 \ge 0$), then the composition-products satisfy
$\max\bigl(E_{e^{\varepsilon_1 + \varepsilon_2}}(P_1 \otimes \kappa_1 \Vert Q_1 \otimes \kappa_2),\,
E_{e^{\varepsilon_1 + \varepsilon_2}}(Q_1 \otimes \kappa_2 \Vert P_1 \otimes \kappa_1)\bigr) \le
\delta_1 + \delta_2$. -/
theorem hockeyStickDivReal_compProd_le {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {P₁ Q₁ : Measure Y₁} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    (κ₁ κ₂ : Kernel Y₁ Y₂) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {ε₁ ε₂ δ₁ δ₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h₁ : max (hockeyStickDivReal (Real.exp ε₁) P₁ Q₁)
      (hockeyStickDivReal (Real.exp ε₁) Q₁ P₁) ≤ δ₁)
    (h₂ : ∀ y₁ : Y₁, max (hockeyStickDivReal (Real.exp ε₂) (κ₁ y₁) (κ₂ y₁))
      (hockeyStickDivReal (Real.exp ε₂) (κ₂ y₁) (κ₁ y₁)) ≤ δ₂) :
    max (hockeyStickDivReal (Real.exp (ε₁ + ε₂)) (P₁ ⊗ₘ κ₁) (Q₁ ⊗ₘ κ₂))
      (hockeyStickDivReal (Real.exp (ε₁ + ε₂)) (Q₁ ⊗ₘ κ₂) (P₁ ⊗ₘ κ₁)) ≤ δ₁ + δ₂ := by
  have h1' : IsApproxIndistinguishable ε₁ δ₁ P₁ Q₁ :=
    (isApproxIndistinguishable_iff_hockeyStickDivReal_le hε₁).mpr h₁
  have h2' : ∀ y₁ : Y₁, IsApproxIndistinguishable ε₂ δ₂ (κ₁ y₁) (κ₂ y₁) := fun y₁ ↦
    (isApproxIndistinguishable_iff_hockeyStickDivReal_le hε₂).mpr (h₂ y₁)
  have hbind := h1'.bindProd_of_isProbabilityMeasure (Kernel.aemeasurable κ₁)
    (Kernel.aemeasurable κ₂) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) h2'
  rw [← compProd_eq_bindProd P₁ κ₁, ← compProd_eq_bindProd Q₁ κ₂] at hbind
  exact (isApproxIndistinguishable_iff_hockeyStickDivReal_le (add_nonneg hε₁ hε₂)).mp hbind

/-- **Finite product composition for Hockey-stick divergence**: if finite families of probability
measures $P_i, Q_i$ on $Y_i$ ($i \in \iota$) satisfy two-sided Hockey-stick bounds at orders
$e^{\varepsilon_i}$ ($\varepsilon_i \ge 0$) with additive slacks $\delta_i$, then their product
measures satisfy
$\max\bigl(E_{e^{\sum_i \varepsilon_i}}(\bigotimes_i P_i \Vert \bigotimes_i Q_i),\,
E_{e^{\sum_i \varepsilon_i}}(\bigotimes_i Q_i \Vert \bigotimes_i P_i)\bigr) \le \sum_i \delta_i$.
-/
theorem hockeyStickDivReal_pi_le {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {P Q : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {ε δ : ι → ℝ} (hε : ∀ i, 0 ≤ ε i)
    (h : ∀ i, max (hockeyStickDivReal (Real.exp (ε i)) (P i) (Q i))
      (hockeyStickDivReal (Real.exp (ε i)) (Q i) (P i)) ≤ δ i) :
    max (hockeyStickDivReal (Real.exp (∑ i, ε i)) (Measure.pi P) (Measure.pi Q))
      (hockeyStickDivReal (Real.exp (∑ i, ε i)) (Measure.pi Q) (Measure.pi P)) ≤ ∑ i, δ i := by
  have h' : ∀ i, IsApproxIndistinguishable (ε i) (δ i) (P i) (Q i) := fun i ↦
    (isApproxIndistinguishable_iff_hockeyStickDivReal_le (hε i)).mpr (h i)
  have hpi := IsApproxIndistinguishable.pi_of_isProbabilityMeasure
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) h'
  exact (isApproxIndistinguishable_iff_hockeyStickDivReal_le
    (Finset.sum_nonneg fun i _ ↦ hε i)).mp hpi

end HockeyStickDPIAndConvexity

/-! ### Privacy amplification by subsampling via Hockey-stick divergence -/

section PrivacyAmplificationSubsampling

/-- **One-sided Balle--Barthe--Gaboardi Hockey-stick subsampling inequality**: for
$\varepsilon \ge 0$, $\delta \in \mathbb{R}$, $q \in [0, 1]$, and probability measures
$P_1, Q_1, P_0$ satisfying $P_1 \approx_{\varepsilon, \delta} Q_1$ and
$P_1 \approx_{\varepsilon, \delta} P_0$, the subsampled mixtures
$P_{\mathrm{sub}} = q P_1 + (1 - q) P_0$ and $Q_{\mathrm{sub}} = q Q_1 + (1 - q) P_0$
satisfy $E_{1 + q (e^\varepsilon - 1)}(P_{\mathrm{sub}} \Vert Q_{\mathrm{sub}}) \le q \delta$. -/
theorem hockeyStickDivReal_subsampling_le {Y : Type*} [MeasurableSpace Y]
    {ε δ q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {P₁ Q₁ P₀ : Measure Y} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₀]
    (hPQ : IsApproxIndistinguishable ε δ P₁ Q₁)
    (hPP₀ : IsApproxIndistinguishable ε δ P₁ P₀) :
    hockeyStickDivReal (1 + q * (Real.exp ε - 1))
      (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₀)
      (ENNReal.ofReal q • Q₁ + ENNReal.ofReal (1 - q) • P₀) ≤ q * δ := by
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hγ' : 1 ≤ 1 + q * (Real.exp ε - 1) := by
    linarith [mul_nonneg hq.1 (sub_nonneg.mpr hexp1)]
  let P_sub : Measure Y := ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₀
  let Q_sub : Measure Y := ENNReal.ofReal q • Q₁ + ENNReal.ofReal (1 - q) • P₀
  have _ : IsProbabilityMeasure P_sub := isProbabilityMeasure_smul_add_smul P₁ P₀ hq
  have _ : IsProbabilityMeasure Q_sub := isProbabilityMeasure_smul_add_smul Q₁ P₀ hq
  rw [hockeyStickDivReal_le_iff_forall_measurableSet hγ']
  intro E hE
  rw [measureReal_smul_add_smul_apply P₁ P₀ hq E,
    measureReal_smul_add_smul_apply Q₁ P₀ hq E]
  exact subsampling_scalar_excess_bound hq hexp1
    ((hPQ.approxIndistinguishableReal hE).1)
    ((hPP₀.approxIndistinguishableReal hE).1)

/-- **Privacy amplification by subsampling (Balle--Barthe--Gaboardi)**: for
$\varepsilon \ge 0$, $\delta \in \mathbb{R}$, $q \in [0, 1]$, and probability measures
$P_1, Q_1, P_0$ pairwise $(\varepsilon, \delta)$-indistinguishable, the subsampled mixtures
$P_{\mathrm{sub}} = q P_1 + (1 - q) P_0$ and $Q_{\mathrm{sub}} = q Q_1 + (1 - q) P_0$ are
$\bigl(\ln(1 + q(e^\varepsilon - 1)),\, q \delta\bigr)$-approximately indistinguishable. -/
theorem privacyAmplification_by_subsampling_hockeyStick {Y : Type*} [MeasurableSpace Y]
    {ε δ q : ℝ} (hε : 0 ≤ ε) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {P₁ Q₁ P₀ : Measure Y} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₀]
    (hPQ : IsApproxIndistinguishable ε δ P₁ Q₁)
    (hPP₀ : IsApproxIndistinguishable ε δ P₁ P₀)
    (hQP₀ : IsApproxIndistinguishable ε δ Q₁ P₀) :
    IsApproxIndistinguishable (Real.log (1 + q * (Real.exp ε - 1))) (q * δ)
      (ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₀)
      (ENNReal.ofReal q • Q₁ + ENNReal.ofReal (1 - q) • P₀) := by
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hγ' : 1 ≤ 1 + q * (Real.exp ε - 1) := by
    linarith [mul_nonneg hq.1 (sub_nonneg.mpr hexp1)]
  have hγ'_pos : 0 < 1 + q * (Real.exp ε - 1) := zero_lt_one.trans_le hγ'
  have hε' : 0 ≤ Real.log (1 + q * (Real.exp ε - 1)) := Real.log_nonneg hγ'
  let P_sub : Measure Y := ENNReal.ofReal q • P₁ + ENNReal.ofReal (1 - q) • P₀
  let Q_sub : Measure Y := ENNReal.ofReal q • Q₁ + ENNReal.ofReal (1 - q) • P₀
  have _ : IsProbabilityMeasure P_sub := isProbabilityMeasure_smul_add_smul P₁ P₀ hq
  have _ : IsProbabilityMeasure Q_sub := isProbabilityMeasure_smul_add_smul Q₁ P₀ hq
  rw [isApproxIndistinguishable_iff_hockeyStickDivReal_le hε',
    Real.exp_log hγ'_pos]
  exact max_le
    (hockeyStickDivReal_subsampling_le hε hq hPQ hPP₀)
    (hockeyStickDivReal_subsampling_le hε hq hPQ.symm hQP₀)

end PrivacyAmplificationSubsampling

/-! ### Mironov RDP-to-DP conversion, adaptive RDP composition, and Gaussian mechanisms -/

section RenyiAndZCDPBridges

/-- **Distribution-level Mironov RDP-to-approximate-indistinguishability conversion**: if
probability measures $P, Q$ satisfy $D_\alpha(P \Vert Q) \le \varepsilon_{\mathrm{RDP}}$ and
$D_\alpha(Q \Vert P) \le \varepsilon_{\mathrm{RDP}}$ for $\alpha > 1$ and
$\varepsilon_{\mathrm{RDP}} \ge 0$, then for every $\delta > 0$, $P$ and $Q$ are
$\bigl(\varepsilon_{\mathrm{RDP}} + \ln(1 / \delta) / (\alpha - 1),\,
\delta\bigr)$-indistinguishable.
-/
theorem isApproxIndistinguishable_of_renyiDiv_le {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α ε_rdp δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε_rdp) (hδ : 0 < δ)
    (hPQ : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε_rdp)
    (hQP : renyiDiv (ENNReal.ofReal α) Q P ≤ ENNReal.ofReal ε_rdp) :
    IsApproxIndistinguishable (ε_rdp + Real.log (1 / δ) / (α - 1)) δ P Q := by
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [approxIndistinguishableReal_iff]
  exact ⟨measureReal_le_exp_mul_add_of_renyiDiv_le hα hε hδ hPQ hE,
    measureReal_le_exp_mul_add_of_renyiDiv_le hα hε hδ hQP hE⟩

/-- **Mironov conversion from $(\alpha, \varepsilon_{\mathrm{RDP}})$-RDP to
$(\varepsilon, \delta)$-DP**: every $(\alpha, \varepsilon_{\mathrm{RDP}})$-Rényi differentially
private probability mechanism ($\alpha > 1$, $\varepsilon_{\mathrm{RDP}} \ge 0$) is
$\bigl(\varepsilon_{\mathrm{RDP}} + \ln(1 / \delta) / (\alpha - 1),\, \delta\bigr)$-differentially
private for every $\delta > 0$. -/
theorem renyiDP_to_approxDP_mironov {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ S, IsProbabilityMeasure (M S)]
    {α ε_rdp δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε_rdp) (hδ : 0 < δ)
    (hM : IsRenyiDP (ENNReal.ofReal α) ε_rdp M) :
    IsDifferentiallyPrivate M (ε_rdp + Real.log (1 / δ) / (α - 1)) δ := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact isApproxIndistinguishable_of_renyiDiv_le hα hε hδ
    (hM.renyiDiv_le hAdj) (hM.renyiDiv_le hAdj.symm)

/-- **Two-step adaptive composition for Rényi differential privacy**: if $M_1$ is
$(\alpha, \varepsilon_1)$-RDP and every conditional kernel slice $S \mapsto \kappa_S(y_1)$ is
$(\alpha, \varepsilon_2)$-RDP ($\alpha > 1$, $\varepsilon_1, \varepsilon_2 \ge 0$), then the joint
composition-product $S \mapsto M_1(S) \otimes \kappa_S$ is
$(\alpha, \varepsilon_1 + \varepsilon_2)$-RDP. -/
theorem isRenyiDP_compProd {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}
    {M₁ : (Fin n → Z) → Measure Y₁} {κ : (Fin n → Z) → Kernel Y₁ Y₂}
    [∀ S, IsProbabilityMeasure (M₁ S)] [∀ S, IsMarkovKernel (κ S)]
    {α ε₁ ε₂ : ℝ} (hα : 1 < α) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hM₁ : IsRenyiDP (ENNReal.ofReal α) ε₁ M₁)
    (hκ : ∀ y₁ : Y₁, IsRenyiDP (ENNReal.ofReal α) ε₂ (fun S ↦ κ S y₁)) :
    IsRenyiDP (ENNReal.ofReal α) (ε₁ + ε₂) (fun S ↦ (M₁ S) ⊗ₘ (κ S)) := by
  refine isRenyiDP_iff.mpr fun S S' hAdj ↦ ?_
  calc renyiDiv (ENNReal.ofReal α) ((M₁ S) ⊗ₘ (κ S)) ((M₁ S') ⊗ₘ (κ S'))
      ≤ renyiDiv (ENNReal.ofReal α) (M₁ S) (M₁ S') + ENNReal.ofReal ε₂ :=
        renyiDiv_compProd_le hα fun y₁ ↦ (hκ y₁).renyiDiv_le hAdj
    _ ≤ ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂ :=
        add_le_add_left (hM₁.renyiDiv_le hAdj) _
    _ = ENNReal.ofReal (ε₁ + ε₂) := (ENNReal.ofReal_add hε₁ hε₂).symm

/-- **Marginal two-step adaptive composition for Rényi differential privacy**: under the
hypotheses of `InformationTheory.DiffPrivacyInterop.isRenyiDP_compProd`, the marginal mechanism
$S \mapsto \kappa_S \circ M_1(S)$ is $(\alpha, \varepsilon_1 + \varepsilon_2)$-RDP. -/
theorem isRenyiDP_comp_bind {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}
    {M₁ : (Fin n → Z) → Measure Y₁} {κ : (Fin n → Z) → Kernel Y₁ Y₂}
    [∀ S, IsProbabilityMeasure (M₁ S)] [∀ S, IsMarkovKernel (κ S)]
    {α ε₁ ε₂ : ℝ} (hα : 1 < α) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hM₁ : IsRenyiDP (ENNReal.ofReal α) ε₁ M₁)
    (hκ : ∀ y₁ : Y₁, IsRenyiDP (ENNReal.ofReal α) ε₂ (fun S ↦ κ S y₁)) :
    IsRenyiDP (ENNReal.ofReal α) (ε₁ + ε₂) (fun S ↦ (κ S) ∘ₘ (M₁ S)) := by
  have hcomp := isRenyiDP_compProd hα hε₁ hε₂ hM₁ hκ
  refine isRenyiDP_iff.mpr fun S S' hAdj ↦ ?_
  have hmap := (renyiDiv_map_le (ENNReal.ofReal α) measurable_snd).trans (hcomp.renyiDiv_le hAdj)
  rwa [← Measure.snd, Measure.snd_compProd, ← Measure.snd, Measure.snd_compProd] at hmap

/-- **$T$-step adaptive sequential composition for Rényi differential privacy**: if round $t < T$
uses Markov kernels whose conditional slices are $(\alpha, \varepsilon_t)$-RDP
($\alpha > 1$, $\varepsilon_t \ge 0$), then the $T$-step adaptive transcript is
$\bigl(\alpha, \sum_{t < T} \varepsilon_t\bigr)$-RDP. -/
theorem isRenyiDP_adaptiveTranscriptMeasure {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (T : ℕ) {step : ∀ t : ℕ, (Fin n → Z) → Kernel (Fin t → Y) Y}
    {α : ℝ} (hα : 1 < α) {ε : ℕ → ℝ} (hε : ∀ t < T, 0 ≤ ε t)
    (hMarkov : ∀ t < T, ∀ S : Fin n → Z, IsMarkovKernel (step t S))
    (hRDP : ∀ t < T, ∀ hist : Fin t → Y,
      IsRenyiDP (ENNReal.ofReal α) (ε t) (fun S ↦ step t S hist)) :
    IsRenyiDP (ENNReal.ofReal α) (∑ t ∈ Finset.range T, ε t)
      (adaptiveTranscriptMeasure T step) := by
  induction T with
  | zero =>
    have hconst : adaptiveTranscriptMeasure 0 step =
        fun (_ : Fin n → Z) ↦ Measure.dirac (Fin.elim0 : Fin 0 → Y) := by
      funext S
      exact adaptiveTranscriptMeasure_zero step S
    rw [Finset.sum_range_zero, hconst]
    refine isRenyiDP_iff.mpr fun _ _ _ ↦ by simp [renyiDiv_self]
  | succ T ih =>
    have _ : ∀ S : Fin n → Z, IsProbabilityMeasure (adaptiveTranscriptMeasure T step S) :=
      fun S ↦ isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt
        fun t ht ↦ hMarkov t (Nat.lt_succ_of_lt ht) S
    have _ : ∀ S : Fin n → Z, IsMarkovKernel (step T S) :=
      fun S ↦ hMarkov T (Nat.lt_succ_self T) S
    have hprev := ih (fun t ht ↦ hε t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hMarkov t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hRDP t (Nat.lt_succ_of_lt ht))
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, ε t :=
      Finset.sum_nonneg fun t ht ↦ hε t (Nat.lt_succ_of_lt (Finset.mem_range.mp ht))
    have hcomp := isRenyiDP_compProd hα hsum_nn (hε T (Nat.lt_succ_self T))
      hprev (hRDP T (Nat.lt_succ_self T))
    rw [Finset.sum_range_succ]
    refine isRenyiDP_iff.mpr fun S S' hAdj ↦ ?_
    have hmap := (renyiDiv_map_le (ENNReal.ofReal α) (measurable_snoc_uncurry T)).trans
      (hcomp.renyiDiv_le hAdj)
    simpa [adaptiveTranscriptMeasure_succ] using hmap

/-- **Uniform $T$-step adaptive sequential composition for Rényi differential privacy**: composing
$T$ adaptive $(\alpha, \varepsilon)$-RDP rounds ($\alpha > 1$, $\varepsilon \ge 0$) yields
$(\alpha, T \varepsilon)$-RDP. -/
theorem isRenyiDP_adaptiveTranscriptMeasure_uniform {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (T : ℕ) {step : ∀ t : ℕ, (Fin n → Z) → Kernel (Fin t → Y) Y}
    {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hMarkov : ∀ t < T, ∀ S : Fin n → Z, IsMarkovKernel (step t S))
    (hRDP : ∀ t < T, ∀ hist : Fin t → Y,
      IsRenyiDP (ENNReal.ofReal α) ε (fun S ↦ step t S hist)) :
    IsRenyiDP (ENNReal.ofReal α) ((T : ℝ) * ε) (adaptiveTranscriptMeasure T step) := by
  have hsum : (∑ _ ∈ Finset.range T, ε) = (T : ℝ) * ε := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact hsum ▸ isRenyiDP_adaptiveTranscriptMeasure T hα (fun _ _ ↦ hε) hMarkov hRDP

/-- **Unified scalar Gaussian mechanism across zCDP, RDP, and $(\varepsilon, \delta)$-DP**: for a
scalar query $q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ with sensitivity $\Delta$ and noise
scale $\sigma > 0$, the Gaussian mechanism $M(S) = \mathcal{N}(q(S), \sigma^2)$ simultaneously
satisfies $(\Delta^2 / (2 \sigma^2))$-zCDP, $(\alpha, \alpha \Delta^2 / (2 \sigma^2))$-RDP for all
$\alpha > 1$, Mironov $(\alpha \Delta^2 / (2 \sigma^2) + \ln(1 / \delta) / (\alpha - 1), \delta)$-DP
for all $\alpha > 1$ and $\delta > 0$, and Bun--Steinke
$\bigl(\Delta^2 / (2 \sigma^2) + 2 \sqrt{(\Delta^2 / (2 \sigma^2)) \ln(1 / \delta)},\,
\delta\bigr)$-DP
for all $\delta > 0$. -/
theorem zcdp_gaussianMechanism_to_approxDP {Z : Type*} {n : ℕ} {q : (Fin n → Z) → ℝ}
    {Δ σ : ℝ} (hσ : 0 < σ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → |q S - q S'| ≤ Δ) :
    let M : (Fin n → Z) → Measure ℝ :=
      fun S ↦ gaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩
    (IsZCDP (Δ ^ 2 / (2 * σ ^ 2)) M ∧
        ∀ α : ℝ, 1 < α → IsRenyiDP (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2)) M) ∧
      (∀ α : ℝ, 1 < α → ∀ δ : ℝ, 0 < δ →
        IsDifferentiallyPrivate M (α * Δ ^ 2 / (2 * σ ^ 2) + Real.log (1 / δ) / (α - 1)) δ) ∧
      (∀ δ : ℝ, 0 < δ →
        IsDifferentiallyPrivate M
          (Δ ^ 2 / (2 * σ ^ 2) + 2 * Real.sqrt ((Δ ^ 2 / (2 * σ ^ 2)) * Real.log (1 / δ))) δ) := by
  intro M
  have _ : ∀ S, IsProbabilityMeasure (M S) :=
    fun S ↦ instIsProbabilityMeasureGaussianReal (q S) ⟨σ ^ 2, sq_nonneg σ⟩
  have hZCDP : IsZCDP (Δ ^ 2 / (2 * σ ^ 2)) M := isZCDP_gaussianScalar hσ hq
  have hRDP : ∀ α : ℝ, 1 < α → IsRenyiDP (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2)) M := by
    intro α hα
    have h1 := (isZCDP_iff_forall_isRenyiDP.mp hZCDP) α hα
    have hparam : Δ ^ 2 / (2 * σ ^ 2) * α = α * Δ ^ 2 / (2 * σ ^ 2) := by ring
    rwa [hparam] at h1
  have hρ_nn : 0 ≤ Δ ^ 2 / (2 * σ ^ 2) := by positivity
  refine ⟨⟨hZCDP, hRDP⟩, ?_, ?_⟩
  · intro α hα δ hδ
    have hε_nn : 0 ≤ α * Δ ^ 2 / (2 * σ ^ 2) := by
      have hα0 : 0 < α := zero_lt_one.trans hα
      positivity
    exact renyiDP_to_approxDP_mironov hα hε_nn hδ (hRDP α hα)
  · intro δ hδ
    exact hZCDP.isDifferentiallyPrivate_of_pos hρ_nn hδ

/-- **Unified Euclidean Gaussian mechanism across zCDP, RDP, and $(\varepsilon, \delta)$-DP**: for
a vector query $q : (\mathrm{Fin}\,n \to Z) \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ with
$\ell_2$-sensitivity $\Delta$ and noise scale $\sigma > 0$, the isotropic Gaussian mechanism
$M(S) = \mathcal{N}(q(S), \sigma^2 I)$ satisfies the exact same zCDP, RDP, Mironov, and
Bun--Steinke privacy guarantees as the scalar Gaussian mechanism. -/
theorem zcdp_gaussianEuclidean_to_approxDP {Z ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ σ : ℝ} (hσ : 0 < σ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖q S - q S'‖ ≤ Δ) :
    let M : (Fin n → Z) → Measure (EuclideanSpace ℝ ι) :=
      fun S ↦ multivariateGaussian (q S) ((σ ^ 2) • (1 : Matrix ι ι ℝ))
    (IsZCDP (Δ ^ 2 / (2 * σ ^ 2)) M ∧
        ∀ α : ℝ, 1 < α → IsRenyiDP (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2)) M) ∧
      (∀ α : ℝ, 1 < α → ∀ δ : ℝ, 0 < δ →
        IsDifferentiallyPrivate M (α * Δ ^ 2 / (2 * σ ^ 2) + Real.log (1 / δ) / (α - 1)) δ) ∧
      (∀ δ : ℝ, 0 < δ →
        IsDifferentiallyPrivate M
          (Δ ^ 2 / (2 * σ ^ 2) + 2 * Real.sqrt ((Δ ^ 2 / (2 * σ ^ 2)) * Real.log (1 / δ))) δ) := by
  intro M
  have _ : ∀ S, IsProbabilityMeasure (M S) := fun _ ↦ by dsimp only [M]; infer_instance
  have hZCDP : IsZCDP (Δ ^ 2 / (2 * σ ^ 2)) M := isZCDP_gaussianEuclidean hσ hq
  have hRDP : ∀ α : ℝ, 1 < α → IsRenyiDP (ENNReal.ofReal α) (α * Δ ^ 2 / (2 * σ ^ 2)) M := by
    intro α hα
    have h1 := (isZCDP_iff_forall_isRenyiDP.mp hZCDP) α hα
    have hparam : Δ ^ 2 / (2 * σ ^ 2) * α = α * Δ ^ 2 / (2 * σ ^ 2) := by ring
    rwa [hparam] at h1
  have hρ_nn : 0 ≤ Δ ^ 2 / (2 * σ ^ 2) := by positivity
  refine ⟨⟨hZCDP, hRDP⟩, ?_, ?_⟩
  · intro α hα δ hδ
    have hε_nn : 0 ≤ α * Δ ^ 2 / (2 * σ ^ 2) := by
      have hα0 : 0 < α := zero_lt_one.trans hα
      positivity
    exact renyiDP_to_approxDP_mironov hα hε_nn hδ (hRDP α hα)
  · intro δ hδ
    exact hZCDP.isDifferentiallyPrivate_of_pos hρ_nn hδ

end RenyiAndZCDPBridges

/-! ### Kairouz--Oh--Viswanath hypothesis-testing trade-off equivalence -/

section HypothesisTestingTradeoff

private lemma testPower_le_exp_mul_add_of_isApproxIndistinguishable {Y : Type*}
    [MeasurableSpace Y] {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hPQ : IsApproxIndistinguishable ε δ P Q)
    {φ : Y → ℝ} (hφ : IsRandomizedTest φ) :
    testPower φ P ≤ Real.exp ε * testPower φ Q + δ := by
  rw [testPower_def, testPower_def,
    integral_eq_setIntegral_Ioc_measureReal_lt P hφ.measurable hφ.nonneg hφ.le_one,
    integral_eq_setIntegral_Ioc_measureReal_lt Q hφ.measurable hφ.nonneg hφ.le_one]
  have hint_P := integrable_Ioc_measureReal_lt P φ
  have hint_Q := integrable_Ioc_measureReal_lt Q φ
  have hpt : ∀ t : ℝ, P.real {y | t < φ y} ≤ Real.exp ε * Q.real {y | t < φ y} + δ := fun t ↦
    (hPQ.approxIndistinguishableReal (measurableSet_lt measurable_const hφ.measurable)).1
  calc ∫ t in Set.Ioc (0 : ℝ) 1, P.real {y | t < φ y}
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp ε * Q.real {y | t < φ y} + δ) :=
        integral_mono hint_P ((hint_Q.const_mul (Real.exp ε)).add (integrable_const δ)) hpt
    _ = (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp ε * Q.real {y | t < φ y}) +
          ∫ _ in Set.Ioc (0 : ℝ) 1, δ :=
        integral_add (hint_Q.const_mul (Real.exp ε)) (integrable_const δ)
    _ = Real.exp ε * (∫ t in Set.Ioc (0 : ℝ) 1, Q.real {y | t < φ y}) + δ := by
        rw [integral_const_mul, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
          zero_le_one, sub_zero, one_mul]

private lemma testPower_one_sub_eq {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {φ : Y → ℝ} (hφ : IsRandomizedTest φ) :
    testPower (fun y ↦ 1 - φ y) μ = 1 - testPower φ μ := by
  rw [testPower_def, testPower_def, integral_sub (integrable_const 1) (hφ.integrable μ)]
  simp

private lemma isRandomizedTest_one_sub {Y : Type*} [MeasurableSpace Y]
    {φ : Y → ℝ} (hφ : IsRandomizedTest φ) :
    IsRandomizedTest (fun y ↦ 1 - φ y) := by
  rw [isRandomizedTest_iff]
  refine ⟨measurable_const.sub hφ.measurable, fun y ↦ ?_⟩
  have hmem := hφ.mem_Icc y
  exact ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩

/-- **Wasserman--Zhou / Kairouz--Oh--Viswanath hypothesis-testing region equivalence**: for
probability measures $P, Q$ on $Y$ and $\varepsilon, \delta \in \mathbb{R}$,
$P \approx_{\varepsilon, \delta} Q$ if and only if every randomized test $\varphi : Y \to [0, 1]$
satisfies $\beta_\varphi(P) + e^\varepsilon (1 - \beta_\varphi(Q)) \ge 1 - \delta$ and
$\beta_\varphi(Q) + e^\varepsilon (1 - \beta_\varphi(P)) \ge 1 - \delta$. -/
theorem kairouzOhViswanath_hypothesisTesting_region {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ε δ : ℝ) :
    IsApproxIndistinguishable ε δ P Q ↔
      ∀ φ : Y → ℝ, IsRandomizedTest φ →
        testPower φ P + Real.exp ε * (1 - testPower φ Q) ≥ 1 - δ ∧
          testPower φ Q + Real.exp ε * (1 - testPower φ P) ≥ 1 - δ := by
  constructor
  · intro hPQ φ hφ
    have hψ : IsRandomizedTest (fun y ↦ 1 - φ y) := isRandomizedTest_one_sub hφ
    have h1 := testPower_le_exp_mul_add_of_isApproxIndistinguishable (P := Q) (Q := P) hPQ.symm hψ
    have h2 := testPower_le_exp_mul_add_of_isApproxIndistinguishable (P := P) (Q := Q) hPQ hψ
    rw [testPower_one_sub_eq Q hφ, testPower_one_sub_eq P hφ] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro htest
    rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    rw [approxIndistinguishableReal_iff]
    let φ : Y → ℝ := Eᶜ.indicator (1 : Y → ℝ)
    have hφ : IsRandomizedTest φ := isRandomizedTest_indicator_one hE.compl
    obtain ⟨h1, h2⟩ := htest φ hφ
    have hφP : testPower φ P = 1 - P.real E := by
      dsimp only [φ]
      rw [testPower_indicator_one hE.compl P, measureReal_compl hE, probReal_univ]
    have hφQ : testPower φ Q = 1 - Q.real E := by
      dsimp only [φ]
      rw [testPower_indicator_one hE.compl Q, measureReal_compl hE, probReal_univ]
    rw [hφP, hφQ] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- **Kairouz--Oh--Viswanath trade-off function lower bound**: if probability measures $P, Q$ on $Y$
satisfy $P \approx_{\varepsilon, \delta} Q$ for $\varepsilon, \delta \in \mathbb{R}$, then for
every significance level $\alpha \in [0, 1]$,
$\max\bigl(0,\, 1 - \delta - e^\varepsilon \alpha,\, e^{-\varepsilon}(1 - \delta - \alpha)\bigr)
\le T(P, Q)(\alpha)$. -/
theorem tradeoff_ge_of_isApproxIndistinguishable {Y : Type*} [MeasurableSpace Y]
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ε δ : ℝ} (hPQ : IsApproxIndistinguishable ε δ P Q)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α))) ≤ tradeoff P Q α := by
  rw [tradeoff_def]
  have hne : ((fun φ : Y → ℝ ↦ 1 - testPower φ Q) ''
      {φ | IsRandomizedTest φ ∧ testPower φ P ≤ α}).Nonempty :=
    ⟨1 - testPower 0 Q, ⟨0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simp [hα.1]⟩, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  refine max_le (sub_nonneg.mpr (hφ.testPower_le_one Q)) (max_le ?_ ?_)
  · have hqp := testPower_le_exp_mul_add_of_isApproxIndistinguishable (P := Q) (Q := P) hPQ.symm hφ
    have hmul : Real.exp ε * testPower φ P ≤ Real.exp ε * α :=
      mul_le_mul_of_nonneg_left hφP (Real.exp_pos ε).le
    linarith
  · obtain ⟨hreg, _⟩ := (kairouzOhViswanath_hypothesisTesting_region ε δ).mp hPQ φ hφ
    have hmul1 : 1 - δ - α ≤ Real.exp ε * (1 - testPower φ Q) := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (Real.exp_pos (-ε)).le
    have hcancel : Real.exp (-ε) * (Real.exp ε * (1 - testPower φ Q)) = 1 - testPower φ Q := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith

end HypothesisTestingTradeoff

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive witness for Hockey-stick differential privacy equivalence**: on `Fin 2 → Bool`, the
binary randomized-response mechanism at privacy parameter $\varepsilon = \ln 2 > 0$ is a
non-constant probability mechanism satisfying $(\ln 2, 0)$-differential privacy and vanishing
Hockey-stick divergence at order $e^{\ln 2} = 2$. -/
theorem exists_hockeyStick_approxDP_witness :
    ∃ (M : (Fin 2 → Bool) → Measure Bool) (S S' : Fin 2 → Bool) (ε : ℝ),
      (∀ T, IsProbabilityMeasure (M T)) ∧ AdjacentDatasets S S' ∧ M S ≠ M S' ∧
      0 < ε ∧ IsDifferentiallyPrivate M ε 0 ∧
      ∀ ⦃T T' : Fin 2 → Bool⦄, AdjacentDatasets T T' →
        max (hockeyStickDivReal (Real.exp ε) (M T) (M T'))
          (hockeyStickDivReal (Real.exp ε) (M T') (M T)) ≤ 0 := by
  let ε : ℝ := Real.log 2
  have hε : 0 < ε := Real.log_pos (by norm_num)
  let hK := isDiscreteMarkovKernel_bernoulliRandomizedResponse (n := 2) true ε
  let M : (Fin 2 → Bool) → Measure Bool := hK.toMeasure
  let S : Fin 2 → Bool := fun _ ↦ true
  let S' : Fin 2 → Bool := Function.update S 0 false
  have hDP : IsDifferentiallyPrivate M ε 0 :=
    (isPureDP_bernoulliRandomizedResponse (n := 2) true hε.le).isDifferentiallyPrivate_toMeasure hK
  refine ⟨M, S, S', ε, fun T ↦ hK.toMeasure_isProbabilityMeasure T,
    adjacentDatasets_update S 0 false, fun hEq ↦ ?_, hε, hDP,
    (approxDP_iff_hockeyStickDivReal_le hε.le).mp hDP⟩
  have hval := congrArg (fun μ : Measure Bool ↦ μ.real {true}) hEq
  dsimp only [M] at hval
  rw [hK.measureReal_toMeasure_singleton, hK.measureReal_toMeasure_singleton] at hval
  have hS : bernoulliRandomizedResponse (n := 2) true ε S true = Real.exp ε / (1 + Real.exp ε) :=
    bernoulliRandomizedResponse_const_true true ε
  have hS' : bernoulliRandomizedResponse (n := 2) true ε S' true = 1 / (1 + Real.exp ε) :=
    bernoulliRandomizedResponse_of_not_iff ε (by simp [S, S'])
  rw [hS, hS'] at hval
  have hden : 0 < 1 + Real.exp ε := by linarith [Real.exp_pos ε]
  linarith [(div_left_inj₀ hden.ne').mp hval, Real.one_lt_exp_iff.mpr hε]

/-- **Negative sharpness witness for Hockey-stick differential privacy equivalence**: releasing
the first coordinate deterministically on `Fin 2 → Bool` fails $(0, 1 / 2)$-differential privacy
and exhibits Hockey-stick divergence strictly exceeding $1 / 2$ at order $e^0 = 1$. -/
theorem exists_not_hockeyStick_approxDP_witness :
    ∃ (M : (Fin 2 → Bool) → Measure Bool) (S S' : Fin 2 → Bool),
      (∀ T, IsProbabilityMeasure (M T)) ∧ AdjacentDatasets S S' ∧
      ¬ IsDifferentiallyPrivate M 0 (1 / 2) ∧
      1 / 2 < hockeyStickDivReal (Real.exp 0) (M S) (M S') := by
  let M : (Fin 2 → Bool) → Measure Bool := fun T ↦ Measure.dirac (T 0)
  let S : Fin 2 → Bool := fun _ ↦ true
  let S' : Fin 2 → Bool := Function.update S 0 false
  have hAdj : AdjacentDatasets S S' := adjacentDatasets_update S 0 false
  have hgt : 1 / 2 < hockeyStickDivReal (Real.exp 0) (M S) (M S') := by
    by_contra hle
    push Not at hle
    have hall := (hockeyStickDivReal_le_iff_forall_measurableSet (by simp)).mp hle
      ({true} : Set Bool) (MeasurableSet.singleton true)
    simp [M, S, S'] at hall
    linarith
  refine ⟨M, S, S', fun _ ↦ inferInstance, hAdj, fun hDP ↦ ?_, hgt⟩
  have hmax := ((approxDP_iff_hockeyStickDivReal_le le_rfl).mp hDP) hAdj
  linarith [le_max_left (hockeyStickDivReal (Real.exp 0) (M S) (M S'))
    (hockeyStickDivReal (Real.exp 0) (M S') (M S))]

/-- **Non-vacuity witness for Mironov RDP-to-DP conversion**: on `Fin 2 → Bool`, the scalar
Gaussian mechanism on the first-coordinate indicator with $\sigma = 1$ satisfies $(2, 1)$-Rényi
differential privacy and converts via Mironov's theorem to $(1 + \ln 4, 1 / 4)$-differential
privacy. -/
theorem exists_mironov_rdp_to_approxDP_witness :
    ∃ (M : (Fin 2 → Bool) → Measure ℝ) (α ε_rdp δ : ℝ),
      (∀ T, IsProbabilityMeasure (M T)) ∧ 1 < α ∧ 0 < ε_rdp ∧ 0 < δ ∧
      IsRenyiDP (ENNReal.ofReal α) ε_rdp M ∧
      IsDifferentiallyPrivate M (ε_rdp + Real.log (1 / δ) / (α - 1)) δ := by
  let q : (Fin 2 → Bool) → ℝ := fun T ↦ if T 0 then 1 else 0
  let M : (Fin 2 → Bool) → Measure ℝ := fun T ↦ gaussianReal (q T) ⟨1 ^ 2, sq_nonneg 1⟩
  have hsens : ∀ S S' : Fin 2 → Bool, AdjacentDatasets S S' → |q S - q S'| ≤ 1 := by
    intro S S' _
    dsimp only [q]
    cases S 0 <;> cases S' 0 <;> norm_num
  obtain ⟨⟨_, hRDP_all⟩, hMironov, _⟩ :=
    zcdp_gaussianMechanism_to_approxDP (Δ := 1) (σ := 1) zero_lt_one hsens
  have h1 : (2 : ℝ) * 1 ^ 2 / (2 * 1 ^ 2) = 1 := by norm_num
  have hRDP2 : IsRenyiDP (ENNReal.ofReal 2) 1 M := by
    simpa [M, h1] using hRDP_all 2 (by norm_num)
  have hDP2 : IsDifferentiallyPrivate M (1 + Real.log (1 / (1 / 4 : ℝ)) / (2 - 1)) (1 / 4) := by
    simpa [M, h1] using hMironov 2 (by norm_num) (1 / 4) (by norm_num)
  exact ⟨M, 2, 1, 1 / 4, fun T ↦ instIsProbabilityMeasureGaussianReal (q T) ⟨1 ^ 2, sq_nonneg 1⟩,
    by norm_num, zero_lt_one, by norm_num, hRDP2, hDP2⟩

end Witnesses

end InformationTheory.DiffPrivacyInterop
