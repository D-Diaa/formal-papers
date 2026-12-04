/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ConvexOrder.Increasing
public import PaperLib.Statistics.Survival.GiniMeanDiff

import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Survival Quantiles, Pushforward Densities, and Dual Quantile-Density Integrals

This module develops strict antitonicity, continuous left-inversion, and inverse-derivative rules
for `ProbabilityTheory.survivalQuantile μ u = μ.quantile (1 - u)` together with the
measure-theoretic change-of-variables calculus along the dual quantile density function
`q u = -(d/du) survivalQuantile μ u`, including the exact pushforward identity
`ProbabilityTheory.map_withDensity_survivalQuantile`, Bochner and `ℝ≥0∞` integral formulas for
`g (survivalFun μ t)`, lower-bounded expectation and Gini identities, and `(0, 1) ↔ (0, 1/2)`
symmetry folding lemmas. All results are proved unconditionally under standard Lean axioms.

## Main results

- `ProbabilityTheory.strictAntiOn_survivalQuantile`,
  `ProbabilityTheory.survivalQuantile_survivalFun_of_continuousOn`,
  `ProbabilityTheory.hasDerivAt_survivalQuantile`: strict monotonicity, left-inverse attainment,
  and inverse-derivative rule for `survivalQuantile`.
- `ProbabilityTheory.map_withDensity_survivalQuantile`,
  `ProbabilityTheory.lintegral_comp_survivalFun_eq_lintegral_quantile_deriv`,
  `ProbabilityTheory.integrableOn_comp_survivalFun_iff_quantile_deriv`,
  `ProbabilityTheory.integral_comp_survivalFun_eq_integral_quantile_deriv`,
  `ProbabilityTheory.integral_comp_survivalFun_univ_eq_integral_quantile_deriv`: pushforward
  measure equivalence and `ℝ≥0∞`/Bochner dual quantile-density change of variables.
- `ProbabilityTheory.integral_sub_eq_integral_mul_quantile_deriv`,
  `ProbabilityTheory.copulaGiniMeanDiff_eq_integral_quantile_deriv`,
  `ProbabilityTheory.giniMeanDiff_eq_integral_quantile_deriv`: expectation and Gini dual
  quantile-density representations.
- `ProbabilityTheory.integral_Ioo_zero_one_eq_Ioo_zero_half`,
  `ProbabilityTheory.integral_Ioo_zero_one_eq_Ioo_half_one`: `(0, 1)` symmetry folding lemmas.

## References

- E. Parzen, "Nonparametric Statistical Data Modeling", *Journal of the American Statistical
  Association*, vol. 74, no. 365 (1979), pp. 105–121, `doi:10.1080/01621459.1979.10481621`.
- M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  `doi:10.1007/978-0-387-34675-5`.
- S. Yitzhaki and E. Schechtman, *The Gini Methodology*, Springer, 2012,
  `doi:10.1007/978-1-4614-4720-7`.

## Tags

survival analysis, survival quantile, quantile density, change of variables, Gini mean difference
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Survival quantile, pushforward density measure, and dual quantile-density integrals -/

section SurvivalQuantileDensity

/-- For an atomless probability law, `survivalQuantile μ` is strictly decreasing on
`Set.Ioo 0 1`. -/
theorem strictAntiOn_survivalQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : StrictAntiOn (survivalQuantile μ) (Set.Ioo 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  rw [survivalQuantile_apply, survivalQuantile_apply]
  exact Measure.strictMonoOn_quantile_of_noAtoms μ
    ⟨sub_pos.mpr hu₂.2, sub_lt_self 1 hu₂.1⟩ ⟨sub_pos.mpr hu₁.2, sub_lt_self 1 hu₁.1⟩
    (sub_lt_sub_left hlt 1)

/-- Left-inverse identity `survivalQuantile μ (survivalFun μ t) = t` wherever
`0 < survivalFun μ t < 1` when `survivalQuantile μ` is continuous on `(0, 1)`. -/
theorem survivalQuantile_survivalFun_of_continuousOn {μ : Measure ℝ}
    (hcont : ContinuousOn (survivalQuantile μ) (Set.Ioo 0 1))
    {t : ℝ} (ht0 : 0 < survivalFun μ t) (ht1 : survivalFun μ t < 1) :
    survivalQuantile μ (survivalFun μ t) = t := by
  refine le_antisymm ((survivalQuantile_le_iff ht0 ht1).mpr le_rfl) (le_of_not_gt fun hlt ↦ ?_)
  have hc : ContinuousAt (survivalQuantile μ) (survivalFun μ t) :=
    (hcont (survivalFun μ t) ⟨ht0, ht1⟩).continuousAt (Ioo_mem_nhds ht0 ht1)
  have hev : ∀ᶠ v in 𝓝[<] (survivalFun μ t),
      v ∈ Set.Ioo 0 (survivalFun μ t) ∧ survivalQuantile μ v < t :=
    eventually_and.mpr
      ⟨Ioo_mem_nhdsLT ht0, nhdsWithin_le_nhds (hc.eventually (eventually_lt_nhds hlt))⟩
  obtain ⟨v, hv_Ioo, hv_lt⟩ := hev.exists
  have hle : survivalFun μ t ≤ v :=
    not_lt.mp ((lt_survivalQuantile_iff hv_Ioo.1 (hv_Ioo.2.trans ht1)).not.mp (not_lt.mpr hv_lt.le))
  linarith [hv_Ioo.2]

/-- Inverse-function derivative rule for `survivalQuantile μ`: if `survivalQuantile μ` is
continuous on `(0, 1)`, `u ∈ (0, 1)`, and `cdf μ` has nonzero derivative `f` at
`survivalQuantile μ u`, then `survivalQuantile μ` has derivative `-f⁻¹` at `u`. -/
theorem hasDerivAt_survivalQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hcont : ContinuousOn (survivalQuantile μ) (Set.Ioo 0 1))
    {u f : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hf : HasDerivAt (cdf μ) f (survivalQuantile μ u)) (hf0 : f ≠ 0) :
    HasDerivAt (survivalQuantile μ) (-f⁻¹) u := by
  have hS : HasDerivAt (survivalFun μ) (-f) (survivalQuantile μ u) :=
    hasDerivAt_survivalFun_of_hasDerivAt_cdf hf
  have hinv : ∀ᶠ v in 𝓝 u, survivalFun μ (survivalQuantile μ v) = v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact survivalFun_survivalQuantile (Measure.continuous_cdf_of_noAtoms μ) hv.1 hv.2
  have hc : ContinuousAt (survivalQuantile μ) u :=
    (hcont u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2)
  simpa only [inv_neg] using hS.of_local_left_inverse hc (neg_ne_zero.mpr hf0) hinv

private lemma aestronglyMeasurable_of_hasDerivAt_survivalQuantile {μ : Measure ℝ} {q : ℝ → ℝ}
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u) :
    AEStronglyMeasurable q (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have heq : q =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun u ↦ -deriv (survivalQuantile μ) u := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu ↦ ?_)
    dsimp only
    rw [(hderiv u hu).deriv, neg_neg]
  exact (measurable_deriv (survivalQuantile μ)).neg.aestronglyMeasurable.congr heq.symm

private lemma integrableOn_Ioc_and_integral_eq_sub_of_hasDerivAt_survivalQuantile
    {μ : Measure ℝ} {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u)
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    IntegrableOn q (Set.Ioc a b) volume ∧
      ∫ u in a..b, q u = survivalQuantile μ a - survivalQuantile μ b := by
  have hQ_cont : ContinuousOn (survivalQuantile μ) (Set.Ioo 0 1) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun u hu ↦ ⟨ha0.trans_le hu.1, hu.2.trans_lt hb1⟩
  have hneg_cont : ContinuousOn (fun u ↦ -survivalQuantile μ u) (Set.Icc a b) :=
    (hQ_cont.mono hIcc_sub).neg
  have hneg_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt (fun x ↦ -survivalQuantile μ x) (q u) u :=
    fun u hu ↦ by
      have hd : HasDerivAt (fun x ↦ -survivalQuantile μ x) (-(-q u)) u :=
        (hderiv u ⟨ha0.trans hu.1, hu.2.trans hb1⟩).neg
      simpa only [neg_neg] using hd
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hneg_cont hneg_deriv
    fun u hu ↦ hqnn u ⟨ha0.trans hu.1, hu.2.trans hb1⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hneg_cont hneg_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint)
  exact ⟨hint, by linarith⟩

private lemma setLIntegral_ofReal_Ioo_eq_ofReal_sub_survivalQuantile
    {μ : Measure ℝ} {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u)
    {u₁ u₂ : ℝ} (hu1 : 0 < u₁) (hu12 : u₁ ≤ u₂) (hu2 : u₂ < 1) :
    ∫⁻ u in Set.Ioo u₁ u₂, ENNReal.ofReal (q u) =
      ENNReal.ofReal (survivalQuantile μ u₁ - survivalQuantile μ u₂) := by
  obtain ⟨hint, heq⟩ :=
    integrableOn_Ioc_and_integral_eq_sub_of_hasDerivAt_survivalQuantile hqnn hderiv hu1 hu12 hu2
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo u₁ u₂)] q :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
      hqnn u ⟨hu1.trans hu.1, hu.2.trans hu2⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Set.Ioo_subset_Ioc_self) hnn,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu12, heq]

private lemma preimage_Ioo_survivalQuantile_inter_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    survivalQuantile μ ⁻¹' Set.Ioo (survivalQuantile μ b) (survivalQuantile μ a) ∩
        Set.Ioo (0 : ℝ) 1 =
      Set.Ioo a b := by
  have hQ_strict : StrictAntiOn (survivalQuantile μ) (Set.Ioo 0 1) :=
    strictAntiOn_survivalQuantile
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, hu0, hu1⟩
    refine ⟨?_, ?_⟩
    · by_contra! hle
      exact h2.not_ge (hQ_strict.antitoneOn ⟨hu0, hu1⟩ ⟨ha0, hab.trans hb1⟩ hle)
    · by_contra! hle
      exact h1.not_ge (hQ_strict.antitoneOn ⟨ha0.trans hab, hb1⟩ ⟨hu0, hu1⟩ hle)
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hQ_strict ⟨ha0.trans h1, h2.trans hb1⟩ ⟨ha0.trans hab, hb1⟩ h2,
        hQ_strict ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans h1, h2.trans hb1⟩ h1⟩,
      ⟨ha0.trans h1, h2.trans hb1⟩⟩

private lemma Ioo_survivalQuantile_subset {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    Set.Ioo (survivalQuantile μ b) (survivalQuantile μ a) ⊆
      {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1} := by
  intro t ht
  have hS_a := survivalFun_survivalQuantile (Measure.continuous_cdf_of_noAtoms μ)
    (ha0.trans hab) hb1
  have hS_b := survivalFun_survivalQuantile (Measure.continuous_cdf_of_noAtoms μ)
    ha0 (hab.trans hb1)
  have hlo : survivalFun μ (survivalQuantile μ a) ≤ survivalFun μ t :=
    antitone_survivalFun μ ht.2.le
  have hhi : survivalFun μ t ≤ survivalFun μ (survivalQuantile μ b) :=
    antitone_survivalFun μ ht.1.le
  rw [hS_b] at hlo
  rw [hS_a] at hhi
  exact ⟨ha0.trans_le hlo, hhi.trans_lt hb1⟩

private lemma restrict_map_withDensity_survivalQuantile_eq_Ioo {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    (((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun u ↦ ENNReal.ofReal (q u))).map (survivalQuantile μ)).restrict
        (Set.Ioo (survivalQuantile μ b) (survivalQuantile μ a)) =
      (volume.restrict {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1}).restrict
        (Set.Ioo (survivalQuantile μ b) (survivalQuantile μ a)) := by
  let Q := survivalQuantile μ
  let Ω : Set ℝ := {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1}
  let ρ : Measure ℝ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    (fun u ↦ ENNReal.ofReal (q u))
  let K : Set ℝ := Set.Ioo (Q b) (Q a)
  have hQ_meas : Measurable Q := measurable_survivalQuantile μ
  have hQ_cont : ContinuousOn Q (Set.Ioo 0 1) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  have hQ_strict : StrictAntiOn Q (Set.Ioo 0 1) := strictAntiOn_survivalQuantile
  have hQ_S : ∀ {t : ℝ}, t ∈ Ω → Q (survivalFun μ t) = t := fun ht ↦
    survivalQuantile_survivalFun_of_continuousOn hQ_cont ht.1 ht.2
  have hS_Q : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → survivalFun μ (Q u) = u := fun hu ↦
    survivalFun_survivalQuantile (Measure.continuous_cdf_of_noAtoms μ) hu.1 hu.2
  have hK_pre := preimage_Ioo_survivalQuantile_inter_Ioo (μ := μ) ha0 hab hb1
  have hK_sub : K ⊆ Ω := Ioo_survivalQuantile_subset ha0 hab hb1
  have hKn_fin₁ : (ρ.map Q) K < ⊤ := by
    dsimp only [ρ]
    rw [Measure.map_apply hQ_meas measurableSet_Ioo, withDensity_apply' _ _,
      Measure.restrict_restrict (measurableSet_Ioo.preimage hQ_meas), hK_pre,
      setLIntegral_ofReal_Ioo_eq_ofReal_sub_survivalQuantile hqnn hderiv ha0 hab.le hb1]
    exact ENNReal.ofReal_lt_top
  have hKn_fin₂ : (volume.restrict Ω) K < ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hK_sub, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((ρ.map Q).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKn_fin₁⟩
  have : IsFiniteMeasure ((volume.restrict Ω).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKn_fin₂⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Measure.map_apply hQ_meas (measurableSet_Iic.inter measurableSet_Ioo), withDensity_apply' _ _,
    Measure.restrict_restrict ((measurableSet_Iic.inter measurableSet_Ioo).preimage hQ_meas),
    Measure.restrict_apply (measurableSet_Iic.inter measurableSet_Ioo)]
  rcases le_or_gt x (Q b) with hx_le | hx_gt
  · have hemp : Set.Iic x ∩ K = ∅ := eq_empty_of_forall_notMem fun t ht ↦
      (ht.2.1.trans_le ht.1).not_ge hx_le
    rw [hemp, Set.preimage_empty, Set.empty_inter, Measure.restrict_empty, lintegral_zero_measure,
      Set.empty_inter, measure_empty]
  · have hRHS : volume ((Set.Iic x ∩ K) ∩ Ω) = ENNReal.ofReal (min x (Q a) - Q b) := by
      rw [Set.inter_eq_left.mpr (Set.inter_subset_right.trans hK_sub)]
      rcases lt_or_ge x (Q a) with hxb | hxb
      · have hinter : Set.Iic x ∩ K = Set.Ioc (Q b) x := by
          ext t; simp only [mem_inter_iff, mem_Iic, K, mem_Ioo, mem_Ioc]
          exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_lt hxb⟩⟩
        rw [hinter, Real.volume_Ioc, min_eq_left hxb.le]
      · have hinter : Set.Iic x ∩ K = K := by
          ext t; simp only [mem_inter_iff, mem_Iic, K, mem_Ioo, and_iff_right_iff_imp]
          exact fun ht ↦ ht.2.le.trans hxb
        rw [hinter, Real.volume_Ioo, min_eq_right hxb]
    let c := min x (Q a)
    let v := survivalFun μ c
    have hc_gt : Q b < c := lt_min hx_gt (hQ_strict ⟨ha0, hab.trans hb1⟩ ⟨ha0.trans hab, hb1⟩ hab)
    have hc_le : c ≤ Q a := min_le_right _ _
    have hv_bounds : a ≤ v ∧ v < b := by
      have hlo : a ≤ v := by
        have h := antitone_survivalFun μ hc_le
        rwa [hS_Q ⟨ha0, hab.trans hb1⟩] at h
      refine ⟨hlo, ?_⟩
      by_cases hc_mem : c ∈ K
      · have hv_mem : survivalFun μ c ∈ Set.Ioo (0 : ℝ) 1 := hK_sub hc_mem
        have hQc : Q (survivalFun μ c) = c := hQ_S (hK_sub hc_mem)
        by_contra! hle
        have hanti := hQ_strict.antitoneOn ⟨ha0.trans hab, hb1⟩ hv_mem hle
        rw [hQc] at hanti
        exact hc_gt.not_ge hanti
      · have hc_eq : c = Q a := by
          rcases lt_or_ge x (Q a) with hxb | hxb
          · exfalso; exact hc_mem ⟨hc_gt, lt_of_le_of_lt (min_le_left x _) hxb⟩
          · exact min_eq_right hxb
        dsimp only [v]
        rw [hc_eq, hS_Q ⟨ha0, hab.trans hb1⟩]
        exact hab
    have hQ_v : Q v = c := by
      rcases lt_or_ge x (Q a) with hxb | hxb
      · exact hQ_S (hK_sub ⟨hc_gt, lt_of_le_of_lt (min_le_left x _) hxb⟩)
      · have hc_eq : c = Q a := min_eq_right hxb
        dsimp only [v]
        rw [hc_eq, hS_Q ⟨ha0, hab.trans hb1⟩]
    have hpre_eq : Q ⁻¹' (Set.Iic x ∩ K) ∩ Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioo v b := by
      have hsub1 : Set.Ioo v b ⊆ Q ⁻¹' (Set.Iic x ∩ K) ∩ Set.Ioo (0 : ℝ) 1 := by
        intro u hu
        have hu_mem : u ∈ Set.Ioo a b := ⟨hv_bounds.1.trans_lt hu.1, hu.2⟩
        have hu_Kn : Q u ∈ K := (hK_pre ▸ hu_mem).1
        have hu_le : Q u ≤ x := by
          have hle_c : Q u ≤ c := by
            rw [← hQ_v]
            exact (hQ_strict ⟨ha0.trans_le hv_bounds.1, hv_bounds.2.trans hb1⟩
              ⟨ha0.trans hu_mem.1, hu.2.trans hb1⟩ hu.1).le
          exact hle_c.trans (min_le_left x _)
        exact ⟨⟨hu_le, hu_Kn⟩, ⟨ha0.trans hu_mem.1, hu.2.trans hb1⟩⟩
      have hsub2 : Q ⁻¹' (Set.Iic x ∩ K) ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Ico v b := by
        intro u hu
        have hu_Kn : u ∈ Set.Ioo a b := by rw [← hK_pre]; exact ⟨hu.1.2, hu.2⟩
        refine ⟨?_, hu_Kn.2⟩
        by_contra! hlt
        have hQu_gt : c < Q u := by
          rw [← hQ_v]
          exact hQ_strict ⟨ha0.trans hu_Kn.1, hu_Kn.2.trans hb1⟩
            ⟨ha0.trans_le hv_bounds.1, hv_bounds.2.trans hb1⟩ hlt
        have hQu_le : Q u ≤ c := le_min hu.1.1 hu.1.2.2.le
        exact hQu_gt.not_ge hQu_le
      refine Filter.eventuallyEqSet_iff.mpr (Filter.eventually_of_mem
        ((Set.countable_singleton v).ae_notMem volume) fun u hu ↦ ?_)
      exact ⟨fun h ↦ let h2 := hsub2 h; ⟨h2.1.lt_of_ne (Ne.symm hu), h2.2⟩, fun h ↦ hsub1 h⟩
    rw [hRHS, Measure.restrict_congr_set hpre_eq,
      setLIntegral_ofReal_Ioo_eq_ofReal_sub_survivalQuantile hqnn hderiv
        (ha0.trans_le hv_bounds.1) hv_bounds.2.le hb1]
    change ENNReal.ofReal (Q v - Q b) = ENNReal.ofReal (c - Q b)
    rw [hQ_v]

/-- **Survival-quantile pushforward identity**: whenever `survivalQuantile μ` has derivative `-q u`
with `0 ≤ q u` everywhere on `(0, 1)` for an atomless probability law `μ`, the pushforward under
`survivalQuantile μ` of Lebesgue measure on `(0, 1)` with density `q` equals Lebesgue measure
restricted to `{t | 0 < survivalFun μ t ∧ survivalFun μ t < 1}`. -/
theorem map_withDensity_survivalQuantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u) :
    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity (fun u ↦ ENNReal.ofReal (q u))).map
      (survivalQuantile μ) =
      volume.restrict {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1} := by
  let Q := survivalQuantile μ
  let Ω : Set ℝ := {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1}
  let ρ : Measure ℝ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    (fun u ↦ ENNReal.ofReal (q u))
  let M₁ : Measure ℝ := ρ.map Q
  let M₂ : Measure ℝ := volume.restrict Ω
  have hQ_meas : Measurable Q := measurable_survivalQuantile μ
  have hQ_cont : ContinuousOn Q (Set.Ioo 0 1) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  have hQ_strict : StrictAntiOn Q (Set.Ioo 0 1) := strictAntiOn_survivalQuantile
  have hQ_S : ∀ {t : ℝ}, t ∈ Ω → Q (survivalFun μ t) = t := fun ht ↦
    survivalQuantile_survivalFun_of_continuousOn hQ_cont ht.1 ht.2
  have hS_Q : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → survivalFun μ (Q u) = u := fun hu ↦
    survivalFun_survivalQuantile (Measure.continuous_cdf_of_noAtoms μ) hu.1 hu.2
  have hΩ_meas : MeasurableSet Ω := (measurable_survivalFun μ) measurableSet_Ioo
  -- Step 1: Verify both measures vanish outside `Ω`.
  have hM₁_compl : M₁ Ωᶜ = 0 := by
    dsimp only [M₁, ρ]
    rw [Measure.map_apply hQ_meas hΩ_meas.compl, withDensity_apply' _ _,
      Measure.restrict_restrict (hΩ_meas.compl.preimage hQ_meas)]
    have hQ_maps : Set.MapsTo Q (Set.Ioo 0 1) Ω := fun u hu ↦ by
      rw [mem_ofPred_eq, hS_Q hu]; exact hu
    have hemp : Q ⁻¹' Ωᶜ ∩ Set.Ioo (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun u hu ↦ hu.1 (hQ_maps hu.2)
    rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
  have hM₂_compl : M₂ Ωᶜ = 0 := by
    dsimp only [M₂]
    rw [Measure.restrict_apply hΩ_meas.compl, Set.compl_inter_self, measure_empty]
  -- Step 2: Exhaust `Ω` by the increasing sequence of open intervals `K n = (Q(1 - ε n), Q(ε n))`.
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let K : ℕ → Set ℝ := fun n ↦ Set.Ioo (Q (1 - ε n)) (Q (ε n))
  have hε_bounds : ∀ n : ℕ, 0 < ε n ∧ ε n < 1 - ε n ∧ 1 - ε n < 1 := fun n ↦ by
    have hn : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨div_pos one_pos (by linarith), ?_, ?_⟩
    · dsimp only [ε]
      have h13 : (1 / ((n : ℝ) + 3)) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn
      linarith
    · linarith [div_pos one_pos (by linarith : (0 : ℝ) < (n : ℝ) + 3)]
  have hK_sub : ∀ n : ℕ, K n ⊆ Ω := fun n ↦
    Ioo_survivalQuantile_subset (hε_bounds n).1 (hε_bounds n).2.1 (hε_bounds n).2.2
  have hΩ_union : Ω = ⋃ n : ℕ, K n := by
    refine Set.Subset.antisymm (fun t ht ↦ ?_) (Set.iUnion_subset hK_sub)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.mpr ht.2))
    have hε_lt : ε n < min (survivalFun μ t) (1 - survivalFun μ t) := by
      refine lt_of_le_of_lt ?_ hn
      dsimp only [ε]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h1 : ε n < survivalFun μ t := hε_lt.trans_le (min_le_left _ _)
    have h2 : survivalFun μ t < 1 - ε n := by linarith [hε_lt.trans_le (min_le_right _ _)]
    obtain ⟨hε0, hε_mid, hε1⟩ := hε_bounds n
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [← hQ_S ht]
    exact ⟨hQ_strict ⟨ht.1, ht.2⟩ ⟨hε0.trans hε_mid, hε1⟩ h2,
      hQ_strict ⟨hε0, hε_mid.trans hε1⟩ ⟨ht.1, ht.2⟩ h1⟩
  have hK_mono : Monotone K := fun m n hmn t ht ↦ by
    have hεmn : ε n ≤ ε m := one_div_le_one_div_of_le
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by exact_mod_cast Nat.add_le_add_right hmn 3)
    obtain ⟨hm0, hm_mid, hm1⟩ := hε_bounds m
    obtain ⟨hn0, hn_mid, hn1⟩ := hε_bounds n
    exact ⟨(hQ_strict.antitoneOn ⟨hm0.trans hm_mid, hm1⟩ ⟨hn0.trans hn_mid, hn1⟩
        (sub_le_sub_left hεmn 1)).trans_lt ht.1,
      ht.2.trans_le (hQ_strict.antitoneOn ⟨hn0, hn_mid.trans hn1⟩ ⟨hm0, hm_mid.trans hm1⟩ hεmn)⟩
  -- Step 3: Match `M₁.restrict (K n)` and `M₂.restrict (K n)` on each exhaustion interval.
  have hrestrict_eq : ∀ n : ℕ, M₁.restrict (K n) = M₂.restrict (K n) := fun n ↦
    restrict_map_withDensity_survivalQuantile_eq_Ioo hqnn hderiv
      (hε_bounds n).1 (hε_bounds n).2.1 (hε_bounds n).2.2
  -- Step 4: Conclude `M₁ = M₂` on all measurable sets by upward monotone continuity.
  refine Measure.ext fun s hs ↦ ?_
  have hs_split : ∀ M : Measure ℝ, M Ωᶜ = 0 → M s = ⨆ n : ℕ, (M.restrict (K n)) s :=
    fun M hMc ↦ by
      have hsΩ : M s = M (s ∩ Ω) := by
        have hsub : M (s ∩ Ωᶜ) = 0 := measure_mono_null Set.inter_subset_right hMc
        rw [← measure_inter_add_sdiff s hΩ_meas, Set.sdiff_eq, hsub, add_zero]
      rw [hsΩ, hΩ_union, Set.inter_iUnion]
      have hdir : Directed (· ⊆ ·) fun n ↦ s ∩ K n := fun m n ↦
        ⟨max m n, Set.inter_subset_inter_right s (hK_mono (le_max_left m n)),
          Set.inter_subset_inter_right s (hK_mono (le_max_right m n))⟩
      rw [hdir.measure_iUnion]
      congr 1; ext n; rw [Measure.restrict_apply hs]
  rw [hs_split M₁ hM₁_compl, hs_split M₂ hM₂_compl]
  congr 1; ext n; rw [hrestrict_eq n]

/-- `ℝ≥0∞` change-of-variables identity along `survivalQuantile μ`:
`∫⁻ t in Ω, g (survivalFun μ t) = ∫⁻ u in Ioo 0 1, g u * ENNReal.ofReal (q u)` where
`Ω = {t | 0 < survivalFun μ t ∧ survivalFun μ t < 1}`. -/
theorem lintegral_comp_survivalFun_eq_lintegral_quantile_deriv {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1}, g (survivalFun μ t) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, g u * ENNReal.ofReal (q u) := by
  have hq_meas : AEMeasurable (fun u ↦ ENNReal.ofReal (q u))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (aestronglyMeasurable_of_hasDerivAt_survivalQuantile hderiv).aemeasurable.ennreal_ofReal
  have hf_meas : AEMeasurable (fun a : ℝ ↦ g (survivalFun μ (survivalQuantile μ a)))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun u ↦ ENNReal.ofReal (q u)) :=
    (hg.comp ((measurable_survivalFun μ).comp (measurable_survivalQuantile μ))).aemeasurable
  rw [← map_withDensity_survivalQuantile hqnn hderiv,
    lintegral_map (f := fun t : ℝ ↦ g (survivalFun μ t))
      (hg.comp (measurable_survivalFun μ)) (measurable_survivalQuantile μ),
    lintegral_withDensity_eq_lintegral_mul₀' hq_meas hf_meas]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [Pi.mul_apply, survivalFun_survivalQuantile (Measure.continuous_cdf_of_noAtoms μ) hu.1 hu.2,
    mul_comm]

/-- Bochner integrability equivalence along `survivalQuantile μ`: for any measurable `g : ℝ → ℝ`,
`g (survivalFun μ ·)` is integrable on `Ω = {t | 0 < survivalFun μ t ∧ survivalFun μ t < 1}` iff
`q · * g ·` is integrable on `(0, 1)`. -/
theorem integrableOn_comp_survivalFun_iff_quantile_deriv {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u)
    {g : ℝ → ℝ} (hg : Measurable g) :
    IntegrableOn (fun t : ℝ ↦ g (survivalFun μ t))
        {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1} ↔
      IntegrableOn (fun u : ℝ ↦ q u * g u) (Set.Ioo (0 : ℝ) 1) := by
  have hmeas_q := aestronglyMeasurable_of_hasDerivAt_survivalQuantile hderiv
  have h1 := lintegral_comp_survivalFun_eq_lintegral_quantile_deriv hqnn hderiv
    (g := fun u ↦ ENNReal.ofReal ‖g u‖) hg.norm.ennreal_ofReal
  have heq1 : (∫⁻ t in {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1},
      ENNReal.ofReal ‖g (survivalFun μ t)‖) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ‖q u * g u‖ := by
    rw [h1]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqnn u hu), mul_comm,
      ENNReal.ofReal_mul (hqnn u hu)]
  simp only [IntegrableOn, Integrable, hasFiniteIntegral_iff_norm]
  rw [heq1]
  exact ⟨fun ⟨_, hlt⟩ ↦ ⟨hmeas_q.mul hg.aestronglyMeasurable, hlt⟩,
    fun ⟨_, hlt⟩ ↦ ⟨(hg.comp (measurable_survivalFun μ)).aestronglyMeasurable, hlt⟩⟩

/-- Bochner integral evaluation along `survivalQuantile μ`:
`∫ t in Ω, g (survivalFun μ t) = ∫ u in Ioo 0 1, q u * g u`. -/
theorem integral_comp_survivalFun_eq_integral_quantile_deriv {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ t in {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1}, g (survivalFun μ t) =
      ∫ u in Set.Ioo (0 : ℝ) 1, q u * g u := by
  have hq_meas : AEMeasurable (fun u ↦ ENNReal.ofReal (q u))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (aestronglyMeasurable_of_hasDerivAt_survivalQuantile hderiv).aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ENNReal.ofReal (q u) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [← map_withDensity_survivalQuantile hqnn hderiv,
    integral_map (f := fun t : ℝ ↦ g (survivalFun μ t))
      (measurable_survivalQuantile μ).aemeasurable
      (hg.comp (measurable_survivalFun μ)).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hq_meas hlt]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hqnn u hu),
    survivalFun_survivalQuantile (Measure.continuous_cdf_of_noAtoms μ) hu.1 hu.2]

/-- Whole-line survival-functional integral via the dual quantile density function: whenever
`g` is measurable with `g 0 = g 1 = 0`,
`∫ t, g (survivalFun μ t) = ∫ u in Ioo 0 1, q u * g u`. -/
theorem integral_comp_survivalFun_univ_eq_integral_quantile_deriv {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u)
    {g : ℝ → ℝ} (hg : Measurable g) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ∫ t : ℝ, g (survivalFun μ t) = ∫ u in Set.Ioo (0 : ℝ) 1, q u * g u := by
  let Ω : Set ℝ := {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1}
  have hΩ_meas : MeasurableSet Ω := (measurable_survivalFun μ) measurableSet_Ioo
  have hcongr : (fun t : ℝ ↦ g (survivalFun μ t)) = Ω.indicator (fun t ↦ g (survivalFun μ t)) := by
    ext t; by_cases ht : t ∈ Ω
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      rcases (survivalFun_nonneg μ t).eq_or_lt with h0 | hpos
      · rw [← h0, hg0]
      · have h1 : survivalFun μ t = 1 := le_antisymm (survivalFun_le_one μ t)
          (not_lt.mp fun hlt ↦ ht ⟨hpos, hlt⟩)
        rw [h1, hg1]
  rw [hcongr, integral_indicator hΩ_meas]
  exact integral_comp_survivalFun_eq_integral_quantile_deriv hqnn hderiv hg

/-- Dual quantile-density integral for mean excess over a lower support endpoint `l`: for an
integrable atomless probability law `μ` with `μ (Iio l) = 0` and `∀ t > l, survivalFun μ t < 1`,
`(∫ x, x ∂μ) - l = ∫ u in Ioo 0 1, q u * u`. -/
theorem integral_sub_eq_integral_mul_quantile_deriv {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u)
    (hint : Integrable id μ) {l : ℝ} (hl : μ (Set.Iio l) = 0)
    (hSl : ∀ t > l, survivalFun μ t < 1) :
    (∫ x : ℝ, x ∂μ) - l = ∫ u in Set.Ioo (0 : ℝ) 1, q u * u := by
  let Ω : Set ℝ := {t : ℝ | 0 < survivalFun μ t ∧ survivalFun μ t < 1}
  have hSl_eq : survivalFun μ l = 1 :=
    survivalFun_eq_one_of_measure_Iic_eq_zero (by
      rw [← Set.Iio_union_right, measure_union_null_iff]
      exact ⟨hl, measure_singleton l⟩)
  have hΩ_sub : Ω ⊆ Set.Ioi l := fun t ht ↦ lt_of_not_ge fun hle ↦ by
    have h1 : survivalFun μ t = 1 :=
      le_antisymm (survivalFun_le_one μ t) (hSl_eq ▸ antitone_survivalFun μ hle)
    linarith [ht.2]
  have hΩ_meas : MeasurableSet Ω := (measurable_survivalFun μ) measurableSet_Ioo
  have hcongr : ∫ t in Set.Ioi l, survivalFun μ t = ∫ t in Ω, survivalFun μ t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator hΩ_meas]
    congr 1; ext t; by_cases ht : t ∈ Ω
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hΩ_sub ht)]
    · rw [Set.indicator_of_notMem ht]
      by_cases htl : t ∈ Set.Ioi l
      · rw [Set.indicator_of_mem htl]
        exact le_antisymm (not_lt.mp fun hp ↦ ht ⟨hp, hSl t htl⟩) (survivalFun_nonneg μ t)
      · rw [Set.indicator_of_notMem htl]
  rw [integral_sub_eq_integral_survivalFun_Ioi hint hl, hcongr]
  exact integral_comp_survivalFun_eq_integral_quantile_deriv hqnn hderiv measurable_id

/-- Dual quantile-density formula for the copula-distorted Gini mean difference on equal marginals:
`copulaGiniMeanDiff C μ μ = ∫ u in Ioo 0 1, q u * (2 * u - 2 * C.cdf u u)`. -/
theorem copulaGiniMeanDiff_eq_integral_quantile_deriv (C : Copula) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u) :
    copulaGiniMeanDiff C μ μ =
      ∫ u in Set.Ioo (0 : ℝ) 1, q u * (2 * u - 2 * C.cdf u u) := by
  let g : ℝ → ℝ := fun u ↦ 2 * u - 2 * C.cdf u u
  have hg_meas : Measurable g :=
    (measurable_const.mul measurable_id).sub
      (measurable_const.mul (C.continuous_uncurry_cdf.measurable.comp
        (measurable_id.prodMk measurable_id)))
  have hg0 : g 0 = 0 := by simp only [g, C.cdf_of_nonpos_left le_rfl 0, mul_zero, sub_zero]
  have hg1 : g 1 = 0 := by
    dsimp only [g]
    rw [C.cdf_of_mem_Icc ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩,
      (show (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : unitInterval) = 1 from rfl), C.one_one]; ring
  rw [copulaGiniMeanDiff_def]
  have heq : copulaGiniMeanDiffIntegrand C μ μ = fun t ↦ g (survivalFun μ t) := by
    ext t; dsimp only [g]; rw [copulaGiniMeanDiffIntegrand_def]; ring
  rw [heq]
  exact integral_comp_survivalFun_univ_eq_integral_quantile_deriv hqnn hderiv hg_meas hg0 hg1

/-- Dual quantile-density formula for the classical Gini mean difference:
`giniMeanDiff μ = 2 * ∫ u in Ioo 0 1, q u * (u * (1 - u))`. -/
theorem giniMeanDiff_eq_integral_quantile_deriv {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {q : ℝ → ℝ}
    (hqnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ q u)
    (hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (survivalQuantile μ) (-q u) u) :
    giniMeanDiff μ = 2 * ∫ u in Set.Ioo (0 : ℝ) 1, q u * (u * (1 - u)) := by
  rw [← copulaGiniMeanDiff_indep_self,
    copulaGiniMeanDiff_eq_integral_quantile_deriv Copula.indep hqnn hderiv,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [Copula.cdf_of_mem_Icc Copula.indep (Set.Ioo_subset_Icc_self hu) (Set.Ioo_subset_Icc_self hu),
    Copula.indep_apply]
  dsimp only; ring

private lemma integral_Ioo_zero_half_one_sub (g : ℝ → ℝ) :
    ∫ u in Set.Ioo (0 : ℝ) (1 / 2), g (1 - u) = ∫ u in Set.Ioo (1 / 2 : ℝ) 1, g u := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_sub_left_eq_self
      (fun v ↦ (Set.Ioo (1 / 2 : ℝ) 1).indicator g v) volume (1 : ℝ)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)
  · have h1u : 1 - u ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem h1u]
  · have h1u : 1 - u ∉ Set.Ioo (1 / 2 : ℝ) 1 :=
      fun hm ↦ hu ⟨by linarith [hm.2], by linarith [hm.1]⟩
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem h1u]

/-- Symmetry fold of an integrable function on `(0, 1)` onto `(0, 1/2)`:
`∫ u in Ioo 0 1, f u = ∫ u in Ioo 0 (1 / 2), (f u + f (1 - u))`. -/
theorem integral_Ioo_zero_one_eq_Ioo_zero_half {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1)) :
    ∫ u in Set.Ioo (0 : ℝ) 1, f u = ∫ u in Set.Ioo (0 : ℝ) (1 / 2), (f u + f (1 - u)) := by
  have h12 : IntegrableOn f (Set.Ioo (0 : ℝ) (1 / 2)) :=
    hf.mono_set (Set.Ioo_subset_Ioo_right (by norm_num))
  have h21 : IntegrableOn f (Set.Ioo (1 / 2 : ℝ) 1) :=
    hf.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))
  have hsplit : (Set.Ioo (0 : ℝ) 1) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 : Set ℝ) := by
    refine Filter.eventuallyEqSet_iff.mpr (Filter.eventually_of_mem
      ((Set.countable_singleton (1 / 2 : ℝ)).ae_notMem volume) fun u hu ↦ ?_)
    simp only [mem_Ioo, mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨h0, h1⟩
      rcases lt_trichotomy u (1 / 2 : ℝ) with hlt | heq | hgt
      · exact Or.inl ⟨h0, hlt⟩
      · exact absurd heq hu
      · exact Or.inr ⟨hgt, h1⟩
    · rintro (⟨h0, h2⟩ | ⟨h2, h1⟩) <;> exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  have hsym : IntegrableOn (fun u : ℝ ↦ f (1 - u)) (Set.Ioo (0 : ℝ) (1 / 2)) := by
    have heq : (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun u ↦ f (1 - u)) =
        fun u ↦ (Set.Ioo (1 / 2 : ℝ) 1).indicator f (1 - u) := by
      ext u; by_cases hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)
      · have h1u : 1 - u ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem h1u]
      · have h1u : 1 - u ∉ Set.Ioo (1 / 2 : ℝ) 1 :=
          fun hm ↦ hu ⟨by linarith [hm.2], by linarith [hm.1]⟩
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem h1u]
    have h21' : Integrable ((Set.Ioo (1 / 2 : ℝ) 1).indicator f) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr h21
    rw [← integrable_indicator_iff measurableSet_Ioo, heq]
    exact h21'.comp_sub_left 1
  rw [setIntegral_congr_set hsplit, setIntegral_union hdisj measurableSet_Ioo h12 h21,
    ← integral_Ioo_zero_half_one_sub f, integral_add h12 hsym]

/-- Symmetry fold of an integrable function on `(0, 1)` onto `(1/2, 1)`:
`∫ u in Ioo 0 1, f u = ∫ u in Ioo (1 / 2) 1, (f u + f (1 - u))`. -/
theorem integral_Ioo_zero_one_eq_Ioo_half_one {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1)) :
    ∫ u in Set.Ioo (0 : ℝ) 1, f u = ∫ u in Set.Ioo (1 / 2 : ℝ) 1, (f u + f (1 - u)) := by
  rw [integral_Ioo_zero_one_eq_Ioo_zero_half hf,
    ← integral_Ioo_zero_half_one_sub (fun w ↦ f w + f (1 - w))]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [sub_sub_cancel, add_comm]

end SurvivalQuantileDensity

end ProbabilityTheory
