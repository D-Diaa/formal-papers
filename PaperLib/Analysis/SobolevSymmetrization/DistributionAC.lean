/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.CoareaDistribution
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian

/-!
# Absolute Continuity of the Distribution Function Under Non-Flatness

This module establishes the Brothers–Ziemer characterization of local absolute continuity of the
distribution function `μ_u(t) = |{x ∈ Ω : |u(x)| > t}|` for `u ∈ W^{1,p}_0(Ω)` (`0 < n`,
`1 < p < ∞`) on bounded open subsets `Ω ⊆ ℝⁿ`:

1. **Distribution absolute-continuity equivalence on `(0, M₀)`**: `μ_u` is absolutely continuous
   on every compact subinterval `[a, b] ⊆ (0, M₀)` if and only if the flat-gradient set of the
   Schwarz symmetrization `{x ∈ Ω* | ∇u*(x) = 0 ∧ 0 < u*(x) < M₀}` has Lebesgue measure zero.
2. **Essential-supremum specialization**: equivalence in `ℝ≥0∞` for `‖u‖_{L^∞(Ω)} ∈ [0, ∞]`
   (handling both bounded and unbounded `W^{1,p}_0` functions when `1 < p ≤ n`).
3. **Witness (under standard Lean axioms)**: explicit verification on the planar unit-disk torsion
   stress
   function on `(0, 1 / 4)`.

## Main declarations

* `SobolevSymmetrization.absolutelyContinuousOnInterval_distributionFun_iff_flat_null`;
* `SobolevSymmetrization.absolutelyContinuousOnInterval_distributionFun_iff_flat_null_essSup`;
* `SobolevSymmetrization.exists_distributionFun_absolutelyContinuous_witness`.
-/

public section

noncomputable section

namespace SobolevSymmetrization

open Bornology Filter _root_.MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization Set
  TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Stieltjes Pushforward and Radial Pullback Helpers -/

section Helpers

private lemma ae_Ioo_of_forall_div_nat {R : ℝ} {P : ℝ → Prop}
    (h : ∀ k : ℕ, ∀ᵐ r ∂volume.restrict (Ioo (R / ((k : ℝ) + 2)) R), P r) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), P r := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  have hsub : {r : ℝ | ¬ P r} ∩ Ioo 0 R ⊆
      ⋃ k : ℕ, {r : ℝ | ¬ P r} ∩ Ioo (R / ((k : ℝ) + 2)) R := by
    rintro r ⟨hrP, hr0, hrR⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (R / r)
    refine mem_iUnion.2 ⟨k, hrP, ?_, hrR⟩
    rw [div_lt_iff₀ hr0] at hk
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hr0]
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  have hk := h k
  rwa [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hk

private lemma stieltjes_pushforward_neg_distributionFun {n : ℕ}
    {Ωs : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΩs_bdd : IsBounded (Ωs : Set (EuclideanSpace ℝ (Fin n))))
    (uStar : W1p0 volume Ωs p)
    {g_mk : EuclideanSpace ℝ (Fin n) → ℝ} (hg_m : Measurable g_mk)
    (hg_ae : W1p.value (uStar : W1p volume Ωs p) =ᵐ[volume.restrict (Ωs : Set _)] g_mk) :
    let E := EuclideanSpace ℝ (Fin n)
    let μs := distributionFun (volume.restrict (Ωs : Set E)) (W1p.value (uStar : W1p volume Ωs p))
    let ν : Measure ℝ := (volume.restrict (Ωs : Set E)).map (fun x ↦ |g_mk x|)
    IsFiniteMeasure ν ∧
      (∀ {a b : ℝ}, a ≤ b → ν (Ioc a b) = ENNReal.ofReal (μs a - μs b)) ∧
      ((fun t ↦ -deriv μs t) =ᵐ[volume] fun t ↦ (ν.rnDeriv volume t).toReal) := by
  intro E μs ν
  have : IsFiniteMeasure (volume.restrict (Ωs : Set E)) :=
    isFiniteMeasure_restrict.2 hΩs_bdd.measure_lt_top.ne
  have hg_abs_m : Measurable (fun x ↦ |g_mk x|) := continuous_abs.measurable.comp hg_m
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (volume.restrict (Ωs : Set E)) _
  have hν_Ioc : ∀ {a b : ℝ}, a ≤ b → ν (Ioc a b) = ENNReal.ofReal (μs a - μs b) :=
    fun {a b} hab ↦ by
      rw [Measure.map_apply hg_abs_m measurableSet_Ioc,
        Measure.restrict_apply' Ωs.isOpen.measurableSet]
      have hset : (fun x ↦ |g_mk x|) ⁻¹' Ioc a b ∩ (Ωs : Set E) =
          {x ∈ (Ωs : Set E) | a < |g_mk x| ∧ |g_mk x| ≤ b} := by
        ext x; exact and_comm
      rw [hset, measure_congr (ae_eq_set_sep_of_ae_eq hg_ae.symm
        (fun r ↦ a < |r| ∧ |r| ≤ b))]
      have hshell := measureReal_shell_abs_eq hΩs_bdd uStar hab
      have hfin : volume {x ∈ (Ωs : Set E) |
          a < |W1p.value (uStar : W1p volume Ωs p) x| ∧
          |W1p.value (uStar : W1p volume Ωs p) x| ≤ b} ≠ ∞ :=
        ((measure_mono (sep_subset _ _)).trans_lt hΩs_bdd.measure_lt_top).ne
      rw [← ENNReal.ofReal_toReal hfin, ← Measure.real_def, hshell]
  have hanti : Monotone (fun t ↦ -μs t) :=
    fun _ _ hle ↦ neg_le_neg (antitone_distributionFun _ _ hle)
  let M : Measure ℝ := hanti.stieltjesFunction.measure
  have hst_apply : ⇑hanti.stieltjesFunction = fun t ↦ -μs t := by
    ext t; exact (continuousWithinAt_distributionFun_Ici _ _ t).neg.rightLim_eq
  have hM_eq_ν : M = ν := by
    refine Measure.ext_of_Ioc M ν fun a b hab ↦ ?_
    rw [hanti.stieltjesFunction.measure_Ioc, hst_apply, hν_Ioc hab.le]
    congr 1; ring
  have hderiv_ae : (fun t ↦ -deriv μs t) =ᵐ[volume] fun t ↦ (ν.rnDeriv volume t).toReal := by
    have hM_eq' : M.rnDeriv volume = ν.rnDeriv volume := by rw [hM_eq_ν]
    have hst_rn : ∀ᵐ t ∂volume, HasDerivAt μs (-(M.rnDeriv volume t).toReal) t := by
      filter_upwards [hanti.stieltjesFunction.ae_hasDerivAt] with t ht
      have ht' : HasDerivAt (fun s ↦ -μs s) ((M.rnDeriv volume t).toReal) t := by
        simpa only [hst_apply] using ht
      simpa only [neg_neg] using ht'.fun_neg
    filter_upwards [hst_rn] with t ht
    rw [ht.deriv, neg_neg, hM_eq']
  exact ⟨hν_fin, hν_Ioc, hderiv_ae⟩

private lemma radial_deriv_zero_ae_on_null_preimage {a R : ℝ} (ha : 0 < a)
    {v g' : ℝ → ℝ} (hv_meas : Measurable v) (hg'_meas : Measurable g')
    (hv_cont : ContinuousOn v (Ioi 0))
    (hg'_Ioo : IntegrableOn g' (Ioo a R) volume)
    (hftc : ∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s)
    (hderiv_ae : ∀ᵐ r ∂volume.restrict (Ioo a R), HasDerivAt v (g' r) r ∧ g' r ≤ 0)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_zero : volume A = 0) :
    ∀ᵐ r ∂volume.restrict (Ioo a R), v r ∈ A → g' r = 0 := by
  let ρ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (max (-g' r) 0)
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp (hg'_meas.neg.max measurable_const)
  let μ₀ : Measure ℝ := (volume.restrict (Ioo a R)).withDensity ρ
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine lt_of_le_of_lt ?_ hg'_Ioo.2
    refine setLIntegral_mono' measurableSet_Ioo fun r _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
  let σ : Measure ℝ := μ₀.map v
  have hσ_le : σ ≤ volume := by
    refine measure_le_volume_of_Ioc_le fun α β _ ↦ ?_
    rw [Measure.map_apply hv_meas measurableSet_Ioc]
    let S : Set ℝ := Ioo a R ∩ v ⁻¹' Ioc α β
    have hμ₀_S : μ₀ (v ⁻¹' Ioc α β) = ∫⁻ r in S, ρ r := by
      rw [withDensity_apply _ (hv_meas measurableSet_Ioc),
        Measure.restrict_restrict (hv_meas measurableSet_Ioc), inter_comm]
    rw [hμ₀_S]
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · simp [hS_empty]
    have hS_sub : S ⊆ Icc a R := inter_subset_left.trans Ioo_subset_Icc_self
    let c := sInf S
    let d := sSup S
    have hc_mem : c ∈ Icc a R := ⟨le_csInf hS_ne fun r hr ↦ (hS_sub hr).1,
      (csInf_le ⟨a, fun _ hr ↦ (hS_sub hr).1⟩ hS_ne.some_mem).trans (hS_sub hS_ne.some_mem).2⟩
    have hd_mem : d ∈ Icc a R := ⟨(hS_sub hS_ne.some_mem).1.trans
      (le_csSup ⟨R, fun _ hr ↦ (hS_sub hr).2⟩ hS_ne.some_mem),
      csSup_le hS_ne fun r hr ↦ (hS_sub hr).2⟩
    have hcd : c ≤ d := (csInf_le ⟨a, fun _ hr ↦ (hS_sub hr).1⟩ hS_ne.some_mem).trans
      (le_csSup ⟨R, fun _ hr ↦ (hS_sub hr).2⟩ hS_ne.some_mem)
    have hS_Icc : S ⊆ Icc c d := fun r hr ↦
      ⟨csInf_le ⟨a, fun _ h ↦ (hS_sub h).1⟩ hr, le_csSup ⟨R, fun _ h ↦ (hS_sub h).2⟩ hr⟩
    have hvc_le : v c ≤ β := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
        (hv_cont c (ha.trans_le hc_mem.1)) ε hε
      obtain ⟨r, hrS, hrc⟩ := Real.lt_sInf_add_pos hS_ne hδ_pos
      have hcr : c ≤ r := csInf_le ⟨a, fun _ h ↦ (hS_sub h).1⟩ hrS
      have hdist : dist r c < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hcr)]; linarith
      have hvr := hδ (ha.trans hrS.1.1) hdist
      rw [Real.dist_eq] at hvr
      linarith [(abs_lt.1 hvr).1, hrS.2.2]
    have hα_le_vd : α ≤ v d := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1
        (hv_cont d (ha.trans_le hd_mem.1)) ε hε
      obtain ⟨r, hrS, hdr⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self d hδ_pos)
      have hrd : r ≤ d := le_csSup ⟨R, fun _ h ↦ (hS_sub h).2⟩ hrS
      have hdist : dist r d < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hrd)]; linarith
      have hvd := hδ (ha.trans hrS.1.1) hdist
      rw [Real.dist_eq] at hvd
      linarith [(abs_lt.1 hvd).2, hrS.2.1]
    have hg'_Ioc : IntegrableOn g' (Ioc c d) volume :=
      (hg'_Ioo.mono_set (Ioo_subset_Ioo hc_mem.1 hd_mem.2)).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hg'_max_int : IntegrableOn (fun r ↦ max (-g' r) 0) (Ioc c d) volume :=
      hg'_Ioc.norm.mono' (hg'_meas.neg.max measurable_const).aestronglyMeasurable
        (.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
          exact max_le (neg_le_abs _) (abs_nonneg _))
    have hint_cd : ∫ r in Ioc c d, max (-g' r) 0 ≤ β - α := by
      have hneg_ae : (fun r ↦ max (-g' r) 0) =ᵐ[volume.restrict (Ioc c d)] (fun r ↦ -g' r) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo hc_mem.1 hd_mem.2) hderiv_ae] with r hr
        exact max_eq_left (neg_nonneg.2 hr.2)
      rw [integral_congr_ae hneg_ae, ← intervalIntegral.integral_of_le hcd,
        intervalIntegral.integral_neg, hftc c hc_mem d hd_mem, neg_sub]
      linarith
    calc ∫⁻ r in S, ρ r
        ≤ ∫⁻ r in Icc c d, ρ r := lintegral_mono_set hS_Icc
      _ = ∫⁻ r in Ioc c d, ρ r := setLIntegral_congr Ioc_ae_eq_Icc.symm
      _ = ENNReal.ofReal (∫ r in Ioc c d, max (-g' r) 0) :=
          (ofReal_integral_eq_lintegral_ofReal hg'_max_int
            (.of_forall fun _ ↦ le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (β - α) := ENNReal.ofReal_le_ofReal hint_cd
      _ = volume (Ioc α β) := Real.volume_Ioc.symm
  have hA_null : μ₀ (v ⁻¹' A) = 0 := by
    have h : σ A ≤ volume A := hσ_le A
    rw [hA_zero, nonpos_iff_eq_zero] at h
    rwa [Measure.map_apply hv_meas hA_meas] at h
  rw [withDensity_apply _ (hv_meas hA_meas),
    setLIntegral_eq_zero_iff' (hv_meas hA_meas) hρ_meas.aemeasurable] at hA_null
  filter_upwards [hA_null, hderiv_ae] with r hr ⟨_, hg_np⟩ hvA
  have hρ0 := hr hvA
  dsimp only [ρ] at hρ0
  rw [ENNReal.ofReal_eq_zero] at hρ0
  linarith [le_max_left (-g' r) 0]

end Helpers

/-! ### 2. Brothers–Ziemer Distribution Absolute-Continuity Equivalence -/

section DistributionAC

private lemma acOnInterval_of_restrict_ac {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {g_mk : EuclideanSpace ℝ (Fin n) → ℝ} (hg_m : Measurable g_mk)
    (hg_ae : W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p)
      =ᵐ[volume.restrict (symmetrizedBallOpens volume Ω : Set _)] g_mk)
    {M₀ : ℝ}
    (hac : ((volume.restrict (symmetrizedBallOpens volume Ω :
        Set (EuclideanSpace ℝ (Fin n)))).map (fun x ↦ |g_mk x|)).restrict (Ioo 0 M₀) ≪ volume) :
    ∀ a b : ℝ, 0 < a → a ≤ b → b < M₀ →
      AbsolutelyContinuousOnInterval
        (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p))) a b := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω p))
  let μs := distributionFun (volume.restrict (Ωs : Set E)) (W1p.value (uStar : W1p volume Ωs p))
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ωs : Set E)) :=
    isFiniteMeasure_restrict.2 hΩs_bdd.measure_lt_top.ne
  let ν : Measure ℝ := (volume.restrict (Ωs : Set E)).map (fun x ↦ |g_mk x|)
  obtain ⟨hν_fin, hν_Ioc, hderiv_ae⟩ :=
    stieltjes_pushforward_neg_distributionFun hΩs_bdd uStar hg_m hg_ae
  change ν.restrict (Ioo 0 M₀) ≪ volume at hac
  intro a b ha hab hb
  have hd_int : Integrable (fun t ↦ -deriv μs t) volume :=
    integrable_neg_deriv_distributionFun hΩs_bdd uStar
  have hprim_ac : AbsolutelyContinuousOnInterval
      (fun x ↦ μs a - ∫ t in a..x, -deriv μs t) a b :=
    (LipschitzWith.const (μs a)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (hd_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  refine hprim_ac.congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  have hx_nn : 0 ≤ x := ha.le.trans hx.1
  have hsub_Ioo : Ioc a x ⊆ Ioo 0 M₀ := fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans_lt (hx.2.trans_lt hb)⟩
  have hwd_eq := Measure.withDensity_rnDeriv_eq (ν.restrict (Ioo 0 M₀)) volume hac
  have hIoc_eq : ν (Ioc a x) = ∫⁻ t in Ioc a x, ν.rnDeriv volume t := by
    have h1 : (ν.restrict (Ioo 0 M₀)) (Ioc a x) = ν (Ioc a x) := by
      rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 hsub_Ioo]
    rw [← h1, ← hwd_eq, withDensity_apply _ measurableSet_Ioc]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [Measure.rnDeriv_restrict ν volume measurableSet_Ioo] with t ht htI
    rw [ht, indicator_of_mem (hsub_Ioo htI)]
  have hlint_eq : ENNReal.ofReal (∫ t in Ioc a x, -deriv μs t) =
      ∫⁻ t in Ioc a x, ν.rnDeriv volume t := by
    rw [ofReal_integral_eq_lintegral_ofReal hd_int.integrableOn
      (.of_forall fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩs_bdd uStar t))]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [hderiv_ae, Measure.rnDeriv_ne_top ν volume] with t ht hnt _
    rw [ht, ENNReal.ofReal_toReal hnt]
  have hdiff_nn : 0 ≤ μs a - μs x := sub_nonneg.2 (antitone_distributionFun _ _ hx.1)
  have hint_nn : 0 ≤ ∫ t in Ioc a x, -deriv μs t :=
    setIntegral_nonneg measurableSet_Ioc
      fun t _ ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩs_bdd uStar t)
  have hofReal_eq : ENNReal.ofReal (μs a - μs x) = ENNReal.ofReal (∫ t in Ioc a x, -deriv μs t) :=
    (hν_Ioc hx.1).symm.trans (hIoc_eq.trans hlint_eq.symm)
  have hreal_eq : μs a - μs x = ∫ t in a..x, -deriv μs t := by
    have h0 := congrArg ENNReal.toReal hofReal_eq
    rwa [ENNReal.toReal_ofReal hdiff_nn, ENNReal.toReal_ofReal hint_nn,
      ← intervalIntegral.integral_of_le hx.1] at h0
  have hμ_eq : μu x = μs x :=
    (distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hx_nn).symm
  dsimp only [μu] at hμ_eq ⊢
  linarith

private lemma restrict_ac_of_acOnInterval {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p)
    {g_mk : EuclideanSpace ℝ (Fin n) → ℝ} (hg_m : Measurable g_mk)
    (hg_ae : W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) p)
      =ᵐ[volume.restrict (symmetrizedBallOpens volume Ω : Set _)] g_mk)
    {M₀ : ℝ} (hM₀_pos : 0 < M₀)
    (hlhs : ∀ a b : ℝ, 0 < a → a ≤ b → b < M₀ →
      AbsolutelyContinuousOnInterval
        (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (W1p.value (u : W1p volume Ω p))) a b) :
    ((volume.restrict (symmetrizedBallOpens volume Ω :
        Set (EuclideanSpace ℝ (Fin n)))).map (fun x ↦ |g_mk x|)).restrict (Ioo 0 M₀) ≪ volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  let μs := distributionFun (volume.restrict (Ωs : Set E)) (W1p.value (uStar : W1p volume Ωs p))
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  let ν : Measure ℝ := (volume.restrict (Ωs : Set E)).map (fun x ↦ |g_mk x|)
  obtain ⟨hν_fin, hν_Ioc, hderiv_ae⟩ :=
    stieltjes_pushforward_neg_distributionFun hΩs_bdd uStar hg_m hg_ae
  refine Measure.AbsolutelyContinuous.mk fun B hB_meas hB_vol ↦ ?_
  rw [Measure.restrict_apply hB_meas]
  have hsub_Exhaust : B ∩ Ioo 0 M₀ ⊆
      ⋃ k : ℕ, Ioc (M₀ / ((k : ℝ) + 2)) (M₀ - M₀ / ((k : ℝ) + 2)) ∩ B := by
    rintro t ⟨htB, ht0, htM⟩
    let δ := min (t / 2) (M₀ - t)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := exists_nat_gt (M₀ / δ)
    have hstep : M₀ / ((k : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ hδ_pos] at hk
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hδ_pos]
    exact mem_iUnion.2 ⟨k, ⟨by linarith [min_le_left (t / 2) (M₀ - t)],
      by linarith [min_le_right (t / 2) (M₀ - t)]⟩, htB⟩
  refine measure_mono_null hsub_Exhaust (measure_iUnion_null fun k ↦ ?_)
  let a' := M₀ / ((k : ℝ) + 2)
  let b' := M₀ - M₀ / ((k : ℝ) + 2)
  have ha' : 0 < a' := div_pos hM₀_pos (by positivity)
  have ha'_half : a' ≤ M₀ / 2 := by
    dsimp only [a']
    exact div_le_div_of_nonneg_left hM₀_pos.le (by positivity) (by linarith)
  have hab' : a' ≤ b' := by dsimp only [b']; linarith
  have hb' : b' < M₀ := sub_lt_self M₀ ha'
  have hac_s : AbsolutelyContinuousOnInterval μs a' b' := by
    refine (hlhs a' b' ha' hab' hb').congr fun x hx ↦ ?_
    rw [uIcc_of_le hab'] at hx
    exact (distributionFun_schwarzSymmetrization_eq_of_nonneg
      hp1 hp_top hΩ u (ha'.le.trans hx.1)).symm
  have hftc := hac_s.integral_deriv_eq_sub
  have hint_eq : ∫ t in Ioc a' b', -deriv μs t = μs a' - μs b' := by
    rw [← intervalIntegral.integral_of_le hab', intervalIntegral.integral_neg, hftc, neg_sub]
  let W : Measure ℝ := volume.withDensity (ν.rnDeriv volume)
  have hW_Ioc : W (Ioc a' b') = ν (Ioc a' b') := by
    have hd_int : IntegrableOn (fun t ↦ -deriv μs t) (Ioc a' b') volume :=
      (integrable_neg_deriv_distributionFun hΩs_bdd uStar).integrableOn
    rw [withDensity_apply _ measurableSet_Ioc, hν_Ioc hab', ← hint_eq,
      ofReal_integral_eq_lintegral_ofReal hd_int
        (.of_forall fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩs_bdd uStar t))]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [hderiv_ae, Measure.rnDeriv_ne_top ν volume] with t ht hnt _
    rw [ht, ENNReal.ofReal_toReal hnt]
  have hW_null : W (Ioc a' b' ∩ B) = 0 :=
    withDensity_absolutelyContinuous volume (ν.rnDeriv volume)
      (measure_mono_null inter_subset_right hB_vol)
  have hW_le : W (Ioc a' b' \ B) ≤ ν (Ioc a' b' \ B) :=
    Measure.withDensity_rnDeriv_le ν volume _
  have hsplit_W := measure_inter_add_sdiff (μ := W) (Ioc a' b') hB_meas
  have hsplit_ν := measure_inter_add_sdiff (μ := ν) (Ioc a' b') hB_meas
  have hadd_le : ν (Ioc a' b' ∩ B) + ν (Ioc a' b' \ B) ≤ 0 + ν (Ioc a' b' \ B) := by
    rw [zero_add, hsplit_ν, ← hW_Ioc, ← hsplit_W, hW_null, zero_add]
    exact hW_le
  exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_right (measure_ne_top ν _)).1 hadd_le)

private lemma flat_null_of_restrict_ac {n : ℕ} (hn : 0 < n)
    {Ωs : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (uStar : W1p0 volume Ωs p) {R M₀ : ℝ}
    (hΩs_ball : (Ωs : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    {g_mk : EuclideanSpace ℝ (Fin n) → ℝ} (hg_m : Measurable g_mk)
    (hg_ae : W1p.value (uStar : W1p volume Ωs p) =ᵐ[volume.restrict (Ωs : Set _)] g_mk)
    {v g' : ℝ → ℝ} (hv_nn : ∀ r, 0 ≤ v r)
    (huStar_v : ⇑(W1p.value (uStar : W1p volume Ωs p))
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ v ‖x‖)
    (hgrad_ae : ⇑(W1p.gradient (uStar : W1p volume Ωs p))
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ (g' ‖x‖ / ‖x‖) • x)
    (hderiv_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasDerivAt v (g' r) r)
    (hac : ((volume.restrict (Ωs : Set (EuclideanSpace ℝ (Fin n)))).map
      (fun x ↦ |g_mk x|)).restrict (Ioo 0 M₀) ≪ volume) :
    volume {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
      0 < W1p.value (uStar : W1p volume Ωs p) x ∧
      W1p.value (uStar : W1p volume Ωs p) x < M₀} = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hg_abs_m : Measurable (fun x ↦ |g_mk x|) := continuous_abs.measurable.comp hg_m
  let S₀ : Set ℝ := {r ∈ Ioo 0 R | HasDerivAt v 0 r}
  have hvS₀ : volume (v '' S₀) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ ↦ ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))
      (fun r hr ↦ hr.2.hasDerivWithinAt.hasFDerivWithinAt) (fun _ _ ↦ ?_)
    simp
  obtain ⟨Z, hsubZ, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null hvS₀
  have hνZ : ((volume.restrict (Ωs : Set E)).map (fun x ↦ |g_mk x|)) (Z ∩ Ioo 0 M₀) = 0 := by
    have h1 := hac (hZ_zero : volume Z = 0)
    rwa [Measure.restrict_apply hZ_meas] at h1
  have hpreZ : volume {x ∈ (Ωs : Set E) | |g_mk x| ∈ Z ∩ Ioo 0 M₀} = 0 := by
    rw [Measure.map_apply hg_abs_m (hZ_meas.inter measurableSet_Ioo),
      Measure.restrict_apply' Ωs.isOpen.measurableSet] at hνZ
    have hset : (fun x ↦ |g_mk x|) ⁻¹' (Z ∩ Ioo 0 M₀) ∩ (Ωs : Set E) =
        {x ∈ (Ωs : Set E) | |g_mk x| ∈ Z ∩ Ioo 0 M₀} := by
      ext x; exact and_comm
    rwa [← hset]
  have hball_deriv := ae_ball_of_ae_Ioo hn R hderiv_Ioo
  have hsub_ae : {x ∈ (Ωs : Set E) |
        W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
        0 < W1p.value (uStar : W1p volume Ωs p) x ∧
        W1p.value (uStar : W1p volume Ωs p) x < M₀} ≤ᵐ[volume]
      {x ∈ (Ωs : Set E) | |g_mk x| ∈ Z ∩ Ioo 0 M₀} := by
    filter_upwards [(ae_restrict_iff' Ωs.isOpen.measurableSet).1 hg_ae,
      (ae_restrict_iff' measurableSet_ball).1 huStar_v,
      (ae_restrict_iff' measurableSet_ball).1 hgrad_ae,
      (ae_restrict_iff' measurableSet_ball).1 hball_deriv]
      with x hxg hxv hxgrad hxd hxF
    have hxB : x ∈ ball (0 : E) R := hΩs_ball ▸ hxF.1
    obtain ⟨hx0, hdv⟩ := hxd hxB
    have hsmul : (g' ‖x‖ / ‖x‖) • x = 0 := (hxgrad hxB).symm.trans hxF.2.1
    have hg0 : g' ‖x‖ = 0 :=
      (div_eq_zero_iff.1 ((smul_eq_zero.1 hsmul).resolve_right hx0)).resolve_right
        (norm_ne_zero_iff.2 hx0)
    have hxS₀ : ‖x‖ ∈ S₀ := ⟨⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hxB⟩, hg0 ▸ hdv⟩
    have hval_eq : |g_mk x| = v ‖x‖ := by
      rw [← hxg hxF.1, hxv hxB, abs_of_nonneg (hv_nn ‖x‖)]
    refine ⟨hxF.1, ?_⟩
    rw [hval_eq]
    exact ⟨hsubZ ⟨‖x‖, hxS₀, rfl⟩, hxv hxB ▸ hxF.2.2.1, hxv hxB ▸ hxF.2.2.2⟩
  exact le_antisymm ((measure_mono_ae hsub_ae).trans_eq hpreZ) zero_le

private lemma restrict_ac_of_flat_null {n : ℕ} (hn : 0 < n)
    {Ωs : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (uStar : W1p0 volume Ωs p) {R M₀ : ℝ} (hR_pos : 0 < R)
    (hΩs_ball : (Ωs : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    {g_mk : EuclideanSpace ℝ (Fin n) → ℝ} (hg_m : Measurable g_mk)
    (hg_ae : W1p.value (uStar : W1p volume Ωs p) =ᵐ[volume.restrict (Ωs : Set _)] g_mk)
    {v g' : ℝ → ℝ} (hv_meas : Measurable v) (hg'_meas : Measurable g')
    (hv_cont : ContinuousOn v (Ioi 0)) (hv_nn : ∀ r, 0 ≤ v r)
    (huStar_v : ⇑(W1p.value (uStar : W1p volume Ωs p))
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ v ‖x‖)
    (hgrad_ae : ⇑(W1p.gradient (uStar : W1p volume Ωs p))
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) R)] fun x ↦ (g' ‖x‖ / ‖x‖) • x)
    (hg'_prop : ∀ a : ℝ, 0 < a → a < R →
      IntegrableOn g' (Ioo a (R + 1)) volume ∧
      (∀ s ∈ Icc a R, ∀ t ∈ Icc a R, ∫ r in s..t, g' r = v t - v s) ∧
      ∀ᵐ r ∂volume.restrict (Ioo a R), HasDerivAt v (g' r) r ∧ g' r ≤ 0)
    (hflat : volume {x ∈ (Ωs : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
      0 < W1p.value (uStar : W1p volume Ωs p) x ∧
      W1p.value (uStar : W1p volume Ωs p) x < M₀} = 0) :
    ((volume.restrict (Ωs : Set (EuclideanSpace ℝ (Fin n)))).map
      (fun x ↦ |g_mk x|)).restrict (Ioo 0 M₀) ≪ volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hg_abs_m : Measurable (fun x ↦ |g_mk x|) := continuous_abs.measurable.comp hg_m
  refine Measure.AbsolutelyContinuous.mk fun B hB_meas hB_vol ↦ ?_
  let A := B ∩ Ioo 0 M₀
  have hA_meas : MeasurableSet A := hB_meas.inter measurableSet_Ioo
  have hA_vol : volume A = 0 := measure_mono_null inter_subset_left hB_vol
  rw [Measure.restrict_apply hB_meas, Measure.map_apply hg_abs_m hA_meas,
    Measure.restrict_apply' Ωs.isOpen.measurableSet]
  have hA_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 R), v r ∈ A → g' r = 0 := by
    refine ae_Ioo_of_forall_div_nat fun k ↦ ?_
    have hk_pos : 0 < R / ((k : ℝ) + 2) := div_pos hR_pos (by positivity)
    have hk_lt : R / ((k : ℝ) + 2) < R := div_lt_self hR_pos (by linarith)
    obtain ⟨hg'_int, hftc, hderiv_ae⟩ := hg'_prop _ hk_pos hk_lt
    exact radial_deriv_zero_ae_on_null_preimage hk_pos hv_meas hg'_meas hv_cont
      (hg'_int.mono_set (Ioo_subset_Ioo_right (by linarith))) hftc hderiv_ae hA_meas hA_vol
  have hball_A := ae_ball_of_ae_Ioo hn R hA_Ioo
  have hsub_ae : (fun x ↦ |g_mk x|) ⁻¹' A ∩ (Ωs : Set E) ≤ᵐ[volume]
      {x ∈ (Ωs : Set E) |
        W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
        0 < W1p.value (uStar : W1p volume Ωs p) x ∧
        W1p.value (uStar : W1p volume Ωs p) x < M₀} := by
    filter_upwards [(ae_restrict_iff' Ωs.isOpen.measurableSet).1 hg_ae,
      (ae_restrict_iff' measurableSet_ball).1 huStar_v,
      (ae_restrict_iff' measurableSet_ball).1 hgrad_ae,
      (ae_restrict_iff' measurableSet_ball).1 hball_A]
      with x hxg hxv hxgrad hxA ⟨hxpre, hxΩ⟩
    have hxB : x ∈ ball (0 : E) R := hΩs_ball ▸ hxΩ
    have hv_eq : v ‖x‖ = |g_mk x| := by
      rw [← hxg hxΩ, hxv hxB, abs_of_nonneg (hv_nn ‖x‖)]
    have hvA : v ‖x‖ ∈ A := hv_eq ▸ hxpre
    have hg0 : g' ‖x‖ = 0 := (hxA hxB).2 hvA
    have hgrad0 : W1p.gradient (uStar : W1p volume Ωs p) x = 0 := by
      rw [hxgrad hxB, hg0, zero_div, zero_smul]
    exact ⟨hxΩ, hgrad0, hxv hxB ▸ hvA.2.1, hxv hxB ▸ hvA.2.2⟩
  exact le_antisymm ((measure_mono_ae hsub_ae).trans_eq hflat) zero_le

/-- **Local absolute continuity of the distribution function vs. non-flatness of `u*`**: for
`0 < n`, `1 < p < ∞`, any bounded open `Ω ⊆ ℝⁿ`, `u ∈ W^{1,p}_0(Ω)`, and `M₀ : ℝ`, `μ_u` is
absolutely continuous on every compact subinterval `[a, b] ⊆ (0, M₀)` if and only if
`{x ∈ Ω* | ∇u*(x) = 0 ∧ 0 < u*(x) < M₀}` has Lebesgue measure zero. -/
theorem absolutelyContinuousOnInterval_distributionFun_iff_flat_null
    {n : ℕ} (hn : 0 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) (M₀ : ℝ) :
    (∀ a b : ℝ, 0 < a → a ≤ b → b < M₀ →
        AbsolutelyContinuousOnInterval
          (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (W1p.value (u : W1p volume Ω p))) a b) ↔
      volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
        0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
        W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x < M₀} = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance
  let Ωs := symmetrizedBallOpens volume Ω
  let uStar := W1p0.schwarzSymmetrization hΩ hp1 hp_top u
  rcases le_or_gt M₀ 0 with hM₀_np | hM₀_pos
  · refine ⟨fun _ ↦ ?_, fun _ a b ha hab hb ↦ absurd (ha.trans_le (hab.trans hb.le)) hM₀_np.not_gt⟩
    have hempty : {x ∈ (Ωs : Set E) |
        W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
        0 < W1p.value (uStar : W1p volume Ωs p) x ∧
        W1p.value (uStar : W1p volume Ωs p) x < M₀} = ∅ :=
      eq_empty_of_forall_notMem fun _ hx ↦ hM₀_np.not_gt (hx.2.2.1.trans hx.2.2.2)
    rw [hempty, measure_empty]
  let R := symmetrizedRadius volume (Ω : Set E)
  have hΩs_ball : (Ωs : Set E) = ball 0 R := by
    rw [coe_symmetrizedBallOpens, symmetrizedBall_eq_ball_symmetrizedRadius volume
      hΩ.measure_lt_top.ne]
  rcases eq_or_lt_of_le (symmetrizedRadius_nonneg volume (Ω : Set E)) with hR0 | hR_pos
  · have hΩs_empty : (Ωs : Set E) = ∅ := by
      dsimp only [R] at hΩs_ball; rw [hΩs_ball, ← hR0, ball_zero]
    have hflat0 : volume {x ∈ (Ωs : Set E) |
        W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
        0 < W1p.value (uStar : W1p volume Ωs p) x ∧
        W1p.value (uStar : W1p volume Ωs p) x < M₀} = 0 := by
      have hempty : {x ∈ (Ωs : Set E) |
          W1p.gradient (uStar : W1p volume Ωs p) x = 0 ∧
          0 < W1p.value (uStar : W1p volume Ωs p) x ∧
          W1p.value (uStar : W1p volume Ωs p) x < M₀} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ by
          have hx1 := hx.1; rw [hΩs_empty] at hx1; exact hx1
      rw [hempty, measure_empty]
    refine ⟨fun _ ↦ hflat0, fun _ a b ha hab _ ↦ ?_⟩
    refine (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.congr
      fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    rw [← distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u (ha.le.trans hx.1),
      distributionFun_restrict_eq]
    have hempty : {y ∈ (Ωs : Set E) | x < |W1p.value (uStar : W1p volume Ωs p) y|} = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ by
        have hy1 := hy.1; rw [hΩs_empty] at hy1; exact hy1
    rw [hempty, measureReal_empty]
  obtain ⟨g_mk, hg_m, hg_ae⟩ : ∃ g_mk : E → ℝ, Measurable g_mk ∧
      W1p.value (uStar : W1p volume Ωs p) =ᵐ[volume.restrict (Ωs : Set E)] g_mk := by
    have hm_s : AEMeasurable (W1p.value (uStar : W1p volume Ωs p)) (volume.restrict (Ωs : Set E)) :=
      (Lp.aestronglyMeasurable _).aemeasurable
    exact ⟨hm_s.mk _, hm_s.measurable_mk, hm_s.ae_eq_mk⟩
  obtain ⟨v, g', hv_meas, hg'_meas, hv_cont, _, hv_nn, _, huStar_v, hgrad_ae, _, hg'_prop⟩ :=
    radialProfile_continuous_and_gradient_ae hn hp1 hp_top hΩ u hR_pos
  have hderiv_Ioo : ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasDerivAt v (g' r) r :=
    ae_Ioo_of_forall_div_nat fun k ↦
      (hg'_prop (R / ((k : ℝ) + 2)) (div_pos hR_pos (by positivity))
        (div_lt_self hR_pos (by linarith))).2.2.mono fun _ hr ↦ hr.1
  exact ⟨fun hlhs ↦ flat_null_of_restrict_ac hn uStar hΩs_ball hg_m hg_ae hv_nn
      huStar_v hgrad_ae hderiv_Ioo
      (restrict_ac_of_acOnInterval hp1 hp_top hΩ u hg_m hg_ae hM₀_pos hlhs),
    fun hflat ↦ acOnInterval_of_restrict_ac hp1 hp_top hΩ u hg_m hg_ae
      (restrict_ac_of_flat_null hn uStar hR_pos hΩs_ball hg_m hg_ae hv_meas hg'_meas
        hv_cont hv_nn huStar_v hgrad_ae hg'_prop hflat)⟩

private lemma absolutelyContinuousOnInterval_essSup_aux {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {S : Set E} {G : E → Prop} {U : E → ℝ} {F : ℝ → ℝ → Prop}
    (hiff : ∀ M₀ : ℝ, (∀ a b : ℝ, 0 < a → a ≤ b → b < M₀ → F a b) ↔
      μ {x ∈ S | G x ∧ 0 < U x ∧ U x < M₀} = 0)
    (M : ℝ≥0∞) :
    (∀ a b : ℝ, 0 < a → a ≤ b → ENNReal.ofReal b < M → F a b) ↔
      μ {x ∈ S | G x ∧ 0 < U x ∧ ENNReal.ofReal (U x) < M} = 0 := by
  by_cases hM : M = ∞
  · subst hM
    have hlhs : (∀ a b : ℝ, 0 < a → a ≤ b → ENNReal.ofReal b < ∞ → F a b) ↔
        ∀ k : ℕ, ∀ a b : ℝ, 0 < a → a ≤ b → b < (k : ℝ) → F a b := by
      refine ⟨fun h k a b ha hab _ ↦ h a b ha hab ENNReal.ofReal_lt_top, fun h a b ha hab _ ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt b
      exact h k a b ha hab hk
    have hset : {x ∈ S | G x ∧ 0 < U x ∧ ENNReal.ofReal (U x) < ∞} =
        ⋃ k : ℕ, {x ∈ S | G x ∧ 0 < U x ∧ U x < (k : ℝ)} := by
      ext x; simp only [mem_sep_iff, mem_iUnion]
      constructor
      · rintro ⟨hxS, hgx, hpx, _⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (U x)
        exact ⟨k, hxS, hgx, hpx, hk⟩
      · rintro ⟨k, hxS, hgx, hpx, _⟩
        exact ⟨hxS, hgx, hpx, ENNReal.ofReal_lt_top⟩
    have hrhs : μ {x ∈ S | G x ∧ 0 < U x ∧ ENNReal.ofReal (U x) < ∞} = 0 ↔
        ∀ k : ℕ, μ {x ∈ S | G x ∧ 0 < U x ∧ U x < (k : ℝ)} = 0 := by
      rw [hset, measure_iUnion_null_iff]
    rw [hlhs, hrhs]
    exact forall_congr' fun k ↦ hiff (k : ℝ)
  · have ofReal_lt_iff : ∀ {y : ℝ}, 0 < y → (ENNReal.ofReal y < M ↔ y < M.toReal) := by
      intro y hy
      constructor
      · intro hlt
        by_contra hge
        exact hlt.not_ge ((ENNReal.ofReal_toReal hM).symm ▸ ENNReal.ofReal_le_ofReal (not_lt.1 hge))
      · intro hlt
        rw [← ENNReal.ofReal_toReal hM]
        exact (ENNReal.ofReal_lt_ofReal_iff (hy.trans hlt)).2 hlt
    have hlhs : (∀ a b : ℝ, 0 < a → a ≤ b → ENNReal.ofReal b < M → F a b) ↔
        ∀ a b : ℝ, 0 < a → a ≤ b → b < M.toReal → F a b :=
      forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun ha ↦ forall_congr' fun hab ↦
        imp_congr_left (ofReal_lt_iff (ha.trans_le hab))
    have hset : {x ∈ S | G x ∧ 0 < U x ∧ ENNReal.ofReal (U x) < M} =
        {x ∈ S | G x ∧ 0 < U x ∧ U x < M.toReal} := by
      ext x; simp only [mem_sep_iff]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hpx ↦
        ofReal_lt_iff hpx
    rw [hlhs, hset]
    exact hiff M.toReal

/-- **Essential-supremum specialization of the distribution absolute-continuity characterization**:
for `0 < n`, `1 < p < ∞`, bounded open `Ω ⊆ ℝⁿ`, and `u ∈ W^{1,p}_0(Ω)`, `μ_u` is absolutely
continuous on every compact subinterval `[a, b] ⊆ (0, ‖u‖_{L^∞(Ω)})` (compared in `ℝ≥0∞`, so
unbounded functions `‖u‖_{L^∞(Ω)} = ∞` are handled faithfully without `.toReal` totalization) if
and only if `{x ∈ Ω* | ∇u*(x) = 0 ∧ 0 < u*(x) ∧ ofReal (u*(x)) < ‖u‖_{L^∞(Ω)}}` has measure
zero. -/
theorem absolutelyContinuousOnInterval_distributionFun_iff_flat_null_essSup
    {n : ℕ} (hn : 0 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω p) :
    (∀ a b : ℝ, 0 < a → a ≤ b →
        ENNReal.ofReal b < essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        AbsolutelyContinuousOnInterval
          (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (W1p.value (u : W1p volume Ω p))) a b) ↔
      volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x = 0 ∧
        0 < W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x ∧
        ENNReal.ofReal (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) p) x) <
            essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))} = 0 :=
  absolutelyContinuousOnInterval_essSup_aux
    (fun M₀ ↦ absolutelyContinuousOnInterval_distributionFun_iff_flat_null hn hp1 hp_top hΩ u M₀)
    (essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω p) x|)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))

end DistributionAC

/-! ### 3. Under standard Lean axioms Non-Vacuity Witness -/

section Witness

private lemma essSup_congr_measure {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) (f : α → ℝ≥0∞) : essSup f μ₁ = essSup f μ₂ := hμ ▸ rfl

/-- **Planar unit-disk torsion witness for distribution absolute continuity**: on
`Ω = B(0, 1) ⊆ ℝ²`, the weak torsion stress function `u ∈ W^{1,2}_0(B(0, 1))` has
`‖u‖_{L^∞(Ω)} = 1 / 4`, zero flat-gradient measure on `{0 < u* < 1 / 4}`, and an absolutely
continuous distribution function `μ_u` on every compact subinterval `[a, b] ⊆ (0, 1 / 4)`. -/
theorem exists_distributionFun_absolutelyContinuous_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := PDE.ballOpen 0 1
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := PDE.isBounded_ballOpen 0 1
    let u : W1p0 volume Ω 2 := PDE.torsionStressFunction hΩ
    let uStar := W1p0.schwarzSymmetrization hΩ (by norm_num : (1 : ℝ≥0∞) < 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) u
    (essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal = 1 / 4 ∧
      volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
        W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x = 0 ∧
        0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
        W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x < 1 / 4} = 0 ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 / 4 →
        AbsolutelyContinuousOnInterval
          (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
            (W1p.value (u : W1p volume Ω 2))) a b) := by
  intro Ω hΩ u uStar
  have hΩ_ball : (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := PDE.coe_ballOpen 0 1
  have hΩs_ball : (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 := by
    rw [symmetrizedBallOpens_ballOpen_zero 1, hΩ_ball]
  let f : ℝ → ℝ := fun r ↦ (1 - r ^ 2) / 4
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).div_const 4).continuousOn
  have hf_nn : ∀ r ∈ Icc 0 1, 0 ≤ f r := fun r hr ↦ by
    dsimp only [f]; nlinarith [hr.1, hr.2]
  have hf_anti : AntitoneOn f (Icc 0 1) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    dsimp only [f]; nlinarith [hr₁.1, hr₂.1]
  have hu_val : W1p.value (u : W1p volume Ω 2)
      =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] fun x ↦ f ‖x‖ := by
    filter_upwards [PDE.value_torsionStressFunction_ball_ae (d := 2)
      (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one] with x hx
    dsimp only [f]; rw [hx, sub_zero, one_pow]; norm_num
  have hgt : W1p.gradient (u : W1p volume Ω 2) =ᵐ[volume.restrict (ball 0 1)]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) • x := by
    simpa [sub_zero] using PDE.gradient_torsionStressFunction_ball_ae (d := 2)
      (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hgrad_eq := (schwarzSymmetrization_ballOpen_of_radial_antitone
    (by decide : 0 < 2) (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    u hf_cont hf_nn hf_anti hu_val).2
  have hess : (essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal = 1 / 4 := by
    rw [essSup_congr_measure (by rw [hΩ_ball] :
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) =
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))]
    have hle : essSup (fun x ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x|)
        (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal (1 / 4) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [hu_val, ae_restrict_mem measurableSet_ball] with x hx hxb
      rw [hx, abs_of_nonneg (hf_nn _ ⟨norm_nonneg x, (mem_ball_zero_iff.1 hxb).le⟩)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [f]; nlinarith [sq_nonneg ‖x‖])
    refine le_antisymm ?_ ?_
    · simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ := min (1 / 2) (Real.sqrt (min (2 * ε) (1 / 4)))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.2 (lt_min (by linarith)
        (by norm_num)))
      have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hδ_sq : δ ^ 2 ≤ 2 * ε :=
        (pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) 2).trans
          ((Real.sq_sqrt (le_min (by linarith) (by norm_num))).le.trans (min_le_left _ _))
      have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) δ ⊆ ball 0 1 := ball_subset_ball hδ_lt1.le
      have : NeZero (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) δ)) :=
        ⟨fun h0 ↦ (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) hδ_pos).ne'
          (by simpa using congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ univ) h0)⟩
      have hess_small : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) δ),
          ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) x| ≤
            essSup (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
              (volume.restrict (ball 0 1)) :=
        ae_restrict_of_ae_restrict_of_subset hsub ae_le_essSup
      obtain ⟨x, hx_val, hx_ess, hx_ball⟩ :=
        ((ae_restrict_of_ae_restrict_of_subset hsub hu_val).and
          (hess_small.and (ae_restrict_mem measurableSet_ball))).exists
      have hx_sq : ‖x‖ ^ 2 < δ ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg x) hδ_pos.le).2 (mem_ball_zero_iff.1 hx_ball)
      have hfx : 1 / 4 - ε ≤ |W1p.value (u : W1p volume Ω 2) x| := by
        rw [hx_val, abs_of_nonneg
          (hf_nn _ ⟨norm_nonneg x, (mem_ball_zero_iff.1 (hsub hx_ball)).le⟩)]
        dsimp only [f]; linarith
      have hge := (ENNReal.ofReal_le_ofReal hfx).trans hx_ess
      have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      have htr := ENNReal.toReal_mono hfin hge
      rcases le_or_gt (1 / 4 - ε) 0 with hnp | hpos
      · linarith [ENNReal.toReal_nonneg (a := essSup
          (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p volume Ω 2) y|)
          (volume.restrict (ball 0 1)))]
      · rw [ENNReal.toReal_ofReal hpos.le] at htr; linarith
  have hflat : volume {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
      W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x = 0 ∧
      0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
      W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x < 1 / 4} = 0 := by
    have hgrad_ball := (ae_restrict_iff' measurableSet_ball).1 (hgrad_eq.trans hgt)
    have hsub : {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin 2))) |
        W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x = 0 ∧
        0 < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x ∧
        W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x < 1 / 4} ≤ᵐ[volume]
        ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      filter_upwards [hgrad_ball] with x hxg hmem
      have hxs : -(1 / 2 : ℝ) • x = 0 := (hxg (hΩs_ball ▸ hmem.1)).symm.trans hmem.2.1
      exact mem_singleton_iff.2 ((smul_eq_zero.1 hxs).resolve_left (by norm_num))
    exact le_antisymm ((measure_mono_ae hsub).trans_eq (measure_singleton 0)) zero_le
  exact ⟨hess, hflat, (absolutelyContinuousOnInterval_distributionFun_iff_flat_null
    (by decide : 0 < 2) (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    hΩ u (1 / 4)).2 hflat⟩

end Witness

end SobolevSymmetrization

end
