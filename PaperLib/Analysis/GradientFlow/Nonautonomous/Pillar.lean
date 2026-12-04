/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.Nonautonomous.Defs

import PaperLib.Analysis.Convex.NonautonomousGradientFlow.Demiclosedness
import PaperLib.Analysis.Convex.NonautonomousGradientFlow.MoreauEnergy
import PaperLib.Analysis.Convex.NonautonomousGradientFlow.MoreauODE
import PaperLib.Analysis.Convex.NonautonomousGradientFlow.MoreauRegularity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Nonautonomous Subdifferential Evolution: Yotsutani Existence and Guillaume–Syam

Complete proofs under standard Lean axioms of the existence, uniqueness, and weak-to-uniform
complete continuity theorems for nonautonomous convex subdifferential evolution equations
`v'(t) + ∂φ_t(v(t)) ∋ g(t)` on `[0, T]` in arbitrary (not necessarily separable) real Hilbert
spaces `H`:

1. **Yotsutani strong solution existence** (`GradientFlow.yotsutani_strongSolution_exists`): under
   `GradientFlow.IsYotsutaniPotentialFamily T Z α φ`, initial data
   `v₀ ∈ closure {x : H | φ 0 x ≠ ⊤}`, and square-integrable forcing `g ∈ L²(0, T; H)`, there
   exists a strong solution `v : ℝ → H` on `[0, T]` with `v 0 = v₀`. Combined with
   `GradientFlow.IsNonautonomousSubdiffStrongSolution.eq_of_eq` from
   `PaperLib.Analysis.GradientFlow.Nonautonomous.Defs`, this yields
   `GradientFlow.yotsutani_strongSolution_existsUnique`.
2. **Guillaume–Syam weak-to-uniform complete continuity**
   (`GradientFlow.guillaumeSyam_completeContinuity`): under the additional compact-sublevel
   hypothesis `GradientFlow.HasCompactSublevelOnBounded T Z φ`, weakly convergent forcings
   `gₙ ⇀ g` in `L²(0, T; H)` drive uniform convergence `vₙ → v` on `[0, T]` of the corresponding
   strong solutions sharing the initial datum `v₀`.

## Main declarations

* `GradientFlow.yotsutani_strongSolution_exists`: Yotsutani's (1979) existence theorem for
  nonautonomous subdifferential strong solutions.
* `GradientFlow.guillaumeSyam_completeContinuity`: Guillaume–Syam weak-to-uniform complete
  continuity under `GradientFlow.HasCompactSublevelOnBounded`.
* `GradientFlow.isNonautonomousSubdiffStrongSolution_unique`: unconditional contraction uniqueness
  on `[0, T]` for nonautonomous subdifferential strong solutions (re-exporting
  `GradientFlow.IsNonautonomousSubdiffStrongSolution.eq_of_eq`).
* `GradientFlow.yotsutani_strongSolution_existsUnique`: existence and uniqueness on `[0, T]`
  combining Yotsutani existence with unconditional contraction uniqueness.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.GradientFlow Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace

namespace GradientFlow

/-! ### Private `L²`, weak-convergence, and uniform-convergence helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H]

private lemma norm_toLp_sq_eq_integral_norm_sq [InnerProductSpace ℝ H]
    {μ : Measure ℝ} {f : ℝ → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_toLp]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

private lemma norm_toLp_le_sqrt_of_integral_norm_sq_le [InnerProductSpace ℝ H]
    {μ : Measure ℝ} {f : ℝ → H} (hf : MemLp f 2 μ) {M : ℝ} (hint : ∫ t, ‖f t‖ ^ 2 ∂μ ≤ M) :
    ‖hf.toLp f‖ ≤ Real.sqrt M :=
  Real.le_sqrt_of_sq_le (by rw [norm_toLp_sq_eq_integral_norm_sq hf]; exact hint)

private lemma memLp_of_continuousOn_Icc {a b : ℝ} {v : ℝ → H} (hv : ContinuousOn v (Icc a b)) :
    MemLp v 2 (volume.restrict (Ioo a b)) := by
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine MemLp.of_bound
    ((hv.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

private lemma tendsto_norm_toLp_sub_of_tendstoUniformlyOn [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a ≤ b) {uₙ : ℕ → ℝ → H} {v : ℝ → H}
    (huₙ : ∀ n, MemLp (uₙ n) 2 (volume.restrict (Ioo a b)))
    (hv : MemLp v 2 (volume.restrict (Ioo a b)))
    (hunif : TendstoUniformlyOn uₙ v atTop (Icc a b)) :
    Tendsto (fun n ↦ ‖(huₙ n).toLp (uₙ n) - hv.toLp v‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L : ℝ := max (b - a) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ_pos : 0 < ε / (2 * Real.sqrt L) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hunif) _ hδ_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsub : (huₙ n).toLp (uₙ n) - hv.toLp v =
      ((huₙ n).sub hv).toLp (fun t ↦ uₙ n t - v t) :=
    (MemLp.toLp_sub (huₙ n) hv).symm
  have hsq : ‖(huₙ n).toLp (uₙ n) - hv.toLp v‖ ^ 2 ≤
      (b - a) * (ε / (2 * Real.sqrt L)) ^ 2 := by
    rw [hsub, norm_toLp_sq_eq_integral_norm_sq]
    have hle : ∫ t in Ioo a b, ‖uₙ n t - v t‖ ^ 2 ≤
        ∫ _ in Ioo a b, (ε / (2 * Real.sqrt L)) ^ 2 := by
      refine integral_mono_ae ((huₙ n).sub hv).norm.integrable_sq
        (integrableOn_const (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hdist := hN n hn t (Ioo_subset_Icc_self ht)
      rw [dist_comm, dist_eq_norm] at hdist
      exact pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
    refine hle.trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  have hsq2 : ‖(huₙ n).toLp (uₙ n) - hv.toLp v‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    refine hsq.trans ?_
    calc
      (b - a) * (ε / (2 * Real.sqrt L)) ^ 2
        ≤ L * (ε / (2 * Real.sqrt L)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ = (ε / 2) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hL_pos.le]
          field_simp [hL_pos.ne']
  have hnorm : ‖(huₙ n).toLp (uₙ n) - hv.toLp v‖ ≤ ε / 2 := by
    nlinarith [norm_nonneg ((huₙ n).toLp (uₙ n) - hv.toLp v)]
  linarith

private lemma tendsto_toWeakSpace_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fₙ gₙ : ℕ → E} {f g : E}
    (hf : Tendsto (fun n ↦ toWeakSpace ℝ E (fₙ n)) atTop (𝓝 (toWeakSpace ℝ E f)))
    (hg : Tendsto (fun n ↦ toWeakSpace ℝ E (gₙ n)) atTop (𝓝 (toWeakSpace ℝ E g))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (fₙ n - gₙ n)) atTop (𝓝 (toWeakSpace ℝ E (f - g))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hf hg ⊢
  intro ℓ
  simpa only [map_sub] using (hf ℓ).sub (hg ℓ)

private lemma tendsto_toWeakSpace_toLp_sub [InnerProductSpace ℝ H] {μ : Measure ℝ}
    {fₙ gₙ : ℕ → ℝ → H} {f g : ℝ → H}
    (hfₙ : ∀ n, MemLp (fₙ n) 2 μ) (hgₙ : ∀ n, MemLp (gₙ n) 2 μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfw : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 μ) ((hfₙ n).toLp (fₙ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hf.toLp f))))
    (hgw : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 μ) ((hgₙ n).toLp (gₙ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hg.toLp g)))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 μ)
        (((hfₙ n).sub (hgₙ n)).toLp (fun t ↦ fₙ n t - gₙ n t)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) ((hf.sub hg).toLp (fun t ↦ f t - g t)))) := by
  have h1 := tendsto_toWeakSpace_sub hfw hgw
  have h2 : ∀ n, ((hfₙ n).sub (hgₙ n)).toLp (fun t ↦ fₙ n t - gₙ n t) =
      (hfₙ n).toLp (fₙ n) - (hgₙ n).toLp (gₙ n) := fun n ↦ MemLp.toLp_sub (hfₙ n) (hgₙ n)
  have h3 : (hf.sub hg).toLp (fun t ↦ f t - g t) = hf.toLp f - hg.toLp g :=
    MemLp.toLp_sub hf hg
  simpa only [h2, h3] using h1

private lemma integral_norm_sq_Ioo_le_of_tendsto_weak [InnerProductSpace ℝ H] [CompleteSpace H]
    {T δ M : ℝ} (hδ0 : 0 ≤ δ) (hM : 0 ≤ M)
    {Aₙ : ℕ → ℝ → H} (hAₙ : ∀ n, MemLp (Aₙ n) 2 (volume.restrict (Ioo 0 T)))
    {ξ : Lp H 2 (volume.restrict (Ioo 0 T))}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T)))
        ((hAₙ n).toLp (Aₙ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T))) ξ)))
    (hbdd : ∀ n, ∫ t in Ioo δ T, ‖Aₙ n t‖ ^ 2 ≤ M) :
    ∫ t in Ioo δ T, ‖ξ t‖ ^ 2 ≤ M := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let ν : Measure ℝ := volume.restrict (Ioo δ T)
  have hsub : Ioo δ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hδ0
  have hle_meas : ν ≤ μ := Measure.restrict_mono hsub le_rfl
  have hrestrict : μ.restrict (Ioo δ T) = ν := by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hsub]
  set w : ℝ → H := (Ioo δ T).indicator ξ
  have hw : MemLp w 2 μ := (Lp.memLp ξ).indicator measurableSet_Ioo.nullMeasurableSet
  have hξ_ν : MemLp ξ 2 ν := (Lp.memLp ξ).mono_measure hle_meas
  have hinner_self : ⟪hw.toLp w, ξ⟫_ℝ = ∫ t in Ioo δ T, ‖ξ t‖ ^ 2 := by
    rw [real_inner_comm, MeasureTheory.L2.inner_toLp]
    have hcongr : (fun t ↦ ⟪ξ t, w t⟫_ℝ) =ᵐ[μ] (Ioo δ T).indicator (fun t ↦ ‖ξ t‖ ^ 2) := by
      refine Eventually.of_forall fun t ↦ ?_
      by_cases ht : t ∈ Ioo δ T
      · simp [w, Set.indicator_of_mem ht]
      · simp [w, Set.indicator_of_notMem ht]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo, hrestrict]
  have hnorm_ν_sq : ‖hξ_ν.toLp ξ‖ ^ 2 = ∫ t in Ioo δ T, ‖ξ t‖ ^ 2 :=
    norm_toLp_sq_eq_integral_norm_sq hξ_ν
  have hinner_le : ∀ n, ⟪hw.toLp w, (hAₙ n).toLp (Aₙ n)⟫_ℝ ≤ ‖hξ_ν.toLp ξ‖ * Real.sqrt M := by
    intro n
    have hAn_ν : MemLp (Aₙ n) 2 ν := (hAₙ n).mono_measure hle_meas
    have heq : ⟪hw.toLp w, (hAₙ n).toLp (Aₙ n)⟫_ℝ = ⟪hξ_ν.toLp ξ, hAn_ν.toLp (Aₙ n)⟫_ℝ := by
      rw [MeasureTheory.L2.inner_toLp, MeasureTheory.L2.inner_toLp]
      have h1 : (fun t ↦ ⟪(hw.toLp w) t, Aₙ n t⟫_ℝ) =ᵐ[μ]
          (Ioo δ T).indicator (fun t ↦ ⟪ξ t, Aₙ n t⟫_ℝ) := by
        filter_upwards [hw.coeFn_toLp] with t ht
        rw [ht]
        by_cases htm : t ∈ Ioo δ T
        · simp [w, Set.indicator_of_mem htm]
        · simp [w, Set.indicator_of_notMem htm]
      rw [integral_congr_ae h1, integral_indicator measurableSet_Ioo, hrestrict]
      refine integral_congr_ae ?_
      filter_upwards [hξ_ν.coeFn_toLp] with t ht
      rw [ht]
    rw [heq]
    calc
      ⟪hξ_ν.toLp ξ, hAn_ν.toLp (Aₙ n)⟫_ℝ
        ≤ ‖hξ_ν.toLp ξ‖ * ‖hAn_ν.toLp (Aₙ n)‖ := real_inner_le_norm _ _
      _ ≤ ‖hξ_ν.toLp ξ‖ * Real.sqrt M :=
          mul_le_mul_of_nonneg_left
            (norm_toLp_le_sqrt_of_integral_norm_sq_le hAn_ν (hbdd n)) (norm_nonneg _)
  have heval : Tendsto (fun n ↦ ⟪hw.toLp w, (hAₙ n).toLp (Aₙ n)⟫_ℝ) atTop
      (𝓝 ⟪hw.toLp w, ξ⟫_ℝ) := by
    have h0 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak
      (InnerProductSpace.toDual ℝ (Lp H 2 (volume.restrict (Ioo 0 T))) (hw.toLp w))
    refine (h0.congr' (Eventually.of_forall fun _ ↦
      InnerProductSpace.toDual_apply_apply)).trans ?_
    rw [InnerProductSpace.toDual_apply_apply]
  have hlim : ⟪hw.toLp w, ξ⟫_ℝ ≤ ‖hξ_ν.toLp ξ‖ * Real.sqrt M :=
    le_of_tendsto heval (Eventually.of_forall hinner_le)
  rw [hinner_self] at hlim
  rw [← hnorm_ν_sq] at hlim ⊢
  by_cases h0 : ‖hξ_ν.toLp ξ‖ = 0
  · rw [h0, zero_pow two_ne_zero]; exact hM
  · have hpos : 0 < ‖hξ_ν.toLp ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hle_sqrt : ‖hξ_ν.toLp ξ‖ ≤ Real.sqrt M := by nlinarith
    calc
      ‖hξ_ν.toLp ξ‖ ^ 2 ≤ (Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
      _ = M := Real.sq_sqrt hM

private lemma holder_of_ftc_memLp [InnerProductSpace ℝ H] {T : ℝ} {v f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hftc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → v t - v s = ∫ r in s..t, f r)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖v t - v s‖ ≤ ‖hf.toLp f‖ * Real.sqrt |t - s| := by
  have hle_case : ∀ ⦃a b : ℝ⦄, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      ‖v b - v a‖ ≤ ‖hf.toLp f‖ * Real.sqrt (b - a) := by
    intro a b ha hb hab
    rw [hftc a b ha.1 hab hb.2]
    have hsq_int : IntegrableOn (fun r ↦ ‖f r‖ ^ 2) (Ioo 0 T) volume := hf.norm.integrable_sq
    have hint_ab : IntervalIntegrable (fun r ↦ ‖f r‖ ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
      exact hsq_int.mono_set (Ioo_subset_Ioo ha.1 hb.2)
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (g := fun r ↦ ‖f r‖) hab hint_ab
    have hint_le : ∫ r in a..b, ‖f r‖ ^ 2 ≤ ∫ r in Ioo 0 T, ‖f r‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo ha.1 hb.2))
    have hsqrt_le : Real.sqrt (∫ r in a..b, ‖f r‖ ^ 2) ≤ ‖hf.toLp f‖ := by
      calc
        Real.sqrt (∫ r in a..b, ‖f r‖ ^ 2)
          ≤ Real.sqrt (∫ r in Ioo 0 T, ‖f r‖ ^ 2) := Real.sqrt_le_sqrt hint_le
        _ = Real.sqrt (‖hf.toLp f‖ ^ 2) := by rw [norm_toLp_sq_eq_integral_norm_sq hf]
        _ = ‖hf.toLp f‖ := Real.sqrt_sq (norm_nonneg _)
    calc
      ‖∫ r in a..b, f r‖ ≤ ∫ r in a..b, ‖f r‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ Real.sqrt (b - a) * Real.sqrt (∫ r in a..b, ‖f r‖ ^ 2) := hcs
      _ ≤ Real.sqrt (b - a) * ‖hf.toLp f‖ :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = ‖hf.toLp f‖ * Real.sqrt (b - a) := mul_comm _ _
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]; exact hle_case hs ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts)]
    exact hle_case ht hs hts

private lemma exists_uniformLimit_of_uniformCauchy_sq [CompleteSpace H] {s : Set ℝ} {u : ℕ → ℝ → H}
    (hcont : ∀ n, ContinuousOn (u n) s)
    {a : ℕ → ℝ} (ha_lim : Tendsto a atTop (𝓝 0))
    (hcauchy : ∀ m n, ∀ t ∈ s, ‖u m t - u n t‖ ^ 2 ≤ a m + a n) :
    ∃ v : ℝ → H, ContinuousOn v s ∧ TendstoUniformlyOn u v atTop s := by
  have huc : UniformCauchySeqOn u atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hε2 : 0 < ε ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ha_lim) (ε ^ 2 / 2) hε2
    refine ⟨N, fun m hm n hn t ht ↦ ?_⟩
    have hm' : a m < ε ^ 2 / 2 := by
      have := hN m hm
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self (a m)).trans_lt this
    have hn' : a n < ε ^ 2 / 2 := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self (a n)).trans_lt this
    have hsq : ‖u m t - u n t‖ ^ 2 < ε ^ 2 := (hcauchy m n t ht).trans_lt (by linarith)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u m t - u n t)]
  set v : ℝ → H := fun t ↦ limUnder atTop (fun n ↦ u n t)
  have hpt : ∀ t ∈ s, Tendsto (fun n ↦ u n t) atTop (𝓝 (v t)) := fun t ht ↦
    (huc.cauchySeq ht).tendsto_limUnder
  have hunif : TendstoUniformlyOn u v atTop s :=
    huc.tendstoUniformlyOn_of_tendsto hpt
  exact ⟨v, hunif.continuousOn (Eventually.of_forall hcont).frequently, hunif⟩

private lemma tendstoUniformlyOn_comp_index {s : Set ℝ} {u : ℕ → ℝ → H} {v : ℝ → H}
    {σ : ℕ → ℕ} (hunif : TendstoUniformlyOn u v atTop s) (hσ : Tendsto σ atTop atTop) :
    TendstoUniformlyOn (fun k ↦ u (σ k)) v atTop s :=
  fun U hU ↦ hσ.eventually (hunif U hU)

end Helpers

/-! ### Part 1: Strong solution with uniform bounds for `v₀ ∈ dom(φ₀)` -/

section DomainExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma apply_le_of_tendsto_moreauEnvelope {T α : ℝ} {Z : Set ℝ} {φ : ℝ → H → EReal}
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {R_u M_Φ : ℝ} {τ : ℕ → ℝ≥0} (hτ_pos : ∀ n, 0 < τ n) (hτ_le : ∀ n, τ n ≤ 1)
    (hτ_lim : Tendsto (fun n ↦ (τ n : ℝ)) atTop (𝓝 0))
    {u : ℕ → ℝ → H} {v : ℝ → H}
    (hpt : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ u n t) atTop (𝓝 (v t)))
    (hnorm : ∀ n, ∀ t ∈ Icc 0 T, ‖u n t‖ ≤ R_u)
    (hphi_le : ∀ n, ∀ t ∈ Icc 0 T \ Z, moreauEnvelope (φ t) (τ n) (u n t) ≤ M_Φ) :
    ∀ t ∈ Icc 0 T \ Z, φ t (v t) ≤ (M_Φ : EReal) := by
  obtain ⟨_, _, C₃, _, _, _, _, hC₃, _, hmbdd⟩ :=
    PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  obtain ⟨C₁, C₂, hC₁, hC₂, haff⟩ :=
    PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_affine_lower_bound hφ
  intro t ht
  set p : ℕ → H := fun n ↦ proximalMap (φ t) (τ n) (u n t)
  set B : ℝ := C₁ * (C₃ * (R_u + 1)) + C₂
  have hp_ne_top : ∀ n, φ t (p n) ≠ ⊤ := fun n ↦
    TauCeti.apply_proximalMap_ne_top
      (PaperLib.GradientFlow.IsYotsutaniPotentialFamily.isProper hφ ht)
      (hφ.convex_epigraph t ht) (hφ.lsc t ht)
      (hτ_pos n) (u n t)
  have hp_le : ∀ n, φ t (p n) ≤ (M_Φ : EReal) := fun n ↦ by
    have hme := TauCeti.moreauEnvelope_eq_toReal_add_div
      (PaperLib.GradientFlow.IsYotsutaniPotentialFamily.isProper hφ ht) (hφ.convex_epigraph t ht)
      (hφ.lsc t ht) (hτ_pos n) (u n t)
    have hdiv_nn : 0 ≤ ‖u n t - p n‖ ^ 2 / (2 * (τ n : ℝ)) := by
      have : (0 : ℝ) < (τ n : ℝ) := hτ_pos n
      positivity
    have htoReal_le : (φ t (p n)).toReal ≤ M_Φ := by
      have := hphi_le n t ht
      rw [hme] at this
      linarith
    rw [← EReal.coe_toReal (hp_ne_top n) (hφ.ne_bot t ht (p n))]
    exact EReal.coe_le_coe_iff.2 htoReal_le
  have hp_dist : Tendsto (fun n ↦ u n t - p n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_le : ∀ n, ‖u n t - p n‖ ^ 2 ≤ 2 * (τ n : ℝ) * max (M_Φ + B) 0 := fun n ↦ by
      have hme := TauCeti.moreauEnvelope_eq_toReal_add_div
        (PaperLib.GradientFlow.IsYotsutaniPotentialFamily.isProper hφ ht)
        (hφ.convex_epigraph t ht) (hφ.lsc t ht) (hτ_pos n) (u n t)
      have hp_norm : ‖p n‖ ≤ C₃ * (R_u + 1) := by
        have := (hmbdd t ht (τ n) (hτ_pos n) (hτ_le n) (u n t)).2.2
        exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hnorm n t ht.1]) hC₃)
      have hlow : -B ≤ (φ t (p n)).toReal := by
        have h1 := haff t ht (p n) (hp_ne_top n)
        have h2 : C₁ * ‖p n‖ ≤ C₁ * (C₃ * (R_u + 1)) := mul_le_mul_of_nonneg_left hp_norm hC₁
        simp only [B]; linarith
      have hdiv : ‖u n t - p n‖ ^ 2 / (2 * (τ n : ℝ)) ≤ max (M_Φ + B) 0 := by
        have := hphi_le n t ht
        rw [hme] at this
        exact le_trans (by linarith) (le_max_left _ _)
      have h2τ : (0 : ℝ) < 2 * (τ n : ℝ) := by have : (0 : ℝ) < (τ n : ℝ) := hτ_pos n; positivity
      exact (div_le_iff₀ h2τ).1 hdiv |>.trans_eq (mul_comm _ _)
    have hsq_lim : Tendsto (fun n ↦ ‖u n t - p n‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ sq_nonneg _) hsq_le ?_
      have h0 : Tendsto (fun n ↦ 2 * (τ n : ℝ) * max (M_Φ + B) 0) atTop
          (𝓝 (2 * 0 * max (M_Φ + B) 0)) :=
        (tendsto_const_nhds.mul hτ_lim).mul tendsto_const_nhds
      simpa only [mul_zero, zero_mul] using h0
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_lim.sqrt
  have hp_lim : Tendsto p atTop (𝓝 (v t)) := by
    have hsub : Tendsto (fun n ↦ u n t - (u n t - p n)) atTop (𝓝 (v t - 0)) :=
      (hpt t ht.1).sub hp_dist
    simpa only [sub_sub_cancel, sub_zero] using hsub
  have hcl : IsClosed {w : H | φ t w ≤ (M_Φ : EReal)} :=
    (hφ.lsc t ht).isClosed_preimage (M_Φ : EReal)
  exact hcl.mem_of_tendsto hp_lim (Eventually.of_forall hp_le)

private theorem exists_strongSolution_with_bounds_of_dom
    {T α : ℝ} {Z : Set ℝ} {φ : ℝ → H → EReal}
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    {R_u M_Φ M_A : ℝ} (hMA : 0 ≤ M_A)
    (hdom : ∀ {τ : ℝ≥0}, 0 < τ → τ ≤ 1 → ∀ {u : ℝ → H}, IsMoreauODESolution φ T τ g v₀ u →
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ R_u) ∧
      (∀ t ∈ Icc 0 T \ Z, moreauEnvelope (φ t) τ (u t) ≤ M_Φ) ∧
      (∫ t in Ioo 0 T, ‖(τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))‖ ^ 2) ≤ M_A) :
    ∃ (v ξ : ℝ → H), MemLp ξ 2 (volume.restrict (Ioo 0 T)) ∧
      IsNonautonomousSubdiffStrongSolution φ T g v₀ v ∧
      (∀ t ∈ Icc 0 T, ‖v t‖ ≤ R_u) ∧
      (∀ t ∈ Icc 0 T \ Z, φ t (v t) ≤ (M_Φ : EReal)) ∧
      (∫ t in Ioo 0 T, ‖ξ t‖ ^ 2) ≤ M_A ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T → v t - v s = ∫ r in s..t, (g r - ξ r)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasDerivAt v (g t - ξ t) t ∧ ξ t ∈ subdifferential (innerₗ H) (φ t) (v t)) ∧
      (∀ {δ M_δ : ℝ}, 0 < δ → δ < T → 0 ≤ M_δ →
        (∀ {τ : ℝ≥0}, 0 < τ → τ ≤ 1 → ∀ {u : ℝ → H}, IsMoreauODESolution φ T τ g v₀ u →
          (∫ t in Ioo δ T, ‖(τ : ℝ)⁻¹ • (u t - proximalMap (φ t) τ (u t))‖ ^ 2) ≤ M_δ) →
        (∫ t in Ioo δ T, ‖ξ t‖ ^ 2) ≤ M_δ) := by
  set μ : Measure ℝ := volume.restrict (Ioo 0 T)
  set τ : ℕ → ℝ≥0 := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ by
    change (0 : ℝ) < ((n : ℝ) + 1)⁻¹; positivity
  have hτ_le : ∀ n, τ n ≤ 1 := fun n ↦ by
    change ((n : ℝ) + 1)⁻¹ ≤ (1 : ℝ)
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hτ_lim : Tendsto (fun n ↦ (τ n : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Construct regularized Moreau–Yosida ODE solutions u n for each step τ n.
  have hex : ∀ n, ∃ u : ℝ → H, IsMoreauODESolution φ T (τ n) g v₀ u := fun n ↦
    PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_moreauODE_solution hφ (hτ_pos n)
      (hτ_le n) v₀ hg
  choose u hu using hex
  set A : ℕ → ℝ → H := fun n t ↦ (τ n : ℝ)⁻¹ • (u n t - proximalMap (φ t) (τ n) (u n t))
  have hA_lp : ∀ n, MemLp (A n) 2 μ := fun n ↦ (hu n).memLp_yosida
  have hbound : ∀ n, (∀ t ∈ Icc 0 T, ‖u n t‖ ≤ R_u) ∧
      (∀ t ∈ Icc 0 T \ Z, moreauEnvelope (φ t) (τ n) (u n t) ≤ M_Φ) ∧
      (∫ t in Ioo 0 T, ‖A n t‖ ^ 2) ≤ M_A :=
    fun n ↦ hdom (hτ_pos n) (hτ_le n) (hu n)
  -- Uniform Cauchy convergence u n → v on [0, T].
  have hcauchy : ∀ m n, ∀ t ∈ Icc 0 T,
      ‖u m t - u n t‖ ^ 2 ≤ ((τ m : ℝ) / 2 * M_A) + ((τ n : ℝ) / 2 * M_A) := fun m n t ht ↦ by
    have h1 := (hu m).norm_sub_sq_le_of_eq_zero hφ (hτ_pos m) (hτ_pos n) (hu n) ht
    have hτm_nn : (0 : ℝ) ≤ (τ m : ℝ) / 2 := by have := (hτ_pos m).le; positivity
    have hτn_nn : (0 : ℝ) ≤ (τ n : ℝ) / 2 := by have := (hτ_pos n).le; positivity
    have h2 : ((τ n : ℝ) / 2) * (∫ s in Ioo 0 T, ‖A m s‖ ^ 2) ≤ ((τ n : ℝ) / 2) * M_A :=
      mul_le_mul_of_nonneg_left (hbound m).2.2 hτn_nn
    have h3 : ((τ m : ℝ) / 2) * (∫ s in Ioo 0 T, ‖A n s‖ ^ 2) ≤ ((τ m : ℝ) / 2) * M_A :=
      mul_le_mul_of_nonneg_left (hbound n).2.2 hτm_nn
    linarith
  have ha_lim : Tendsto (fun n ↦ (τ n : ℝ) / 2 * M_A) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using (hτ_lim.div_const 2).mul tendsto_const_nhds
  obtain ⟨v, hv_cont, hunif⟩ :=
    exists_uniformLimit_of_uniformCauchy_sq (fun n ↦ (hu n).continuousOn) ha_lim hcauchy
  have hpt : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ u n t) atTop (𝓝 (v t)) := fun t ht ↦
    hunif.tendsto_at ht
  have hv0 : v 0 = v₀ := tendsto_nhds_unique (hpt 0 ⟨le_rfl, hφ.T_pos.le⟩)
    (by simpa only [(hu _).apply_zero] using tendsto_const_nhds)
  have hv_norm : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ R_u := fun t ht ↦
    le_of_tendsto (hpt t ht).norm (Eventually.of_forall fun n ↦ (hbound n).1 t ht)
  have hv_phi : ∀ t ∈ Icc 0 T \ Z, φ t (v t) ≤ (M_Φ : EReal) :=
    apply_le_of_tendsto_moreauEnvelope hφ hτ_pos hτ_le hτ_lim hpt
      (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2.1)
  -- Extract weakly convergent subsequence of Yosida approximations A (σ k) ⇀ ξ_lp in L²(0, T; H).
  have hA_norm : ∀ n, ‖(hA_lp n).toLp (A n)‖ ≤ Real.sqrt M_A := fun n ↦
    norm_toLp_le_sqrt_of_integral_norm_sq_le (hA_lp n) (hbound n).2.2
  obtain ⟨ξ_lp, σ, hσ_mono, hξ_norm, hξ_weak⟩ := exists_subseq_tendsto_toWeakSpace_Lp hA_norm
  let ξ : ℝ → H := ⇑ξ_lp
  have hξ_lp : MemLp ξ 2 μ := Lp.memLp ξ_lp
  have hξ_toLp : hξ_lp.toLp ξ = ξ_lp := Lp.toLp_coeFn ξ_lp (Lp.memLp ξ_lp)
  have hξ_weak' : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ) ((hA_lp (σ k)).toLp (A (σ k))))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hξ_lp.toLp ξ))) := by
    simpa only [hξ_toLp] using hξ_weak
  -- Identify v' = g - ξ via weak L² derivative identification on [0, T].
  have hderiv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ)
        ((hg.sub (hA_lp (σ k))).toLp (fun t ↦ g t - A (σ k) t)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) ((hg.sub hξ_lp).toLp (fun t ↦ g t - ξ t)))) :=
    tendsto_toWeakSpace_toLp_sub (fun _ ↦ hg) (fun k ↦ hA_lp (σ k)) hg hξ_lp
      tendsto_const_nhds hξ_weak'
  have hu_ftc : ∀ k, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      u (σ k) t - u (σ k) s = ∫ r in s..t, (g r - A (σ k) r) := by
    intro k s t hs hst ht
    have h1 := (hu (σ k)).integral_eq t ⟨hs.trans hst, ht⟩
    have h2 := (hu (σ k)).integral_eq s ⟨hs, hst.trans ht⟩
    have hint : IntervalIntegrable (fun r ↦ g r - A (σ k) r) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hφ.T_pos.le]
      exact (hu (σ k)).memLp_deriv.integrable one_le_two
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [uIcc_of_le hs, uIcc_of_le hφ.T_pos.le]; exact Icc_subset_Icc le_rfl (hst.trans ht)))
      (hint.mono_set (by
        rw [uIcc_of_le hst, uIcc_of_le hφ.T_pos.le]; exact Icc_subset_Icc hs ht))
    rw [h1, h2, add_sub_add_left_eq_sub, ← hadd, add_sub_cancel_left]
  obtain ⟨hv_ftc, hv_ac, hv_deriv⟩ :=
    absolutelyContinuousOnInterval_of_tendsto_weak_deriv hφ.T_pos
      (fun t ht ↦ (hpt t ht).comp hσ_mono.tendsto_atTop)
      (fun k ↦ hg.sub (hA_lp (σ k))) (hg.sub hξ_lp) hu_ftc hderiv_weak
  -- Strong L² convergence of p_k(t) = J_{t, τ(σ k)}(u(σ k) t) → v in L²(0, T; H).
  set pₙ : ℕ → ℝ → H := fun k t ↦ proximalMap (φ t) (τ (σ k)) (u (σ k) t)
  have hu_lp : ∀ k, MemLp (u (σ k)) 2 μ := fun k ↦ memLp_of_continuousOn_Icc (hu (σ k)).continuousOn
  have hv_lp : MemLp v 2 μ := memLp_of_continuousOn_Icc hv_cont
  have hp_eq : ∀ k t, pₙ k t = u (σ k) t - (τ (σ k) : ℝ) • A (σ k) t := fun k t ↦ by
    have hτne : (τ (σ k) : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hτ_pos (σ k)).ne'
    simp only [pₙ, A, smul_smul, mul_inv_cancel₀ hτne, one_smul, sub_sub_cancel]
  have hp_lp : ∀ k, MemLp (pₙ k) 2 μ := fun k ↦ by
    have : pₙ k = fun t ↦ u (σ k) t - (τ (σ k) : ℝ) • A (σ k) t := funext (hp_eq k)
    rw [this]
    exact (hu_lp k).sub ((hA_lp (σ k)).const_smul (τ (σ k) : ℝ))
  have hp_strong : Tendsto (fun k ↦ ‖(hp_lp k).toLp (pₙ k) - hv_lp.toLp v‖) atTop (𝓝 0) := by
    have hu_strong : Tendsto (fun k ↦ ‖(hu_lp k).toLp (u (σ k)) - hv_lp.toLp v‖) atTop (𝓝 0) :=
      tendsto_norm_toLp_sub_of_tendstoUniformlyOn hφ.T_pos.le hu_lp hv_lp
        (tendstoUniformlyOn_comp_index hunif hσ_mono.tendsto_atTop)
    have hrem : Tendsto (fun k ↦ (τ (σ k) : ℝ) * Real.sqrt M_A) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ (τ (σ k) : ℝ)) atTop (𝓝 0) := hτ_lim.comp hσ_mono.tendsto_atTop
      simpa only [zero_mul] using h0.mul tendsto_const_nhds
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [add_zero] using hu_strong.add hrem)
    have htoLp_eq : (hp_lp k).toLp (pₙ k) =
        (hu_lp k).toLp (u (σ k)) - (τ (σ k) : ℝ) • (hA_lp (σ k)).toLp (A (σ k)) := by
      refine Lp.ext_iff.2 ?_
      filter_upwards [(hp_lp k).coeFn_toLp, (hu_lp k).coeFn_toLp, (hA_lp (σ k)).coeFn_toLp,
        Lp.coeFn_sub ((hu_lp k).toLp (u (σ k))) ((τ (σ k) : ℝ) • (hA_lp (σ k)).toLp (A (σ k))),
        Lp.coeFn_smul (τ (σ k) : ℝ) ((hA_lp (σ k)).toLp (A (σ k)))] with t h1 h2 h3 h4 h5
      rw [h1, h4, Pi.sub_apply, h5, Pi.smul_apply, h2, h3, hp_eq]
    rw [htoLp_eq, sub_right_comm]
    calc
      ‖((hu_lp k).toLp (u (σ k)) - hv_lp.toLp v) -
          (τ (σ k) : ℝ) • (hA_lp (σ k)).toLp (A (σ k))‖
        ≤ ‖(hu_lp k).toLp (u (σ k)) - hv_lp.toLp v‖ +
            ‖(τ (σ k) : ℝ) • (hA_lp (σ k)).toLp (A (σ k))‖ := norm_sub_le _ _
      _ = ‖(hu_lp k).toLp (u (σ k)) - hv_lp.toLp v‖ +
            (τ (σ k) : ℝ) * ‖(hA_lp (σ k)).toLp (A (σ k))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (τ (σ k)).coe_nonneg]
      _ ≤ ‖(hu_lp k).toLp (u (σ k)) - hv_lp.toLp v‖ + (τ (σ k) : ℝ) * Real.sqrt M_A :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hA_norm (σ k)) (τ (σ k)).coe_nonneg)
  -- Apply Minty-trick demiclosedness on (0, T).
  have hmem_sub : ∀ k, ∀ᵐ t ∂μ, A (σ k) t ∈ subdifferential (innerₗ H) (φ t) (pₙ k t) := fun k ↦ by
    filter_upwards [hφ.ae_mem_sdiff] with t ht
    exact TauCeti.smul_sub_proximalMap_mem_subdifferential
      (PaperLib.GradientFlow.IsYotsutaniPotentialFamily.isProper hφ ht)
      (hφ.convex_epigraph t ht) (hφ.lsc t ht) (hτ_pos (σ k)) (u (σ k) t)
  have hae_sub :=
    PaperLib.GradientFlow.IsYotsutaniPotentialFamily.ae_mem_subdifferential_of_strong_weak_limit
      hφ le_rfl hφ.T_pos le_rfl
    hp_lp hv_lp (fun k ↦ hA_lp (σ k)) hξ_lp hp_strong hξ_weak' hmem_sub
  -- Assemble strong solution and all estimates.
  have hv_sol : IsNonautonomousSubdiffStrongSolution φ T g v₀ v := by
    refine ⟨hv0, hv_cont, fun a b ha hab hb ↦ hv_ac.mono ?_, ?_⟩
    · rw [uIcc_of_le hab, uIcc_of_le hφ.T_pos.le]
      exact Icc_subset_Icc ha.le hb.le
    · filter_upwards [hv_deriv, hae_sub] with t hdt hsub
      exact ⟨hsub.1, hsub.2.1, g t - ξ t, hdt, by simpa only [sub_sub_cancel] using hsub.2.2⟩
  have hξ_sq_le : ∫ t in Ioo 0 T, ‖ξ t‖ ^ 2 ≤ M_A := by
    rw [← norm_toLp_sq_eq_integral_norm_sq hξ_lp, hξ_toLp]
    calc
      ‖ξ_lp‖ ^ 2 ≤ (Real.sqrt M_A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2
      _ = M_A := Real.sq_sqrt hMA
  refine ⟨v, ξ, hξ_lp, hv_sol, hv_norm, hv_phi, hξ_sq_le, hv_ftc, ?_, ?_⟩
  · filter_upwards [hv_deriv, hae_sub] with t hdt hsub
    exact ⟨hdt, hsub.2.2⟩
  · intro δ M_δ hδ0 _ hMδ hint
    exact integral_norm_sq_Ioo_le_of_tendsto_weak hδ0.le hMδ
      (fun k ↦ hA_lp (σ k)) hξ_weak (fun k ↦ hint (hτ_pos (σ k)) (hτ_le (σ k)) (hu (σ k)))

end DomainExistence

/-! ### Part 2: Yotsutani existence for general `v₀ ∈ closure (dom φ₀)` -/

section Existence

/-- **Yotsutani's existence theorem for nonautonomous subdifferential evolutions.** Let `H` be a
real Hilbert space, `φ : ℝ → H → EReal` a Yotsutani potential family on `[0, T]` with null set
`Z ⊆ (0, T]` and power `α ∈ [0, 1]`, `v₀ ∈ closure {x : H | φ 0 x ≠ ⊤}`, and
`g ∈ L²(0, T; H)`. Then there exists a strong solution `v : ℝ → H` on `[0, T]` to
`v'(t) + ∂φ_t(v(t)) ∋ g(t)` with initial value `v 0 = v₀`.

Reference: S. Yotsutani, *Evolution equations associated with the subdifferentials*, J. Math. Soc.
Japan 31 (1979), 623–646, Theorem I & §2. -/
theorem yotsutani_strongSolution_exists
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {Z : Set ℝ} {alpha : ℝ} {phi : ℝ → H → EReal}
    (hphi : IsYotsutaniPotentialFamily T Z alpha phi)
    {v0 : H} (hv0 : v0 ∈ closure {x : H | phi 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → H, IsNonautonomousSubdiffStrongSolution phi T g v0 v := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  -- Approximate v0 by a sequence v0n in dom(phi 0).
  have happrox : ∀ n : ℕ, ∃ x : H, phi 0 x ≠ ⊤ ∧ dist x v0 < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    obtain ⟨x, hx_mem, hx_dist⟩ :=
      Metric.mem_closure_iff.1 hv0 ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨x, hx_mem, by simpa only [dist_comm] using hx_dist⟩
  choose v0n hv0n_top hv0n_dist using happrox
  have hv0n_lim : Tendsto v0n atTop (𝓝 v0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hv0n_dist n).le) ?_
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  set R_v : ℝ := ‖v0‖ + 1
  have hRv_nn : 0 ≤ R_v := by positivity
  have hv0n_norm : ∀ n : ℕ, ‖v0n n‖ ≤ R_v := fun n ↦ by
    have h1 : ‖v0n n - v0‖ ≤ 1 := by
      have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (dist_eq_norm (v0n n) v0 ▸ (hv0n_dist n).le).trans hle
    have h2 : ‖v0n n‖ ≤ ‖v0n n - v0‖ + ‖v0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v0n n - v0) v0
    linarith
  set M_g : ℝ := ‖hg.toLp g‖
  have hMg_nn : 0 ≤ M_g := norm_nonneg _
  -- Construct domain strong solutions vn n with interior Yosida L² control.
  have hex_n : ∀ n, ∃ (vn ξn : ℝ → H) (hξn : MemLp ξn 2 μ),
      IsNonautonomousSubdiffStrongSolution phi T g (v0n n) vn ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T → vn t - vn s = ∫ r in s..t, (g r - ξn r)) ∧
      (∀ᵐ t ∂μ, ξn t ∈ subdifferential (innerₗ H) (phi t) (vn t)) ∧
      (∀ {δ M_δ : ℝ}, 0 < δ → δ < T → 0 ≤ M_δ →
        (∀ {τ : ℝ≥0}, 0 < τ → τ ≤ 1 → ∀ {u : ℝ → H}, IsMoreauODESolution phi T τ g (v0n n) u →
          (∫ t in Ioo δ T, ‖(τ : ℝ)⁻¹ • (u t - proximalMap (phi t) τ (u t))‖ ^ 2) ≤ M_δ) →
        (∫ t in Ioo δ T, ‖ξn t‖ ^ 2) ≤ M_δ) := by
    intro n
    obtain ⟨R_u, M_Φ, M_A, _, hMA, hdom⟩ :=
      PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreauODE_dom_bound
        hphi (M_0 := (phi 0 (v0n n)).toReal) hRv_nn hMg_nn
    obtain ⟨vn, ξn, hξn, hsol, _, _, _, hftc, hae, hint⟩ :=
      exists_strongSolution_with_bounds_of_dom hphi hg hMA
        (fun {_} hτ hτ1 {_} hu ↦ hdom hτ hτ1 (hv0n_norm n) (hv0n_top n) le_rfl hg le_rfl hu)
    exact ⟨vn, ξn, hξn, hsol, hftc, hae.mono fun _ h ↦ h.2, hint⟩
  choose vn ξn hξn hvn_sol hvn_ftc hvn_sub hvn_int using hex_n
  -- Uniform convergence vn → v on [0, T] by contraction stability.
  have hcauchy : ∀ m n, ∀ t ∈ Icc 0 T,
      ‖vn m t - vn n t‖ ^ 2 ≤ 2 * ((m : ℝ) + 1)⁻¹ ^ 2 + 2 * ((n : ℝ) + 1)⁻¹ ^ 2 := by
    intro m n t ht
    have hcon := (hvn_sol m).norm_sub_le (hvn_sol n) ht
    have htri : ‖v0n m - v0n n‖ ≤ ((m : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ := by
      calc
        ‖v0n m - v0n n‖ = dist (v0n m) (v0n n) := (dist_eq_norm _ _).symm
        _ ≤ dist (v0n m) v0 + dist v0 (v0n n) := dist_triangle _ _ _
        _ = dist (v0n m) v0 + dist (v0n n) v0 := by rw [dist_comm v0]
        _ ≤ ((m : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ := add_le_add (hv0n_dist m).le (hv0n_dist n).le
    have hle : ‖vn m t - vn n t‖ ≤ ((m : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ := hcon.trans htri
    nlinarith [sq_nonneg (((m : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹), norm_nonneg (vn m t - vn n t)]
  have ha_lim : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_pow two_ne_zero, mul_zero] using tendsto_const_nhds.mul (h0.pow 2)
  obtain ⟨v, hv_cont, hunif⟩ :=
    exists_uniformLimit_of_uniformCauchy_sq (fun n ↦ (hvn_sol n).continuousOn) ha_lim hcauchy
  have hpt : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ vn n t) atTop (𝓝 (v t)) := fun t ht ↦
    hunif.tendsto_at ht
  have hv0_eq : v 0 = v0 := tendsto_nhds_unique (hpt 0 ⟨le_rfl, hphi.T_pos.le⟩)
    (by simpa only [(hvn_sol _).apply_zero] using hv0n_lim)
  -- Local absolute continuity and a.e. subdifferential inclusion on every (a, b) ⊂ (0, T).
  have hloc : ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < T →
      AbsolutelyContinuousOnInterval v a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        phi t (v t) ≠ ⊤ ∧ phi t (v t) ≠ ⊥ ∧
          ∃ w' : H, HasDerivAt v w' t ∧ g t - w' ∈ subdifferential (innerₗ H) (phi t) (v t) := by
    intro a b ha hab hb
    let ν : Measure ℝ := volume.restrict (Ioo a b)
    have hle_meas : ν ≤ μ := Measure.restrict_mono (Ioo_subset_Ioo ha.le hb.le) le_rfl
    obtain ⟨_, M_a, _, hMa_nn, hint_a⟩ :=
      PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreauODE_interior_bound
        hphi hRv_nn hMg_nn ha (hab.trans hb)
    have hξn_ν : ∀ n, MemLp (ξn n) 2 ν := fun n ↦ (hξn n).mono_measure hle_meas
    have hg_ν : MemLp g 2 ν := hg.mono_measure hle_meas
    have hξn_norm : ∀ n, ‖(hξn_ν n).toLp (ξn n)‖ ≤ Real.sqrt M_a := fun n ↦ by
      refine norm_toLp_le_sqrt_of_integral_norm_sq_le (hξn_ν n) ?_
      have hsq_int : IntegrableOn (fun t ↦ ‖ξn n t‖ ^ 2) (Ioo 0 T) volume :=
        (hξn n).norm.integrable_sq
      have h1 : ∫ t in Ioo a b, ‖ξn n t‖ ^ 2 ≤ ∫ t in Ioo a T, ‖ξn n t‖ ^ 2 :=
        setIntegral_mono_set (hsq_int.mono_set (Ioo_subset_Ioo_left ha.le))
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Ioo_subset_Ioo_right hb.le))
      refine h1.trans (hvn_int n ha (hab.trans hb) hMa_nn fun {_} hτ hτ1 {_} hu ↦ ?_)
      exact (hint_a hτ hτ1 (hv0n_norm n) hg le_rfl hu).2
    obtain ⟨ξ_lp, σ, hσ_mono, _, hξ_weak⟩ := exists_subseq_tendsto_toWeakSpace_Lp hξn_norm
    let ξ : ℝ → H := ⇑ξ_lp
    have hξ_lp : MemLp ξ 2 ν := Lp.memLp ξ_lp
    have hξ_toLp : hξ_lp.toLp ξ = ξ_lp := Lp.toLp_coeFn ξ_lp (Lp.memLp ξ_lp)
    have hξ_weak' : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 ν) ((hξn_ν (σ k)).toLp (ξn (σ k))))
        atTop (𝓝 (toWeakSpace ℝ (Lp H 2 ν) (hξ_lp.toLp ξ))) := by
      simpa only [hξ_toLp] using hξ_weak
    have hderiv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 ν)
          ((hg_ν.sub (hξn_ν (σ k))).toLp (fun t ↦ g t - ξn (σ k) t)))
        atTop (𝓝 (toWeakSpace ℝ (Lp H 2 ν) ((hg_ν.sub hξ_lp).toLp (fun t ↦ g t - ξ t)))) :=
      tendsto_toWeakSpace_toLp_sub (fun _ ↦ hg_ν) (fun k ↦ hξn_ν (σ k)) hg_ν hξ_lp
        tendsto_const_nhds hξ_weak'
    obtain ⟨_, hv_ac_ab, hv_deriv_ab⟩ :=
      absolutelyContinuousOnInterval_of_tendsto_weak_deriv hab
        (fun t ht ↦ (hpt t ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩).comp hσ_mono.tendsto_atTop)
        (fun k ↦ hg_ν.sub (hξn_ν (σ k))) (hg_ν.sub hξ_lp)
        (fun k s t has hst htb ↦ hvn_ftc (σ k) s t (ha.le.trans has) hst (htb.trans hb.le))
        hderiv_weak
    have hvn_ν : ∀ k, MemLp (vn (σ k)) 2 ν := fun k ↦
      memLp_of_continuousOn_Icc ((hvn_sol (σ k)).continuousOn.mono (Icc_subset_Icc ha.le hb.le))
    have hv_ν : MemLp v 2 ν := memLp_of_continuousOn_Icc (hv_cont.mono (Icc_subset_Icc ha.le hb.le))
    have hv_strong : Tendsto (fun k ↦ ‖(hvn_ν k).toLp (vn (σ k)) - hv_ν.toLp v‖) atTop (𝓝 0) :=
      tendsto_norm_toLp_sub_of_tendstoUniformlyOn hab.le hvn_ν hv_ν
        (tendstoUniformlyOn_comp_index (hunif.mono (Icc_subset_Icc ha.le hb.le))
          hσ_mono.tendsto_atTop)
    have hae_sub :=
      PaperLib.GradientFlow.IsYotsutaniPotentialFamily.ae_mem_subdifferential_of_strong_weak_limit
        hphi ha.le hab hb.le
      hvn_ν hv_ν (fun k ↦ hξn_ν (σ k)) hξ_lp hv_strong hξ_weak'
      (fun k ↦ ae_mono hle_meas (hvn_sub (σ k)))
    refine ⟨hv_ac_ab, ?_⟩
    filter_upwards [hv_deriv_ab, hae_sub] with t hdt hsub
    exact ⟨hsub.1, hsub.2.1, g t - ξ t, hdt, by simpa only [sub_sub_cancel] using hsub.2.2⟩
  -- Assemble global strong solution on [0, T] by exhausting (0, T) with open subintervals.
  refine ⟨v, hv0_eq, hv_cont, fun a b ha hab hb ↦ ?_, ?_⟩
  · rcases hab.eq_or_lt with rfl | hlt
    · exact (hloc (by linarith : 0 < a / 2) (by linarith) hb).1.mono
        (by rw [uIcc_of_le le_rfl, uIcc_of_le (by linarith : a / 2 ≤ a)]; exact fun _ hx ↦
          ⟨by linarith [hx.1], hx.2⟩)
    · exact (hloc ha hlt hb).1
  · set a : ℕ → ℝ := fun k ↦ T / ((k : ℝ) + 3)
    set b : ℕ → ℝ := fun k ↦ T - T / ((k : ℝ) + 3)
    have hT := hphi.T_pos
    have ha_pos : ∀ k, 0 < a k := fun k ↦ by positivity
    have hab_lt : ∀ k, a k < b k := fun k ↦ by
      simp only [a, b]
      have h3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : T / ((k : ℝ) + 3) ≤ T / 3 := div_le_div_of_nonneg_left hT.le (by norm_num) h3
      linarith
    have hb_lt : ∀ k, b k < T := fun k ↦ by simp only [b]; linarith [ha_pos k]
    have hcover : Ioo 0 T = ⋃ k : ℕ, Ioo (a k) (b k) := by
      ext t
      simp only [mem_iUnion, mem_Ioo]
      constructor
      · intro ⟨ht0, htT⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (T / min t (T - t))
        refine ⟨k, ?_, ?_⟩
        · have hm : 0 < min t (T - t) := lt_min ht0 (sub_pos.2 htT)
          have h1 : T / ((k : ℝ) + 3) < min t (T - t) :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3)).2 <|
              by have := (div_lt_iff₀ hm).1 hk; nlinarith
          exact h1.trans_le (min_le_left _ _)
        · have hm : 0 < min t (T - t) := lt_min ht0 (sub_pos.2 htT)
          have h1 : T / ((k : ℝ) + 3) < min t (T - t) :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 3)).2 <|
              by have := (div_lt_iff₀ hm).1 hk; nlinarith
          have h2 : T / ((k : ℝ) + 3) < T - t := h1.trans_le (min_le_right _ _)
          simp only [b]; linarith
      · rintro ⟨k, h1, h2⟩
        exact ⟨(ha_pos k).trans h1, h2.trans (hb_lt k)⟩
    rw [hcover, ae_restrict_iUnion_iff]
    exact fun k ↦ (hloc (ha_pos k) (hab_lt k) (hb_lt k)).2

end Existence

/-! ### Part 3: Guillaume–Syam weak-to-uniform complete continuity -/

section CompleteContinuity

private theorem guillaumeSyam_completeContinuity_of_dom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {Z : Set ℝ} {alpha : ℝ} {phi : ℝ → H → EReal}
    (hphi : IsYotsutaniPotentialFamily T Z alpha phi)
    (hcpt : HasCompactSublevelOnBounded T Z phi)
    {v0 : H} (hv0_top : phi 0 v0 ≠ ⊤)
    {gn : ℕ → ℝ → H} {g : ℝ → H}
    (hgn : ∀ n, MemLp (gn n) 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T)))
        ((hgn n).toLp (gn n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T))) (hg.toLp g))))
    {vn : ℕ → ℝ → H} {v : ℝ → H}
    (hvn : ∀ n, IsNonautonomousSubdiffStrongSolution phi T (gn n) v0 (vn n))
    (hv : IsNonautonomousSubdiffStrongSolution phi T g v0 v) :
    TendstoUniformlyOn vn v atTop (Icc 0 T) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  -- Uniform L² bound on gn via weak convergence (Banach–Steinhaus).
  have hbdd_gn := hweak.isBounded_range_of_toWeakSpace
  obtain ⟨M0, hM0⟩ := hbdd_gn.subset_closedBall (0 : Lp H 2 μ)
  set M_g : ℝ := max M0 (‖hg.toLp g‖)
  have hMg_nn : 0 ≤ M_g := le_trans (norm_nonneg _) (le_max_right _ _)
  have hgn_le : ∀ n, ‖(hgn n).toLp (gn n)‖ ≤ M_g := fun n ↦ by
    have hmem : (hgn n).toLp (gn n) ∈ Metric.closedBall (0 : Lp H 2 μ) M0 :=
      hM0 ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  -- Obtain uniform-in-n energy, norm, and Yosida L² bounds for all gn n.
  obtain ⟨R_u, M_Φ, M_A, _, hMA, hdom⟩ :=
    PaperLib.GradientFlow.IsYotsutaniPotentialFamily.exists_uniform_moreauODE_dom_bound hphi (R_v :=
      ‖v0‖) (M_g := M_g)
      (M_0 := (phi 0 v0).toReal) (norm_nonneg _) hMg_nn
  have hex_n : ∀ n, ∃ (ξn : ℝ → H) (hξn : MemLp ξn 2 μ),
      (∀ t ∈ Icc 0 T, ‖vn n t‖ ≤ R_u) ∧
      (∀ t ∈ Icc 0 T \ Z, phi t (vn n t) ≤ (M_Φ : EReal)) ∧
      (∫ t in Ioo 0 T, ‖ξn t‖ ^ 2) ≤ M_A ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ T → vn n t - vn n s = ∫ r in s..t, (gn n r - ξn r)) ∧
      (∀ᵐ t ∂μ, ξn t ∈ subdifferential (innerₗ H) (phi t) (vn n t)) := by
    intro n
    obtain ⟨wn, ξn, hξn, hwn_sol, hwn_norm, hwn_phi, hξ_sq, hwn_ftc, hwn_ae, _⟩ :=
      exists_strongSolution_with_bounds_of_dom hphi (hgn n) hMA
        (fun {_} hτ hτ1 {_} hu ↦ hdom hτ hτ1 le_rfl hv0_top le_rfl (hgn n) (hgn_le n) hu)
    have heq : ∀ t ∈ Icc 0 T, vn n t = wn t := (hvn n).eq_of_eq hwn_sol
    refine ⟨ξn, hξn, fun t ht ↦ by rw [heq t ht]; exact hwn_norm t ht,
      fun t ht ↦ by rw [heq t ht.1]; exact hwn_phi t ht, hξ_sq,
      fun s t hs hst ht ↦ by
        rw [heq t ⟨hs.trans hst, ht⟩, heq s ⟨hs, hst.trans ht⟩]
        exact hwn_ftc s t hs hst ht, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hwn_ae] with t ht hsub
    rw [heq t (Ioo_subset_Icc_self ht)]
    exact hsub.2
  choose ξn hξn hvn_norm hvn_phi hξn_sq hvn_ftc hvn_sub using hex_n
  -- Uniform 1/2-Hölder continuity of vn on [0, T].
  set C : ℝ := M_g + Real.sqrt M_A
  have hC_nn : 0 ≤ C := by positivity
  have hholder : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖vn n t - vn n s‖ ≤ C * Real.sqrt |t - s| := by
    intro n s hs t ht
    have h1 := holder_of_ftc_memLp ((hgn n).sub (hξn n)) (hvn_ftc n) hs ht
    have h2 : ‖((hgn n).sub (hξn n)).toLp (fun r ↦ gn n r - ξn n r)‖ ≤ C := by
      have hsub : ((hgn n).sub (hξn n)).toLp (fun r ↦ gn n r - ξn n r) =
          (hgn n).toLp (gn n) - (hξn n).toLp (ξn n) :=
        MemLp.toLp_sub (hgn n) (hξn n)
      rw [hsub]
      calc
        ‖(hgn n).toLp (gn n) - (hξn n).toLp (ξn n)‖
          ≤ ‖(hgn n).toLp (gn n)‖ + ‖(hξn n).toLp (ξn n)‖ := norm_sub_le _ _
        _ ≤ M_g + Real.sqrt M_A :=
            add_le_add (hgn_le n) (norm_toLp_le_sqrt_of_integral_norm_sq_le (hξn n) (hξn_sq n))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  -- Prove uniform convergence by contradiction using subsequence extraction + uniqueness.
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨ρ, hρ_mono, hρ_bad⟩ := extraction_of_frequently_atTop hfreq
  -- Extract uniformly convergent subsequence via Arzelà–Ascoli off Z.
  have hcpt_sub : ∀ t ∈ Icc 0 T \ Z, ∃ K : Set H, IsCompact K ∧ ∀ k, vn (ρ k) t ∈ K := fun t ht ↦
    ⟨{w : H | phi t w ≤ (M_Φ : EReal) ∧ ‖w‖ ≤ R_u}, hcpt.isCompact ht M_Φ R_u,
      fun k ↦ ⟨hvn_phi (ρ k) t ht, hvn_norm (ρ k) t ht.1⟩⟩
  obtain ⟨w, σ, hσ_mono, hw_cont, hw_unif⟩ :=
    exists_subseq_tendstoUniformlyOn_of_holder_compact_sdiff hphi.T_pos hphi.measure_null hC_nn
      (fun k ↦ hholder (ρ k)) hcpt_sub
  -- Extract weakly convergent subsequence of ξn along ρ ∘ σ.
  have hξ_bdd : ∀ m, ‖(hξn (ρ (σ m))).toLp (ξn (ρ (σ m)))‖ ≤ Real.sqrt M_A := fun m ↦
    norm_toLp_le_sqrt_of_integral_norm_sq_le (hξn (ρ (σ m))) (hξn_sq (ρ (σ m)))
  obtain ⟨ξ_lp, τ, hτ_mono, _, hξ_weak⟩ := exists_subseq_tendsto_toWeakSpace_Lp hξ_bdd
  let ξ : ℝ → H := ⇑ξ_lp
  have hξ_lp : MemLp ξ 2 μ := Lp.memLp ξ_lp
  have hξ_toLp : hξ_lp.toLp ξ = ξ_lp := Lp.toLp_coeFn ξ_lp (Lp.memLp ξ_lp)
  set idx : ℕ → ℕ := fun j ↦ ρ (σ (τ j))
  have hidx_mono : StrictMono idx := hρ_mono.comp (hσ_mono.comp hτ_mono)
  have hξ_weak' : Tendsto (fun j ↦ toWeakSpace ℝ (Lp H 2 μ) ((hξn (idx j)).toLp (ξn (idx j))))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hξ_lp.toLp ξ))) := by
    simpa only [hξ_toLp] using hξ_weak
  have hg_weak' : Tendsto (fun j ↦ toWeakSpace ℝ (Lp H 2 μ) ((hgn (idx j)).toLp (gn (idx j))))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hg.toLp g))) :=
    hweak.comp hidx_mono.tendsto_atTop
  have hderiv_weak : Tendsto (fun j ↦ toWeakSpace ℝ (Lp H 2 μ)
        (((hgn (idx j)).sub (hξn (idx j))).toLp (fun t ↦ gn (idx j) t - ξn (idx j) t)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) ((hg.sub hξ_lp).toLp (fun t ↦ g t - ξ t)))) :=
    tendsto_toWeakSpace_toLp_sub (fun j ↦ hgn (idx j)) (fun j ↦ hξn (idx j)) hg hξ_lp
      hg_weak' hξ_weak'
  have hw_unif_τ : TendstoUniformlyOn (fun j ↦ vn (idx j)) w atTop (Icc 0 T) :=
    tendstoUniformlyOn_comp_index (u := fun k ↦ vn (ρ (σ k))) hw_unif hτ_mono.tendsto_atTop
  -- Identify w as a strong solution of (phi, T, g, v0).
  obtain ⟨_, hw_ac, hw_deriv⟩ :=
    absolutelyContinuousOnInterval_of_tendsto_weak_deriv hphi.T_pos
      (fun t ht ↦ hw_unif_τ.tendsto_at ht)
      (fun j ↦ (hgn (idx j)).sub (hξn (idx j))) (hg.sub hξ_lp)
      (fun j ↦ hvn_ftc (idx j)) hderiv_weak
  have hvn_lp : ∀ j, MemLp (vn (idx j)) 2 μ := fun j ↦
    memLp_of_continuousOn_Icc (hvn (idx j)).continuousOn
  have hw_lp : MemLp w 2 μ := memLp_of_continuousOn_Icc hw_cont
  have hw_strong : Tendsto (fun j ↦ ‖(hvn_lp j).toLp (vn (idx j)) - hw_lp.toLp w‖) atTop (𝓝 0) :=
    tendsto_norm_toLp_sub_of_tendstoUniformlyOn hphi.T_pos.le hvn_lp hw_lp hw_unif_τ
  have hae_sub :=
    PaperLib.GradientFlow.IsYotsutaniPotentialFamily.ae_mem_subdifferential_of_strong_weak_limit
      hphi le_rfl hphi.T_pos le_rfl
    hvn_lp hw_lp (fun j ↦ hξn (idx j)) hξ_lp hw_strong hξ_weak' (fun j ↦ hvn_sub (idx j))
  have hw0 : w 0 = v0 := tendsto_nhds_unique (hw_unif_τ.tendsto_at ⟨le_rfl, hphi.T_pos.le⟩)
    (by simpa only [(hvn _).apply_zero] using tendsto_const_nhds)
  have hw_sol : IsNonautonomousSubdiffStrongSolution phi T g v0 w := by
    refine ⟨hw0, hw_cont, fun a b ha hab hb ↦ hw_ac.mono ?_, ?_⟩
    · rw [uIcc_of_le hab, uIcc_of_le hphi.T_pos.le]
      exact Icc_subset_Icc ha.le hb.le
    · filter_upwards [hw_deriv, hae_sub] with t hdt hsub
      exact ⟨hsub.1, hsub.2.1, g t - ξ t, hdt, by simpa only [sub_sub_cancel] using hsub.2.2⟩
  -- Uniqueness identifies w = v on [0, T], contradicting hρ_bad.
  have hw_eq_v : ∀ t ∈ Icc 0 T, w t = v t := hw_sol.eq_of_eq hv
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hw_unif_τ) ε hε)
  obtain ⟨t, ht, hbad⟩ := hρ_bad (σ (τ J))
  have hgood := hJ J le_rfl t ht
  rw [hw_eq_v t ht] at hgood
  exact (not_lt_of_ge hbad) hgood

/-- **Guillaume–Syam weak-to-uniform complete continuity of the nonautonomous subdifferential
solution map.** Let `φ : ℝ → H → EReal` be a Yotsutani potential family on `[0, T]` satisfying
`HasCompactSublevelOnBounded T Z φ`, and let `v₀ ∈ closure {x : H | φ 0 x ≠ ⊤}`. If
`gₙ ⇀ g` weakly in `L²(0, T; H)` and `vₙ, v` are strong solutions with initial datum `v₀` and
forcings `gₙ, g`, then `vₙ` converges uniformly to `v` on `[0, T]`.

References: S. Guillaume–A. Syam (2005), *Electron. J. Qual. Theory Differ. Equ.* 2005:22,
Thm. 4.1; P. E. Kloeden–J. Simsen–M. Stefanello Simsen (2017), *J. Math. Anal. Appl.* 445(1),
513–531, Lemma 1. -/
theorem guillaumeSyam_completeContinuity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {Z : Set ℝ} {alpha : ℝ} {phi : ℝ → H → EReal}
    (hphi : IsYotsutaniPotentialFamily T Z alpha phi)
    (hcpt : HasCompactSublevelOnBounded T Z phi)
    {v0 : H} (hv0 : v0 ∈ closure {x : H | phi 0 x ≠ ⊤})
    {gn : ℕ → ℝ → H} {g : ℝ → H}
    (hgn : ∀ n, MemLp (gn n) 2 (volume.restrict (Ioo 0 T)))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T)))
        ((hgn n).toLp (gn n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo 0 T))) (hg.toLp g))))
    {vn : ℕ → ℝ → H} {v : ℝ → H}
    (hvn : ∀ n, IsNonautonomousSubdiffStrongSolution phi T (gn n) v0 (vn n))
    (hv : IsNonautonomousSubdiffStrongSolution phi T g v0 v) :
    TendstoUniformlyOn vn v atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨w0, hw0_top, hw0_dist⟩ :=
    Metric.mem_closure_iff.1 hv0 (ε / 3) (by positivity)
  have hw0_cl : w0 ∈ closure {x : H | phi 0 x ≠ ⊤} := subset_closure hw0_top
  choose wn hwn using fun n ↦ yotsutani_strongSolution_exists hphi hw0_cl (hgn n)
  obtain ⟨w, hw⟩ := yotsutani_strongSolution_exists hphi hw0_cl hg
  have hunif_w := guillaumeSyam_completeContinuity_of_dom hphi hcpt hw0_top hgn hg hweak hwn hw
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 hunif_w) (ε / 3) (by positivity))
  refine Filter.eventually_atTop.2 ⟨N, fun n hn t ht ↦ ?_⟩
  have h1 : dist (v t) (w t) < ε / 3 := by
    rw [dist_eq_norm]
    exact (hv.norm_sub_le hw ht).trans_lt (by simpa only [dist_eq_norm] using hw0_dist)
  have h2 : dist (w t) (wn n t) < ε / 3 := hN n hn t ht
  have h3 : dist (wn n t) (vn n t) < ε / 3 := by
    rw [dist_eq_norm]
    refine ((hwn n).norm_sub_le (hvn n) ht).trans_lt ?_
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hw0_dist
  linarith [dist_triangle (v t) (w t) (vn n t), dist_triangle (w t) (wn n t) (vn n t)]

end CompleteContinuity

/-! ### Uniqueness and combined existence-uniqueness -/

section Uniqueness

/-- **Unconditional contraction uniqueness on `[0, T]` for nonautonomous subdifferential strong
solutions.** Any two strong solutions sharing the potential `φ`, forcing `g`, and initial datum
`v₀` agree identically at every `t ∈ Icc 0 T`. -/
theorem isNonautonomousSubdiffStrongSolution_unique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} {φ : ℝ → H → EReal} {g : ℝ → H} {v₀ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsNonautonomousSubdiffStrongSolution φ T g v₀ v₁)
    (hv₂ : IsNonautonomousSubdiffStrongSolution φ T g v₀ v₂) :
    ∀ t ∈ Icc 0 T, v₁ t = v₂ t :=
  hv₁.eq_of_eq hv₂

/-- **Existence and uniqueness on `[0, T]` for Yotsutani nonautonomous subdifferential flows.**
Combines `GradientFlow.yotsutani_strongSolution_exists` with the unconditional contraction
uniqueness theorem `GradientFlow.IsNonautonomousSubdiffStrongSolution.eq_of_eq`. -/
theorem yotsutani_strongSolution_existsUnique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {v₀ : H} (hv₀ : v₀ ∈ closure {x : H | φ 0 x ≠ ⊤})
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → H, IsNonautonomousSubdiffStrongSolution φ T g v₀ v ∧
      ∀ w : ℝ → H, IsNonautonomousSubdiffStrongSolution φ T g v₀ w →
        ∀ t ∈ Icc 0 T, w t = v t := by
  obtain ⟨v, hv⟩ := yotsutani_strongSolution_exists hφ hv₀ hg
  exact ⟨v, hv, fun w hw ↦ hw.eq_of_eq hv⟩

end Uniqueness

end GradientFlow

end
