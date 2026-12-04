/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.OseenRenorm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Local $L^q(\mathbb{T}_1 \times B_R)$ Bounds for Renormalized Smooth Oseen Solutions

This module proves `exists_renorm_local_lq_bound`: for every $1 < q < \infty$, $\lambda > 0$,
and $R > 0$, there exists $K = K(q, \lambda, R) > 0$ such that for all
$F \in \mathrm{AnnulusTrigPoly}$,
$$\|u_F\|_{L^q(\mathbb{T}_1 \times B_R)} + \|Du_F\|_{L^q(\mathbb{T}_1 \times B_R)} +
\|p_F\|_{L^q(\mathbb{T}_1 \times B_R)} \le K \|F\|_{L^q(\mathbb{T}_1 \times \mathbb{R}^3)}.$$
-/

public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set
open PaperLib.Analysis.StokesOseenExterior
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 1: Local $L^q$ and Weighted Ball-Integral Helpers -/

section LocalLpHelpers

private lemma memLp_of_ae_bound_lt_top {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ} (hq : 0 < q) (hμ : μ Set.univ < ⊤) {f : α → E}
    (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    MemLp f (ENNReal.ofReal q) μ := by
  have hle : eLpNorm f (ENNReal.ofReal q) μ ≤
      eLpNorm (fun _ : α ↦ max 0 B) (ENNReal.ofReal q) μ :=
    eLpNorm_mono_ae hf (hB.mono fun x hx ↦ hx.trans ((le_max_right 0 B).trans (le_abs_self _)))
  refine memLp_iff.2 (hle.trans_lt ?_)
  rw [eLpNorm_const' (max 0 B) (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ.ne)

private lemma memLp_restrict_ball_euclid_of_continuous {E : Type*} [NormedAddCommGroup E]
    {q R : ℝ} (hq : 0 < q) {w : Euclid3 → E} (hw : Continuous w) :
    MemLp w (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) R)) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euclid3) R).exists_bound_of_continuousOn
    hw.continuousOn
  have hfin : (volume.restrict (Metric.ball (0 : Euclid3) R)) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  refine memLp_of_ae_bound_lt_top (B := B) hq hfin hw.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hB x (Metric.ball_subset_closedBall hx)

private lemma memLp_restrict_ball_torus_of_continuous {E : Type*} [NormedAddCommGroup E]
    {q R : ℝ} (hq : 0 < q) {w : AddCircle (1 : ℝ) × Euclid3 → E} (hw : Continuous w) :
    MemLp w (ENNReal.ofReal q)
      ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) := by
  have hK : IsCompact (Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R :
      Set (AddCircle (1 : ℝ) × Euclid3)) :=
    isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) R)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  have hfin : ((torusSpaceMeasure 1).restrict
      (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ, torusSpaceMeasure_prod, measure_univ, one_mul]
    exact measure_ball_lt_top
  refine memLp_of_ae_bound_lt_top (B := B) hq hfin hw.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_ball)] with z hz
  exact hB z ⟨Set.mem_univ _, Metric.ball_subset_closedBall hz.2⟩

private lemma lpNorm_restrict_ball_le_of_slice {E G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] {q R R' K : ℝ} (hq : 1 ≤ q) (hK : 0 ≤ K)
    {w : AddCircle (1 : ℝ) × Euclid3 → E} {g : AddCircle (1 : ℝ) × Euclid3 → G}
    (hw : Continuous w) (hg : Continuous g)
    (hslice : ∀ t : AddCircle (1 : ℝ),
      lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R)) ≤
        K * lpNorm (fun x ↦ g (t, x)) (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R'))) :
    lpNorm w (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
      K * lpNorm g (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R')) := by
  have hq0 : 0 < q := by linarith
  have hprod : ∀ r : ℝ,
      (torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) r) =
        (@AddCircle.haarAddCircle 1 _).prod (volume.restrict (Metric.ball (0 : Euclid3) r)) :=
    fun r ↦ by rw [torusSpaceMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmem_g := memLp_restrict_ball_torus_of_continuous (R := R') hq0 hg
  have hslice_pow : ∀ t : AddCircle (1 : ℝ),
      ∫⁻ x in Metric.ball (0 : Euclid3) R, ‖w (t, x)‖ₑ ^ q ≤
        ENNReal.ofReal K ^ q * ∫⁻ x in Metric.ball (0 : Euclid3) R', ‖g (t, x)‖ₑ ^ q := fun t ↦ by
    have hmw : MemLp (fun x ↦ w (t, x)) (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R)) :=
      memLp_restrict_ball_euclid_of_continuous hq0
        (hw.comp (continuous_const.prodMk continuous_id))
    have hmg : MemLp (fun x ↦ g (t, x)) (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R')) :=
      memLp_restrict_ball_euclid_of_continuous hq0
        (hg.comp (continuous_const.prodMk continuous_id))
    have h1 := ENNReal.ofReal_le_ofReal (hslice t)
    rw [ENNReal.ofReal_mul hK, ← toReal_eLpNorm, ← toReal_eLpNorm,
      ENNReal.ofReal_toReal hmw.eLpNorm_lt_top.ne, ENNReal.ofReal_toReal hmg.eLpNorm_lt_top.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hmw.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hmg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h2
    exact h2
  have he_le : eLpNorm w (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
      ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R')) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hw.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, hprod R, hprod R',
      lintegral_prod _ (hw.eNorm.measurable.pow_const q).aemeasurable,
      lintegral_prod _ (hg.eNorm.measurable.pow_const q).aemeasurable]
    have hint_le : ∫⁻ t, (∫⁻ x in Metric.ball (0 : Euclid3) R, ‖w (t, x)‖ₑ ^ q)
          ∂(@AddCircle.haarAddCircle 1 _) ≤
        ENNReal.ofReal K ^ q * ∫⁻ t, (∫⁻ x in Metric.ball (0 : Euclid3) R', ‖g (t, x)‖ₑ ^ q)
          ∂(@AddCircle.haarAddCircle 1 _) := by
      rw [← lintegral_const_mul _ ((hg.eNorm.measurable.pow_const q).lintegral_prod_right')]
      exact lintegral_mono hslice_pow
    calc (∫⁻ t, (∫⁻ x in Metric.ball (0 : Euclid3) R, ‖w (t, x)‖ₑ ^ q)
            ∂(@AddCircle.haarAddCircle 1 _)) ^ (1 / q)
        ≤ (ENNReal.ofReal K ^ q * ∫⁻ t, (∫⁻ x in Metric.ball (0 : Euclid3) R', ‖g (t, x)‖ₑ ^ q)
            ∂(@AddCircle.haarAddCircle 1 _)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ENNReal.ofReal K * (∫⁻ t, (∫⁻ x in Metric.ball (0 : Euclid3) R', ‖g (t, x)‖ₑ ^ q)
            ∂(@AddCircle.haarAddCircle 1 _)) ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hfin : ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal q)
      ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R')) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_g.eLpNorm_lt_top).ne
  have htr := ENNReal.toReal_mono hfin he_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at htr

private lemma lpNorm_restrict_ball_le_global {E : Type*} [NormedAddCommGroup E]
    {q R : ℝ} {w : AddCircle (1 : ℝ) × Euclid3 → E}
    (hw : MemLp w (ENNReal.ofReal q) (torusSpaceMeasure 1)) :
    lpNorm w (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
      lpNorm w (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
  ENNReal.toReal_mono hw.eLpNorm_lt_top.ne (eLpNorm_mono_measure w Measure.restrict_le_self)

private lemma lpNorm_fst_restrict_ball {E : Type*} [NormedAddCommGroup E]
    {q R : ℝ} (hq : 1 ≤ q) {h : AddCircle (1 : ℝ) → E} (hh : Continuous h) :
    lpNorm (fun z : AddCircle (1 : ℝ) × Euclid3 ↦ h z.1) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
      (volume (Metric.ball (0 : Euclid3) R)).toReal ^ (1 / q) *
        lpNorm h (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := by
  have hq0 : 0 < q := by linarith
  have hprod : (torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R) =
      (@AddCircle.haarAddCircle 1 _).prod (volume.restrict (Metric.ball (0 : Euclid3) R)) := by
    rw [torusSpaceMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
  have hcont_fst : Continuous (fun z : AddCircle (1 : ℝ) × Euclid3 ↦ h z.1) :=
    hh.comp continuous_fst
  have heq : eLpNorm (fun z : AddCircle (1 : ℝ) × Euclid3 ↦ h z.1) (ENNReal.ofReal q)
        ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)) =
      (volume (Metric.ball (0 : Euclid3) R)) ^ (1 / q) *
        eLpNorm h (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hcont_fst.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hh.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, hprod,
      lintegral_prod _ (hcont_fst.eNorm.measurable.pow_const q).aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (hh.eNorm.measurable.pow_const q),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm]
  have htr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htr
  exact le_of_eq htr

private lemma lpNorm_weighted_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q M R₀ : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M)
    {ψ : Euclid3 → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ x : Euclid3, x ∉ Metric.ball (0 : Euclid3) R₀ → ψ x = 0)
    (hψ_bound : ∀ x : Euclid3, ‖ψ x‖ ≤ M)
    {w : AddCircle (1 : ℝ) × Euclid3 → E} (hw_cont : Continuous w)
    (hw_mem : MemLp w (ENNReal.ofReal q) (torusSpaceMeasure 1)) :
    lpNorm (fun t : AddCircle (1 : ℝ) ↦ ∫ y : Euclid3, ψ y • w (t, y)) (ENNReal.ofReal q)
        (@AddCircle.haarAddCircle 1 _) ≤
      M * (volume (Metric.ball (0 : Euclid3) R₀)).toReal ^ (1 - 1 / q) *
        lpNorm w (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  have hq0 : 0 < q := by linarith
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  set V : ℝ := (volume (Metric.ball (0 : Euclid3) R₀)).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hpt : ∀ t : AddCircle (1 : ℝ),
      ‖∫ y : Euclid3, ψ y • w (t, y)‖ₑ ≤
        ENNReal.ofReal (M * V ^ (1 - 1 / q)) *
          (∫⁻ y in Metric.ball (0 : Euclid3) R₀, ‖w (t, y)‖ₑ ^ q) ^ (1 / q) := fun t ↦ by
    have hw_sl : Continuous (fun y : Euclid3 ↦ w (t, y)) :=
      hw_cont.comp (continuous_const.prodMk continuous_id)
    have h1 : ‖∫ y : Euclid3, ψ y • w (t, y)‖ₑ ≤
        ∫⁻ y : Euclid3, ‖ψ y • w (t, y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    have h2 : ∫⁻ y : Euclid3, ‖ψ y • w (t, y)‖ₑ =
        ∫⁻ y in Metric.ball (0 : Euclid3) R₀, ‖ψ y • w (t, y)‖ₑ := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Metric.ball (0 : Euclid3) R₀
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hψ_supp y hy, zero_smul, eNorm_zero]
    have h3 : ∫⁻ y in Metric.ball (0 : Euclid3) R₀, ‖ψ y • w (t, y)‖ₑ ≤
        ENNReal.ofReal M * ∫⁻ y in Metric.ball (0 : Euclid3) R₀, ‖w (t, y)‖ₑ := by
      rw [← lintegral_const_mul _ hw_sl.eNorm.measurable]
      refine setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y _ ↦ ?_)
      rw [eNorm_smul, ← ofReal_norm]
      gcongr
      exact hψ_bound y
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict (Metric.ball (0 : Euclid3) R₀)) h1q hw_sl.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hw_sl.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hw_sl.aestronglyMeasurable,
      Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hq0.le]
      at hcomp
    have hV_eq : volume (Metric.ball (0 : Euclid3) R₀) ^ (1 - 1 / q) =
        ENNReal.ofReal (V ^ (1 - 1 / q)) := by
      rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Euclid3)) (r := R₀)).ne,
        ENNReal.ofReal_rpow_of_nonneg hV_nn (by
          have : 1 / q ≤ 1 := div_le_one_of_le₀ hq hq0.le; linarith)]
    calc ‖∫ y : Euclid3, ψ y • w (t, y)‖ₑ
        ≤ ENNReal.ofReal M * ∫⁻ y in Metric.ball (0 : Euclid3) R₀, ‖w (t, y)‖ₑ :=
          h1.trans (h2.symm ▸ h3)
      _ ≤ ENNReal.ofReal M *
            ((∫⁻ y in Metric.ball (0 : Euclid3) R₀, ‖w (t, y)‖ₑ ^ q) ^ (1 / q) *
              volume (Metric.ball (0 : Euclid3) R₀) ^ (1 - 1 / q)) :=
          mul_le_mul_right hcomp _
      _ = ENNReal.ofReal (M * V ^ (1 - 1 / q)) *
            (∫⁻ y in Metric.ball (0 : Euclid3) R₀, ‖w (t, y)‖ₑ ^ q) ^ (1 / q) := by
          rw [hV_eq, ENNReal.ofReal_mul hM]
          ring
  have hcont_int : Continuous (fun t : AddCircle (1 : ℝ) ↦ ∫ y : Euclid3, ψ y • w (t, y)) := by
    have hsupp_ball : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid3) R₀)
        fun y hy ↦ Metric.ball_subset_closedBall (by by_contra hnot; exact hy (hψ_supp y hnot))
    obtain ⟨B, hB⟩ :=
      (isCompact_univ.prod hsupp_ball.isCompact).exists_bound_of_continuousOn hw_cont.continuousOn
    refine continuous_of_dominated
      (bound := fun y : Euclid3 ↦ max 0 (M * B) * Set.indicator (Metric.ball (0 : Euclid3) R₀) 1 y)
      (fun t ↦ (hψ_cont.smul (hw_cont.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (fun t ↦ Eventually.of_forall fun y ↦ ?_)
      ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const (hs := measure_ball_lt_top.ne)) |>.const_mul _)
      (Eventually.of_forall fun y ↦
        continuous_const.smul (hw_cont.comp (continuous_id.prodMk continuous_const)))
    by_cases hy : y ∈ Metric.ball (0 : Euclid3) R₀
    · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one, norm_smul]
      by_cases hψy : ψ y = 0
      · rw [hψy, norm_zero, zero_mul]; exact le_max_left _ _
      · have hmem_ts : y ∈ tsupport ψ := subset_tsupport ψ hψy
        exact (mul_le_mul (hψ_bound y) (hB (t, y) ⟨Set.mem_univ _, hmem_ts⟩)
          (norm_nonneg _) hM).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem hy, mul_zero, hψ_supp y hy, zero_smul, norm_zero]
  set K : ℝ := M * V ^ (1 - 1 / q)
  have hK_nn : 0 ≤ K := by positivity
  have he_le : eLpNorm (fun t : AddCircle (1 : ℝ) ↦ ∫ y : Euclid3, ψ y • w (t, y))
        (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) ≤
      ENNReal.ofReal K * eLpNorm w (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hcont_int.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
        hw_mem.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, torusSpaceMeasure_def,
      lintegral_prod _ (hw_cont.eNorm.measurable.pow_const q).aemeasurable]
    have hpow_le : ∫⁻ t : AddCircle (1 : ℝ), ‖∫ y : Euclid3, ψ y • w (t, y)‖ₑ ^ q
          ∂(@AddCircle.haarAddCircle 1 _) ≤
        ENNReal.ofReal K ^ q * ∫⁻ t : AddCircle (1 : ℝ), (∫⁻ y : Euclid3, ‖w (t, y)‖ₑ ^ q)
          ∂(@AddCircle.haarAddCircle 1 _) := by
      rw [← lintegral_const_mul _ ((hw_cont.eNorm.measurable.pow_const q).lintegral_prod_right')]
      refine lintegral_mono fun t ↦ ?_
      have h1 := ENNReal.rpow_le_rpow (hpt t) hq0.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h1
      exact h1.trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
    calc (∫⁻ t : AddCircle (1 : ℝ), ‖∫ y : Euclid3, ψ y • w (t, y)‖ₑ ^ q
            ∂(@AddCircle.haarAddCircle 1 _)) ^ (1 / q)
        ≤ (ENNReal.ofReal K ^ q * ∫⁻ t : AddCircle (1 : ℝ), (∫⁻ y : Euclid3, ‖w (t, y)‖ₑ ^ q)
            ∂(@AddCircle.haarAddCircle 1 _)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hpow_le (by positivity)
      _ = ENNReal.ofReal K * (∫⁻ t : AddCircle (1 : ℝ), (∫⁻ y : Euclid3, ‖w (t, y)‖ₑ ^ q)
            ∂(@AddCircle.haarAddCircle 1 _)) ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hfin : ENNReal.ofReal K * eLpNorm w (ENNReal.ofReal q) (torusSpaceMeasure 1) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw_mem.eLpNorm_lt_top).ne
  have htr := ENNReal.toReal_mono hfin he_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_nn] at htr

private lemma oseenUnitBallWeight_eq_zero_of_notMem_ball {x : Euclid3}
    (hx : x ∉ Metric.ball (0 : Euclid3) 1) : oseenUnitBallBump.normed volume x = 0 :=
  Function.notMem_support.1 (by rwa [oseenUnitBallBump.support_normed_eq (μ := volume)])

private lemma exists_oseenUnitBallWeight_le :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Euclid3, oseenUnitBallBump.normed volume x ≤ M := by
  obtain ⟨M, hM⟩ :=
    (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
      (oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM x).trans (le_max_right _ _))

private lemma partialDerivReal_unitBallWeight_eq_zero_of_notMem_ball2 (a : Fin 3) {x : Euclid3}
    (hx : x ∉ Metric.ball (0 : Euclid3) 2) :
    partialDerivReal a (oseenUnitBallBump.normed volume) x = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
  have hsub1 : tsupport (oseenUnitBallBump.normed volume) ⊆ Metric.closedBall (0 : Euclid3) 1 :=
    closure_minimal (fun y hy ↦ Metric.ball_subset_closedBall
      (by by_contra hnot; exact hy (oseenUnitBallWeight_eq_zero_of_notMem_ball hnot)))
      Metric.isClosed_closedBall
  have hmem1 : x ∈ Metric.closedBall (0 : Euclid3) 1 :=
    hsub1 (tsupport_partialDerivReal_subset a (oseenUnitBallBump.normed volume) hmem)
  rw [Metric.mem_ball, dist_zero_right]
  rw [Metric.mem_closedBall, dist_zero_right] at hmem1
  linarith

private lemma exists_partialDerivReal_unitBallWeight_bound :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ (a : Fin 3) (x : Euclid3),
      ‖partialDerivReal a (oseenUnitBallBump.normed volume) x‖ ≤ M₁ := by
  have hex : ∀ a : Fin 3, ∃ B : ℝ, ∀ x : Euclid3,
      ‖partialDerivReal a (oseenUnitBallBump.normed volume) x‖ ≤ B := fun a ↦
    (hasCompactSupport_partialDerivReal a
        (oseenUnitBallBump.hasCompactSupport_normed (μ := volume))).exists_bound_of_continuous
      (contDiff_partialDerivReal a (oseenUnitBallBump.contDiff_normed (μ := volume))).continuous
  choose B hB using hex
  let M₁ : ℝ := max 1 (max (B 0) (max (B 1) (B 2)))
  refine ⟨M₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a x ↦ (hB a x).trans ?_⟩
  fin_cases a
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

end LocalLpHelpers

/-! ### Section 2: Componentwise Local $L^q(\mathbb{T}_1 \times B_R)$ Bounds -/

section ComponentLocalBounds

private lemma gradCol_duMean_zero_eq (lam : ℝ) (F : AnnulusTrigPoly) :
    gradCol (duMean lam F) 0 =
      ∫ s : AddCircle (1 : ℝ),
        (∫ y : Euclid3, oseenUnitBallBump.normed volume y • gradCol (smoothDu lam F (s, y)) 0)
        ∂(@AddCircle.haarAddCircle 1 _) ∧
    (fun s : AddCircle (1 : ℝ) ↦
        ∫ y : Euclid3, oseenUnitBallBump.normed volume y • gradCol (smoothDu lam F (s, y)) 0) =
      fun s ↦ gradCol ((periodic_smoothDuAvg lam F).lift s) 0 := by
  have hcol_s : ∀ s : AddCircle (1 : ℝ),
      gradCol ((periodic_smoothDuAvg lam F).lift s) 0 =
        ∫ y : Euclid3, oseenUnitBallBump.normed volume y • gradCol (smoothDu lam F (s, y)) 0 :=
    fun s ↦ by
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective s
    rw [(periodic_smoothDuAvg lam F).lift_coe τ]
    ext j
    have hint_y := integrable_unitBallWeight_smul_smoothDu lam F (τ : AddCircle (1 : ℝ))
    have hint_col : Integrable (fun y : Euclid3 ↦
        oseenUnitBallBump.normed volume y •
          gradCol (smoothDu lam F ((τ : AddCircle (1 : ℝ)), y)) 0) volume :=
      ((oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.smul
        ((continuous_gradCol 0).comp
          (contDiff_smoothDu_slice lam F _).continuous)).integrable_of_hasCompactSupport
        (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).smul_right
    have hp1 :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, 0)).integral_comp_comm hint_y
    have hp2 :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).integral_comp_comm hint_col
    change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, 0))
      (smoothDuAvg lam F τ) = (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j) _
    rw [smoothDuAvg_def, ← hp1, ← hp2]
    rfl
  refine ⟨?_, funext fun s ↦ (hcol_s s).symm⟩
  have hint_s : Integrable (periodic_smoothDuAvg lam F).lift (@AddCircle.haarAddCircle 1 _) :=
    (continuous_smoothDuAvg_lift lam F).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcol_cont : Continuous (fun s : AddCircle (1 : ℝ) ↦
      gradCol ((periodic_smoothDuAvg lam F).lift s) 0) :=
    (continuous_gradCol 0).comp (continuous_smoothDuAvg_lift lam F)
  have hint_c : Integrable (fun s : AddCircle (1 : ℝ) ↦
      ∫ y : Euclid3,
        oseenUnitBallBump.normed volume y • gradCol (smoothDu lam F (s, y)) 0)
      (@AddCircle.haarAddCircle 1 _) := by
    simpa only [← hcol_s] using
      hcol_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext j
  have hp1 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, 0)).integral_comp_comm hint_s
  have hp2 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).integral_comp_comm hint_c
  change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, 0)) (duMean lam F) =
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j) _
  rw [duMean_def, ← hp1, ← hp2]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [← hcol_s s]; rfl

private lemma exists_renormDu_local_lq_bound {q lam R : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧
      ∀ F : AnnulusTrigPoly,
        lpNorm (renormDu q lam F) (ENNReal.ofReal q)
            ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
          K * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C₀, hC₀_pos, hbounds⟩ := exists_smooth_oseen_unit_period_bounds hq
  set C : ℝ := C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
  have hC_pos : 0 < C := mul_pos hC₀_pos (oseenThetaPoly_pos (by positivity))
  by_cases hq4 : q < 4
  · set r4 : ℝ := 4 * q / (4 - q)
    have hqr4 : q ≤ r4 := by dsimp only [r4]; rw [le_div_iff₀ (by linarith)]; nlinarith
    set VR : ℝ := (volume (Metric.ball (0 : Euclid3) R)).toReal
    set K : ℝ := max 1 (VR ^ (1 / q - 1 / r4) * (C / lam ^ (1 / 4 : ℝ)))
    refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun F ↦ ?_⟩
    rw [renormDu_eq_smoothDu hq4]
    have hF := hbounds lam hlam F
    have ⟨hm4, h4_le⟩ := hF.2.2.2.2.2.1 hq4
    have hloc := (memLp_restrict_ball_of_memMixedTorusSpaceLp (R := R) hq.le hqr4 hm4).2
    have hlam14 : 0 < lam ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hm_le : mixedTorusSpaceLpNorm 1 q r4 (smoothDu lam F) ≤
        (C / lam ^ (1 / 4 : ℝ)) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hlam14]
      exact h4_le
    calc lpNorm (smoothDu lam F) (ENNReal.ofReal q)
            ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R))
        ≤ VR ^ (1 / q - 1 / r4) * mixedTorusSpaceLpNorm 1 q r4 (smoothDu lam F) := hloc
      _ ≤ VR ^ (1 / q - 1 / r4) *
            ((C / lam ^ (1 / 4 : ℝ)) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = (VR ^ (1 / q - 1 / r4) * (C / lam ^ (1 / 4 : ℝ))) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
      _ ≤ K * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg
  · obtain ⟨CP, hCP_pos, hP⟩ :=
      PaperLib.Analysis.Sobolev.exists_ball_poincare_contDiffBump
        (F := Mat3C) volume oseenUnitBallBump hR hq.le
    obtain ⟨M0, hM0_pos, hM0_le⟩ := exists_oseenUnitBallWeight_le
    obtain ⟨M1, hM1_pos, hM1_le⟩ := exists_partialDerivReal_unitBallWeight_bound
    set VR : ℝ := (volume (Metric.ball (0 : Euclid3) R)).toReal
    set V2 : ℝ := (volume (Metric.ball (0 : Euclid3) 2)).toReal
    set K1 : ℝ := CP * C
    set K2 : ℝ := VR ^ (1 / q) * (9 * (M1 * V2 ^ (1 - 1 / q) * C))
    set K3 : ℝ := VR ^ (1 / q) * (2 * (M0 * V2 ^ (1 - 1 / q) * (C / lam)))
    refine ⟨K1 + K2 + K3 + 1, by positivity, fun F ↦ ?_⟩
    set μR := (torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)
    have hF := hbounds lam hlam F
    have hWt_mem := hF.1
    have hD2u_mem := hF.2.1
    have hDr_mem := hF.2.2.1
    have hmax := hF.2.2.2.2.1
    have hWt_le : lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      linarith [lpNorm_nonneg (f := smoothD2u lam F) (p := ENNReal.ofReal q)
          (μ := torusSpaceMeasure 1),
        mul_nonneg hlam.le (lpNorm_nonneg (f := fun z ↦ gradCol (smoothDu lam F z) 0)
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)),
        lpNorm_nonneg (f := smoothDp F) (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)]
    have hD2u_le : lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      linarith [lpNorm_nonneg (f := smoothWt lam F) (p := ENNReal.ofReal q)
          (μ := torusSpaceMeasure 1),
        mul_nonneg hlam.le (lpNorm_nonneg (f := fun z ↦ gradCol (smoothDu lam F z) 0)
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)),
        lpNorm_nonneg (f := smoothDp F) (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)]
    have hDr_le : lpNorm (fun z ↦ gradCol (smoothDu lam F z) 0) (ENNReal.ofReal q)
          (torusSpaceMeasure 1) ≤
        (C / lam) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hlam]
      linarith [lpNorm_nonneg (f := smoothWt lam F) (p := ENNReal.ofReal q)
          (μ := torusSpaceMeasure 1),
        lpNorm_nonneg (f := smoothD2u lam F) (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1),
        lpNorm_nonneg (f := smoothDp F) (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)]
    let g1 : AddCircle (1 : ℝ) × Euclid3 → Mat3C :=
      fun z ↦ smoothDu lam F z - (periodic_smoothDuAvg lam F).lift z.1
    let g2 : AddCircle (1 : ℝ) × Euclid3 → Mat3C :=
      fun z ↦ (periodic_smoothDuAvg lam F).lift z.1 - duMean lam F
    let g3 : AddCircle (1 : ℝ) × Euclid3 → Mat3C :=
      fun _ ↦ duMean lam F - projMat (duMean lam F)
    have hsplit : renormDu q lam F = g1 + g2 + g3 := by
      ext z p; simp [renormDu_apply, renormMat_def, hq4, g1, g2, g3]
    have hg1_cont : Continuous g1 :=
      (continuous_smoothDu lam F).sub ((continuous_smoothDuAvg_lift lam F).comp continuous_fst)
    have hg2_cont : Continuous g2 :=
      ((continuous_smoothDuAvg_lift lam F).comp continuous_fst).sub continuous_const
    have hg3_cont : Continuous g3 := continuous_const
    have hD2u_cont : Continuous (smoothD2u lam F) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_smoothD2u_coord lam F p)
    have hg1_le : lpNorm g1 (ENNReal.ofReal q) μR ≤
        K1 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have hslice : ∀ t : AddCircle (1 : ℝ),
          lpNorm (fun x ↦ g1 (t, x)) (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R)) ≤
            CP * lpNorm (fun x ↦ smoothD2u lam F (t, x)) (ENNReal.ofReal q)
              (volume.restrict (Metric.ball 0 (R + 1))) := fun t ↦ by
        obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
        have havg : (periodic_smoothDuAvg lam F).lift (τ : AddCircle (1 : ℝ)) =
            ∫ y : Euclid3,
              oseenUnitBallBump.normed volume y • smoothDu lam F ((τ : AddCircle (1 : ℝ)), y) :=
          by rw [(periodic_smoothDuAvg lam F).lift_coe τ, smoothDuAvg_def]
        have hcd : ContDiff ℝ 1 (fun x ↦ smoothDu lam F ((τ : AddCircle (1 : ℝ)), x)) :=
          (contDiff_smoothDu_slice lam F (τ : AddCircle (1 : ℝ))).of_le (by simp)
        have hP1 := hP (fun x ↦ smoothDu lam F ((τ : AddCircle (1 : ℝ)), x)) hcd
        dsimp only at hP1
        rw [← havg] at hP1
        refine hP1.trans (mul_le_mul_of_nonneg_left ?_ hCP_pos.le)
        have hf_cont : Continuous (fderiv ℝ (fun x ↦
            smoothDu lam F ((τ : AddCircle (1 : ℝ)), x))) :=
          (contDiff_one_iff_fderiv.1 hcd).2
        have hmem_d2 : MemLp (fun x ↦ smoothD2u lam F ((τ : AddCircle (1 : ℝ)), x))
            (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 (R + 1))) :=
          memLp_restrict_ball_euclid_of_continuous hq0
            (hD2u_cont.comp (continuous_const.prodMk continuous_id))
        have hsub : max R oseenUnitBallBump.rOut ≤ R + 1 := by
          change max R 1 ≤ R + 1
          exact max_le (by linarith) (by linarith)
        exact ENNReal.toReal_mono hmem_d2.eLpNorm_lt_top.ne
          ((eLpNorm_mono_measure _
              (Measure.restrict_mono (Metric.ball_subset_ball hsub) le_rfl)).trans
            (eLpNorm_mono hf_cont.aestronglyMeasurable fun x ↦
              opNorm_fderiv_smoothDu_slice_le lam F (τ : AddCircle (1 : ℝ)) x))
      calc lpNorm g1 (ENNReal.ofReal q) μR
          ≤ CP * lpNorm (smoothD2u lam F) (ENNReal.ofReal q)
              ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 (R + 1))) :=
            lpNorm_restrict_ball_le_of_slice hq.le hCP_pos.le hg1_cont hD2u_cont hslice
        _ ≤ CP * lpNorm (smoothD2u lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
            mul_le_mul_of_nonneg_left (lpNorm_restrict_ball_le_global hD2u_mem) hCP_pos.le
        _ ≤ CP * (C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_left hD2u_le hCP_pos.le
        _ = K1 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have hg2_le : lpNorm g2 (ENNReal.ofReal q) μR ≤
        K2 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have ⟨hcd_du, hderiv_du⟩ := smoothDuAvg_contDiff_and_deriv lam F
      have hper_du := periodic_smoothDuAvg lam F
      have hpoinc :=
        PaperLib.Analysis.Sobolev.lpNorm_sub_haarIntegral_le_of_periodic hq.le hcd_du hper_du
      have hdt_cont :
          Continuous (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift :=
        continuous_periodic_lift_one (PaperLib.Analysis.Sobolev.periodic_deriv hper_du)
          (contDiff_one_iff_deriv.1 hcd_du).2
      have hcoord_le : ∀ p : Fin 3 × Fin 3,
          lpNorm (fun t : AddCircle (1 : ℝ) ↦
              (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift t p)
            (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) ≤
            M1 * V2 ^ (1 - 1 / q) *
              lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) := fun ⟨j, a⟩ ↦ by
        have heq_f :
            (fun t : AddCircle (1 : ℝ) ↦
                (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift t (j, a)) =
            fun t ↦ -(∫ y : Euclid3,
              partialDerivReal a (oseenUnitBallBump.normed volume) y •
                smoothWt lam F (t, y) j) := by
          ext t
          obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
          rw [(PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift_coe τ, hderiv_du τ j a]
          simp_rw [Complex.real_smul]
        rw [heq_f]
        have hneg : lpNorm (fun t : AddCircle (1 : ℝ) ↦
            -(∫ y : Euclid3,
              partialDerivReal a (oseenUnitBallBump.normed volume) y •
                smoothWt lam F (t, y) j))
            (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) =
            lpNorm (fun t : AddCircle (1 : ℝ) ↦
              ∫ y : Euclid3,
                partialDerivReal a (oseenUnitBallBump.normed volume) y •
                  smoothWt lam F (t, y) j)
            (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := by
          simp
        rw [hneg]
        have hwt_j_mem : MemLp (fun z ↦ smoothWt lam F z j) (ENNReal.ofReal q)
            (torusSpaceMeasure 1) :=
          hWt_mem.norm.mono'
            ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable hWt_mem.aestronglyMeasurable)
            (Eventually.of_forall fun z ↦ PiLp.norm_apply_le (smoothWt lam F z) j)
        have hwt_j_le : lpNorm (fun z ↦ smoothWt lam F z j) (ENNReal.ofReal q)
            (torusSpaceMeasure 1) ≤
            lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          ENNReal.toReal_mono hWt_mem.eLpNorm_lt_top.ne
            (eLpNorm_mono (continuous_smoothWt_coord lam F j).aestronglyMeasurable
              fun z ↦ PiLp.norm_apply_le (smoothWt lam F z) j)
        have hw_int := lpNorm_weighted_integral_le hq.le hM1_pos.le
          (contDiff_partialDerivReal a
            (oseenUnitBallBump.contDiff_normed (μ := volume))).continuous
          (fun x hx ↦ partialDerivReal_unitBallWeight_eq_zero_of_notMem_ball2 a hx)
          (hM1_le a) (continuous_smoothWt_coord lam F j) hwt_j_mem
        exact hw_int.trans (mul_le_mul_of_nonneg_left hwt_j_le (by positivity))
      have hsum_mat :
          lpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift (ENNReal.ofReal q)
            (@AddCircle.haarAddCircle 1 _) ≤
          9 * (M1 * V2 ^ (1 - 1 / q) *
            lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
        have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
        have hmem_p : ∀ p : Fin 3 × Fin 3,
            MemLp (fun t : AddCircle (1 : ℝ) ↦
                (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift t p)
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := fun p ↦ by
          have hc := (PiLp.continuous_apply 2 _ p).comp hdt_cont
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact MemLp.of_bound hc.aestronglyMeasurable B (Eventually.of_forall fun t ↦ hB t trivial)
        have hpt_mat : ∀ t : AddCircle (1 : ℝ),
            ‖(PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift t‖ ≤
              ‖(∑ p : Fin 3 × Fin 3, fun s : AddCircle (1 : ℝ) ↦
                ‖(PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift s p‖) t‖ := fun t ↦ by
          rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            ← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
            EuclideanSpace.norm_sq_eq]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
        have he_sum :
            eLpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift (ENNReal.ofReal q)
              (@AddCircle.haarAddCircle 1 _) ≤
            ∑ p : Fin 3 × Fin 3,
              eLpNorm (fun t ↦ (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift t p)
                (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := by
          calc eLpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift (ENNReal.ofReal q)
                  (@AddCircle.haarAddCircle 1 _)
              ≤ eLpNorm (∑ p : Fin 3 × Fin 3, fun s : AddCircle (1 : ℝ) ↦
                  ‖(PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift s p‖) (ENNReal.ofReal q)
                  (@AddCircle.haarAddCircle 1 _) :=
                eLpNorm_mono hdt_cont.aestronglyMeasurable hpt_mat
            _ ≤ ∑ p : Fin 3 × Fin 3,
                  eLpNorm (fun s : AddCircle (1 : ℝ) ↦
                      ‖(PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift s p‖)
                    (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := eLpNorm_sum_le h1q
            _ = ∑ p : Fin 3 × Fin 3,
                  eLpNorm (fun s ↦ (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift s p)
                    (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) :=
                Finset.sum_congr rfl fun p _ ↦ eLpNorm_norm _ (hmem_p p).aestronglyMeasurable
        have hfin : (∑ p : Fin 3 × Fin 3,
            eLpNorm (fun s ↦ (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift s p)
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _)) ≠ ⊤ :=
          ENNReal.sum_ne_top.2 fun p _ ↦ (hmem_p p).eLpNorm_lt_top.ne
        calc lpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift (ENNReal.ofReal q)
                (@AddCircle.haarAddCircle 1 _)
            ≤ (∑ p : Fin 3 × Fin 3,
                eLpNorm (fun s ↦ (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift s p)
                  (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _)).toReal :=
              ENNReal.toReal_mono hfin he_sum
          _ = ∑ p : Fin 3 × Fin 3,
                lpNorm (fun s ↦ (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift s p)
                  (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) :=
              ENNReal.toReal_sum fun p _ ↦ (hmem_p p).eLpNorm_lt_top.ne
          _ ≤ ∑ _p : Fin 3 × Fin 3,
                (M1 * V2 ^ (1 - 1 / q) *
                  lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
              Finset.sum_le_sum fun p _ ↦ hcoord_le p
          _ = 9 * (M1 * V2 ^ (1 - 1 / q) *
                lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1)) := by
              simp [Fintype.card_prod]
      have hfst_g2 := lpNorm_fst_restrict_ball (R := R) hq.le
        (h := fun t ↦ (periodic_smoothDuAvg lam F).lift t - duMean lam F)
        ((continuous_smoothDuAvg_lift lam F).sub continuous_const)
      have hpoinc' :
          lpNorm (fun t ↦ (periodic_smoothDuAvg lam F).lift t - duMean lam F)
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) ≤
            lpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift (ENNReal.ofReal q)
              (@AddCircle.haarAddCircle 1 _) := by
        simpa only [duMean_def] using hpoinc.trans (by
          linarith [lpNorm_nonneg
            (f := (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift)
            (p := ENNReal.ofReal q) (μ := @AddCircle.haarAddCircle 1 _)])
      calc lpNorm g2 (ENNReal.ofReal q) μR
          ≤ VR ^ (1 / q) * lpNorm (fun t ↦ (periodic_smoothDuAvg lam F).lift t - duMean lam F)
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := hfst_g2
        _ ≤ VR ^ (1 / q) * lpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_du).lift
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) :=
            mul_le_mul_of_nonneg_left hpoinc' (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ ≤ VR ^ (1 / q) * (9 * (M1 * V2 ^ (1 - 1 / q) *
              lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1))) :=
            mul_le_mul_of_nonneg_left hsum_mat (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ ≤ VR ^ (1 / q) * (9 * (M1 * V2 ^ (1 - 1 / q) *
              (C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)))) := by
            gcongr
        _ = K2 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have hg3_le : lpNorm g3 (ENNReal.ofReal q) μR ≤
        K3 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have ⟨hcol_eq, hcol_fun⟩ := gradCol_duMean_zero_eq lam F
      have hcol_cont2 : Continuous (fun s : AddCircle (1 : ℝ) ↦
          ∫ y : Euclid3,
            oseenUnitBallBump.normed volume y • gradCol (smoothDu lam F (s, y)) 0) := by
        rw [hcol_fun]
        exact (continuous_gradCol 0).comp (continuous_smoothDuAvg_lift lam F)
      have hnorm_col : ‖gradCol (duMean lam F) 0‖ ≤
          lpNorm (fun s : AddCircle (1 : ℝ) ↦
            ∫ y : Euclid3,
              oseenUnitBallBump.normed volume y • gradCol (smoothDu lam F (s, y)) 0)
            (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := by
        have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
        have hmem_c : MemLp (fun s : AddCircle (1 : ℝ) ↦
            ∫ y : Euclid3,
              oseenUnitBallBump.normed volume y • gradCol (smoothDu lam F (s, y)) 0)
            (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := by
          obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcol_cont2.continuousOn
          exact MemLp.of_bound hcol_cont2.aestronglyMeasurable B
            (Eventually.of_forall fun s ↦ hB s trivial)
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (μ := @AddCircle.haarAddCircle 1 _) h1q hcol_cont2.aestronglyMeasurable
        simp only [measure_univ, ENNReal.one_rpow, mul_one] at hcomp
        have he1 : ‖gradCol (duMean lam F) 0‖ₑ ≤
            eLpNorm (fun s : AddCircle (1 : ℝ) ↦
              ∫ y : Euclid3,
                oseenUnitBallBump.normed volume y • gradCol (smoothDu lam F (s, y)) 0)
              1 (@AddCircle.haarAddCircle 1 _) := by
          rw [hcol_eq, eLpNorm_one_eq_lintegral_eNorm hcol_cont2.aestronglyMeasurable]
          exact eNorm_integral_le_lintegral_eNorm _
        have htr := ENNReal.toReal_mono hmem_c.eLpNorm_lt_top.ne (he1.trans hcomp)
        simpa [toReal_eNorm, toReal_eLpNorm] using htr
      have hconst_le : ‖duMean lam F - projMat (duMean lam F)‖ ≤
          2 * (M0 * V2 ^ (1 - 1 / q) *
            ((C / lam) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1))) := by
        have hw_c := lpNorm_weighted_integral_le (R₀ := 2) hq.le hM0_pos.le
          (oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous
          (fun x hx ↦ oseenUnitBallWeight_eq_zero_of_notMem_ball fun h1 ↦ hx (by
            rw [Metric.mem_ball, dist_zero_right] at h1 ⊢; linarith))
          (fun x ↦ by
            rw [Real.norm_of_nonneg (oseenUnitBallBump.nonneg_normed (μ := volume) x)]
            exact hM0_le x)
          ((continuous_gradCol 0).comp (continuous_smoothDu lam F)) hDr_mem
        calc ‖duMean lam F - projMat (duMean lam F)‖
            ≤ 2 * ‖gradCol (duMean lam F) 0‖ := norm_sub_projMat_le _
          _ ≤ 2 * (M0 * V2 ^ (1 - 1 / q) *
                lpNorm (fun z ↦ gradCol (smoothDu lam F z) 0) (ENNReal.ofReal q)
                  (torusSpaceMeasure 1)) :=
              mul_le_mul_of_nonneg_left (hnorm_col.trans hw_c) (by norm_num)
          _ ≤ 2 * (M0 * V2 ^ (1 - 1 / q) *
                ((C / lam) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1))) := by
              gcongr
      have hg3_eq : lpNorm g3 (ENNReal.ofReal q) μR ≤
          VR ^ (1 / q) * ‖duMean lam F - projMat (duMean lam F)‖ := by
        have h1 := lpNorm_fst_restrict_ball (R := R) hq.le
          (h := fun _ : AddCircle (1 : ℝ) ↦ duMean lam F - projMat (duMean lam F)) continuous_const
        have h2 : lpNorm (fun _ : AddCircle (1 : ℝ) ↦ duMean lam F - projMat (duMean lam F))
            (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) =
            ‖duMean lam F - projMat (duMean lam F)‖ := by
          rw [lpNorm_const' (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top]
          simp [Measure.real]
        simpa only [h2] using h1
      calc lpNorm g3 (ENNReal.ofReal q) μR
          ≤ VR ^ (1 / q) * ‖duMean lam F - projMat (duMean lam F)‖ := hg3_eq
        _ ≤ VR ^ (1 / q) * (2 * (M0 * V2 ^ (1 - 1 / q) *
              ((C / lam) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)))) :=
            mul_le_mul_of_nonneg_left hconst_le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ = K3 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have hm1 := memLp_restrict_ball_torus_of_continuous (R := R) hq0 hg1_cont
    have hm2 := memLp_restrict_ball_torus_of_continuous (R := R) hq0 hg2_cont
    have hm3 := memLp_restrict_ball_torus_of_continuous (R := R) hq0 hg3_cont
    have htri1 := lpNorm_add_le_of_one_le hq.le (hm1.add hm2) hm3
    have htri2 := lpNorm_add_le_of_one_le hq.le hm1 hm2
    rw [hsplit]
    have hfn_nn : 0 ≤ lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
    nlinarith

private lemma exists_renormP_local_lq_bound {q lam R : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧
      ∀ F : AnnulusTrigPoly,
        lpNorm (renormP q F) (ENNReal.ofReal q)
            ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
          K * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C₀, hC₀_pos, hbounds⟩ := exists_smooth_oseen_unit_period_bounds hq
  set C : ℝ := C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
  have hC_pos : 0 < C := mul_pos hC₀_pos (oseenThetaPoly_pos (by positivity))
  by_cases hq3 : q < 3
  · set r3 : ℝ := 3 * q / (3 - q)
    have hqr3 : q ≤ r3 := by dsimp only [r3]; rw [le_div_iff₀ (by linarith)]; nlinarith
    set VR : ℝ := (volume (Metric.ball (0 : Euclid3) R)).toReal
    set K : ℝ := max 1 (VR ^ (1 / q - 1 / r3) * C)
    refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun F ↦ ?_⟩
    rw [renormP_eq_smoothP hq3]
    have hF := hbounds lam hlam F
    have ⟨_, hmp3, h3_le⟩ := hF.2.2.2.2.2.2.1 hq3
    have hloc := (memLp_restrict_ball_of_memMixedTorusSpaceLp (R := R) hq.le hqr3 hmp3).2
    have hp3_le : mixedTorusSpaceLpNorm 1 q r3 (smoothP F) ≤
        C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      linarith [mixedTorusSpaceLpNorm_nonneg 1 q r3 (smoothDu lam F)]
    calc lpNorm (smoothP F) (ENNReal.ofReal q)
            ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R))
        ≤ VR ^ (1 / q - 1 / r3) * mixedTorusSpaceLpNorm 1 q r3 (smoothP F) := hloc
      _ ≤ VR ^ (1 / q - 1 / r3) * (C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul_of_nonneg_left hp3_le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = (VR ^ (1 / q - 1 / r3) * C) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
          ring
      _ ≤ K * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg
  · obtain ⟨CP, hCP_pos, hP⟩ :=
      PaperLib.Analysis.Sobolev.exists_ball_poincare_contDiffBump
        (F := ℂ) volume oseenUnitBallBump hR hq.le
    refine ⟨CP * C, mul_pos hCP_pos hC_pos, fun F ↦ ?_⟩
    have hF := hbounds lam hlam F
    have hDp_mem := hF.2.2.2.1
    have hmax := hF.2.2.2.2.1
    have hDp_le : lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      linarith [lpNorm_nonneg (f := smoothWt lam F) (p := ENNReal.ofReal q)
          (μ := torusSpaceMeasure 1),
        lpNorm_nonneg (f := smoothD2u lam F) (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1),
        mul_nonneg hlam.le (lpNorm_nonneg (f := fun z ↦ gradCol (smoothDu lam F z) 0)
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1))]
    have hDp_cont : Continuous (smoothDp F) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ continuous_smoothDp_coord F a)
    have hslice : ∀ t : AddCircle (1 : ℝ),
        lpNorm (fun x ↦ renormP q F (t, x)) (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R)) ≤
          CP * lpNorm (fun x ↦ smoothDp F (t, x)) (ENNReal.ofReal q)
            (volume.restrict (Metric.ball 0 (R + 1))) := fun t ↦ by
      have hcd_p : ContDiff ℝ 1 (fun x ↦ smoothP F (t, x)) :=
        (contDiff_smoothP_slice F t).of_le (by simp)
      have hP1 := hP (fun x ↦ smoothP F (t, x)) hcd_p
      dsimp only at hP1
      have heq : (fun x ↦ renormP q F (t, x)) = fun x ↦
          smoothP F (t, x) -
            ∫ y : Euclid3, oseenUnitBallBump.normed volume y • smoothP F (t, y) := by
        ext x; simp [renormP_apply, renormShiftP_def, hq3]
      rw [heq]
      refine hP1.trans (mul_le_mul_of_nonneg_left ?_ hCP_pos.le)
      have hf_cont : Continuous (fderiv ℝ (fun x ↦ smoothP F (t, x))) :=
        (contDiff_one_iff_fderiv.1 hcd_p).2
      have hmem_dp : MemLp (fun x ↦ smoothDp F (t, x)) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball 0 (R + 1))) :=
        memLp_restrict_ball_euclid_of_continuous hq0
          (hDp_cont.comp (continuous_const.prodMk continuous_id))
      have hsub : max R oseenUnitBallBump.rOut ≤ R + 1 := by
        change max R 1 ≤ R + 1
        exact max_le (by linarith) (by linarith)
      exact ENNReal.toReal_mono hmem_dp.eLpNorm_lt_top.ne
        ((eLpNorm_mono_measure _
            (Measure.restrict_mono (Metric.ball_subset_ball hsub) le_rfl)).trans
          (eLpNorm_mono hf_cont.aestronglyMeasurable
            fun x ↦ opNorm_fderiv_smoothP_slice_le F t x))
    calc lpNorm (renormP q F) (ENNReal.ofReal q)
            ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R))
        ≤ CP * lpNorm (smoothDp F) (ENNReal.ofReal q)
            ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 (R + 1))) :=
          lpNorm_restrict_ball_le_of_slice hq.le hCP_pos.le (continuous_renormP q F) hDp_cont hslice
      _ ≤ CP * lpNorm (smoothDp F) (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          mul_le_mul_of_nonneg_left (lpNorm_restrict_ball_le_global hDp_mem) hCP_pos.le
      _ ≤ CP * (C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul_of_nonneg_left hDp_le hCP_pos.le
      _ = (CP * C) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring

private lemma exists_clm_directionalConvect (A : Mat3C) :
    ∃ L : Euclid3 →L[ℝ] Vec3C, ∀ y : Euclid3, L y = directionalConvect y A := by
  let f : Euclid3 →ₗ[ℝ] Vec3C :=
    { toFun := fun y ↦ directionalConvect y A
      map_add' := fun x y ↦ by
        ext j
        simp only [directionalConvect_apply, PiLp.add_apply, Complex.ofReal_add, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext j
        simp only [directionalConvect_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          mul_assoc, ← Finset.mul_sum, RingHom.id_apply, Complex.real_smul] }
  exact ⟨f.toContinuousLinearMap, fun _ ↦ rfl⟩

private lemma contDiff_sub_linear_const_and_opNorm {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (hu : ContDiff ℝ 1 u)
    (hDu : ∀ (a : Fin 3) (x : Euclid3),
      fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ)) = WithLp.toLp 2 (fun j ↦ Du x (j, a)))
    (A : Mat3C) (c : Vec3C) :
    ContDiff ℝ 1 (fun x : Euclid3 ↦ u x - directionalConvect x A - c) ∧
      ∀ x : Euclid3, ‖fderiv ℝ (fun y : Euclid3 ↦ u y - directionalConvect y A - c) x‖ ≤
        ‖Du x - A‖ := by
  obtain ⟨L, hL_apply⟩ := exists_clm_directionalConvect A
  have hfun : (fun y : Euclid3 ↦ u y - directionalConvect y A - c) = fun y ↦ u y - L y - c := by
    ext y; rw [hL_apply y]
  have hcd : ContDiff ℝ 1 (fun y : Euclid3 ↦ u y - directionalConvect y A - c) := by
    rw [hfun]
    exact (hu.sub L.contDiff).sub contDiff_const
  refine ⟨hcd, fun x ↦ PaperLib.Analysis.Sobolev.opNorm_fderiv_euclideanSpace_le (Equiv.refl _)
    (u := fun y ↦ u y - directionalConvect y A - c) (A := Du x - A) fun j k ↦ ?_⟩
  have hfd : HasFDerivAt (fun y : Euclid3 ↦ u y - directionalConvect y A - c)
      (fderiv ℝ u x - L) x := by
    rw [hfun]
    have h1 := ((hu.differentiable one_ne_zero x).hasFDerivAt).fun_sub (L.hasFDerivAt (x := x))
    have h2 := h1.fun_sub (hasFDerivAt_const c x)
    rwa [sub_zero] at h2
  have hL_single : L (EuclideanSpace.single k (1 : ℝ)) j = A (j, k) := by
    rw [hL_apply, directionalConvect_apply, Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro a _ hak; simp [EuclideanSpace.single, hak]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hfd.fderiv, sub_apply, PiLp.sub_apply, hDu k x, hL_single, PiLp.sub_apply, Equiv.refl_apply]

private lemma contDiff_renormU_slice_and_opNorm (q lam : ℝ) (F : AnnulusTrigPoly)
    (t : AddCircle (1 : ℝ)) :
    ContDiff ℝ 1 (fun x : Euclid3 ↦ renormU q lam F (t, x)) ∧
      ∀ x : Euclid3, ‖fderiv ℝ (fun y : Euclid3 ↦ renormU q lam F (t, y)) x‖ ≤
        ‖renormDu q lam F (t, x)‖ := by
  have hfun : (fun x : Euclid3 ↦ renormU q lam F (t, x)) =
      fun x ↦ smoothU lam F (t, x) - directionalConvect x (renormMat q lam F) -
        renormConstU q lam F :=
    funext fun x ↦ renormU_apply q lam F (t, x)
  have hdu : ∀ x : Euclid3, renormDu q lam F (t, x) =
      smoothDu lam F (t, x) - renormMat q lam F := fun x ↦ renormDu_apply q lam F (t, x)
  rw [hfun]
  simp_rw [hdu]
  exact contDiff_sub_linear_const_and_opNorm
    ((contDiff_smoothU_slice lam F t).of_le (by simp))
    (fun a x ↦ fderiv_smoothU_slice_single lam F t a x)
    (renormMat q lam F) (renormConstU q lam F)

private lemma exists_renormU_local_lq_bound {q lam R : ℝ} (hq : 1 < q) (hlam : 0 < lam)
    (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧
      ∀ F : AnnulusTrigPoly,
        lpNorm (renormU q lam F) (ENNReal.ofReal q)
            ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
          K * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C₀, hC₀_pos, hbounds⟩ := exists_smooth_oseen_unit_period_bounds hq
  set C : ℝ := C₀ * oseenThetaPoly (lam ^ 2 / (2 * Real.pi))
  have hC_pos : 0 < C := mul_pos hC₀_pos (oseenThetaPoly_pos (by positivity))
  by_cases hq2 : q < 2
  · set r2 : ℝ := 2 * q / (2 - q)
    have hqr2 : q ≤ r2 := by dsimp only [r2]; rw [le_div_iff₀ (by linarith)]; nlinarith
    set VR : ℝ := (volume (Metric.ball (0 : Euclid3) R)).toReal
    set K : ℝ := max 1 (VR ^ (1 / q - 1 / r2) * (C / lam ^ (1 / 2 : ℝ)))
    refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun F ↦ ?_⟩
    rw [renormU_eq_smoothU hq2]
    have hF := hbounds lam hlam F
    have ⟨hm2, h2_le⟩ := hF.2.2.2.2.2.2.2.1 hq2
    have hloc := (memLp_restrict_ball_of_memMixedTorusSpaceLp (R := R) hq.le hqr2 hm2).2
    have hlam12 : 0 < lam ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlam _
    have hm_le : mixedTorusSpaceLpNorm 1 q r2 (smoothU lam F) ≤
        (C / lam ^ (1 / 2 : ℝ)) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hlam12]
      exact h2_le
    calc lpNorm (smoothU lam F) (ENNReal.ofReal q)
            ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 R))
        ≤ VR ^ (1 / q - 1 / r2) * mixedTorusSpaceLpNorm 1 q r2 (smoothU lam F) := hloc
      _ ≤ VR ^ (1 / q - 1 / r2) *
            ((C / lam ^ (1 / 2 : ℝ)) * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
          mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = (VR ^ (1 / q - 1 / r2) * (C / lam ^ (1 / 2 : ℝ))) *
            lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
      _ ≤ K * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) lpNorm_nonneg
  · obtain ⟨CP, hCP_pos, hP⟩ :=
      PaperLib.Analysis.Sobolev.exists_ball_poincare_contDiffBump
        (F := Vec3C) volume oseenUnitBallBump hR hq.le
    obtain ⟨KDu, hKDu_pos, hDu_loc⟩ := exists_renormDu_local_lq_bound (R := R + 1) hq hlam
      (by linarith)
    obtain ⟨M0, hM0_pos, hM0_le⟩ := exists_oseenUnitBallWeight_le
    set VR : ℝ := (volume (Metric.ball (0 : Euclid3) R)).toReal
    set V2 : ℝ := (volume (Metric.ball (0 : Euclid3) 2)).toReal
    set K1 : ℝ := CP * KDu
    set K2 : ℝ := VR ^ (1 / q) * (M0 * V2 ^ (1 - 1 / q) * C)
    refine ⟨K1 + K2 + 1, by positivity, fun F ↦ ?_⟩
    set μR := (torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)
    have hF := hbounds lam hlam F
    have hWt_mem := hF.1
    have hmax := hF.2.2.2.2.1
    have hWt_le : lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) ≤
        C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      linarith [lpNorm_nonneg (f := smoothD2u lam F) (p := ENNReal.ofReal q)
          (μ := torusSpaceMeasure 1),
        mul_nonneg hlam.le (lpNorm_nonneg (f := fun z ↦ gradCol (smoothDu lam F z) 0)
          (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)),
        lpNorm_nonneg (f := smoothDp F) (p := ENNReal.ofReal q) (μ := torusSpaceMeasure 1)]
    let g1 : AddCircle (1 : ℝ) × Euclid3 → Vec3C :=
      fun z ↦ renormU q lam F z - ((periodic_smoothUAvg lam F).lift z.1 - uMean lam F)
    let g2 : AddCircle (1 : ℝ) × Euclid3 → Vec3C :=
      fun z ↦ (periodic_smoothUAvg lam F).lift z.1 - uMean lam F
    have hsplit : renormU q lam F = g1 + g2 := by ext z j; simp [g1, g2]
    have hg1_cont : Continuous g1 :=
      (continuous_renormU q lam F).sub
        (((continuous_smoothUAvg_lift lam F).comp continuous_fst).sub continuous_const)
    have hg2_cont : Continuous g2 :=
      ((continuous_smoothUAvg_lift lam F).comp continuous_fst).sub continuous_const
    have havg_renormU : ∀ t : AddCircle (1 : ℝ),
        ∫ y : Euclid3, oseenUnitBallBump.normed volume y • renormU q lam F (t, y) =
          (periodic_smoothUAvg lam F).lift t - uMean lam F := fun t ↦ by
      obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [(periodic_smoothUAvg lam F).lift_coe τ]
      have h1 : (fun y : Euclid3 ↦
            oseenUnitBallBump.normed volume y • renormU q lam F ((τ : AddCircle (1 : ℝ)), y)) =
          fun y ↦ (oseenUnitBallBump.normed volume y •
              smoothU lam F ((τ : AddCircle (1 : ℝ)), y) -
            oseenUnitBallBump.normed volume y • directionalConvect y (renormMat q lam F)) -
            oseenUnitBallBump.normed volume y • renormConstU q lam F := by
        ext y; simp [renormU_apply, smul_sub]
      have hi1 : Integrable (fun y : Euclid3 ↦
            oseenUnitBallBump.normed volume y • smoothU lam F ((τ : AddCircle (1 : ℝ)), y) -
              oseenUnitBallBump.normed volume y • directionalConvect y (renormMat q lam F))
            volume :=
        (integrable_unitBallWeight_smul_smoothU lam F _).sub
          (integrable_unitBallWeight_smul_convect _)
      rw [h1, integral_sub hi1 ((oseenUnitBallBump.integrable_normed (μ := volume)).smul_const _),
        integral_sub (integrable_unitBallWeight_smul_smoothU lam F _)
          (integrable_unitBallWeight_smul_convect _),
        integral_smul_const, oseenUnitBallBump.integral_normed (μ := volume), one_smul]
      simp only [renormConstU_def, hq2, ↓reduceIte, smoothUAvg_def]
      abel
    have hg1_le : lpNorm g1 (ENNReal.ofReal q) μR ≤
        K1 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have hslice : ∀ t : AddCircle (1 : ℝ),
          lpNorm (fun x ↦ g1 (t, x)) (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R)) ≤
            CP * lpNorm (fun x ↦ renormDu q lam F (t, x)) (ENNReal.ofReal q)
              (volume.restrict (Metric.ball 0 (R + 1))) := fun t ↦ by
        have ⟨hcd_u, hnorm_u⟩ := contDiff_renormU_slice_and_opNorm q lam F t
        have hP1 := hP (fun x ↦ renormU q lam F (t, x)) hcd_u
        dsimp only at hP1
        rw [havg_renormU t] at hP1
        refine hP1.trans (mul_le_mul_of_nonneg_left ?_ hCP_pos.le)
        have hf_cont : Continuous (fderiv ℝ (fun x ↦ renormU q lam F (t, x))) :=
          (contDiff_one_iff_fderiv.1 hcd_u).2
        have hmem_du : MemLp (fun x ↦ renormDu q lam F (t, x)) (ENNReal.ofReal q)
            (volume.restrict (Metric.ball 0 (R + 1))) :=
          memLp_restrict_ball_euclid_of_continuous hq0
            ((continuous_renormDu q lam F).comp (continuous_const.prodMk continuous_id))
        have hsub : max R oseenUnitBallBump.rOut ≤ R + 1 := by
          change max R 1 ≤ R + 1
          exact max_le (by linarith) (by linarith)
        exact ENNReal.toReal_mono hmem_du.eLpNorm_lt_top.ne
          ((eLpNorm_mono_measure _
              (Measure.restrict_mono (Metric.ball_subset_ball hsub) le_rfl)).trans
            (eLpNorm_mono hf_cont.aestronglyMeasurable hnorm_u))
      calc lpNorm g1 (ENNReal.ofReal q) μR
          ≤ CP * lpNorm (renormDu q lam F) (ENNReal.ofReal q)
              ((torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball 0 (R + 1))) :=
            lpNorm_restrict_ball_le_of_slice hq.le hCP_pos.le hg1_cont
              (continuous_renormDu q lam F) hslice
        _ ≤ CP * (KDu * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_left (hDu_loc F) hCP_pos.le
        _ = K1 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have hg2_le : lpNorm g2 (ENNReal.ofReal q) μR ≤
        K2 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
      have ⟨hcd_u, hderiv_u⟩ := smoothUAvg_contDiff_and_deriv lam F
      have hper_u := periodic_smoothUAvg lam F
      have hpoinc :=
        PaperLib.Analysis.Sobolev.lpNorm_sub_haarIntegral_le_of_periodic hq.le hcd_u hper_u
      have heq_dt : (PaperLib.Analysis.Sobolev.periodic_deriv hper_u).lift =
          fun t : AddCircle (1 : ℝ) ↦
            ∫ y : Euclid3, oseenUnitBallBump.normed volume y • smoothWt lam F (t, y) := by
        ext t j
        obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
        rw [(PaperLib.Analysis.Sobolev.periodic_deriv hper_u).lift_coe τ, hderiv_u τ]
      have hdt_le : lpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_u).lift (ENNReal.ofReal q)
            (@AddCircle.haarAddCircle 1 _) ≤
          M0 * V2 ^ (1 - 1 / q) *
            lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
        rw [heq_dt]
        exact lpNorm_weighted_integral_le hq.le hM0_pos.le
          (oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous
          (fun x hx ↦ oseenUnitBallWeight_eq_zero_of_notMem_ball fun h1 ↦ hx (by
            rw [Metric.mem_ball, dist_zero_right] at h1 ⊢; linarith))
          (fun x ↦ by
            rw [Real.norm_of_nonneg (oseenUnitBallBump.nonneg_normed (μ := volume) x)]
            exact hM0_le x)
          (continuous_smoothWt lam F) hWt_mem
      have hfst_g2 := lpNorm_fst_restrict_ball (R := R) hq.le
        (h := fun t ↦ (periodic_smoothUAvg lam F).lift t - uMean lam F)
        ((continuous_smoothUAvg_lift lam F).sub continuous_const)
      have hpoinc' :
          lpNorm (fun t ↦ (periodic_smoothUAvg lam F).lift t - uMean lam F)
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) ≤
            lpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_u).lift (ENNReal.ofReal q)
              (@AddCircle.haarAddCircle 1 _) := by
        simpa only [uMean_def] using hpoinc.trans (by
          linarith [lpNorm_nonneg
            (f := (PaperLib.Analysis.Sobolev.periodic_deriv hper_u).lift)
            (p := ENNReal.ofReal q) (μ := @AddCircle.haarAddCircle 1 _)])
      calc lpNorm g2 (ENNReal.ofReal q) μR
          ≤ VR ^ (1 / q) * lpNorm (fun t ↦ (periodic_smoothUAvg lam F).lift t - uMean lam F)
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) := hfst_g2
        _ ≤ VR ^ (1 / q) * lpNorm (PaperLib.Analysis.Sobolev.periodic_deriv hper_u).lift
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle 1 _) :=
            mul_le_mul_of_nonneg_left hpoinc' (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ ≤ VR ^ (1 / q) * (M0 * V2 ^ (1 - 1 / q) *
              lpNorm (smoothWt lam F) (ENNReal.ofReal q) (torusSpaceMeasure 1)) :=
            mul_le_mul_of_nonneg_left hdt_le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ ≤ VR ^ (1 / q) * (M0 * V2 ^ (1 - 1 / q) *
              (C * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1))) := by
            gcongr
        _ = K2 * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by ring
    have htri := lpNorm_add_le_of_one_le hq.le
      (memLp_restrict_ball_torus_of_continuous (R := R) hq0 hg1_cont)
      (memLp_restrict_ball_torus_of_continuous (R := R) hq0 hg2_cont)
    rw [hsplit]
    have hfn_nn : 0 ≤ lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := lpNorm_nonneg
    nlinarith

/-- **Uniform local $L^q(\mathbb{T}_1 \times B_R)$ estimate for renormalized smooth solutions**:
for every $1 < q < \infty$, $\lambda > 0$, and $R > 0$, there exists $K > 0$ such that
$\|u\|_{L^q(\mathbb{T}_1 \times B_R)} + \|Du\|_{L^q(\mathbb{T}_1 \times B_R)} +
\|p\|_{L^q(\mathbb{T}_1 \times B_R)} \le K \|F\|_{L^q(\mathbb{T}_1 \times \mathbb{R}^3)}$ for
all $F \in \mathrm{AnnulusTrigPoly}$. -/
theorem exists_renorm_local_lq_bound {q lam R : ℝ} (hq : 1 < q) (hlam : 0 < lam) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧
      ∀ F : AnnulusTrigPoly,
        let μR := (torusSpaceMeasure 1).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)
        MemLp (renormU q lam F) (ENNReal.ofReal q) μR ∧
        MemLp (renormDu q lam F) (ENNReal.ofReal q) μR ∧
        MemLp (renormP q F) (ENNReal.ofReal q) μR ∧
        lpNorm (renormU q lam F) (ENNReal.ofReal q) μR +
          lpNorm (renormDu q lam F) (ENNReal.ofReal q) μR +
          lpNorm (renormP q F) (ENNReal.ofReal q) μR ≤
          K * lpNorm F.eval (ENNReal.ofReal q) (torusSpaceMeasure 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨Ku, hKu, hU⟩ := exists_renormU_local_lq_bound (q := q) hq hlam hR
  obtain ⟨KDu, hKDu, hDu⟩ := exists_renormDu_local_lq_bound (q := q) hq hlam hR
  obtain ⟨Kp, hKp, hP⟩ := exists_renormP_local_lq_bound (q := q) hq hlam hR
  refine ⟨Ku + KDu + Kp, by positivity, fun F ↦ ?_⟩
  refine ⟨memLp_restrict_ball_torus_of_continuous hq0 (continuous_renormU q lam F),
    memLp_restrict_ball_torus_of_continuous hq0 (continuous_renormDu q lam F),
    memLp_restrict_ball_torus_of_continuous hq0 (continuous_renormP q F), ?_⟩
  have h1 := hU F
  have h2 := hDu F
  have h3 := hP F
  linarith

end ComponentLocalBounds

end TauCeti.PDE
