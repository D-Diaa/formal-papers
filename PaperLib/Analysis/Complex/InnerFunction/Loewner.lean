/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Radial

import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Löwner's Lemma Inequality for Holomorphic Self-Maps of the Unit Disk

This module proves **Löwner's lemma inequality** for arbitrary holomorphic self-maps
`g : ℂ → ℂ` of the open unit disk `Metric.ball (0 : ℂ) 1` under standard Lean axioms,
extending the inner-function pushforward identity from
`PaperLib.Analysis.Complex.InnerFunction.Radial` to general holomorphic self-maps:

* For any holomorphic `g` mapping `ball (0 : ℂ) 1` into `ball (0 : ℂ) 1`, any Borel measurable
  boundary subset `S ⊆ unitCircleSet`, and any `w ∈ ball (0 : ℂ) 1`,
  `diskHarmonicMeasure w (innerRadialMap g ⁻¹' S) ≤ diskHarmonicMeasure (g w) S`.
* Specialization to `w = 0` (`Complex.unitCircleMeasure_preimage_innerRadialMap_le`), real-valued
  `.toReal` form (`Complex.diskHarmonicMeasure_preimage_innerRadialMap_le_real`), and recovery of
  equality for inner functions
  (`Complex.IsInnerFunction.diskHarmonicMeasure_preimage_innerRadialMap_eq`).
* Concrete strict-inequality witness `g(z) = z / 2` (`S = unitCircleSet`), concrete equality
  witness `g = id`, and sharpness witness `g(z) = 0` with `S = {0}` showing that the boundary
  support hypothesis `S ⊆ unitCircleSet` cannot be omitted.

## Main declarations

* `Complex.diskHarmonicMeasure_preimage_innerRadialMap_le`
* `Complex.unitCircleMeasure_preimage_innerRadialMap_le`
* `Complex.diskHarmonicMeasure_preimage_innerRadialMap_le_real`
* `Complex.IsInnerFunction.diskHarmonicMeasure_preimage_innerRadialMap_eq`
* `Complex.diskHarmonicMeasure_preimage_innerRadialMap_strict_half_id`
* `Complex.diskHarmonicMeasure_preimage_innerRadialMap_eq_id`
* `Complex.diskHarmonicMeasure_preimage_innerRadialMap_sharpness_const_zero`
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Complex

/-! ### Helper Infrastructure for Radial Sequences, Poisson Integrals, and Approximation -/

section Helpers

private def loewnerRadialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma loewnerRadialSeq_pos (n : ℕ) : 0 < loewnerRadialSeq n := by
  have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [loewnerRadialSeq]; linarith

private lemma loewnerRadialSeq_lt_one (n : ℕ) : loewnerRadialSeq n < 1 :=
  sub_lt_self 1 (by positivity)

private lemma loewnerRadialSeq_mul_mem_ball (n : ℕ) {ξ : ℂ} (hξ : ξ ∈ unitCircleSet) :
    (loewnerRadialSeq n : ℂ) * ξ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (loewnerRadialSeq_pos n).le,
    mem_unitCircleSet_iff.mp hξ, mul_one]
  exact loewnerRadialSeq_lt_one n

private lemma tendsto_loewnerRadialSeq : Tendsto loewnerRadialSeq atTop (𝓝[<] (1 : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h1 : Tendsto loewnerRadialSeq atTop (𝓝 1) := by
    change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
    (Eventually.of_forall loewnerRadialSeq_lt_one)

private lemma restrict_unitCircleMeasure_unitCircleSet :
    unitCircleMeasure.restrict unitCircleSet = unitCircleMeasure := by
  ext s hs
  rw [Measure.restrict_apply hs]
  exact measure_congr (ae_mem_unitCircleSet.mono fun x hx ↦ by simp [hx])

private lemma poissonKernel_zero_nonneg {w ξ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hξ : ξ ∈ unitCircleSet) : 0 ≤ poissonKernel 0 w ξ :=
  TauCeti.poissonKernel_nonneg (by
    rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hξ]
    exact (mem_ball_zero_iff.mp hw).le)

private lemma poissonKernel_zero_harnack_le {w ξ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hξ : ξ ∈ unitCircleSet) :
    poissonKernel 0 w ξ ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hξn : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
  rw [poissonKernel_def, sub_zero, sub_zero, hξn, one_pow]
  have hden_ge : 1 - ‖w‖ ≤ ‖ξ - w‖ := by
    have htri := norm_sub_norm_le ξ w
    rwa [hξn] at htri
  have hden_sq : (1 - ‖w‖) ^ 2 ≤ ‖ξ - w‖ ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hw1.le) hden_ge 2
  calc (1 - ‖w‖ ^ 2) / ‖ξ - w‖ ^ 2
      ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w])
          (sq_pos_of_pos (sub_pos.mpr hw1)) hden_sq
    _ = (1 + ‖w‖) / (1 - ‖w‖) := by
        have hne : 1 - ‖w‖ ≠ 0 := (sub_pos.mpr hw1).ne'
        field_simp [hne]; ring

private lemma harmonicOnNhd_planarPoissonIntegral_comp {φ : ℂ → ℝ} (hφ : Continuous φ)
    {s : Set ℂ} (hs : IsOpen s) {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f s)
    (hf_maps : MapsTo f s (ball (0 : ℂ) 1)) :
    HarmonicOnNhd (fun z ↦ TauCeti.planarPoissonIntegral φ 0 1 (f z)) s := by
  let F : ℂ → ℂ := fun z ↦
    Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (φ ζ : ℂ)) 0 1
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) :=
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul
      ((Complex.continuous_ofReal.comp hφ).continuousOn.circleIntegrable zero_le_one)).mono
      fun z hz hzs ↦ (mem_ball_zero_iff.mp hz).ne (by simpa [mem_sphere_zero_iff_norm] using hzs)
  have hu_eq_re : ∀ y ∈ ball (0 : ℂ) 1, TauCeti.planarPoissonIntegral φ 0 1 y = (F y).re :=
    fun y hy ↦ by
      rw [TauCeti.planarPoissonIntegral_def,
        re_circleAverage_herglotzRieszKernel_smul
          (hφ.continuousOn.circleIntegrable zero_le_one)
          (by simpa [mem_sphere_zero_iff_norm] using (mem_ball_zero_iff.mp hy).ne)]
      exact Real.circleAverage_congr_sphere fun ζ _ ↦ by
        simp [poissonKernel_eq_re_herglotzRieszKernel]
  intro z hz
  have hcomp : AnalyticAt ℂ (fun y ↦ F (f y)) z :=
    (hF_an (f z) (hf_maps hz)).comp ((hf_diff.analyticOnNhd hs) z hz)
  have heq : (fun y ↦ TauCeti.planarPoissonIntegral φ 0 1 (f y)) =ᶠ[𝓝 z]
      fun y ↦ (F (f y)).re := by
    filter_upwards [hs.mem_nhds hz] with y hy
    exact hu_eq_re (f y) (hf_maps hy)
  exact (harmonicAt_congr_nhds heq).mpr hcomp.harmonicAt_re

private lemma planarPoissonIntegral_mem_Icc_of_mem_Icc {φ : ℂ → ℝ} (hφ : Continuous φ)
    (hφ_icc : ∀ x : ℂ, φ x ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    TauCeti.planarPoissonIntegral φ 0 1 z ∈ Icc (0 : ℝ) 1 := by
  have hz_abs : z ∈ ball (0 : ℂ) |1| := by simpa using hz
  refine ⟨TauCeti.planarPoissonIntegral_nonneg hz_abs fun ζ _ ↦ (hφ_icc ζ).1, ?_⟩
  calc TauCeti.planarPoissonIntegral φ 0 1 z
      ≤ TauCeti.planarPoissonIntegral (fun _ ↦ (1 : ℝ)) 0 1 z :=
        TauCeti.planarPoissonIntegral_mono (hφ.continuousOn.circleIntegrable zero_le_one)
          (continuousOn_const.circleIntegrable zero_le_one) hz_abs fun ζ _ ↦ (hφ_icc ζ).2
    _ = 1 := TauCeti.planarPoissonIntegral_const hz_abs 1

private lemma diskHarmonicMeasure_toReal_eq_integral_poissonKernel {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) {s : Set ℂ} (hs : MeasurableSet s) :
    (diskHarmonicMeasure w s).toReal =
      ∫ ξ, poissonKernel 0 w ξ * s.indicator (fun _ ↦ (1 : ℝ)) ξ ∂unitCircleMeasure := by
  have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
    isProbabilityMeasure_diskHarmonicMeasure hw
  rw [← measureReal_def, ← integral_indicator_one hs, integral_diskHarmonicMeasure_eq hw]
  simp only [smul_eq_mul]
  rfl

private lemma diskHarmonicMeasure_unitCircleSet_eq_one {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    diskHarmonicMeasure w unitCircleSet = 1 := by
  have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
    isProbabilityMeasure_diskHarmonicMeasure hw
  have hcompl0 : diskHarmonicMeasure w unitCircleSetᶜ = 0 :=
    (diskHarmonicMeasure_eq_zero_iff hw measurableSet_unitCircleSet.compl).mpr
      (ae_iff.mp ae_mem_unitCircleSet)
  have hadd := measure_add_measure_compl measurableSet_unitCircleSet (μ := diskHarmonicMeasure w)
  rw [measure_univ, hcompl0, add_zero] at hadd
  exact hadd

private lemma measurable_poissonKernel_zero (w : ℂ) : Measurable (poissonKernel 0 w) := by
  have hp : poissonKernel 0 w = fun z ↦ (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖z - 0 - (w - 0)‖ ^ 2 :=
    funext (poissonKernel_def 0 w)
  rw [hp]; fun_prop

private lemma integrable_poissonKernel_mul_unit_interval {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {φ : ℂ → ℝ} (hφ_m : Measurable φ) (hφ_bd : ∀ ξ, φ ξ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ξ ↦ poissonKernel 0 w ξ * φ ξ) unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hC : 0 ≤ (1 + ‖w‖) / (1 - ‖w‖) :=
    div_nonneg (by linarith [norm_nonneg w]) (sub_nonneg.mpr (mem_ball_zero_iff.mp hw).le)
  refine Integrable.of_bound ((measurable_poissonKernel_zero w).mul hφ_m).aestronglyMeasurable
    (((1 + ‖w‖) / (1 - ‖w‖)) * 1) (ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (poissonKernel_zero_nonneg hw hξ),
    Real.norm_of_nonneg (hφ_bd ξ).1]
  exact mul_le_mul (poissonKernel_zero_harnack_le hw hξ) (hφ_bd ξ).2 (hφ_bd ξ).1 hC

end Helpers

/-! ### Step-by-Step Proof of Löwner's Lemma Inequality -/

section LoewnerInequality

private lemma diskHarmonicMeasure_preimage_innerRadialMap_le_isOpen_superset
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {K U : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ unitCircleSet)
    (hU : IsOpen U) (hKU : K ⊆ U) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    diskHarmonicMeasure w (innerRadialMap g ⁻¹' K) ≤ diskHarmonicMeasure (g w) U := by
  classical
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
    isProbabilityMeasure_diskHarmonicMeasure hw
  have : IsProbabilityMeasure (diskHarmonicMeasure (g w)) :=
    isProbabilityMeasure_diskHarmonicMeasure (hg_maps hw)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  obtain ⟨φ, hφ0, hφ1, hφ_icc⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    hK.isClosed (disjoint_compl_left_iff_subset.mpr hKU)
  let u : ℂ → ℝ := TauCeti.planarPoissonIntegral φ 0 1
  have hu_cont : ContinuousOn u (ball (0 : ℂ) 1) := by
    have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral (c := 0) (R := 1)
      (φ.continuous.continuousOn.circleIntegrable zero_le_one)
    intro z hz
    exact (hharm z (by simpa [mem_sphere_zero_iff_norm] using (mem_ball_zero_iff.mp hz).ne))
      |>.1.continuousAt.continuousWithinAt
  have hug_harm : HarmonicOnNhd (u ∘ g) (ball (0 : ℂ) 1) :=
    harmonicOnNhd_planarPoissonIntegral_comp φ.continuous isOpen_ball hg_diff hg_maps
  have hg_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g :=
    ⟨hg_diff, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hg_maps hz)).le⟩
  have hw_C : 0 ≤ (1 + ‖w‖) / (1 - ‖w‖) :=
    div_nonneg (by linarith [norm_nonneg w]) (sub_nonneg.mpr (mem_ball_zero_iff.mp hw).le)
  let ψ : ℂ → ℝ := fun z ↦
    if z ∈ unitCircleSet then φ z else if z ∈ ball (0 : ℂ) 1 then u z else 0
  have hψ_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun ξ ↦ poissonKernel 0 w ξ * u (g ((loewnerRadialSeq n : ℂ) * ξ)))
      unitCircleMeasure := fun n ↦ by
    have hcont : ContinuousOn
        (fun ξ : ℂ ↦ poissonKernel 0 w ξ * u (g ((loewnerRadialSeq n : ℂ) * ξ)))
        unitCircleSet := by
      have hK_c := TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := unitCircleSet)
        fun h ↦ (mem_ball_zero_iff.mp hw).ne (mem_unitCircleSet_iff.mp h)
      have hug_c : ContinuousOn (u ∘ g) (ball (0 : ℂ) 1) :=
        fun z hz ↦ (hug_harm z hz).1.continuousAt.continuousWithinAt
      exact hK_c.mul (hug_c.comp (continuous_const.mul continuous_id).continuousOn
        fun ξ hξ ↦ loewnerRadialSeq_mul_mem_ball n hξ)
    exact restrict_unitCircleMeasure_unitCircleSet ▸
      hcont.aestronglyMeasurable measurableSet_unitCircleSet
  have hlim_ae : ∀ᵐ ξ ∂unitCircleMeasure, Tendsto
      (fun n : ℕ ↦ poissonKernel 0 w ξ * u (g ((loewnerRadialSeq n : ℂ) * ξ)))
      atTop (𝓝 (poissonKernel 0 w ξ * ψ (innerRadialMap g ξ))) := by
    filter_upwards [ae_mem_unitCircleSet,
      ae_exists_radial_limit_of_isBoundedHolomorphicOn hg_bh] with ξ hξ hrad
    have hrad_seq : Tendsto (fun n : ℕ ↦ g ((loewnerRadialSeq n : ℂ) * ξ)) atTop
        (𝓝 (innerRadialMap g ξ)) :=
      hrad.comp tendsto_loewnerRadialSeq
    have hnorm_le : ‖innerRadialMap g ξ‖ ≤ 1 :=
      norm_innerRadialMap_le zero_le_one (fun _ hz ↦ (mem_ball_zero_iff.mp (hg_maps hz)).le) ξ
    refine tendsto_const_nhds.mul ?_
    by_cases hmem : innerRadialMap g ξ ∈ unitCircleSet
    · have hψ_eq : ψ (innerRadialMap g ξ) = φ (innerRadialMap g ξ) := by
        dsimp only [ψ]; split_ifs; rfl
      rw [hψ_eq]
      have hpath : Tendsto (fun n : ℕ ↦ g ((loewnerRadialSeq n : ℂ) * ξ)) atTop
          (𝓝[ball (0 : ℂ) 1] (innerRadialMap g ξ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrad_seq
          (Eventually.of_forall fun n ↦ hg_maps (loewnerRadialSeq_mul_mem_ball n hξ))
      exact (TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1) φ.continuous.continuousOn
        (by simpa [unitCircleSet_def] using hmem)).comp (by simpa using hpath)
    · have hball : innerRadialMap g ξ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_ne hnorm_le fun h ↦ hmem (mem_unitCircleSet_iff.mpr h)
      have hψ_eq : ψ (innerRadialMap g ξ) = u (innerRadialMap g ξ) := by
        dsimp only [ψ]; split_ifs; rfl
      rw [hψ_eq]
      exact (hu_cont.continuousAt (isOpen_ball.mem_nhds hball)).tendsto.comp hrad_seq
  have hlim_L : Tendsto (fun n : ℕ ↦ u (g ((loewnerRadialSeq n : ℂ) * w))) atTop
      (𝓝 (u (g w))) := by
    have hpath : Tendsto (fun n : ℕ ↦ (loewnerRadialSeq n : ℂ) * w) atTop (𝓝 w) := by
      have h1 := tendsto_loewnerRadialSeq.mono_right nhdsWithin_le_nhds
      simpa using (continuous_ofReal.continuousAt.tendsto.comp h1).mul_const w
    exact (hug_harm w hw).1.continuousAt.tendsto.comp hpath
  have hlim_R : Tendsto (fun n : ℕ ↦
      ∫ ξ, poissonKernel 0 w ξ * u (g ((loewnerRadialSeq n : ℂ) * ξ)) ∂unitCircleMeasure)
      atTop (𝓝 (∫ ξ, poissonKernel 0 w ξ * ψ (innerRadialMap g ξ) ∂unitCircleMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ ((1 + ‖w‖) / (1 - ‖w‖)) * 1) hψ_meas (integrable_const _) ?_ hlim_ae
    intro n
    filter_upwards [ae_mem_unitCircleSet] with ξ hξ
    have hu_icc := planarPoissonIntegral_mem_Icc_of_mem_Icc φ.continuous hφ_icc
      (hg_maps (loewnerRadialSeq_mul_mem_ball n hξ))
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_zero_nonneg hw hξ),
      Real.norm_of_nonneg hu_icc.1]
    exact mul_le_mul (poissonKernel_zero_harnack_le hw hξ) hu_icc.2 hu_icc.1 hw_C
  have hu_eq_int : u (g w) =
      ∫ ξ, poissonKernel 0 w ξ * ψ (innerRadialMap g ξ) ∂unitCircleMeasure := by
    refine tendsto_nhds_unique hlim_L (hlim_R.congr fun n ↦ ?_)
    have hr0 := loewnerRadialSeq_pos n
    have hr1 := loewnerRadialSeq_lt_one n
    let s_n : Set ℂ := (fun y : ℂ ↦ (loewnerRadialSeq n : ℂ) * y) ⁻¹' ball (0 : ℂ) 1
    have hs_open : IsOpen s_n := isOpen_ball.preimage (continuous_const.mul continuous_id)
    have hs_sub : closedBall (0 : ℂ) 1 ⊆ s_n := fun z hz ↦ by
      rw [mem_preimage, mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
    have hdiff_r : DifferentiableOn ℂ (fun y : ℂ ↦ g ((loewnerRadialSeq n : ℂ) * y)) s_n :=
      hg_diff.comp (differentiableOn_const _ |>.mul differentiableOn_id) fun _ hy ↦ hy
    have hharm_r : HarmonicOnNhd (fun z : ℂ ↦ u (g ((loewnerRadialSeq n : ℂ) * z)))
        (closedBall (0 : ℂ) 1) :=
      (harmonicOnNhd_planarPoissonIntegral_comp φ.continuous hs_open hdiff_r
        (fun _ hy ↦ hg_maps hy)).mono hs_sub
    rw [integral_unitCircleMeasure_eq_circleAverage]
    have hca := hharm_r.circleAverage_poissonKernel_smul (by simpa using hw)
    simpa only [Pi.smul_def, Pi.mul_def, smul_eq_mul] using hca
  have hK_meas : MeasurableSet (innerRadialMap g ⁻¹' K) :=
    hK.isClosed.measurableSet.preimage (measurable_innerRadialMap hg_diff.continuousOn)
  have hLHS : (diskHarmonicMeasure w (innerRadialMap g ⁻¹' K)).toReal =
      ∫ ξ, poissonKernel 0 w ξ * K.indicator (fun _ ↦ (1 : ℝ)) (innerRadialMap g ξ)
        ∂unitCircleMeasure := by
    rw [diskHarmonicMeasure_toReal_eq_integral_poissonKernel hw hK_meas]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hmem : innerRadialMap g ξ ∈ K <;> simp [hmem]
  have hint_ind : Integrable
      (fun ξ ↦ poissonKernel 0 w ξ * K.indicator (fun _ ↦ (1 : ℝ)) (innerRadialMap g ξ))
      unitCircleMeasure :=
    integrable_poissonKernel_mul_unit_interval hw
      ((measurable_const.indicator hK.isClosed.measurableSet).comp
        (measurable_innerRadialMap hg_diff.continuousOn))
      fun _ ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) _,
        indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one⟩
  have hint_ψ : Integrable
      (fun ξ ↦ poissonKernel 0 w ξ * ψ (innerRadialMap g ξ)) unitCircleMeasure := by
    have haesm := aestronglyMeasurable_of_tendsto_ae atTop hψ_meas hlim_ae
    refine Integrable.of_bound haesm (((1 + ‖w‖) / (1 - ‖w‖)) * 1) ?_
    filter_upwards [ae_mem_unitCircleSet] with ξ hξ
    have hψ_icc : ψ (innerRadialMap g ξ) ∈ Icc (0 : ℝ) 1 := by
      dsimp only [ψ]
      split_ifs with h1 h2
      · exact hφ_icc _
      · exact planarPoissonIntegral_mem_Icc_of_mem_Icc φ.continuous hφ_icc h2
      · exact ⟨le_rfl, zero_le_one⟩
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_zero_nonneg hw hξ),
      Real.norm_of_nonneg hψ_icc.1]
    exact mul_le_mul (poissonKernel_zero_harnack_le hw hξ) hψ_icc.2 hψ_icc.1 hw_C
  have hle_mid : (diskHarmonicMeasure w (innerRadialMap g ⁻¹' K)).toReal ≤ u (g w) := by
    rw [hLHS, hu_eq_int]
    refine integral_mono_ae hint_ind hint_ψ (ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (poissonKernel_zero_nonneg hw hξ)
    dsimp only [ψ]
    by_cases hzK : innerRadialMap g ξ ∈ K
    · have hz_c : innerRadialMap g ξ ∈ unitCircleSet := hK_sub hzK
      split_ifs
      rw [indicator_of_mem hzK, hφ1 hzK, Pi.one_apply]
    · simp only [hzK, not_false_eq_true, indicator_of_notMem]
      split_ifs with h1 h2
      · exact (hφ_icc _).1
      · exact (planarPoissonIntegral_mem_Icc_of_mem_Icc φ.continuous hφ_icc h2).1
      · exact le_rfl
  have hle_RHS : u (g w) ≤ (diskHarmonicMeasure (g w) U).toReal := by
    rw [diskHarmonicMeasure_toReal_eq_integral_poissonKernel (hg_maps hw) hU.measurableSet]
    have hu_int : u (g w) = ∫ ξ, poissonKernel 0 (g w) ξ * φ ξ ∂unitCircleMeasure := by
      dsimp only [u]
      rw [TauCeti.planarPoissonIntegral_def, ← integral_unitCircleMeasure_eq_circleAverage]
      rfl
    rw [hu_int]
    have hint_φ := integrable_poissonKernel_mul_unit_interval (hg_maps hw)
      φ.continuous.measurable hφ_icc
    have hint_U := integrable_poissonKernel_mul_unit_interval (hg_maps hw)
      (measurable_const.indicator hU.measurableSet) fun _ ↦
        ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) _,
          indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one⟩
    refine integral_mono_ae hint_φ hint_U (ae_mem_unitCircleSet.mono fun ξ hξ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (poissonKernel_zero_nonneg (hg_maps hw) hξ)
    by_cases hξU : ξ ∈ U
    · simp [hξU, (hφ_icc ξ).2]
    · simp [hξU, hφ0 hξU]
  exact hle_mid.trans hle_RHS

private lemma diskHarmonicMeasure_preimage_innerRadialMap_le_of_isCompact
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ unitCircleSet)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    diskHarmonicMeasure w (innerRadialMap g ⁻¹' K) ≤ diskHarmonicMeasure (g w) K := by
  have : IsProbabilityMeasure (diskHarmonicMeasure (g w)) :=
    isProbabilityMeasure_diskHarmonicMeasure (hg_maps hw)
  rw [Set.measure_eq_iInf_isOpen K (diskHarmonicMeasure (g w))]
  refine le_iInf₂ fun U hKU ↦ le_iInf fun hU ↦ ?_
  exact diskHarmonicMeasure_preimage_innerRadialMap_le_isOpen_superset
    hg_diff hg_maps hK hK_sub hU hKU hw

private lemma diskHarmonicMeasure_preimage_innerRadialMap_le_of_isOpen
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {U : Set ℂ} (hU : IsOpen U) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    diskHarmonicMeasure w (innerRadialMap g ⁻¹' (U ∩ unitCircleSet)) ≤
      diskHarmonicMeasure (g w) U := by
  obtain ⟨F, hF_cl, hF_sub, hF_union, hF_mono⟩ := hU.exists_iUnion_isClosed
  let K : ℕ → Set ℂ := fun n ↦ unitCircleSet ∩ F n
  have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun n ↦
    isCompact_unitCircleSet.inter_right (hF_cl n)
  have hK_mono : Monotone K := fun _ _ h ↦ inter_subset_inter_right _ (hF_mono h)
  have hK_union : U ∩ unitCircleSet = ⋃ n : ℕ, K n := by
    rw [inter_comm U unitCircleSet, ← hF_union, inter_iUnion]
  have hpre_mono : Monotone (fun n : ℕ ↦ innerRadialMap g ⁻¹' K n) :=
    fun _ _ h ↦ preimage_mono (hK_mono h)
  rw [hK_union, preimage_iUnion, hpre_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  calc diskHarmonicMeasure w (innerRadialMap g ⁻¹' K n)
      ≤ diskHarmonicMeasure (g w) (K n) :=
        diskHarmonicMeasure_preimage_innerRadialMap_le_of_isCompact
          hg_diff hg_maps (hK_comp n) inter_subset_left hw
    _ ≤ diskHarmonicMeasure (g w) U :=
        measure_mono (inter_subset_right.trans (hF_sub n))

end LoewnerInequality

/-! ### Main Theorems and Concrete Witnesses -/

section MainTheorems

/-- **Löwner's lemma inequality**: for every holomorphic self-map `g` of `ball (0 : ℂ) 1`, every
measurable boundary set `S ⊆ unitCircleSet`, and every `w ∈ ball (0 : ℂ) 1`,
`diskHarmonicMeasure w (innerRadialMap g ⁻¹' S) ≤ diskHarmonicMeasure (g w) S`. -/
theorem diskHarmonicMeasure_preimage_innerRadialMap_le {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {S : Set ℂ} (hS : MeasurableSet S) (hS_sub : S ⊆ unitCircleSet)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    diskHarmonicMeasure w (innerRadialMap g ⁻¹' S) ≤ diskHarmonicMeasure (g w) S := by
  have : IsProbabilityMeasure (diskHarmonicMeasure (g w)) :=
    isProbabilityMeasure_diskHarmonicMeasure (hg_maps hw)
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨U, hSU, hU, hrU⟩ := Measure.OuterRegular.outerRegular hS r hr
  calc diskHarmonicMeasure w (innerRadialMap g ⁻¹' S)
      ≤ diskHarmonicMeasure w (innerRadialMap g ⁻¹' (U ∩ unitCircleSet)) :=
        measure_mono (preimage_mono (subset_inter hSU hS_sub))
    _ ≤ diskHarmonicMeasure (g w) U :=
        diskHarmonicMeasure_preimage_innerRadialMap_le_of_isOpen hg_diff hg_maps hU hw
    _ < r := hrU

/-- **Löwner's lemma inequality at the origin**: for every holomorphic self-map `g` of
`ball (0 : ℂ) 1` and every measurable boundary set `S ⊆ unitCircleSet`,
`unitCircleMeasure (innerRadialMap g ⁻¹' S) ≤ diskHarmonicMeasure (g 0) S`. -/
theorem unitCircleMeasure_preimage_innerRadialMap_le {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {S : Set ℂ} (hS : MeasurableSet S) (hS_sub : S ⊆ unitCircleSet) :
    unitCircleMeasure (innerRadialMap g ⁻¹' S) ≤ diskHarmonicMeasure (g 0) S := by
  simpa [diskHarmonicMeasure_zero] using
    diskHarmonicMeasure_preimage_innerRadialMap_le hg_diff hg_maps hS hS_sub
      (mem_ball_self zero_lt_one)

/-- Real-valued `.toReal` version of Löwner's lemma inequality for holomorphic self-maps of
`ball (0 : ℂ) 1`. -/
theorem diskHarmonicMeasure_preimage_innerRadialMap_le_real {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {S : Set ℂ} (hS : MeasurableSet S) (hS_sub : S ⊆ unitCircleSet)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (diskHarmonicMeasure w (innerRadialMap g ⁻¹' S)).toReal ≤
      (diskHarmonicMeasure (g w) S).toReal := by
  have : IsProbabilityMeasure (diskHarmonicMeasure (g w)) :=
    isProbabilityMeasure_diskHarmonicMeasure (hg_maps hw)
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (diskHarmonicMeasure_preimage_innerRadialMap_le hg_diff hg_maps hS hS_sub hw)

/-- Equality in Löwner's lemma for inner functions: for every inner function `g`, every measurable
set `S : Set ℂ`, and every `w ∈ ball (0 : ℂ) 1`,
`diskHarmonicMeasure w (innerRadialMap g ⁻¹' S) = diskHarmonicMeasure (g w) S`. -/
theorem IsInnerFunction.diskHarmonicMeasure_preimage_innerRadialMap_eq {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {S : Set ℂ} (hS : MeasurableSet S)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    diskHarmonicMeasure w (innerRadialMap g ⁻¹' S) = diskHarmonicMeasure (g w) S := by
  rw [← Measure.map_apply hg.measurable_innerRadialMap hS,
    hg.map_innerRadialMap_diskHarmonicMeasure hw]

/-- **Concrete strict-inequality witness**: for the holomorphic self-map `g z = z / 2` and
`S = unitCircleSet`, `(innerRadialMap g)⁻¹' S = ∅`, so for every `w ∈ ball (0 : ℂ) 1` we obtain
strict inequality `0 = ω_w((g*)⁻¹' S) < ω_{g w}(S) = 1`. -/
theorem diskHarmonicMeasure_preimage_innerRadialMap_strict_half_id {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z / 2) (ball (0 : ℂ) 1) ∧
      MapsTo (fun z : ℂ ↦ z / 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      diskHarmonicMeasure w (innerRadialMap (fun z : ℂ ↦ z / 2) ⁻¹' unitCircleSet) = 0 ∧
      diskHarmonicMeasure (w / 2) unitCircleSet = 1 ∧
      diskHarmonicMeasure w (innerRadialMap (fun z : ℂ ↦ z / 2) ⁻¹' unitCircleSet) <
        diskHarmonicMeasure (w / 2) unitCircleSet := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z / 2) (ball (0 : ℂ) 1) := by fun_prop
  have hmaps : MapsTo (fun z : ℂ ↦ z / 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.mp hz]
  have hpre : innerRadialMap (fun z : ℂ ↦ z / 2) ⁻¹' unitCircleSet = ∅ := by
    ext ξ
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    by_cases hξ : ξ ∈ unitCircleSet
    · have hc : ContinuousAt (fun z : ℂ ↦ z / 2) ξ := by fun_prop
      rw [innerRadialMap_of_continuousAt hξ hc, mem_unitCircleSet_iff, norm_div,
        mem_unitCircleSet_iff.mp hξ, Complex.norm_ofNat]
      norm_num
    · rw [innerRadialMap_of_notMem_unitCircleSet _ hξ, mem_unitCircleSet_iff, norm_zero]
      norm_num
  have hLHS : diskHarmonicMeasure w (innerRadialMap (fun z : ℂ ↦ z / 2) ⁻¹' unitCircleSet) = 0 := by
    rw [hpre, measure_empty]
  have hRHS : diskHarmonicMeasure (w / 2) unitCircleSet = 1 :=
    diskHarmonicMeasure_unitCircleSet_eq_one (hmaps hw)
  refine ⟨hdiff, hmaps, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  exact zero_lt_one

/-- **Concrete equality witness**: for `g = id`, every measurable set `S` and every
`w ∈ ball (0 : ℂ) 1` attain equality `ω_w((id*)⁻¹' S) = ω_{id w}(S)`. -/
theorem diskHarmonicMeasure_preimage_innerRadialMap_eq_id {S : Set ℂ} (hS : MeasurableSet S)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    diskHarmonicMeasure w (innerRadialMap id ⁻¹' S) = diskHarmonicMeasure (id w) S :=
  isInnerFunction_id.diskHarmonicMeasure_preimage_innerRadialMap_eq hS hw

/-- **Sharpness witness for `S ⊆ unitCircleSet`**: for the constant map `g z = 0` and the Borel
singleton `S = {0}` (which is not contained in `unitCircleSet`), every `w ∈ ball (0 : ℂ) 1`
satisfies `ω_{g w}({0}) = 0 < 1 = ω_w((g*)⁻¹' {0})`, reversing Löwner's inequality. -/
theorem diskHarmonicMeasure_preimage_innerRadialMap_sharpness_const_zero {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) ∧
      MapsTo (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      MeasurableSet ({(0 : ℂ)} : Set ℂ) ∧
      ¬ (({(0 : ℂ)} : Set ℂ) ⊆ unitCircleSet) ∧
      diskHarmonicMeasure ((fun _ : ℂ ↦ (0 : ℂ)) w) ({(0 : ℂ)} : Set ℂ) = 0 ∧
      diskHarmonicMeasure w (innerRadialMap (fun _ : ℂ ↦ (0 : ℂ)) ⁻¹' ({(0 : ℂ)} : Set ℂ)) = 1 ∧
      diskHarmonicMeasure ((fun _ : ℂ ↦ (0 : ℂ)) w) ({(0 : ℂ)} : Set ℂ) <
        diskHarmonicMeasure w
          (innerRadialMap (fun _ : ℂ ↦ (0 : ℂ)) ⁻¹' ({(0 : ℂ)} : Set ℂ)) := by
  have hdiff : DifferentiableOn ℂ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) :=
    differentiableOn_const 0
  have hmaps : MapsTo (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ _ ↦
    mem_ball_self zero_lt_one
  have hS_meas : MeasurableSet ({(0 : ℂ)} : Set ℂ) := measurableSet_singleton 0
  have hnot_sub : ¬ (({(0 : ℂ)} : Set ℂ) ⊆ unitCircleSet) := fun h ↦ by
    have h0 := mem_unitCircleSet_iff.mp (h (mem_singleton (0 : ℂ)))
    rw [norm_zero] at h0
    norm_num at h0
  have hpre : innerRadialMap (fun _ : ℂ ↦ (0 : ℂ)) ⁻¹' ({(0 : ℂ)} : Set ℂ) = univ := by
    ext ξ
    simp only [mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    by_cases hξ : ξ ∈ unitCircleSet
    · exact innerRadialMap_of_continuousAt hξ continuousAt_const
    · exact innerRadialMap_of_notMem_unitCircleSet _ hξ
  have hLHS : diskHarmonicMeasure ((fun _ : ℂ ↦ (0 : ℂ)) w) ({(0 : ℂ)} : Set ℂ) = 0 := by
    have h0_sub : ({(0 : ℂ)} : Set ℂ) ⊆ unitCircleSetᶜ := fun x hx ↦ by
      rw [mem_singleton_iff.mp hx, mem_compl_iff, mem_unitCircleSet_iff, norm_zero]
      norm_num
    have hcompl0 : unitCircleMeasure unitCircleSetᶜ = 0 := ae_iff.mp ae_mem_unitCircleSet
    rw [diskHarmonicMeasure_zero]
    exact le_antisymm ((measure_mono h0_sub).trans_eq hcompl0) bot_le
  have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
    isProbabilityMeasure_diskHarmonicMeasure hw
  have hRHS :
      diskHarmonicMeasure w (innerRadialMap (fun _ : ℂ ↦ (0 : ℂ)) ⁻¹' ({(0 : ℂ)} : Set ℂ)) = 1 := by
    rw [hpre, measure_univ]
  refine ⟨hdiff, hmaps, hS_meas, hnot_sub, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  exact zero_lt_one

end MainTheorems

end Complex
