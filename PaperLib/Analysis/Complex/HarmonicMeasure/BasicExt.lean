/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Continuous Planar Subharmonic Functions, Perron Harmonic Measure, and Möbius Invariance

This module develops continuous planar subharmonic functions on open sets in `ℂ`, the Perron
harmonic measure `Complex.perronHarmonicMeasure`, the log-modulus subharmonic comparison principle,
domain-inclusion monotonicity on slit unit discs, holomorphic pullback of planar harmonic functions,
and unit-disc Möbius invariance of Perron harmonic measure in Lean with standard axioms.

## Main declarations

* `Complex.IsPlanarSubharmonicOn`, `Complex.isPlanarSubharmonicOn_def`,
  `Complex.isPlanarSubharmonicOn_iff`, `Complex.IsPlanarSubharmonicOn.le_of_limsup_le`:
  continuous planar subharmonic functions defined via the local circle-average sub-mean-value
  property, cone closure properties, and the boundary maximum principle.
* `Complex.perronHarmonicMeasureFamily`, `Complex.perronHarmonicMeasure`,
  `Complex.perronHarmonicMeasure_nonneg`, `Complex.perronHarmonicMeasure_le_one`,
  `Complex.perronHarmonicMeasure_mono_set`, `Complex.perronHarmonicMeasure_ball_sdiff_mono`,
  `Complex.le_perronHarmonicMeasure_of_isPlanarSubharmonicOn`: Perron harmonic measure on bounded
  open planar domains.
* `Complex.log_norm_le_mul_perronHarmonicMeasure`,
  `Complex.norm_le_rpow_perronHarmonicMeasure`,
  `Complex.log_norm_le_mul_perronHarmonicMeasure_ball_sdiff`,
  `Complex.norm_le_rpow_perronHarmonicMeasure_ball_sdiff`: log-modulus comparison principle for
  bounded holomorphic functions.
* `InnerProductSpace.HarmonicOnNhd.isPlanarSubharmonicOn`,
  `InnerProductSpace.HarmonicOnNhd.comp_differentiableOn`,
  `Complex.unitDiscInvMoebius`, `Complex.perronHarmonicMeasure_comp_unitDiscMoebius`,
  `Complex.perronHarmonicMeasure_self_eq_zero_unitDiscMoebius`: holomorphic pullback of planar
  harmonic functions and unit-disc Möbius invariance of Perron harmonic measure.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

/-! ### 1. Continuous Planar Subharmonic Functions and the Maximum Principle -/

section Subharmonic

/-- A real-valued function `u : ℂ → ℝ` is **continuous planar subharmonic** on `U : Set ℂ` if
`u` is continuous on `U` and every point `z ∈ U` admits a closed disc `closedBall z r₀ ⊆ U`
(`r₀ > 0`) on which `u z ≤ Real.circleAverage u z r` for all `r ∈ Set.Ioo 0 r₀`. -/
def IsPlanarSubharmonicOn (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ContinuousOn u U ∧
    ∀ z ∈ U, ∃ r₀ > 0, Metric.closedBall z r₀ ⊆ U ∧
      ∀ r ∈ Set.Ioo 0 r₀, u z ≤ Real.circleAverage u z r

/-- Definitional unfolding of `Complex.IsPlanarSubharmonicOn`. -/
theorem isPlanarSubharmonicOn_def (u : ℂ → ℝ) (U : Set ℂ) :
    IsPlanarSubharmonicOn u U =
      (ContinuousOn u U ∧
        ∀ z ∈ U, ∃ r₀ > 0, Metric.closedBall z r₀ ⊆ U ∧
          ∀ r ∈ Set.Ioo 0 r₀, u z ≤ Real.circleAverage u z r) :=
  (rfl)

/-- Equivalence characterization of `Complex.IsPlanarSubharmonicOn`. -/
@[simp, grind =]
theorem isPlanarSubharmonicOn_iff {u : ℂ → ℝ} {U : Set ℂ} :
    IsPlanarSubharmonicOn u U ↔
      ContinuousOn u U ∧
        ∀ z ∈ U, ∃ r₀ > 0, Metric.closedBall z r₀ ⊆ U ∧
          ∀ r ∈ Set.Ioo 0 r₀, u z ≤ Real.circleAverage u z r :=
  Iff.rfl

/-- Constructor for `Complex.IsPlanarSubharmonicOn`. -/
theorem isPlanarSubharmonicOn_mk {u : ℂ → ℝ} {U : Set ℂ} (hc : ContinuousOn u U)
    (havg : ∀ z ∈ U, ∃ r₀ > 0, Metric.closedBall z r₀ ⊆ U ∧
      ∀ r ∈ Set.Ioo 0 r₀, u z ≤ Real.circleAverage u z r) :
    IsPlanarSubharmonicOn u U :=
  ⟨hc, havg⟩

/-- A continuous planar subharmonic function on `U` is continuous on `U`. -/
theorem IsPlanarSubharmonicOn.continuousOn {u : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) : ContinuousOn u U :=
  hu.1

/-- Local sub-mean-value property for `Complex.IsPlanarSubharmonicOn`. -/
theorem IsPlanarSubharmonicOn.exists_closedBall_circleAverage {u : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) {z : ℂ} (hz : z ∈ U) :
    ∃ r₀ > 0, Metric.closedBall z r₀ ⊆ U ∧
      ∀ r ∈ Set.Ioo 0 r₀, u z ≤ Real.circleAverage u z r :=
  hu.2 z hz

/-- Any domain supporting a continuous planar subharmonic function is open in `ℂ`. -/
theorem IsPlanarSubharmonicOn.isOpen {u : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) : IsOpen U := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨r₀, hr₀, hsub, -⟩ := hu.2 z hz
  exact ⟨r₀, hr₀, ball_subset_closedBall.trans hsub⟩

/-- Every constant real function is continuous planar subharmonic on any open set `U`. -/
theorem isPlanarSubharmonicOn_const {U : Set ℂ} (hU : IsOpen U) (c : ℝ) :
    IsPlanarSubharmonicOn (fun _ ↦ c) U := by
  refine ⟨continuousOn_const, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
  exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεU,
    fun r _ ↦ by rw [Real.circleAverage_const]⟩

/-- The sum of two continuous planar subharmonic functions on `U` is continuous planar
subharmonic on `U`. -/
theorem IsPlanarSubharmonicOn.add {u v : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) (hv : IsPlanarSubharmonicOn v U) :
    IsPlanarSubharmonicOn (u + v) U := by
  refine ⟨hu.1.add hv.1, fun z hz ↦ ?_⟩
  obtain ⟨r₁, hr₁, hsub₁, havg₁⟩ := hu.2 z hz
  obtain ⟨r₂, hr₂, hsub₂, havg₂⟩ := hv.2 z hz
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
    (closedBall_subset_closedBall (min_le_left r₁ r₂)).trans hsub₁, fun r hr ↦ ?_⟩
  have hcb : closedBall z |r| ⊆ U := by
    rw [abs_of_pos hr.1]
    exact (closedBall_subset_closedBall hr.2.le).trans
      ((closedBall_subset_closedBall (min_le_left r₁ r₂)).trans hsub₁)
  rw [Pi.add_apply, Real.circleAverage_add
    ((hu.1.mono hcb).mono sphere_subset_closedBall).circleIntegrable'
    ((hv.1.mono hcb).mono sphere_subset_closedBall).circleIntegrable']
  exact add_le_add (havg₁ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩)
    (havg₂ r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩)

/-- Pointwise sum version of `Complex.IsPlanarSubharmonicOn.add`. -/
theorem IsPlanarSubharmonicOn.fun_add {u v : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) (hv : IsPlanarSubharmonicOn v U) :
    IsPlanarSubharmonicOn (fun z ↦ u z + v z) U := hu.add hv

/-- A nonnegative scalar multiple of a continuous planar subharmonic function on `U` is
continuous planar subharmonic on `U`. -/
theorem IsPlanarSubharmonicOn.smul_of_nonneg {u : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) {c : ℝ} (hc : 0 ≤ c) :
    IsPlanarSubharmonicOn (c • u) U := by
  refine ⟨hu.1.const_smul c, fun z hz ↦ ?_⟩
  obtain ⟨r₀, hr₀, hsub, havg⟩ := hu.2 z hz
  exact ⟨r₀, hr₀, hsub, fun r hr ↦ by
    rw [Pi.smul_apply, Real.circleAverage_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (havg r hr) hc⟩

/-- Pointwise scalar multiplication version of `Complex.IsPlanarSubharmonicOn.smul_of_nonneg`. -/
theorem IsPlanarSubharmonicOn.const_mul_of_nonneg {u : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) {c : ℝ} (hc : 0 ≤ c) :
    IsPlanarSubharmonicOn (fun z ↦ c * u z) U := hu.smul_of_nonneg hc

/-- Restriction of a continuous planar subharmonic function to an open subset `V ⊆ U` is
continuous planar subharmonic on `V`. -/
theorem IsPlanarSubharmonicOn.mono {u : ℂ → ℝ} {U V : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsPlanarSubharmonicOn u V := by
  refine ⟨hu.1.mono hVU, fun z hz ↦ ?_⟩
  obtain ⟨r₁, hr₁, -, havg⟩ := hu.2 z (hVU hz)
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.1 hV z hz
  exact ⟨min r₁ (r₂ / 2), lt_min hr₁ (half_pos hr₂),
    (closedBall_subset_closedBall (min_le_right _ _)).trans
      ((closedBall_subset_ball (half_lt_self hr₂)).trans hsub₂),
    fun r hr ↦ havg r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩⟩

/-- Congruence of `Complex.IsPlanarSubharmonicOn` for functions agreeing on `U`. -/
theorem IsPlanarSubharmonicOn.congr {u v : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) (h : Set.EqOn v u U) :
    IsPlanarSubharmonicOn v U := by
  refine ⟨hu.1.congr h, fun z hz ↦ ?_⟩
  obtain ⟨r₀, hr₀, hsub, havg⟩ := hu.2 z hz
  exact ⟨r₀, hr₀, hsub, fun r hr ↦ by
    rw [h hz]
    exact (havg r hr).trans_eq (Real.circleAverage_congr_sphere fun w hw ↦ (h (hsub
      ((sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le))
        (by simpa [abs_of_pos hr.1] using hw)))).symm)⟩

/-- Pointwise maximum of two continuous planar subharmonic functions on `U` is continuous planar
subharmonic on `U`. -/
theorem IsPlanarSubharmonicOn.sup {u v : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) (hv : IsPlanarSubharmonicOn v U) :
    IsPlanarSubharmonicOn (fun z ↦ max (u z) (v z)) U := by
  refine ⟨hu.1.sup hv.1, fun z hz ↦ ?_⟩
  obtain ⟨r₁, hr₁, hsub₁, havg₁⟩ := hu.2 z hz
  obtain ⟨r₂, hr₂, hsub₂, havg₂⟩ := hv.2 z hz
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
    (closedBall_subset_closedBall (min_le_left r₁ r₂)).trans hsub₁, fun r hr ↦ ?_⟩
  have hcb : closedBall z |r| ⊆ U := by
    rw [abs_of_pos hr.1]
    exact (closedBall_subset_closedBall hr.2.le).trans
      ((closedBall_subset_closedBall (min_le_left r₁ r₂)).trans hsub₁)
  have him := (((hu.1.sup hv.1).mono hcb).mono sphere_subset_closedBall).circleIntegrable'
  exact max_le
    ((havg₁ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).trans
      (Real.circleAverage_mono ((hu.1.mono hcb).mono sphere_subset_closedBall).circleIntegrable'
        him fun w _ ↦ le_max_left _ _))
    ((havg₂ r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩).trans
      (Real.circleAverage_mono ((hv.1.mono hcb).mono sphere_subset_closedBall).circleIntegrable'
        him fun w _ ↦ le_max_right _ _))

end Subharmonic

end Complex

namespace InnerProductSpace

/-- Every real-valued function harmonic on an open set `U ⊆ ℂ` is continuous planar subharmonic
on `U`. -/
theorem HarmonicOnNhd.isPlanarSubharmonicOn
    {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hu : HarmonicOnNhd u U) :
    Complex.IsPlanarSubharmonicOn u U := by
  refine ⟨hu.contDiffOn.continuousOn, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
  refine ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεU,
    fun r hr ↦ ?_⟩
  have hcb : closedBall z |r| ⊆ U := by
    rw [abs_of_pos hr.1]
    exact (closedBall_subset_closedBall hr.2.le).trans
      ((closedBall_subset_ball (half_lt_self hε)).trans hεU)
  rw [(hu.mono hcb).circleAverage_eq]

/-- **Holomorphic Pullback of Harmonic Functions**: if `h : ℂ → ℝ` is harmonic on an open set
`V ⊆ ℂ` and `f : ℂ → ℂ` is holomorphic on an open set `U ⊆ ℂ` mapping `U` into `V`, then
`h ∘ f` is harmonic on `U`. -/
theorem HarmonicOnNhd.comp_differentiableOn
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) {h : ℂ → ℝ} {f : ℂ → ℂ}
    (hh : HarmonicOnNhd h V) (hf : DifferentiableOn ℂ f U) (hfV : Set.MapsTo f U V) :
    HarmonicOnNhd (h ∘ f) U := by
  intro z₀ hz₀
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1 hV (f z₀) (hfV hz₀)
  obtain ⟨F, hF, hFeq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hh.mono hRV)
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  obtain ⟨r₂, hr₂, hr₂R⟩ := Metric.tendsto_nhds_nhds.1
    (hf.continuousOn.continuousAt (hU.mem_nhds hz₀)) R hR
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hf_an : AnalyticAt ℂ f z₀ :=
    (hf.mono ((ball_subset_ball (min_le_left _ _)).trans hr₁U)).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))
  refine (harmonicAt_congr_nhds ?_).1 ((hF (f z₀) (mem_ball_self hR)).comp hf_an).harmonicAt_re
  filter_upwards [ball_mem_nhds z₀ hr] with z hz
  exact hFeq (hr₂R (mem_ball.2 ((mem_ball.1 hz).trans_le (min_le_right _ _))))

end InnerProductSpace

namespace Complex

section SubharmonicMaxPrinciple

/-- Subtracting a function harmonic on `U` preserves continuous planar subharmonicity on `U`. -/
theorem IsPlanarSubharmonicOn.sub_harmonicOnNhd {u v : ℂ → ℝ} {U : Set ℂ}
    (hu : IsPlanarSubharmonicOn u U) (hv : InnerProductSpace.HarmonicOnNhd v U) :
    IsPlanarSubharmonicOn (u - v) U := by
  simpa only [sub_eq_add_neg] using hu.add (hv.neg.isPlanarSubharmonicOn hu.isOpen)

private lemma circleAverage_lt_of_le_of_lt {u : ℂ → ℝ} {z : ℂ} {r M : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (sphere z r)) (hle : ∀ w ∈ sphere z r, u w ≤ M)
    {w₀ : ℂ} (hw₀ : w₀ ∈ sphere z r) (hlt : u w₀ < M) :
    Real.circleAverage u z r < M := by
  have hex : ∃ θ₀ : ℝ, circleMap z r θ₀ = w₀ := by
    by_cases hwz : w₀ - z = 0
    · rw [sub_eq_zero] at hwz; rw [hwz, mem_sphere_iff_norm, sub_self, norm_zero] at hw₀; linarith
    · refine ⟨Complex.arg (w₀ - z), ?_⟩
      rw [circleMap, ← show ‖w₀ - z‖ = r from by simpa [dist_eq_norm] using hw₀,
        Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  obtain ⟨θ₀, rfl⟩ := hex
  rw [Real.circleAverage_eq_integral_add θ₀, smul_eq_mul, inv_mul_lt_iff₀ Real.two_pi_pos]
  let g : ℝ → ℝ := fun θ ↦ u (circleMap z r (θ + θ₀))
  have hg_cont : Continuous g :=
    hu.comp_continuous ((continuous_circleMap z r).comp (continuous_id.add continuous_const))
      fun θ ↦ circleMap_mem_sphere z hr.le (θ + θ₀)
  have hg0 : g 0 < M := by simpa [g] using hlt
  set m : ℝ := (g 0 + M) / 2
  obtain ⟨δ₀, hδ₀, hδ₀_lt⟩ := Metric.tendsto_nhds_nhds.1 hg_cont.continuousAt ((M - g 0) / 2)
    (by linarith)
  set δ : ℝ := min (δ₀ / 2) Real.pi
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) Real.pi_pos
  have hδ_lt_pi : δ < 2 * Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hint1 : IntervalIntegrable g volume 0 δ := hg_cont.intervalIntegrable 0 δ
  have hint2 : IntervalIntegrable g volume δ (2 * Real.pi) :=
    hg_cont.intervalIntegrable δ (2 * Real.pi)
  have h1 : ∫ θ in (0 : ℝ)..δ, g θ ≤ δ * m := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hδ_pos.le hint1 intervalIntegrable_const fun θ hθ ↦ by
        have hgd := hδ₀_lt (show dist θ 0 < δ₀ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
          exact (hθ.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀))
        rw [Real.dist_eq, abs_lt] at hgd; simp only [m]; linarith
  have h2 : ∫ θ in δ..(2 * Real.pi), g θ ≤ (2 * Real.pi - δ) * M := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hδ_lt_pi.le hint2 intervalIntegrable_const
        fun θ _ ↦ hle _ (circleMap_mem_sphere z hr.le (θ + θ₀))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hstrict : δ * m < δ * M := mul_lt_mul_of_pos_left (by simp only [m]; linarith) hδ_pos
  nlinarith

/-- **Subharmonic Maximum Principle** (with explicit `BddAbove` guard): if `u` is continuous
planar subharmonic on a bounded open set `U ⊆ ℂ`, bounded above on `U`, and satisfies
`Filter.limsup u (𝓝[U] ζ) ≤ 0` for every `ζ ∈ frontier U`, then `u z ≤ 0` for all `z ∈ U`. -/
theorem IsPlanarSubharmonicOn.le_of_bddAbove_of_limsup_le {u : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hu : IsPlanarSubharmonicOn u U)
    (hbdd : BddAbove (u '' U))
    (hfr : ∀ ζ ∈ frontier U, Filter.limsup u (𝓝[U] ζ) ≤ 0) :
    ∀ z ∈ U, u z ≤ 0 := by
  by_contra! hpos
  obtain ⟨z₀, hz₀, huz₀⟩ := hpos
  set M : ℝ := sSup (u '' U)
  have hM_pos : 0 < M := huz₀.trans_le (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
  have hu_le_M : ∀ w ∈ U, u w ≤ M := fun w hw ↦ le_csSup hbdd ⟨w, hw, rfl⟩
  have hfr_lt : ∀ ζ ∈ frontier U, ∀ᶠ w in 𝓝[U] ζ, u w < M / 2 := fun ζ hζ ↦ by
    have hne : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
    exact eventually_lt_of_limsup_lt ((hfr ζ hζ).trans_lt (half_pos hM_pos))
      ⟨M, eventually_nhdsWithin_of_forall hu_le_M⟩
  let S : Set ℂ := {z ∈ U | u z = M}
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    obtain ⟨w, hwS, hwt⟩ := mem_closure_iff_seq_limit.1 hz
    by_cases hzU : z ∈ U
    · have hwu := (hu.1.continuousAt (hUo.mem_nhds hzU)).tendsto.comp hwt
      rw [show (u ∘ w) = fun _ ↦ M from funext fun n ↦ (hwS n).2] at hwu
      exact ⟨hzU, (tendsto_const_nhds_iff.1 hwu).symm⟩
    · exfalso
      obtain ⟨n, hn⟩ := ((tendsto_nhdsWithin_iff.2
        ⟨hwt, Eventually.of_forall fun n ↦ (hwS n).1⟩).eventually
        (hfr_lt z ⟨closure_mono (Set.sep_subset U _) hz, by rwa [hUo.interior_eq]⟩)).exists
      linarith [(hwS n).2]
  have hS_ne : S.Nonempty := by
    have hseq : ∀ n : ℕ, ∃ w ∈ U, M - 1 / ((n : ℝ) + 1) < u w := fun n ↦ by
      obtain ⟨_, ⟨w, hwU, rfl⟩, hy⟩ := (lt_csSup_iff hbdd ⟨u z₀, z₀, hz₀, rfl⟩).1
        (sub_lt_self M (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨w, hwU, hy⟩
    choose w hwU hwu using hseq
    have hy_tend : Tendsto (fun n ↦ u (w n)) atTop (𝓝 M) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ (hwu n).le) (fun n ↦ hu_le_M (w n) (hwU n))
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨z₁, hz₁_cl, φ, hφ, hφ_tend⟩ :=
      hUb.isCompact_closure.tendsto_subseq (fun n ↦ subset_closure (hwU n))
    by_cases hz₁U : z₁ ∈ U
    · exact ⟨z₁, hz₁U, tendsto_nhds_unique
        ((hu.1.continuousAt (hUo.mem_nhds hz₁U)).tendsto.comp hφ_tend)
        (hy_tend.comp hφ.tendsto_atTop)⟩
    · exfalso
      obtain ⟨n, hn1, hn2⟩ := (((tendsto_nhdsWithin_iff.2
        ⟨hφ_tend, Eventually.of_forall fun n ↦ hwU (φ n)⟩).eventually
        (hfr_lt z₁ ⟨hz₁_cl, by rwa [hUo.interior_eq]⟩)).and
        ((hy_tend.comp hφ.tendsto_atTop).eventually
          (Ioi_mem_nhds (half_lt_self hM_pos)))).exists
      dsimp at hn1 hn2; linarith
  obtain ⟨z₁, hz₁S, hz₁_max⟩ := (Metric.isCompact_of_isClosed_isBounded hS_closed
    (hUb.subset (Set.sep_subset U _))).exists_isMaxOn hS_ne continuous_norm.continuousOn
  obtain ⟨r₀, hr₀, hsub, havg⟩ := hu.2 z₁ hz₁S.1
  set r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_sub : closedBall z₁ r ⊆ U :=
    (closedBall_subset_closedBall (half_lt_self hr₀).le).trans hsub
  let z₂ : ℂ := circleMap z₁ r z₁.arg
  have hz₂_sph : z₂ ∈ sphere z₁ r := circleMap_mem_sphere z₁ hr.le z₁.arg
  have hz₂_norm : ‖z₂‖ = ‖z₁‖ + r := by
    have hz₂_eq : z₂ = ((‖z₁‖ + r : ℝ) : ℂ) * Complex.exp ((z₁.arg : ℂ) * Complex.I) := by
      simp only [z₂, circleMap, Complex.ofReal_add, add_mul, Complex.norm_mul_exp_arg_mul_I]
    rw [hz₂_eq, norm_mul, Complex.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz₂_lt : u z₂ < M := by
    have hz₂U : z₂ ∈ U := hcb_sub (sphere_subset_closedBall hz₂_sph)
    refine lt_of_le_of_ne (hu_le_M z₂ hz₂U) fun heq ↦ ?_
    have hnorm_le : ‖z₂‖ ≤ ‖z₁‖ := hz₁_max ⟨hz₂U, heq⟩
    linarith
  have havg_lt := circleAverage_lt_of_le_of_lt hr
    (hu.1.mono (sphere_subset_closedBall.trans hcb_sub))
    (fun w hw ↦ hu_le_M w (hcb_sub (sphere_subset_closedBall hw))) hz₂_sph hz₂_lt
  linarith [hz₁S.2 ▸ havg r ⟨hr, half_lt_self hr₀⟩]

/-- **Subharmonic Maximum Principle** (with local `Filter.IsBoundedUnder` guard against `ℝ`
`sInf ∅ = 0` totalization): if `u` is continuous planar subharmonic on a bounded open set
`U ⊆ ℂ`, locally bounded above along `𝓝[U] ζ` on `frontier U`, and satisfies
`Filter.limsup u (𝓝[U] ζ) ≤ 0` on `frontier U`, then `u z ≤ 0` for all `z ∈ U`. -/
theorem IsPlanarSubharmonicOn.le_of_limsup_le {u : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hu : IsPlanarSubharmonicOn u U)
    (hbdd : ∀ ζ ∈ frontier U, Filter.IsBoundedUnder (· ≤ ·) (𝓝[U] ζ) u)
    (hfr : ∀ ζ ∈ frontier U, Filter.limsup u (𝓝[U] ζ) ≤ 0) :
    ∀ z ∈ U, u z ≤ 0 := by
  have hcover : ∀ ζ ∈ closure U, ∃ δ > 0, ∃ M : ℝ, ∀ w ∈ ball ζ δ ∩ U, u w ≤ M := fun ζ hζ ↦ by
    by_cases hζU : ζ ∈ U
    · obtain ⟨δ, hδ, _⟩ := Metric.isOpen_iff.1 hUo ζ hζU
      obtain ⟨δ', hδ', hδ'_lt⟩ := Metric.tendsto_nhds_nhds.1
        (hu.1.continuousAt (hUo.mem_nhds hζU)) 1 zero_lt_one
      refine ⟨min δ δ', lt_min hδ hδ', u ζ + 1, fun w hw ↦ ?_⟩
      have hdist := hδ'_lt (mem_ball.2 ((mem_ball.1 hw.1).trans_le (min_le_right δ δ')))
      rw [Real.dist_eq, abs_lt] at hdist; linarith
    · have hζfr : ζ ∈ frontier U := ⟨hζ, by rwa [hUo.interior_eq]⟩
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1
        (eventually_lt_of_limsup_lt ((hfr ζ hζfr).trans_lt zero_lt_one) (hbdd ζ hζfr))
      exact ⟨δ, hδ, 1, fun w hw ↦ (hδ_lt ⟨by simpa [dist_comm] using hw.1, hw.2⟩).le⟩
  choose δ hδ M hM using fun ζ : closure U ↦ hcover ζ.1 ζ.2
  obtain ⟨s, hs⟩ := hUb.isCompact_closure.elim_finite_subcover
    (fun ζ : closure U ↦ ball ζ.1 (δ ζ)) (fun _ ↦ isOpen_ball)
    fun ζ hζ ↦ mem_iUnion.2 ⟨⟨ζ, hζ⟩, mem_ball_self (hδ ⟨ζ, hζ⟩)⟩
  refine hu.le_of_bddAbove_of_limsup_le hUo hUb ⟨∑ ζ ∈ s, max (M ζ) 0, fun y ⟨w, hwU, hy⟩ ↦ ?_⟩ hfr
  subst hy
  obtain ⟨ζ, hζs, hw_ball⟩ := mem_iUnion₂.1 (hs (subset_closure hwU))
  exact (hM ζ w ⟨hw_ball, hwU⟩).trans
    ((le_max_left _ _).trans (Finset.single_le_sum (fun η _ ↦ le_max_right (M η) 0) hζs))

/-- **Subharmonic Maximum Principle** (`EReal` boundary `limsup` form, free of totalized
`ℝ`-`sInf` guards): if `u` is continuous planar subharmonic on a bounded open set `U ⊆ ℂ` and
`Filter.limsup (fun w ↦ (u w : EReal)) (𝓝[U] ζ) ≤ 0` for every `ζ ∈ frontier U`, then
`u z ≤ 0` for all `z ∈ U`. -/
theorem IsPlanarSubharmonicOn.le_of_limsup_coe_le {u : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hu : IsPlanarSubharmonicOn u U)
    (hfr : ∀ ζ ∈ frontier U, Filter.limsup (fun w ↦ (u w : EReal)) (𝓝[U] ζ) ≤ 0) :
    ∀ z ∈ U, u z ≤ 0 := by
  have hlt1 : ∀ ζ ∈ frontier U, ∀ᶠ w in 𝓝[U] ζ, u w < 1 := fun ζ hζ ↦
    (eventually_lt_of_limsup_lt
      ((hfr ζ hζ).trans_lt (by norm_num : (0 : EReal) < ((1 : ℝ) : EReal)))).mono
      fun w hw ↦ by exact_mod_cast hw
  refine hu.le_of_limsup_le hUo hUb (fun ζ hζ ↦ ⟨1, (hlt1 ζ hζ).mono fun _ h ↦ h.le⟩)
    fun ζ hζ ↦ ?_
  by_cases hcb : BddBelow {a : ℝ | ∀ᶠ w in 𝓝[U] ζ, u w ≤ a}
  · rw [Filter.limsup_le_iff hcb ⟨1, (hlt1 ζ hζ).mono fun _ h ↦ h.le⟩]
    intro y hy
    exact (eventually_lt_of_limsup_lt
      ((hfr ζ hζ).trans_lt (by exact_mod_cast hy : (0 : EReal) < (y : EReal)))).mono
      fun w hw ↦ by exact_mod_cast hw
  · rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow hcb]

/-- **Subharmonic Maximum Principle** for functions continuous up to `closure U`. -/
theorem IsPlanarSubharmonicOn.le_of_continuousOn_closure {u : ℂ → ℝ} {U : Set ℂ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hu : IsPlanarSubharmonicOn u U)
    (huc : ContinuousOn u (closure U)) (hfr : ∀ ζ ∈ frontier U, u ζ ≤ 0) :
    ∀ z ∈ U, u z ≤ 0 := by
  refine hu.le_of_bddAbove_of_limsup_le hUo hUb
    ((hUb.isCompact_closure.bddAbove_image huc).mono (image_mono subset_closure))
    fun ζ hζ ↦ ?_
  have hne : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
  exact ((huc ζ hζ.1).mono_left (nhdsWithin_mono ζ subset_closure)).limsup_eq.le.trans (hfr ζ hζ)

end SubharmonicMaxPrinciple

/-! ### 2. Perron Harmonic Measure, Log-Modulus Comparison, and Möbius Invariance -/

section PerronHarmonicMeasure

/-- The Perron family of subharmonic minorants for `(U, E)` evaluated at `z`. -/
def perronHarmonicMeasureFamily (U E : Set ℂ) (z : ℂ) : Set ℝ :=
  {y : ℝ | ∃ u : ℂ → ℝ, IsPlanarSubharmonicOn u U ∧ (∀ w ∈ U, u w ≤ 1) ∧
    (∀ ζ ∈ frontier U,
      Filter.limsup u (𝓝[U] ζ) ≤ Set.indicator E (fun _ ↦ (1 : ℝ)) ζ) ∧ u z = y}

/-- Definitional unfolding of `Complex.perronHarmonicMeasureFamily`. -/
theorem perronHarmonicMeasureFamily_def (U E : Set ℂ) (z : ℂ) :
    perronHarmonicMeasureFamily U E z =
      {y : ℝ | ∃ u : ℂ → ℝ, IsPlanarSubharmonicOn u U ∧ (∀ w ∈ U, u w ≤ 1) ∧
        (∀ ζ ∈ frontier U,
          Filter.limsup u (𝓝[U] ζ) ≤ Set.indicator E (fun _ ↦ (1 : ℝ)) ζ) ∧ u z = y} :=
  (rfl)

/-- Membership characterization for `Complex.perronHarmonicMeasureFamily`. -/
@[simp, grind =]
theorem mem_perronHarmonicMeasureFamily_iff {U E : Set ℂ} {z : ℂ} {y : ℝ} :
    y ∈ perronHarmonicMeasureFamily U E z ↔
      ∃ u : ℂ → ℝ, IsPlanarSubharmonicOn u U ∧ (∀ w ∈ U, u w ≤ 1) ∧
        (∀ ζ ∈ frontier U,
          Filter.limsup u (𝓝[U] ζ) ≤ Set.indicator E (fun _ ↦ (1 : ℝ)) ζ) ∧ u z = y :=
  Iff.rfl

/-- The **Perron harmonic measure** `ω(z, E, U)` of `E : Set ℂ` relative to a bounded open
planar domain `U : Set ℂ` at `z ∈ U`, defined as the supremum of `u z` over continuous planar
subharmonic functions `u ≤ 1` on `U` satisfying `limsup_{w → ζ, w ∈ U} u(w) ≤ 1_E(ζ)` on
`frontier U` (and guarded by `0` outside `U` or when `U` is unbounded). -/
noncomputable def perronHarmonicMeasure (U E : Set ℂ) (z : ℂ) : ℝ :=
  @ite _ (z ∈ U ∧ Bornology.IsBounded U) (Classical.propDecidable _)
    (sSup (perronHarmonicMeasureFamily U E z))
    0

/-- Definitional unfolding of `Complex.perronHarmonicMeasure`. -/
theorem perronHarmonicMeasure_def (U E : Set ℂ) (z : ℂ) :
    perronHarmonicMeasure U E z =
      @ite _ (z ∈ U ∧ Bornology.IsBounded U) (Classical.propDecidable _)
        (sSup {y : ℝ | ∃ u : ℂ → ℝ, IsPlanarSubharmonicOn u U ∧ (∀ w ∈ U, u w ≤ 1) ∧
          (∀ ζ ∈ frontier U,
            Filter.limsup u (𝓝[U] ζ) ≤ Set.indicator E (fun _ ↦ (1 : ℝ)) ζ) ∧ u z = y})
        0 :=
  (rfl)

/-- Evaluation of `Complex.perronHarmonicMeasure` at an interior point of a bounded domain `U`. -/
theorem perronHarmonicMeasure_eq_sSup {U E : Set ℂ} {z : ℂ}
    (hz : z ∈ U) (hUb : Bornology.IsBounded U) :
    perronHarmonicMeasure U E z = sSup (perronHarmonicMeasureFamily U E z) := by
  rw [perronHarmonicMeasure_def, ite_eq_left ⟨hz, hUb⟩, perronHarmonicMeasureFamily_def]

/-- Outside `U`, `Complex.perronHarmonicMeasure U E z` vanishes by definition. -/
theorem perronHarmonicMeasure_eq_zero_of_notMem {U E : Set ℂ} {z : ℂ} (hz : z ∉ U) :
    perronHarmonicMeasure U E z = 0 := by
  rw [perronHarmonicMeasure_def, ite_eq_right (fun h ↦ hz h.1)]

/-- On unbounded sets `U`, `Complex.perronHarmonicMeasure U E z` vanishes by definition. -/
theorem perronHarmonicMeasure_eq_zero_of_not_isBounded {U E : Set ℂ}
    (hUb : ¬ Bornology.IsBounded U) (z : ℂ) :
    perronHarmonicMeasure U E z = 0 := by
  rw [perronHarmonicMeasure_def, ite_eq_right (fun h ↦ hUb h.2)]

/-- Upper bound for `Complex.perronHarmonicMeasureFamily`. -/
theorem bddAbove_perronHarmonicMeasureFamily {U E : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    BddAbove (perronHarmonicMeasureFamily U E z) :=
  ⟨1, by rintro y ⟨u, _, hu1, _, rfl⟩; exact hu1 z hz⟩

/-- Zero belongs to `Complex.perronHarmonicMeasureFamily` whenever `U` is open. -/
theorem zero_mem_perronHarmonicMeasureFamily {U E : Set ℂ} (hUo : IsOpen U) (z : ℂ) :
    (0 : ℝ) ∈ perronHarmonicMeasureFamily U E z := by
  refine ⟨fun _ ↦ 0, isPlanarSubharmonicOn_const hUo 0, fun _ _ ↦ zero_le_one,
    fun ζ hζ ↦ ?_, rfl⟩
  have hne : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
  rw [Filter.limsup_const]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ζ

/-- `Complex.perronHarmonicMeasure` is everywhere nonnegative. -/
theorem perronHarmonicMeasure_nonneg (U E : Set ℂ) (z : ℂ) :
    0 ≤ perronHarmonicMeasure U E z := by
  classical
  rw [perronHarmonicMeasure_def]
  split_ifs with h
  · by_cases hUo : IsOpen U
    · exact le_csSup (bddAbove_perronHarmonicMeasureFamily h.1)
        (zero_mem_perronHarmonicMeasureFamily hUo z)
    · have hempty : perronHarmonicMeasureFamily U E z = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro y ⟨u, hu, -⟩
        exact hUo hu.isOpen
      change 0 ≤ sSup (perronHarmonicMeasureFamily U E z)
      rw [hempty, Real.sSup_empty]
  · exact le_rfl

/-- `Complex.perronHarmonicMeasure` is everywhere at most `1`. -/
theorem perronHarmonicMeasure_le_one (U E : Set ℂ) (z : ℂ) :
    perronHarmonicMeasure U E z ≤ 1 := by
  classical
  rw [perronHarmonicMeasure_def]
  split_ifs with h
  · change sSup (perronHarmonicMeasureFamily U E z) ≤ 1
    by_cases hne : (perronHarmonicMeasureFamily U E z).Nonempty
    · refine csSup_le hne ?_
      rintro y ⟨u, _, hu1, _, hy⟩
      subst hy
      exact hu1 z h.1
    · rw [not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact zero_le_one
  · exact zero_le_one

/-- Monotonicity of `Complex.perronHarmonicMeasure` in the boundary target set `E`. -/
theorem perronHarmonicMeasure_mono_set (U : Set ℂ) {E₁ E₂ : Set ℂ} (hE : E₁ ⊆ E₂) (z : ℂ) :
    perronHarmonicMeasure U E₁ z ≤ perronHarmonicMeasure U E₂ z := by
  classical
  rw [perronHarmonicMeasure_def, perronHarmonicMeasure_def]
  split_ifs with h
  · change sSup (perronHarmonicMeasureFamily U E₁ z) ≤
      sSup (perronHarmonicMeasureFamily U E₂ z)
    by_cases hne : (perronHarmonicMeasureFamily U E₁ z).Nonempty
    · refine csSup_le_csSup (bddAbove_perronHarmonicMeasureFamily h.1) hne ?_
      rintro y ⟨u, hu, hu1, hfr, hy⟩
      subst hy
      exact ⟨u, hu, hu1, fun ζ hζ ↦ (hfr ζ hζ).trans
        (Set.indicator_le_indicator_of_subset hE (fun _ ↦ zero_le_one) ζ), rfl⟩
    · rw [not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      have h2 := perronHarmonicMeasure_nonneg U E₂ z
      rwa [perronHarmonicMeasure_def, ite_eq_left h] at h2
  · exact le_rfl

/-- Any admissible subharmonic minorant `u` on a bounded open set `U` is bounded above by
`Complex.perronHarmonicMeasure U E z`. -/
theorem le_perronHarmonicMeasure_of_isPlanarSubharmonicOn {U E : Set ℂ}
    (hUb : Bornology.IsBounded U) {u : ℂ → ℝ} (hu : IsPlanarSubharmonicOn u U)
    (hu1 : ∀ w ∈ U, u w ≤ 1)
    (hfr : ∀ ζ ∈ frontier U,
      Filter.limsup u (𝓝[U] ζ) ≤ Set.indicator E (fun _ ↦ (1 : ℝ)) ζ)
    {z : ℂ} (hz : z ∈ U) :
    u z ≤ perronHarmonicMeasure U E z := by
  rw [perronHarmonicMeasure_def, ite_eq_left ⟨hz, hUb⟩]
  exact le_csSup (bddAbove_perronHarmonicMeasureFamily hz) ⟨u, hu, hu1, hfr, rfl⟩

/-- Any admissible harmonic minorant `u` on a bounded open set `U` is bounded above by
`Complex.perronHarmonicMeasure U E z`. -/
theorem le_perronHarmonicMeasure_of_harmonicOnNhd {U E : Set ℂ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u U) (hu1 : ∀ w ∈ U, u w ≤ 1)
    (hfr : ∀ ζ ∈ frontier U,
      Filter.limsup u (𝓝[U] ζ) ≤ Set.indicator E (fun _ ↦ (1 : ℝ)) ζ)
    {z : ℂ} (hz : z ∈ U) :
    u z ≤ perronHarmonicMeasure U E z :=
  le_perronHarmonicMeasure_of_isPlanarSubharmonicOn hUb (hu.isPlanarSubharmonicOn hUo) hu1 hfr hz

/-- Frontier containment for slit unit discs `Metric.ball 0 1 \ Γ` when `Γ` is closed. -/
theorem frontier_ball_sdiff_subset {Γ : Set ℂ} (hΓ_closed : IsClosed Γ) :
    frontier (Metric.ball (0 : ℂ) 1 \ Γ) ⊆ Γ ∪ Metric.sphere (0 : ℂ) 1 := by
  intro ζ hζ
  have hζ_norm : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1
    (closure_ball (0 : ℂ) one_ne_zero ▸ closure_mono Set.sdiff_subset hζ.1)
  by_cases hζΓ : ζ ∈ Γ
  · exact Or.inl hζΓ
  · refine Or.inr (mem_sphere_zero_iff_norm.2 (le_antisymm hζ_norm ?_))
    by_contra! hlt
    apply hζ.2; rw [(isOpen_ball.sdiff hΓ_closed).interior_eq]
    exact ⟨mem_ball_zero_iff.2 hlt, hζΓ⟩

/-- Monotonicity of Perron harmonic measure under enlarging a compact obstacle `Γ₁ ⊆ Γ₂` inside the
unit disc: `ω(z, Γ₁, 𝔻 \ Γ₁) ≤ ω(z, Γ₂, 𝔻 \ Γ₂)` for `z ∈ 𝔻 \ Γ₂`. -/
theorem perronHarmonicMeasure_ball_sdiff_mono {Γ₁ Γ₂ : Set ℂ}
    (hΓ₂_sub : Γ₂ ⊆ Metric.ball (0 : ℂ) 1) (hΓ₁_closed : IsClosed Γ₁)
    (hΓ₂_compact : IsCompact Γ₂) (hsub : Γ₁ ⊆ Γ₂)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ Γ₂) :
    perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ₁) Γ₁ z ≤
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ₂) Γ₂ z := by
  let U₁ : Set ℂ := Metric.ball (0 : ℂ) 1 \ Γ₁
  let U₂ : Set ℂ := Metric.ball (0 : ℂ) 1 \ Γ₂
  have hU₁o : IsOpen U₁ := isOpen_ball.sdiff hΓ₁_closed
  have hU₂o : IsOpen U₂ := isOpen_ball.sdiff hΓ₂_compact.isClosed
  have hU₂₁ : U₂ ⊆ U₁ := fun _ hw ↦ ⟨hw.1, fun h1 ↦ hw.2 (hsub h1)⟩
  have hU₁b : Bornology.IsBounded U₁ := isBounded_ball.subset Set.sdiff_subset
  have hU₂b : Bornology.IsBounded U₂ := isBounded_ball.subset Set.sdiff_subset
  have hz₁ : z ∈ U₁ := hU₂₁ hz
  rw [perronHarmonicMeasure_eq_sSup hz₁ hU₁b, perronHarmonicMeasure_eq_sSup hz hU₂b]
  refine csSup_le ⟨0, zero_mem_perronHarmonicMeasureFamily hU₁o z⟩ ?_
  rintro y ⟨u, hu, hu1, hfr, rfl⟩
  refine le_csSup (bddAbove_perronHarmonicMeasureFamily hz)
    ⟨u, hu.mono hU₂o hU₂₁, fun w hw ↦ hu1 w (hU₂₁ hw), fun ζ hζ ↦ ?_, rfl⟩
  rcases frontier_ball_sdiff_subset hΓ₂_compact.isClosed hζ with hζΓ₂ | hζS
  · rw [Set.indicator_of_mem hζΓ₂]
    by_cases hcb : BddBelow {a : ℝ | ∀ᶠ w in 𝓝[U₂] ζ, u w ≤ a}
    · exact csInf_le hcb (eventually_nhdsWithin_of_forall fun w hw ↦ hu1 w (hU₂₁ hw))
    · rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow hcb]; exact zero_le_one
  · have hζ_not_Γ₂ : ζ ∉ Γ₂ := fun hmem ↦ by
      have h1 := mem_ball_zero_iff.1 (hΓ₂_sub hmem)
      have h2 := mem_sphere_zero_iff_norm.1 hζS
      linarith
    have hζ_not_Γ₁ : ζ ∉ Γ₁ := fun hmem ↦ hζ_not_Γ₂ (hsub hmem)
    rw [Set.indicator_of_notMem hζ_not_Γ₂]
    have hnhds_eq : 𝓝[U₂] ζ = 𝓝[U₁] ζ := by
      refine nhdsWithin_eq_iff_eventuallyEqSet.2 ?_
      filter_upwards [hΓ₂_compact.isClosed.isOpen_compl.mem_nhds hζ_not_Γ₂] with w hw
      simp only [Set.mem_sdiff, U₂, U₁]
      exact ⟨fun ⟨hball, _⟩ ↦ ⟨hball, fun h1 ↦ hw (hsub h1)⟩, fun ⟨hball, _⟩ ↦ ⟨hball, hw⟩⟩
    have hζ_fr₁ : ζ ∈ frontier U₁ := by
      refine ⟨closure_mono hU₂₁ hζ.1, ?_⟩
      rw [hU₁o.interior_eq]
      exact fun hw ↦ by
        have := mem_ball_zero_iff.1 hw.1
        have := mem_sphere_zero_iff_norm.1 hζS
        linarith
    have hle := hfr ζ hζ_fr₁
    rwa [Set.indicator_of_notMem hζ_not_Γ₁, ← hnhds_eq] at hle

/-- **Log-Modulus Subharmonic Comparison Principle**: if `b` is holomorphic and bounded in norm by
`1` on a bounded open set `U ⊆ ℂ` and satisfies `limsup_{w → ζ, w ∈ U} ‖b w‖ ≤ C₁` (`0 < C₁ < 1`)
on `E ∩ frontier U`, then `Real.log ‖b z‖ ≤ Real.log C₁ * perronHarmonicMeasure U E z` at every
`z ∈ U` with `b z ≠ 0`. -/
theorem log_norm_le_mul_perronHarmonicMeasure {U E : Set ℂ} {b : ℂ → ℂ} {C₁ : ℝ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hb : DifferentiableOn ℂ b U) (hb1 : ∀ w ∈ U, ‖b w‖ ≤ 1)
    (hC₁ : C₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hfr : ∀ ζ ∈ E ∩ frontier U, Filter.limsup (fun w ↦ ‖b w‖) (𝓝[U] ζ) ≤ C₁)
    {z : ℂ} (hz : z ∈ U) (hbz : b z ≠ 0) :
    Real.log ‖b z‖ ≤ Real.log C₁ * perronHarmonicMeasure U E z := by
  have hlog_neg : Real.log C₁ < 0 := Real.log_neg hC₁.1 hC₁.2
  have hc_pos : 0 < -Real.log C₁ := neg_pos.2 hlog_neg
  rw [← neg_le_neg_iff, ← neg_mul, ← le_div_iff₀' hc_pos,
    perronHarmonicMeasure_def, ite_eq_left ⟨hz, hUb⟩]
  refine csSup_le ⟨0, zero_mem_perronHarmonicMeasureFamily hUo z⟩ ?_
  rintro y ⟨u, hu, hu1, hu_fr, rfl⟩
  suffices hsub : Real.log ‖b z‖ - Real.log C₁ * u z ≤ 0 by rw [le_div_iff₀' hc_pos]; linarith
  let V : Set ℂ := {w ∈ U | b w ≠ 0}
  have hVo : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro w hw
    obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.isOpen_iff.1 hUo w hw.1
    obtain ⟨δ₂, hδ₂, hδ₂_ne⟩ := Metric.tendsto_nhds_nhds.1
      (hb.continuousOn.continuousAt (hUo.mem_nhds hw.1)) ‖b w‖ (norm_pos_iff.2 hw.2)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w' hw' ↦
      ⟨hδ₁U (mem_ball.2 ((mem_ball.1 hw').trans_le (min_le_left _ _))), fun hbw' ↦ ?_⟩⟩
    have hd := hδ₂_ne (mem_ball.2 ((mem_ball.1 hw').trans_le (min_le_right _ _)))
    rw [hbw', dist_zero_left] at hd; exact hd.false
  let v : ℂ → ℝ := fun w ↦ Real.log ‖b w‖ - Real.log C₁ * u w
  have hv_sub : IsPlanarSubharmonicOn v V := by
    have hh_log : InnerProductSpace.HarmonicOnNhd (fun w ↦ Real.log ‖b w‖) V := fun w hw ↦
      ((hb.mono (Set.sep_subset U _)).analyticAt (hVo.mem_nhds hw)).harmonicAt_log_norm hw.2
    rw [show v = (fun w ↦ Real.log ‖b w‖) + (-Real.log C₁) • u by
      ext w; simp [v, sub_eq_add_neg, mul_comm]]
    exact (hh_log.isPlanarSubharmonicOn hVo).add
      ((hu.mono hVo (Set.sep_subset U _)).smul_of_nonneg hc_pos.le)
  have hv_bdd : BddAbove (v '' V) := ⟨-Real.log C₁, by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := Real.log_nonpos (norm_nonneg _) (hb1 w hw.1)
    have h2 : -Real.log C₁ * u w ≤ -Real.log C₁ := by
      simpa using mul_le_mul_of_nonneg_left (hu1 w hw.1) hc_pos.le
    simp only [v]; linarith⟩
  have hv_fr : ∀ ζ ∈ frontier V, Filter.limsup v (𝓝[V] ζ) ≤ 0 := by
    intro ζ hζ
    have hneV : (𝓝[V] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
    by_cases hcb : BddBelow {a : ℝ | ∀ᶠ w in 𝓝[V] ζ, v w ≤ a}
    · obtain ⟨M, hM⟩ := hv_bdd
      rw [Filter.limsup_le_iff hcb ⟨M, eventually_nhdsWithin_of_forall fun w hw ↦ hM ⟨w, hw, rfl⟩⟩]
      intro ε hε
      by_cases hζU : ζ ∈ U
      · have hbζ : b ζ = 0 := by
          by_contra hne; apply hζ.2; rw [hVo.interior_eq]; exact ⟨hζU, hne⟩
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.1
          (hb.continuousOn.continuousAt (hUo.mem_nhds hζU))
          (Real.exp (ε + Real.log C₁)) (Real.exp_pos _)
        refine Metric.nhdsWithin_basis_ball.eventually_iff.2 ⟨δ, hδ, fun w hw ↦ ?_⟩
        have hlog_lt := Real.log_exp (ε + Real.log C₁) ▸ Real.log_lt_log
          (norm_pos_iff.2 hw.2.2) (by simpa [hbζ] using hδ_lt hw.1 : ‖b w‖ < _)
        have hu_le : -Real.log C₁ * u w ≤ -Real.log C₁ := by
          simpa using mul_le_mul_of_nonneg_left (hu1 w hw.2.1) hc_pos.le
        simp only [v]; linarith
      · have hζ_clU : ζ ∈ closure U := closure_mono (Set.sep_subset U _) hζ.1
        have hζfrU : ζ ∈ frontier U := ⟨hζ_clU, by rwa [hUo.interior_eq]⟩
        have hneU : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ_clU
        have hbu_u : (𝓝[U] ζ).IsBoundedUnder (· ≤ ·) u :=
          ⟨1, eventually_nhdsWithin_of_forall hu1⟩
        by_cases hζE : ζ ∈ E
        · obtain ⟨η, hη, hη_lt⟩ := Metric.tendsto_nhds_nhds.1
            (Real.continuousAt_log hC₁.1.ne') (ε / 2) (half_pos hε)
          have hlog_C' : Real.log (C₁ + η / 2) < Real.log C₁ + ε / 2 := by
            have hld := hη_lt (show dist (C₁ + η / 2) C₁ < η by
              rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]
              exact half_lt_self hη)
            rw [Real.dist_eq, abs_lt] at hld; linarith
          have hb_ev := eventually_lt_of_limsup_lt
            ((hfr ζ ⟨hζE, hζfrU⟩).trans_lt (lt_add_of_pos_right C₁ (half_pos hη)))
            (⟨1, eventually_nhdsWithin_of_forall hb1⟩ :
              (𝓝[U] ζ).IsBoundedUnder (· ≤ ·) fun w ↦ ‖b w‖)
          have hu_ev := eventually_lt_of_limsup_lt
            ((by have h := hu_fr ζ hζfrU; rwa [Set.indicator_of_mem hζE] at h :
              Filter.limsup u (𝓝[U] ζ) ≤ 1).trans_lt
              (lt_add_of_pos_right 1 (div_pos hε (mul_pos two_pos hc_pos)))) hbu_u
          refine (Filter.Eventually.and self_mem_nhdsWithin
            (nhdsWithin_mono ζ (Set.sep_subset U _) (hb_ev.and hu_ev))).mono
            fun w ⟨hwV, hbw, huw⟩ ↦ ?_
          have hlog_w := (Real.log_lt_log (norm_pos_iff.2 hwV.2) hbw).trans hlog_C'
          have hmul_w : -Real.log C₁ * u w < -Real.log C₁ + ε / 2 := by
            have h := mul_lt_mul_of_pos_left huw hc_pos
            rwa [show -Real.log C₁ * (1 + ε / (2 * -Real.log C₁)) = -Real.log C₁ + ε / 2 by
              field_simp [hlog_neg.ne]; ring] at h
          simp only [v]; linarith
        · have hu_ev := eventually_lt_of_limsup_lt
            ((by have h := hu_fr ζ hζfrU; rwa [Set.indicator_of_notMem hζE] at h :
              Filter.limsup u (𝓝[U] ζ) ≤ 0).trans_lt (div_pos hε hc_pos)) hbu_u
          refine (Filter.Eventually.and self_mem_nhdsWithin
            (nhdsWithin_mono ζ (Set.sep_subset U _) hu_ev)).mono fun w ⟨hwV, huw⟩ ↦ ?_
          have hlog_w := Real.log_nonpos (norm_nonneg _) (hb1 w hwV.1)
          have hmul_w : -Real.log C₁ * u w < ε := by
            simpa [mul_div_cancel₀ _ hc_pos.ne'] using mul_lt_mul_of_pos_left huw hc_pos
          simp only [v]; linarith
    · rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow hcb]
  exact hv_sub.le_of_bddAbove_of_limsup_le hVo (hUb.subset (Set.sep_subset U _)) hv_bdd hv_fr
    z ⟨hz, hbz⟩

/-- **Modulus Subharmonic Comparison Principle**: under the hypotheses of
`Complex.log_norm_le_mul_perronHarmonicMeasure`, `‖b z‖ ≤ C₁ ^ perronHarmonicMeasure U E z`
for all `z ∈ U` (including at zeros of `b`). -/
theorem norm_le_rpow_perronHarmonicMeasure {U E : Set ℂ} {b : ℂ → ℂ} {C₁ : ℝ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hb : DifferentiableOn ℂ b U) (hb1 : ∀ w ∈ U, ‖b w‖ ≤ 1)
    (hC₁ : C₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hfr : ∀ ζ ∈ E ∩ frontier U, Filter.limsup (fun w ↦ ‖b w‖) (𝓝[U] ζ) ≤ C₁)
    {z : ℂ} (hz : z ∈ U) :
    ‖b z‖ ≤ C₁ ^ perronHarmonicMeasure U E z := by
  by_cases hbz : b z = 0
  · rw [hbz, norm_zero]; exact Real.rpow_nonneg hC₁.1.le _
  · rw [← Real.exp_log (norm_pos_iff.2 hbz), Real.rpow_def_of_pos hC₁.1]
    exact Real.exp_le_exp.2 (log_norm_le_mul_perronHarmonicMeasure hUo hUb hb hb1 hC₁ hfr hz hbz)

/-- **Log-Modulus Subharmonic Comparison on Slit Unit Discs**: if `Γ ⊆ ball 0 1` is closed,
`b` is holomorphic on `ball 0 1` with `‖b‖ ≤ 1` on `ball 0 1` and `‖b‖ ≤ C₁` (`0 < C₁ < 1`)
on `Γ`, then `Real.log ‖b z‖ ≤ Real.log C₁ * perronHarmonicMeasure (ball 0 1 \ Γ) Γ z` for
every `z ∈ ball 0 1 \ Γ` with `b z ≠ 0`. -/
theorem log_norm_le_mul_perronHarmonicMeasure_ball_sdiff {Γ : Set ℂ}
    (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1) (hΓ_closed : IsClosed Γ)
    {b : ℂ → ℂ} {C₁ : ℝ} (hb : DifferentiableOn ℂ b (Metric.ball (0 : ℂ) 1))
    (hb1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖b w‖ ≤ 1) (hC₁ : C₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hbΓ : ∀ w ∈ Γ, ‖b w‖ ≤ C₁) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ Γ)
    (hbz : b z ≠ 0) :
    Real.log ‖b z‖ ≤
      Real.log C₁ * perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ z := by
  refine log_norm_le_mul_perronHarmonicMeasure (isOpen_ball.sdiff hΓ_closed)
    (isBounded_ball.subset Set.sdiff_subset) (hb.mono Set.sdiff_subset) (fun w hw ↦ hb1 w hw.1)
    hC₁ (fun ζ hζ ↦ ?_) hz hbz
  have hne : (𝓝[Metric.ball (0 : ℂ) 1 \ Γ] ζ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hζ.2.1
  exact ((hb.continuousOn.continuousAt (isOpen_ball.mem_nhds (hΓ_sub hζ.1))).norm.tendsto.mono_left
    nhdsWithin_le_nhds).limsup_eq.le.trans (hbΓ ζ hζ.1)

/-- **Modulus Subharmonic Comparison on Slit Unit Discs**: if `Γ ⊆ ball 0 1` is closed, `b` is
holomorphic on `ball 0 1` with `‖b‖ ≤ 1` on `ball 0 1` and `‖b‖ ≤ C₁` (`0 < C₁ < 1`) on `Γ`,
then `‖b z‖ ≤ C₁ ^ perronHarmonicMeasure (ball 0 1 \ Γ) Γ z` for all `z ∈ ball 0 1 \ Γ`. -/
theorem norm_le_rpow_perronHarmonicMeasure_ball_sdiff {Γ : Set ℂ}
    (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1) (hΓ_closed : IsClosed Γ)
    {b : ℂ → ℂ} {C₁ : ℝ} (hb : DifferentiableOn ℂ b (Metric.ball (0 : ℂ) 1))
    (hb1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖b w‖ ≤ 1) (hC₁ : C₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hbΓ : ∀ w ∈ Γ, ‖b w‖ ≤ C₁) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ Γ) :
    ‖b z‖ ≤ C₁ ^ perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ z := by
  by_cases hbz : b z = 0
  · rw [hbz, norm_zero]; exact Real.rpow_nonneg hC₁.1.le _
  · rw [← Real.exp_log (norm_pos_iff.2 hbz), Real.rpow_def_of_pos hC₁.1]
    exact Real.exp_le_exp.2
      (log_norm_le_mul_perronHarmonicMeasure_ball_sdiff hΓ_sub hΓ_closed hb hb1 hC₁ hbΓ hz hbz)

/-- The involutive unit-disc Möbius automorphism `τ_z(w) = (z - w) / (1 - conj z * w)`
exchanging `z` and `0`. -/
noncomputable def unitDiscInvMoebius (z w : ℂ) : ℂ :=
  (z - w) / (1 - starRingEnd ℂ z * w)

/-- Definitional formula for `Complex.unitDiscInvMoebius`. -/
theorem unitDiscInvMoebius_def (z w : ℂ) :
    unitDiscInvMoebius z w = (z - w) / (1 - starRingEnd ℂ z * w) :=
  (rfl)

/-- Evaluation lemma for `Complex.unitDiscInvMoebius`. -/
@[simp, grind =]
theorem unitDiscInvMoebius_apply (z w : ℂ) :
    unitDiscInvMoebius z w = (z - w) / (1 - starRingEnd ℂ z * w) :=
  (rfl)

/-- Evaluation of `Complex.unitDiscInvMoebius` at the basepoint itself is `0`. -/
theorem unitDiscInvMoebius_self (z : ℂ) : unitDiscInvMoebius z z = 0 := by
  simp [unitDiscInvMoebius]

/-- Evaluation of `Complex.unitDiscInvMoebius` at `0` recovers `z`. -/
theorem unitDiscInvMoebius_zero (z : ℂ) : unitDiscInvMoebius z 0 = z := by
  simp [unitDiscInvMoebius]

/-- Norm of `Complex.unitDiscInvMoebius z w` equals `TauCeti.pseudoHyperbolicExpr w z`. -/
theorem norm_unitDiscInvMoebius_eq_pseudoHyperbolicExpr (z w : ℂ) :
    ‖unitDiscInvMoebius z w‖ = TauCeti.pseudoHyperbolicExpr w z := by
  rw [unitDiscInvMoebius_apply, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div, norm_sub_rev]

private noncomputable def unitDiscInvMoebiusRadius (z : ℂ) : ℝ :=
  if z = 0 then 2 else (1 + ‖z‖⁻¹) / 2

private lemma one_lt_unitDiscInvMoebiusRadius {z : ℂ} (hz : ‖z‖ < 1) :
    1 < unitDiscInvMoebiusRadius z := by
  rw [unitDiscInvMoebiusRadius]; split_ifs with hz0
  · norm_num
  · linarith [(one_lt_inv₀ (norm_pos_iff.2 hz0)).2 hz]

private lemma norm_mul_unitDiscInvMoebiusRadius_le_one {z : ℂ} (hz : ‖z‖ < 1) :
    ‖z‖ * unitDiscInvMoebiusRadius z ≤ 1 := by
  rw [unitDiscInvMoebiusRadius]; split_ifs with hz0
  · simp [hz0]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    calc ‖z‖ * ((1 + ‖z‖⁻¹) / 2) = (‖z‖ + 1) / 2 := by field_simp [hz_pos.ne']
      _ ≤ 1 := by linarith

private lemma one_sub_conj_mul_ne_zero_of_lt_radius {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : ‖w‖ < unitDiscInvMoebiusRadius z) :
    1 - starRingEnd ℂ z * w ≠ 0 := by
  rw [unitDiscInvMoebiusRadius] at hw; split_ifs at hw with hz0
  · subst hz0; simp
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hmul : ‖starRingEnd ℂ z * w‖ < 1 := by
      rw [norm_mul, norm_conj]
      calc ‖z‖ * ‖w‖ < ‖z‖ * ((1 + ‖z‖⁻¹) / 2) := mul_lt_mul_of_pos_left hw hz_pos
        _ = (‖z‖ + 1) / 2 := by field_simp [hz_pos.ne']
        _ < 1 := by linarith
    exact sub_ne_zero.2 fun heq ↦ by
      have h1 : ‖starRingEnd ℂ z * w‖ = 1 := by rw [← heq, norm_one]
      linarith

/-- Involutivity of `Complex.unitDiscInvMoebius z` wherever its denominator is nonzero. -/
theorem unitDiscInvMoebius_involutive {z w : ℂ} (hz : ‖z‖ < 1)
    (hden : 1 - starRingEnd ℂ z * w ≠ 0) :
    unitDiscInvMoebius z (unitDiscInvMoebius z w) = w := by
  have hzz := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le hz
  have hzz' : 1 - z * starRingEnd ℂ z ≠ 0 := by simpa [mul_comm] using hzz
  have hden' : 1 - w * starRingEnd ℂ z ≠ 0 := by simpa [mul_comm] using hden
  have hden2 : 1 - starRingEnd ℂ z * ((z - w) / (1 - starRingEnd ℂ z * w)) =
      (1 - starRingEnd ℂ z * z) / (1 - starRingEnd ℂ z * w) := by field_simp [hden]; ring
  simp only [unitDiscInvMoebius_apply]; rw [hden2]
  have hden2_ne : (1 - starRingEnd ℂ z * z) / (1 - starRingEnd ℂ z * w) ≠ 0 :=
    div_ne_zero hzz hden
  field_simp [hden, hden', hden2_ne, hzz, hzz']; ring

/-- Involutivity of `Complex.unitDiscInvMoebius z` on `Metric.closedBall 0 1`. -/
theorem unitDiscInvMoebius_involutive_closedBall {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    unitDiscInvMoebius z (unitDiscInvMoebius z w) = w :=
  unitDiscInvMoebius_involutive hz
    (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.1 hw) hz)

/-- Complex differentiability of `Complex.unitDiscInvMoebius z` on `Metric.ball 0 R`
whenever `‖z‖ * R ≤ 1`. -/
theorem differentiableOn_unitDiscInvMoebius {z : ℂ} {R : ℝ} (hR : ‖z‖ * R ≤ 1) :
    DifferentiableOn ℂ (unitDiscInvMoebius z) (Metric.ball (0 : ℂ) R) := by
  intro w hw
  refine ((differentiableWithinAt_const z).sub differentiableWithinAt_id).div
    ((differentiableWithinAt_const 1).sub
      ((differentiableWithinAt_const (starRingEnd ℂ z)).mul differentiableWithinAt_id))
    (sub_ne_zero.2 fun heq ↦ ?_)
  have h1 : ‖starRingEnd ℂ z * w‖ = 1 := by rw [← heq, norm_one]
  rw [norm_mul, norm_conj] at h1
  rcases eq_or_ne ‖z‖ 0 with hz0 | hz0
  · rw [hz0, zero_mul] at h1; linarith
  · have hlt : ‖z‖ * ‖w‖ < ‖z‖ * R :=
      mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) (lt_of_le_of_ne (norm_nonneg z) hz0.symm)
    linarith

/-- Continuity of `Complex.unitDiscInvMoebius z` throughout `Metric.closedBall 0 1`. -/
theorem continuousAt_unitDiscInvMoebius_closedBall {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    ContinuousAt (unitDiscInvMoebius z) w :=
  (differentiableOn_unitDiscInvMoebius
    (norm_mul_unitDiscInvMoebiusRadius_le_one hz)).continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hw).trans_lt (one_lt_unitDiscInvMoebiusRadius hz))))

/-- `Complex.unitDiscInvMoebius z` preserves `‖w‖ < 1` among `‖w‖ ≤ 1`. -/
theorem norm_unitDiscInvMoebius_lt_one_iff {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖unitDiscInvMoebius z w‖ < 1 ↔ ‖w‖ < 1 := by
  have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw hz
  rw [unitDiscInvMoebius_apply, norm_div, div_lt_one (norm_pos_iff.2 hden),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_rev z w]
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w z
  have hz_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  refine ⟨fun hlt ↦ ?_, fun hw1 ↦ ?_⟩
  · by_contra! hw1
    rw [le_antisymm hw hw1, one_pow, sub_self, zero_mul, sub_eq_zero] at hid; linarith
  · have hprod := mul_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1) hz_pos; linarith

/-- `Complex.unitDiscInvMoebius z` maps `Metric.closedBall 0 1` into itself. -/
theorem norm_unitDiscInvMoebius_le_one_of_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖unitDiscInvMoebius z w‖ ≤ 1 := by
  rcases eq_or_lt_of_le hw with hw1 | hw1
  · have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw hz
    rw [unitDiscInvMoebius_apply, norm_div, div_le_one (norm_pos_iff.2 hden),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_rev z w]
    have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w z
    rw [hw1, one_pow, sub_self, zero_mul, sub_eq_zero] at hid; linarith
  · exact ((norm_unitDiscInvMoebius_lt_one_iff hz hw).2 hw1).le

/-- `Complex.unitDiscInvMoebius z` is a bijection on `Metric.ball 0 1` when `‖z‖ < 1`. -/
theorem bijOn_unitDiscInvMoebius_ball {z : ℂ} (hz : ‖z‖ < 1) :
    Set.BijOn (unitDiscInvMoebius z) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  refine ⟨fun w hw ↦ mem_ball_zero_iff.2
      ((norm_unitDiscInvMoebius_lt_one_iff hz (mem_ball_zero_iff.1 hw).le).2
        (mem_ball_zero_iff.1 hw)),
    fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun w hw ↦ ⟨unitDiscInvMoebius z w, mem_ball_zero_iff.2
        ((norm_unitDiscInvMoebius_lt_one_iff hz (mem_ball_zero_iff.1 hw).le).2
          (mem_ball_zero_iff.1 hw)),
      unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall hw)⟩⟩
  rw [← unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall hw₁),
    ← unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall hw₂), heq]

/-- `Complex.unitDiscInvMoebius z` is continuous on `Metric.closedBall 0 1` for `‖z‖ < 1`. -/
theorem continuousOn_unitDiscInvMoebius_closedBall {z : ℂ} (hz : ‖z‖ < 1) :
    ContinuousOn (unitDiscInvMoebius z) (Metric.closedBall (0 : ℂ) 1) :=
  fun _ hw ↦ (continuousAt_unitDiscInvMoebius_closedBall hz hw).continuousWithinAt

/-- Pullback of a continuous planar subharmonic function along `Complex.unitDiscInvMoebius z`
between open subsets of the unit disc is continuous planar subharmonic. -/
theorem IsPlanarSubharmonicOn.comp_unitDiscInvMoebius {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {U : Set ℂ} (hUo : IsOpen U) (hU : U ⊆ Metric.ball (0 : ℂ) 1) {u : ℂ → ℝ}
    (hu : IsPlanarSubharmonicOn u (unitDiscInvMoebius z '' U)) :
    IsPlanarSubharmonicOn (u ∘ unitDiscInvMoebius z) U := by
  rw [mem_ball_zero_iff] at hz
  set R := unitDiscInvMoebiusRadius z
  have h1R : 1 < R := one_lt_unitDiscInvMoebiusRadius hz
  have hτ_diff := differentiableOn_unitDiscInvMoebius (norm_mul_unitDiscInvMoebiusRadius_le_one hz)
  have hτ_cont := hτ_diff.continuousOn
  have hcont_comp : ContinuousOn (u ∘ unitDiscInvMoebius z) U :=
    hu.1.comp (hτ_cont.mono (hU.trans (ball_subset_ball h1R.le))) (mapsTo_image _ U)
  refine ⟨hcont_comp, fun w₀ hw₀ ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hUo w₀ hw₀
  refine ⟨r₁ / 2, half_pos hr₁, (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁U,
    fun r hr ↦ ?_⟩
  have hcbU : closedBall w₀ r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans
    ((closedBall_subset_ball (half_lt_self hr₁)).trans hr₁U)
  have hcb_ball1 : closedBall w₀ r ⊆ ball 0 1 := hcbU.trans hU
  obtain ⟨h, hh, hhc, hhs⟩ := TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    ((hcont_comp.mono hcbU).mono sphere_subset_closedBall)
  have havg_h : Real.circleAverage h w₀ r = h w₀ := by
    have hh' : HarmonicContOnCl h (ball w₀ |r|) := by
      rw [abs_of_pos hr.1]; exact ⟨hh, by simpa [closure_ball w₀ hr.1.ne'] using hhc⟩
    exact hh'.circleAverage_eq
  rw [Real.circleAverage_congr_sphere (fun ξ hξ ↦
    (hhs (by simpa [abs_of_pos hr.1] using hξ)).symm), havg_h]
  let W : Set ℂ := unitDiscInvMoebius z '' ball w₀ r
  let K : Set ℂ := unitDiscInvMoebius z '' closedBall w₀ r
  have hW_eq : W = {w ∈ ball 0 1 | unitDiscInvMoebius z w ∈ ball w₀ r} := by
    ext w
    refine ⟨by rintro ⟨ξ, hξ, rfl⟩
               have hξ1 := hcb_ball1 (ball_subset_closedBall hξ)
               exact ⟨(bijOn_unitDiscInvMoebius_ball hz).mapsTo hξ1,
                 by rwa [unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall hξ1)]⟩,
      fun ⟨hw1, hτw⟩ ↦ ⟨unitDiscInvMoebius z w, hτw,
        unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall hw1)⟩⟩
  have hWo : IsOpen W := by
    rw [hW_eq, Metric.isOpen_iff]
    intro w hw
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.isOpen_iff.1 isOpen_ball w hw.1
    obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.tendsto_nhds_nhds.1
      (continuousAt_unitDiscInvMoebius_closedBall hz (ball_subset_closedBall hw.1))
      (r - dist (unitDiscInvMoebius z w) w₀) (sub_pos.2 (mem_ball.1 hw.2))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w' hw' ↦
      ⟨hδ₁_ball (mem_ball.2 ((mem_ball.1 hw').trans_le (min_le_left _ _))), mem_ball.2 ?_⟩⟩
    have hd := hδ₂_ball (mem_ball.2 ((mem_ball.1 hw').trans_le (min_le_right _ _)))
    linarith [dist_triangle (unitDiscInvMoebius z w') (unitDiscInvMoebius z w) w₀]
  have hK_compact : IsCompact K := (isCompact_closedBall w₀ r).image_of_continuousOn
    (hτ_cont.mono (hcbU.trans (hU.trans (ball_subset_ball h1R.le))))
  have hW_ball1 : W ⊆ ball 0 1 := by rw [hW_eq]; exact Set.sep_subset (ball 0 1) _
  have hh_pull : HarmonicOnNhd (h ∘ unitDiscInvMoebius z) W :=
    hh.comp_differentiableOn hWo isOpen_ball
      (hτ_diff.mono (hW_ball1.trans (ball_subset_ball h1R.le)))
      (by rintro w ⟨ξ, hξ, rfl⟩
          rwa [unitDiscInvMoebius_involutive_closedBall hz
            (ball_subset_closedBall (hcb_ball1 (ball_subset_closedBall hξ)))])
  let d : ℂ → ℝ := u - h ∘ unitDiscInvMoebius z
  have hd_contK : ContinuousOn d K := by
    refine (hu.1.mono (image_mono hcbU)).sub (hhc.comp (hτ_cont.mono ?_) ?_)
    · rintro w ⟨ξ, hξ, rfl⟩
      exact mem_ball_zero_iff.2 ((norm_unitDiscInvMoebius_le_one_of_le hz
        (mem_ball_zero_iff.1 (hcb_ball1 hξ)).le).trans_lt h1R)
    · rintro w ⟨ξ, hξ, rfl⟩
      rwa [unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall (hcb_ball1 hξ))]
  have hd_fr : ∀ ζ ∈ frontier W, Filter.limsup d (𝓝[W] ζ) ≤ 0 := fun ζ hζ ↦ by
    obtain ⟨ξ, hξ_cb, rfl⟩ := hK_compact.isClosed.closure_subset_iff.2
      (image_mono ball_subset_closedBall) hζ.1
    have hξ_sph : ξ ∈ sphere w₀ r := le_antisymm hξ_cb (not_lt.1 fun hξ_ball ↦
      hζ.2 (by rw [hWo.interior_eq]; exact ⟨ξ, hξ_ball, rfl⟩))
    have hneW : (𝓝[W] (unitDiscInvMoebius z ξ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
    have hd_zero : d (unitDiscInvMoebius z ξ) = 0 := by
      simp only [d, Pi.sub_apply, Function.comp_apply]
      rw [unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall (hcb_ball1 hξ_cb))]
      exact sub_eq_zero.2 (hhs hξ_sph).symm
    exact (hd_zero ▸ (hd_contK (unitDiscInvMoebius z ξ) ⟨ξ, hξ_cb, rfl⟩).mono_left
      (nhdsWithin_mono _ (image_mono ball_subset_closedBall))).limsup_eq.le
  have hd_w₀ := ((hu.mono hWo ((image_mono ball_subset_closedBall).trans
    (image_mono hcbU))).sub_harmonicOnNhd hh_pull).le_of_bddAbove_of_limsup_le hWo
    (isBounded_ball.subset hW_ball1)
    ((hK_compact.bddAbove_image hd_contK).mono (image_mono (image_mono ball_subset_closedBall)))
    hd_fr (unitDiscInvMoebius z w₀) ⟨w₀, mem_ball_self hr.1, rfl⟩
  simp only [Pi.sub_apply, Function.comp_apply] at hd_w₀
  rw [unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall (hU hw₀))] at hd_w₀
  exact sub_nonpos.1 hd_w₀

private lemma unitDiscInvMoebius_mem_ball_sdiff {z w : ℂ} (hz : ‖z‖ < 1)
    {A : Set ℂ} (hA : A ⊆ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    unitDiscInvMoebius z w ∈ Metric.ball (0 : ℂ) 1 \ (unitDiscInvMoebius z '' A) ↔ w ∉ A :=
  ⟨fun h hwA ↦ h.2 ⟨w, hwA, rfl⟩, fun hwA ↦ ⟨(bijOn_unitDiscInvMoebius_ball hz).mapsTo hw,
    fun ⟨_η, hη, heq⟩ ↦ hwA ((bijOn_unitDiscInvMoebius_ball hz).injOn (hA hη) hw heq ▸ hη)⟩⟩

private lemma nhdsWithin_map_unitDiscInvMoebius {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {Γ : Set ℂ} (hΓ : Γ ⊆ Metric.ball (0 : ℂ) 1) {ζ : ℂ} (hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1) :
    Filter.map (unitDiscInvMoebius z) (𝓝[Metric.ball (0 : ℂ) 1 \ Γ] ζ) =
      𝓝[Metric.ball (0 : ℂ) 1 \ (unitDiscInvMoebius z '' Γ)] (unitDiscInvMoebius z ζ) := by
  rw [mem_ball_zero_iff] at hz
  have h1R : 1 < unitDiscInvMoebiusRadius z := one_lt_unitDiscInvMoebiusRadius hz
  have hτζ_cb : unitDiscInvMoebius z ζ ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
    (norm_unitDiscInvMoebius_le_one_of_le hz (mem_closedBall_zero_iff.1 hζ))
  refine le_antisymm ?_ ?_
  · change Tendsto (unitDiscInvMoebius z) _ _
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuousAt_unitDiscInvMoebius_closedBall hz hζ).tendsto.mono_left nhdsWithin_le_nhds,
      ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (unitDiscInvMoebius_mem_ball_sdiff hz hΓ hw.1).2 hw.2
  · have htend_id : Tendsto (unitDiscInvMoebius z)
        (𝓝[ball 0 1 \ (unitDiscInvMoebius z '' Γ)] (unitDiscInvMoebius z ζ))
        (𝓝[ball 0 1 \ Γ] ζ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa only [unitDiscInvMoebius_involutive_closedBall hz hζ] using
        (continuousAt_unitDiscInvMoebius_closedBall hz hτζ_cb).tendsto.mono_left nhdsWithin_le_nhds,
        ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact ⟨(bijOn_unitDiscInvMoebius_ball hz).mapsTo hw.1, fun hmem ↦ hw.2
        ⟨unitDiscInvMoebius z w, hmem,
          unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall hw.1)⟩⟩
    have hev_id : (unitDiscInvMoebius z ∘ unitDiscInvMoebius z) =ᶠ[𝓝[ball 0 1 \
        (unitDiscInvMoebius z '' Γ)] (unitDiscInvMoebius z ζ)] id := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hτζ_cb).trans_lt h1R)))] with w hw
      exact unitDiscInvMoebius_involutive hz
        (one_sub_conj_mul_ne_zero_of_lt_radius hz (mem_ball_zero_iff.1 hw))
    have hmap2 := Filter.map_mono (m := unitDiscInvMoebius z) htend_id
    change Filter.map (unitDiscInvMoebius z) (Filter.map (unitDiscInvMoebius z) _) ≤ _ at hmap2
    rwa [Filter.map_map, Filter.map_congr hev_id, Filter.map_id] at hmap2

/-- Image involution identity for `Complex.unitDiscInvMoebius z` on subsets of `Metric.ball 0 1`. -/
theorem unitDiscInvMoebius_image_involutive {z : ℂ} (hz : ‖z‖ < 1)
    {A : Set ℂ} (hA : A ⊆ Metric.ball (0 : ℂ) 1) :
    unitDiscInvMoebius z '' (unitDiscInvMoebius z '' A) = A := by
  ext ξ
  refine ⟨by rintro ⟨η, ⟨θ, hθ, rfl⟩, rfl⟩
             rwa [unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall (hA hθ))],
    fun hξ ↦ ⟨unitDiscInvMoebius z ξ, ⟨ξ, hξ, rfl⟩,
      unitDiscInvMoebius_involutive_closedBall hz (ball_subset_closedBall (hA hξ))⟩⟩

/-- **Unit-Disc Möbius Invariance of Perron Harmonic Measure**: for `z ∈ ball 0 1` and
`Γ ⊆ ball 0 1`, the Möbius involution `τ_z(w) = (z - w) / (1 - conj z * w)` preserves Perron
harmonic measure on `ball 0 1 \ Γ`. -/
theorem perronHarmonicMeasure_comp_unitDiscMoebius {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {Γ : Set ℂ} (hΓ : Γ ⊆ Metric.ball (0 : ℂ) 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1 \ Γ) :
    perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ w =
      perronHarmonicMeasure
        (Metric.ball (0 : ℂ) 1 \ (unitDiscInvMoebius z '' Γ))
        (unitDiscInvMoebius z '' Γ)
        (unitDiscInvMoebius z w) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hle : ∀ {A : Set ℂ} (hA : A ⊆ Metric.ball (0 : ℂ) 1)
      {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1 \ A),
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ A) A x ≤
        perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ (unitDiscInvMoebius z '' A))
          (unitDiscInvMoebius z '' A) (unitDiscInvMoebius z x) := by
    intro A hA x hx
    set UA := Metric.ball (0 : ℂ) 1 \ A
    set A' := unitDiscInvMoebius z '' A
    set UA' := Metric.ball (0 : ℂ) 1 \ A'
    have hA' : A' ⊆ Metric.ball (0 : ℂ) 1 := by
      rintro ξ ⟨η, hη, rfl⟩; exact (bijOn_unitDiscInvMoebius_ball hz1).mapsTo (hA hη)
    rw [perronHarmonicMeasure_def, ite_eq_left ⟨hx, isBounded_ball.subset Set.sdiff_subset⟩]
    by_cases hne : (perronHarmonicMeasureFamily UA A x).Nonempty
    · refine csSup_le hne ?_
      rintro y ⟨u, hu, hu1, hu_fr, rfl⟩
      have hUAo : IsOpen UA := hu.isOpen
      have hUA'_eq : UA' = {ξ ∈ Metric.ball (0 : ℂ) 1 | unitDiscInvMoebius z ξ ∈ UA} := by
        ext ξ
        refine ⟨fun hξ ↦ ⟨hξ.1, (bijOn_unitDiscInvMoebius_ball hz1).mapsTo hξ.1, fun hmem ↦
            hξ.2 ⟨unitDiscInvMoebius z ξ, hmem,
              unitDiscInvMoebius_involutive_closedBall hz1 (ball_subset_closedBall hξ.1)⟩⟩,
          fun ⟨hξ1, hτξ⟩ ↦ ⟨hξ1, fun ⟨η, hη, heq⟩ ↦ hτξ.2 (by
            rw [← heq, unitDiscInvMoebius_involutive_closedBall hz1
              (ball_subset_closedBall (hA hη))]
            exact hη)⟩⟩
      have hUA'o : IsOpen UA' := by
        rw [hUA'_eq, Metric.isOpen_iff]
        intro ξ hξ
        obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.isOpen_iff.1 isOpen_ball ξ hξ.1
        obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.1 hUAo (unitDiscInvMoebius z ξ) hξ.2
        obtain ⟨δ₃, hδ₃, hδ₃_UA⟩ := Metric.tendsto_nhds_nhds.1
          (continuousAt_unitDiscInvMoebius_closedBall hz1 (ball_subset_closedBall hξ.1)) δ₂ hδ₂
        exact ⟨min δ₁ δ₃, lt_min hδ₁ hδ₃, fun ξ' hξ' ↦
          ⟨hδ₁_ball (mem_ball.2 ((mem_ball.1 hξ').trans_le (min_le_left _ _))),
            hδ₂_sub (hδ₃_UA (mem_ball.2 ((mem_ball.1 hξ').trans_le (min_le_right _ _))))⟩⟩
      have hUA_im : unitDiscInvMoebius z '' UA' = UA := by
        ext ξ
        refine ⟨by rintro ⟨η, hη, rfl⟩; rw [hUA'_eq] at hη; exact hη.2, fun hξ ↦
          ⟨unitDiscInvMoebius z ξ, hUA'_eq.symm ▸ ⟨(bijOn_unitDiscInvMoebius_ball hz1).mapsTo hξ.1,
            by rwa [unitDiscInvMoebius_involutive_closedBall hz1 (ball_subset_closedBall hξ.1)]⟩,
            unitDiscInvMoebius_involutive_closedBall hz1 (ball_subset_closedBall hξ.1)⟩⟩
      have hu'_fr : ∀ ζ' ∈ frontier UA',
          Filter.limsup (u ∘ unitDiscInvMoebius z) (𝓝[UA'] ζ') ≤
            Set.indicator A' (fun _ ↦ (1 : ℝ)) ζ' := fun ζ' hζ' ↦ by
        have hζ'_cb : ζ' ∈ Metric.closedBall (0 : ℂ) 1 :=
          closure_ball (0 : ℂ) one_ne_zero ▸ closure_mono Set.sdiff_subset hζ'.1
        set ζ := unitDiscInvMoebius z ζ'
        have hζ_inv := unitDiscInvMoebius_involutive_closedBall hz1 hζ'_cb
        have hζ_cl : ζ ∈ closure UA := by
          obtain ⟨s, hsUA', hs_tend⟩ := mem_closure_iff_seq_limit.1 hζ'.1
          exact mem_closure_iff_seq_limit.2 ⟨fun n ↦ unitDiscInvMoebius z (s n),
            fun n ↦ hUA_im ▸ mem_image_of_mem _ (hsUA' n),
            (continuousAt_unitDiscInvMoebius_closedBall hz1 hζ'_cb).tendsto.comp hs_tend⟩
        have hζ_fr : ζ ∈ frontier UA := ⟨hζ_cl, fun hζ_int ↦ by
          rw [hUAo.interior_eq] at hζ_int
          apply hζ'.2; rw [hUA'o.interior_eq, hUA'_eq]
          exact ⟨hζ_inv ▸ (bijOn_unitDiscInvMoebius_ball hz1).mapsTo hζ_int.1,
            by simpa [ζ, hζ_inv] using hζ_int⟩⟩
        have hmap : Filter.map (unitDiscInvMoebius z) (𝓝[UA'] ζ') = 𝓝[UA] ζ := by
          have h := nhdsWithin_map_unitDiscInvMoebius hz hA' hζ'_cb
          change Filter.map (unitDiscInvMoebius z) (𝓝[UA'] ζ') =
            𝓝[Metric.ball (0 : ℂ) 1 \ (unitDiscInvMoebius z '' A')] (unitDiscInvMoebius z ζ') at h
          rwa [unitDiscInvMoebius_image_involutive hz1 hA] at h
        have hind : Set.indicator A (fun _ ↦ (1 : ℝ)) ζ =
            Set.indicator A' (fun _ ↦ (1 : ℝ)) ζ' := by
          by_cases hmem : ζ' ∈ A'
          · obtain ⟨η, hη, rfl⟩ := hmem
            rw [show ζ = η from unitDiscInvMoebius_involutive_closedBall hz1
              (ball_subset_closedBall (hA hη)), Set.indicator_of_mem hη,
              Set.indicator_of_mem (mem_image_of_mem _ hη)]
          · have hnot : ζ ∉ A := fun hmemA ↦ hmem ⟨ζ, hmemA, hζ_inv⟩
            simp [hmem, hnot]
        rw [Filter.limsup_comp, hmap, ← hind]; exact hu_fr ζ hζ_fr
      have hx_inv := unitDiscInvMoebius_involutive_closedBall hz1 (ball_subset_closedBall hx.1)
      simpa only [Function.comp_apply, hx_inv] using
        le_perronHarmonicMeasure_of_isPlanarSubharmonicOn (isBounded_ball.subset Set.sdiff_subset)
          ((hUA_im.symm ▸ hu).comp_unitDiscInvMoebius hz hUA'o Set.sdiff_subset)
          (fun ξ hξ ↦ hu1 _ (hUA_im ▸ mem_image_of_mem _ hξ))
          hu'_fr ((unitDiscInvMoebius_mem_ball_sdiff hz1 hA hx.1).2 hx.2)
    · change sSup (perronHarmonicMeasureFamily UA A x) ≤ _
      rw [not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact perronHarmonicMeasure_nonneg _ _ _
  refine le_antisymm (hle hΓ hw) ?_
  have hΓ' : unitDiscInvMoebius z '' Γ ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro ξ ⟨η, hη, rfl⟩; exact (bijOn_unitDiscInvMoebius_ball hz1).mapsTo (hΓ hη)
  have hle2 := hle hΓ' ((unitDiscInvMoebius_mem_ball_sdiff hz1 hΓ hw.1).2 hw.2)
  rwa [unitDiscInvMoebius_image_involutive hz1 hΓ,
    unitDiscInvMoebius_involutive_closedBall hz1 (ball_subset_closedBall hw.1)] at hle2

/-- Specialization of `Complex.perronHarmonicMeasure_comp_unitDiscMoebius` at `w = z`, mapping
`z` to the origin `0`. -/
theorem perronHarmonicMeasure_self_eq_zero_unitDiscMoebius
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {Γ : Set ℂ} (hΓ : Γ ⊆ Metric.ball (0 : ℂ) 1) (hzΓ : z ∉ Γ) :
    perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ z =
      perronHarmonicMeasure
        (Metric.ball (0 : ℂ) 1 \ (unitDiscInvMoebius z '' Γ))
        (unitDiscInvMoebius z '' Γ) 0 := by
  simpa using perronHarmonicMeasure_comp_unitDiscMoebius hz hΓ ⟨hz, hzΓ⟩

end PerronHarmonicMeasure

end Complex
