/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevSpace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Rellich–Kondrachov Compactness on Compact Riemannian Manifolds with Boundary

This module proves Rellich–Kondrachov sequential compactness and weak lower semicontinuity of the
`p`-Dirichlet energy (`1 < p`) for `HasWeakMGradientLp (𝓡∂ (n + 1)) p` on compact Riemannian
`(n + 1)`-manifolds with (possibly empty) smooth boundary.

At each point `c ∈ M` (interior or boundary), a smooth coordinate bump cuts off `C^1(M)`
functions into `W^{1,p}` on the upper half-space `H₀ ⊂ ℝ × ℝⁿ`. Bounded extension to
`sobolevSubmodule`, half-space reflection (`TauCeti.W1p.extendByReflectionL`), Euclidean local
Rellich compactness (`TauCeti.W1p.isCompactOperator_valueL_restrictL`), and chart pullback
yield a compact local value-restriction operator `W^{1,p}(M) → L^p(V_c, dV)`. Covering compact `M`
by finitely many such neighborhoods and combining with reflexivity of `AmbientJet` gives a
strongly `L^p`-convergent subsequence whose limit belongs to `W^{1,p}(M)` with lower
semicontinuous `p`-Dirichlet energy.

## Main declarations

* `TauCeti.Manifold.exists_subseq_strongLp_and_energy_lsc_of_hasWeakMGradientLp`
-/

public section

noncomputable section

open Bornology Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

section RellichCompactness

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M]

private abbrev ModelE (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private abbrev SplitF (n : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

private def restrictValL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (V : Set M) :
    sobolevSubmodule (n := n) (M := M) p →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) ((TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict V) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := ENNReal.ofReal p)
      (μ := (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict V)
      (ν := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_le_self)).comp
    ((jetValL (n := n) (M := M) (p := p)).comp
      (sobolevSubmodule (n := n) (M := M) p).subtypeL)

private def chartCutE (c : M) (r : ℝ) (b : ContDiffBump (extChartAt (𝓡∂ (n + 1)) c c))
    (u : M → ℝ) : ModelE n → ℝ :=
  (ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r)).indicator
    (fun y ↦ b y * u ((extChartAt (𝓡∂ (n + 1)) c).symm y))

private def chartCutF (c : M) (r : ℝ) (b : ContDiffBump (extChartAt (𝓡∂ (n + 1)) c c))
    (u : M → ℝ) (z : SplitF n) : ℝ :=
  chartCutE c r b u ((halfSpaceSplitEquiv n).symm z)

/-- The Fréchet derivative of a `ContDiffBump` on `ModelE n` is globally bounded. -/
private lemma contDiffBump_fderiv_bdd {y₀ : ModelE n} (b : ContDiffBump y₀) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ y : ModelE n, ‖fderiv ℝ b y‖ ≤ G := by
  have hcont : Continuous (fun y : ModelE n ↦ ‖fderiv ℝ b y‖) :=
    ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
  have hsupp : HasCompactSupport (fun y : ModelE n ↦ ‖fderiv ℝ b y‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ b.rOut) ?_
    intro y hy
    by_contra hyc
    have h0 : (b : ModelE n → ℝ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyc] with z hz
      exact b.zero_of_le_dist (le_of_lt (not_le.mp (by simpa [mem_closedBall] using hz)))
    have hfd : fderiv ℝ b y = 0 := by rw [h0.fderiv_eq]; simp
    exact hy (by simp [hfd])
  obtain ⟨G, hG⟩ := hcont.bounded_above_of_compact_support hsupp
  exact ⟨max G 0, le_max_right _ _, fun y ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hG y).trans (le_max_left _ _)⟩

/-- The boundary slice `{y 0 = 0}` inside a chart ball has zero Riemannian volume, so restricting
`dV` to `V_c` equals restricting `dV` to its interior half-ball `V_c0`. -/
private lemma chart_halfBall_restrict_eq (c : M) (r : ℝ) :
    let φ := extChartAt (𝓡∂ (n + 1)) c
    let L := halfSpaceSplitEquiv n
    let U_c : Set (ModelE n) := ball (φ c) r ∩ {y : ModelE n | 0 < y 0}
    let V_c : Set M := φ.source ∩ φ ⁻¹' ball (φ c) r
    let V_c0 : Set M := φ.source ∩ (L.toContinuousLinearEquiv ∘ φ) ⁻¹' (L '' U_c)
    V_c0 = φ.source ∩ φ ⁻¹' U_c ∧
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict V_c =
        (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M).restrict V_c0 := by
  intro φ L U_c V_c V_c0
  let dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  have hH_open : IsOpen ({y : ModelE n | 0 < y 0}) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hV_open : IsOpen V_c := isOpen_extChartAt_preimage' c isOpen_ball
  have hV0_eq : V_c0 = φ.source ∩ φ ⁻¹' U_c := by
    ext x
    simp only [V_c0, mem_inter_iff, mem_preimage, Function.comp_apply, mem_image,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    constructor
    · rintro ⟨hx, y, hy, hLy⟩; exact ⟨hx, (L.injective hLy) ▸ hy⟩
    · rintro ⟨hx, hxU⟩; exact ⟨hx, φ x, hxU, rfl⟩
  have hV0_open : IsOpen V_c0 :=
    hV0_eq ▸ isOpen_extChartAt_preimage' c (isOpen_ball.inter hH_open)
  have hV0_sub_V : V_c0 ⊆ V_c :=
    hV0_eq ▸ inter_subset_inter_right _ (preimage_mono inter_subset_left)
  have hdiff_null : dV (V_c \ V_c0) = 0 := by
    have hS_ne : TauCeti.euclideanHalfSpaceBoundary n ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈
          TauCeti.euclideanHalfSpaceBoundary n := htop.symm ▸ Submodule.mem_top
      have h0 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 0 :=
        TauCeti.mem_euclideanHalfSpaceBoundary.mp hmem
      simp at h0
    refine riemannianVolume_eq_zero_of_image_subset_submodule (I := 𝓡∂ (n + 1)) c
      (sdiff_subset.trans inter_subset_left)
      (hV_open.measurableSet.diff hV0_open.measurableSet) hS_ne ?_
    rintro _ ⟨x, ⟨⟨hxsrc, hxb⟩, hxn0⟩, rfl⟩
    rw [SetLike.mem_coe, TauCeti.mem_euclideanHalfSpaceBoundary]
    have hge : 0 ≤ (φ x) 0 := by
      have hm : φ x ∈ range (𝓡∂ (n + 1)) :=
        extChartAt_target_subset_range c (φ.map_source hxsrc)
      rwa [range_modelWithCornersEuclideanHalfSpace] at hm
    have hnotgt : ¬ 0 < (φ x) 0 := fun hgt ↦ hxn0 (hV0_eq.symm ▸ ⟨hxsrc, hxb, hgt⟩)
    linarith
  refine ⟨hV0_eq, le_antisymm ?_ (Measure.restrict_mono hV0_sub_V le_rfl)⟩
  have hcov : V_c ⊆ V_c0 ∪ (V_c \ V_c0) := by
    intro x hx
    by_cases h : x ∈ V_c0
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  calc dV.restrict V_c
      ≤ dV.restrict (V_c0 ∪ (V_c \ V_c0)) := Measure.restrict_mono hcov le_rfl
    _ ≤ dV.restrict V_c0 + dV.restrict (V_c \ V_c0) := Measure.restrict_union_le _ _
    _ = dV.restrict V_c0 := by rw [Measure.restrict_eq_zero.mpr hdiff_null, add_zero]

/-- Pullback Lebesgue integral domination on a chart half-ball where the volume density is bounded
below by `ρc / 2`. -/
private lemma chart_dom_lint (c : M) {r : ℝ}
    (hball_sub : ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target)
    (hρ_low : ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩
        range (𝓡∂ (n + 1)),
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c / 2 <
        TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
          ((extChartAt (𝓡∂ (n + 1)) c).symm y)) :
    ∃ Kρ : ℝ≥0∞, Kρ ≠ ⊤ ∧ ∀ ψ : M → ℝ≥0∞,
      ∫⁻ z in (halfSpaceSplitEquiv n ''
          (ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ {y : ModelE n | 0 < y 0})),
        ψ ((extChartAt (𝓡∂ (n + 1)) c).symm ((halfSpaceSplitEquiv n).symm z)) ∂volume ≤
          Kρ * ∫⁻ x, ψ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) := by
  let dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  let φ := extChartAt (𝓡∂ (n + 1)) c
  let L := halfSpaceSplitEquiv n
  let y₀ := φ c
  let ρc := TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c
  have hρc : 0 < ρc :=
    TauCeti.chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  obtain ⟨κ, hκpos, hhaar⟩ :=
    exists_haar_factor_setLIntegral_riemannianVolume (I := 𝓡∂ (n + 1)) (M := M)
      L.toContinuousLinearEquiv
  let U2_c : Set (ModelE n) := ball y₀ (2 * r) ∩ {y : ModelE n | 0 < y 0}
  have hH_open : IsOpen ({y : ModelE n | 0 < y 0}) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hU2_open : IsOpen U2_c := isOpen_ball.inter hH_open
  have hU2_sub_range : U2_c ⊆ ball y₀ (2 * r) ∩ range (𝓡∂ (n + 1)) := by
    intro y ⟨hyb, hy0⟩
    refine ⟨hyb, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt (mem_ofPred.mp hy0)
  let Ω2 : Set (SplitF n) := L '' U2_c
  have hΩ2_open : IsOpen Ω2 := L.toHomeomorph.isOpenMap U2_c hU2_open
  have hΩ2_symm : L.toContinuousLinearEquiv.symm '' Ω2 = U2_c := by
    ext y; simp only [Ω2, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have h : L.toContinuousLinearEquiv.symm (L x) = x :=
        L.toContinuousLinearEquiv.symm_apply_apply x
      rwa [h]
    · intro hy; exact ⟨L y, ⟨y, hy, rfl⟩, L.toContinuousLinearEquiv.symm_apply_apply y⟩
  let Kρ : ℝ≥0∞ := (κ : ℝ≥0∞) * ENNReal.ofReal (ρc / 2)⁻¹
  refine ⟨Kρ, ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, fun ψ ↦ ?_⟩
  have h1 : ∫⁻ z in Ω2, ψ (φ.symm (L.symm z)) ∂volume ≤
      ENNReal.ofReal (ρc / 2)⁻¹ * ∫⁻ z in Ω2,
        ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (φ.symm (L.symm z))) *
          ψ (φ.symm (L.symm z)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hΩ2_open.measurableSet fun z hz ↦ ?_
    rcases hz with ⟨y, hy, rfl⟩
    rw [L.symm_apply_apply, ← mul_assoc]
    refine le_mul_of_one_le_left bot_le ?_
    calc (1 : ℝ≥0∞) = ENNReal.ofReal ((ρc / 2)⁻¹ * (ρc / 2)) := by
            rw [inv_mul_cancel₀ (half_pos hρc).ne', ENNReal.ofReal_one]
      _ = ENNReal.ofReal (ρc / 2)⁻¹ * ENNReal.ofReal (ρc / 2) :=
            ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (ρc / 2)⁻¹ *
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (φ.symm y)) :=
            mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal (hρ_low y (hU2_sub_range hy)).le) bot_le
  have h2 := hhaar c hΩ2_open (hΩ2_symm.symm ▸ (hU2_sub_range.trans hball_sub)) ψ
  have h3 : ∫⁻ z in Ω2,
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (φ.symm (L.symm z))) *
        ψ (φ.symm (L.symm z)) ∂volume =
      (κ : ℝ≥0∞) *
        ∫⁻ x in φ.source ∩ (L.toContinuousLinearEquiv ∘ φ) ⁻¹' Ω2, ψ x ∂dV := by
    rw [show (∫⁻ z in Ω2,
          ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (φ.symm (L.symm z))) *
            ψ (φ.symm (L.symm z)) ∂volume) =
        (κ : ℝ≥0∞) * ((κ : ℝ≥0∞)⁻¹ * ∫⁻ z in Ω2,
          ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
            (φ.symm (L.toContinuousLinearEquiv.symm z))) *
            ψ (φ.symm (L.toContinuousLinearEquiv.symm z)) ∂volume) from by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hκpos.ne')
        ENNReal.coe_ne_top, one_mul]; rfl]
    rw [← h2]
  calc ∫⁻ z in Ω2, ψ (φ.symm (L.symm z)) ∂volume
      ≤ ENNReal.ofReal (ρc / 2)⁻¹ *
          ((κ : ℝ≥0∞) *
            ∫⁻ x in φ.source ∩ (L.toContinuousLinearEquiv ∘ φ) ⁻¹' Ω2, ψ x ∂dV) :=
        h3 ▸ h1
    _ = Kρ *
          ∫⁻ x in φ.source ∩ (L.toContinuousLinearEquiv ∘ φ) ⁻¹' Ω2, ψ x ∂dV := by
        simp only [Kρ]; rw [← mul_assoc, mul_comm (ENNReal.ofReal (ρc / 2)⁻¹)]
    _ ≤ Kρ * ∫⁻ x, ψ x ∂dV :=
        mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le

/-- Pushforward measure bound for a measurable chart map extending `L ∘ φ` on `V_c0`. -/
private lemma chart_map_fwd_le (c : M) {r : ℝ} (hr : 0 < r)
    (hball_sub : ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target)
    (hρ_high : ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩
        range (𝓡∂ (n + 1)),
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
          ((extChartAt (𝓡∂ (n + 1)) c).symm y) <
        2 * TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c) :
    let dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
    let φ := extChartAt (𝓡∂ (n + 1)) c
    let L := halfSpaceSplitEquiv n
    let U_c : Set (ModelE n) := ball (φ c) r ∩ {y : ModelE n | 0 < y 0}
    let Ω : Set (SplitF n) := L '' U_c
    let V_c0 : Set M := φ.source ∩ (L.toContinuousLinearEquiv ∘ φ) ⁻¹' Ω
    ∃ chartFwd : M → SplitF n,
      (∀ x ∈ V_c0, chartFwd x = L (φ x)) ∧
      Measurable chartFwd ∧ ∃ K_fwd : ℝ≥0∞, K_fwd ≠ ⊤ ∧
      (dV.restrict V_c0).map chartFwd ≤ K_fwd • (volume : Measure (SplitF n)).restrict Ω := by
  classical
  intro dV φ L U_c Ω V_c0
  let chartFwd : M → SplitF n := V_c0.piecewise (L.toContinuousLinearEquiv ∘ φ) (fun _ ↦ 0)
  obtain ⟨κ, hκpos, hhaar⟩ :=
    exists_haar_factor_setLIntegral_riemannianVolume (I := 𝓡∂ (n + 1)) (M := M)
      L.toContinuousLinearEquiv
  let ρc := TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c
  have hH_open : IsOpen ({y : ModelE n | 0 < y 0}) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hU_open : IsOpen U_c := isOpen_ball.inter hH_open
  have hΩ_open : IsOpen Ω := L.toHomeomorph.isOpenMap U_c hU_open
  have hU_sub_range : U_c ⊆ ball (φ c) (2 * r) ∩ range (𝓡∂ (n + 1)) := by
    intro y ⟨hyb, hy0⟩
    refine ⟨ball_subset_ball (by linarith) hyb, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (mem_ofPred.mp hy0)
  have hU_sub_target : U_c ⊆ φ.target := hU_sub_range.trans hball_sub
  have hΩ_symm : L.toContinuousLinearEquiv.symm '' Ω = U_c := by
    ext y; simp only [Ω, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have h : L.toContinuousLinearEquiv.symm (L x) = x :=
        L.toContinuousLinearEquiv.symm_apply_apply x
      rwa [h]
    · intro hy; exact ⟨L y, ⟨y, hy, rfl⟩, L.toContinuousLinearEquiv.symm_apply_apply y⟩
  have hV0_eq : V_c0 = φ.source ∩ φ ⁻¹' U_c := (chart_halfBall_restrict_eq (n := n) c r).1
  have hV0_open : IsOpen V_c0 := hV0_eq ▸ isOpen_extChartAt_preimage' c hU_open
  have hchartFwd_meas : Measurable chartFwd := by
    have hcont : ContinuousOn (L.toContinuousLinearEquiv ∘ φ) V_c0 :=
      L.toContinuousLinearEquiv.continuous.comp_continuousOn
        ((continuousOn_extChartAt c).mono inter_subset_left)
    exact hcont.measurable_piecewise continuousOn_const hV0_open.measurableSet
  let K_fwd : ℝ≥0∞ := (κ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * ρc)
  refine ⟨chartFwd, fun x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx, hchartFwd_meas, K_fwd,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hκpos.ne'))
      ENNReal.ofReal_ne_top, Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [Measure.map_apply hchartFwd_meas hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one (hchartFwd_meas hs)]
  have hcongr : ∫⁻ x in V_c0, (chartFwd ⁻¹' s).indicator 1 x ∂dV =
      ∫⁻ x in V_c0, (s.indicator 1 ∘ (L.toContinuousLinearEquiv ∘ φ)) x ∂dV := by
    refine setLIntegral_congr_fun hV0_open.measurableSet fun x hx ↦ ?_
    simp only [Function.comp_apply, chartFwd, Set.indicator_apply, mem_preimage,
      Set.piecewise_eq_of_mem _ _ _ hx, Pi.one_apply]
  rw [hcongr, hhaar c hΩ_open (hΩ_symm.symm ▸ hU_sub_target)]
  calc (κ : ℝ≥0∞)⁻¹ * ∫⁻ z in Ω,
          ENNReal.ofReal
            (TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c (φ.symm (L.symm z))) *
            (s.indicator 1 ∘ (L.toContinuousLinearEquiv ∘ φ)) (φ.symm (L.symm z)) ∂volume
      ≤ (κ : ℝ≥0∞)⁻¹ *
          ∫⁻ z in Ω, ENNReal.ofReal (2 * ρc) * s.indicator 1 z ∂volume := by
        refine mul_le_mul_of_nonneg_left (setLIntegral_mono' hΩ_open.measurableSet fun z hz ↦ ?_)
          bot_le
        have hyU : L.symm z ∈ U_c := hΩ_symm ▸ mem_image_of_mem _ hz
        have hφinv : φ (φ.symm (L.symm z)) = L.symm z := φ.right_inv (hU_sub_target hyU)
        have hLφ : (L.toContinuousLinearEquiv ∘ φ) (φ.symm (L.symm z)) = z := by
          simp [Function.comp_apply, hφinv]
        rw [Function.comp_apply, hLφ]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (hρ_high _ (hU_sub_range hyU)).le) bot_le
    _ = K_fwd * ((volume : Measure (SplitF n)).restrict Ω s) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          lintegral_indicator_one hs]

omit [CompactSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- Smoothness and pointwise value/gradient bounds for the chart-cutoff function `chartCutF`. -/
private lemma chartCutF_contDiffOn_and_bounds (c : M) {C₁ r G : ℝ} (hC₁ : 0 < C₁)
    (hr : 0 < r)
    (hG0 : 0 ≤ G) (b : ContDiffBump (extChartAt (𝓡∂ (n + 1)) c c))
    (hb_out : b.rOut = 3 * r / 2)
    (hG : ∀ y : ModelE n, ‖fderiv ℝ b y‖ ≤ G)
    (hball_sub : ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target)
    (hgrad_bound : ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩
        range (𝓡∂ (n + 1)),
      ∀ f : M → ℝ, ‖fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) c).symm) y‖ ≤
        C₁ * ‖mgradient (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) c).symm y)‖)
    (u : c1Submodule n M) :
    let H₀ : Opens (SplitF n) := TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0
    let Ω2 : Set (SplitF n) :=
      halfSpaceSplitEquiv n '' (ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩
        {y : ModelE n | 0 < y 0})
    ContDiffOn ℝ 1 (chartCutF c r b u.1) (H₀ : Set (SplitF n)) ∧
      (∀ z ∈ (H₀ : Set (SplitF n)), ‖chartCutF c r b u.1 z‖ ≤
        Ω2.indicator (fun w ↦ |u.1 ((extChartAt (𝓡∂ (n + 1)) c).symm
          ((halfSpaceSplitEquiv n).symm w))|) z) ∧
      (∀ z ∈ (H₀ : Set (SplitF n)), ‖∇ (chartCutF c r b u.1) z‖ ≤
        Ω2.indicator (fun w ↦
          G * |u.1 ((extChartAt (𝓡∂ (n + 1)) c).symm ((halfSpaceSplitEquiv n).symm w))| +
          C₁ * ‖mgradient (𝓡∂ (n + 1)) u.1
            ((extChartAt (𝓡∂ (n + 1)) c).symm ((halfSpaceSplitEquiv n).symm w))‖) z) := by
  intro H₀ Ω2
  let φ := extChartAt (𝓡∂ (n + 1)) c
  let L := halfSpaceSplitEquiv n
  let y₀ := φ c
  have hu2 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u.1 := mem_c1Submodule_iff.mp u.2
  let H_open : Set (ModelE n) := {y | 0 < y 0}
  have hH_open : IsOpen H_open :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  let U2_c : Set (ModelE n) := ball y₀ (2 * r) ∩ H_open
  have hU2_open : IsOpen U2_c := isOpen_ball.inter hH_open
  have hU2_sub_range : U2_c ⊆ ball y₀ (2 * r) ∩ range (𝓡∂ (n + 1)) := by
    intro y ⟨hyb, hy0⟩
    refine ⟨hyb, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (mem_ofPred.mp hy0)
  have hU2_sub_target : U2_c ⊆ φ.target := hU2_sub_range.trans hball_sub
  have hcutE_contDiff : ContDiffOn ℝ 1 (chartCutE c r b u.1) H_open := by
    intro y hy
    by_cases hyb : y ∈ ball y₀ (2 * r)
    · have hU_nhds : U2_c ∈ 𝓝 y := hU2_open.mem_nhds ⟨hyb, hy⟩
      have heq : chartCutE c r b u.1 =ᶠ[𝓝 y] fun z ↦ b z * u.1 (φ.symm z) := by
        filter_upwards [hU_nhds] with z hz
        exact Set.indicator_of_mem hz.1 _
      have hcomp : ContDiffOn ℝ 1 (u.1 ∘ φ.symm) U2_c :=
        ((hu2.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).mono hU2_sub_target
      have hmul : ContDiffAt ℝ 1 (fun z ↦ b z * u.1 (φ.symm z)) y :=
        (b.contDiffAt (n := 1)).mul (hcomp.contDiffAt hU_nhds)
      exact (hmul.congr_of_eventuallyEq heq).contDiffWithinAt
    · have hnotc : y ∉ closedBall y₀ b.rOut := fun hc ↦
        hyb (closedBall_subset_ball (by linarith) hc)
      have heq : chartCutE c r b u.1 =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnotc] with z hz
        by_cases hzb : z ∈ ball y₀ (2 * r)
        · rw [chartCutE, Set.indicator_of_mem hzb]
          have hb0 : b z = 0 :=
            b.zero_of_le_dist (le_of_lt (not_le.mp (show ¬ dist z y₀ ≤ b.rOut from hz)))
          rw [hb0, zero_mul]
        · exact Set.indicator_of_notMem hzb _
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq heq).contDiffWithinAt
  have hcutF_contDiff : ContDiffOn ℝ 1 (chartCutF c r b u.1) (H₀ : Set (SplitF n)) := by
    refine hcutE_contDiff.comp L.symm.toContinuousLinearMap.contDiff.contDiffOn fun z hz ↦ ?_
    change 0 < (L.symm z) 0
    rw [halfSpaceSplitEquiv_symm_zero]
    exact (TauCeti.mem_normalHalfSpace 0 z).mp hz
  refine ⟨hcutF_contDiff, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hzb : L.symm z ∈ ball y₀ (2 * r)
    · have hzΩ2 : z ∈ Ω2 := by
        refine ⟨L.symm z, ⟨hzb, ?_⟩, L.apply_symm_apply z⟩
        change 0 < (L.symm z) 0
        rw [halfSpaceSplitEquiv_symm_zero]
        exact (TauCeti.mem_normalHalfSpace 0 z).mp hz
      rw [Set.indicator_of_mem hzΩ2, chartCutF, chartCutE, Set.indicator_of_mem hzb,
        Real.norm_eq_abs, abs_mul]
      calc |b (L.symm z)| * |u.1 (φ.symm (L.symm z))|
          ≤ 1 * |u.1 (φ.symm (L.symm z))| :=
            mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg b.nonneg]; exact b.le_one)
              (abs_nonneg _)
        _ = |u.1 (φ.symm (L.symm z))| := one_mul _
    · rw [chartCutF, chartCutE, Set.indicator_of_notMem hzb, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z
  · rw [← (InnerProductSpace.toDual ℝ (SplitF n)).norm_map, toDual_gradient]
    have hcomp_fd : fderiv ℝ (chartCutF c r b u.1) z =
        (fderiv ℝ (chartCutE c r b u.1) (L.symm z)).comp L.symm.toContinuousLinearMap :=
      L.symm.toContinuousLinearEquiv.comp_right_fderiv (f := chartCutE c r b u.1) (x := z)
    rw [hcomp_fd]
    have hstep :
        ‖(fderiv ℝ (chartCutE c r b u.1) (L.symm z)).comp L.symm.toContinuousLinearMap‖ ≤
        ‖fderiv ℝ (chartCutE c r b u.1) (L.symm z)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _)
          L.symm.toLinearIsometry.norm_toContinuousLinearMap_le)
    refine hstep.trans ?_
    let y := L.symm z
    have hy0 : y ∈ H_open := by
      change 0 < y 0; rw [halfSpaceSplitEquiv_symm_zero]
      exact (TauCeti.mem_normalHalfSpace 0 z).mp hz
    by_cases hyb : y ∈ ball y₀ (2 * r)
    · have hzΩ2 : z ∈ Ω2 := ⟨y, ⟨hyb, hy0⟩, L.apply_symm_apply z⟩
      rw [Set.indicator_of_mem hzΩ2]
      have hU_nhds : U2_c ∈ 𝓝 y := hU2_open.mem_nhds ⟨hyb, hy0⟩
      have heq : chartCutE c r b u.1 =ᶠ[𝓝 y] (b : ModelE n → ℝ) * (u.1 ∘ φ.symm) := by
        filter_upwards [hU_nhds] with w hw
        exact Set.indicator_of_mem hw.1 _
      rw [heq.fderiv_eq]
      have hcomp : ContDiffOn ℝ 1 (u.1 ∘ φ.symm) U2_c :=
        ((hu2.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).mono hU2_sub_target
      have hu_diff : DifferentiableAt ℝ (u.1 ∘ φ.symm) y :=
        (hcomp.contDiffAt hU_nhds).differentiableAt one_ne_zero
      have hb_diff : DifferentiableAt ℝ (b : ModelE n → ℝ) y :=
        (b.contDiffAt (n := 1)).differentiableAt one_ne_zero
      rw [fderiv_mul hb_diff hu_diff]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖b y • fderiv ℝ (u.1 ∘ φ.symm) y‖ ≤
          C₁ * ‖mgradient (𝓡∂ (n + 1)) u.1 (φ.symm y)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
        calc b y * ‖fderiv ℝ (u.1 ∘ φ.symm) y‖
            ≤ 1 * ‖fderiv ℝ (u.1 ∘ φ.symm) y‖ :=
              mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
          _ = ‖fderiv ℝ (u.1 ∘ φ.symm) y‖ := one_mul _
          _ ≤ C₁ * ‖mgradient (𝓡∂ (n + 1)) u.1 (φ.symm y)‖ :=
              hgrad_bound y (hU2_sub_range ⟨hyb, hy0⟩) u.1
      have h2 : ‖u.1 (φ.symm y) • fderiv ℝ b y‖ ≤ G * |u.1 (φ.symm y)| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hG y) (abs_nonneg _)
      exact (add_le_add h1 h2).trans_eq (add_comm _ _)
    · have hnotc : y ∉ closedBall y₀ b.rOut := fun hc ↦
        hyb (closedBall_subset_ball (by linarith) hc)
      have heq : chartCutE c r b u.1 =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnotc] with w hw
        by_cases hwb : w ∈ ball y₀ (2 * r)
        · rw [chartCutE, Set.indicator_of_mem hwb]
          have hb0 : b w = 0 :=
            b.zero_of_le_dist (le_of_lt (not_le.mp (show ¬ dist w y₀ ≤ b.rOut from hw)))
          rw [hb0, zero_mul]
        · exact Set.indicator_of_notMem hwb _
      have hfd0 : fderiv ℝ (chartCutE c r b u.1) y = 0 := by rw [heq.fderiv_eq]; simp
      rw [hfd0, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) z

/-- Pointwise cutoff of a single `C^1` function on `M` into `W^{1,p}(H₀)` with explicit `W^{1,p}`
norm bound in terms of the jet norm `‖ofC1Jet u‖`. -/
private lemma exists_chart_cutoff_w1p_of_c1 {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (c : M) {C₁ r G : ℝ} (hC₁ : 0 < C₁) (hr : 0 < r)
    (hG0 : 0 ≤ G) (b : ContDiffBump (extChartAt (𝓡∂ (n + 1)) c c))
    (hb_out : b.rOut = 3 * r / 2)
    (hG : ∀ y : ModelE n, ‖fderiv ℝ b y‖ ≤ G)
    (hball_sub : ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target)
    (hgrad_bound : ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩
        range (𝓡∂ (n + 1)),
      ∀ f : M → ℝ, ‖fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) c).symm) y‖ ≤
        C₁ * ‖mgradient (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) c).symm y)‖)
    {Kρ : ℝ≥0∞} (hKρ_ne_top : Kρ ≠ ⊤)
    (hdom_lint : ∀ ψ : M → ℝ≥0∞,
      ∫⁻ z in (halfSpaceSplitEquiv n ''
          (ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ {y : ModelE n | 0 < y 0})),
        ψ ((extChartAt (𝓡∂ (n + 1)) c).symm ((halfSpaceSplitEquiv n).symm z)) ∂volume ≤
          Kρ * ∫⁻ x, ψ x ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M))
    (u : c1Submodule n M) :
    ∃ U : TauCeti.W1p (volume : Measure (SplitF n))
        (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0) (ENNReal.ofReal p),
      TauCeti.W1p.value U
        =ᵐ[(volume : Measure (SplitF n)).restrict
          (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 : Set (SplitF n))]
        chartCutF c r b u.1 ∧
      ‖U‖ ≤ (Kρ ^ (1 / p)).toReal * (1 + G + C₁) *
        ‖ofC1Jet (n := n) (M := M) (p := p) u‖ := by
  let dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  let pE := ENNReal.ofReal p
  let φ := extChartAt (𝓡∂ (n + 1)) c
  let L := halfSpaceSplitEquiv n
  let y₀ := φ c
  let H₀ : Opens (SplitF n) := TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0
  let μS : Measure (SplitF n) := volume
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE_top : pE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hu2 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u.1 := mem_c1Submodule_iff.mp u.2
  let U2_c : Set (ModelE n) := ball y₀ (2 * r) ∩ {y : ModelE n | 0 < y 0}
  have hH_open : IsOpen ({y : ModelE n | 0 < y 0}) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hU2_open : IsOpen U2_c := isOpen_ball.inter hH_open
  have hU2_sub_target : U2_c ⊆ φ.target := fun y ⟨hyb, hy0⟩ ↦ hball_sub ⟨hyb, by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (mem_ofPred.mp hy0)⟩
  let Ω2 : Set (SplitF n) := L '' U2_c
  have hΩ2_open : IsOpen Ω2 := L.toHomeomorph.isOpenMap U2_c hU2_open
  have hΩ2_symm : L.symm '' Ω2 = U2_c := by
    ext y; simp only [Ω2, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
    · intro hy; exact ⟨L y, ⟨y, hy, rfl⟩, L.symm_apply_apply y⟩
  obtain ⟨hcutF_contDiff, hcutF_val_le, hcutF_grad_le⟩ :=
    chartCutF_contDiffOn_and_bounds c hC₁ hr hG0 b hb_out hG hball_sub hgrad_bound u
  have hval_meas :
      AEStronglyMeasurable (chartCutF c r b u.1) (μS.restrict (H₀ : Set (SplitF n))) :=
    hcutF_contDiff.continuousOn.aestronglyMeasurable H₀.isOpen.measurableSet
  have hgrad_cont : ContinuousOn (∇ (chartCutF c r b u.1)) (H₀ : Set (SplitF n)) :=
    (InnerProductSpace.toDual ℝ (SplitF n)).symm.continuous.comp_continuousOn
      (hcutF_contDiff.continuousOn_fderiv_of_isOpen H₀.isOpen le_rfl)
  have hgrad_meas : AEStronglyMeasurable (∇ (chartCutF c r b u.1))
      (μS.restrict (H₀ : Set (SplitF n))) :=
    hgrad_cont.aestronglyMeasurable H₀.isOpen.measurableSet
  have hval_eLp : eLpNorm (chartCutF c r b u.1) pE (μS.restrict (H₀ : Set (SplitF n))) ≤
      Kρ ^ (1 / p) * eLpNorm u.1 pE dV := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top hval_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top hu2.continuous.aestronglyMeasurable,
      hpE_toReal, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ z in (H₀ : Set (SplitF n)), ‖chartCutF c r b u.1 z‖ₑ ^ p ∂μS
        ≤ ∫⁻ z in (H₀ : Set (SplitF n)),
            (Ω2.indicator (fun w ↦ ‖u.1 (φ.symm (L.symm w))‖ₑ ^ p) z) ∂μS := by
          refine setLIntegral_mono' H₀.isOpen.measurableSet fun z hz ↦ ?_
          have h1 := hcutF_val_le z hz
          by_cases hz2 : z ∈ Ω2
          · rw [Set.indicator_of_mem hz2] at h1 ⊢
            exact ENNReal.rpow_le_rpow
              (eNorm_le_iff_norm_le.mpr (by simpa only [Real.norm_eq_abs] using h1)) hp0.le
          · rw [Set.indicator_of_notMem hz2] at h1 ⊢
            have h0 : chartCutF c r b u.1 z = 0 := norm_le_zero_iff.mp h1
            simp [h0, ENNReal.zero_rpow_of_pos hp0]
      _ ≤ ∫⁻ z in Ω2, ‖u.1 (φ.symm (L.symm z))‖ₑ ^ p ∂μS :=
          (setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator hΩ2_open.measurableSet _)
      _ ≤ Kρ * ∫⁻ x, ‖u.1 x‖ₑ ^ p ∂dV := hdom_lint (fun x ↦ ‖u.1 x‖ₑ ^ p)
  have hval_memLp : MemLp (chartCutF c r b u.1) pE (μS.restrict (H₀ : Set (SplitF n))) :=
    hval_eLp.trans_lt <| ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKρ_ne_top)
      (hu2.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace u.1)).eLpNorm_lt_top
  let f1 : SplitF n → ℝ := Ω2.indicator (fun w ↦ G * |u.1 (φ.symm (L.symm w))|)
  let f2 : SplitF n → ℝ :=
    Ω2.indicator (fun w ↦ C₁ * ‖mgradient (𝓡∂ (n + 1)) u.1 (φ.symm (L.symm w))‖)
  have hf1_meas : AEStronglyMeasurable f1 (μS.restrict (H₀ : Set (SplitF n))) := by
    have hc : ContinuousOn (fun w : SplitF n ↦ G * |u.1 (φ.symm (L.symm w))|) Ω2 :=
      continuousOn_const.mul (ContinuousOn.abs <| hu2.continuous.comp_continuousOn <|
        (continuousOn_extChartAt_symm c).comp L.symm.continuous.continuousOn
          (fun w hw ↦ hU2_sub_target (hΩ2_symm ▸ mem_image_of_mem _ hw)))
    exact ((aestronglyMeasurable_indicator_iff hΩ2_open.measurableSet).mpr
      (hc.aestronglyMeasurable hΩ2_open.measurableSet)).mono_measure Measure.restrict_le_self
  have hf2_meas : AEStronglyMeasurable f2 (μS.restrict (H₀ : Set (SplitF n))) := by
    have hc : ContinuousOn (fun w : SplitF n ↦
        C₁ * ‖mgradient (𝓡∂ (n + 1)) u.1 (φ.symm (L.symm w))‖) Ω2 :=
      continuousOn_const.mul <| (continuous_norm_mgradient hu2).comp_continuousOn <|
        (continuousOn_extChartAt_symm c).comp L.symm.continuous.continuousOn
          (fun w hw ↦ hU2_sub_target (hΩ2_symm ▸ mem_image_of_mem _ hw))
    exact ((aestronglyMeasurable_indicator_iff hΩ2_open.measurableSet).mpr
      (hc.aestronglyMeasurable hΩ2_open.measurableSet)).mono_measure Measure.restrict_le_self
  have hf1_eLp : eLpNorm f1 pE (μS.restrict (H₀ : Set (SplitF n))) ≤
      Kρ ^ (1 / p) * ENNReal.ofReal G * eLpNorm u.1 pE dV := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top hf1_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top hu2.continuous.aestronglyMeasurable,
      hpE_toReal]
    have hGpow : ENNReal.ofReal G = (ENNReal.ofReal G ^ p) ^ (1 / p) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    rw [hGpow, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ z in (H₀ : Set (SplitF n)), ‖f1 z‖ₑ ^ p ∂μS
        ≤ ∫⁻ z, ‖f1 z‖ₑ ^ p ∂μS := setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in Ω2, ENNReal.ofReal G ^ p * ‖u.1 (φ.symm (L.symm z))‖ₑ ^ p ∂μS := by
          rw [← lintegral_indicator hΩ2_open.measurableSet]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz2 : z ∈ Ω2
          · simp only [f1, Set.indicator_of_mem hz2, eNorm_mul,
              ENNReal.mul_rpow_of_nonneg _ _ hp0.le, Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg hG0, abs_abs]
          · simp [f1, Set.indicator_of_notMem hz2, ENNReal.zero_rpow_of_pos hp0]
      _ = ENNReal.ofReal G ^ p * ∫⁻ z in Ω2, ‖u.1 (φ.symm (L.symm z))‖ₑ ^ p ∂μS :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal G ^ p * (Kρ * ∫⁻ x, ‖u.1 x‖ₑ ^ p ∂dV) :=
          mul_le_mul_of_nonneg_left (hdom_lint (fun x ↦ ‖u.1 x‖ₑ ^ p)) bot_le
      _ = Kρ * ENNReal.ofReal G ^ p * ∫⁻ x, ‖u.1 x‖ₑ ^ p ∂dV := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal G ^ p)]
  have hf2_eLp : eLpNorm f2 pE (μS.restrict (H₀ : Set (SplitF n))) ≤
      Kρ ^ (1 / p) * ENNReal.ofReal C₁ *
        eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u.1 x‖) pE dV := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top hf2_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpE_top
        (continuous_norm_mgradient hu2).aestronglyMeasurable, hpE_toReal]
    have hCpow : ENNReal.ofReal C₁ = (ENNReal.ofReal C₁ ^ p) ^ (1 / p) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    rw [hCpow, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ z in (H₀ : Set (SplitF n)), ‖f2 z‖ₑ ^ p ∂μS
        ≤ ∫⁻ z, ‖f2 z‖ₑ ^ p ∂μS := setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in Ω2,
            ENNReal.ofReal C₁ ^ p *
              ‖‖mgradient (𝓡∂ (n + 1)) u.1 (φ.symm (L.symm z))‖‖ₑ ^ p ∂μS := by
          rw [← lintegral_indicator hΩ2_open.measurableSet]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz2 : z ∈ Ω2
          · simp only [f2, Set.indicator_of_mem hz2, eNorm_mul,
              ENNReal.mul_rpow_of_nonneg _ _ hp0.le, Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg hC₁.le]
          · simp [f2, Set.indicator_of_notMem hz2, ENNReal.zero_rpow_of_pos hp0]
      _ = ENNReal.ofReal C₁ ^ p *
            ∫⁻ z in Ω2,
              ‖‖mgradient (𝓡∂ (n + 1)) u.1 (φ.symm (L.symm z))‖‖ₑ ^ p ∂μS :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal C₁ ^ p *
            (Kρ * ∫⁻ x, ‖‖mgradient (𝓡∂ (n + 1)) u.1 x‖‖ₑ ^ p ∂dV) :=
          mul_le_mul_of_nonneg_left
            (hdom_lint (fun x ↦ ‖‖mgradient (𝓡∂ (n + 1)) u.1 x‖‖ₑ ^ p)) bot_le
      _ = Kρ * ENNReal.ofReal C₁ ^ p *
            ∫⁻ x, ‖‖mgradient (𝓡∂ (n + 1)) u.1 x‖‖ₑ ^ p ∂dV := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal C₁ ^ p)]
  have hgrad_eLp : eLpNorm (∇ (chartCutF c r b u.1)) pE (μS.restrict (H₀ : Set (SplitF n))) ≤
      Kρ ^ (1 / p) * ENNReal.ofReal G * eLpNorm u.1 pE dV +
      Kρ ^ (1 / p) * ENNReal.ofReal C₁ *
        eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u.1 x‖) pE dV := by
    have hae : ∀ᵐ z ∂μS.restrict (H₀ : Set (SplitF n)),
        ‖∇ (chartCutF c r b u.1) z‖ ≤ ‖(f1 + f2) z‖ := by
      filter_upwards [ae_restrict_mem H₀.isOpen.measurableSet] with z hz
      refine (hcutF_grad_le z hz).trans ?_
      have hnn : 0 ≤ f1 z + f2 z :=
        add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) z)
          (Set.indicator_nonneg (fun _ _ ↦ by positivity) z)
      rw [Pi.add_apply, Real.norm_of_nonneg hnn]
      by_cases hz2 : z ∈ Ω2
      · rw [Set.indicator_of_mem hz2]
        dsimp only [f1, f2]
        rw [Set.indicator_of_mem hz2, Set.indicator_of_mem hz2]
      · rw [Set.indicator_of_notMem hz2]
        dsimp only [f1, f2]
        rw [Set.indicator_of_notMem hz2, Set.indicator_of_notMem hz2, add_zero]
    exact (eLpNorm_mono_ae hgrad_meas hae).trans
      ((eLpNorm_add_le (Fact.out : 1 ≤ pE)).trans (add_le_add hf1_eLp hf2_eLp))
  have hgrad_memLp :
      MemLp (∇ (chartCutF c r b u.1)) pE (μS.restrict (H₀ : Set (SplitF n))) := by
    refine hgrad_eLp.trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKρ_ne_top)
          ENNReal.ofReal_lt_top)
        (hu2.continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace u.1)).eLpNorm_lt_top
    · exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKρ_ne_top)
          ENNReal.ofReal_lt_top)
        ((continuous_norm_mgradient hu2).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top
  obtain ⟨U, hUv, hUg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    hcutF_contDiff hval_memLp hgrad_memLp
  refine ⟨U, hUv, ?_⟩
  let C_cut : ℝ := (Kρ ^ (1 / p)).toReal
  have hC_cut_nn : 0 ≤ C_cut := ENNReal.toReal_nonneg
  let j := ofC1Jet (n := n) (M := M) (p := p) u
  have hu_eLp_eq : (eLpNorm u.1 pE dV).toReal = ‖jetValL (n := n) (M := M) j‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (jetValL_ofC1Jet_ae (p := p) u)]
  have hg_eLp_eq : (eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u.1 x‖) pE dV).toReal =
      ‖jetGradL (n := n) (M := M) j‖ := by
    rw [Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (continuous_norm_mgradient hu2).aestronglyMeasurable
      (Lp.aestronglyMeasurable _) ?_
    filter_upwards [jetGradL_ofC1Jet_ae (p := p) u] with x hx
    rw [hx, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)]
  have hUval_le : ‖TauCeti.W1p.value U‖ ≤ C_cut * ‖j‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hUv]
    have hfin : Kρ ^ (1 / p) * eLpNorm u.1 pE dV ≠ ⊤ :=
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKρ_ne_top)
        (hu2.continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace u.1)).eLpNorm_lt_top).ne
    calc (eLpNorm (chartCutF c r b u.1) pE (μS.restrict (H₀ : Set (SplitF n)))).toReal
        ≤ (Kρ ^ (1 / p) * eLpNorm u.1 pE dV).toReal := ENNReal.toReal_mono hfin hval_eLp
      _ = C_cut * ‖jetValL (n := n) (M := M) j‖ := by rw [ENNReal.toReal_mul, hu_eLp_eq]
      _ ≤ C_cut * ‖j‖ := mul_le_mul_of_nonneg_left (norm_jetValL_le j) hC_cut_nn
  have hUgrad_le : ‖TauCeti.W1p.gradient U‖ ≤ C_cut * (G + C₁) * ‖j‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hUg]
    have hfin1 : Kρ ^ (1 / p) * ENNReal.ofReal G * eLpNorm u.1 pE dV ≠ ⊤ :=
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKρ_ne_top)
          ENNReal.ofReal_lt_top)
        (hu2.continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace u.1)).eLpNorm_lt_top).ne
    have hfin2 : Kρ ^ (1 / p) * ENNReal.ofReal C₁ *
        eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u.1 x‖) pE dV ≠ ⊤ :=
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hKρ_ne_top)
          ENNReal.ofReal_lt_top)
        ((continuous_norm_mgradient hu2).memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).eLpNorm_lt_top).ne
    calc (eLpNorm (∇ (chartCutF c r b u.1)) pE (μS.restrict (H₀ : Set (SplitF n)))).toReal
        ≤ (Kρ ^ (1 / p) * ENNReal.ofReal G * eLpNorm u.1 pE dV +
            Kρ ^ (1 / p) * ENNReal.ofReal C₁ *
              eLpNorm (fun x ↦ ‖mgradient (𝓡∂ (n + 1)) u.1 x‖) pE dV).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hgrad_eLp
      _ = C_cut * G * ‖jetValL (n := n) (M := M) j‖ +
            C_cut * C₁ * ‖jetGradL (n := n) (M := M) j‖ := by
          rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hG0,
            ENNReal.toReal_ofReal hC₁.le, hu_eLp_eq, hg_eLp_eq]
      _ ≤ C_cut * G * ‖j‖ + C_cut * C₁ * ‖j‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_jetValL_le j) (mul_nonneg hC_cut_nn hG0))
            (mul_le_mul_of_nonneg_left (norm_jetGradL_le j) (mul_nonneg hC_cut_nn hC₁.le))
      _ = C_cut * (G + C₁) * ‖j‖ := by ring
  calc ‖U‖ ≤ ‖TauCeti.W1p.value U‖ + ‖TauCeti.W1p.gradient U‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient U
    _ ≤ C_cut * ‖j‖ + C_cut * (G + C₁) * ‖j‖ := add_le_add hUval_le hUgrad_le
    _ = C_cut * (1 + G + C₁) * ‖j‖ := by ring

/-- Bounded linear chart-cutoff operator `sobolevSubmodule p →L[ℝ] W^{1,p}(H₀)` agreeing on
the inner chart half-ball with coordinate pullback of `C^1` functions. -/
private lemma exists_chart_cutoff_clm {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (c : M) {C₁ r : ℝ} (hC₁ : 0 < C₁) (hr : 0 < r)
    (hball_sub : ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩ range (𝓡∂ (n + 1)) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target)
    (hgrad_bound : ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩
        range (𝓡∂ (n + 1)),
      ∀ f : M → ℝ, ‖fderiv ℝ (f ∘ (extChartAt (𝓡∂ (n + 1)) c).symm) y‖ ≤
        C₁ * ‖mgradient (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) c).symm y)‖)
    (hρ_low : ∀ y ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r) ∩
        range (𝓡∂ (n + 1)),
      TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c c / 2 <
        TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) c
          ((extChartAt (𝓡∂ (n + 1)) c).symm y)) :
    ∃ T_c : sobolevSubmodule (n := n) (M := M) p →L[ℝ]
        TauCeti.W1p (volume : Measure (SplitF n))
          (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0) (ENNReal.ofReal p),
      ∀ u : c1Submodule n M,
        TauCeti.W1p.value (T_c (ofC1ToW (n := n) (M := M) (p := p) u))
          =ᵐ[(volume : Measure (SplitF n)).restrict
            (halfSpaceSplitEquiv n '' (ball (extChartAt (𝓡∂ (n + 1)) c c) r ∩
              {y : ModelE n | 0 < y 0}))]
        fun z ↦ u.1 ((extChartAt (𝓡∂ (n + 1)) c).symm ((halfSpaceSplitEquiv n).symm z)) := by
  let φ := extChartAt (𝓡∂ (n + 1)) c
  let L := halfSpaceSplitEquiv n
  let y₀ := φ c
  let H₀ : Opens (SplitF n) := TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0
  let μS : Measure (SplitF n) := volume
  let U_c : Set (ModelE n) := ball y₀ r ∩ {y : ModelE n | 0 < y 0}
  have hH_open : IsOpen ({y : ModelE n | 0 < y 0}) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  let Ω : Set (SplitF n) := L '' U_c
  have hΩ_open : IsOpen Ω := L.toHomeomorph.isOpenMap U_c (isOpen_ball.inter hH_open)
  have hΩ_symm : L.symm '' Ω = U_c := by
    ext y; simp only [Ω, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
    · intro hy; exact ⟨L y, ⟨y, hy, rfl⟩, L.symm_apply_apply y⟩
  have hΩ_sub_H0 : Ω ⊆ (H₀ : Set (SplitF n)) := by
    rintro _ ⟨y, ⟨_, hy0⟩, rfl⟩
    exact (halfSpaceSplitEquiv_mem_normalHalfSpace n y).mpr hy0
  let b : ContDiffBump y₀ := ⟨r, 3 * r / 2, hr, by linarith⟩
  obtain ⟨G, hG0, hG⟩ := contDiffBump_fderiv_bdd b
  obtain ⟨Kρ, hKρ_ne_top, hdom_lint⟩ := chart_dom_lint c hball_sub hρ_low
  have hcut_w1p (u : c1Submodule n M) :=
    exists_chart_cutoff_w1p_of_c1 hp c hC₁ hr hG0 b rfl hG hball_sub hgrad_bound
      hKρ_ne_top hdom_lint u
  choose T₀ hT₀v hT₀norm using hcut_w1p
  let T₀ₗ : c1Submodule n M →ₗ[ℝ] TauCeti.W1p μS H₀ (ENNReal.ofReal p) :=
    { toFun := T₀
      map_add' u v := TauCeti.W1p.ext_value <| Lp.ext <| by
        have hadd : TauCeti.W1p.value (T₀ u + T₀ v) =
            TauCeti.W1p.value (T₀ u) + TauCeti.W1p.value (T₀ v) := by
          simpa only [TauCeti.W1p.valueL_apply] using
            map_add (TauCeti.W1p.valueL (mu := μS) (Omega := H₀) (p := ENNReal.ofReal p))
              (T₀ u) (T₀ v)
        rw [hadd]
        filter_upwards [hT₀v (u + v), Lp.coeFn_add (TauCeti.W1p.value (T₀ u))
          (TauCeti.W1p.value (T₀ v)), hT₀v u, hT₀v v] with z h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, chartCutF, chartCutF, chartCutF,
          chartCutE, chartCutE, chartCutE]
        by_cases hzb : (halfSpaceSplitEquiv n).symm z ∈
            ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r)
        · simp only [Set.indicator_of_mem hzb, Submodule.coe_add, Pi.add_apply, mul_add]
        · simp only [Set.indicator_of_notMem hzb, add_zero]
      map_smul' a u := TauCeti.W1p.ext_value <| Lp.ext <| by
        have hsmul : TauCeti.W1p.value (a • T₀ u) = a • TauCeti.W1p.value (T₀ u) := by
          simpa only [TauCeti.W1p.valueL_apply] using
            map_smul (TauCeti.W1p.valueL (mu := μS) (Omega := H₀) (p := ENNReal.ofReal p))
              a (T₀ u)
        rw [RingHom.id_apply, hsmul]
        filter_upwards [hT₀v (a • u), Lp.coeFn_smul a (TauCeti.W1p.value (T₀ u)), hT₀v u]
          with z h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, chartCutF, chartCutF, chartCutE, chartCutE]
        by_cases hzb : (halfSpaceSplitEquiv n).symm z ∈
            ball (extChartAt (𝓡∂ (n + 1)) c c) (2 * r)
        · simp only [Set.indicator_of_mem hzb, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [Set.indicator_of_notMem hzb, mul_zero] }
  have hT₀_bdd : ∃ A : ℝ, ∀ u : c1Submodule n M,
      ‖T₀ₗ u‖ ≤ A * ‖ofC1ToW (n := n) (M := M) (p := p) u‖ :=
    ⟨(Kρ ^ (1 / p)).toReal * (1 + G + C₁), fun u ↦ by
      change ‖T₀ u‖ ≤ _ * ‖(ofC1ToW (n := n) (M := M) (p := p) u).1‖
      rw [ofC1ToW_coe]
      exact hT₀norm u⟩
  let T_c :
      sobolevSubmodule (n := n) (M := M) p →L[ℝ] TauCeti.W1p μS H₀ (ENNReal.ofReal p) :=
    T₀ₗ.extendOfNorm (ofC1ToW (n := n) (M := M) (p := p))
  have hT_c_eq (u : c1Submodule n M) : T_c (ofC1ToW (n := n) (M := M) (p := p) u) = T₀ u :=
    LinearMap.extendOfNorm_eq (denseRange_ofC1ToW (n := n) (M := M) (p := p)) hT₀_bdd u
  refine ⟨T_c, fun u ↦ ?_⟩
  rw [hT_c_eq u]
  have hres := (hT₀v u).filter_mono (ae_mono (Measure.restrict_mono hΩ_sub_H0 le_rfl))
  filter_upwards [hres, ae_restrict_mem hΩ_open.measurableSet] with z hz hzΩ
  rw [hz, chartCutF, chartCutE]
  have hyU : L.symm z ∈ U_c := hΩ_symm ▸ mem_image_of_mem _ hzΩ
  have hyb : L.symm z ∈ ball y₀ (2 * r) := ball_subset_ball (by linarith) hyU.1
  have hbr : L.symm z ∈ closedBall y₀ b.rIn := ball_subset_closedBall hyU.1
  rw [Set.indicator_of_mem hyb, b.one_of_mem_closedBall hbr, one_mul]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [CompactSpace M]
  [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [MeasurableSpace M] [BorelSpace M] in
private lemma value_restrict_extendByReflectionL_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (SplitF n)}
    (hΩ : (Ω : Set (SplitF n)) ⊆
      (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 : Set (SplitF n)))
    (v : TauCeti.W1p (volume : Measure (SplitF n))
      (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0) (ENNReal.ofReal p)) :
    (TauCeti.W1p.valueL (mu := (volume : Measure (SplitF n))) (Omega := Ω)
        (p := ENNReal.ofReal p))
      (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.extendByReflectionL (E := EuclideanSpace ℝ (Fin n))
          (p := ENNReal.ofReal p) 0 v))
      =ᵐ[(volume : Measure (SplitF n)).restrict (Ω : Set (SplitF n))]
    TauCeti.W1p.value v := by
  let w := TauCeti.W1p.extendByReflectionL (E := EuclideanSpace ℝ (Fin n))
    (p := ENNReal.ofReal p) 0 v
  rw [TauCeti.W1p.valueL_apply]
  have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) w
  have h2 := TauCeti.W1p.value_restrictL_ae
    (show TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 ≤ ⊤ from le_top) w
  rw [TauCeti.W1p.restrictL_extendByReflectionL (E := EuclideanSpace ℝ (Fin n)) 0 v] at h2
  exact h1.trans (h2.symm.filter_mono (ae_mono (Measure.restrict_mono hΩ le_rfl)))

/-- Local compactness in a chart (uniformly covering interior and boundary points): every point `c`
has an open neighborhood `V` on which restriction of values `W^{1,p}(M) → L^p(V, dV)` is a compact
operator. -/
private lemma exists_nhds_isCompactOperator_restrict_jetValL {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (c : M) :
    ∃ V : Set M, IsOpen V ∧ c ∈ V ∧
      IsCompactOperator (restrictValL (n := n) (M := M) p V) := by
  obtain ⟨C₁, hC₁, r, hr, hball_sub, hbounds⟩ :=
    exists_chart_halfBall_bounds (I := 𝓡∂ (n + 1)) (M := M) c
  let dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  let pE := ENNReal.ofReal p
  let φ := extChartAt (𝓡∂ (n + 1)) c
  let L := halfSpaceSplitEquiv n
  let y₀ := φ c
  let U_c : Set (ModelE n) := ball y₀ r ∩ {y : ModelE n | 0 < y 0}
  have hH_open : IsOpen ({y : ModelE n | 0 < y 0}) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hU_open : IsOpen U_c := isOpen_ball.inter hH_open
  let Ω_c : Opens (SplitF n) := ⟨L '' U_c, L.toHomeomorph.isOpenMap U_c hU_open⟩
  have hΩ_sub_H0 : (Ω_c : Set (SplitF n)) ⊆
      (TauCeti.normalHalfSpace (E := EuclideanSpace ℝ (Fin n)) 0 : Set (SplitF n)) := by
    rintro _ ⟨y, ⟨_, hy0⟩, rfl⟩
    exact (halfSpaceSplitEquiv_mem_normalHalfSpace n y).mpr hy0
  let V_c : Set M := φ.source ∩ φ ⁻¹' ball y₀ r
  let V_c0 : Set M :=
    φ.source ∩ (L.toContinuousLinearEquiv ∘ φ) ⁻¹' (Ω_c : Set (SplitF n))
  have hV_open : IsOpen V_c := isOpen_extChartAt_preimage' c isOpen_ball
  have hcV : c ∈ V_c := ⟨mem_extChartAt_source c, mem_ball_self hr⟩
  have hV0_eq : V_c0 = φ.source ∩ φ ⁻¹' U_c := (chart_halfBall_restrict_eq (n := n) c r).1
  have hdV_res_eq : dV.restrict V_c = dV.restrict V_c0 :=
    (chart_halfBall_restrict_eq (n := n) c r).2
  have hV0_open : IsOpen V_c0 := hV0_eq ▸ isOpen_extChartAt_preimage' c hU_open
  have hV0_sub_V : V_c0 ⊆ V_c :=
    hV0_eq ▸ inter_subset_inter_right _ (preimage_mono inter_subset_left)
  obtain ⟨T_c, hT_c_ae⟩ := exists_chart_cutoff_clm hp c hC₁ hr hball_sub
    (fun y hy ↦ (hbounds y hy).1) (fun y hy ↦ (hbounds y hy).2.1)
  obtain ⟨chartFwd, hchartFwd_eq, hchartFwd_meas, K_fwd, hK_fwd_ne_top, hmap_fwd⟩ :=
    chart_map_fwd_le c hr hball_sub (fun y hy ↦ (hbounds y hy).2.2)
  have hΩ_cpt : IsCompact (closure (Ω_c : Set (SplitF n))) := by
    have hbdd : IsBounded (Ω_c : Set (SplitF n)) := by
      refine (isBounded_ball (x := L y₀) (r := r)).subset ?_
      rintro _ ⟨y, ⟨hyb, _⟩, rfl⟩
      simpa [L.dist_map] using hyb
    exact hbdd.isCompact_closure
  let valExt :=
    ((TauCeti.W1p.valueL (mu := (volume : Measure (SplitF n))) (Omega := Ω_c) (p := pE)).comp
      (TauCeti.W1p.restrictL (le_top : Ω_c ≤ ⊤))).comp
      ((TauCeti.W1p.extendByReflectionL (E := EuclideanSpace ℝ (Fin n)) (p := pE) 0).comp T_c)
  have hcomp_loc : IsCompactOperator valExt :=
    (TauCeti.W1p.isCompactOperator_valueL_restrictL hΩ_cpt (subset_univ _)).comp_clm _
  let Q_c : Lp ℝ pE ((volume : Measure (SplitF n)).restrict (Ω_c : Set (SplitF n))) →L[ℝ]
      Lp ℝ pE (dV.restrict V_c) :=
    (Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by rw [one_smul, hdV_res_eq]; exact le_rfl)).comp
      (Lp.compOfMapLeSmul ℝ hchartFwd_meas hK_fwd_ne_top hmap_fwd)
  have hR_eq : Q_c.comp valExt = restrictValL (n := n) (M := M) p V_c := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    refine (denseRange_ofC1ToW (n := n) (M := M) (p := p)).induction_on w
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) ?_
    intro u
    apply Lp.ext
    have hLhs_val : valExt (ofC1ToW (n := n) (M := M) (p := p) u)
        =ᵐ[(volume : Measure (SplitF n)).restrict (Ω_c : Set (SplitF n))]
        fun z ↦ u.1 (φ.symm (L.symm z)) :=
      (value_restrict_extendByReflectionL_ae hΩ_sub_H0
        (T_c (ofC1ToW (n := n) (M := M) (p := p) u))).trans (hT_c_ae u)
    have hqmp := QuasiMeasurePreserving.of_map_le_smul hchartFwd_meas hmap_fwd
    have hLhs_ae :
        (Q_c (valExt (ofC1ToW (n := n) (M := M) (p := p) u))) =ᵐ[dV.restrict V_c0] u.1 := by
      have hq1 := (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
        (by rw [one_smul, hdV_res_eq]; exact le_rfl)
        (Lp.compOfMapLeSmul ℝ hchartFwd_meas hK_fwd_ne_top hmap_fwd
          (valExt (ofC1ToW (n := n) (M := M) (p := p) u)))).filter_mono
        (ae_mono hdV_res_eq.ge)
      filter_upwards [hq1, Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (p := pE) hchartFwd_meas hK_fwd_ne_top
          hmap_fwd (valExt (ofC1ToW (n := n) (M := M) (p := p) u)),
        hqmp.ae_eq_comp hLhs_val, ae_restrict_mem hV0_open.measurableSet]
        with x h1 h2 h3 hxV
      simp only [Q_c, ContinuousLinearMap.comp_apply] at h1 ⊢
      rw [h1, h2]
      simp only [Function.comp_apply] at h3 ⊢
      rw [h3, hchartFwd_eq x hxV, L.symm_apply_apply, φ.left_inv (hV0_sub_V hxV).1]
    have hRhs_ae :
        restrictValL (n := n) (M := M) p V_c (ofC1ToW (n := n) (M := M) (p := p) u)
          =ᵐ[dV.restrict V_c0] u.1 := by
      have hrv : restrictValL (n := n) (M := M) p V_c (ofC1ToW (n := n) (M := M) (p := p) u) =
          Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
            (μ := dV.restrict V_c) (ν := dV) (c := 1) (by simp)
            (by simpa only [one_smul] using Measure.restrict_le_self)
            (jetValL (n := n) (M := M) (p := p) (ofC1Jet (p := p) u)) := by
        simp only [restrictValL, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
          Submodule.coe_subtype, ofC1ToW_coe]
      rw [hrv]
      have hr1 := (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
        (μ := dV.restrict V_c) (ν := dV) (c := 1) (by simp)
        (by simpa only [one_smul] using Measure.restrict_le_self)
        (jetValL (n := n) (M := M) (p := p) (ofC1Jet (p := p) u))).filter_mono
        (ae_mono hdV_res_eq.ge)
      exact hr1.trans
        ((jetValL_ofC1Jet_ae (p := p) u).filter_mono (ae_mono Measure.restrict_le_self))
    exact (hLhs_ae.trans hRhs_ae.symm).filter_mono (ae_mono hdV_res_eq.le)
  refine ⟨V_c, hV_open, hcV, ?_⟩
  rw [← hR_eq]
  exact hcomp_loc.clm_comp Q_c

/-- Global Rellich–Kondrachov sequential compactness on compact `M`: every bounded sequence in
`sobolevSubmodule p` has a subsequence whose value component converges strongly in `L^p(M, dV)`. -/
private lemma exists_subseq_tendsto_jetValL_of_bounded {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {wSeq : ℕ → sobolevSubmodule (n := n) (M := M) p}
    {R : ℝ} (hbdd : ∀ k, ‖wSeq k‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ u : Lp ℝ (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M),
        Tendsto (fun k ↦ jetValL (n := n) (M := M) (wSeq (φ k)).1) atTop (𝓝 u) := by
  classical
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  choose V hV_open hcV hV_cpt using
    exists_nhds_isCompactOperator_restrict_jetValL (n := n) (M := M) hp
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hcV x⟩)
  let resL (c : M) : Lp ℝ pE dV →L[ℝ] Lp ℝ pE (dV.restrict (V c)) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_le_self)
  have hsub_fin : ∀ t : Finset M,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ c ∈ t, ∃ f : Lp ℝ pE (dV.restrict (V c)),
          Tendsto (fun k ↦ resL c (jetValL (n := n) (M := M) (wSeq (φ k)).1))
            atTop (𝓝 f) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a t hat ih =>
      obtain ⟨φ₁, hφ₁, hconv₁⟩ := ih
      have hK : IsCompact (closure (restrictValL (n := n) (M := M) p (V a) ''
          closedBall 0 (max R 1))) :=
        (hV_cpt a).isCompact_closure_image_closedBall (max R 1)
      have hmem (k : ℕ) : restrictValL (n := n) (M := M) p (V a) (wSeq (φ₁ k)) ∈
          closure (restrictValL (n := n) (M := M) p (V a) '' closedBall 0 (max R 1)) :=
        subset_closure ⟨wSeq (φ₁ k),
          mem_closedBall_zero_iff.mpr ((hbdd (φ₁ k)).trans (le_max_left R 1)), rfl⟩
      obtain ⟨fa, _, ψ, hψ, hconv_a⟩ := hK.isSeqCompact hmem
      refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, fun c hc ↦ ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hct
      · exact ⟨fa, hconv_a⟩
      · obtain ⟨fc, hfc⟩ := hconv₁ c hct
        exact ⟨fc, hfc.comp hψ.tendsto_atTop⟩
  obtain ⟨φ, hφ, hconv_s⟩ := hsub_fin s
  have hcauchy : CauchySeq (fun k ↦ jetValL (n := n) (M := M) (wSeq (φ k)).1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · refine ⟨0, fun k _ l _ ↦ ?_⟩
      have hM_empty : (univ : Set M) = ∅ := subset_empty_iff.mp (by simpa using hs_cov)
      have hdV0 : TauCeti.riemannianVolume (𝓡∂ (n + 1)) M = 0 := by
        rw [← Measure.measure_univ_eq_zero, hM_empty, measure_empty]
      have hzero : ∀ g : M → ℝ,
          eLpNorm g (ENNReal.ofReal p) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) = 0 :=
        fun g ↦ by rw [hdV0, eLpNorm_measure_zero]
      have hdist0 : dist (jetValL (n := n) (M := M) (wSeq (φ k)).1)
          (jetValL (n := n) (M := M) (wSeq (φ l)).1) = 0 := by
        rw [dist_eq_norm, Lp.norm_def, hzero, ENNReal.toReal_zero]
      linarith
    · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hsne.card_pos
      have hδ_pos : 0 < ε / (s.card : ℝ) ^ (1 / p) :=
        div_pos hε (Real.rpow_pos_of_pos hcard_pos _)
      have hN_each : ∀ c ∈ s, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
          dist (resL c (jetValL (n := n) (M := M) (wSeq (φ k)).1))
            (resL c (jetValL (n := n) (M := M) (wSeq (φ l)).1)) <
            ε / (s.card : ℝ) ^ (1 / p) := fun c hc ↦ by
        obtain ⟨fc, hfc⟩ := hconv_s c hc
        exact Metric.cauchySeq_iff.mp hfc.cauchySeq _ hδ_pos
      choose N hN using hN_each
      let Nmax : ℕ := s.attach.sup fun c ↦ N c.1 c.2
      refine ⟨Nmax, fun k hk l hl ↦ ?_⟩
      set f : Lp ℝ pE dV :=
        jetValL (n := n) (M := M) (wSeq (φ k)).1 - jetValL (n := n) (M := M) (wSeq (φ l)).1
      have hpow_le : ‖f‖ ^ p ≤ ∑ c ∈ s, ‖resL c f‖ ^ p := by
        have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top f
        rw [ENNReal.toReal_ofReal hp0.le] at h1
        rw [← h1]
        have hf_int : Integrable (fun x ↦ ‖f x‖ ^ p) dV := by
          simpa only [pE, ENNReal.toReal_ofReal hp0.le] using
            (Lp.memLp f).integrable_norm_rpow hpE0 ENNReal.ofReal_ne_top
        have hterm_eq (c : M) :
            ‖resL c f‖ ^ p = ∫ x in V c, ‖f x‖ ^ p ∂dV := by
          have hc := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top (resL c f)
          rw [ENNReal.toReal_ofReal hp0.le] at hc
          rw [← hc]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
            (by simpa only [one_smul] using Measure.restrict_le_self) f] with x hx
          rw [hx]
        simp_rw [hterm_eq]
        have hbiUnion : ∀ t : Finset M,
            ∫⁻ x in ⋃ c ∈ t, V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV ≤
              ∑ c ∈ t, ∫⁻ x in V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
            exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
        have hlint_le : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂dV ≤
            ∑ c ∈ s, ∫⁻ x in V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV := by
          calc ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂dV
              = ∫⁻ x in (univ : Set M), ENNReal.ofReal (‖f x‖ ^ p) ∂dV := by simp
            _ ≤ ∫⁻ x in ⋃ c ∈ s, V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV :=
                lintegral_mono_set hs_cov
            _ ≤ ∑ c ∈ s, ∫⁻ x in V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV := hbiUnion s
        rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦
            integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
          ofReal_integral_eq_lintegral_ofReal hf_int
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
            integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
        refine hlint_le.trans_eq (Finset.sum_congr rfl fun c _ ↦ ?_)
        exact (ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)).symm
      have hsum_lt : ∑ c ∈ s, ‖resL c f‖ ^ p < ε ^ p := by
        calc ∑ c ∈ s, ‖resL c f‖ ^ p
            < ∑ _c ∈ s, (ε / (s.card : ℝ) ^ (1 / p)) ^ p := by
              refine Finset.sum_lt_sum_of_nonempty hsne fun c hc ↦ ?_
              have hkc : N c hc ≤ k :=
                (Finset.le_sup (f := fun x : {x // x ∈ s} ↦ N x.1 x.2)
                  (Finset.mem_attach s ⟨c, hc⟩)).trans hk
              have hlc : N c hc ≤ l :=
                (Finset.le_sup (f := fun x : {x // x ∈ s} ↦ N x.1 x.2)
                  (Finset.mem_attach s ⟨c, hc⟩)).trans hl
              have hd := hN c hc k hkc l hlc
              rw [dist_eq_norm, ← map_sub] at hd
              exact Real.rpow_lt_rpow (norm_nonneg _) hd hp0
          _ = (s.card : ℝ) * (ε / (s.card : ℝ) ^ (1 / p)) ^ p := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ε ^ p := by
              rw [Real.div_rpow hε.le (Real.rpow_nonneg hcard_pos.le _),
                one_div, Real.rpow_inv_rpow hcard_pos.le hp0.ne',
                mul_div_cancel₀ _ hcard_pos.ne']
      have hnorm_lt : ‖f‖ < ε := by
        have hlt := hpow_le.trans_lt hsum_lt
        have := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg f) p) hlt (inv_pos.mpr hp0)
        rwa [Real.rpow_rpow_inv (norm_nonneg f) hp0.ne',
          Real.rpow_rpow_inv hε.le hp0.ne'] at this
      simpa only [f, dist_eq_norm] using hnorm_lt
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨φ, hφ, u, hu⟩

/-- **Rellich–Kondrachov compactness and weak energy lower semicontinuity on compact manifolds
with boundary**: any `W^{1,p}`-bounded sequence (`1 < p`) whose `p`-Dirichlet energy converges to
`L` admits a subsequence converging strongly in `L^p(M, dV)` to a `W^{1,p}` pair `(u, g)` with
`∫ ‖g‖ ^ p dV ≤ L`. -/
theorem exists_subseq_strongLp_and_energy_lsc_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace (𝓡∂ (n + 1)) x}
    (hW : ∀ k, HasWeakMGradientLp (𝓡∂ (n + 1)) p (uSeq k) (gSeq k))
    {C : ℝ}
    (hbdd_u : ∀ k, ∫ x, |uSeq k x| ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤ C)
    (hbdd_g : ∀ k, ∫ x, ‖gSeq k x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤ C)
    {L : ℝ}
    (hL : Tendsto (fun k ↦ ∫ x, ‖gSeq k x‖ ^ p
      ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 L)) :
    ∃ (u : M → ℝ) (g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (φ : ℕ → ℕ),
      StrictMono φ ∧
      HasWeakMGradientLp (𝓡∂ (n + 1)) p u g ∧
      Tendsto (fun k ↦ ∫ x, |uSeq (φ k) x - u x| ^ p
        ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M)) atTop (𝓝 0) ∧
      ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) ≤ L := by
  let _ := fact_one_le_ofReal hp
  set dV := TauCeti.riemannianVolume (𝓡∂ (n + 1)) M
  set pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE0 : pE ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE1 : (1 : ℝ≥0∞) < pE := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  choose wSeq hwv hwg using fun k ↦
    exists_mem_sobolevSubmodule_of_hasWeakMGradientLp (n := n) (M := M) hp (hW k)
  have hval_pow (k : ℕ) :
      ‖jetValL (n := n) (M := M) (wSeq k).1‖ ^ p = ∫ x, |uSeq k x| ^ p ∂dV := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
      (jetValL (n := n) (M := M) (wSeq k).1)
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hwv k] with x hx
    rw [hx, Real.norm_eq_abs]
  have hgrad_pow (k : ℕ) :
      ‖jetGradL (n := n) (M := M) (wSeq k).1‖ ^ p = ∫ x, ‖gSeq k x‖ ^ p ∂dV := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
      (jetGradL (n := n) (M := M) (wSeq k).1)
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [hwg k] with x hx
    rw [hx, LinearIsometryEquiv.norm_map]
  set R : ℝ := 2 * (max C 0) ^ (1 / p)
  have hbdd_w (k : ℕ) : ‖wSeq k‖ ≤ R := by
    have hv_le : ‖jetValL (n := n) (M := M) (wSeq k).1‖ ≤ (max C 0) ^ (1 / p) := by
      have h1 : ‖jetValL (n := n) (M := M) (wSeq k).1‖ ^ p ≤ max C 0 :=
        (hval_pow k).le.trans ((hbdd_u k).trans (le_max_left C 0))
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h1
        (by positivity : 0 ≤ 1 / p)
      have h3 : (‖jetValL (n := n) (M := M) (wSeq k).1‖ ^ p) ^ (1 / p) =
          ‖jetValL (n := n) (M := M) (wSeq k).1‖ := by
        rw [one_div]; exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
      rwa [h3] at h2
    have hg_le : ‖jetGradL (n := n) (M := M) (wSeq k).1‖ ≤ (max C 0) ^ (1 / p) := by
      have h1 : ‖jetGradL (n := n) (M := M) (wSeq k).1‖ ^ p ≤ max C 0 :=
        (hgrad_pow k).le.trans ((hbdd_g k).trans (le_max_left C 0))
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h1
        (by positivity : 0 ≤ 1 / p)
      have h3 : (‖jetGradL (n := n) (M := M) (wSeq k).1‖ ^ p) ^ (1 / p) =
          ‖jetGradL (n := n) (M := M) (wSeq k).1‖ := by
        rw [one_div]; exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
      rwa [h3] at h2
    calc ‖wSeq k‖ = ‖(wSeq k).1‖ := rfl
      _ ≤ ‖jetValL (n := n) (M := M) (wSeq k).1‖ +
            ‖jetGradL (n := n) (M := M) (wSeq k).1‖ :=
          norm_le_norm_jetValL_add_norm_jetGradL _
      _ ≤ (max C 0) ^ (1 / p) + (max C 0) ^ (1 / p) := add_le_add hv_le hg_le
      _ = R := by ring
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (AmbientJet (n := n) (M := M) p)) :=
    Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ)
      (E := TauCeti.Sobolev1Jet (ModelE n)) (μ := dV) (p := pE) hpE1 ENNReal.ofReal_ne_top
  have hwball_cpt :
      IsCompact (toWeakSpace ℝ (AmbientJet (n := n) (M := M) p) '' closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  have hwball_seq :
      IsSeqCompact (toWeakSpace ℝ (AmbientJet (n := n) (M := M) p) '' closedBall 0 R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hwball_cpt
  obtain ⟨_, ⟨w_lim, _, rfl⟩, ψ₁, hψ₁, hweak⟩ := hwball_seq
    (x := fun k ↦ toWeakSpace ℝ (AmbientJet (n := n) (M := M) p) (wSeq k).1)
    (fun k ↦ ⟨(wSeq k).1, mem_closedBall_zero_iff.mpr (hbdd_w k), rfl⟩)
  have hw_mem : w_lim ∈ sobolevSubmodule (n := n) (M := M) p := by
    have hclosed_weak : IsClosed (toWeakSpace ℝ (AmbientJet (n := n) (M := M) p) ''
        (sobolevSubmodule (n := n) (M := M) p : Set (AmbientJet (n := n) (M := M) p))) := by
      rw [← (isClosed_sobolevSubmodule (n := n) (M := M) (p := p)).closure_eq,
        (sobolevSubmodule (n := n) (M := M) p).convex.toWeakSpace_closure ℝ]
      exact isClosed_closure
    have hmem_img : toWeakSpace ℝ (AmbientJet (n := n) (M := M) p) w_lim ∈
        toWeakSpace ℝ (AmbientJet (n := n) (M := M) p) ''
          (sobolevSubmodule (n := n) (M := M) p : Set (AmbientJet (n := n) (M := M) p)) :=
      hclosed_weak.mem_of_tendsto hweak (Eventually.of_forall fun k ↦
        mem_image_of_mem _ (wSeq (ψ₁ k)).2)
    exact ((toWeakSpace ℝ _).injective.mem_set_image).mp hmem_img
  let w : sobolevSubmodule (n := n) (M := M) p := ⟨w_lim, hw_mem⟩
  obtain ⟨ψ₂, hψ₂, u_lp, hu_strong⟩ := exists_subseq_tendsto_jetValL_of_bounded hp
    (wSeq := fun k ↦ wSeq (ψ₁ k)) (fun k ↦ hbdd_w (ψ₁ k))
  let φ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hφ : StrictMono φ := hψ₁.comp hψ₂
  have hweak' : Tendsto (fun k ↦ toWeakSpace ℝ (AmbientJet (n := n) (M := M) p) (wSeq (φ k)).1)
      atTop (𝓝 (toWeakSpace ℝ (AmbientJet (n := n) (M := M) p) w.1)) :=
    hweak.comp hψ₂.tendsto_atTop
  have hval_eq : jetValL (n := n) (M := M) w.1 = u_lp := by
    by_contra hne
    obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ :=
      exists_dual_vector'' ℝ (jetValL (n := n) (M := M) w.1 - u_lp)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ_apply
    have h1 : Tendsto (fun k ↦ ℓ (jetValL (n := n) (M := M) (wSeq (φ k)).1))
        atTop (𝓝 (ℓ (jetValL (n := n) (M := M) w.1))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak'
        (ℓ.comp (jetValL (n := n) (M := M) (p := p)))
    have h2 : Tendsto (fun k ↦ ℓ (jetValL (n := n) (M := M) (wSeq (φ k)).1))
        atTop (𝓝 (ℓ u_lp)) :=
      (ℓ.continuous.tendsto u_lp).comp hu_strong
    have heq := tendsto_nhds_unique h1 h2
    have h0 : ‖jetValL (n := n) (M := M) w.1 - u_lp‖ = 0 := by
      rw [← hℓ_apply, map_sub, heq, sub_self]
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp h0))
  have hL_nn : 0 ≤ L :=
    ge_of_tendsto' hL fun k ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hlsc_norm : ‖jetGradL (n := n) (M := M) w.1‖ ≤ L ^ (1 / p) := by
    obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ :=
      exists_dual_vector'' ℝ (jetGradL (n := n) (M := M) w.1)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ_apply
    have h1 : Tendsto (fun k ↦ ℓ (jetGradL (n := n) (M := M) (wSeq (φ k)).1))
        atTop (𝓝 ‖jetGradL (n := n) (M := M) w.1‖) := by
      rw [← hℓ_apply]
      exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak'
        (ℓ.comp (jetGradL (n := n) (M := M) (p := p)))
    have h2 : Tendsto (fun k ↦ ‖jetGradL (n := n) (M := M) (wSeq (φ k)).1‖)
        atTop (𝓝 (L ^ (1 / p))) := by
      have hLsub := hL.comp hφ.tendsto_atTop
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) L :=
        continuousAt_id.rpow_const (Or.inr (by positivity))
      refine (hcont.tendsto.comp hLsub).congr fun k ↦ ?_
      simp only [Function.comp_apply, ← hgrad_pow (φ k), one_div]
      exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
    refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ ?_)
    calc ℓ (jetGradL (n := n) (M := M) (wSeq (φ k)).1)
        ≤ |ℓ (jetGradL (n := n) (M := M) (wSeq (φ k)).1)| := le_abs_self _
      _ = ‖ℓ (jetGradL (n := n) (M := M) (wSeq (φ k)).1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖jetGradL (n := n) (M := M) (wSeq (φ k)).1‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖jetGradL (n := n) (M := M) (wSeq (φ k)).1‖ :=
          mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
      _ = ‖jetGradL (n := n) (M := M) (wSeq (φ k)).1‖ := one_mul _
  let u : M → ℝ := jetValL (n := n) (M := M) w.1
  let g : (x : M) → TangentSpace (𝓡∂ (n + 1)) x :=
    fun x ↦ (borelFrame (n := n) (M := M) x).symm (jetGradL (n := n) (M := M) w.1 x)
  have hwg_lim : HasWeakMGradientLp (𝓡∂ (n + 1)) p u g := by
    refine hasWeakMGradientLp_of_mem_sobolevSubmodule hp w EventuallyEq.rfl ?_
    exact Eventually.of_forall fun x ↦ by simp [g]
  have hu_conv_int : Tendsto (fun k ↦ ∫ x, |uSeq (φ k) x - u x| ^ p ∂dV) atTop (𝓝 0) := by
    have hpow (k : ℕ) : ∫ x, |uSeq (φ k) x - u x| ^ p ∂dV =
        ‖jetValL (n := n) (M := M) (wSeq (φ k)).1 - jetValL (n := n) (M := M) w.1‖ ^ p := by
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
        (jetValL (n := n) (M := M) (wSeq (φ k)).1 - jetValL (n := n) (M := M) w.1)
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (jetValL (n := n) (M := M) (wSeq (φ k)).1)
          (jetValL (n := n) (M := M) w.1), hwv (φ k)] with x hs hx
      rw [hs, Pi.sub_apply, hx, Real.norm_eq_abs]
    simp_rw [hpow]
    have hdiff : Tendsto (fun k ↦ ‖jetValL (n := n) (M := M) (wSeq (φ k)).1 -
        jetValL (n := n) (M := M) w.1‖) atTop (𝓝 0) := by
      rw [hval_eq]
      exact tendsto_iff_norm_sub_tendsto_zero.mp hu_strong
    simpa [Real.zero_rpow hp0.ne'] using hdiff.rpow_const (Or.inr hp0.le)
  have hg_energy : ∫ x, ‖g x‖ ^ p ∂dV ≤ L := by
    have heq : ∫ x, ‖g x‖ ^ p ∂dV = ‖jetGradL (n := n) (M := M) w.1‖ ^ p := by
      have h1 := Lp.integral_norm_rpow_eq_norm_rpow hpE0 ENNReal.ofReal_ne_top
        (jetGradL (n := n) (M := M) w.1)
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [g]
    rw [heq]
    calc ‖jetGradL (n := n) (M := M) w.1‖ ^ p ≤ (L ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hlsc_norm hp0.le
      _ = L := by rw [one_div]; exact Real.rpow_inv_rpow hL_nn hp0.ne'
  exact ⟨u, g, φ, hφ, hwg_lim, hu_conv_int, hg_energy⟩

end RellichCompactness

end TauCeti.Manifold
