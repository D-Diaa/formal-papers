/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicDirichlet.DoublePenalizedLimit
public import PaperLib.Probability.BrownianMotion.BesselProcess

import PaperLib.Analysis.ParabolicDirichlet.ForwardPathChain
import PaperLib.Analysis.ParabolicDirichlet.WholeSpaceKernel
import PaperLib.Probability.SDE.PenalizedFeynmanKac
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Killed Parabolic Diffusions, Dirichlet Fundamental Solutions, and Positive Transition Densities

This module formalizes filtered multidimensional Itô drift-diffusions
$\mathrm{d}X_t = b(t, X_t)\,\mathrm{d}t + \mathrm{d}B_t$, connects the double-penalized
parabolic Dirichlet fundamental solution `TauCeti.PDE.parabolicDirichletKernel` directly to
forward-path and convex-slice strict positivity, proves the Friedman–Ikeda–Watanabe
killed-diffusion transition-density identity under standard Lean axioms, and provides
standard-Lean-axioms positive and negative witnesses.

## Main definitions

* `PaperLib.ProbabilityTheory.IsFilteredDriftDiffusion`: filtered probability space `(Ω, ℱ, P)`
  carrying a continuous `ℱ`-adapted `EuclideanSpace ℝ ι`-valued process `X` driven by an
  `ℱ`-adapted independent multidimensional Brownian motion `B` with drift `b` on `[0, T]`.

## Main results

* `PaperLib.ProbabilityTheory.isFilteredDriftDiffusion_iff`,
  `PaperLib.ProbabilityTheory.IsFilteredDriftDiffusion.isProbabilityMeasure`: definitional
  characterization and probability-measure projection for `IsFilteredDriftDiffusion`.
* `PaperLib.ProbabilityTheory.parabolicDirichletKernel_pos_of_hasForwardPathIn`,
  `PaperLib.ProbabilityTheory.parabolicDirichletKernel_pos_of_convex_slices`: direct strict
  positivity of `TauCeti.PDE.parabolicDirichletKernel` along continuous forward-in-time paths and
  across convex time slices joined by a continuous interior spine (standard Lean axioms).
* `PaperLib.ProbabilityTheory.friedman_ikeda_watanabe_killed_diffusion_kernel_eq`: theorem
  identifying the sub-Markov transition law of a filtered drift-diffusion killed upon exiting a
  bounded open space-time domain `Q` with `TauCeti.PDE.parabolicDirichletKernel Q b`.
* `PaperLib.ProbabilityTheory.exists_filteredDriftDiffusion_piGluedWienerProcess`,
  `PaperLib.ProbabilityTheory.not_isFilteredDriftDiffusion_diag_brownian`: standard Lean axioms
  zero-drift canonical Wiener realization and diagonal-coordinate non-independence counterexample.

## References

* A. Friedman, *Stochastic Differential Equations and Applications*, Vol. 1, Academic Press,
  New York (1975), Ch. 6.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland Mathematical Library **24**, North-Holland, Amsterdam (1989), Ch. IV & Ch. VI.
* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren der
  mathematischen Wissenschaften **233**, Springer-Verlag, Berlin (1979), Ch. 3 & Ch. 7.
* M. Freidlin, *Functional Integration and Partial Differential Equations*, Annals of Mathematics
  Studies **109**, Princeton University Press, Princeton (1985), Ch. 1–2.
* D. G. Aronson, *Bounds for the fundamental solution of a parabolic equation*, Bull. Amer. Math.
  Soc. **73** (1967), 890–896.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs **23**, AMS (1968), Ch. III–IV.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti.PDE
  Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Filtered Drift-Diffusions -/

section DriftDiffusionDef

/-- `IsFilteredDriftDiffusion b T ℱ X B P` asserts that `(Ω, ℱ, P)` is a filtered probability
space carrying a continuous `ℱ`-adapted `EuclideanSpace ℝ ι`-valued process `X` and an
`ℱ`-adapted independent multidimensional Brownian motion `B` such that on `[0, T]` each coordinate
`X · i` solves the integral equation
`X_s^i - X_0^i = B_s^i + ∫_0^s b_i(u, X_u) du` `P`-almost surely. -/
@[expose] def IsFilteredDriftDiffusion {ι : Type*} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T : ℝ≥0) (ℱ : Filtration ℝ≥0 mΩ)
    (X : Ω → ℝ≥0 → EuclideanSpace ℝ ι) (B : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ ω : Ω, Continuous (X ω)) ∧
  (∀ t : ℝ≥0, Measurable[ℱ t] (fun ω ↦ X ω t)) ∧
  IsIndepBrownian B P ∧
  IsFilteredIndepPreBrownian ℱ B P ∧
  ∀ (i : ι) (s : ℝ≥0), s ≤ T → ∀ᵐ ω ∂P,
    IntervalIntegrable (fun u : ℝ ↦ b u (X ω u.toNNReal) i) volume 0 (s : ℝ) ∧
    X ω s i - X ω 0 i = B i s ω + ∫ u in (0 : ℝ)..(s : ℝ), b u (X ω u.toNNReal) i

/-- Definitional characterization of `IsFilteredDriftDiffusion`. -/
theorem isFilteredDriftDiffusion_iff {ι : Type*} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsFilteredDriftDiffusion b T ℱ X B P ↔
      IsProbabilityMeasure P ∧
      (∀ ω : Ω, Continuous (X ω)) ∧
      (∀ t : ℝ≥0, Measurable[ℱ t] (fun ω ↦ X ω t)) ∧
      IsIndepBrownian B P ∧
      IsFilteredIndepPreBrownian ℱ B P ∧
      ∀ (i : ι) (s : ℝ≥0), s ≤ T → ∀ᵐ ω ∂P,
        IntervalIntegrable (fun u : ℝ ↦ b u (X ω u.toNNReal) i) volume 0 (s : ℝ) ∧
        X ω s i - X ω 0 i = B i s ω + ∫ u in (0 : ℝ)..(s : ℝ), b u (X ω u.toNNReal) i :=
  Iff.rfl

/-- Probability-measure projection from `IsFilteredDriftDiffusion`. -/
theorem IsFilteredDriftDiffusion.isProbabilityMeasure {ι : Type*} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {T : ℝ≥0}
    {ℱ : Filtration ℝ≥0 mΩ} {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (h : IsFilteredDriftDiffusion b T ℱ X B P) :
    IsProbabilityMeasure P :=
  h.1

end DriftDiffusionDef

/-! ### 2. Strict Positivity of `parabolicDirichletKernel` (Standard Lean Axioms) -/

section KernelPositivity

private lemma tendsto_parabolicDirichletKernel_dirac
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    (u : ℝ) (x₀ : EuclideanSpace ℝ ι) (hu_x₀ : (u, x₀) ∈ Q)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ_cont : Continuous φ) (hφ_bd : ∃ C : ℝ, ∀ y, |φ y| ≤ C) :
    Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦
      ∫ y, parabolicDirichletKernel Q b tx.1 tx.2 u y * φ y)
      (𝓝[{tx ∈ Q | tx.1 < u}] (u, x₀)) (𝓝 (φ x₀)) := by
  obtain ⟨C_φ, hC_φ⟩ := hφ_bd
  set M_φ : ℝ := max (|C_φ|) 1
  have hM_φ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le : ∀ y, |φ y| ≤ M_φ :=
    fun y ↦ (hC_φ y).trans ((le_abs_self C_φ).trans (le_max_left _ _))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ_φ, hδ_φ, hφ_near⟩ := Metric.continuous_iff.mp hφ_cont x₀ (ε / 4) (by positivity)
  obtain ⟨r_Q, hr_Q, hball_Q⟩ := Metric.isOpen_iff.mp hQ.isOpen (u, x₀) hu_x₀
  set R : ℝ := min (δ_φ / 2) (r_Q / 4)
  have hR : 0 < R := lt_min (half_pos hδ_φ) (by positivity)
  set δ_t : ℝ := min 1 (r_Q / 2)
  have hδ_t : 0 < δ_t := lt_min zero_lt_one (half_pos hr_Q)
  have hcyl_Q : Icc (u - δ_t) (u + δ_t) ×ˢ Metric.closedBall x₀ (2 * R) ⊆ Q := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine hball_Q (Metric.mem_ball.mpr ?_)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · change |s - u| < r_Q
      rw [abs_lt]
      have hle : δ_t ≤ r_Q / 2 := min_le_right _ _
      exact ⟨by linarith [hs.1, hr_Q], by linarith [hs.2, hr_Q]⟩
    · have hle : R ≤ r_Q / 4 := min_le_right _ _
      change dist z x₀ < r_Q
      linarith [Metric.mem_closedBall.mp hz, hr_Q]
  obtain ⟨k₀, _, B_loc, _, hB_loc, hglob0, hlin_bd⟩ :=
    exists_local_zero_sub_parabolicDirichletKernel_linear_bound hQ hb u x₀ hR hδ_t hcyl_Q
  set ψ : EuclideanSpace ℝ ι → ℝ := fun y ↦ max 0 (min 1 (2 - ‖y - x₀‖ / (R / 2)))
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (((continuous_id.sub continuous_const).norm).div_const (R / 2))))
  have hψ_01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1 :=
    fun y ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hψ_x₀ : ψ x₀ = 1 := by
    dsimp only [ψ]
    simp [sub_self, norm_zero, zero_div]
  have hψ_supp : ∀ y, y ∉ Metric.ball x₀ R → ψ y = 0 := by
    intro y hy_out
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy_out
    have hdiv_ge : 2 ≤ ‖y - x₀‖ / (R / 2) := by
      rw [le_div_iff₀ (half_pos hR)]
      linarith
    dsimp only [ψ]
    exact max_eq_left ((min_le_right 1 _).trans (by linarith))
  have htend_ψ := tendsto_integral_wholeSpacePenalizedKernel_mul hglob0 u x₀ hψ_cont
    ⟨1, fun y ↦ by
      rw [abs_of_nonneg (hψ_01 y).1]
      exact (hψ_01 y).2⟩
  set η_mass : ℝ := ε / (16 * M_φ)
  have hη_mass : 0 < η_mass := div_pos hε (by positivity)
  obtain ⟨δ_ψ, hδ_ψ, hball_ψ⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp htend_ψ) (η_mass / 2) (half_pos hη_mass)
  set V_ball : ℝ := volume.real (Metric.ball x₀ R) + 1
  have hV_pos : 0 < V_ball := by
    have hnn : 0 ≤ volume.real (Metric.ball x₀ R) := ENNReal.toReal_nonneg
    linarith
  set δ_fin : ℝ := min (min (δ_t / 2) R) (min δ_ψ (η_mass / (2 * B_loc * V_ball)))
  refine ⟨δ_fin, lt_min (lt_min (half_pos hδ_t) hR)
    (lt_min hδ_ψ (div_pos hη_mass (by positivity))), fun tx htx_mem htx_dist ↦ ?_⟩
  rcases tx with ⟨t, x⟩
  obtain ⟨htxQ, htu⟩ := htx_mem
  rw [Prod.dist_eq, max_lt_iff] at htx_dist
  have ht_dist : |t - u| < δ_fin := htx_dist.1
  have hx_dist : dist x x₀ < δ_fin := htx_dist.2
  have hut_lt_dt : u - t < δ_t / 2 := by
    have h1 : δ_fin ≤ δ_t / 2 := (min_le_left _ _).trans (min_le_left _ _)
    rw [abs_of_neg (sub_neg.mpr htu), neg_sub] at ht_dist
    exact ht_dist.trans_le h1
  have ht_in : t ∈ Ioo (u - δ_t) (u + δ_t) := ⟨by linarith, by linarith⟩
  have hu_in : u ∈ Ioo (u - δ_t) (u + δ_t) := ⟨by linarith, by linarith⟩
  have hut_le1 : u - t ≤ 1 := by
    have h1 : δ_t ≤ 1 := min_le_left _ _
    linarith
  have hx_cl : x ∈ Metric.closedBall x₀ (2 * R) := by
    have h1 : δ_fin ≤ R := (min_le_left _ _).trans (min_le_right _ _)
    exact Metric.mem_closedBall.mpr (by linarith)
  have hψ_close : 1 - η_mass / 2 <
      ∫ y, wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y * ψ y := by
    have hd_ψ : dist (t, x) (u, x₀) < δ_ψ := by
      rw [Prod.dist_eq, max_lt_iff]
      have h1 : δ_fin ≤ δ_ψ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨ht_dist.trans_le h1, hx_dist.trans_le h1⟩
    have hd := hball_ψ htu hd_ψ
    rw [hψ_x₀, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hp_nonneg : ∀ y, 0 ≤ parabolicDirichletKernel Q b t x u y :=
    fun y ↦ parabolicDirichletKernel_nonneg hb t x u y
  obtain ⟨hp_int, hp_le1⟩ :=
    integrable_and_integral_parabolicDirichletKernel_le_one hQ hb htu htxQ
  have hw0_int : Integrable (fun y ↦
      wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y * ψ y) := by
    refine ((integrable_wholeSpacePenalizedKernel hglob0 htu x).mul_const 1).mono' ?_
      (Eventually.of_forall fun y ↦ ?_)
    · have hm_y : Measurable (fun y : EuclideanSpace ℝ ι ↦ ((t, x), (u, y))) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      exact (((measurable_wholeSpacePenalizedKernel hglob0).comp hm_y).mul
        hψ_cont.measurable).aestronglyMeasurable
    · have hn0 := wholeSpacePenalizedKernel_nonneg hglob0 t x u y
      rw [Real.norm_of_nonneg (mul_nonneg hn0 (hψ_01 y).1)]
      exact mul_le_mul_of_nonneg_left (hψ_01 y).2 hn0
  have hpψ_int : Integrable (fun y ↦ parabolicDirichletKernel Q b t x u y * ψ y) := by
    refine (hp_int.mul_const 1).mono'
      (hp_int.aestronglyMeasurable.mul hψ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp_nonneg y) (hψ_01 y).1)]
    exact mul_le_mul_of_nonneg_left (hψ_01 y).2 (hp_nonneg y)
  have hdiff_le : ∫ y, (wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y * ψ y -
      parabolicDirichletKernel Q b t x u y * ψ y) ≤
      B_loc * (u - t) * volume.real (Metric.ball x₀ R) := by
    have hind_int : Integrable
        ((Metric.ball x₀ R).indicator fun _ : EuclideanSpace ℝ ι ↦ B_loc * (u - t)) :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball
    calc
      ∫ y, (wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y * ψ y -
          parabolicDirichletKernel Q b t x u y * ψ y)
        ≤ ∫ y, (Metric.ball x₀ R).indicator (fun _ ↦ B_loc * (u - t)) y := by
          refine integral_mono (hw0_int.sub hpψ_int) hind_int fun y ↦ ?_
          by_cases hyB : y ∈ Metric.ball x₀ R
          · rw [Set.indicator_of_mem hyB, ← sub_mul]
            have hsub_le := hlin_bd ht_in hu_in htu hut_le1 hx_cl hyB
            exact (mul_le_mul_of_nonneg_right hsub_le (hψ_01 y).1).trans
              (mul_le_of_le_one_right (mul_nonneg hB_loc.le (sub_pos.mpr htu).le) (hψ_01 y).2)
          · rw [Set.indicator_of_notMem hyB, hψ_supp y hyB, mul_zero, mul_zero, sub_self]
      _ = B_loc * (u - t) * volume.real (Metric.ball x₀ R) := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
  have herr_lin : B_loc * (u - t) * volume.real (Metric.ball x₀ R) < η_mass / 2 := by
    have hut_lt : u - t < η_mass / (2 * B_loc * V_ball) := by
      have h1 : δ_fin ≤ η_mass / (2 * B_loc * V_ball) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [abs_of_neg (sub_neg.mpr htu), neg_sub] at ht_dist
      exact ht_dist.trans_le h1
    have hvol_lt : volume.real (Metric.ball x₀ R) < V_ball := by
      dsimp only [V_ball]
      linarith
    calc
      B_loc * (u - t) * volume.real (Metric.ball x₀ R)
        ≤ B_loc * (u - t) * V_ball :=
          mul_le_mul_of_nonneg_left hvol_lt.le (mul_nonneg hB_loc.le (sub_pos.mpr htu).le)
      _ = (B_loc * V_ball) * (u - t) := by ring
      _ < (B_loc * V_ball) * (η_mass / (2 * B_loc * V_ball)) :=
          mul_lt_mul_of_pos_left hut_lt (mul_pos hB_loc hV_pos)
      _ = η_mass / 2 := by field_simp [hB_loc.ne', hV_pos.ne']
  have hpψ_gt : 1 - η_mass < ∫ y, parabolicDirichletKernel Q b t x u y * ψ y := by
    rw [integral_sub hw0_int hpψ_int] at hdiff_le
    linarith
  have hball_mass_gt :
      1 - η_mass < ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y := by
    have hp_ind_int : Integrable
        ((Metric.ball x₀ R).indicator fun y ↦ parabolicDirichletKernel Q b t x u y) :=
      hp_int.indicator measurableSet_ball
    have hle_ind : ∫ y, parabolicDirichletKernel Q b t x u y * ψ y ≤
        ∫ y, (Metric.ball x₀ R).indicator (fun z ↦ parabolicDirichletKernel Q b t x u z) y := by
      refine integral_mono hpψ_int hp_ind_int fun y ↦ ?_
      by_cases hyB : y ∈ Metric.ball x₀ R
      · rw [Set.indicator_of_mem hyB]
        exact mul_le_of_le_one_right (hp_nonneg y) (hψ_01 y).2
      · rw [Set.indicator_of_notMem hyB, hψ_supp y hyB, mul_zero]
    rw [integral_indicator measurableSet_ball] at hle_ind
    exact hpψ_gt.trans_le hle_ind
  have htot_gt : 1 - η_mass < ∫ y, parabolicDirichletKernel Q b t x u y := by
    have hp_ind_int : Integrable
        ((Metric.ball x₀ R).indicator fun y ↦ parabolicDirichletKernel Q b t x u y) :=
      hp_int.indicator measurableSet_ball
    have hle_tot : ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y ≤
        ∫ y, parabolicDirichletKernel Q b t x u y := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono hp_ind_int hp_int fun y ↦ ?_
      by_cases hyB : y ∈ Metric.ball x₀ R
      · rw [Set.indicator_of_mem hyB]
      · rw [Set.indicator_of_notMem hyB]
        exact hp_nonneg y
    exact hball_mass_gt.trans_le hle_tot
  have hcompl_lt :
      ∫ y in (Metric.ball x₀ R)ᶜ, parabolicDirichletKernel Q b t x u y < η_mass := by
    have hsplit := integral_add_compl (s := Metric.ball x₀ R) measurableSet_ball hp_int
    linarith
  have hpφ_int : Integrable (fun y ↦ parabolicDirichletKernel Q b t x u y * φ y) := by
    refine (hp_int.mul_const M_φ).mono'
      (hp_int.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg y)]
    exact mul_le_mul_of_nonneg_left (hφ_le y) (hp_nonneg y)
  have hdiff_φ_int :
      Integrable (fun y ↦ parabolicDirichletKernel Q b t x u y * |φ y - φ x₀|) := by
    refine (hp_int.mul_const (2 * M_φ)).mono'
      (hp_int.aestronglyMeasurable.mul (hφ_cont.sub continuous_const).abs.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp_nonneg y) (abs_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg y)
    calc
      |φ y - φ x₀| ≤ |φ y| + |φ x₀| := abs_sub _ _
      _ ≤ M_φ + M_φ := add_le_add (hφ_le y) (hφ_le x₀)
      _ = 2 * M_φ := by ring
  have hnear_int_le : ∫ y in Metric.ball x₀ R,
      parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤ ε / 4 := by
    have h1 : ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤
        ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y * (ε / 4) := by
      refine setIntegral_mono_on hdiff_φ_int.integrableOn
        (hp_int.mul_const (ε / 4)).integrableOn measurableSet_ball fun y hyB ↦ ?_
      have hy_dφ : dist y x₀ < δ_φ :=
        (Metric.mem_ball.mp hyB).trans_le ((min_le_left _ _).trans (half_le_self hδ_φ.le))
      have hφ_lt : |φ y - φ x₀| < ε / 4 := by
        simpa only [Real.dist_eq] using hφ_near y hy_dφ
      exact mul_le_mul_of_nonneg_left hφ_lt.le (hp_nonneg y)
    rw [integral_mul_const] at h1
    have hball_le1 : ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y ≤ 1 := by
      have hsplit := integral_add_compl (s := Metric.ball x₀ R) measurableSet_ball hp_int
      have hcompl_nn : 0 ≤ ∫ y in (Metric.ball x₀ R)ᶜ, parabolicDirichletKernel Q b t x u y :=
        integral_nonneg fun y ↦ hp_nonneg y
      linarith
    exact h1.trans (mul_le_of_le_one_left (by positivity) hball_le1)
  have hfar_int_le : ∫ y in (Metric.ball x₀ R)ᶜ,
      parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤ 2 * M_φ * η_mass := by
    have h1 : ∫ y in (Metric.ball x₀ R)ᶜ, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤
        ∫ y in (Metric.ball x₀ R)ᶜ, parabolicDirichletKernel Q b t x u y * (2 * M_φ) := by
      refine setIntegral_mono_on hdiff_φ_int.integrableOn
        (hp_int.mul_const (2 * M_φ)).integrableOn measurableSet_ball.compl fun y _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg y)
      calc
        |φ y - φ x₀| ≤ |φ y| + |φ x₀| := abs_sub _ _
        _ ≤ M_φ + M_φ := add_le_add (hφ_le y) (hφ_le x₀)
        _ = 2 * M_φ := by ring
    rw [integral_mul_const] at h1
    nlinarith [hM_φ_pos, hcompl_lt]
  have htot_diff_le : ∫ y, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤
      ε / 4 + 2 * M_φ * η_mass := by
    rw [← integral_add_compl measurableSet_ball hdiff_φ_int]
    exact add_le_add hnear_int_le hfar_int_le
  have hmass_err : |(∫ y, parabolicDirichletKernel Q b t x u y) - 1| < η_mass := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  rw [Real.dist_eq]
  have hdecomp : (∫ y, parabolicDirichletKernel Q b t x u y * φ y) - φ x₀ =
      (∫ y, parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)) +
        ((∫ y, parabolicDirichletKernel Q b t x u y) - 1) * φ x₀ := by
    have hp_c_int : Integrable (fun y ↦ parabolicDirichletKernel Q b t x u y * φ x₀) :=
      hp_int.mul_const (φ x₀)
    have hsub_eq : (fun y ↦ parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)) =
        fun y ↦ parabolicDirichletKernel Q b t x u y * φ y -
          parabolicDirichletKernel Q b t x u y * φ x₀ := by
      ext y
      ring
    rw [hsub_eq, integral_sub hpφ_int hp_c_int, integral_mul_const]
    ring
  rw [hdecomp]
  calc
    |(∫ y, parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)) +
        ((∫ y, parabolicDirichletKernel Q b t x u y) - 1) * φ x₀|
      ≤ |∫ y, parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)| +
          |((∫ y, parabolicDirichletKernel Q b t x u y) - 1) * φ x₀| := abs_add_le _ _
    _ ≤ (∫ y, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀|) + M_φ * η_mass := by
        refine add_le_add ?_ ?_
        · calc
            |∫ y, parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)|
              ≤ ∫ y, |parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)| :=
                abs_integral_le_integral_abs
            _ = ∫ y, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| := by
                refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
                dsimp only
                rw [abs_mul, abs_of_nonneg (hp_nonneg y)]
        · rw [abs_mul, mul_comm]
          exact mul_le_mul (hφ_le x₀) hmass_err.le (abs_nonneg _) hM_φ_pos.le
    _ ≤ (ε / 4 + 2 * M_φ * η_mass) + M_φ * η_mass := add_le_add htot_diff_le le_rfl
    _ = ε / 4 + 3 * (ε / 16) := by
        dsimp only [η_mass]
        field_simp [hM_φ_pos.ne']
        ring
    _ < ε := by linarith

private lemma isParabolicDirichletFundamentalSolution_parabolicDirichletKernel
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) :
    IsParabolicDirichletFundamentalSolution Q b (parabolicDirichletKernel Q b) :=
  ⟨parabolicDirichletKernel_nonneg hb,
    fun _ _ _ _ h ↦ parabolicDirichletKernel_eq_zero_of_not_mem Q b h,
    measurable_parabolicDirichletKernel hQ hb,
    fun _ _ _ htu hx ↦ integrable_and_integral_parabolicDirichletKernel_le_one hQ hb htu hx,
    fun _ _ _ _ _ hts hsu hx hy ↦
      parabolicDirichletKernel_chapman_kolmogorov hQ hb hts hsu hx hy,
    fun _ _ _ _ htu hx hy ↦ solvesBackwardDriftHeatAt_parabolicDirichletKernel hQ hb htu hx hy,
    tendsto_parabolicDirichletKernel_dirac hQ hb,
    fun _ _ _ _ _ _ _ hδ hr htu _ hxz hQ_ext ↦
      tendsto_parabolicDirichletKernel_boundary_zero hQ hb hδ hr htu hxz hQ_ext⟩

/-- **Forward-path strict positivity of `parabolicDirichletKernel`** (standard Lean axioms):
for any bounded open space-time domain `Q` and Hölder–Lipschitz drift `b` on `Q`,
`0 < parabolicDirichletKernel Q b t x u y` whenever `t < u` and `(t, x)` connects to `(u, y)` by
a continuous forward-in-time path inside `Q`. -/
theorem parabolicDirichletKernel_pos_of_hasForwardPathIn
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {t u : ℝ} {x y : EuclideanSpace ℝ ι}
    (htu : t < u) (hpath : HasForwardPathIn Q t x u y) :
    0 < parabolicDirichletKernel Q b t x u y := by
  have hp : IsParabolicDirichletFundamentalSolution Q b (parabolicDirichletKernel Q b) :=
    isParabolicDirichletFundamentalSolution_parabolicDirichletKernel hQ hb
  obtain ⟨τ₀, c₀, hτ₀, hc₀, hlow0⟩ :=
    exists_wholeSpacePenalizedKernel_zero_short_time_lower ι M hb.2.2.1
  refine pos_of_hasForwardPathIn_of_cylinder_lower_bound hQ.isOpen hp ?_ ?_ htu hpath
  · intro s u' y' hsu _
    obtain ⟨K_su, _, hK_bd⟩ := exists_parabolicDirichletKernel_slab_upper hb hsu y'
    exact ⟨K_su, hK_bd⟩
  · intro t_c x_c r hr hcyl_Q
    have hcyl_2r : Icc (t_c - r) (t_c + r) ×ˢ Metric.closedBall x_c (2 * r) ⊆ Q :=
      fun p hp_mem ↦ hcyl_Q ⟨hp_mem.1, Metric.closedBall_subset_closedBall (by linarith) hp_mem.2⟩
    obtain ⟨k₀, _, B_loc, _, hB_loc, hglob0, hlin_bd⟩ :=
      exists_local_zero_sub_parabolicDirichletKernel_linear_bound hQ hb t_c x_c hr hr hcyl_2r
    set τ_pos : ℝ := min (min τ₀ 1) (c₀ / (2 * B_loc))
    refine ⟨τ_pos, lt_min (lt_min hτ₀ zero_lt_one) (div_pos hc₀ (by positivity)),
      fun s₀ s₁ hs₀ hs₁ hs₀₁ hlen z w hz hw hdist_zw ↦ ?_⟩
    have hlen_le_τ₀ : s₁ - s₀ ≤ τ₀ := hlen.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hlen_le1 : s₁ - s₀ ≤ 1 := hlen.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hlen_pos : 0 < s₁ - s₀ := sub_pos.mpr hs₀₁
    have hp0_ge : c₀ * (s₁ - s₀) ^ (-(Fintype.card ι : ℝ) / 2) ≤
        wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 s₀ z s₁ w :=
      hlow0 hglob0 hs₀₁ hlen_le_τ₀ z w hdist_zw
    have hs₀_Ioo : s₀ ∈ Ioo (t_c - r) (t_c + r) := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have hs₁_Ioo : s₁ ∈ Ioo (t_c - r) (t_c + r) := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
    have hz_cl : z ∈ Metric.closedBall x_c (2 * r) :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith))
    have hdiff_le := hlin_bd hs₀_Ioo hs₁_Ioo hs₀₁ hlen_le1 hz_cl hw
    have hrpow_ge1 : 1 ≤ (s₁ - s₀) ^ (-(Fintype.card ι : ℝ) / 2) := by
      have hexp_np : -(Fintype.card ι : ℝ) / 2 ≤ 0 := by
        have _hnn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
        linarith
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlen_pos hlen_le1 hexp_np
    have hB_le : B_loc * (s₁ - s₀) ≤ c₀ / 2 := by
      have h1 : s₁ - s₀ ≤ c₀ / (2 * B_loc) := hlen.trans (min_le_right _ _)
      calc
        B_loc * (s₁ - s₀) ≤ B_loc * (c₀ / (2 * B_loc)) :=
          mul_le_mul_of_nonneg_left h1 hB_loc.le
        _ = c₀ / 2 := by field_simp [hB_loc.ne']
    have hc₀_le_p0 : c₀ ≤ wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 s₀ z s₁ w := by
      have h1 : c₀ * 1 ≤ c₀ * (s₁ - s₀) ^ (-(Fintype.card ι : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hrpow_ge1 hc₀.le
      linarith
    linarith

/-- **Convex-slice strict positivity of `parabolicDirichletKernel`** (standard Lean axioms):
if `t < u`, the time slices `spaceTimeSlice Q t` and `spaceTimeSlice Q u` are convex, and a
continuous spine `σ` satisfies `(s, σ s) ∈ Q` on `[t, u]`, then
`0 < parabolicDirichletKernel Q b t x u y` for all `(t, x), (u, y) ∈ Q`. -/
theorem parabolicDirichletKernel_pos_of_convex_slices
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {t u : ℝ} (htu : t < u)
    (hconv_t : Convex ℝ (spaceTimeSlice Q t)) (hconv_u : Convex ℝ (spaceTimeSlice Q u))
    {σ : ℝ → EuclideanSpace ℝ ι} (hσ_cont : ContinuousOn σ (Icc t u))
    (hσ_in : ∀ s ∈ Icc t u, (s, σ s) ∈ Q)
    {x y : EuclideanSpace ℝ ι} (hx : (t, x) ∈ Q) (hy : (u, y) ∈ Q) :
    0 < parabolicDirichletKernel Q b t x u y :=
  parabolicDirichletKernel_pos_of_hasForwardPathIn hQ hb htu
    (exists_forward_path_of_convex_slices hQ.isOpen htu hx hy hconv_t hconv_u hσ_cont hσ_in)

end KernelPositivity

/-! ### 3. Friedman–Ikeda–Watanabe Killed-Diffusion Transition Density Theorem -/

section KilledDiffusionPillar

/-- **Friedman–Ikeda–Watanabe Killed-Diffusion Transition Density Theorem**:
Let `Q ⊆ ℝ × EuclideanSpace ℝ ι` (`[Nonempty ι]`) be a bounded open space-time domain, let
`b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` satisfy `IsParabolicDriftOn Q α M L b`, and
let `(X, B)` be a filtered drift-diffusion on `[0, T]` solving
`dX_s = b(s, X_s) ds + dB_s` (`IsFilteredDriftDiffusion b T ℱ X B P`). Then for every `0 < t ≤ T`
and measurable sets `A, B_set ⊆ EuclideanSpace ℝ ι`, the sub-Markov probability that `X_0 ∈ A`,
`X_t ∈ B_set`, and `((s : ℝ), X_s) ∈ Q` for all `s ∈ [0, t]` equals the iterated integral of
`parabolicDirichletKernel Q b 0 x (t : ℝ) y` over `y ∈ B_set` against Lebesgue measure and over
`x ∈ A` against the initial law `P.map (fun ω ↦ X ω 0)`.

Citations:
* A. Friedman, *Stochastic Differential Equations and Applications*, Vol. 1, Academic Press,
  New York, 1975, Chapter 6, Theorems 5.2 and 5.4 (representation of parabolic Dirichlet boundary
  value problems and killed diffusions via fundamental solutions).
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland Mathematical Library, vol. 24, North-Holland, Amsterdam, 1989, Chapter IV,
  Theorem 2.3 and Section 4, and Chapter VI, Section 4 (martingale/Itô formula representation of
  killed diffusion semigroups and transition densities).
* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren der
  mathematischen Wissenschaften, vol. 233, Springer-Verlag, Berlin, 1979, Chapter 3, Section 3.2
  and Chapter 7, Theorem 7.2.1 (martingale problem uniqueness and transition-density identification
  on stopped domains).
* M. Freidlin, *Functional Integration and Partial Differential Equations*, Annals of Mathematics
  Studies, vol. 109, Princeton University Press, Princeton, 1985, Chapters 1–2 (Feynman–Kac and
  exit-time parabolic Dirichlet representations). -/
theorem friedman_ikeda_watanabe_killed_diffusion_kernel_eq
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hSDE : IsFilteredDriftDiffusion b T ℱ X B P)
    {t : ℝ≥0} (ht : 0 < t) (htT : t ≤ T)
    {A B_set : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) (hB : MeasurableSet B_set) :
    P { ω | X ω 0 ∈ A ∧ X ω t ∈ B_set ∧ ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q } =
      ∫⁻ x in A, (∫⁻ y in B_set, ENNReal.ofReal (parabolicDirichletKernel Q b 0 x (t : ℝ) y))
        ∂(P.map (fun ω ↦ X ω 0)) := by
  classical
  have := hSDE.isProbabilityMeasure
  have hX_cont : ∀ ω, Continuous (X ω) := hSDE.2.1
  have hX_meas : ∀ u : ℝ≥0, Measurable[ℱ u] (fun ω ↦ X ω u) := hSDE.2.2.1
  have hB_cont : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (B i · ω) := (isIndepBrownian_iff.mp hSDE.2.2.2.1).2
  have hB_filt : IsFilteredIndepPreBrownian ℱ B P := hSDE.2.2.2.2.1
  have hSDE_eq := hSDE.2.2.2.2.2
  have hX_meas' : ∀ u : ℝ≥0, Measurable (fun ω ↦ X ω u) := fun u ↦
    (hX_meas u).mono (ℱ.le u) le_rfl
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hA0_meas : MeasurableSet {ω | X ω 0 ∈ A} := hX_meas' 0 hA
  have hStay_meas : MeasurableSet {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q} :=
    measurableSet_stay_in_bounded_open hQ hX_cont hX_meas' t
  let S_Q : Set Ω := {ω | X ω 0 ∈ A ∧ ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q}
  have hSQ_meas : MeasurableSet S_Q := hA0_meas.inter hStay_meas
  let μ_lhs : Measure (EuclideanSpace ℝ ι) := (P.restrict S_Q).map (fun ω ↦ X ω t)
  let p_enn : Ω → EuclideanSpace ℝ ι → ℝ≥0∞ := fun ω y ↦
    ENNReal.ofReal (parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y)
  have hp_meas : Measurable (Function.uncurry p_enn) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_parabolicDirichletKernel hQ hb).comp
        ((measurable_const.prodMk ((hX_meas' 0).comp measurable_fst)).prodMk
          (measurable_const.prodMk measurable_snd)))
  let g_dens : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y ↦
    ∫⁻ ω in {ω | X ω 0 ∈ A}, p_enn ω y ∂P
  have hg_meas : Measurable g_dens := hp_meas.lintegral_prod_left
  let μ_rhs : Measure (EuclideanSpace ℝ ι) := volume.withDensity g_dens
  have hslice_open : IsOpen (spaceTimeSlice Q (t : ℝ)) :=
    hQ.isOpen.preimage (continuous_const.prodMk continuous_id)
  have hμ_open : ∀ V : Set (EuclideanSpace ℝ ι), IsOpen V → μ_lhs V = μ_rhs V := by
    intro V hV
    have hV_slice_eq_lhs : μ_lhs V = μ_lhs (V ∩ spaceTimeSlice Q (t : ℝ)) := by
      rw [Measure.map_apply (hX_meas' t) hV.measurableSet,
        Measure.map_apply (hX_meas' t) (hV.inter hslice_open).measurableSet,
        Measure.restrict_apply ((hX_meas' t) hV.measurableSet),
        Measure.restrict_apply ((hX_meas' t) (hV.inter hslice_open).measurableSet)]
      congr 1
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, S_Q, spaceTimeSlice]
      exact ⟨fun ⟨hVω, hAω, hQω⟩ ↦ ⟨⟨hVω, hQω t ⟨zero_le, le_rfl⟩⟩, hAω, hQω⟩,
        fun ⟨⟨hVω, _⟩, hAω, hQω⟩ ↦ ⟨hVω, hAω, hQω⟩⟩
    have hV_slice_eq_rhs : μ_rhs V = μ_rhs (V ∩ spaceTimeSlice Q (t : ℝ)) := by
      rw [withDensity_apply g_dens hV.measurableSet,
        withDensity_apply g_dens (hV.inter hslice_open).measurableSet,
        ← lintegral_indicator hV.measurableSet,
        ← lintegral_indicator (hV.inter hslice_open).measurableSet]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ spaceTimeSlice Q (t : ℝ)
      · by_cases hyV : y ∈ V
        · rw [Set.indicator_of_mem hyV,
            Set.indicator_of_mem (show y ∈ V ∩ spaceTimeSlice Q (t : ℝ) from ⟨hyV, hy⟩)]
        · rw [Set.indicator_of_notMem hyV,
            Set.indicator_of_notMem
              (show y ∉ V ∩ spaceTimeSlice Q (t : ℝ) from fun h ↦ hyV h.1)]
      · have hg0 : g_dens y = 0 := by
          have h0 : ∀ ω, p_enn ω y = 0 := fun ω ↦ by
            simp only [p_enn,
              parabolicDirichletKernel_eq_zero_of_not_mem Q b (fun h ↦ hy h.2.2),
              ENNReal.ofReal_zero]
          simp [g_dens, h0]
        by_cases hyV : y ∈ V
        · rw [Set.indicator_of_mem hyV,
            Set.indicator_of_notMem
              (show y ∉ V ∩ spaceTimeSlice Q (t : ℝ) from fun h ↦ hy h.2), hg0]
        · rw [Set.indicator_of_notMem hyV,
            Set.indicator_of_notMem
              (show y ∉ V ∩ spaceTimeSlice Q (t : ℝ) from fun h ↦ hyV h.1)]
    rw [hV_slice_eq_lhs, hV_slice_eq_rhs]
    let U : ℕ → Set (EuclideanSpace ℝ ι) := fun j ↦
      V ∩ spaceTimeSlice (domainExhaustion Q (2 * j + 1)) (t : ℝ)
    have hU_open : ∀ j, IsOpen (U j) := fun j ↦
      hV.inter ((hQ.isOpen.inter (isOpen_lt continuous_const
        (Metric.continuous_infDist_pt Qᶜ))).preimage (continuous_const.prodMk continuous_id))
    have hU_mono : Monotone U := fun j₁ j₂ hle y ⟨hyV, hyQ⟩ ↦
      ⟨hyV, domainExhaustion_mono Q (by omega) hyQ⟩
    have hU_compl_ne : ∀ j, (U j)ᶜ.Nonempty := fun j ↦ by
      obtain ⟨R, hR⟩ := hQ.isBounded.subset_closedBall (0 : ℝ × EuclideanSpace ℝ ι)
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      let y₀ : EuclideanSpace ℝ ι := (max R 0 + 1) • EuclideanSpace.single i₀ (1 : ℝ)
      refine ⟨y₀, fun hy ↦ ?_⟩
      have hmemQ : ((t : ℝ), y₀) ∈ Q := domainExhaustion_subset Q (2 * j + 1) hy.2
      have hdist_le : dist ((t : ℝ), y₀) 0 ≤ R := Metric.mem_closedBall.mp (hR hmemQ)
      have hy₀_norm : ‖y₀‖ = max R 0 + 1 := by
        simp [y₀, norm_smul, abs_of_nonneg (show 0 ≤ max R 0 + 1 by positivity)]
      have hnorm_le : ‖y₀‖ ≤ dist ((t : ℝ), y₀) 0 := by
        rw [Prod.dist_eq]
        exact (le_max_right _ _).trans_eq' (by simp [dist_zero_right])
      linarith [le_max_left R 0]
    have hU_union : (⋃ j : ℕ, U j) = V ∩ spaceTimeSlice Q (t : ℝ) := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, U, spaceTimeSlice]
      constructor
      · rintro ⟨j, hyV, hyQ⟩
        exact ⟨hyV, domainExhaustion_subset Q (2 * j + 1) hyQ⟩
      · rintro ⟨hyV, hyQ⟩
        have hmem_u : ((t : ℝ), y) ∈ ⋃ k : ℕ, domainExhaustion Q k := by
          rw [iUnion_domainExhaustion hQ]; exact hyQ
        obtain ⟨k, hk⟩ := mem_iUnion.mp hmem_u
        exact ⟨k, hyV, domainExhaustion_mono Q (by omega) hk⟩
    let φ : ℕ → EuclideanSpace ℝ ι → ℝ := fun j y ↦
      min 1 (((j : ℝ) + 1) * Metric.infDist y (U j)ᶜ)
    have hφ_cont : ∀ j, Continuous (φ j) := fun j ↦
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
    have hφ_01 : ∀ j y, 0 ≤ φ j y ∧ φ j y ≤ 1 := fun j y ↦
      ⟨le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg), min_le_left _ _⟩
    have hφ_supp : ∀ j y, φ j y ≠ 0 → ((t : ℝ), y) ∈ domainExhaustion Q (2 * j + 1) := by
      intro j y hne
      have hpos : 0 < Metric.infDist y (U j)ᶜ := by
        by_contra hle
        have h0 : Metric.infDist y (U j)ᶜ = 0 :=
          le_antisymm (not_lt.mp hle) Metric.infDist_nonneg
        exact hne (by simp [φ, h0])
      have hy_U : y ∈ U j := by
        by_contra hnot
        exact hpos.ne' (Metric.infDist_zero_of_mem hnot)
      exact hy_U.2
    have hφ_mono : Monotone (fun j y ↦ ENNReal.ofReal (φ j y)) := by
      intro j₁ j₂ hle y
      refine ENNReal.ofReal_le_ofReal (min_le_min_left 1 ?_)
      have hsub : (U j₂)ᶜ ⊆ (U j₁)ᶜ := compl_subset_compl.mpr (hU_mono hle)
      have hd : Metric.infDist y (U j₁)ᶜ ≤ Metric.infDist y (U j₂)ᶜ :=
        Metric.infDist_le_infDist_of_subset hsub (hU_compl_ne j₂)
      exact mul_le_mul (by exact_mod_cast Nat.succ_le_succ hle) hd Metric.infDist_nonneg
        (by positivity)
    have hφ_iSup : ∀ y, (⨆ j : ℕ, ENNReal.ofReal (φ j y)) =
        Set.indicator (V ∩ spaceTimeSlice Q (t : ℝ)) 1 y := by
      intro y
      by_cases hy : y ∈ V ∩ spaceTimeSlice Q (t : ℝ)
      · rw [Set.indicator_of_mem hy, Pi.one_apply]
        have hy_u : y ∈ ⋃ j : ℕ, U j := by rw [hU_union]; exact hy
        obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hy_u
        have hδ : 0 < Metric.infDist y (U j₀)ᶜ :=
          ((hU_open j₀).isClosed_compl.notMem_iff_infDist_pos (hU_compl_ne j₀)).mp
            (fun hc ↦ hc hj₀)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist y (U j₀)ᶜ)
        let j₁ : ℕ := max j₀ N
        have hφ_eq1 : φ j₁ y = 1 := by
          have hd : Metric.infDist y (U j₀)ᶜ ≤ Metric.infDist y (U j₁)ᶜ :=
            Metric.infDist_le_infDist_of_subset
              (compl_subset_compl.mpr (hU_mono (le_max_left _ _))) (hU_compl_ne j₁)
          have hge1 : 1 ≤ ((j₁ : ℝ) + 1) * Metric.infDist y (U j₁)ᶜ := by
            have h1 : 1 < (N : ℝ) * Metric.infDist y (U j₀)ᶜ := by
              rwa [div_lt_iff₀ hδ] at hN
            have h2 : (N : ℝ) ≤ (j₁ : ℝ) + 1 := by
              have : N ≤ j₁ := le_max_right _ _
              linarith [show (N : ℝ) ≤ (j₁ : ℝ) from Nat.cast_le.mpr this]
            nlinarith
          exact min_eq_left hge1
        refine le_antisymm (iSup_le fun j ↦ ?_) ?_
        · exact (ENNReal.ofReal_le_ofReal (hφ_01 j y).2).trans (by simp)
        · exact (by simp [hφ_eq1] : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (φ j₁ y)).trans
            (le_iSup (fun j ↦ ENNReal.ofReal (φ j y)) j₁)
      · rw [Set.indicator_of_notMem hy]
        have h0 : ∀ j, ENNReal.ofReal (φ j y) = 0 := fun j ↦ by
          have hnot : y ∈ (U j)ᶜ := fun hmem ↦
            hy (by rw [← hU_union]; exact mem_iUnion.mpr ⟨j, hmem⟩)
          simp [φ, Metric.infDist_zero_of_mem hnot]
        simp [h0]
    have heq_j : ∀ j : ℕ,
        ∫⁻ ω in S_Q, ENNReal.ofReal (φ j (X ω t)) ∂P =
          ∫⁻ ω in {ω | X ω 0 ∈ A},
            (∫⁻ y, p_enn ω y * ENNReal.ofReal (φ j y)) ∂P := by
      intro j
      have hfk := integral_killed_drift_diffusion_eq_parabolicDirichletKernel hQ hb ht htT
        (hφ_cont j) (hφ_01 j) ⟨j, hφ_supp j⟩ hX_cont hX_meas hB_cont hB_filt hSDE_eq hA
      have hφX_meas : Measurable (fun ω ↦ φ j (X ω t)) := (hφ_cont j).measurable.comp (hX_meas' t)
      have hφX_int : Integrable (fun ω ↦ φ j (X ω t)) (P.restrict S_Q) :=
        (integrable_const (1 : ℝ)).mono' hφX_meas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hφ_01 j _).1]; exact (hφ_01 j _).2)
      have hrhs_y_int : ∀ ω, Integrable
          (fun y ↦ parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ j y) := fun ω ↦ by
        by_cases hx : ((0 : ℝ), X ω 0) ∈ Q
        · have hp := (integrable_and_integral_parabolicDirichletKernel_le_one hQ hb ht_pos hx).1
          refine hp.mono' (hp.aestronglyMeasurable.mul (hφ_cont j).aestronglyMeasurable)
            (Eventually.of_forall fun y ↦ ?_)
          have hnn := parabolicDirichletKernel_nonneg hb 0 (X ω 0) (t : ℝ) y
          rw [Real.norm_of_nonneg (mul_nonneg hnn (hφ_01 j y).1)]
          exact mul_le_of_le_one_right hnn (hφ_01 j y).2
        · have hzero : (fun y ↦ parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ j y) = 0 := by
            ext y
            simp [parabolicDirichletKernel_eq_zero_of_not_mem Q b fun h ↦ hx h.2.1]
          rw [hzero]; exact integrable_zero _ _ _
      have hrhs_ω_int : Integrable (fun ω ↦
          ∫ y, parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ j y)
          (P.restrict {ω | X ω 0 ∈ A}) := by
        have hm_all : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
            parabolicDirichletKernel Q b 0 (X p.1 0) (t : ℝ) p.2 * φ j p.2) :=
          ((measurable_parabolicDirichletKernel hQ hb).comp
            ((measurable_const.prodMk ((hX_meas' 0).comp measurable_fst)).prodMk
              (measurable_const.prodMk measurable_snd))).mul
            ((hφ_cont j).measurable.comp measurable_snd)
        refine (integrable_const (1 : ℝ)).mono'
          hm_all.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        have hnn : ∀ y, 0 ≤ parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ j y := fun y ↦
          mul_nonneg (parabolicDirichletKernel_nonneg hb 0 (X ω 0) (t : ℝ) y) (hφ_01 j y).1
        rw [Real.norm_of_nonneg (integral_nonneg hnn)]
        by_cases hx : ((0 : ℝ), X ω 0) ∈ Q
        · have hp := integrable_and_integral_parabolicDirichletKernel_le_one hQ hb ht_pos hx
          exact (integral_mono (hrhs_y_int ω) hp.1 fun y ↦
            mul_le_of_le_one_right (parabolicDirichletKernel_nonneg hb _ _ _ _)
              (hφ_01 j y).2).trans hp.2
        · have hzero : (fun y ↦ parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ j y) = 0 := by
            ext y
            simp [parabolicDirichletKernel_eq_zero_of_not_mem Q b fun h ↦ hx h.2.1]
          simp [hzero]
      have hlhs_enn := ofReal_integral_eq_lintegral_ofReal hφX_int
        (Eventually.of_forall fun ω ↦ (hφ_01 j _).1)
      have hrhs_enn := ofReal_integral_eq_lintegral_ofReal hrhs_ω_int
        (Eventually.of_forall fun ω ↦ integral_nonneg fun y ↦
          mul_nonneg (parabolicDirichletKernel_nonneg hb _ _ _ _) (hφ_01 j y).1)
      have hcongr := congrArg ENNReal.ofReal hfk
      rw [hlhs_enn, hrhs_enn] at hcongr
      rw [hcongr]
      refine lintegral_congr fun ω ↦ ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hrhs_y_int ω)
        (Eventually.of_forall fun y ↦
          mul_nonneg (parabolicDirichletKernel_nonneg hb _ _ _ _) (hφ_01 j y).1)]
      refine lintegral_congr fun y ↦ ?_
      exact ENNReal.ofReal_mul (parabolicDirichletKernel_nonneg hb _ _ _ _)
    have hsup_eq : (⨆ j : ℕ, ∫⁻ ω in S_Q, ENNReal.ofReal (φ j (X ω t)) ∂P) =
        ⨆ j : ℕ, ∫⁻ ω in {ω | X ω 0 ∈ A},
          (∫⁻ y, p_enn ω y * ENNReal.ofReal (φ j y)) ∂P := by
      congr 1; ext j; exact heq_j j
    have hmeas_φX : ∀ j : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (φ j (X ω t))) := fun j ↦
      ENNReal.measurable_ofReal.comp ((hφ_cont j).measurable.comp (hX_meas' t))
    rw [← lintegral_iSup hmeas_φX (fun j₁ j₂ hle ω ↦ hφ_mono hle (X ω t))] at hsup_eq
    have hrhs_iSup_ω : (⨆ j : ℕ, ∫⁻ ω in {ω | X ω 0 ∈ A},
          (∫⁻ y, p_enn ω y * ENNReal.ofReal (φ j y)) ∂P) =
        ∫⁻ ω in {ω | X ω 0 ∈ A},
          (⨆ j : ℕ, ∫⁻ y, p_enn ω y * ENNReal.ofReal (φ j y)) ∂P :=
      (lintegral_iSup
        (fun j ↦ (hp_meas.mul (ENNReal.measurable_ofReal.comp
          ((hφ_cont j).measurable.comp measurable_snd))).lintegral_prod_right)
        (fun j₁ j₂ hle ω ↦ lintegral_mono fun y ↦
          mul_le_mul_right (hφ_mono hle y) (p_enn ω y))).symm
    rw [hrhs_iSup_ω] at hsup_eq
    have hlhs_eval : ∫⁻ ω in S_Q, (⨆ j : ℕ, ENNReal.ofReal (φ j (X ω t))) ∂P =
        μ_lhs (V ∩ spaceTimeSlice Q (t : ℝ)) := by
      have hcongr : (fun ω ↦ ⨆ j : ℕ, ENNReal.ofReal (φ j (X ω t))) =
          fun ω ↦ Set.indicator (V ∩ spaceTimeSlice Q (t : ℝ)) 1 (X ω t) := by
        ext ω; exact hφ_iSup (X ω t)
      rw [hcongr]
      have hpre : (fun ω ↦ Set.indicator (V ∩ spaceTimeSlice Q (t : ℝ))
            (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (X ω t)) =
          Set.indicator ((fun ω ↦ X ω t) ⁻¹' (V ∩ spaceTimeSlice Q (t : ℝ))) (fun _ ↦ 1) := by
        ext ω
        by_cases h : X ω t ∈ V ∩ spaceTimeSlice Q (t : ℝ)
        · have h' : ω ∈ (fun ω ↦ X ω t) ⁻¹' (V ∩ spaceTimeSlice Q (t : ℝ)) := h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h', Pi.one_apply]
        · have h' : ω ∉ (fun ω ↦ X ω t) ⁻¹' (V ∩ spaceTimeSlice Q (t : ℝ)) := h
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
      rw [hpre, lintegral_indicator ((hX_meas' t) (hV.inter hslice_open).measurableSet),
        lintegral_one, Measure.restrict_apply_univ,
        Measure.map_apply (hX_meas' t) (hV.inter hslice_open).measurableSet]
    have hrhs_eval : ∫⁻ ω in {ω | X ω 0 ∈ A},
          (⨆ j : ℕ, ∫⁻ y, p_enn ω y * ENNReal.ofReal (φ j y)) ∂P =
        μ_rhs (V ∩ spaceTimeSlice Q (t : ℝ)) := by
      have hinner : ∀ ω, (⨆ j : ℕ, ∫⁻ y, p_enn ω y * ENNReal.ofReal (φ j y)) =
          ∫⁻ y in V ∩ spaceTimeSlice Q (t : ℝ), p_enn ω y := fun ω ↦ by
        have hmeas_y : ∀ j : ℕ, Measurable (fun y ↦ p_enn ω y * ENNReal.ofReal (φ j y)) :=
          fun j ↦ (hp_meas.comp (measurable_const.prodMk measurable_id)).mul
            (ENNReal.measurable_ofReal.comp (hφ_cont j).measurable)
        rw [← lintegral_iSup hmeas_y
          (fun j₁ j₂ hle y ↦ mul_le_mul_right (hφ_mono hle y) (p_enn ω y))]
        rw [← lintegral_indicator (hV.inter hslice_open).measurableSet]
        refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.mul_iSup, hφ_iSup y]
        by_cases hy : y ∈ V ∩ spaceTimeSlice Q (t : ℝ)
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy]
      simp_rw [hinner]
      rw [withDensity_apply g_dens (hV.inter hslice_open).measurableSet]
      exact lintegral_lintegral_swap hp_meas.aemeasurable
    rw [← hlhs_eval, ← hrhs_eval]
    exact hsup_eq
  have hμ_eq : μ_lhs = μ_rhs :=
    Measure.ext_of_generateFrom_of_iUnion {s : Set (EuclideanSpace ℝ ι) | IsOpen s}
      (fun _ : ℕ ↦ Set.univ) BorelSpace.measurable_eq isPiSystem_isOpen (Set.iUnion_const _)
      (fun _ ↦ (isOpen_univ : IsOpen (Set.univ : Set (EuclideanSpace ℝ ι))))
      (fun _ ↦ measure_ne_top _ _) hμ_open
  have hB_eq := congrArg (fun μ ↦ μ B_set) hμ_eq
  have hlhs_B : μ_lhs B_set =
      P { ω | X ω 0 ∈ A ∧ X ω t ∈ B_set ∧ ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q } := by
    rw [Measure.map_apply (hX_meas' t) hB, Measure.restrict_apply ((hX_meas' t) hB)]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, S_Q]
    tauto
  have hrhs_B : μ_rhs B_set =
      ∫⁻ x in A, (∫⁻ y in B_set, ENNReal.ofReal (parabolicDirichletKernel Q b 0 x (t : ℝ) y))
        ∂(P.map (fun ω ↦ X ω 0)) := by
    rw [withDensity_apply g_dens hB,
      ← lintegral_lintegral_swap hp_meas.aemeasurable]
    have hmeas_k : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (parabolicDirichletKernel Q b 0 x (t : ℝ) y)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_parabolicDirichletKernel hQ hb).comp
          ((measurable_const.prodMk measurable_fst).prodMk
            (measurable_const.prodMk measurable_snd)))
    have hmeas_F : Measurable (fun x : EuclideanSpace ℝ ι ↦
        ∫⁻ y in B_set, ENNReal.ofReal (parabolicDirichletKernel Q b 0 x (t : ℝ) y)) :=
      hmeas_k.lintegral_prod_right
    rw [setLIntegral_map hA hmeas_F (hX_meas' 0)]
    rfl
  rw [← hlhs_B, ← hrhs_B]
  exact hB_eq

end KilledDiffusionPillar

/-! ### 4. Standard Lean Axioms Witnesses and Sharpness Counterexamples -/

section StandardAxiomsWitnesses

private theorem exists_filteredDriftDiffusion_brownian_witness (ι : Type*) [Fintype ι] (T : ℝ≥0) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → ℕ → C(unitInterval, ℝ))))
      (X : (ι → ℕ → C(unitInterval, ℝ)) → ℝ≥0 → EuclideanSpace ℝ ι),
      IsFilteredDriftDiffusion 0 T ℱ X (piGluedWienerProcess ι) (piGluedWienerMeasure ι) := by
  let X : (ι → ℕ → C(unitInterval, ℝ)) → ℝ≥0 → EuclideanSpace ℝ ι :=
    fun ω t ↦ WithLp.toLp 2 (fun i ↦ piGluedWienerProcess ι i t ω)
  let hmeas_raw : ∀ u : ℝ≥0,
      StronglyMeasurable (fun ω (i : ι) ↦ piGluedWienerProcess ι i u ω) := fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → ℕ → C(unitInterval, ℝ))) :=
    Filtration.natural (fun u ω (i : ι) ↦ piGluedWienerProcess ι i u ω) hmeas_raw
  refine ⟨ℱ, X, inferInstance, ?_, ?_, isIndepBrownian_piGluedWienerProcess ι,
    isFilteredIndepPreBrownian_piGluedWienerProcess ι, ?_⟩
  · intro ω
    have hcont_pi : Continuous (fun t : ℝ≥0 ↦ fun i : ι ↦ piGluedWienerProcess ι i t ω) :=
      continuous_pi fun i ↦ continuous_gluedWienerProcess (ω i)
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp hcont_pi
  · intro t
    have hmeas_pi : Measurable[ℱ t] (fun ω (i : ι) ↦ piGluedWienerProcess ι i t ω) :=
      (Filtration.stronglyAdapted_natural hmeas_raw t).measurable
    exact @Measurable.comp _ (ι → ℝ) (EuclideanSpace ℝ ι) (ℱ t) _ _ _ _
      (WithLp.measurable_toLp 2 (ι → ℝ)) hmeas_pi
  · intro i s _
    refine Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩
    · have hzero : (fun u : ℝ ↦ (0 : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) u
          (X ω u.toNNReal) i) = fun _ ↦ (0 : ℝ) := by
        ext; simp
      rw [hzero]
      exact intervalIntegrable_const
    · have h0 : X ω 0 i = 0 := by
        change gluedWienerProcess 0 (ω i) = 0
        exact gluedWienerProcess_zero (ω i)
      have hzero : (fun u : ℝ ↦ (0 : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) u
          (X ω u.toNNReal) i) = fun _ ↦ (0 : ℝ) := by
        ext; simp
      rw [h0, sub_zero, hzero, intervalIntegral.integral_zero, add_zero]

/-- **Canonical zero-drift Wiener realization (standard Lean axioms)**: on the product Wiener
path space `ι → ℕ → C(unitInterval, ℝ)` equipped with `piGluedWienerMeasure ι`, there exist a
filtration `ℱ` and a `EuclideanSpace ℝ ι`-valued continuous process `X` realizing
`IsFilteredDriftDiffusion 0 T ℱ X (piGluedWienerProcess ι) (piGluedWienerMeasure ι)`. -/
theorem exists_filteredDriftDiffusion_piGluedWienerProcess (ι : Type*) [Fintype ι] (T : ℝ≥0) :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → ℕ → C(unitInterval, ℝ))))
      (X : (ι → ℕ → C(unitInterval, ℝ)) → ℝ≥0 → EuclideanSpace ℝ ι),
      IsFilteredDriftDiffusion 0 T ℱ X (piGluedWienerProcess ι) (piGluedWienerMeasure ι) :=
  exists_filteredDriftDiffusion_brownian_witness ι T

/-- **Sharpness counterexample (standard Lean axioms)**: duplicating the 1D glued Wiener process
`gluedWienerProcess` across both coordinates of `Fin 2` under `stdWienerInfinitePi` cannot satisfy
`IsFilteredDriftDiffusion b T ℱ X` for any drift `b`, horizon `T`, filtration `ℱ`, or process
`X`, because the driving coordinates fail mutual independence
(`not_isIndepBrownian_diag_gluedWienerProcess`). -/
theorem not_isFilteredDriftDiffusion_diag_brownian
    (b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (T : ℝ≥0)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))))
    (X : (ℕ → C(unitInterval, ℝ)) → ℝ≥0 → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsFilteredDriftDiffusion b T ℱ X (fun (_ : Fin 2) ↦ gluedWienerProcess)
      stdWienerInfinitePi :=
  fun h ↦ not_isIndepBrownian_diag_gluedWienerProcess h.2.2.2.1

end StandardAxiomsWitnesses

end PaperLib.ProbabilityTheory
