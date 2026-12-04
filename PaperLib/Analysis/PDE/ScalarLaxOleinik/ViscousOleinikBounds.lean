/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.ViscousHigherRegularity
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.ViscousUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Parabolic Maximum Principles and Viscous Oleĭnik Bounds for Convex Conservation Laws

Establishes whole-space parabolic maximum principles for smooth mild solutions of the
unit-viscosity one-dimensional scalar conservation law
$\partial_t u + \partial_x (g(u)) = \partial_{xx} u$, the Bernstein–Oleĭnik upper gradient bound
$\partial_x u(t, x) \le 1 / (c t)$ for uniformly convex fluxes, and global existence of classical
viscous solutions satisfying uniform $L^\infty$ and lower one-sided Oleĭnik bounds for general
$L^\infty(\mathbb{R})$ initial data and arbitrary positive viscosity $\varepsilon > 0$.

## Main results

* `PaperLib.ConservationLaw.abs_le_of_isMildViscousSol_smooth`: whole-space parabolic $L^\infty$
  maximum
  principle for $C^2_b$ initial data and $C^2_b$ flux.
* `PaperLib.ConservationLaw.deriv_le_of_isMildViscousSol_smooth`: Bernstein–Oleĭnik upper bound
  $\partial_x u(t, x) \le 1 / (c t)$ for $C^2_b$ initial data and $C^3_b$ flux uniformly convex on
  $[-M, M]$.
* `PaperLib.ConservationLaw.hasLowerOleinikBound_of_isMildViscousSol_smooth`: one-sided lower
  Oleĭnik
  regularity for smooth mild viscous solutions.
* `PaperLib.ConservationLaw.exists_unitViscosity_sol_of_convex`: existence of a classical
  unit-viscosity
  solution for any $u_0 \in L^\infty(\mathbb{R})$ and $C^3$ flux uniformly convex on $[-M, M]$,
  retaining both the $L^\infty$ bound and the lower Oleĭnik bound.
* `PaperLib.ConservationLaw.exists_viscousConservationSolutionOn_of_convex`: viscosity-rescaled
  family of
  classical solutions for every $\varepsilon > 0$ with uniform $L^\infty$ and lower Oleĭnik bounds.

## Source correspondence

* `sec:slo-vob`: module overview.
* `thm:slo-vob-max-principle`: `PaperLib.ConservationLaw.abs_le_of_isMildViscousSol_smooth`.
* `thm:slo-vob-deriv-bound`: `PaperLib.ConservationLaw.deriv_le_of_isMildViscousSol_smooth`.
* `cor:slo-vob-oleinik-smooth`:
  `PaperLib.ConservationLaw.hasLowerOleinikBound_of_isMildViscousSol_smooth`.
* `thm:slo-vob-unit-visc-exist`: `PaperLib.ConservationLaw.exists_unitViscosity_sol_of_convex`.
* `thm:slo-vob-eps-visc-exist`:
  `PaperLib.ConservationLaw.exists_viscousConservationSolutionOn_of_convex`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped Convolution NNReal ENNReal

open ConservationLaw

namespace PaperLib.ConservationLaw

/-! ### Section 1: Elementary Calculus and Global Maximum Helpers -/

private lemma deriv_deriv_nonpos_of_isLocalMax {φ : ℝ → ℝ} {x₀ : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hmax : IsLocalMax φ x₀) :
    deriv (deriv φ) x₀ ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdφ1 : ContDiff ℝ 1 (deriv φ) :=
    (hφ.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  have hd0 : deriv φ x₀ = 0 := hmax.deriv_eq_zero
  have hhd2 : HasDerivAt (deriv φ) (deriv (deriv φ) x₀) x₀ :=
    (hdφ1.differentiable one_ne_zero x₀).hasDerivAt
  have hsl : Tendsto (slope (deriv φ) x₀) (𝓝[>] x₀) (𝓝 (deriv (deriv φ) x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hhd2).mono_left
      (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_gt hy)
  have hpos_ev : ∀ᶠ y in 𝓝[>] x₀, 0 < deriv φ y := by
    filter_upwards [hsl.eventually (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with y hy (hyx : x₀ < y)
    have hsub : 0 < y - x₀ := sub_pos.mpr hyx
    rw [slope_def_field, hd0, sub_zero, div_pos_iff_of_pos_right hsub] at hy
    exact hy
  have hmax_ev : ∀ᶠ y in 𝓝[>] x₀, φ y ≤ φ x₀ := hmax.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hpos_ev.and hmax_ev)
  have hx1 : x₀ < x₀ + δ / 2 := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hx1 hφ.continuous.continuousOn
    fun z _ ↦ (hφ1.differentiable one_ne_zero z).differentiableWithinAt
  have hξ_mem : ξ ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]
  have hξ_pos : 0 < deriv φ ξ := (hδ_prop ⟨hξ_mem, hξ.1⟩).1
  have hx1_mem : x₀ + δ / 2 ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
  have hle : φ (x₀ + δ / 2) ≤ φ x₀ := (hδ_prop ⟨hx1_mem, hx1⟩).2
  have hdiv_nonpos : (φ (x₀ + δ / 2) - φ x₀) / (x₀ + δ / 2 - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith

private lemma left_deriv_nonneg_of_isMaxOn_Icc {ψ : ℝ → ℝ} {T t₀ d : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (hmax : IsMaxOn ψ (Set.Icc 0 T) t₀)
    (hderiv : HasDerivAt ψ d t₀) : 0 ≤ d := by
  have hsl : Tendsto (slope ψ t₀) (𝓝[<] t₀) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono t₀ fun _ hs ↦ ne_of_lt hs)
  refine ge_of_tendsto hsl ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨hs.1.le, hs.2.le.trans ht₀T⟩))
    (sub_nonpos.mpr hs.2.le)

private lemma exists_global_max_on_Icc_univ {T B c : ℝ} (hT : 0 < T) (hc : 0 < c)
    {Φ : ℝ × ℝ → ℝ} (hΦ_cont : ContinuousOn Φ (Set.Icc 0 T ×ˢ Set.univ))
    (hΦ_bd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, Φ (t, x) ≤ B - c * x ^ 2) :
    ∃ t₀ ∈ Set.Icc 0 T, ∃ x₀ : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, Φ (t, x) ≤ Φ (t₀, x₀) := by
  set m₀ : ℝ := Φ (0, 0)
  set R : ℝ := max 1 (Real.sqrt ((|B - m₀| + 1) / c))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_sq : (|B - m₀| + 1) / c ≤ R ^ 2 := by
    have hnn : 0 ≤ (|B - m₀| + 1) / c := by positivity
    calc (|B - m₀| + 1) / c = Real.sqrt ((|B - m₀| + 1) / c) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hcR : B - m₀ < c * R ^ 2 := by
    have h1 : |B - m₀| + 1 ≤ R ^ 2 * c := (div_le_iff₀ hc).mp hR_sq
    linarith [le_abs_self (B - m₀)]
  set K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (-R) R
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨le_rfl, hT.le⟩, ⟨by linarith, hR_pos.le⟩⟩
  obtain ⟨⟨t₀, x₀⟩, hmem₀, hmax₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), h0_mem⟩ (hΦ_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
  refine ⟨t₀, hmem₀.1, x₀, fun t ht x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (-R) R
  · exact hmax₀ ⟨ht, hx⟩
  · have habs : R < |x| := by
      rw [Set.mem_Icc] at hx; push Not at hx
      by_cases hneg : x < -R
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith [hx (not_lt.mp hneg)])]; exact hx (not_lt.mp hneg)
    have hxsq : R ^ 2 < x ^ 2 := by
      rw [← sq_abs x]; exact pow_lt_pow_left₀ habs hR_pos.le (by norm_num)
    exact (by nlinarith [hΦ_bd t ht x] : Φ (t, x) < m₀).le.trans (hmax₀ h0_mem)

private lemma two_mul_abs_le_one_add_sq (x : ℝ) : 2 * |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma deriv_quad_barrier (E x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ E * (1 + y ^ 2)) (2 * E * x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  exact (h1.const_mul E).congr_deriv (by ring)

private lemma deriv_deriv_quad_barrier (E x : ℝ) :
    HasDerivAt (deriv fun y : ℝ ↦ E * (1 + y ^ 2)) (2 * E) x := by
  rw [show (deriv fun y : ℝ ↦ E * (1 + y ^ 2)) = fun y ↦ (2 * E) * y from
    funext fun y ↦ (deriv_quad_barrier E y).deriv]
  simpa using (hasDerivAt_id x).const_mul (2 * E)

private lemma le_of_parabolic_max_principle {T B₁ M : ℝ} (hT : 0 < T) (hB₁ : 0 ≤ B₁)
    {w b : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    (hw_bdd : ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, w t x ≤ B)
    (hw₀ : ∀ x : ℝ, w 0 x ≤ M)
    (hw_c2 : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (w t))
    (hb_bd : ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ, |b t x| ≤ B₁)
    (hw_pde : ∀ t ∈ Set.Ioc 0 T, ∀ x : ℝ,
      HasDerivAt (fun s ↦ w s x) (deriv (deriv (w t)) x + b t x * deriv (w t) x) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, w t x ≤ M := by
  obtain ⟨B, hB⟩ := hw_bdd
  set Λ : ℝ := B₁ + 3
  have hΛ : 0 < Λ := by dsimp only [Λ]; linarith
  have hdelta : ∀ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      w t x - δ * Real.exp (Λ * t) * (1 + x ^ 2) ≤ M := by
    intro δ hδ t ht x
    set Φ : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 - δ * Real.exp (Λ * p.1) * (1 + p.2 ^ 2)
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T ×ˢ Set.univ) :=
      hw_cont.sub (((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
          (continuous_const.add (continuous_snd.pow 2))).continuousOn)
    have hΦ_bd : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ, Φ (s, y) ≤ B - δ * y ^ 2 := by
      intro s hs y
      have hexp : 1 ≤ Real.exp (Λ * s) := Real.one_le_exp (mul_nonneg hΛ.le hs.1)
      have h1 : δ * y ^ 2 ≤ δ * Real.exp (Λ * s) * (1 + y ^ 2) :=
        (by nlinarith [sq_nonneg y] : δ * y ^ 2 ≤ δ * (1 + y ^ 2)).trans
          (mul_le_mul_of_nonneg_right
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hδ.le) (by positivity))
      dsimp only [Φ]; linarith [hB s hs y]
    obtain ⟨t₀, ht₀, x₀, hmax⟩ := exists_global_max_on_Icc_univ hT hδ hΦ_cont hΦ_bd
    refine (hmax t ht x).trans ?_
    by_cases ht₀_pos : 0 < t₀
    · exfalso
      have ht₀_ioc : t₀ ∈ Set.Ioc 0 T := ⟨ht₀_pos, ht₀.2⟩
      set E : ℝ := δ * Real.exp (Λ * t₀)
      have hE : 0 < E := mul_pos hδ (Real.exp_pos _)
      set φ : ℝ → ℝ := fun y ↦ Φ (t₀, y)
      have hφ_c2 : ContDiff ℝ 2 φ :=
        show ContDiff ℝ 2 (fun y ↦ w t₀ y - E * (1 + y ^ 2)) from
          (hw_c2 t₀ ht₀_ioc).sub (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2)))
      have hφ_max : IsLocalMax φ x₀ :=
        (isMaxOn_univ_iff.mpr fun y ↦ hmax t₀ ht₀ y).isLocalMax Filter.univ_mem
      have hdw_at : HasDerivAt (w t₀) (deriv (w t₀) x₀) x₀ :=
        ((hw_c2 t₀ ht₀_ioc).differentiable (by norm_num) x₀).hasDerivAt
      have hdw_eq : deriv (w t₀) x₀ = 2 * E * x₀ := sub_eq_zero.mp <| by
        have h1 := (hdw_at.sub (deriv_quad_barrier E x₀)).deriv
        simpa only [φ, Φ, E] using h1.symm.trans hφ_max.deriv_eq_zero
      have hddw_le : deriv (deriv (w t₀)) x₀ ≤ 2 * E := by
        have hφ_d : deriv φ = fun y ↦ deriv (w t₀) y - deriv (fun z ↦ E * (1 + z ^ 2)) y :=
          funext fun y ↦ by
            rw [(deriv_quad_barrier E y).deriv]
            exact (((hw_c2 t₀ ht₀_ioc).differentiable (by norm_num) y).hasDerivAt.sub
              (deriv_quad_barrier E y)).deriv
        have hddφ_at : HasDerivAt (deriv φ) (deriv (deriv (w t₀)) x₀ - 2 * E) x₀ := by
          rw [hφ_d]
          have hdw_c1 : ContDiff ℝ 1 (deriv (w t₀)) :=
            ((hw_c2 t₀ ht₀_ioc).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
          exact (hdw_c1.differentiable one_ne_zero x₀).hasDerivAt.sub
            (deriv_deriv_quad_barrier E x₀)
        have hle0 := deriv_deriv_nonpos_of_isLocalMax hφ_c2 hφ_max
        rw [hddφ_at.deriv] at hle0
        linarith
      set ψ : ℝ → ℝ := fun s ↦ Φ (s, x₀)
      have hψ_max : IsMaxOn ψ (Set.Icc 0 T) t₀ := fun s hs ↦ hmax s hs x₀
      have hexp_d : HasDerivAt (fun s ↦ δ * Real.exp (Λ * s) * (1 + x₀ ^ 2))
          (Λ * E * (1 + x₀ ^ 2)) t₀ := by
        have h1 : HasDerivAt (fun s ↦ Real.exp (Λ * s)) (Real.exp (Λ * t₀) * Λ) t₀ := by
          simpa using ((hasDerivAt_id t₀).const_mul Λ).exp
        exact ((h1.const_mul δ).mul_const (1 + x₀ ^ 2)).congr_deriv (by dsimp only [E]; ring)
      have hψ_d : HasDerivAt ψ
          (deriv (deriv (w t₀)) x₀ + b t₀ x₀ * deriv (w t₀) x₀ - Λ * E * (1 + x₀ ^ 2)) t₀ :=
        (hw_pde t₀ ht₀_ioc x₀).sub hexp_d
      have hnonneg := left_deriv_nonneg_of_isMaxOn_Icc ht₀_pos ht₀.2 hψ_max hψ_d
      have hterm1 : deriv (deriv (w t₀)) x₀ ≤ 2 * E * (1 + x₀ ^ 2) := by
        nlinarith [sq_nonneg x₀]
      have hterm2 : b t₀ x₀ * deriv (w t₀) x₀ ≤ B₁ * E * (1 + x₀ ^ 2) := by
        calc b t₀ x₀ * deriv (w t₀) x₀
            ≤ |b t₀ x₀ * deriv (w t₀) x₀| := le_abs_self _
          _ = |b t₀ x₀| * (2 * |x₀|) * E := by
              rw [hdw_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos hE]; ring
          _ ≤ B₁ * (1 + x₀ ^ 2) * E := by
              have h1 := mul_le_mul (hb_bd t₀ ht₀_ioc x₀) (two_mul_abs_le_one_add_sq x₀)
                (by positivity) hB₁
              exact mul_le_mul_of_nonneg_right h1 hE.le
          _ = B₁ * E * (1 + x₀ ^ 2) := by ring
      have hpos_bar : 0 < E * (1 + x₀ ^ 2) := mul_pos hE (by positivity)
      dsimp only [Λ] at hnonneg
      linarith
    · have ht₀_zero : t₀ = 0 := le_antisymm (not_lt.mp ht₀_pos) ht₀.1
      subst ht₀_zero
      have hpos_bar : 0 ≤ δ * Real.exp (Λ * 0) * (1 + x₀ ^ 2) := by positivity
      dsimp only [Φ]
      linarith [hw₀ x₀]
  intro t ht x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c_tx : ℝ := Real.exp (Λ * t) * (1 + x ^ 2)
  have hc_tx : 0 < c_tx := mul_pos (Real.exp_pos _) (by positivity)
  have h1 := hdelta (ε / c_tx) (div_pos hε hc_tx) t ht x
  have hsimp : ε / c_tx * Real.exp (Λ * t) * (1 + x ^ 2) = ε := by
    dsimp only [c_tx]; field_simp [hc_tx.ne']
  linarith

/-! ### Section 2: Smooth Maximum Principle and Bernstein–Oleĭnik Bounds -/

/-- Whole-space parabolic $L^\infty$ maximum principle for global mild viscous solutions with
$C^2_b$ initial datum and $C^2_b$ flux. -/
theorem abs_le_of_isMildViscousSol_smooth {g u₀ : ℝ → ℝ} {B₀ B₁ B₂ M M₁ M₂ : ℝ}
    (hg : ContDiff ℝ 2 g) (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁ ∧ |deriv (deriv g) s| ≤ B₂)
    (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀_bd : ∀ x, |u₀ x| ≤ M ∧ |deriv u₀ x| ≤ M₁ ∧ |deriv (deriv u₀) x| ≤ M₂)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) :
    ∀ t > 0, ∀ x : ℝ, |u t x| ≤ M := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hg_bd 0).2.1
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hu₀_bd 0).2.1
  have hu₀_c1 : ContDiff ℝ 1 u₀ := hu₀.of_le (by norm_num)
  have hu₀_lip : LipschitzWith ⟨M₁, hM₁⟩ u₀ :=
    lipschitzWith_of_nnNorm_deriv_le (hu₀_c1.differentiable one_ne_zero)
      (fun x ↦ by exact_mod_cast (hu₀_bd x).2.1)
  have hu₀_uc : UniformContinuous u₀ := hu₀_lip.uniformContinuous
  have hu₀_meas : AEStronglyMeasurable u₀ volume := hu₀.continuous.aestronglyMeasurable
  have hu₀_ae : ∀ᵐ x, |u₀ x| ≤ M := Eventually.of_forall fun x ↦ (hu₀_bd x).1
  obtain ⟨hu_zero, hu_reg, _⟩ := (isMildViscousSol_iff g u₀ u).mp hu
  obtain ⟨hu_c2, _, hu_pde⟩ := isMildViscousSol_classical_pde hg hg_bd hu₀_meas hu₀_ae hu
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  intro T hT x
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) :=
    isMildViscousSol_continuousOn_Icc_of_uniformContinuous (fun s ↦ (hg_bd s).1) hu₀_uc
      (fun y ↦ (hu₀_bd y).1) hu hT
  obtain ⟨B, hB⟩ := (hu_reg T hT).2
  have hu_bdd : ∀ t ∈ Set.Icc 0 T, ∀ y : ℝ, |u t y| ≤ max B M := fun t ht y ↦ by
    by_cases ht0 : 0 < t
    · exact (hB t ⟨ht0, ht.2⟩ y).trans (le_max_left _ _)
    · have : t = 0 := le_antisymm (not_lt.mp ht0) ht.1
      subst this; rw [hu_zero]; exact (hu₀_bd y).1.trans (le_max_right _ _)
  set b : ℝ → ℝ → ℝ := fun t y ↦ -deriv g (u t y)
  have hb_bd : ∀ t ∈ Set.Ioc 0 T, ∀ y : ℝ, |b t y| ≤ B₁ := fun t _ y ↦ by
    dsimp only [b]; rw [abs_neg]; exact (hg_bd _).2.1
  have hu_pde' : ∀ t ∈ Set.Ioc 0 T, ∀ y : ℝ,
      HasDerivAt (fun s ↦ u s y) (deriv (deriv (u t)) y + b t y * deriv (u t) y) t := by
    intro t ht y
    have hcomp : deriv (fun z ↦ g (u t z)) y = deriv g (u t y) * deriv (u t) y :=
      deriv_comp y (hg_diff (u t y)) ((hu_c2 t ht.1).differentiable (by norm_num) y)
    refine (hu_pde t ht.1 y).congr_deriv ?_
    rw [hcomp]; dsimp only [b]; ring
  have hupper : u T x ≤ M :=
    le_of_parabolic_max_principle hT hB₁ hu_cont
      ⟨max B M, fun t ht y ↦ (le_abs_self _).trans (hu_bdd t ht y)⟩
      (fun y ↦ by rw [hu_zero]; exact (le_abs_self _).trans (hu₀_bd y).1)
      (fun t ht ↦ hu_c2 t ht.1) hb_bd hu_pde' T ⟨hT.le, le_rfl⟩ x
  have hlower : -u T x ≤ M :=
    le_of_parabolic_max_principle (w := fun t y ↦ -u t y) hT hB₁ hu_cont.neg
      ⟨max B M, fun t ht y ↦ (neg_le_abs _).trans (hu_bdd t ht y)⟩
      (fun y ↦ by rw [hu_zero]; exact (neg_le_abs _).trans (hu₀_bd y).1)
      (fun t ht ↦ (hu_c2 t ht.1).neg) hb_bd
      (fun t ht y ↦ by
        refine (hu_pde' t ht y).neg.congr_deriv ?_
        have hd1 : deriv (fun z ↦ -u t z) = fun z ↦ -deriv (u t) z := funext fun _ ↦ deriv.neg
        have hd2 : deriv (deriv (fun z ↦ -u t z)) y = -deriv (deriv (u t)) y := by
          rw [hd1]; exact deriv.neg
        rw [hd2, hd1]; ring)
      T ⟨hT.le, le_rfl⟩ x
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Whole-space Bernstein–Oleĭnik upper gradient bound $\partial_x u(t, x) \le 1 / (c t)$ for
smooth mild viscous solutions with $C^2_b$ initial datum and $C^3_b$ flux uniformly convex on
$[-M, M]$. -/
theorem deriv_le_of_isMildViscousSol_smooth {g u₀ : ℝ → ℝ} {B₀ B₁ B₂ B₃ M M₁ M₂ c : ℝ}
    (hg : ContDiff ℝ 3 g)
    (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁ ∧ |deriv (deriv g) s| ≤ B₂ ∧
      |deriv (deriv (deriv g)) s| ≤ B₃)
    (hc : 0 < c) (hconv : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv g) s)
    (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀_bd : ∀ x, |u₀ x| ≤ M ∧ |deriv u₀ x| ≤ M₁ ∧ |deriv (deriv u₀) x| ≤ M₂)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) :
    ∀ t > 0, ∀ x : ℝ, deriv (u t) x ≤ 1 / (c * t) := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hg_bd 0).2.1
  have hu₀_meas : AEStronglyMeasurable u₀ volume := hu₀.continuous.aestronglyMeasurable
  have hu₀_ae : ∀ᵐ x, |u₀ x| ≤ M := Eventually.of_forall fun x ↦ (hu₀_bd x).1
  have hu_abs : ∀ t > 0, ∀ x : ℝ, |u t x| ≤ M :=
    abs_le_of_isMildViscousSol_smooth (hg.of_le (by norm_num))
      (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1, (hg_bd s).2.2.1⟩) hu₀ hu₀_bd hu
  obtain ⟨hu_c3, _, hv_pde⟩ := isMildViscousSol_deriv_pde hg hg_bd hu₀_meas hu₀_ae hu
  intro T hT x
  set v : ℝ → ℝ → ℝ := fun s y ↦ deriv (u s) y
  obtain ⟨_, hv_cont, ⟨Bv, hBv⟩, _, _⟩ :=
    isMildViscousSol_deriv_continuousOn_Icc_of_smooth (hg.of_le (by norm_num))
      (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1⟩) hu₀ hu₀_bd hu hT
  set Λ : ℝ := B₁ + 2
  have hΛ : 0 < Λ := by dsimp only [Λ]; linarith
  have hdelta : ∀ δ > 0, T * v T x - δ * Real.exp (Λ * T) * (1 + x ^ 2) ≤ 1 / c := by
    intro δ hδ
    set Φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * v p.1 p.2 - δ * Real.exp (Λ * p.1) * (1 + p.2 ^ 2)
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T ×ˢ Set.univ) :=
      (continuous_fst.continuousOn.mul hv_cont).sub
        (((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
            (continuous_const.add (continuous_snd.pow 2))).continuousOn)
    have hΦ_bd : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ, Φ (s, y) ≤ T * Bv - δ * y ^ 2 := by
      intro s hs y
      have h1 : s * v s y ≤ T * Bv :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hs.1).trans
          (mul_le_mul hs.2 (hBv s hs y) (abs_nonneg _) hT.le)
      have hexp : 1 ≤ Real.exp (Λ * s) := Real.one_le_exp (mul_nonneg hΛ.le hs.1)
      have h2 : δ * y ^ 2 ≤ δ * Real.exp (Λ * s) * (1 + y ^ 2) :=
        (by nlinarith [sq_nonneg y] : δ * y ^ 2 ≤ δ * (1 + y ^ 2)).trans
          (mul_le_mul_of_nonneg_right
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hδ.le) (by positivity))
      dsimp only [Φ]; linarith
    obtain ⟨t₀, ht₀, x₀, hmax⟩ := exists_global_max_on_Icc_univ hT hδ hΦ_cont hΦ_bd
    refine (hmax T ⟨hT.le, le_rfl⟩ x).trans ?_
    by_contra hgt; push Not at hgt
    have ht₀_pos : 0 < t₀ := by
      by_contra hle
      have ht₀0 : t₀ = 0 := le_antisymm (not_lt.mp hle) ht₀.1
      subst ht₀0
      have hneg : Φ (0, x₀) < 0 := by
        dsimp only [Φ]; simp only [zero_mul, mul_zero, Real.exp_zero, mul_one, zero_sub]
        linarith [mul_pos hδ (by positivity : (0 : ℝ) < 1 + x₀ ^ 2)]
      linarith [one_div_pos.mpr hc]
    set E : ℝ := δ * Real.exp (Λ * t₀)
    have hE : 0 < E := mul_pos hδ (Real.exp_pos _)
    have hv_c2 : ContDiff ℝ 2 (v t₀) :=
      ((hu_c3 t₀ ht₀_pos).of_le (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).deriv'
    set φ : ℝ → ℝ := fun y ↦ Φ (t₀, y)
    have hφ_c2 : ContDiff ℝ 2 φ :=
      show ContDiff ℝ 2 (fun y ↦ t₀ * v t₀ y - E * (1 + y ^ 2)) from
        (contDiff_const.mul hv_c2).sub
          (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2)))
    have hφ_max : IsLocalMax φ x₀ :=
      (isMaxOn_univ_iff.mpr fun y ↦ hmax t₀ ht₀ y).isLocalMax Filter.univ_mem
    have hdv_at : HasDerivAt (v t₀) (deriv (v t₀) x₀) x₀ :=
      (hv_c2.differentiable (by norm_num) x₀).hasDerivAt
    have hdv_eq : t₀ * deriv (v t₀) x₀ = 2 * E * x₀ := by
      have h1 := ((hdv_at.const_mul t₀).sub (deriv_quad_barrier E x₀)).deriv
      have h2 : deriv φ x₀ = 0 := hφ_max.deriv_eq_zero
      have hsub : t₀ * deriv (v t₀) x₀ - 2 * E * x₀ = 0 := by
        simpa only [φ, Φ, E] using h1.symm.trans h2
      exact sub_eq_zero.mp hsub
    have hddv_le : t₀ * deriv (deriv (v t₀)) x₀ ≤ 2 * E := by
      have hφ_d : deriv φ = fun y ↦ t₀ * deriv (v t₀) y - deriv (fun z ↦ E * (1 + z ^ 2)) y := by
        ext y
        rw [(deriv_quad_barrier E y).deriv]
        exact (((hv_c2.differentiable (by norm_num) y).hasDerivAt.const_mul t₀).sub
          (deriv_quad_barrier E y)).deriv
      have hddφ_at : HasDerivAt (deriv φ) (t₀ * deriv (deriv (v t₀)) x₀ - 2 * E) x₀ := by
        rw [hφ_d]
        have hdv_c1 : ContDiff ℝ 1 (deriv (v t₀)) :=
          (hv_c2.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
        exact ((hdv_c1.differentiable one_ne_zero x₀).hasDerivAt.const_mul t₀).sub
          (deriv_deriv_quad_barrier E x₀)
      have hle0 := deriv_deriv_nonpos_of_isLocalMax hφ_c2 hφ_max
      rw [hddφ_at.deriv] at hle0
      linarith
    set ψ : ℝ → ℝ := fun s ↦ Φ (s, x₀)
    have hψ_max : IsMaxOn ψ (Set.Icc 0 T) t₀ := fun s hs ↦ hmax s hs x₀
    have hexp_d : HasDerivAt (fun s ↦ δ * Real.exp (Λ * s) * (1 + x₀ ^ 2))
        (Λ * E * (1 + x₀ ^ 2)) t₀ := by
      have h1 : HasDerivAt (fun s ↦ Real.exp (Λ * s)) (Real.exp (Λ * t₀) * Λ) t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul Λ).exp
      exact ((h1.const_mul δ).mul_const (1 + x₀ ^ 2)).congr_deriv (by dsimp only [E]; ring)
    set vt : ℝ := deriv (deriv (v t₀)) x₀ -
      (deriv (deriv g) (u t₀ x₀) * (v t₀ x₀) ^ 2 + deriv g (u t₀ x₀) * deriv (v t₀) x₀)
    have hmul_d : HasDerivAt (fun s ↦ s * v s x₀) (v t₀ x₀ + t₀ * vt) t₀ :=
      ((hasDerivAt_id' t₀).mul (hv_pde t₀ ht₀_pos x₀)).congr_deriv (by dsimp only [v, vt]; ring)
    have hψ_d : HasDerivAt ψ (v t₀ x₀ + t₀ * vt - Λ * E * (1 + x₀ ^ 2)) t₀ :=
      hmul_d.sub hexp_d
    have hnonneg : 0 ≤ v t₀ x₀ + t₀ * vt - Λ * E * (1 + x₀ ^ 2) :=
      left_deriv_nonneg_of_isMaxOn_Icc ht₀_pos ht₀.2 hψ_max hψ_d
    have hmul_nonneg : 0 ≤ t₀ * (v t₀ x₀ + t₀ * vt - Λ * E * (1 + x₀ ^ 2)) :=
      mul_nonneg ht₀_pos.le hnonneg
    set z : ℝ := t₀ * v t₀ x₀
    have hz_gt : 1 / c < z := by
      have hbar : 0 < E * (1 + x₀ ^ 2) := mul_pos hE (by positivity)
      dsimp only [z, Φ, E] at hgt ⊢; linarith
    have hz_pos : 0 < z := lt_trans (one_div_pos.mpr hc) hz_gt
    have hg'' : c ≤ deriv (deriv g) (u t₀ x₀) :=
      hconv (u t₀ x₀) (abs_le.mp (hu_abs t₀ ht₀_pos x₀))
    have hfirst_neg : z - deriv (deriv g) (u t₀ x₀) * z ^ 2 < 0 := by
      have hcz : 1 < c * z := by rwa [div_lt_iff₀ hc, mul_comm] at hz_gt
      have h1 : z < c * z ^ 2 := by nlinarith
      have h2 : c * z ^ 2 ≤ deriv (deriv g) (u t₀ x₀) * z ^ 2 :=
        mul_le_mul_of_nonneg_right hg'' (sq_nonneg z)
      linarith
    have hterm_xx : t₀ * deriv (deriv (v t₀)) x₀ ≤ 2 * E * (1 + x₀ ^ 2) := by
      nlinarith [sq_nonneg x₀]
    have hterm_x : -deriv g (u t₀ x₀) * (t₀ * deriv (v t₀) x₀) ≤ B₁ * E * (1 + x₀ ^ 2) := by
      calc -deriv g (u t₀ x₀) * (t₀ * deriv (v t₀) x₀)
          ≤ |-deriv g (u t₀ x₀) * (t₀ * deriv (v t₀) x₀)| := le_abs_self _
        _ = |deriv g (u t₀ x₀)| * (2 * |x₀|) * E := by
            rw [hdv_eq, abs_mul, abs_neg, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hE]; ring
        _ ≤ B₁ * (1 + x₀ ^ 2) * E := by
            have h1 := mul_le_mul (hg_bd (u t₀ x₀)).2.1 (two_mul_abs_le_one_add_sq x₀)
              (by positivity) hB₁
            exact mul_le_mul_of_nonneg_right h1 hE.le
        _ = B₁ * E * (1 + x₀ ^ 2) := by ring
    have hsecond_nonpos :
        t₀ * (t₀ * deriv (deriv (v t₀)) x₀ - deriv g (u t₀ x₀) * (t₀ * deriv (v t₀) x₀) -
          Λ * E * (1 + x₀ ^ 2)) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le ?_
      dsimp only [Λ]; linarith
    have hident : t₀ * (v t₀ x₀ + t₀ * vt - Λ * E * (1 + x₀ ^ 2)) =
        (z - deriv (deriv g) (u t₀ x₀) * z ^ 2) +
          t₀ * (t₀ * deriv (deriv (v t₀)) x₀ - deriv g (u t₀ x₀) * (t₀ * deriv (v t₀) x₀) -
            Λ * E * (1 + x₀ ^ 2)) := by
      dsimp only [z, vt]; ring
    linarith
  have hprod : T * v T x ≤ 1 / c := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set c_Tx : ℝ := Real.exp (Λ * T) * (1 + x ^ 2)
    have hc_Tx : 0 < c_Tx := mul_pos (Real.exp_pos _) (by positivity)
    have h1 := hdelta (ε / c_Tx) (div_pos hε hc_Tx)
    have hsimp : ε / c_Tx * Real.exp (Λ * T) * (1 + x ^ 2) = ε := by
      dsimp only [c_Tx]; field_simp [hc_Tx.ne']
    linarith
  rw [show 1 / (c * T) = (1 / c) / T by field_simp [hc.ne', hT.ne'], le_div_iff₀' hT]
  exact hprod

/-- One-sided lower Oleĭnik regularity for smooth mild viscous solutions with $C^2_b$ initial
datum and $C^3_b$ flux uniformly convex on $[-M, M]$. -/
theorem hasLowerOleinikBound_of_isMildViscousSol_smooth {g u₀ : ℝ → ℝ}
    {B₀ B₁ B₂ B₃ M M₁ M₂ c : ℝ}
    (hg : ContDiff ℝ 3 g)
    (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁ ∧ |deriv (deriv g) s| ≤ B₂ ∧
      |deriv (deriv (deriv g)) s| ≤ B₃)
    (hc : 0 < c) (hconv : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv g) s)
    (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀_bd : ∀ x, |u₀ x| ≤ M ∧ |deriv u₀ x| ≤ M₁ ∧ |deriv (deriv u₀) x| ≤ M₂)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) :
    ∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (u t) 0 := by
  have hu₀_meas : AEStronglyMeasurable u₀ volume := hu₀.continuous.aestronglyMeasurable
  have hu₀_ae : ∀ᵐ x, |u₀ x| ≤ M := Eventually.of_forall fun x ↦ (hu₀_bd x).1
  obtain ⟨hu_c3, _, _⟩ := isMildViscousSol_deriv_pde hg hg_bd hu₀_meas hu₀_ae hu
  have hderiv := deriv_le_of_isMildViscousSol_smooth hg hg_bd hc hconv hu₀ hu₀_bd hu
  intro t ht x₁ x₂ hx
  have hdiff : Differentiable ℝ (u t) := (hu_c3 t ht).differentiable (by norm_num)
  obtain ⟨ξ, _, hslope⟩ := exists_deriv_eq_slope (u t) hx hdiff.continuous.continuousOn
    (fun y _ ↦ hdiff.differentiableAt.differentiableWithinAt)
  have hle : (u t x₂ - u t x₁) / (x₂ - x₁) ≤ 1 / (c * t) := hslope ▸ hderiv t ht ξ
  have hpos : 0 < x₂ - x₁ := sub_pos.mpr hx
  have := (div_le_iff₀ hpos).mp hle
  linarith

/-! ### Section 3: Mollification, Weighted $L^1$ Transfer, and General Existence -/

private lemma abs_deriv_le_norm_iteratedFDeriv_one (h : ℝ → ℝ) (x : ℝ) :
    |deriv h x| ≤ ‖iteratedFDeriv ℝ 1 h x‖ := by
  rw [← iteratedDeriv_one, iteratedDeriv_eq_iteratedFDeriv, ← Real.norm_eq_abs]
  simpa using (iteratedFDeriv ℝ 1 h x).le_opNorm (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma abs_deriv_deriv_le_norm_iteratedFDeriv_two (h : ℝ → ℝ) (x : ℝ) :
    |deriv (deriv h) x| ≤ ‖iteratedFDeriv ℝ 2 h x‖ := by
  have h2 : iteratedDeriv 2 h x = deriv (deriv h) x := by simp [iteratedDeriv_succ]
  rw [← h2, iteratedDeriv_eq_iteratedFDeriv, ← Real.norm_eq_abs]
  simpa using (iteratedFDeriv ℝ 2 h x).le_opNorm (fun _ : Fin 2 ↦ (1 : ℝ))

private lemma tendsto_integral_viscousWeight_compl_Icc :
    Tendsto (fun k : ℕ ↦ ∫ x in (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ, viscousWeight x) atTop (𝓝 0) := by
  have hrewrite : (fun k : ℕ ↦ ∫ x in (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ, viscousWeight x) =
      fun k : ℕ ↦ ∫ x : ℝ, (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ.indicator viscousWeight x :=
    funext fun k ↦ (integral_indicator measurableSet_Icc.compl).symm
  rw [hrewrite, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence viscousWeight
    (fun k ↦ contDiff_viscousWeight.continuous.aestronglyMeasurable.indicator
      measurableSet_Icc.compl)
    integrable_viscousWeight
    (fun k ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (viscousWeight_pos x).le]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact (viscousWeight_pos x).le)
    (Eventually.of_forall fun x ↦ ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun k hk ↦ ?_
  have habs : |x| ≤ (k : ℝ) := (Nat.le_ceil |x|).trans (by exact_mod_cast hk)
  have hmem : x ∈ Set.Icc (-(k : ℝ)) (k : ℝ) := abs_le.mp habs
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _

private lemma tendsto_weighted_l1_heatKernel_mollify {u₀ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M) :
    Tendsto
      (fun n : ℕ ↦ ∫ x, |(TauCeti.heatKernel (1 / ((n : ℝ) + 1)) ⋆ u₀) x - u₀ x| *
        viscousWeight x)
      atTop (𝓝 0) := by
  have hnorm_u₀ : ∀ᵐ y, ‖u₀ y‖ ≤ M := hu₀_bd.mono fun _ hy ↦ by rwa [Real.norm_eq_abs]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_tend : Tendsto
      (fun k : ℕ ↦ (2 * M) * ∫ x in (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ, viscousWeight x)
      atTop (𝓝 0) := by
    simpa using tendsto_integral_viscousWeight_compl_Icc.const_mul (2 * M)
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htail_tend (ε / 2) (by positivity))
  have hk_lt : (2 * M) * ∫ x in (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ, viscousWeight x < ε / 2 := by
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Icc.compl fun x _ ↦ (viscousWeight_pos x).le))] at h1
    exact h1
  set K : Set ℝ := Set.Icc (-(k : ℝ)) (k : ℝ)
  have hK_cpt : IsCompact K := isCompact_Icc
  have hK_meas : MeasurableSet K := measurableSet_Icc
  have hδ_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
       Eventually.of_forall fun n ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
  have hlp_tend : Tendsto
      (fun n : ℕ ↦ (eLpNorm (fun x ↦ (TauCeti.heatKernel (1 / ((n : ℝ) + 1)) ⋆ u₀) x - u₀ x)
        1 (volume.restrict K)).toReal)
      atTop (𝓝 0) := by
    have h1 := (tendsto_eLpNorm_heatKernel_conv_zero hu₀_meas hu₀_bd hK_cpt).comp hδ_tend
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlp_tend (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  set v : ℝ → ℝ := TauCeti.heatKernel δ ⋆ u₀
  have hv_cont : Continuous v :=
    (TauCeti.contDiff_heatKernel_convolution (E := ℝ) (F := ℝ) hδ hnorm_u₀).continuous
  have hv_bd : ∀ x, |v x| ≤ M := fun x ↦ by
    simpa only [Real.norm_eq_abs] using
      TauCeti.norm_heatKernel_convolution_le (E := ℝ) (F := ℝ) hδ hnorm_u₀ x
  have hmeas_sub : AEStronglyMeasurable (fun x ↦ v x - u₀ x) volume :=
    hv_cont.aestronglyMeasurable.sub hu₀_meas
  have hbound_sub : ∀ᵐ x, |v x - u₀ x| ≤ 2 * M :=
    hu₀_bd.mono fun x hx ↦ (abs_sub _ _).trans (by linarith [hv_bd x])
  have hint_full : Integrable (fun x ↦ |v x - u₀ x| * viscousWeight x) volume := by
    refine (integrable_viscousWeight.const_mul (2 * M)).mono'
      (hmeas_sub.norm.mul contDiff_viscousWeight.continuous.aestronglyMeasurable) ?_
    filter_upwards [hbound_sub] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le)]
    exact mul_le_mul_of_nonneg_right hx (viscousWeight_pos x).le
  have hint_K_sub : IntegrableOn (fun x ↦ v x - u₀ x) K volume := by
    have hfin : volume K ≠ ∞ := (hK_cpt.measure_lt_top (μ := volume)).ne
    refine (integrableOn_const (C := 2 * M) hfin).mono' hmeas_sub.restrict ?_
    filter_upwards [ae_restrict_of_ae hbound_sub] with x hx
    rwa [Real.norm_eq_abs]
  have hint_K : IntegrableOn (fun x ↦ |v x - u₀ x|) K volume := hint_K_sub.norm
  have hsplit : ∫ x, |v x - u₀ x| * viscousWeight x =
      (∫ x in K, |v x - u₀ x| * viscousWeight x) +
        (∫ x in Kᶜ, |v x - u₀ x| * viscousWeight x) :=
    (integral_add_compl hK_meas hint_full).symm
  have hpart_K : ∫ x in K, |v x - u₀ x| * viscousWeight x < ε / 2 := by
    have hle1 : ∫ x in K, |v x - u₀ x| * viscousWeight x ≤ ∫ x in K, |v x - u₀ x| :=
      setIntegral_mono_on hint_full.integrableOn hint_K hK_meas fun x _ ↦
        mul_le_of_le_one_right (abs_nonneg _) (viscousWeight_le_one x)
    have heq_lp : ∫ x in K, |v x - u₀ x| =
        (eLpNorm (fun x ↦ v x - u₀ x) 1 (volume.restrict K)).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint_K_sub.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_K_sub,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [Real.norm_eq_abs]
    have hlt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hlt
    exact hle1.trans_lt (heq_lp ▸ hlt)
  have hpart_compl : ∫ x in Kᶜ, |v x - u₀ x| * viscousWeight x < ε / 2 := by
    have hle2 : ∫ x in Kᶜ, |v x - u₀ x| * viscousWeight x ≤
        ∫ x in Kᶜ, (2 * M) * viscousWeight x := by
      refine integral_mono_ae hint_full.integrableOn
        (integrable_viscousWeight.const_mul (2 * M)).integrableOn ?_
      filter_upwards [ae_restrict_of_ae hbound_sub] with x hx
      exact mul_le_mul_of_nonneg_right hx (viscousWeight_pos x).le
    rw [integral_const_mul] at hle2
    exact hle2.trans_lt hk_lt
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le),
    hsplit]
  linarith

private lemma tendsto_setIntegral_abs_sub_Ioo_zero {f : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (hf_cont : ∀ n, Continuous (f n)) (hh_cont : Continuous h)
    (hint : ∀ n, Integrable (fun x ↦ |f n x - h x| * viscousWeight x) volume)
    (htend : Tendsto (fun n ↦ ∫ x, |f n x - h x| * viscousWeight x) atTop (𝓝 0))
    {a b : ℝ} :
    Tendsto (fun n ↦ ∫ x in Set.Ioo a b, |f n x - h x|) atTop (𝓝 0) := by
  set R : ℝ := max |a| |b|
  set m : ℝ := viscousWeight R
  have hm : 0 < m := viscousWeight_pos R
  have hweight_lb : ∀ x ∈ Set.Ioo a b, m ≤ viscousWeight x := fun x hx ↦ by
    have habs : |x| ≤ R := abs_le.mpr
      ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
       by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
    have hsq : 1 + x ^ 2 ≤ 1 + R ^ 2 := by
      rw [← sq_abs x]
      nlinarith [pow_le_pow_left₀ (abs_nonneg x) habs 2]
    dsimp only [m]
    rw [viscousWeight_apply, viscousWeight_apply, Real.exp_le_exp, neg_le_neg_iff]
    exact Real.sqrt_le_sqrt hsq
  refine squeeze_zero
    (fun n ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
    (fun n ↦ ?_)
    (by simpa only [mul_zero] using htend.const_mul m⁻¹)
  have hint_Ioo : IntegrableOn (fun x ↦ |f n x - h x|) (Set.Ioo a b) volume :=
    (((hf_cont n).sub hh_cont).abs.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have h1 : m * ∫ x in Set.Ioo a b, |f n x - h x| ≤
      ∫ x in Set.Ioo a b, |f n x - h x| * viscousWeight x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_Ioo.const_mul m) (hint n).integrableOn measurableSet_Ioo
      fun x hx ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hweight_lb x hx) (abs_nonneg _)
  have h2 : ∫ x in Set.Ioo a b, |f n x - h x| * viscousWeight x ≤
      ∫ x, |f n x - h x| * viscousWeight x :=
    setIntegral_le_integral (hint n)
      (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le)
  have h3 := h1.trans h2
  calc ∫ x in Set.Ioo a b, |f n x - h x|
      = m⁻¹ * (m * ∫ x in Set.Ioo a b, |f n x - h x|) := by field_simp [hm.ne']
    _ ≤ m⁻¹ * ∫ x, |f n x - h x| * viscousWeight x :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hm.le)

/-- Existence of a classical unit-viscosity conservation law solution for any $C^3$ flux uniformly
convex on $[-M, M]$ and any initial datum $u_0 \in L^\infty(\mathbb{R})$ with $|u_0| \le M$ a.e.,
satisfying both the uniform $L^\infty$ maximum principle and the lower one-sided Oleĭnik bound
with constant $1 / (c t)$. -/
theorem exists_unitViscosity_sol_of_convex
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hconv : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    ∃ u : ℝ → ℝ → ℝ,
      IsViscousConservationSolutionOn f 1 u₀ u ∧
      (∀ t > 0, ∀ x : ℝ, |u t x| ≤ M) ∧
      (∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (u t) 0) := by
  set g : ℝ → ℝ := fluxBumpTrunc M hM f
  have hg : ContDiff ℝ 3 g := contDiff_fluxBumpTrunc hM hf
  obtain ⟨B₀, B₁, B₂, B₃, _, hB₁, _, _, hg_bd, hg_lip⟩ := exists_bounds_fluxBumpTrunc hM hf
  have hg_conv : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv g) s := fun s hs ↦ by
    have hev : g =ᶠ[𝓝 s] f := by
      refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
        fun y hy ↦ fluxBumpTrunc_eq_of_abs_le hM f (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
    have hdd : deriv (deriv g) s = deriv (deriv f) s := hev.deriv.deriv_eq
    rw [hdd]; exact hconv s hs
  have hu₀_meas : AEStronglyMeasurable u₀ volume := hu₀.aestronglyMeasurable
  obtain ⟨⟨u, hu⟩, _⟩ :=
    exists_unique_isMildViscousSol (fun s ↦ (hg_bd s).1) hg_lip hu₀_meas hu₀_bdd
  have hu_sol_g : IsViscousConservationSolutionOn g 1 u₀ u :=
    isViscousConservationSolutionOn_of_isMildViscousSol hg hg_bd hu₀_meas hu₀_bdd hu
  have hnorm_u₀ : ∀ᵐ y, ‖u₀ y‖ ≤ M := hu₀_bdd.mono fun _ hy ↦ by rwa [Real.norm_eq_abs]
  set u₀n : ℕ → ℝ → ℝ := fun n ↦ TauCeti.heatKernel (1 / ((n : ℝ) + 1)) ⋆ u₀
  have hu₀n_props : ∀ n : ℕ, ContDiff ℝ 2 (u₀n n) ∧
      ∃ M₁ M₂ : ℝ, ∀ x : ℝ, |u₀n n x| ≤ M ∧ |deriv (u₀n n) x| ≤ M₁ ∧
        |deriv (deriv (u₀n n)) x| ≤ M₂ := fun n ↦ by
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨(TauCeti.contDiff_heatKernel_convolution (E := ℝ) (F := ℝ) hδ hnorm_u₀).of_le
        (by simp),
      (∫ z, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (1 / ((n : ℝ) + 1)) : ℝ → ℝ) z‖) * M,
      (∫ z, ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (1 / ((n : ℝ) + 1)) : ℝ → ℝ) z‖) * M,
      fun x ↦ ⟨?_, ?_, ?_⟩⟩
    · simpa only [Real.norm_eq_abs] using
        TauCeti.norm_heatKernel_convolution_le (E := ℝ) (F := ℝ) hδ hnorm_u₀ x
    · exact (abs_deriv_le_norm_iteratedFDeriv_one _ x).trans
        (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (F := ℝ) hδ hnorm_u₀ 1 x)
    · exact (abs_deriv_deriv_le_norm_iteratedFDeriv_two _ x).trans
        (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (F := ℝ) hδ hnorm_u₀ 2 x)
  have hex_un : ∀ n : ℕ, ∃ w : ℝ → ℝ → ℝ,
      IsViscousConservationSolutionOn g 1 (u₀n n) w ∧
      (∀ t > 0, ∀ x : ℝ, |w t x| ≤ M) ∧
      (∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (w t) 0) := fun n ↦ by
    obtain ⟨hc2, M₁, M₂, hbd⟩ := hu₀n_props n
    have hmeas : AEStronglyMeasurable (u₀n n) volume := hc2.continuous.aestronglyMeasurable
    have hae : ∀ᵐ x, |u₀n n x| ≤ M := Eventually.of_forall fun x ↦ (hbd x).1
    obtain ⟨⟨w, hw⟩, _⟩ := exists_unique_isMildViscousSol (fun s ↦ (hg_bd s).1) hg_lip hmeas hae
    exact ⟨w,
      isViscousConservationSolutionOn_of_isMildViscousSol hg hg_bd hmeas hae hw,
      abs_le_of_isMildViscousSol_smooth (hg.of_le (by norm_num))
        (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1, (hg_bd s).2.2.1⟩) hc2 hbd hw,
      hasLowerOleinikBound_of_isMildViscousSol_smooth hg hg_bd hc hg_conv hc2 hbd hw⟩
  choose un hun_sol hun_bd hun_ol using hex_un
  have hinit_tend := tendsto_weighted_l1_heatKernel_mollify hM hu₀_meas hu₀_bdd
  have hwt_tend : ∀ t > 0,
      Tendsto (fun n : ℕ ↦ ∫ x, |un n t x - u t x| * viscousWeight x) atTop (𝓝 0) ∧
      ∀ n : ℕ, Integrable (fun x ↦ |un n t x - u t x| * viscousWeight x) volume := by
    intro t ht
    obtain ⟨B, hB⟩ := (((isMildViscousSol_iff g u₀ u).mp hu).2.1 t ht).2
    set R : ℝ := max M B
    have hR : 0 ≤ R := hM.trans (le_max_left _ _)
    have hu_R : ∀ s ∈ Set.Ioc 0 t, ∀ x : ℝ, |u s x| ≤ R :=
      fun s hs x ↦ (hB s hs x).trans (le_max_right _ _)
    have hun_R : ∀ n, ∀ s ∈ Set.Ioc 0 t, ∀ x : ℝ, |un n s x| ≤ R :=
      fun n s hs x ↦ (hun_bd n s hs.1 x).trans (le_max_left _ _)
    have hint_n : ∀ n, Integrable (fun x ↦ |un n t x - u t x| * viscousWeight x) volume := by
      intro n
      have hcont_n : Continuous (fun x ↦ |un n t x - u t x| * viscousWeight x) :=
        ((((hun_sol n).contDiff_slice ht).continuous.sub
          (hu_sol_g.contDiff_slice ht).continuous).abs).mul contDiff_viscousWeight.continuous
      refine (integrable_viscousWeight.const_mul (2 * R)).mono' hcont_n.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le)]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by linarith [hun_R n t ⟨ht, le_rfl⟩ x, hu_R t ⟨ht, le_rfl⟩ x]))
        (viscousWeight_pos x).le
    refine ⟨squeeze_zero
      (fun n ↦ integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le)
      (fun n ↦ ?_)
      (by simpa only [mul_zero] using hinit_tend.const_mul (Real.exp ((2 * 1 + B₁) * t))), hint_n⟩
    have hu₀n_ae : ∀ᵐ x, |u₀n n x| ≤ R :=
      Eventually.of_forall fun x ↦ ((hu₀n_props n).2.choose_spec.choose_spec x).1.trans
        (le_max_left _ _)
    exact integral_abs_sub_viscousWeight_le_on_Ioc (hg.of_le (by norm_num)) zero_lt_one hR hB₁
      (fun s _ ↦ (hg_bd s).2.1) hu_sol_g (hun_sol n) ht hu_R (hun_R n)
      (hu₀_bdd.mono fun _ hx ↦ hx.trans (le_max_left _ _)) hu₀n_ae
  have hu_abs : ∀ t > 0, ∀ x : ℝ, |u t x| ≤ M := by
    intro t ht x; by_contra hgt; push Not at hgt
    set η : ℝ := (|u t x| - M) / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    have hu_cont : Continuous (u t) := (hu_sol_g.contDiff_slice ht).continuous
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp (hu_cont.continuousAt (x := x)) η hη
    have hIoo_tend := tendsto_setIntegral_abs_sub_Ioo_zero (a := x - δ) (b := x + δ)
      (fun n ↦ ((hun_sol n).contDiff_slice ht).continuous) hu_cont
      (hwt_tend t ht).2 (hwt_tend t ht).1
    have hlb : ∀ n : ℕ, η * (2 * δ) ≤ ∫ y in Set.Ioo (x - δ) (x + δ), |un n t y - u t y| := by
      intro n
      have hint_Ioo : IntegrableOn (fun y ↦ |un n t y - u t y|) (Set.Ioo (x - δ) (x + δ)) volume :=
        ((((hun_sol n).contDiff_slice ht).continuous.sub hu_cont).abs.continuousOn.integrableOn_Icc)
          |>.mono_set Set.Ioo_subset_Icc_self
      have hconst : ∫ _ in Set.Ioo (x - δ) (x + δ), η = η * (2 * δ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact
        ENNReal.ofReal_ne_top)) hint_Ioo measurableSet_Ioo fun y hy ↦ ?_
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
      have hclose : |u t y - u t x| < η := by simpa only [Real.dist_eq] using hδ_prop hdist
      have h1 : |u t x| - |u t y| ≤ |u t y - u t x| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (u t x) (u t y)
      have h2 : |u t y| - |un n t y| ≤ |un n t y - u t y| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (u t y) (un n t y)
      dsimp only [η] at hclose ⊢; linarith [hun_bd n t ht y]
    linarith [ge_of_tendsto' hIoo_tend hlb, show 0 < η * (2 * δ) by positivity]
  have hu_ol : ∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (u t) 0 := by
    intro t ht x₁ x₂ hx; by_contra hgt; push Not at hgt
    set K : ℝ := 1 / (c * t)
    set η : ℝ := (u t x₂ - u t x₁ - K * (x₂ - x₁)) / 3
    have hη : 0 < η := by dsimp only [η, K]; linarith
    have hu_cont : Continuous (u t) := (hu_sol_g.contDiff_slice ht).continuous
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.continuousAt_iff.mp (hu_cont.continuousAt (x := x₁)) η hη
    obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.continuousAt_iff.mp (hu_cont.continuousAt (x := x₂)) η hη
    set δ : ℝ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have htend1 := tendsto_setIntegral_abs_sub_Ioo_zero (a := x₁) (b := x₁ + δ)
      (fun n ↦ ((hun_sol n).contDiff_slice ht).continuous) hu_cont
      (hwt_tend t ht).2 (hwt_tend t ht).1
    have htend2 := tendsto_setIntegral_abs_sub_Ioo_zero (a := x₂) (b := x₂ + δ)
      (fun n ↦ ((hun_sol n).contDiff_slice ht).continuous) hu_cont
      (hwt_tend t ht).2 (hwt_tend t ht).1
    have hsum_tend : Tendsto
        (fun n ↦ (∫ y in Set.Ioo x₂ (x₂ + δ), |un n t y - u t y|) +
          (∫ y in Set.Ioo x₁ (x₁ + δ), |un n t y - u t y|))
        atTop (𝓝 0) := by simpa only [add_zero] using htend2.add htend1
    have hlb : ∀ n : ℕ, η * δ ≤
        (∫ y in Set.Ioo x₂ (x₂ + δ), |un n t y - u t y|) +
          (∫ y in Set.Ioo x₁ (x₁ + δ), |un n t y - u t y|) := by
      intro n
      have hshift : ∀ a : ℝ, ∫ y in Set.Ioo a (a + δ), |un n t y - u t y| =
          ∫ h in Set.Ioo 0 δ, |un n t (a + h) - u t (a + h)| := fun a ↦ by
        rw [← integral_indicator measurableSet_Ioo,
          ← integral_add_left_eq_self (fun y ↦ (Set.Ioo a (a + δ)).indicator
            (fun z ↦ |un n t z - u t z|) y) a,
          ← integral_indicator measurableSet_Ioo]
        congr 1; ext h
        by_cases hh : h ∈ Set.Ioo 0 δ
        · rw [Set.indicator_of_mem hh,
            Set.indicator_of_mem (show a + h ∈ Set.Ioo a (a + δ) from
              ⟨by linarith [hh.1], by linarith [hh.2]⟩)]
        · rw [Set.indicator_of_notMem hh,
            Set.indicator_of_notMem (fun hmem ↦ hh ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)]
      rw [hshift x₂, hshift x₁]
      have hint1 : IntegrableOn (fun h ↦ |un n t (x₁ + h) - u t (x₁ + h)|) (Set.Ioo 0 δ) volume :=
        (((((hun_sol n).contDiff_slice ht).continuous.sub hu_cont).abs.comp
          (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc).mono_set
            Set.Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun h ↦ |un n t (x₂ + h) - u t (x₂ + h)|) (Set.Ioo 0 δ) volume :=
        (((((hun_sol n).contDiff_slice ht).continuous.sub hu_cont).abs.comp
          (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc).mono_set
            Set.Ioo_subset_Icc_self
      rw [← integral_add hint2 hint1]
      have hconst : ∫ _ in Set.Ioo 0 δ, η = η * δ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hδ.le, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact
        ENNReal.ofReal_ne_top)) (hint2.add hint1) measurableSet_Ioo fun h hh ↦ ?_
      have hd1 : dist (x₁ + h) x₁ < δ₁ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
        exact hh.2.trans_le (min_le_left _ _)
      have hd2 : dist (x₂ + h) x₂ < δ₂ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
        exact hh.2.trans_le (min_le_right _ _)
      have hc1 : |u t (x₁ + h) - u t x₁| < η := by simpa only [Real.dist_eq] using hδ₁_prop hd1
      have hc2 : |u t (x₂ + h) - u t x₂| < η := by simpa only [Real.dist_eq] using hδ₂_prop hd2
      have hol : un n t (x₂ + h) - un n t (x₁ + h) ≤ K * (x₂ - x₁) := by
        have h1 := hun_ol n t ht (x₁ + h) (x₂ + h) (by linarith)
        have hdiff : x₂ + h - (x₁ + h) = x₂ - x₁ := by ring
        dsimp only [K]; linarith
      have hdiff1 : u t (x₁ + h) - u t x₁ ≤ η := (le_abs_self _).trans hc1.le
      have hdiff2 : -(u t (x₂ + h) - u t x₂) ≤ η := (neg_le_abs _).trans hc2.le
      have ha1 : un n t (x₁ + h) - u t (x₁ + h) ≤ |un n t (x₁ + h) - u t (x₁ + h)| :=
        le_abs_self _
      have ha2 : u t (x₂ + h) - un n t (x₂ + h) ≤ |un n t (x₂ + h) - u t (x₂ + h)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      dsimp only [η] at hdiff1 hdiff2 ⊢; linarith
    linarith [ge_of_tendsto' hsum_tend hlb, mul_pos hη hδ]
  refine ⟨u, ?_, hu_abs, hu_ol⟩
  rw [isViscousConservationSolutionOn_iff] at hu_sol_g ⊢
  refine ⟨hu_sol_g.1, hu_sol_g.2.1, hu_sol_g.2.2.1, hu_sol_g.2.2.2.1, fun t ht x ↦ ?_⟩
  have hflux_eq : (fun y ↦ g (u t y)) = fun y ↦ f (u t y) :=
    funext fun y ↦ fluxBumpTrunc_eq_of_abs_le hM f ((hu_abs t ht y).trans (by linarith))
  simpa only [hflux_eq] using hu_sol_g.2.2.2.2 t ht x

/-- Existence of a viscosity-parametrized family of classical solutions of
$\partial_t u^\varepsilon + \partial_x f(u^\varepsilon) = \varepsilon \partial_{xx} u^\varepsilon$
for every $\varepsilon > 0$, any $C^3$ flux uniformly convex on $[-M, M]$, and any initial datum
$u_0 \in L^\infty(\mathbb{R})$ with $|u_0| \le M$ a.e., satisfying uniform $L^\infty$ and lower
one-sided Oleĭnik bounds independent of $\varepsilon$. -/
theorem exists_viscousConservationSolutionOn_of_convex
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hconv : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    ∃ uε : ℝ → ℝ → ℝ → ℝ, ∀ ε > 0,
      IsViscousConservationSolutionOn f ε u₀ (uε ε) ∧
      (∀ t > 0, ∀ x : ℝ, |uε ε t x| ≤ M) ∧
      (∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (uε ε t) 0) := by
  have hex : ∀ ε : ℝ, ∃ u : ℝ → ℝ → ℝ, 0 < ε →
      IsViscousConservationSolutionOn f ε u₀ u ∧
      (∀ t > 0, ∀ x : ℝ, |u t x| ≤ M) ∧
      (∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (u t) 0) := by
    intro ε
    by_cases hε : 0 < ε
    · have hm : Measurable (fun y : ℝ ↦ ε * y) := measurable_const.mul measurable_id
      have hmap : Measure.map (fun y : ℝ ↦ ε * y) volume = ENNReal.ofReal ε⁻¹ • volume := by
        ext s hs
        rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul,
          Real.volume_preimage_mul_left hε.ne', abs_of_pos (inv_pos.mpr hε)]
      have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ ε * y) volume volume :=
        ⟨hm.aemeasurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
      have hu₀_bdd_ε : ∀ᵐ y ∂volume, |u₀ (ε * y)| ≤ M := hqmp.ae hu₀_bdd
      have hu₀_meas_ε : AEStronglyMeasurable (fun y ↦ u₀ (ε * y)) volume :=
        hu₀.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
      have hu₀_ε : MemLp (fun y ↦ u₀ (ε * y)) ∞ volume :=
        memLp_top_of_bound hu₀_meas_ε M (hu₀_bdd_ε.mono fun _ hy ↦ by rwa [Real.norm_eq_abs])
      obtain ⟨v, hv_sol, hv_bd, hv_ol⟩ :=
        exists_unitViscosity_sol_of_convex hf hM hc hconv hu₀_ε hu₀_bdd_ε
      exact ⟨fun t x ↦ v (t / ε) (x / ε), fun _ ↦
        ⟨isViscousConservationSolutionOn_rescale_of_one hε hv_sol,
         fun t ht x ↦ hv_bd (t / ε) (div_pos ht hε) (x / ε),
         fun t ht ↦ hasLowerOleinikBound_rescale hε ht (hv_ol (t / ε) (div_pos ht hε))⟩⟩
    · exact ⟨fun _ _ ↦ 0, fun h ↦ absurd h hε⟩
  choose uε huε using hex
  exact ⟨uε, huε⟩

end PaperLib.ConservationLaw

end
