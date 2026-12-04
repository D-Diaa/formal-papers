/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential
import PaperLib.Analysis.PDE.StefanProblem.VolterraForcingRegularity
import PaperLib.Analysis.PDE.StefanProblem.VolterraWeightedOperators

/-!
# Interior `C^1` Regularity of Coupled Stefan Volterra Front Densities

We establish interior `C^1` regularity on `(a₀, b₀) ⊆ (0, T]` for bounded continuous solutions
`(v₁, v₂)` of the coupled weakly singular Volterra system of the second kind governing the
one-dimensional one-phase and two-phase classical Stefan free-boundary problems.

The proof combines the weighted history and upper-strip forcing estimates below with the
`(t - a₁) ^ (3 / 4)`-weighted difference-quotient Banach contraction from
`PaperLib.Analysis.PDE.StefanProblem.VolterraWeightedOperators` and the uniform-convergence `C^1`
criterion from `PaperLib.Analysis.PDE.StefanProblem.VolterraForcingRegularity`.

## Main results

- `PaperLib.StefanProblem.coupled_volterra_front_densities_c1`: interior `C^1` regularity on
  `(a₀, b₀)` for coupled weakly singular Volterra front densities `(v₁, v₂)`.

## References

- J. R. Cannon, *The One-Dimensional Heat Equation*, Encyclopedia of Mathematics and its
  Applications, Vol. 23, Addison-Wesley, Reading, MA, 1984.
- A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, Englewood Cliffs,
  NJ, 1964.
- J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Annali di Matematica Pura ed Applicata 88 (1971), 193–205.
- A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  Journal of Mathematical Analysis and Applications 57 (1977), 694–723.
-/

public section

namespace PaperLib.StefanProblem

open Filter MeasureTheory Topology
open PaperLib.PDE

/-! ### 1. Weighted History and Strip Forcing Convergence -/

private theorem uniform_weighted_mvt {a₁ b₁ h₀ C : ℝ} {g g' : ℝ → ℝ}
    (hab₁ : a₁ < b₁) (hh₀ : 0 < h₀) (hC : 0 ≤ C)
    (hg'_cont : ContinuousOn g' (Set.Ioc a₁ (b₁ + h₀)))
    (hg_deriv : ∀ t ∈ Set.Ioo a₁ (b₁ + h₀), HasDerivAt g (g' t) t)
    (hg'_bdd : ∀ t ∈ Set.Ioc a₁ (b₁ + h₀), |g' t| ≤ C * (Real.sqrt (t - a₁))⁻¹) :
    let G : ℝ → ℝ := fun t ↦ if a₁ < t then (t - a₁) ^ (3 / 4 : ℝ) * g' t else 0
    ContinuousOn G (Set.Icc a₁ b₁) ∧
      TendstoUniformlyOn (fun h t ↦ (t - a₁) ^ (3 / 4 : ℝ) * ((g (t + h) - g t) / h)) G
        (𝓝[>] 0) (Set.Icc a₁ b₁) := by
  intro G
  have hrpow_mul : ∀ {x : ℝ}, 0 < x → x ^ (3 / 4 : ℝ) * (Real.sqrt x)⁻¹ = x ^ (1 / 4 : ℝ) :=
    fun hx ↦ by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; norm_num
  have hG_bdd : ∀ t ∈ Set.Icc a₁ b₁, |G t| ≤ C * (t - a₁) ^ (1 / 4 : ℝ) := fun t ht ↦ by
    by_cases hgt : a₁ < t
    · rw [show G t = (t - a₁) ^ (3 / 4 : ℝ) * g' t from ite_eq_left_iff.mpr fun h ↦ (h hgt).elim,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)]
      have h1 := hg'_bdd t ⟨hgt, by linarith [ht.2]⟩
      calc (t - a₁) ^ (3 / 4 : ℝ) * |g' t|
          ≤ (t - a₁) ^ (3 / 4 : ℝ) * (C * (Real.sqrt (t - a₁))⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
        _ = C * (t - a₁) ^ (1 / 4 : ℝ) := by rw [← mul_left_comm, hrpow_mul (sub_pos.mpr hgt)]
    · rw [show G t = 0 from ite_eq_right_iff.mpr fun h ↦ (hgt h).elim, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
  have hG_cont : ContinuousOn G (Set.Icc a₁ b₁) := fun t ht ↦ by
    by_cases hgt : a₁ < t
    · have hev : G =ᶠ[𝓝[Set.Icc a₁ b₁] t] fun r ↦ (r - a₁) ^ (3 / 4 : ℝ) * g' r := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with r (hr : a₁ < r)
        exact ite_eq_left_iff.mpr fun h ↦ (h hr).elim
      exact ((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
        (Or.inl (sub_pos.mpr hgt).ne')).continuousWithinAt).mul
        ((hg'_cont.continuousAt
          (Ioc_mem_nhds hgt (by linarith [ht.2]))).continuousWithinAt)).congr_of_eventuallyEq
        hev (ite_eq_left_iff.mpr fun h ↦ (h hgt).elim)
    · have hteq : t = a₁ := le_antisymm (not_lt.mp hgt) ht.1
      rw [hteq, ContinuousWithinAt,
        show G a₁ = 0 from ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim]
      have hc : Continuous (fun r : ℝ ↦ C * (r - a₁) ^ (1 / 4 : ℝ)) :=
        continuous_const.mul ((continuous_id.sub continuous_const).rpow_const fun _ ↦
          Or.inr (by norm_num))
      refine squeeze_zero_norm' (by
          filter_upwards [self_mem_nhdsWithin] with r hr; exact hG_bdd r hr)
        (by simpa only [sub_self, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero] using
          (hc.continuousAt (x := a₁)).tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨hG_cont, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  set C1 : ℝ := C + 1
  set η : ℝ := min ((b₁ - a₁) / 2) ((ε / (4 * C1)) ^ 4)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hη_pow : 2 * C * η ^ (1 / 4 : ℝ) < ε := by
    have h1 : η ^ (1 / 4 : ℝ) ≤ ε / (4 * C1) := by
      calc η ^ (1 / 4 : ℝ) ≤ ((ε / (4 * C1)) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hη.le (min_le_right _ _) (by norm_num)
        _ = ε / (4 * C1) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : 2 * C * (ε / (4 * C1)) < ε := by
      calc 2 * C * (ε / (4 * C1)) = (2 * C / (4 * C1)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
        _ = ε := one_mul ε
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  set Wb : ℝ := (b₁ - a₁) ^ (3 / 4 : ℝ) + 1
  have hWb : 0 < Wb := by positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hg'_cont.mono fun r (hr : r ∈ Set.Icc (a₁ + η) (b₁ + h₀)) ↦ ⟨by linarith [hr.1], hr.2⟩))
    (ε / (2 * Wb)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hh₀ hδ)] with h hh t ht
  have hh_lt_h0 : h < h₀ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_lt_δ : h < δ := lt_of_lt_of_le hh.2 (min_le_right _ _)
  rw [Real.dist_eq, abs_sub_comm]
  by_cases hgt : a₁ < t
  · have hsub_oo : Set.Icc t (t + h) ⊆ Set.Ioo a₁ (b₁ + h₀) := fun r hr ↦
      ⟨lt_of_lt_of_le hgt hr.1, by linarith [ht.2, hr.2]⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith [hh.1] : t < t + h)
      (fun r hr ↦ (hg_deriv r (hsub_oo hr)).continuousAt.continuousWithinAt)
      (fun r hr ↦ hg_deriv r (hsub_oo ⟨hr.1.le, hr.2.le⟩))
    rw [show t + h - t = h by ring] at hslope; rw [← hslope]
    by_cases hsmall : t ≤ a₁ + η
    · have h1 : |(t - a₁) ^ (3 / 4 : ℝ) * g' ξ| ≤ C * η ^ (1 / 4 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)]
        have hsq_le := inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hgt))
          (Real.sqrt_le_sqrt (by linarith [hξ.1] : t - a₁ ≤ ξ - a₁))
        calc (t - a₁) ^ (3 / 4 : ℝ) * |g' ξ|
            ≤ (t - a₁) ^ (3 / 4 : ℝ) * (C * (Real.sqrt (t - a₁))⁻¹) :=
              mul_le_mul_of_nonneg_left ((hg'_bdd ξ ⟨by linarith [hξ.1], by linarith [ht.2,
                hξ.2]⟩).trans
                (mul_le_mul_of_nonneg_left hsq_le hC)) (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
          _ = C * (t - a₁) ^ (1 / 4 : ℝ) := by rw [← mul_left_comm, hrpow_mul (sub_pos.mpr hgt)]
          _ ≤ C * η ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith) (by norm_num)) hC
      have h2 : |G t| ≤ C * η ^ (1 / 4 : ℝ) := (hG_bdd t ht).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith)
          (by norm_num)) hC)
      linarith [abs_sub ((t - a₁) ^ (3 / 4 : ℝ) * g' ξ) (G t), hη_pow]
    · push Not at hsmall
      rw [show G t = (t - a₁) ^ (3 / 4 : ℝ) * g' t from ite_eq_left_iff.mpr fun h ↦ (h hgt).elim,
        ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)]
      have hgd : |g' ξ - g' t| < ε / (2 * Wb) := by
        simpa only [Real.dist_eq] using hδ_uc ξ ⟨by linarith [hξ.1], by linarith [ht.2, hξ.2]⟩
          t ⟨hsmall.le, by linarith [ht.2]⟩
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2])
      have hw_le : (t - a₁) ^ (3 / 4 : ℝ) ≤ Wb :=
        (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith [ht.2] : t - a₁ ≤ b₁ - a₁)
          (by norm_num)).trans (by linarith)
      calc (t - a₁) ^ (3 / 4 : ℝ) * |g' ξ - g' t| ≤ Wb * (ε / (2 * Wb)) :=
            mul_le_mul hw_le hgd.le (abs_nonneg _) hWb.le
        _ = ε / 2 := by field_simp [hWb.ne']
        _ < ε := half_lt_self hε
  · rw [show t = a₁ from le_antisymm (not_lt.mp hgt) ht.1, sub_self,
      Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), zero_mul,
      show G a₁ = 0 from ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, sub_zero, abs_zero]
    exact hε

private theorem history_deriv_bound (W : VolterraWindow) {α ε : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hε : |ε| = 1)
    (hv_cont : ContinuousOn v (Set.Ioc 0 W.T)) (hv_bdd : ∀ τ ∈ Set.Ioc 0 W.T, |v τ| ≤ W.M) :
    let g : ℝ → ℝ := fun t ↦ 2 * ∫ τ in (0 : ℝ)..W.a₁,
      causalHeatKernelX (ε * (W.s t - W.s τ)) (α * (t - τ)) * (α * v τ)
    ∃ g' : ℝ → ℝ, ContinuousOn g' (Set.Ioc W.a₁ (W.b₁ + W.h₀)) ∧
      (∀ t ∈ Set.Ioo W.a₁ (W.b₁ + W.h₀), HasDerivAt g (g' t) t) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioc W.a₁ (W.b₁ + W.h₀),
        |g' t| ≤ C * (Real.sqrt (t - W.a₁))⁻¹) := by
  intro g
  have ha₁_pos : 0 < W.a₁ := lt_trans W.ha₀ W.ha₁
  have ha₁T : W.a₁ ≤ W.T := by linarith [W.hab₁, W.hh₀, W.hb₁h₀, W.hbT]
  have hsub_a₁ : Set.uIoc 0 W.a₁ ⊆ Set.Ioc 0 W.T := by
    rw [Set.uIoc_of_le ha₁_pos.le]; exact fun τ hτ ↦ ⟨hτ.1, le_trans hτ.2 ha₁T⟩
  have hsub_cc : Set.Icc 0 W.a₁ ⊆ Set.Icc 0 W.T := fun u hu ↦ ⟨hu.1, le_trans hu.2 ha₁T⟩
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.uIoc 0 W.a₁)) :=
    (hv_cont.mono hsub_a₁).aestronglyMeasurable measurableSet_uIoc
  set C₀ : ℝ := (W.Λ / (2 * Real.sqrt (Real.pi * α)) +
      5 * W.Λ / (8 * Real.sqrt (Real.pi * α))) * W.M
  have hC₀_nn : 0 ≤ C₀ := by have := W.Λ_nonneg; have := W.hM; positivity
  let F : ℝ → ℝ → ℝ := fun r τ ↦
    causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (α * v τ)
  let F' : ℝ → ℝ → ℝ := fun r τ ↦
    (causalHeatKernelXX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (ε * W.s' r) +
      causalHeatKernelXT (ε * (W.s r - W.s τ)) (α * (r - τ)) * α) * (α * v τ)
  have hF'_pt : ∀ r ∈ Set.Ioo W.a₁ W.b₀, ∀ τ ∈ Set.uIoc 0 W.a₁,
      |F' r τ| ≤ C₀ * ((r - τ) * Real.sqrt (r - τ))⁻¹ := fun r hr τ hτ ↦ by
    rw [Set.uIoc_of_le ha₁_pos.le] at hτ
    have hrt : 0 < r - τ := by linarith [hr.1, hτ.2]
    have hαrt : 0 < α * (r - τ) := mul_pos hα hrt
    have hτT : τ ∈ Set.Ioc 0 W.T := ⟨hτ.1, le_trans hτ.2 ha₁T⟩
    have hrT : r ∈ Set.Ioc 0 W.T := ⟨lt_trans ha₁_pos hr.1, le_trans hr.2.le W.hbT⟩
    have hlip : |ε * (W.s r - W.s τ)| ≤ (W.Λ / α) * (α * (r - τ)) := by
      rw [abs_mul, hε, one_mul, show (W.Λ / α) * (α * (r - τ)) =
        W.Λ * (r - τ) by field_simp [hα.ne']]
      simpa only [abs_of_pos hrt] using W.s_lip ⟨hrT.1.le, hrT.2⟩ ⟨hτT.1.le, hτT.2⟩
    have hxx := abs_causalHeatKernelXX_le (ε * (W.s r - W.s τ)) hαrt
    have hxt : |causalHeatKernelXT (ε * (W.s r - W.s τ)) (α * (r - τ))| ≤
        (5 * (W.Λ / α) / (8 * Real.sqrt Real.pi)) * ((α * (r - τ)) * Real.sqrt (α * (r -
          τ)))⁻¹ := by
      rw [causalHeatKernelXT_of_pos _ hαrt]
      exact abs_causalHeatKernelXT_le_of_abs_le hαrt (div_nonneg W.Λ_nonneg hα.le) hlip
    have hs' : |ε * W.s' r| ≤ W.Λ := by rw [abs_mul, hε, one_mul]; exact W.abs_s'_le hrT
    have htri : |causalHeatKernelXX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (ε * W.s' r) +
        causalHeatKernelXT (ε * (W.s r - W.s τ)) (α * (r - τ)) * α| ≤
        |causalHeatKernelXX (ε * (W.s r - W.s τ)) (α * (r - τ))| * |ε * W.s' r| +
          |causalHeatKernelXT (ε * (W.s r - W.s τ)) (α * (r - τ))| * α := by
      have h := abs_add_le (causalHeatKernelXX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (ε * W.s' r))
        (causalHeatKernelXT (ε * (W.s r - W.s τ)) (α * (r - τ)) * α)
      rw [abs_mul (causalHeatKernelXX _ _), abs_mul (causalHeatKernelXT _ _), abs_of_pos hα] at h
      exact h
    have hsum : (1 / (2 * Real.sqrt Real.pi * (α * (r - τ)) * Real.sqrt (α * (r - τ))) * W.Λ +
        (5 * (W.Λ / α) / (8 * Real.sqrt Real.pi)) *
          ((α * (r - τ)) * Real.sqrt (α * (r - τ)))⁻¹ * α) * α =
        (W.Λ / (2 * Real.sqrt (Real.pi * α)) + 5 * W.Λ / (8 * Real.sqrt (Real.pi * α))) *
          ((r - τ) * Real.sqrt (r - τ))⁻¹ := by
      rw [Real.sqrt_mul hα.le, Real.sqrt_mul Real.pi_pos.le]
      have := (Real.sqrt_pos.mpr Real.pi_pos).ne'; have := (Real.sqrt_pos.mpr hα).ne'
      have := (Real.sqrt_pos.mpr hrt).ne'; field_simp [hα.ne', hrt.ne']
    have h1 : |causalHeatKernelXX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (ε * W.s' r) +
        causalHeatKernelXT (ε * (W.s r - W.s τ)) (α * (r - τ)) * α| * α ≤
        (W.Λ / (2 * Real.sqrt (Real.pi * α)) + 5 * W.Λ / (8 * Real.sqrt (Real.pi * α))) *
          ((r - τ) * Real.sqrt (r - τ))⁻¹ := by
      calc _ ≤ (|causalHeatKernelXX (ε * (W.s r - W.s τ)) (α * (r - τ))| * |ε * W.s' r| +
            |causalHeatKernelXT (ε * (W.s r - W.s τ)) (α * (r - τ))| * α) * α :=
          mul_le_mul_of_nonneg_right htri hα.le
        _ ≤ _ := by rw [← hsum]; gcongr
    dsimp only [F', C₀]; rw [abs_mul, abs_mul, abs_of_pos hα, ← mul_assoc]
    calc _ ≤ (W.Λ / (2 * Real.sqrt (Real.pi * α)) + 5 * W.Λ / (8 * Real.sqrt (Real.pi * α))) *
          ((r - τ) * Real.sqrt (r - τ))⁻¹ * W.M :=
        mul_le_mul h1 (hv_bdd τ hτT) (abs_nonneg _) (by have := W.Λ_nonneg; positivity)
      _ = _ := by ring
  have hpair_τ : ∀ r τ, τ ∈ Set.Icc 0 W.a₁ →
      ContinuousWithinAt (fun u : ℝ ↦ (ε * (W.s r - W.s u), α * (r - u))) (Set.Icc 0 W.a₁) τ :=
    fun r τ hτ ↦ (continuousWithinAt_const.mul (continuousWithinAt_const.sub
      ((W.hs_cont.mono hsub_cc) τ hτ))).prodMk
      (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id))
  have hF_meas : ∀ r ∈ Set.Ioo W.a₁ W.b₀,
      AEStronglyMeasurable (F r) (volume.restrict (Set.uIoc 0 W.a₁)) := fun r hr ↦ by
    have hc : ContinuousOn (fun τ : ℝ ↦ causalHeatKernelX (ε * (W.s r - W.s τ)) (α * (r - τ)))
        (Set.Icc 0 W.a₁) := fun τ hτ ↦
      (continuousAt_causalHeatKernel_of_pos _
          (mul_pos hα (by linarith [hr.1, hτ.2]))).2.1.tendsto.comp
        (hpair_τ r τ hτ).tendsto
    exact ((hc.mono (by
      rw [Set.uIoc_of_le ha₁_pos.le]
      exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc).mul (hv_meas.const_mul α)
  have hF'_meas : ∀ r ∈ Set.Ioo W.a₁ W.b₀,
      AEStronglyMeasurable (F' r) (volume.restrict (Set.uIoc 0 W.a₁)) := fun r hr ↦ by
    have hc : ContinuousOn (fun τ : ℝ ↦
        causalHeatKernelXX (ε * (W.s r - W.s τ)) (α * (r - τ)) * (ε * W.s' r) +
          causalHeatKernelXT (ε * (W.s r - W.s τ)) (α * (r - τ)) * α) (Set.Icc 0 W.a₁) := fun τ hτ ↦
      let hpos := mul_pos hα (by linarith [hr.1, hτ.2])
      (((continuousAt_causalHeatKernel_of_pos _ hpos).2.2.tendsto.comp (hpair_τ r τ hτ).tendsto).mul
          continuousWithinAt_const).add
        (((continuousAt_causalHeatKernelXT_pos _ hpos).tendsto.comp (hpair_τ r τ hτ).tendsto).mul
          continuousWithinAt_const)
    exact ((hc.mono (by
      rw [Set.uIoc_of_le ha₁_pos.le]
      exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc).mul (hv_meas.const_mul α)
  have hF'_loc_bdd : ∀ d : ℝ, 0 < d → ∀ r ∈ Set.Ioo (W.a₁ + d) W.b₀,
      ∀ τ ∈ Set.uIoc 0 W.a₁, ‖F' r τ‖ ≤ C₀ * (d * Real.sqrt d)⁻¹ := fun d hd r hr τ hτ ↦ by
    rw [Real.norm_eq_abs]
    have hle := hF'_pt r ⟨by linarith [hr.1], hr.2⟩ τ hτ
    rw [Set.uIoc_of_le ha₁_pos.le] at hτ
    have hd_le : d * Real.sqrt d ≤ (r - τ) * Real.sqrt (r - τ) :=
      mul_le_mul (by linarith [hr.1, hτ.2]) (Real.sqrt_le_sqrt (by linarith [hr.1, hτ.2]))
        (by positivity) (by linarith [hr.1, hτ.2])
    exact hle.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hd_le) hC₀_nn)
  refine ⟨fun t ↦ 2 * ∫ τ in (0 : ℝ)..W.a₁, F' t τ, ?_, ?_, ?_⟩
  · refine continuousOn_const.mul (fun t ht ↦ ContinuousAt.continuousWithinAt ?_)
    set d : ℝ := (t - W.a₁) / 2
    have hd : 0 < d := half_pos (sub_pos.mpr ht.1)
    have hmem : Set.Ioo (W.a₁ + d) W.b₀ ∈ 𝓝 t :=
      Ioo_mem_nhds (by dsimp only [d]; linarith [ht.1]) (by linarith [ht.2, W.hb₁h₀])
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ ↦ C₀ * (d * Real.sqrt d)⁻¹)
      (by filter_upwards [hmem] with r hr; exact hF'_meas r ⟨by linarith [hr.1], hr.2⟩)
      (by filter_upwards [hmem] with r hr; exact ae_of_all _ (hF'_loc_bdd d hd r hr))
      intervalIntegrable_const (ae_of_all _ fun τ hτ ↦ ?_)
    rw [Set.uIoc_of_le ha₁_pos.le] at hτ
    have ht_oo : t ∈ Set.Ioo 0 W.T := ⟨lt_trans ha₁_pos ht.1, by linarith [ht.2, W.hb₁h₀, W.hbT]⟩
    have hpos : 0 < α * (t - τ) := mul_pos hα (by linarith [ht.1, hτ.2])
    have hpair : ContinuousAt (fun r : ℝ ↦ (ε * (W.s r - W.s τ), α * (r - τ))) t :=
      (continuousAt_const.mul ((W.hs_cont.continuousAt (Icc_mem_nhds ht_oo.1 ht_oo.2)).sub
        continuousAt_const)).prodMk
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    exact ((((continuousAt_causalHeatKernel_of_pos _ hpos).2.2.comp_of_eq hpair rfl).mul
        (continuousAt_const.mul (W.s'_cont.continuousAt (Ioc_mem_nhds ht_oo.1 ht_oo.2)))).add
      (((continuousAt_causalHeatKernelXT_pos _ hpos).comp_of_eq hpair rfl).mul
        continuousAt_const)).mul continuousAt_const
  · intro t ht
    set d : ℝ := (t - W.a₁) / 2
    have hd : 0 < d := half_pos (sub_pos.mpr ht.1)
    have hmem : Set.Ioo (W.a₁ + d) W.b₀ ∈ 𝓝 t :=
      Ioo_mem_nhds (by dsimp only [d]; linarith [ht.1]) (by linarith [ht.2, W.hb₁h₀])
    have hFt_int : IntervalIntegrable (F t) volume 0 W.a₁ :=
      (intervalIntegrable_const (c := (W.Λ / (4 * Real.sqrt (Real.pi * α))) *
        (Real.sqrt d)⁻¹ * W.M)).mono_fun' (hF_meas t ⟨ht.1, by linarith [ht.2, W.hb₁h₀]⟩)
        ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun τ hτ ↦ by
          rw [Set.uIoc_of_le ha₁_pos.le] at hτ
          have h1 := W.abs_kernelX_mul_le (r := t) (τ := τ) hα hε
            ⟨by linarith [ht.1], by linarith [ht.2, W.hb₁h₀, W.hbT]⟩
            ⟨hτ.1.le, le_trans hτ.2 ha₁T⟩ (by linarith [ht.1, hτ.2])
          have h2 : (Real.sqrt (t - τ))⁻¹ ≤ (Real.sqrt d)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hd)
            (Real.sqrt_le_sqrt (by dsimp only [d]; linarith [ht.1, hτ.2]))
          have h3 : |causalHeatKernelX (ε * (W.s t - W.s τ)) (α * (t - τ))| * α ≤
              (W.Λ / (4 * Real.sqrt (Real.pi * α))) * (Real.sqrt d)⁻¹ :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by have := W.Λ_nonneg; positivity))
          change |causalHeatKernelX (ε * (W.s t - W.s τ)) (α * (t - τ)) * (α * v τ)| ≤ _
          rw [abs_mul, abs_mul, abs_of_pos hα, ← mul_assoc]
          exact mul_le_mul h3 (hv_bdd τ ⟨hτ.1, le_trans hτ.2 ha₁T⟩) (abs_nonneg _)
            (by have := W.Λ_nonneg; positivity)))
    refine ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ ↦ C₀ * (d * Real.sqrt d)⁻¹) hmem
      (by filter_upwards [hmem] with r hr; exact hF_meas r ⟨by linarith [hr.1], hr.2⟩)
      hFt_int (hF'_meas t ⟨ht.1, by linarith [ht.2, W.hb₁h₀]⟩)
      (ae_of_all _ fun τ hτ r hr ↦ hF'_loc_bdd d hd r hr τ hτ)
      intervalIntegrable_const (ae_of_all _ fun τ hτ r hr ↦ by
        rw [Set.uIoc_of_le ha₁_pos.le] at hτ
        have hr_oo : r ∈ Set.Ioo 0 W.T := ⟨by linarith [hr.1], by linarith [hr.2, W.hbT]⟩
        exact (hasDerivAt_causalHeatKernelX_comp_pos (g := fun u ↦ ε * (W.s u - W.s τ))
          (σ := fun u ↦ α * (u - τ)) (((W.s_hasDerivAt hr_oo).sub_const (W.s τ)).const_mul ε)
          (by simpa only [mul_one] using ((hasDerivAt_id' r).sub_const τ).const_mul α)
          (mul_pos hα (by linarith [hr.1, hτ.2]))).mul_const (α * v τ))).2).const_mul 2
  · refine ⟨4 * C₀, by positivity, fun t ht ↦ ?_⟩
    have h0 : (0 : ℝ) ∉ Set.uIcc (t - W.a₁) t := by
      rw [Set.uIcc_of_le (by linarith)]; intro h0; linarith [h0.1, ht.1]
    have hint_rpow : IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (-(3 / 2 : ℝ))) volume 0 W.a₁ := by
      simpa only [sub_self, sub_zero, sub_sub_cancel] using
        ((intervalIntegral.intervalIntegrable_rpow (a := t - W.a₁) (b :=
          t) (Or.inr h0)).comp_sub_left t).symm
    have hval_rpow : ∫ τ in (0 : ℝ)..W.a₁, (t - τ) ^ (-(3 / 2 : ℝ)) ≤
        2 * (Real.sqrt (t - W.a₁))⁻¹ := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-(3 / 2 : ℝ))) t, sub_zero,
        integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
      have hneg_half : (t - W.a₁) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (t - W.a₁))⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg (sub_nonneg.mpr ht.1.le)]
      have ht_nn : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [ha₁_pos, ht.1]) _
      rw [show (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) by norm_num, hneg_half]
      linarith
    have hle := intervalIntegral.norm_integral_le_of_norm_le ha₁_pos.le
      (ae_of_all _ fun τ hτ ↦ by
        have hpt := hF'_pt t ⟨ht.1, by linarith [ht.2, W.hb₁h₀]⟩ τ
          (by rwa [Set.uIoc_of_le ha₁_pos.le])
        have hrt : 0 < t - τ := by linarith [ht.1, hτ.2]
        have heq : ((t - τ) * Real.sqrt (t - τ))⁻¹ = (t - τ) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hrt.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0),
            ← Real.rpow_neg hrt.le]; norm_num
        rw [Real.norm_eq_abs]; rwa [heq] at hpt)
      (hint_rpow.const_mul C₀)
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hle
    rw [abs_mul, abs_of_pos two_pos]
    calc 2 * |∫ τ in (0 : ℝ)..W.a₁, F' t τ|
        ≤ 2 * (C₀ * ∫ τ in (0 : ℝ)..W.a₁, (t - τ) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ ≤ 2 * (C₀ * (2 * (Real.sqrt (t - W.a₁))⁻¹)) := by gcongr
      _ = 4 * C₀ * (Real.sqrt (t - W.a₁))⁻¹ := by ring

private theorem strip_weighted_tendsto (W : VolterraWindow) {α ε : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hε : |ε| = 1)
    (hv_cont : ContinuousOn v (Set.Ioc 0 W.T)) (hv_bdd : ∀ τ ∈ Set.Ioc 0 W.T, |v τ| ≤ W.M) :
    let B : ℝ → ℝ → ℝ := fun h t ↦ h⁻¹ * ∫ σ in (t - W.a₁)..(t + h - W.a₁),
      causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ))
    let WB₀ : ℝ → ℝ := fun t ↦ if W.a₁ < t then
      (t - W.a₁) ^ (3 / 4 : ℝ) *
        (causalHeatKernelX (ε * (W.s t - W.s W.a₁)) (α * (t - W.a₁)) * (α * v W.a₁)) else 0
    ContinuousOn WB₀ (Set.Icc W.a₁ W.b₁) ∧
      TendstoUniformlyOn (fun h t ↦ (t - W.a₁) ^ (3 / 4 : ℝ) * B h t) WB₀
        (𝓝[>] 0) (Set.Icc W.a₁ W.b₁) := by
  intro B WB₀
  have ha₁_pos : 0 < W.a₁ := lt_trans W.ha₀ W.ha₁
  have hb₁h₀T : W.b₁ + W.h₀ ≤ W.T := by linarith [W.hb₁h₀, W.hbT]
  have hrpow_mul : ∀ {x : ℝ}, 0 < x → x ^ (3 / 4 : ℝ) * (Real.sqrt x)⁻¹ = x ^ (1 / 4 : ℝ) :=
    fun hx ↦ by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; norm_num
  set CB : ℝ := (W.Λ / (4 * Real.sqrt (Real.pi * α))) * W.M
  have hCB : 0 ≤ CB := by have := W.Λ_nonneg; have := W.hM; positivity
  have hWB₀_bdd : ∀ t ∈ Set.Icc W.a₁ W.b₁, |WB₀ t| ≤ CB * (t - W.a₁) ^ (1 / 4 : ℝ) := fun t ht ↦ by
    by_cases hgt : W.a₁ < t
    · rw [show WB₀ t = (t - W.a₁) ^ (3 / 4 : ℝ) * (causalHeatKernelX (ε * (W.s t - W.s W.a₁))
        (α * (t - W.a₁)) * (α * v W.a₁)) from ite_eq_left_iff.mpr fun h ↦ (h hgt).elim,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _), abs_mul, abs_mul,
        abs_of_pos hα]
      have hk := W.abs_kernelX_mul_le (r := t) (τ := W.a₁) hα hε
        ⟨by linarith [ht.1], by linarith [ht.2, W.hh₀, hb₁h₀T]⟩
        ⟨ha₁_pos.le, by linarith [W.hab₁, W.hh₀, hb₁h₀T]⟩ hgt
      have hv := hv_bdd W.a₁ ⟨ha₁_pos, by linarith [W.hab₁, W.hh₀, hb₁h₀T]⟩
      have hprod : |causalHeatKernelX (ε * (W.s t - W.s W.a₁)) (α * (t - W.a₁))| * (α * |v W.a₁|) ≤
          CB * (Real.sqrt (t - W.a₁))⁻¹ := by
        rw [← mul_assoc]; dsimp only [CB]
        calc _ ≤ (W.Λ / (4 * Real.sqrt (Real.pi * α))) * (Real.sqrt (t - W.a₁))⁻¹ * W.M :=
              mul_le_mul hk hv (abs_nonneg _) (by have := W.Λ_nonneg; positivity)
          _ = _ := by ring
      calc (t - W.a₁) ^ (3 / 4 : ℝ) *
            (|causalHeatKernelX (ε * (W.s t - W.s W.a₁)) (α * (t - W.a₁))| * (α * |v W.a₁|))
          ≤ (t - W.a₁) ^ (3 / 4 : ℝ) * (CB * (Real.sqrt (t - W.a₁))⁻¹) :=
            mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
        _ = CB * (t - W.a₁) ^ (1 / 4 : ℝ) := by rw [← mul_left_comm, hrpow_mul (sub_pos.mpr hgt)]
    · rw [show WB₀ t = 0 from ite_eq_right_iff.mpr fun h ↦ (hgt h).elim, abs_zero]
      exact mul_nonneg hCB (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
  have hWB₀_cont : ContinuousOn WB₀ (Set.Icc W.a₁ W.b₁) := fun t ht ↦ by
    by_cases hgt : W.a₁ < t
    · have hev : WB₀ =ᶠ[𝓝[Set.Icc W.a₁ W.b₁] t] fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) *
          (causalHeatKernelX (ε * (W.s r - W.s W.a₁)) (α * (r - W.a₁)) * (α * v W.a₁)) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with r (hr : W.a₁ < r)
        exact ite_eq_left_iff.mpr fun h ↦ (h hr).elim
      have ht_oo : t ∈ Set.Ioo 0 W.T := ⟨lt_trans ha₁_pos hgt, by linarith [ht.2, W.hh₀, hb₁h₀T]⟩
      have hpair : ContinuousWithinAt (fun r : ℝ ↦ (ε * (W.s r - W.s W.a₁), α * (r - W.a₁)))
          (Set.Icc W.a₁ W.b₁) t :=
        (continuousWithinAt_const.mul ((W.hs_cont.continuousAt
          (Icc_mem_nhds ht_oo.1 ht_oo.2)).continuousWithinAt.sub continuousWithinAt_const)).prodMk
          (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
      have hc1 : ContinuousWithinAt (fun r : ℝ ↦ (r - W.a₁) ^ (3 / 4 : ℝ)) (Set.Icc W.a₁ W.b₁) t :=
        ((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
          (Or.inl (sub_pos.mpr hgt).ne')).continuousWithinAt
      have hc2 : ContinuousWithinAt
          (fun r : ℝ ↦ causalHeatKernelX (ε * (W.s r - W.s W.a₁)) (α * (r - W.a₁)) * (α * v W.a₁))
          (Set.Icc W.a₁ W.b₁) t :=
        ((continuousAt_causalHeatKernel_of_pos _
            (mul_pos hα (sub_pos.mpr hgt))).2.1.tendsto.comp hpair.tendsto).mul
          continuousWithinAt_const
      exact (hc1.mul hc2).congr_of_eventuallyEq hev (ite_eq_left_iff.mpr fun h ↦ (h hgt).elim)
    · rw [show t = W.a₁ from le_antisymm (not_lt.mp hgt) ht.1, ContinuousWithinAt,
        show WB₀ W.a₁ = 0 from ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim]
      have hc : Continuous (fun r : ℝ ↦ CB * (r - W.a₁) ^ (1 / 4 : ℝ)) :=
        continuous_const.mul ((continuous_id.sub continuous_const).rpow_const fun _ ↦
          Or.inr (by norm_num))
      refine squeeze_zero_norm' (by
          filter_upwards [self_mem_nhdsWithin] with r hr; exact hWB₀_bdd r hr)
        (by simpa only [sub_self, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero] using
          (hc.continuousAt (x := W.a₁)).tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨hWB₀_cont, Metric.tendstoUniformlyOn_iff.mpr fun ε₀ hε₀ ↦ ?_⟩
  set CB1 : ℝ := CB + 1
  set η : ℝ := min ((W.b₁ - W.a₁) / 2) ((ε₀ / (4 * CB1)) ^ 4)
  have hη : 0 < η := lt_min (by linarith [W.hab₁]) (by positivity)
  have hη_pow : 2 * CB * η ^ (1 / 4 : ℝ) < ε₀ := by
    have h1 : η ^ (1 / 4 : ℝ) ≤ ε₀ / (4 * CB1) := by
      calc η ^ (1 / 4 : ℝ) ≤ ((ε₀ / (4 * CB1)) ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hη.le (min_le_right _ _) (by norm_num)
        _ = ε₀ / (4 * CB1) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2 : 2 * CB * (ε₀ / (4 * CB1)) < ε₀ := by
      calc 2 * CB * (ε₀ / (4 * CB1)) = (2 * CB / (4 * CB1)) * ε₀ := by ring
        _ < 1 * ε₀ := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε₀
        _ = ε₀ := one_mul ε₀
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  set K₁ : Set ℝ := Set.Icc W.a₁ (W.b₁ + W.h₀)
  set K₂ : Set ℝ := Set.Icc η (W.b₁ - W.a₁ + W.h₀)
  set K : Set (ℝ × ℝ × ℝ) := K₁ ×ˢ (K₁ ×ˢ K₂)
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p ↦
    causalHeatKernelX (ε * (W.s p.1 - W.s p.2.1)) (α * p.2.2) * (α * v p.2.1)
  have hΦ_cont : ContinuousOn Φ K := fun p hp ↦ by
    have hK₁_cc : K₁ ⊆ Set.Icc 0 W.T := fun r hr ↦ ⟨by linarith [hr.1], le_trans hr.2 hb₁h₀T⟩
    have hK₁_oc : K₁ ⊆ Set.Ioc 0 W.T := fun r hr ↦ ⟨by linarith [hr.1], le_trans hr.2 hb₁h₀T⟩
    have hs1 : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ ↦ W.s q.1) K p :=
      (W.hs_cont.mono hK₁_cc).comp continuous_fst.continuousOn (fun _ (hq : _ ∈ K) ↦ hq.1) p hp
    have hs2 : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ ↦ W.s q.2.1) K p :=
      (W.hs_cont.mono hK₁_cc).comp (continuous_fst.comp continuous_snd).continuousOn
        (fun _ (hq : _ ∈ K) ↦ hq.2.1) p hp
    have hv2 : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ ↦ v q.2.1) K p :=
      (hv_cont.mono hK₁_oc).comp (continuous_fst.comp continuous_snd).continuousOn
        (fun _ (hq : _ ∈ K) ↦ hq.2.1) p hp
    have hpair : ContinuousWithinAt
        (fun q : ℝ × ℝ × ℝ ↦ (ε * (W.s q.1 - W.s q.2.1), α * q.2.2)) K p :=
      (continuousWithinAt_const.mul (hs1.sub hs2)).prodMk
        (continuousWithinAt_const.mul (continuous_snd.comp continuous_snd).continuousWithinAt)
    have hK_c : ContinuousWithinAt
        (fun q : ℝ × ℝ × ℝ ↦ causalHeatKernelX (ε * (W.s q.1 - W.s q.2.1)) (α * q.2.2)) K p :=
      (continuousAt_causalHeatKernel_of_pos _
        (mul_pos hα (lt_of_lt_of_le hη hp.2.2.1))).2.1.tendsto.comp hpair.tendsto
    exact hK_c.mul (continuousWithinAt_const.mul hv2)
  set Wb : ℝ := (W.b₁ - W.a₁) ^ (3 / 4 : ℝ) + 1
  have hWb : 0 < Wb :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (sub_nonneg.mpr W.hab₁.le) _) zero_lt_one
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hΦ_cont) (ε₀ / (2 * Wb)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min W.hh₀ hδ)] with h hh t ht
  have hh_pos : 0 < h := hh.1
  have hh_lt_h0 : h < W.h₀ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_lt_δ : h < δ := lt_of_lt_of_le hh.2 (min_le_right _ _)
  rw [Real.dist_eq, abs_sub_comm]
  by_cases hgt : W.a₁ < t
  · by_cases hsmall : t ≤ W.a₁ + η
    · have hB_le : |B h t| ≤ CB * (Real.sqrt (t - W.a₁))⁻¹ := by
        dsimp only [B]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - W.a₁)
          (b := t + h - W.a₁)
          (f := fun σ ↦ causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) *
            (α * v (t + h - σ)))
          (C := CB * (Real.sqrt (t - W.a₁))⁻¹) fun σ hσ ↦ by
            rw [Set.uIoc_of_le (by linarith)] at hσ
            have hσ_pos : 0 < σ := lt_trans (sub_pos.mpr hgt) hσ.1
            have hk := W.abs_kernelX_mul_le (r := t + h) (τ := t + h - σ) hα hε
              ⟨by linarith [ht.1], by linarith [ht.2, hb₁h₀T]⟩
              ⟨by linarith [hσ.2], by linarith [ht.2, hb₁h₀T]⟩ (by linarith)
            rw [sub_sub_cancel] at hk
            have hsq := inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hgt))
              (Real.sqrt_le_sqrt hσ.1.le)
            have hv := hv_bdd (t + h - σ) ⟨by linarith [hσ.2], by linarith [ht.2, hb₁h₀T]⟩
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα, ← mul_assoc]
            calc _ ≤ (W.Λ / (4 * Real.sqrt (Real.pi * α))) * (Real.sqrt σ)⁻¹ * W.M :=
                  mul_le_mul hk hv (abs_nonneg _) (by have := W.Λ_nonneg; positivity)
              _ ≤ (W.Λ / (4 * Real.sqrt (Real.pi * α))) * (Real.sqrt (t - W.a₁))⁻¹ * W.M := by
                  have := W.Λ_nonneg; have := W.hM; gcongr
              _ = CB * (Real.sqrt (t - W.a₁))⁻¹ := by dsimp only [CB]; ring
        rw [Real.norm_eq_abs, show |t + h - W.a₁ - (t - W.a₁)| = h by
          rw [show t + h - W.a₁ - (t - W.a₁) = h by ring, abs_of_pos hh_pos]] at hle
        calc h⁻¹ * |∫ σ in (t - W.a₁)..(t + h - W.a₁), _|
            ≤ h⁻¹ * (CB * (Real.sqrt (t - W.a₁))⁻¹ * h) :=
              mul_le_mul_of_nonneg_left hle (inv_pos.mpr hh_pos).le
          _ = CB * (Real.sqrt (t - W.a₁))⁻¹ := by field_simp [hh_pos.ne']
      have h1 : |(t - W.a₁) ^ (3 / 4 : ℝ) * B h t| ≤ CB * η ^ (1 / 4 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)]
        calc (t - W.a₁) ^ (3 / 4 : ℝ) * |B h t|
            ≤ (t - W.a₁) ^ (3 / 4 : ℝ) * (CB * (Real.sqrt (t - W.a₁))⁻¹) :=
              mul_le_mul_of_nonneg_left hB_le (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)
          _ = CB * (t - W.a₁) ^ (1 / 4 : ℝ) := by rw [← mul_left_comm, hrpow_mul (sub_pos.mpr hgt)]
          _ ≤ CB * η ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith) (by norm_num)) hCB
      have h2 : |WB₀ t| ≤ CB * η ^ (1 / 4 : ℝ) := (hWB₀_bdd t ht).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith)
          (by norm_num)) hCB)
      linarith [abs_sub ((t - W.a₁) ^ (3 / 4 : ℝ) * B h t) (WB₀ t), hη_pow]
    · push Not at hsmall
      have hB_eq : B h t - Φ (t, W.a₁, t - W.a₁) =
          h⁻¹ * ∫ u in (0 : ℝ)..h, (Φ (t + h, W.a₁ + h - u, t - W.a₁ +
            u) - Φ (t, W.a₁, t - W.a₁)) := by
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun σ ↦ causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) *
            (α * v (t + h - σ))) (t - W.a₁) (a := (0 : ℝ)) (b := h)
        rw [add_zero, show t - W.a₁ + h = t + h - W.a₁ by ring] at hcomp
        have hint_u : IntervalIntegrable
            (fun u : ℝ ↦ Φ (t + h, W.a₁ + h - u, t - W.a₁ + u)) volume 0 h := by
          have hmap : Continuous (fun u : ℝ ↦ (t + h, W.a₁ + h - u, t - W.a₁ + u)) :=
            continuous_const.prodMk
              ((continuous_const.sub continuous_id).prodMk (continuous_const.add continuous_id))
          refine (hΦ_cont.comp hmap.continuousOn (fun u hu ↦ ?_)).intervalIntegrable
          rw [Set.uIcc_of_le hh_pos.le] at hu
          exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
            ⟨by linarith [hu.2], by linarith [W.hab₁, hu.1]⟩,
            ⟨by linarith [hu.1], by linarith [ht.2, hu.2]⟩⟩
        have hconst : Φ (t, W.a₁, t - W.a₁) = h⁻¹ * ∫ _ in (0 : ℝ)..h, Φ (t, W.a₁, t - W.a₁) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hh_pos.ne']
        dsimp only [B]
        rw [← hcomp]
        have hcongr : (∫ u in (0 : ℝ)..h,
            causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - (t - W.a₁ + u))))
              (α * (t - W.a₁ + u)) * (α * v (t + h - (t - W.a₁ + u)))) =
            ∫ u in (0 : ℝ)..h, Φ (t + h, W.a₁ + h - u, t - W.a₁ + u) := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          dsimp only [Φ]; rw [show t + h - (t - W.a₁ + u) = W.a₁ + h - u by ring]
        conv_lhs =>
          rw [hcongr, hconst, ← mul_sub,
            ← intervalIntegral.integral_sub hint_u intervalIntegrable_const]
      have hdiff_le : |B h t - Φ (t, W.a₁, t - W.a₁)| ≤ ε₀ / (2 * Wb) := by
        rw [hB_eq, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
        have hp0 : (t, W.a₁, t - W.a₁) ∈ K :=
          ⟨⟨ht.1, by linarith [ht.2, W.hh₀]⟩, ⟨le_rfl, by linarith [W.hab₁, W.hh₀]⟩,
            ⟨by linarith, by linarith [ht.2, W.hh₀]⟩⟩
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
          (f := fun u ↦ Φ (t + h, W.a₁ + h - u, t - W.a₁ + u) - Φ (t, W.a₁, t - W.a₁))
          (C := ε₀ / (2 * Wb)) fun u hu ↦ by
            rw [Set.uIoc_of_le hh_pos.le] at hu
            have hp1 : (t + h, W.a₁ + h - u, t - W.a₁ + u) ∈ K :=
              ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
                ⟨by linarith [hu.2], by linarith [W.hab₁, hu.1]⟩,
                ⟨by linarith [hu.1], by linarith [ht.2, hu.2]⟩⟩
            have hdist : dist (t + h, W.a₁ + h - u, t - W.a₁ + u) (t, W.a₁, t - W.a₁) < δ := by
              rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
              refine ⟨?_, ?_, ?_⟩
              · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]; exact hh_lt_δ
              · rw [Real.dist_eq, show W.a₁ + h - u - W.a₁ = h - u by ring,
                  abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]
              · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hu.1]; linarith [hu.2]
            have hlt := hδ_uc _ hp1 _ hp0 hdist
            rw [Real.dist_eq] at hlt; simpa only [Real.norm_eq_abs] using hlt.le
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh_pos] at hle
        calc h⁻¹ * |∫ u in (0 : ℝ)..h, _| ≤ h⁻¹ * (ε₀ / (2 * Wb) * h) :=
              mul_le_mul_of_nonneg_left hle (inv_pos.mpr hh_pos).le
          _ = ε₀ / (2 * Wb) := by field_simp [hh_pos.ne']
      rw [show WB₀ t = (t - W.a₁) ^ (3 / 4 : ℝ) * Φ (t, W.a₁, t - W.a₁) from
        ite_eq_left_iff.mpr fun h ↦ (h hgt).elim, ← mul_sub, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.1) _)]
      have hw_le : (t - W.a₁) ^ (3 / 4 : ℝ) ≤ Wb :=
        (Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (by linarith [ht.2] : t - W.a₁ ≤ W.b₁ - W.a₁)
          (by norm_num)).trans (by linarith)
      calc (t - W.a₁) ^ (3 / 4 : ℝ) * |B h t - Φ (t, W.a₁, t - W.a₁)|
          ≤ Wb * (ε₀ / (2 * Wb)) := mul_le_mul hw_le hdiff_le (abs_nonneg _) hWb.le
        _ = ε₀ / 2 := by field_simp [hWb.ne']
        _ < ε₀ := half_lt_self hε₀
  · rw [show t = W.a₁ from le_antisymm (not_lt.mp hgt) ht.1, sub_self,
      Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), zero_mul,
      show WB₀ W.a₁ = 0 from ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, sub_zero, abs_zero]
    exact hε₀


/-! ### 2. Local Contraction and Global Interior `C^1` Regularity -/

private theorem coupled_volterra_local_c1 (W : VolterraWindow)
    {α₁ α₂ ε₁ ε₂ : ℝ} {f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hε₁ : |ε₁| = 1) (hε₂ : |ε₂| = 1)
    (hf₁'_c : ContinuousOn f₁' (Set.Icc W.a₀ W.b₀)) (hf₂'_c : ContinuousOn f₂' (Set.Icc W.a₀ W.b₀))
    (hf₁_d : ∀ t ∈ Set.Ioo W.a₀ W.b₀, HasDerivAt f₁ (f₁' t) t)
    (hf₂_d : ∀ t ∈ Set.Ioo W.a₀ W.b₀, HasDerivAt f₂ (f₂' t) t)
    (hvolt₁ : ∀ t ∈ Set.Icc W.a₀ W.b₀, W.v₁ t = f₁ t + 2 * ∫ τ in (0 : ℝ)..t,
      causalHeatKernelX (ε₁ * (W.s t - W.s τ)) (α₁ * (t - τ)) * (α₁ * W.v₁ τ))
    (hvolt₂ : ∀ t ∈ Set.Icc W.a₀ W.b₀, W.v₂ t = f₂ t + 2 * ∫ τ in (0 : ℝ)..t,
      causalHeatKernelX (ε₂ * (W.s t - W.s τ)) (α₂ * (t - τ)) * (α₂ * W.v₂ τ))
    (hsmall₁ : (8 * W.M * (|W.c₁| + |W.c₂|) + 6 * W.Λ) / Real.sqrt (Real.pi * α₁) *
      Real.sqrt (W.b₁ - W.a₁) ≤ 1 / 2)
    (hsmall₂ : (8 * W.M * (|W.c₁| + |W.c₂|) + 6 * W.Λ) / Real.sqrt (Real.pi * α₂) *
      Real.sqrt (W.b₁ - W.a₁) ≤ 1 / 2) :
    ∃ z₁ z₂ : ℝ → ℝ, ContinuousOn z₁ (Set.Icc W.a₁ W.b₁) ∧ ContinuousOn z₂ (Set.Icc W.a₁ W.b₁) ∧
      (∀ t ∈ Set.Ioo W.a₁ W.b₁, HasDerivAt W.v₁ ((t - W.a₁) ^ (-(3 / 4 : ℝ)) * z₁ t) t) ∧
      (∀ t ∈ Set.Ioo W.a₁ W.b₁, HasDerivAt W.v₂ ((t - W.a₁) ^ (-(3 / 4 : ℝ)) * z₂ t) t) := by
  have ha₁_pos : 0 < W.a₁ := lt_trans W.ha₀ W.ha₁
  have hb₁h₀T : W.b₁ + W.h₀ ≤ W.T := by linarith [W.hb₁h₀, W.hbT]
  let forcing_lim : ∀ {α ε : ℝ} {v f f' : ℝ → ℝ}, 0 < α → |ε| = 1 →
      ContinuousOn v (Set.Ioc 0 W.T) → (∀ τ ∈ Set.Ioc 0 W.T, |v τ| ≤ W.M) →
      ContinuousOn f' (Set.Icc W.a₀ W.b₀) → (∀ t ∈ Set.Ioo W.a₀ W.b₀, HasDerivAt f (f' t) t) →
      ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc W.a₁ W.b₁) ∧
        TendstoUniformlyOn (fun h t ↦ (t - W.a₁) ^ (3 / 4 : ℝ) * ((f (t + h) - f t) / h) +
          (t - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
            causalHeatKernelX (ε * (W.s (t + h) - W.s τ)) (α * (t + h - τ)) * (α * v τ)) -
            2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε * (W.s t - W.s τ)) (α * (t - τ)) * (α * v τ)) / h) +
          2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * (h⁻¹ * ∫ σ in (t - W.a₁)..(t + h - W.a₁),
            causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ)))))
          F (𝓝[>] 0) (Set.Icc W.a₁ W.b₁) := by
    intro α ε v f f' hα hε hv_c hv_b hf'_c hf_d
    obtain ⟨Mf', hMf'⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_c
    set Cf : ℝ := max Mf' 0 * Real.sqrt (W.b₁ + W.h₀ - W.a₁)
    have hsub_oo : Set.Ioo W.a₁ (W.b₁ + W.h₀) ⊆ Set.Ioo W.a₀ W.b₀ := fun r hr ↦
      ⟨lt_trans W.ha₁ hr.1, lt_trans hr.2 W.hb₁h₀⟩
    have hsub_oc : Set.Ioc W.a₁ (W.b₁ + W.h₀) ⊆ Set.Icc W.a₀ W.b₀ := fun r hr ↦
      ⟨(lt_trans W.ha₁ hr.1).le, le_trans hr.2 W.hb₁h₀.le⟩
    obtain ⟨hF1_c, hF1_u⟩ := uniform_weighted_mvt W.hab₁ W.hh₀ (by positivity : 0 ≤ Cf)
      (hf'_c.mono hsub_oc) (fun t ht ↦ hf_d t (hsub_oo ht)) (fun t ht ↦ by
        have h1 : |f' t| ≤ max Mf' 0 :=
          (show |f' t| ≤ Mf' by simpa only [Real.norm_eq_abs] using hMf' t (hsub_oc ht)).trans
            (le_max_left _ _)
        have hsq : Real.sqrt (t - W.a₁) ≤ Real.sqrt (W.b₁ + W.h₀ - W.a₁) :=
          Real.sqrt_le_sqrt (by linarith [ht.2])
        have hpos : 0 < Real.sqrt (t - W.a₁) := Real.sqrt_pos.mpr (sub_pos.mpr ht.1)
        rw [show Cf * (Real.sqrt (t - W.a₁))⁻¹ =
          max Mf' 0 * (Real.sqrt (W.b₁ +
            W.h₀ - W.a₁) / Real.sqrt (t - W.a₁)) by dsimp only [Cf]; ring]
        calc |f' t| ≤ max Mf' 0 * 1 := by linarith
          _ ≤ max Mf' 0 * (Real.sqrt (W.b₁ + W.h₀ - W.a₁) / Real.sqrt (t - W.a₁)) :=
            mul_le_mul_of_nonneg_left ((one_le_div hpos).mpr hsq) (le_max_right _ _))
    obtain ⟨g', hg'_c, hg_d, Cg, hCg, hg'_b⟩ := history_deriv_bound W hα hε hv_c hv_b
    obtain ⟨hF2_c, hF2_u⟩ := uniform_weighted_mvt W.hab₁ W.hh₀ hCg hg'_c hg_d hg'_b
    let WB₀ : ℝ → ℝ := fun t ↦ if W.a₁ < t then
      (t - W.a₁) ^ (3 / 4 : ℝ) *
        (causalHeatKernelX (ε * (W.s t - W.s W.a₁)) (α * (t - W.a₁)) * (α * v W.a₁)) else 0
    obtain ⟨hF3_c, hF3_u⟩ := strip_weighted_tendsto W hα hε hv_c hv_b
    have hF3_u2 : TendstoUniformlyOn
        (fun h t ↦ 2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * (h⁻¹ * ∫ σ in (t - W.a₁)..(t + h - W.a₁),
          causalHeatKernelX (ε * (W.s (t + h) - W.s (t + h - σ))) (α * σ) * (α * v (t + h - σ)))))
        (fun t ↦ 2 * WB₀ t) (𝓝[>] 0) (Set.Icc W.a₁ W.b₁) := by
      rw [Metric.tendstoUniformlyOn_iff] at hF3_u ⊢
      intro ε₀ hε₀
      filter_upwards [hF3_u (ε₀ / 2) (half_pos hε₀)] with h hh t ht
      have hd := hh t ht
      rw [Real.dist_eq] at hd ⊢
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact ⟨_, (hF1_c.add hF2_c).add (continuousOn_const.mul hF3_c),
      (hF1_u.add hF2_u).add hF3_u2⟩
  obtain ⟨F₁, hF₁_c, hF₁_u⟩ := forcing_lim hα₁ hε₁ W.hv₁_cont W.hv₁_bdd hf₁'_c hf₁_d
  obtain ⟨F₂, hF₂_c, hF₂_u⟩ := forcing_lim hα₂ hε₂ W.hv₂_cont W.hv₂_bdd hf₂'_c hf₂_d
  obtain ⟨MF1, hMF1⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₁_c
  obtain ⟨MF2, hMF2⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₂_c
  set MF : ℝ := max (max MF1 MF2) 0 + 1
  have hF_bdd_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 W.h₀ ∧
      ∀ t ∈ Set.Icc W.a₁ W.b₁,
        |(t - W.a₁) ^ (3 / 4 : ℝ) * ((f₁ (t + h) - f₁ t) / h) +
          (t - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
            causalHeatKernelX (ε₁ * (W.s (t + h) - W.s τ)) (α₁ * (t + h - τ)) * (α₁ * W.v₁ τ)) -
            2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε₁ * (W.s t - W.s τ)) (α₁ * (t - τ)) * (α₁ * W.v₁ τ)) / h) +
          2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * (h⁻¹ * ∫ σ in (t - W.a₁)..(t + h - W.a₁),
            causalHeatKernelX (ε₁ * (W.s (t + h) - W.s (t + h - σ))) (α₁ * σ) * (α₁ * W.v₁ (t +
              h - σ))))| ≤ MF ∧
        |(t - W.a₁) ^ (3 / 4 : ℝ) * ((f₂ (t + h) - f₂ t) / h) +
          (t - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
            causalHeatKernelX (ε₂ * (W.s (t + h) - W.s τ)) (α₂ * (t + h - τ)) * (α₂ * W.v₂ τ)) -
            2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε₂ * (W.s t - W.s τ)) (α₂ * (t - τ)) * (α₂ * W.v₂ τ)) / h) +
          2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * (h⁻¹ * ∫ σ in (t - W.a₁)..(t + h - W.a₁),
            causalHeatKernelX (ε₂ * (W.s (t + h) - W.s (t + h - σ))) (α₂ * σ) * (α₂ * W.v₂ (t +
              h - σ))))| ≤ MF := by
    filter_upwards [Ioo_mem_nhdsGT W.hh₀,
      Metric.tendstoUniformlyOn_iff.mp hF₁_u 1 zero_lt_one,
      Metric.tendstoUniformlyOn_iff.mp hF₂_u 1 zero_lt_one] with h hh h1 h2
    refine ⟨hh, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have hd := h1 t ht; rw [Real.dist_eq, abs_sub_comm] at hd
      have hb : |F₁ t| ≤ max (max MF1 MF2) 0 :=
        (show |F₁ t| ≤ MF1 by simpa only [Real.norm_eq_abs] using hMF1 t ht).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      exact abs_le.mpr ⟨by linarith [(abs_lt.mp hd).1, (abs_le.mp hb).1],
        by linarith [(abs_lt.mp hd).2, (abs_le.mp hb).2]⟩
    · have hd := h2 t ht; rw [Real.dist_eq, abs_sub_comm] at hd
      have hb : |F₂ t| ≤ max (max MF1 MF2) 0 :=
        (show |F₂ t| ≤ MF2 by simpa only [Real.norm_eq_abs] using hMF2 t ht).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      exact abs_le.mpr ⟨by linarith [(abs_lt.mp hd).1, (abs_le.mp hb).1],
        by linarith [(abs_lt.mp hd).2, (abs_le.mp hb).2]⟩
  let ψ : (ℝ → ℝ) → ℝ → ℝ → ℝ := fun w h r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((w (r + h) - w r) / h)
  have hψ_cont : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Ioc 0 W.T) →
      ∀ h ∈ Set.Ioo 0 W.h₀, ContinuousOn (ψ w h) (Set.Icc W.a₁ W.b₁) := by
    intro w hw h hh
    have hw1 : ContinuousOn w (Set.Icc W.a₁ W.b₁) :=
      hw.mono fun r hr ↦ ⟨lt_of_lt_of_le ha₁_pos hr.1, le_trans hr.2 (by linarith [W.hh₀, hb₁h₀T])⟩
    have hw2 : ContinuousOn (fun r ↦ w (r + h)) (Set.Icc W.a₁ W.b₁) :=
      hw.comp (continuous_id.add continuous_const).continuousOn fun r hr ↦
        ⟨by linarith [ha₁_pos, hr.1, hh.1], by linarith [hr.2, hh.2, hb₁h₀T]⟩
    exact (((continuous_id.sub continuous_const).rpow_const fun _ ↦
      Or.inr (by norm_num)).continuousOn).mul ((hw2.sub hw1).div_const h)
  have hψ_unif_bdd : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo 0 W.h₀ ∧
      ∀ t ∈ Set.Icc W.a₁ W.b₁, |ψ W.v₁ h t| ≤ 2 * MF ∧ |ψ W.v₂ h t| ≤ 2 * MF := by
    filter_upwards [hF_bdd_ev] with h ⟨hh, hFb⟩
    refine ⟨hh, ?_⟩
    have hne : (Set.Icc W.a₁ W.b₁).Nonempty := ⟨W.a₁, le_rfl, W.hab₁.le⟩
    obtain ⟨t₁, ht₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne ((hψ_cont W.hv₁_cont h hh).abs)
    obtain ⟨t₂, ht₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne ((hψ_cont W.hv₂_cont h hh).abs)
    set Nh : ℝ := max |ψ W.v₁ h t₁| |ψ W.v₂ h t₂|
    have hNh_nn : 0 ≤ Nh := le_trans (abs_nonneg _) (le_max_left _ _)
    have hb1 : ∀ r ∈ Set.Icc W.a₁ W.b₁, |ψ W.v₁ h r| ≤ Nh := fun r hr ↦
      (hmax₁ hr).trans (le_max_left _ _)
    have hb2 : ∀ r ∈ Set.Icc W.a₁ W.b₁, |ψ W.v₂ h r| ≤ Nh := fun r hr ↦
      (hmax₂ hr).trans (le_max_right _ _)
    have hle1 : |ψ W.v₁ h t₁| ≤ MF + (1 / 2) * Nh := by
      have heq := weighted_diffQuot_eq W hα₁ hε₁ W.hv₁_cont W.hv₁_bdd hvolt₁ hh ht₁
      have hL1 := (volterraL1_int_and_bound W hα₁ hε₁ hNh_nn W.hv₁_cont W.hv₁_bdd
        (hψ_cont W.hv₁_cont h hh) (hψ_cont W.hv₂_cont h hh) hb1 hb2 ⟨hh.1.le, hh.2.le⟩ ht₁).2
      have hL2 := (volterraL2_int_and_bound W hα₁ hε₁ hNh_nn (hψ_cont W.hv₁_cont h hh) hb1 ht₁).2
      have hsq : Real.sqrt (t₁ - W.a₁) ≤ Real.sqrt (W.b₁ - W.a₁) :=
        Real.sqrt_le_sqrt (by linarith [ht₁.2])
      have hsum_op : (8 * W.M * (|W.c₁| +
        |W.c₂|) / Real.sqrt (Real.pi * α₁)) * Real.sqrt (t₁ - W.a₁) * Nh +
          (6 * W.Λ / Real.sqrt (Real.pi * α₁)) * Real.sqrt (t₁ - W.a₁) * Nh ≤ (1 / 2) * Nh := by
        have hfac : (8 * W.M * (|W.c₁| +
          |W.c₂|) / Real.sqrt (Real.pi * α₁)) * Real.sqrt (t₁ - W.a₁) * Nh +
            (6 * W.Λ / Real.sqrt (Real.pi * α₁)) * Real.sqrt (t₁ - W.a₁) * Nh =
            ((8 * W.M * (|W.c₁| + |W.c₂|) +
              6 * W.Λ) / Real.sqrt (Real.pi * α₁) * Real.sqrt (t₁ - W.a₁)) * Nh := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hsq
            (by have := W.hM; have := W.Λ_nonneg; positivity)).trans hsmall₁) hNh_nn
      have hF1 := (hFb t₁ ht₁).1
      dsimp only [ψ] at heq hL1 hL2 ⊢
      rw [heq]
      exact (abs_add_le _ _).trans
        (le_trans (add_le_add (abs_add_le _ _) le_rfl) (by linarith))
    have hle2 : |ψ W.v₂ h t₂| ≤ MF + (1 / 2) * Nh := by
      have heq := weighted_diffQuot_eq W hα₂ hε₂ W.hv₂_cont W.hv₂_bdd hvolt₂ hh ht₂
      have hL1 := (volterraL1_int_and_bound W hα₂ hε₂ hNh_nn W.hv₂_cont W.hv₂_bdd
        (hψ_cont W.hv₁_cont h hh) (hψ_cont W.hv₂_cont h hh) hb1 hb2 ⟨hh.1.le, hh.2.le⟩ ht₂).2
      have hL2 := (volterraL2_int_and_bound W hα₂ hε₂ hNh_nn (hψ_cont W.hv₂_cont h hh) hb2 ht₂).2
      have hsq : Real.sqrt (t₂ - W.a₁) ≤ Real.sqrt (W.b₁ - W.a₁) :=
        Real.sqrt_le_sqrt (by linarith [ht₂.2])
      have hsum_op : (8 * W.M * (|W.c₁| +
        |W.c₂|) / Real.sqrt (Real.pi * α₂)) * Real.sqrt (t₂ - W.a₁) * Nh +
          (6 * W.Λ / Real.sqrt (Real.pi * α₂)) * Real.sqrt (t₂ - W.a₁) * Nh ≤ (1 / 2) * Nh := by
        have hfac : (8 * W.M * (|W.c₁| +
          |W.c₂|) / Real.sqrt (Real.pi * α₂)) * Real.sqrt (t₂ - W.a₁) * Nh +
            (6 * W.Λ / Real.sqrt (Real.pi * α₂)) * Real.sqrt (t₂ - W.a₁) * Nh =
            ((8 * W.M * (|W.c₁| + |W.c₂|) +
              6 * W.Λ) / Real.sqrt (Real.pi * α₂) * Real.sqrt (t₂ - W.a₁)) * Nh := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hsq
            (by have := W.hM; have := W.Λ_nonneg; positivity)).trans hsmall₂) hNh_nn
      have hF2 := (hFb t₂ ht₂).2
      dsimp only [ψ] at heq hL1 hL2 ⊢
      rw [heq]
      exact (abs_add_le _ _).trans
        (le_trans (add_le_add (abs_add_le _ _) le_rfl) (by linarith))
    have hNh_le : Nh ≤ 2 * MF := by
      have hmax : Nh ≤ MF + (1 / 2) * Nh := max_le hle1 hle2
      linarith
    exact fun t ht ↦ ⟨(hb1 t ht).trans hNh_le, (hb2 t ht).trans hNh_le⟩
  have hcauchy : ∀ ε > 0, ∃ s ∈ 𝓝[>] (0 : ℝ), ∀ h₁ ∈ s, ∀ h₂ ∈ s,
      ∀ t ∈ Set.Icc W.a₁ W.b₁, |ψ W.v₁ h₁ t - ψ W.v₁ h₂ t| ≤ ε ∧
        |ψ W.v₂ h₁ t - ψ W.v₂ h₂ t| ≤ ε := by
    intro ε hε
    obtain ⟨δ₁, hδ₁, hL1_unif⟩ := volterraL1_unif_h_diff W hα₁ hε₁ (by positivity : 0 ≤ 2 * MF)
      (by positivity : 0 < ε / 8) W.hv₁_cont W.hv₁_bdd
    obtain ⟨δ₂, hδ₂, hL2_unif⟩ := volterraL1_unif_h_diff W hα₂ hε₂ (by positivity : 0 ≤ 2 * MF)
      (by positivity : 0 < ε / 8) W.hv₂_cont W.hv₂_bdd
    have hs_mem : {h : ℝ | h ∈ Set.Ioo 0 (min W.h₀ (min δ₁ δ₂)) ∧
        (∀ t ∈ Set.Icc W.a₁ W.b₁, |ψ W.v₁ h t| ≤ 2 * MF ∧ |ψ W.v₂ h t| ≤ 2 * MF) ∧
        (∀ t ∈ Set.Icc W.a₁ W.b₁, dist (F₁ t) ((t - W.a₁) ^ (3 / 4 : ℝ) * ((f₁ (t +
          h) - f₁ t) / h) +
          (t - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
            causalHeatKernelX (ε₁ * (W.s (t + h) - W.s τ)) (α₁ * (t + h - τ)) * (α₁ * W.v₁ τ)) -
            2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε₁ * (W.s t - W.s τ)) (α₁ * (t - τ)) * (α₁ * W.v₁ τ)) / h) +
          2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * (h⁻¹ * ∫ σ in (t - W.a₁)..(t + h - W.a₁),
            causalHeatKernelX (ε₁ * (W.s (t + h) - W.s (t + h - σ))) (α₁ * σ) * (α₁ * W.v₁ (t +
              h - σ))))) < ε / 8) ∧
        (∀ t ∈ Set.Icc W.a₁ W.b₁, dist (F₂ t) ((t - W.a₁) ^ (3 / 4 : ℝ) * ((f₂ (t +
          h) - f₂ t) / h) +
          (t - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
            causalHeatKernelX (ε₂ * (W.s (t + h) - W.s τ)) (α₂ * (t + h - τ)) * (α₂ * W.v₂ τ)) -
            2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε₂ * (W.s t - W.s τ)) (α₂ * (t - τ)) * (α₂ * W.v₂ τ)) / h) +
          2 * ((t - W.a₁) ^ (3 / 4 : ℝ) * (h⁻¹ * ∫ σ in (t - W.a₁)..(t + h - W.a₁),
            causalHeatKernelX (ε₂ * (W.s (t + h) - W.s (t + h - σ))) (α₂ * σ) * (α₂ * W.v₂ (t +
              h - σ))))) < ε / 8)} ∈
        𝓝[>] (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min W.hh₀ (lt_min hδ₁ hδ₂)), hψ_unif_bdd,
        Metric.tendstoUniformlyOn_iff.mp hF₁_u (ε / 8) (by positivity),
        Metric.tendstoUniformlyOn_iff.mp hF₂_u (ε / 8) (by positivity)] with h hh1 ⟨_, hb⟩ h1 h2
      exact ⟨hh1, hb, h1, h2⟩
    refine ⟨_, hs_mem, fun h₁ ⟨hh₁, hb₁, hF1_1, hF2_1⟩ h₂ ⟨hh₂, _, hF1_2, hF2_2⟩ ↦ ?_⟩
    have hh₁' : h₁ ∈ Set.Ioo 0 W.h₀ := ⟨hh₁.1, lt_of_lt_of_le hh₁.2 (min_le_left _ _)⟩
    have hh₂' : h₂ ∈ Set.Ioo 0 W.h₀ := ⟨hh₂.1, lt_of_lt_of_le hh₂.2 (min_le_left _ _)⟩
    have hne : (Set.Icc W.a₁ W.b₁).Nonempty := ⟨W.a₁, le_rfl, W.hab₁.le⟩
    obtain ⟨t₁, ht₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne
      (((hψ_cont W.hv₁_cont h₁ hh₁').sub (hψ_cont W.hv₁_cont h₂ hh₂')).abs)
    obtain ⟨t₂, ht₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne
      (((hψ_cont W.hv₂_cont h₁ hh₁').sub (hψ_cont W.hv₂_cont h₂ hh₂')).abs)
    set D : ℝ := max |ψ W.v₁ h₁ t₁ - ψ W.v₁ h₂ t₁| |ψ W.v₂ h₁ t₂ - ψ W.v₂ h₂ t₂|
    have hD_nn : 0 ≤ D := le_trans (abs_nonneg _) (le_max_left _ _)
    have hd1 : ∀ r ∈ Set.Icc W.a₁ W.b₁, |ψ W.v₁ h₁ r - ψ W.v₁ h₂ r| ≤ D := fun r hr ↦
      (hmax₁ hr).trans (le_max_left _ _)
    have hd2 : ∀ r ∈ Set.Icc W.a₁ W.b₁, |ψ W.v₂ h₁ r - ψ W.v₂ h₂ r| ≤ D := fun r hr ↦
      (hmax₂ hr).trans (le_max_right _ _)
    have hle1 : |ψ W.v₁ h₁ t₁ - ψ W.v₁ h₂ t₁| ≤ ε / 2 + (1 / 2) * D := by
      have heq1 := weighted_diffQuot_eq W hα₁ hε₁ W.hv₁_cont W.hv₁_bdd hvolt₁ hh₁' ht₁
      have heq2 := weighted_diffQuot_eq W hα₁ hε₁ W.hv₁_cont W.hv₁_bdd hvolt₁ hh₂' ht₁
      have hsub1 := volterraL1_sub W hα₁ hε₁ W.hv₁_cont W.hv₁_bdd
        (hψ_cont W.hv₁_cont h₁ hh₁') (hψ_cont W.hv₂_cont h₁ hh₁')
        (hψ_cont W.hv₁_cont h₂ hh₂') (hψ_cont W.hv₂_cont h₂ hh₂') ⟨hh₂'.1.le, hh₂'.2.le⟩ ht₁
      have hsub2 := volterraL2_sub W hα₁ hε₁ (hψ_cont W.hv₁_cont h₁ hh₁')
        (hψ_cont W.hv₁_cont h₂ hh₂') ht₁
      have hL1d := (volterraL1_int_and_bound W hα₁ hε₁ hD_nn W.hv₁_cont W.hv₁_bdd
        ((hψ_cont W.hv₁_cont h₁ hh₁').sub (hψ_cont W.hv₁_cont h₂ hh₂'))
        ((hψ_cont W.hv₂_cont h₁ hh₁').sub (hψ_cont W.hv₂_cont h₂ hh₂'))
        hd1 hd2 ⟨hh₂'.1.le, hh₂'.2.le⟩ ht₁).2
      have hL2d := (volterraL2_int_and_bound W hα₁ hε₁ hD_nn
        ((hψ_cont W.hv₁_cont h₁ hh₁').sub (hψ_cont W.hv₁_cont h₂ hh₂')) hd1 ht₁).2
      have hL1_h1 := hL1_unif h₁ ⟨hh₁.1,
        lt_min hh₁'.2 (lt_of_lt_of_le hh₁.2 ((min_le_right _ _).trans (min_le_left _ _)))⟩
        (ψ W.v₁ h₁) (ψ W.v₂ h₁) (hψ_cont W.hv₁_cont h₁ hh₁') (hψ_cont W.hv₂_cont h₁ hh₁')
        (fun r hr ↦ (hb₁ r hr).1) (fun r hr ↦ (hb₁ r hr).2) t₁ ht₁
      have hL1_h2 := hL1_unif h₂ ⟨hh₂.1,
        lt_min hh₂'.2 (lt_of_lt_of_le hh₂.2 ((min_le_right _ _).trans (min_le_left _ _)))⟩
        (ψ W.v₁ h₁) (ψ W.v₂ h₁) (hψ_cont W.hv₁_cont h₁ hh₁') (hψ_cont W.hv₂_cont h₁ hh₁')
        (fun r hr ↦ (hb₁ r hr).1) (fun r hr ↦ (hb₁ r hr).2) t₁ ht₁
      have hsq : Real.sqrt (t₁ - W.a₁) ≤ Real.sqrt (W.b₁ - W.a₁) :=
        Real.sqrt_le_sqrt (by linarith [ht₁.2])
      change |volterraL1 W α₁ ε₁ W.v₁ h₂ (fun r ↦ ψ W.v₁ h₁ r - ψ W.v₁ h₂ r)
            (fun r ↦ ψ W.v₂ h₁ r - ψ W.v₂ h₂ r) t₁| ≤ _ at hL1d
      change |volterraL2 W α₁ ε₁ (fun r ↦ ψ W.v₁ h₁ r - ψ W.v₁ h₂ r) t₁| ≤ _ at hL2d
      have hsum_op : |volterraL1 W α₁ ε₁ W.v₁ h₂ (fun r ↦ ψ W.v₁ h₁ r - ψ W.v₁ h₂ r)
            (fun r ↦ ψ W.v₂ h₁ r - ψ W.v₂ h₂ r) t₁| +
          |volterraL2 W α₁ ε₁ (fun r ↦ ψ W.v₁ h₁ r - ψ W.v₁ h₂ r) t₁| ≤ (1 / 2) * D := by
        have h1 : (8 * W.M * (|W.c₁| +
          |W.c₂|) / Real.sqrt (Real.pi * α₁)) * Real.sqrt (t₁ - W.a₁) * D +
            (6 * W.Λ / Real.sqrt (Real.pi * α₁)) * Real.sqrt (t₁ - W.a₁) * D ≤ (1 / 2) * D := by
          rw [show (8 * W.M * (|W.c₁| +
            |W.c₂|) / Real.sqrt (Real.pi * α₁)) * Real.sqrt (t₁ - W.a₁) * D +
              (6 * W.Λ / Real.sqrt (Real.pi * α₁)) * Real.sqrt (t₁ - W.a₁) * D =
              ((8 * W.M * (|W.c₁| + |W.c₂|) +
                6 * W.Λ) / Real.sqrt (Real.pi * α₁) * Real.sqrt (t₁ - W.a₁)) * D by ring]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hsq
              (by have := W.hM; have := W.Λ_nonneg; positivity)).trans hsmall₁) hD_nn
        linarith
      have hF1a := hF1_1 t₁ ht₁; have hF1b := hF1_2 t₁ ht₁
      rw [Real.dist_eq] at hF1a hF1b
      dsimp only [ψ] at heq1 heq2 hsub1 hsub2 hL1_h1 hL1_h2 hsum_op ⊢
      have hdiff_eq : (t₁ - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (t₁ + h₁) - W.v₁ t₁) / h₁) -
          (t₁ - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (t₁ + h₂) - W.v₁ t₁) / h₂) =
          (((t₁ - W.a₁) ^ (3 / 4 : ℝ) * ((f₁ (t₁ + h₁) - f₁ t₁) / h₁) +
            (t₁ - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε₁ * (W.s (t₁ + h₁) - W.s τ)) (α₁ * (t₁ +
                h₁ - τ)) * (α₁ * W.v₁ τ)) -
              2 * ∫ τ in (0 : ℝ)..W.a₁,
                causalHeatKernelX (ε₁ * (W.s t₁ - W.s τ)) (α₁ * (t₁ - τ)) * (α₁ * W.v₁ τ)) / h₁) +
            2 * ((t₁ - W.a₁) ^ (3 / 4 : ℝ) * (h₁⁻¹ * ∫ σ in (t₁ - W.a₁)..(t₁ + h₁ - W.a₁),
              causalHeatKernelX (ε₁ * (W.s (t₁ + h₁) - W.s (t₁ +
                h₁ - σ))) (α₁ * σ) * (α₁ * W.v₁ (t₁ + h₁ - σ)))) - F₁ t₁) +
          (F₁ t₁ - ((t₁ - W.a₁) ^ (3 / 4 : ℝ) * ((f₁ (t₁ + h₂) - f₁ t₁) / h₂) +
            (t₁ - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε₁ * (W.s (t₁ + h₂) - W.s τ)) (α₁ * (t₁ +
                h₂ - τ)) * (α₁ * W.v₁ τ)) -
              2 * ∫ τ in (0 : ℝ)..W.a₁,
                causalHeatKernelX (ε₁ * (W.s t₁ - W.s τ)) (α₁ * (t₁ - τ)) * (α₁ * W.v₁ τ)) / h₂) +
            2 * ((t₁ - W.a₁) ^ (3 / 4 : ℝ) * (h₂⁻¹ * ∫ σ in (t₁ - W.a₁)..(t₁ + h₂ - W.a₁),
              causalHeatKernelX (ε₁ * (W.s (t₁ + h₂) - W.s (t₁ +
                h₂ - σ))) (α₁ * σ) * (α₁ * W.v₁ (t₁ + h₂ - σ))))))) +
          ((volterraL1 W α₁ ε₁ W.v₁ h₁ (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r +
            h₁) - W.v₁ r) / h₁))
              (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁)) t₁ -
            volterraL1 W α₁ ε₁ W.v₁ 0 (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r +
              h₁) - W.v₁ r) / h₁))
              (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁)) t₁) +
          (volterraL1 W α₁ ε₁ W.v₁ 0 (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r +
            h₁) - W.v₁ r) / h₁))
              (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁)) t₁ -
            volterraL1 W α₁ ε₁ W.v₁ h₂ (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r +
              h₁) - W.v₁ r) / h₁))
              (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁)) t₁)) +
          (volterraL1 W α₁ ε₁ W.v₁ h₂
            (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r + h₁) - W.v₁ r) / h₁) -
              (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r + h₂) - W.v₁ r) / h₂))
            (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁) -
              (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₂) - W.v₂ r) / h₂)) t₁ +
          volterraL2 W α₁ ε₁ (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r + h₁) - W.v₁ r) / h₁) -
            (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r + h₂) - W.v₁ r) / h₂)) t₁) := by
        rw [heq1, heq2, hsub1, hsub2]; ring
      rw [hdiff_eq]
      rw [abs_sub_comm] at hF1a hL1_h2
      refine (abs_add_le _ _).trans (le_trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)))
        (abs_add_le _ _)) ?_)
      linarith
    have hle2 : |ψ W.v₂ h₁ t₂ - ψ W.v₂ h₂ t₂| ≤ ε / 2 + (1 / 2) * D := by
      have heq1 := weighted_diffQuot_eq W hα₂ hε₂ W.hv₂_cont W.hv₂_bdd hvolt₂ hh₁' ht₂
      have heq2 := weighted_diffQuot_eq W hα₂ hε₂ W.hv₂_cont W.hv₂_bdd hvolt₂ hh₂' ht₂
      have hsub1 := volterraL1_sub W hα₂ hε₂ W.hv₂_cont W.hv₂_bdd
        (hψ_cont W.hv₁_cont h₁ hh₁') (hψ_cont W.hv₂_cont h₁ hh₁')
        (hψ_cont W.hv₁_cont h₂ hh₂') (hψ_cont W.hv₂_cont h₂ hh₂') ⟨hh₂'.1.le, hh₂'.2.le⟩ ht₂
      have hsub2 := volterraL2_sub W hα₂ hε₂ (hψ_cont W.hv₂_cont h₁ hh₁')
        (hψ_cont W.hv₂_cont h₂ hh₂') ht₂
      have hL1d := (volterraL1_int_and_bound W hα₂ hε₂ hD_nn W.hv₂_cont W.hv₂_bdd
        ((hψ_cont W.hv₁_cont h₁ hh₁').sub (hψ_cont W.hv₁_cont h₂ hh₂'))
        ((hψ_cont W.hv₂_cont h₁ hh₁').sub (hψ_cont W.hv₂_cont h₂ hh₂'))
        hd1 hd2 ⟨hh₂'.1.le, hh₂'.2.le⟩ ht₂).2
      have hL2d := (volterraL2_int_and_bound W hα₂ hε₂ hD_nn
        ((hψ_cont W.hv₂_cont h₁ hh₁').sub (hψ_cont W.hv₂_cont h₂ hh₂')) hd2 ht₂).2
      have hL1_h1 := hL2_unif h₁ ⟨hh₁.1,
        lt_min hh₁'.2 (lt_of_lt_of_le hh₁.2 ((min_le_right _ _).trans (min_le_right _ _)))⟩
        (ψ W.v₁ h₁) (ψ W.v₂ h₁) (hψ_cont W.hv₁_cont h₁ hh₁') (hψ_cont W.hv₂_cont h₁ hh₁')
        (fun r hr ↦ (hb₁ r hr).1) (fun r hr ↦ (hb₁ r hr).2) t₂ ht₂
      have hL1_h2 := hL2_unif h₂ ⟨hh₂.1,
        lt_min hh₂'.2 (lt_of_lt_of_le hh₂.2 ((min_le_right _ _).trans (min_le_right _ _)))⟩
        (ψ W.v₁ h₁) (ψ W.v₂ h₁) (hψ_cont W.hv₁_cont h₁ hh₁') (hψ_cont W.hv₂_cont h₁ hh₁')
        (fun r hr ↦ (hb₁ r hr).1) (fun r hr ↦ (hb₁ r hr).2) t₂ ht₂
      have hsq : Real.sqrt (t₂ - W.a₁) ≤ Real.sqrt (W.b₁ - W.a₁) :=
        Real.sqrt_le_sqrt (by linarith [ht₂.2])
      change |volterraL1 W α₂ ε₂ W.v₂ h₂ (fun r ↦ ψ W.v₁ h₁ r - ψ W.v₁ h₂ r)
            (fun r ↦ ψ W.v₂ h₁ r - ψ W.v₂ h₂ r) t₂| ≤ _ at hL1d
      change |volterraL2 W α₂ ε₂ (fun r ↦ ψ W.v₂ h₁ r - ψ W.v₂ h₂ r) t₂| ≤ _ at hL2d
      have hsum_op : |volterraL1 W α₂ ε₂ W.v₂ h₂ (fun r ↦ ψ W.v₁ h₁ r - ψ W.v₁ h₂ r)
            (fun r ↦ ψ W.v₂ h₁ r - ψ W.v₂ h₂ r) t₂| +
          |volterraL2 W α₂ ε₂ (fun r ↦ ψ W.v₂ h₁ r - ψ W.v₂ h₂ r) t₂| ≤ (1 / 2) * D := by
        have h1 : (8 * W.M * (|W.c₁| +
          |W.c₂|) / Real.sqrt (Real.pi * α₂)) * Real.sqrt (t₂ - W.a₁) * D +
            (6 * W.Λ / Real.sqrt (Real.pi * α₂)) * Real.sqrt (t₂ - W.a₁) * D ≤ (1 / 2) * D := by
          rw [show (8 * W.M * (|W.c₁| +
            |W.c₂|) / Real.sqrt (Real.pi * α₂)) * Real.sqrt (t₂ - W.a₁) * D +
              (6 * W.Λ / Real.sqrt (Real.pi * α₂)) * Real.sqrt (t₂ - W.a₁) * D =
              ((8 * W.M * (|W.c₁| + |W.c₂|) +
                6 * W.Λ) / Real.sqrt (Real.pi * α₂) * Real.sqrt (t₂ - W.a₁)) * D by ring]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hsq
              (by have := W.hM; have := W.Λ_nonneg; positivity)).trans hsmall₂) hD_nn
        linarith
      have hF2a := hF2_1 t₂ ht₂; have hF2b := hF2_2 t₂ ht₂
      rw [Real.dist_eq] at hF2a hF2b
      dsimp only [ψ] at heq1 heq2 hsub1 hsub2 hL1_h1 hL1_h2 hsum_op ⊢
      have hdiff_eq : (t₂ - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (t₂ + h₁) - W.v₂ t₂) / h₁) -
          (t₂ - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (t₂ + h₂) - W.v₂ t₂) / h₂) =
          (((t₂ - W.a₁) ^ (3 / 4 : ℝ) * ((f₂ (t₂ + h₁) - f₂ t₂) / h₁) +
            (t₂ - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε₂ * (W.s (t₂ + h₁) - W.s τ)) (α₂ * (t₂ +
                h₁ - τ)) * (α₂ * W.v₂ τ)) -
              2 * ∫ τ in (0 : ℝ)..W.a₁,
                causalHeatKernelX (ε₂ * (W.s t₂ - W.s τ)) (α₂ * (t₂ - τ)) * (α₂ * W.v₂ τ)) / h₁) +
            2 * ((t₂ - W.a₁) ^ (3 / 4 : ℝ) * (h₁⁻¹ * ∫ σ in (t₂ - W.a₁)..(t₂ + h₁ - W.a₁),
              causalHeatKernelX (ε₂ * (W.s (t₂ + h₁) - W.s (t₂ +
                h₁ - σ))) (α₂ * σ) * (α₂ * W.v₂ (t₂ + h₁ - σ)))) - F₂ t₂) +
          (F₂ t₂ - ((t₂ - W.a₁) ^ (3 / 4 : ℝ) * ((f₂ (t₂ + h₂) - f₂ t₂) / h₂) +
            (t₂ - W.a₁) ^ (3 / 4 : ℝ) * (((2 * ∫ τ in (0 : ℝ)..W.a₁,
              causalHeatKernelX (ε₂ * (W.s (t₂ + h₂) - W.s τ)) (α₂ * (t₂ +
                h₂ - τ)) * (α₂ * W.v₂ τ)) -
              2 * ∫ τ in (0 : ℝ)..W.a₁,
                causalHeatKernelX (ε₂ * (W.s t₂ - W.s τ)) (α₂ * (t₂ - τ)) * (α₂ * W.v₂ τ)) / h₂) +
            2 * ((t₂ - W.a₁) ^ (3 / 4 : ℝ) * (h₂⁻¹ * ∫ σ in (t₂ - W.a₁)..(t₂ + h₂ - W.a₁),
              causalHeatKernelX (ε₂ * (W.s (t₂ + h₂) - W.s (t₂ +
                h₂ - σ))) (α₂ * σ) * (α₂ * W.v₂ (t₂ + h₂ - σ))))))) +
          ((volterraL1 W α₂ ε₂ W.v₂ h₁ (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r +
            h₁) - W.v₁ r) / h₁))
              (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁)) t₂ -
            volterraL1 W α₂ ε₂ W.v₂ 0 (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r +
              h₁) - W.v₁ r) / h₁))
              (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁)) t₂) +
          (volterraL1 W α₂ ε₂ W.v₂ 0 (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r +
            h₁) - W.v₁ r) / h₁))
              (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁)) t₂ -
            volterraL1 W α₂ ε₂ W.v₂ h₂ (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r +
              h₁) - W.v₁ r) / h₁))
              (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁)) t₂)) +
          (volterraL1 W α₂ ε₂ W.v₂ h₂
            (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r + h₁) - W.v₁ r) / h₁) -
              (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₁ (r + h₂) - W.v₁ r) / h₂))
            (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁) -
              (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₂) - W.v₂ r) / h₂)) t₂ +
          volterraL2 W α₂ ε₂ (fun r ↦ (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₁) - W.v₂ r) / h₁) -
            (r - W.a₁) ^ (3 / 4 : ℝ) * ((W.v₂ (r + h₂) - W.v₂ r) / h₂)) t₂) := by
        rw [heq1, heq2, hsub1, hsub2]; ring
      rw [hdiff_eq]
      rw [abs_sub_comm] at hF2a hL1_h2
      refine (abs_add_le _ _).trans (le_trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)))
        (abs_add_le _ _)) ?_)
      linarith
    have hD_le : D ≤ ε := by have := max_le hle1 hle2; linarith
    exact fun t ht ↦ ⟨(hd1 t ht).trans hD_le, (hd2 t ht).trans hD_le⟩
  have extract_limit : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Ioc 0 W.T) →
      (∀ ε > 0, ∃ s ∈ 𝓝[>] (0 : ℝ), ∀ h₁ ∈ s, ∀ h₂ ∈ s, ∀ t ∈ Set.Icc W.a₁ W.b₁, |ψ w h₁ t -
        ψ w h₂ t| ≤ ε) →
      ∃ z : ℝ → ℝ, ContinuousOn z (Set.Icc W.a₁ W.b₁) ∧
        ∀ t ∈ Set.Ioo W.a₁ W.b₁, HasDerivAt w ((t - W.a₁) ^ (-(3 / 4 : ℝ)) * z t) t := by
    intro w hw hc_w
    let Φ : ℝ → C(Set.Icc W.a₁ W.b₁, ℝ) := fun h ↦
      if hh : h ∈ Set.Ioo 0 W.h₀ then ⟨fun x ↦ ψ w h x.1, (hψ_cont hw h hh).comp_continuous
        continuous_subtype_val fun x ↦ x.2⟩
      else 0
    have hΦ_cauchy : Cauchy (Filter.map Φ (𝓝[>] 0)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨s, hs, hsb⟩ := hc_w (ε / 2) (half_pos hε)
      refine ⟨Φ '' (s ∩ Set.Ioo 0 W.h₀),
        Filter.image_mem_map (Filter.inter_mem hs (Ioo_mem_nhdsGT W.hh₀)), ?_⟩
      rintro _ ⟨h₁, ⟨hh₁s, hh₁⟩, rfl⟩ _ ⟨h₂, ⟨hh₂s, hh₂⟩, rfl⟩
      have hd : dist (Φ h₁) (Φ h₂) ≤ ε / 2 := by
        rw [ContinuousMap.dist_le (by positivity)]
        intro x
        dsimp only [Φ]
        rw [dite_eq_left_of_eq_true (eq_true hh₁), dite_eq_left_of_eq_true (eq_true hh₂),
          ContinuousMap.coe_mk, ContinuousMap.coe_mk, Real.dist_eq]
        exact hsb h₁ hh₁s h₂ hh₂s x.1 x.2
      exact lt_of_le_of_lt hd (half_lt_self hε)
    obtain ⟨z₀, hz₀⟩ := CompleteSpace.complete hΦ_cauchy
    let z : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc W.a₁ W.b₁ then z₀ ⟨t, ht⟩ else 0
    have hz_cont : ContinuousOn z (Set.Icc W.a₁ W.b₁) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : Set.domRestrict (Set.Icc W.a₁ W.b₁) z = z₀ :=
        funext fun x ↦ dite_eq_left_of_eq_true (eq_true x.2)
      rw [heq]; exact z₀.continuous
    refine ⟨z, hz_cont, fun t ht ↦ ?_⟩
    set c : ℝ := (W.a₁ + t) / 2
    set d : ℝ := (t + W.b₁) / 2
    have hcd : c < d := by dsimp only [c, d]; linarith [ht.1, ht.2]
    have hc_gt : W.a₁ < c := by dsimp only [c]; linarith [ht.1]
    have hd_lt : d < W.b₁ := by dsimp only [d]; linarith [ht.2]
    have h_unif : TendstoUniformlyOn (fun h r ↦ (w (r + h) - w r) / h)
        (fun r ↦ (r - W.a₁) ^ (-(3 / 4 : ℝ)) * z r) (𝓝[>] 0) (Set.Icc c d) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      set m : ℝ := (c - W.a₁) ^ (3 / 4 : ℝ)
      have hm : 0 < m := Real.rpow_pos_of_pos (sub_pos.mpr hc_gt) _
      have hconv := Metric.tendsto_nhds.mp hz₀ (ε * m) (mul_pos hε hm)
      filter_upwards [hconv, Ioo_mem_nhdsGT W.hh₀] with h hh_d hh r hr
      have hr_cc : r ∈ Set.Icc W.a₁ W.b₁ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hr_gt : W.a₁ < r := lt_of_lt_of_le hc_gt hr.1
      have hpt := (ContinuousMap.dist_apply_le_dist (⟨r, hr_cc⟩ : Set.Icc W.a₁ W.b₁)).trans_lt hh_d
      dsimp only [Φ] at hpt
      rw [dite_eq_left_of_eq_true (eq_true hh), ContinuousMap.coe_mk, Real.dist_eq] at hpt
      rw [Real.dist_eq, abs_sub_comm]
      have hzeq : z r = z₀ ⟨r, hr_cc⟩ := dite_eq_left_of_eq_true (eq_true hr_cc)
      have hfac : (w (r + h) - w r) / h - (r - W.a₁) ^ (-(3 / 4 : ℝ)) * z r =
          (r - W.a₁) ^ (-(3 / 4 : ℝ)) * (ψ w h r - z₀ ⟨r, hr_cc⟩) := by
        dsimp only [ψ]; rw [hzeq, mul_sub, ← mul_assoc, ← Real.rpow_add (sub_pos.mpr hr_gt)]
        norm_num
      rw [hfac, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr_cc.1) _)]
      have hinv : (r - W.a₁) ^ (-(3 / 4 : ℝ)) ≤ m⁻¹ := by
        rw [Real.rpow_neg (sub_nonneg.mpr hr_cc.1)]
        exact inv_anti₀ hm
          (Real.rpow_le_rpow (sub_nonneg.mpr hc_gt.le) (by linarith [hr.1]) (by norm_num))
      calc (r - W.a₁) ^ (-(3 / 4 : ℝ)) * |ψ w h r - z₀ ⟨r, hr_cc⟩|
          < m⁻¹ * (ε * m) := by
            have h1 : (r - W.a₁) ^ (-(3 / 4 : ℝ)) * |ψ w h r - z₀ ⟨r, hr_cc⟩| ≤
                m⁻¹ * |ψ w h r - z₀ ⟨r, hr_cc⟩| := mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
            exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hpt (inv_pos.mpr hm))
        _ = ε := by field_simp [hm.ne']
    have hwc : ContinuousOn w (Set.Icc c (d + W.h₀)) :=
      hw.mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2, hb₁h₀T]⟩
    have hrp_c : ContinuousOn (fun r : ℝ ↦ (r - W.a₁) ^ (-(3 / 4 : ℝ))) (Set.Icc c d) :=
      fun r hr ↦ ((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
        (Or.inl (sub_pos.mpr (lt_of_lt_of_le hc_gt hr.1)).ne')).continuousWithinAt
    have hgc : ContinuousOn (fun r ↦ (r - W.a₁) ^ (-(3 / 4 : ℝ)) * z r) (Set.Icc c d) :=
      hrp_c.mul (hz_cont.mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    exact hasDerivAt_of_tendstoUniformlyOn_diffQuot hcd W.hh₀ hwc hgc h_unif t
      ⟨by dsimp only [c]; linarith [ht.1], by dsimp only [d]; linarith [ht.2]⟩
  obtain ⟨z₁, hz₁_c, hz₁_d⟩ := extract_limit W.hv₁_cont fun ε hε ↦ by
    obtain ⟨s, hs, hsb⟩ :=
      hcauchy ε hε; exact ⟨s, hs, fun h₁ hh₁ h₂ hh₂ t ht ↦ (hsb h₁ hh₁ h₂ hh₂ t ht).1⟩
  obtain ⟨z₂, hz₂_c, hz₂_d⟩ := extract_limit W.hv₂_cont fun ε hε ↦ by
    obtain ⟨s, hs, hsb⟩ :=
      hcauchy ε hε; exact ⟨s, hs, fun h₁ hh₁ h₂ hh₂ t ht ↦ (hsb h₁ hh₁ h₂ hh₂ t ht).2⟩
  exact ⟨z₁, z₂, hz₁_c, hz₂_c, hz₁_d, hz₂_d⟩

/-- Interior `C^1` regularity on `(a₀, b₀)` for bounded continuous solutions `(v₁, v₂)` of the
coupled weakly singular Volterra system of the second kind driven by `C^1` forcing terms
`(f₁, f₂)` and front position `s(t) = s(0) + ∫_0^t (c₁ v₁ + c₂ v₂)`. -/
theorem coupled_volterra_front_densities_c1
    {a₀ b₀ T α₁ α₂ ε₁ ε₂ c₁ c₂ M : ℝ}
    {v₁ v₂ s f₁ f₂ f₁' f₂' : ℝ → ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ < b₀) (hbT : b₀ ≤ T)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hε₁ : |ε₁| = 1) (hε₂ : |ε₂| = 1)
    (hv₁_cont : ContinuousOn v₁ (Set.Ioc 0 T))
    (hv₂_cont : ContinuousOn v₂ (Set.Ioc 0 T))
    (hv₁_bdd : ∀ τ ∈ Set.Ioc 0 T, |v₁ τ| ≤ M)
    (hv₂_bdd : ∀ τ ∈ Set.Ioc 0 T, |v₂ τ| ≤ M)
    (hs_cont : ContinuousOn s (Set.Icc 0 T))
    (hs_eq : ∀ t ∈ Set.Icc 0 T,
      s t = s 0 + ∫ τ in (0 : ℝ)..t, (c₁ * v₁ τ + c₂ * v₂ τ))
    (hf₁'_cont : ContinuousOn f₁' (Set.Icc a₀ b₀))
    (hf₂'_cont : ContinuousOn f₂' (Set.Icc a₀ b₀))
    (hf₁_deriv : ∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt f₁ (f₁' t) t)
    (hf₂_deriv : ∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt f₂ (f₂' t) t)
    (hvolt₁ : ∀ t ∈ Set.Icc a₀ b₀,
      v₁ t = f₁ t + 2 * ∫ τ in (0 : ℝ)..t,
        causalHeatKernelX (ε₁ * (s t - s τ)) (α₁ * (t - τ)) * (α₁ * v₁ τ))
    (hvolt₂ : ∀ t ∈ Set.Icc a₀ b₀,
      v₂ t = f₂ t + 2 * ∫ τ in (0 : ℝ)..t,
        causalHeatKernelX (ε₂ * (s t - s τ)) (α₂ * (t - τ)) * (α₂ * v₂ τ)) :
    ∃ v₁' v₂' : ℝ → ℝ,
      ContinuousOn v₁' (Set.Ioo a₀ b₀) ∧
      ContinuousOn v₂' (Set.Ioo a₀ b₀) ∧
      (∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt v₁ (v₁' t) t) ∧
      (∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt v₂ (v₂' t) t) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (v₁ a₀)) (hv₁_bdd a₀ ⟨ha₀, by linarith⟩)
  set L : ℝ := (|c₁| + |c₂|) * M
  set C₁ : ℝ := (8 * M * (|c₁| + |c₂|) + 6 * L) / Real.sqrt (Real.pi * α₁)
  set C₂ : ℝ := (8 * M * (|c₁| + |c₂|) + 6 * L) / Real.sqrt (Real.pi * α₂)
  set C_op : ℝ := max C₁ C₂ + 1
  have hCop : 0 < C_op := by
    have : 0 ≤ C₁ := by dsimp only [C₁, L]; positivity
    linarith [le_max_left C₁ C₂]
  set δ : ℝ := (1 / (2 * C_op)) ^ 2
  have hδ : 0 < δ := by positivity
  have hloc : ∀ t₀ ∈ Set.Ioo a₀ b₀,
      HasDerivAt v₁ (deriv v₁ t₀) t₀ ∧ HasDerivAt v₂ (deriv v₂ t₀) t₀ ∧
      ContinuousAt (deriv v₁) t₀ ∧ ContinuousAt (deriv v₂) t₀ := by
    intro t₀ ht₀
    set a₁ : ℝ := max ((a₀ + t₀) / 2) (t₀ - δ / 2)
    set b₁ : ℝ := min ((t₀ + b₀) / 2) (a₁ + δ)
    set h₀ : ℝ := (b₀ - b₁) / 2
    have ha₁_gt : a₀ < a₁ := lt_of_lt_of_le (by linarith [ht₀.1]) (le_max_left _ _)
    have ha₁_lt : a₁ < t₀ := max_lt (by linarith [ht₀.1]) (by linarith)
    have hb₁_gt : t₀ < b₁ := lt_min (by linarith [ht₀.2]) (by
      have : t₀ - δ / 2 ≤ a₁ := le_max_right _ _; linarith)
    have hb₁_lt : b₁ < b₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith [ht₀.2])
    have hh₀_pos : 0 < h₀ := by dsimp only [h₀]; linarith
    have hb₁h₀ : b₁ + h₀ < b₀ := by dsimp only [h₀]; linarith
    have hwin : b₁ - a₁ ≤ δ := by have := min_le_right ((t₀ + b₀) / 2) (a₁ + δ); linarith
    have hsq_le : Real.sqrt (b₁ - a₁) ≤ 1 / (2 * C_op) :=
      (Real.sqrt_le_sqrt hwin).trans_eq (Real.sqrt_sq (by positivity))
    let W : VolterraWindow :=
      { a₀, b₀, T, a₁, b₁, h₀, c₁, c₂, M, v₁, v₂, s, ha₀, ha₁ := ha₁_gt,
        hab₁ := lt_trans ha₁_lt hb₁_gt, hh₀ := hh₀_pos, hb₁h₀, hbT, hM,
        hv₁_cont, hv₂_cont, hv₁_bdd, hv₂_bdd, hs_cont, hs_eq }
    have hsm1 : C₁ * Real.sqrt (b₁ - a₁) ≤ 1 / 2 := by
      have h1 : C₁ ≤ C_op := by linarith [le_max_left C₁ C₂]
      calc C₁ * Real.sqrt (b₁ - a₁) ≤ C_op * (1 / (2 * C_op)) :=
            mul_le_mul h1 hsq_le (Real.sqrt_nonneg _) hCop.le
        _ = 1 / 2 := by field_simp [hCop.ne']
    have hsm2 : C₂ * Real.sqrt (b₁ - a₁) ≤ 1 / 2 := by
      have h2 : C₂ ≤ C_op := by linarith [le_max_right C₁ C₂]
      calc C₂ * Real.sqrt (b₁ - a₁) ≤ C_op * (1 / (2 * C_op)) :=
            mul_le_mul h2 hsq_le (Real.sqrt_nonneg _) hCop.le
        _ = 1 / 2 := by field_simp [hCop.ne']
    obtain ⟨z₁, z₂, hz₁_c, hz₂_c, hz₁_d, hz₂_d⟩ :=
      coupled_volterra_local_c1 W hα₁ hα₂ hε₁ hε₂ hf₁'_cont hf₂'_cont hf₁_deriv hf₂_deriv
        hvolt₁ hvolt₂ (by rw [W.Λ_eq]; exact hsm1) (by rw [W.Λ_eq]; exact hsm2)
    have ht₀_oo : t₀ ∈ Set.Ioo a₁ b₁ := ⟨ha₁_lt, hb₁_gt⟩
    have hd1 : HasDerivAt v₁ ((t₀ - a₁) ^ (-(3 / 4 : ℝ)) * z₁ t₀) t₀ := hz₁_d t₀ ht₀_oo
    have hd2 : HasDerivAt v₂ ((t₀ - a₁) ^ (-(3 / 4 : ℝ)) * z₂ t₀) t₀ := hz₂_d t₀ ht₀_oo
    have hev1 : deriv v₁ =ᶠ[𝓝 t₀] fun r ↦ (r - a₁) ^ (-(3 / 4 : ℝ)) * z₁ r := by
      filter_upwards [Ioo_mem_nhds ha₁_lt hb₁_gt] with r hr; exact (hz₁_d r hr).deriv
    have hev2 : deriv v₂ =ᶠ[𝓝 t₀] fun r ↦ (r - a₁) ^ (-(3 / 4 : ℝ)) * z₂ r := by
      filter_upwards [Ioo_mem_nhds ha₁_lt hb₁_gt] with r hr; exact (hz₂_d r hr).deriv
    have hrp : ContinuousAt (fun r : ℝ ↦ (r - a₁) ^ (-(3 / 4 : ℝ))) t₀ :=
      (continuousAt_id.sub continuousAt_const).rpow continuousAt_const
        (Or.inl (sub_pos.mpr ha₁_lt).ne')
    refine ⟨hd1.deriv ▸ hd1, hd2.deriv ▸ hd2,
      (hrp.mul (hz₁_c.continuousAt (Icc_mem_nhds ha₁_lt hb₁_gt))).congr hev1.symm,
      (hrp.mul (hz₂_c.continuousAt (Icc_mem_nhds ha₁_lt hb₁_gt))).congr hev2.symm⟩
  exact ⟨deriv v₁, deriv v₂,
    fun t ht ↦ (hloc t ht).2.2.1.continuousWithinAt,
    fun t ht ↦ (hloc t ht).2.2.2.continuousWithinAt,
    fun t ht ↦ (hloc t ht).1,
    fun t ht ↦ (hloc t ht).2.1⟩


end PaperLib.StefanProblem
