/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.QuasilinearElliptic.WeakDivSolution
public import PaperLib.Analysis.QuasilinearElliptic.LogCrossover

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.PDE.QuasilinearElliptic.IntegralCaccioppoli
import PaperLib.Analysis.PDE.QuasilinearElliptic.KatoTruncation
import PaperLib.Analysis.PDE.QuasilinearElliptic.MoserIteration
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Serrin–Trudinger Weak Harnack Inequality and Sublevel Source Bounds

This module establishes the Serrin–Trudinger weak Harnack inequality for nonnegative local Sobolev
supersolutions `u ∈ W^{1,p}_{\mathrm{loc}}(Ω)` of divergence-form quasilinear elliptic operators
`-div A(x, u, ∇u) ≥ 0` on open subsets `Ω ⊆ ℝ^N` (`N ≥ 1`, `1 < p < N`) satisfying Carathéodory
measurability and standard `p`-structure coercivity and `(p - 1)`-growth bounds, and deduces the
weak Harnack inequality and global source/positivity corollaries for weak divergence supersolutions
`-div A(x, ∇u) ≥ a(x)` (`a ≥ 0`).

## Main results

* `PaperLib.PDE.exists_weakHarnack_const_nonneg`: Serrin–Trudinger weak Harnack inequality for
  `-div A(x, u, ∇u) ≥ 0` with `u ≥ 0` a.e. on `B(x₀, 4r) Subset Ω` and
  `0 < λ < N(p - 1)/(N - p)`.
* `PaperLib.PDE.exists_weakHarnack_const`: shifted Serrin–Trudinger weak Harnack inequality for
  `u ≥ a ≥ 0` a.e. on `B(x₀, 4r) Subset Ω`.
* `PaperLib.PDE.weakHarnack_supersol`: Bochner-average weak Harnack inequality for nonnegative weak
  divergence supersolutions `-div A(x, ∇u) ≥ a(x)` (`a ≥ 0`).
* `PaperLib.PDE.ae_pos_of_isWeakDivSupersol_ne_zero`: global a.e. positivity dichotomy on `ℝⁿ`.
* `PaperLib.PDE.tendsto_measure_sdiff_sublevel_div_ball_zero`: asymptotic sublevel density on large
  balls in `ℝⁿ`.
* `PaperLib.PDE.setIntegral_sublevel_le_essInfOn_minConst`: truncated sublevel source bound on
  `B(0, r)`.
* `PaperLib.PDE.setIntegral_le_essInfOn`: full source bound on `B(0, r)` in terms of
  `essInf_{B(0, r)} u`.

## References

* J. Serrin, *Local behavior of solutions of quasi-linear equations*, Acta Math. 111 (1964),
  247–302, DOI:10.1007/BF02391014.
* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. 20 (1967), 721–747, DOI:10.1002/cpa.3160200406.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math. 14
  (1961), 577–591, DOI:10.1002/cpa.3160140329.
* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math. 14
  (1961), 415–426, DOI:10.1002/cpa.3160140317.
* L. D'Ambrosio and E. Mitidieri, *A priori estimates, positivity results, and nonexistence
  theorems for quasilinear degenerate elliptic inequalities*, Adv. Math. 224 (2010), 967–1020,
  DOI:10.1016/j.aim.2009.12.017.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, DOI:10.1007/978-3-642-61798-0.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module PDE Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.PDE

/-! ### 1. Small-Ball Weak Harnack Inequality for `u + ε` -/

section SmallBallWeakHarnack

variable {N : ℕ}

private lemma qe_exists_smallBall_weakHarnack_eps [NeZero N] {p C₁ C₂ lam : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hlam0 : 0 < lam) (hlam_hi : lam < (N : ℝ) * (p - 1) / ((N : ℝ) - p)) :
    ∃ C_WH : ℝ, 0 < C_WH ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakQuasilinearSupersol p Ω A 0 u →
          ∀ {y : EuclideanSpace ℝ (Fin N)} {ρ ε : ℝ},
            0 < ρ → 0 < ε →
            Metric.closedBall y (16 * √(N : ℝ) * ρ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ)), 0 ≤ u x) →
            (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x + ε) ^ lam ∂volume) ^ (1 / lam) ≤
              ENNReal.ofReal C_WH * ENNReal.ofReal (ballEssInfReal u y ρ + ε) := by
  have hs1 : (1 : ℝ) ≤ √(N : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.one_le (n := N))
  obtain ⟨q₀, C_JN, hq₀, hC_JN, hcross⟩ := quasilinear_log_crossover (n := N)
    (R₁ := 4) (R₂ := 16 * √(N : ℝ)) hp1 hC1 hC2 (by norm_num) (by linarith)
  obtain ⟨C_neg, hC_neg, hneg⟩ := quasilinear_neg_moser_bound (n := N) hp1 hpN hC1 hC2 hq₀
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4)
  obtain ⟨C_pos, hC_pos, hpos⟩ := quasilinear_pos_moser_bound (n := N) hp1 hpN hC1 hC2 hq₀
    hlam0 hlam_hi (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4)
  set C_WH : ℝ := C_pos * C_JN ^ (1 / q₀) * C_neg
  have hC_WH : 0 < C_WH := by dsimp only [C_WH]; positivity
  refine ⟨C_WH, hC_WH, ?_⟩
  intro Ω A hAc hAp u hsol y ρ ε hρ hε hcbΩ hu_nn
  rcases hsol with ⟨gu, hgu, _, hineq⟩
  have hsol' : IsWeakQuasilinearSupersol p Ω A 0 u := ⟨gu, hgu, locallyIntegrableOn_const 0, hineq⟩
  have h4_sub : Metric.ball y (4 * ρ) ⊆ Metric.ball y (16 * √(N : ℝ) * ρ) :=
    Metric.ball_subset_ball (by nlinarith)
  have hcb4Ω : Metric.closedBall y (4 * ρ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (Metric.closedBall_subset_closedBall (by nlinarith)).trans hcbΩ
  have h2_sub : Metric.ball y (2 * ρ) ⊆ Metric.ball y (4 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have h1_sub : Metric.ball y ρ ⊆ Metric.ball y (2 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have hu_4 : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * ρ)), 0 ≤ u x :=
    ae_mono (Measure.restrict_mono h4_sub le_rfl) hu_nn
  have hu_1 : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ), 0 ≤ u x :=
    ae_mono (Measure.restrict_mono (h1_sub.trans h2_sub) le_rfl) hu_4
  set I_pos : ℝ≥0∞ :=
    (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal (u x + ε) ^ q₀ ∂volume) ^ (1 / q₀)
  set I_neg : ℝ≥0∞ :=
    (⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀)
  have hI_neg_pos : I_neg ≠ 0 := by
    intro h0
    have havg0 : ⨍⁻ x in Metric.ball y (4 * ρ),
        ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀ ∂volume = 0 := by
      have hp := ENNReal.rpow_eq_zero_iff.mp h0
      rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith [show 0 < 1 / q₀ by positivity]
    have hlint0 : ∫⁻ x in Metric.ball y (4 * ρ),
        ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀ ∂volume = 0 := by
      rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at havg0
      rcases havg0 with h1 | h2
      · exact h1
      · exact absurd h2 measure_ball_lt_top.ne
    have hmeas_neg : AEMeasurable (fun x ↦ ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀)
        (volume.restrict (Metric.ball y (4 * ρ))) := by
      have hu_m : AEMeasurable u (volume.restrict (Metric.ball y (4 * ρ))) :=
        (hgu.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hcb4Ω) le_rfl))
          |>.aemeasurable
      exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hu_m.add aemeasurable_const).inv)).pow_const _
    have hae0 := (lintegral_eq_zero_iff' hmeas_neg).mp hlint0
    have hemp : ∀ᵐ _ ∂volume.restrict (Metric.ball y (4 * ρ)), False := by
      filter_upwards [hae0, hu_4] with x hx0 hux
      have hpos_val : 0 < ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀ :=
        ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith))) ENNReal.ofReal_ne_top
      exact hpos_val.ne' hx0
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hemp
    exact (measure_ball_pos volume y (by positivity)).ne' hemp
  have hI_neg_top : I_neg ≠ ⊤ := by
    have hhi : ⨍⁻ x in Metric.ball y (4 * ρ), ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀ ∂volume ≤
        ENNReal.ofReal (ε⁻¹) ^ q₀ := by
      have h1 : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * ρ)),
          ENNReal.ofReal ((u x + ε)⁻¹) ^ q₀ ≤ ENNReal.ofReal (ε⁻¹) ^ q₀ :=
        hu_4.mono fun x hux ↦ ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (inv_anti₀ hε (by linarith))) hq₀.le
      have h2 := lintegral_mono_ae h1
      rw [setLIntegral_const] at h2
      rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume y (by positivity)).ne'
        measure_ball_lt_top.ne]
      exact h2
    have htop_hi : (ENNReal.ofReal (ε⁻¹) ^ q₀) ^ (1 / q₀) ≠ ⊤ := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₀.ne', ENNReal.rpow_one]
      exact ENNReal.ofReal_ne_top
    exact ((ENNReal.rpow_le_rpow hhi (by positivity)).trans_lt htop_hi.lt_top).ne
  have hneg_1 := ae_mono (Measure.restrict_mono h1_sub le_rfl)
    (hneg hAc hAp hsol' hρ hε hcb4Ω hu_4)
  set b_enn : ℝ≥0∞ := (ENNReal.ofReal C_neg * I_neg)⁻¹
  have hb_top : b_enn ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_neg).ne' hI_neg_pos)
  have hb_le_u : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ), b_enn.toReal - ε ≤ u x := by
    filter_upwards [hneg_1, hu_1] with x hx_neg hux
    have hv_pos : 0 < u x + ε := by linarith
    have hinv_le : (ENNReal.ofReal (u x + ε))⁻¹ ≤ ENNReal.ofReal C_neg * I_neg := by
      rwa [← ENNReal.ofReal_inv_of_pos hv_pos]
    have hb_le_v : b_enn ≤ ENNReal.ofReal (u x + ε) := by
      have := ENNReal.inv_le_inv.mpr hinv_le
      rwa [inv_inv] at this
    have hreal : b_enn.toReal ≤ u x + ε := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb_le_v
      rwa [ENNReal.toReal_ofReal hv_pos.le] at h1
    linarith
  have hb_le_inf : b_enn ≤ ENNReal.ofReal (ballEssInfReal u y ρ + ε) := by
    have h1 : b_enn.toReal - ε ≤ ballEssInfReal u y ρ :=
      (le_ballEssInfReal_iff hρ ⟨0, hu_1⟩).mpr hb_le_u
    rw [← ENNReal.ofReal_toReal hb_top]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hprod : I_pos * I_neg ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) := by
    have hc := hcross hq₀ le_rfl hAc hAp hsol' hρ hε hcbΩ hu_nn
    have hrp := ENNReal.rpow_le_rpow hc (show 0 ≤ 1 / q₀ by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos hC_JN] at hrp
    exact hrp
  have hI_pos_le : I_pos ≤ ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) *
      ENNReal.ofReal (ballEssInfReal u y ρ + ε) := by
    have hmul_inv : I_pos = (I_pos * I_neg) * I_neg⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hI_neg_pos hI_neg_top, mul_one]
    have hinv_eq : I_neg⁻¹ = ENNReal.ofReal C_neg * b_enn := by
      dsimp only [b_enn]
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hC_neg).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC_neg).ne' ENNReal.ofReal_ne_top,
        one_mul]
    calc I_pos = (I_pos * I_neg) * (ENNReal.ofReal C_neg * b_enn) := by
          conv_lhs => rw [hmul_inv, hinv_eq]
      _ ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) *
            (ENNReal.ofReal C_neg * ENNReal.ofReal (ballEssInfReal u y ρ + ε)) :=
          mul_le_mul' hprod (mul_le_mul' le_rfl hb_le_inf)
      _ = ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) *
            ENNReal.ofReal (ballEssInfReal u y ρ + ε) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hp_bound := hpos hAc hAp hsol' hρ hε hcb4Ω hu_4
  calc (⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x + ε) ^ lam ∂volume) ^ (1 / lam)
      ≤ ENNReal.ofReal C_pos * I_pos := hp_bound
    _ ≤ ENNReal.ofReal C_pos *
          (ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) *
            ENNReal.ofReal (ballEssInfReal u y ρ + ε)) :=
        mul_le_mul' le_rfl hI_pos_le
    _ = ENNReal.ofReal C_WH * ENNReal.ofReal (ballEssInfReal u y ρ + ε) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]; dsimp only [C_WH]; ring_nf

end SmallBallWeakHarnack

/-! ### 2. Macroscopic Serrin–Trudinger Weak Harnack Inequality -/

section MacroWeakHarnack

variable {N : ℕ}

private lemma qe_exists_macro_weakHarnack_eps [NeZero N] {p C₁ C₂ lam : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hlam0 : 0 < lam) (hlam_hi : lam < (N : ℝ) * (p - 1) / ((N : ℝ) - p)) :
    ∃ C_MWH : ℝ, 0 < C_MWH ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakQuasilinearSupersol p Ω A 0 u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r ε : ℝ},
            0 < r → 0 < ε →
            Metric.closedBall x₀ (4 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ (4 * r)), 0 ≤ u x) →
            (⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x + ε) ^ lam ∂volume) ^ (1 / lam) ≤
              ENNReal.ofReal C_MWH * ENNReal.ofReal (ballEssInfReal u x₀ r + ε) := by
  obtain ⟨C_WH, hC_WH, hWH⟩ :=
    qe_exists_smallBall_weakHarnack_eps (N := N) hp1 hpN hC1 hC2 hlam0 hlam_hi
  set M_ch : ℕ := 128 * N
  set B_int : ℤ := 256 * (N : ℤ) ^ 2
  set C_step : ℝ := (2 : ℝ) ^ ((N : ℝ) / lam) * C_WH
  have hC_step : 0 < C_step := by dsimp only [C_step]; positivity
  set N_grid : ℝ := ((2 * (256 * N ^ 2) + 1 : ℕ) : ℝ) ^ N
  have hN_grid : 0 < N_grid := by dsimp only [N_grid]; positivity
  set C_MWH : ℝ := N_grid ^ (1 / lam) * (C_WH * C_step ^ (2 * M_ch))
  have hC_MWH : 0 < C_MWH := by dsimp only [C_MWH]; positivity
  refine ⟨C_MWH, hC_MWH, ?_⟩
  intro Ω A hAc hAp u hsol x₀ r ε hr hε hcb4Ω hu_4r
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsN_le_N : √(N : ℝ) ≤ (N : ℝ) := by
    calc √(N : ℝ) ≤ √((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hN_pos.le
  set ρ : ℝ := r / (32 * (N : ℝ))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have h16ρ_le : 16 * √(N : ℝ) * ρ ≤ r / 2 := by
    dsimp only [ρ]
    rw [show 16 * √(N : ℝ) * (r / (32 * (N : ℝ))) = (√(N : ℝ) / (N : ℝ)) * (r / 2) by ring]
    have hdiv : √(N : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hsN_le_N
    nlinarith
  have hρ_le_r32 : ρ ≤ r / 32 := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hball_safe : ∀ y : EuclideanSpace ℝ (Fin N), dist y x₀ < (7 / 2) * r →
      Metric.closedBall y (16 * √(N : ℝ) * ρ) ⊆ Metric.closedBall x₀ (4 * r) := fun y hy x hx ↦ by
    rw [Metric.mem_closedBall] at hx ⊢
    calc dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      _ ≤ 16 * √(N : ℝ) * ρ + (7 / 2) * r := add_le_add hx hy.le
      _ ≤ r / 2 + (7 / 2) * r := by linarith
      _ = 4 * r := by ring
  have hstep : ∀ y z : EuclideanSpace ℝ (Fin N),
      dist y x₀ < (7 / 2) * r → dist z y < ρ →
      ENNReal.ofReal (ballEssInfReal u z ρ + ε) ≤
        ENNReal.ofReal C_step * ENNReal.ofReal (ballEssInfReal u y ρ + ε) := fun y z hy hzy ↦ by
    have hBy_cb : Metric.closedBall y (16 * √(N : ℝ) * ρ) ⊆ Metric.closedBall x₀ (4 * r) :=
      hball_safe y hy
    have hBy_ball : Metric.ball y (16 * √(N : ℝ) * ρ) ⊆ Metric.ball x₀ (4 * r) := fun w hw ↦ by
      rw [Metric.mem_ball] at hw ⊢
      calc dist w x₀ ≤ dist w y + dist y x₀ := dist_triangle w y x₀
        _ < 16 * √(N : ℝ) * ρ + (7 / 2) * r := add_lt_add hw hy
        _ ≤ r / 2 + (7 / 2) * r := by linarith
        _ = 4 * r := by ring
    have hu_y : ∀ᵐ x ∂volume.restrict (Metric.ball y (16 * √(N : ℝ) * ρ)), 0 ≤ u x :=
      ae_mono (Measure.restrict_mono hBy_ball le_rfl) hu_4r
    have hwh := hWH hAc hAp hsol hρ hε (hBy_cb.trans hcb4Ω) hu_y
    have hsub : Metric.ball z ρ ⊆ Metric.ball y (2 * ρ) := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x z y]
    have hvol_eq : volume (Metric.ball y (2 * ρ)) =
        ENNReal.ofReal ((2 : ℝ) ^ N) * volume (Metric.ball z ρ) := by
      rw [volume_ball_eq_ofReal_pow y (by positivity), volume_ball_eq_ofReal_pow z hρ,
        mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hu_z : ∀ᵐ x ∂volume.restrict (Metric.ball z ρ), 0 ≤ u x := by
      have hs1 : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.mpr hN1
      exact ae_mono (Measure.restrict_mono (hsub.trans (Metric.ball_subset_ball (by nlinarith)))
        le_rfl) hu_y
    have hconst_le : ENNReal.ofReal (ballEssInfReal u z ρ + ε) ^ lam ≤
        ⨍⁻ x in Metric.ball z ρ, ENNReal.ofReal (u x + ε) ^ lam ∂volume := by
      have h1 : ENNReal.ofReal (ballEssInfReal u z ρ + ε) ^ lam =
          ⨍⁻ _ in Metric.ball z ρ, ENNReal.ofReal (ballEssInfReal u z ρ + ε) ^ lam ∂volume := by
        rw [setLAverage_const (measure_ball_pos volume z hρ).ne' measure_ball_lt_top.ne]
      rw [h1, setLAverage_eq, setLAverage_eq]
      refine ENNReal.div_le_div_right (lintegral_mono_ae ?_) _
      filter_upwards [ballEssInfReal_ae_le ⟨0, hu_z⟩] with x hx
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hlam0.le
    have havg_le : ⨍⁻ x in Metric.ball z ρ, ENNReal.ofReal (u x + ε) ^ lam ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) *
          ⨍⁻ x in Metric.ball y (2 * ρ), ENNReal.ofReal (u x + ε) ^ lam ∂volume := by
      rw [setLAverage_eq, setLAverage_eq, hvol_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top),
        ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
        one_mul]
      exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
    have hpow := ENNReal.rpow_le_rpow (hconst_le.trans havg_le) (one_div_nonneg.mpr hlam0.le)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hlam0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hlam0.le),
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_natCast (2 : ℝ) N,
      ← Real.rpow_mul zero_le_two, mul_one_div] at hpow
    calc ENNReal.ofReal (ballEssInfReal u z ρ + ε)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) / lam)) *
            (ENNReal.ofReal C_WH * ENNReal.ofReal (ballEssInfReal u y ρ + ε)) :=
          hpow.trans (mul_le_mul' le_rfl hwh)
      _ = ENNReal.ofReal C_step * ENNReal.ofReal (ballEssInfReal u y ρ + ε) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hchain_any : ∀ (w y : EuclideanSpace ℝ (Fin N)),
      dist w x₀ < r + ρ → dist y x₀ < 2 * r + ρ →
      ENNReal.ofReal (ballEssInfReal u y ρ + ε) ≤
        ENNReal.ofReal (C_step ^ M_ch) * ENNReal.ofReal (ballEssInfReal u w ρ + ε) :=
    fun w y hw hy ↦ by
      let z : ℕ → EuclideanSpace ℝ (Fin N) := fun j ↦
        w + ((j : ℝ) / (M_ch : ℝ)) • (y - w)
      have hM_pos : (0 : ℝ) < (M_ch : ℝ) := by dsimp only [M_ch]; push_cast; positivity
      have hind : ∀ j : ℕ, j ≤ M_ch →
          ENNReal.ofReal (ballEssInfReal u (z j) ρ + ε) ≤
            ENNReal.ofReal (C_step ^ j) * ENNReal.ofReal (ballEssInfReal u w ρ + ε) := by
        intro j
        induction j with
        | zero =>
          intro _
          have hz0 : z 0 = w := by simp [z]
          rw [hz0, pow_zero, ENNReal.ofReal_one, one_mul]
        | succ j ih =>
          intro hj
          have hj_le : j ≤ M_ch := Nat.le_of_succ_le hj
          have hfrac_nn : 0 ≤ (j : ℝ) / (M_ch : ℝ) := by positivity
          have hfrac_le1 : (j : ℝ) / (M_ch : ℝ) ≤ 1 :=
            (div_le_one hM_pos).mpr (by exact_mod_cast hj_le)
          have hzj_dist : dist (z j) x₀ < (7 / 2) * r := by
            have hconv : z j - x₀ =
                (1 - (j : ℝ) / (M_ch : ℝ)) • (w - x₀) + ((j : ℝ) / (M_ch : ℝ)) • (y - x₀) := by
              dsimp only [z]; module
            rw [dist_eq_norm, hconv]
            calc ‖(1 - (j : ℝ) / (M_ch : ℝ)) • (w - x₀) + ((j : ℝ) / (M_ch : ℝ)) • (y - x₀)‖
                ≤ ‖(1 - (j : ℝ) / (M_ch : ℝ)) • (w - x₀)‖ +
                    ‖((j : ℝ) / (M_ch : ℝ)) • (y - x₀)‖ := norm_add_le _ _
              _ = (1 - (j : ℝ) / (M_ch : ℝ)) * dist w x₀ +
                    ((j : ℝ) / (M_ch : ℝ)) * dist y x₀ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg hfrac_nn, dist_eq_norm, dist_eq_norm]
              _ ≤ (1 - (j : ℝ) / (M_ch : ℝ)) * (2 * r) + ((j : ℝ) / (M_ch : ℝ)) * (3 * r) := by
                  have h1 : (1 - (j : ℝ) / (M_ch : ℝ)) * dist w x₀ ≤
                      (1 - (j : ℝ) / (M_ch : ℝ)) * (2 * r) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                  have h2 : ((j : ℝ) / (M_ch : ℝ)) * dist y x₀ ≤
                      ((j : ℝ) / (M_ch : ℝ)) * (3 * r) :=
                    mul_le_mul_of_nonneg_left (by linarith) hfrac_nn
                  linarith
              _ = 2 * r + ((j : ℝ) / (M_ch : ℝ)) * r := by ring
              _ ≤ 2 * r + 1 * r := by nlinarith
              _ < (7 / 2) * r := by linarith
          have hstep_dist : dist (z (j + 1)) (z j) < ρ := by
            have h1 : z (j + 1) - z j = ((1 : ℝ) / (M_ch : ℝ)) • (y - w) := by
              dsimp only [z]
              rw [add_sub_add_left_eq_sub, ← sub_smul]
              congr 1; push_cast; ring
            rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
            have hlt4r : dist y w < 4 * r := by
              calc dist y w ≤ dist y x₀ + dist x₀ w := dist_triangle y x₀ w
                _ = dist y x₀ + dist w x₀ := by rw [dist_comm x₀ w]
                _ < (2 * r + ρ) + (r + ρ) := add_lt_add hy hw
                _ < 4 * r := by linarith
            calc (1 / (M_ch : ℝ)) * dist y w < (1 / (M_ch : ℝ)) * (4 * r) :=
                  mul_lt_mul_of_pos_left hlt4r (by positivity)
              _ = ρ := by dsimp only [M_ch, ρ]; push_cast; field_simp [hN_pos.ne']; ring
          calc ENNReal.ofReal (ballEssInfReal u (z (j + 1)) ρ + ε)
              ≤ ENNReal.ofReal C_step * ENNReal.ofReal (ballEssInfReal u (z j) ρ + ε) :=
                hstep (z j) (z (j + 1)) hzj_dist hstep_dist
            _ ≤ ENNReal.ofReal C_step *
                  (ENNReal.ofReal (C_step ^ j) * ENNReal.ofReal (ballEssInfReal u w ρ + ε)) :=
                mul_le_mul' le_rfl (ih hj_le)
            _ = ENNReal.ofReal (C_step ^ (j + 1)) *
                  ENNReal.ofReal (ballEssInfReal u w ρ + ε) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hC_step.le, pow_succ']
      have hzM : z M_ch = y := by
        dsimp only [z]
        rw [div_self hM_pos.ne', one_smul, add_sub_cancel]
      simpa [hzM] using hind M_ch le_rfl
  have hchain : ∀ y : EuclideanSpace ℝ (Fin N), dist y x₀ < 2 * r + ρ →
      ENNReal.ofReal (ballEssInfReal u y ρ + ε) ≤
        ENNReal.ofReal (C_step ^ M_ch) * ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε) :=
    fun y hy ↦ hchain_any x₀ y (by simpa using (by positivity : 0 < r + ρ)) hy
  set h : ℝ := ρ / √(N : ℝ)
  have hh_pos : 0 < h := div_pos hρ hsN_pos
  let I_grid : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-B_int) B_int
  let gridPt : (Fin N → ℤ) → EuclideanSpace ℝ (Fin N) := fun g ↦
    x₀ + WithLp.toLp 2 (fun i : Fin N ↦ (g i : ℝ) * h)
  let S_grid : Finset (Fin N → ℤ) :=
    I_grid.filter fun g ↦ dist (gridPt g) x₀ < 2 * r + ρ
  have hcover : Metric.ball x₀ (2 * r) ⊆
      ⋃ g ∈ S_grid, Metric.ball (gridPt g) (2 * ρ) := fun x hx ↦ by
    rw [Metric.mem_ball] at hx
    let g : Fin N → ℤ := fun i ↦ ⌊((x - x₀) i) / h⌋
    have hg_dist : dist x (gridPt g) < ρ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum_lt : ∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2 < ρ ^ 2 := by
        have hterm : ∀ i : Fin N, ‖(x - gridPt g) i‖ ^ 2 < h ^ 2 := fun i ↦ by
          have hcoord : (x - gridPt g) i = (x - x₀) i - (g i : ℝ) * h := by
            simp [gridPt]; ring
          rw [hcoord, Real.norm_eq_abs]
          have hlo : (g i : ℝ) ≤ (x - x₀) i / h := Int.floor_le _
          have hhi : (x - x₀) i / h < (g i : ℝ) + 1 := Int.lt_floor_add_one _
          have hlo' : 0 ≤ (x - x₀) i - (g i : ℝ) * h := by
            have := (le_div_iff₀ hh_pos).mp hlo; linarith
          have hhi' : (x - x₀) i - (g i : ℝ) * h < h := by
            have := (div_lt_iff₀ hh_pos).mp hhi; linarith
          rw [abs_of_nonneg hlo']
          nlinarith
        calc ∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2
            < ∑ _ : Fin N, h ^ 2 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
          _ = (N : ℝ) * h ^ 2 := by simp
          _ = ρ ^ 2 := by
              dsimp only [h]
              rw [div_pow, Real.sq_sqrt hN_pos.le]
              field_simp [hN_pos.ne']
      calc √(∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2) < √(ρ ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
        _ = ρ := Real.sqrt_sq hρ.le
    have hg_center : dist (gridPt g) x₀ < 2 * r + ρ := by
      calc dist (gridPt g) x₀ ≤ dist (gridPt g) x + dist x x₀ := dist_triangle _ _ _
        _ = dist x (gridPt g) + dist x x₀ := by rw [dist_comm]
        _ < ρ + 2 * r := add_lt_add hg_dist hx
        _ = 2 * r + ρ := add_comm _ _
    have hg_mem_I : g ∈ I_grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hci : |(x - x₀) i| ≤ 2 * r := by
        have h1 : |(x - x₀) i| ≤ ‖x - x₀‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) i
        rw [← dist_eq_norm] at h1
        exact h1.trans hx.le
      have hdiv_le : |(x - x₀) i / h| ≤ 64 * (N : ℝ) ^ 2 := by
        rw [abs_div, abs_of_pos hh_pos]
        calc |(x - x₀) i| / h ≤ (2 * r) / h :=
              div_le_div_of_nonneg_right hci hh_pos.le
          _ = 64 * (N : ℝ) * √(N : ℝ) := by
              dsimp only [h, ρ]; field_simp [hN_pos.ne', hsN_pos.ne']; ring
          _ ≤ 64 * (N : ℝ) * (N : ℝ) := by nlinarith
          _ = 64 * (N : ℝ) ^ 2 := by ring
      have hB_cast : (B_int : ℝ) = 256 * (N : ℝ) ^ 2 := by dsimp only [B_int]; push_cast; ring
      have hhi_real : (x - x₀) i / h ≤ (B_int : ℝ) := by
        have := (abs_le.mp hdiv_le).2
        rw [hB_cast]; nlinarith
      refine ⟨?_, ?_⟩
      · exact Int.le_floor.mpr (by
          have : (-(B_int : ℝ)) ≤ (x - x₀) i / h := by
            have := (abs_le.mp hdiv_le).1; rw [hB_cast]; nlinarith
          simpa using this)
      · exact Int.floor_le_iff.mpr (by
          have : (x - x₀) i / h < (B_int : ℝ) + 1 := by linarith
          simpa using this)
    refine mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_mem_I, hg_center⟩, ?_⟩
    rw [Metric.mem_ball]; linarith
  have hcard_le : (S_grid.card : ℝ≥0∞) ≤ ENNReal.ofReal N_grid := by
    have h1 : S_grid.card ≤ I_grid.card := Finset.card_filter_le _ _
    have h2 : I_grid.card = (2 * (256 * N ^ 2) + 1) ^ N := by
      rw [Fintype.card_piFinset]
      have hIcc : (Finset.Icc (-B_int) B_int).card = 2 * (256 * N ^ 2) + 1 := by
        rw [Int.card_Icc]
        have hsub : B_int + 1 - -B_int = ((2 * (256 * N ^ 2) + 1 : ℕ) : ℤ) := by
          dsimp only [B_int]; push_cast; ring
        rw [hsub, Int.toNat_natCast]
      simp [hIcc]
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (S_grid.card : ℝ) ≤ (I_grid.card : ℝ) := by exact_mod_cast h1
      _ = N_grid := by rw [h2]; dsimp only [N_grid]; push_cast; rfl
  have hvol_small : ∀ g : Fin N → ℤ,
      volume (Metric.ball (gridPt g) (2 * ρ)) ≤ volume (Metric.ball x₀ (2 * r)) := fun g ↦ by
    rw [volume_ball_eq_ofReal_pow (gridPt g) (by positivity),
      volume_ball_eq_ofReal_pow x₀ (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ N)) le_rfl
    linarith
  have hball_int : ∀ g ∈ S_grid,
      ∫⁻ x in Metric.ball (gridPt g) (2 * ρ),
        ENNReal.ofReal (u x + ε) ^ lam ∂volume ≤
        volume (Metric.ball x₀ (2 * r)) *
          (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
            ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam := fun g hg ↦ by
    have hg_dist : dist (gridPt g) x₀ < 2 * r + ρ := (Finset.mem_filter.mp hg).2
    have hsafe_cb := hball_safe (gridPt g) (by linarith)
    have hsafe_b : Metric.ball (gridPt g) (16 * √(N : ℝ) * ρ) ⊆ Metric.ball x₀ (4 * r) :=
      fun w hw ↦ by
        rw [Metric.mem_ball] at hw ⊢
        calc dist w x₀ ≤ dist w (gridPt g) + dist (gridPt g) x₀ := dist_triangle _ _ _
          _ < 16 * √(N : ℝ) * ρ + (2 * r + ρ) := add_lt_add hw hg_dist
          _ ≤ r / 2 + 2 * r + r / 32 := by linarith
          _ < 4 * r := by linarith
    have hwh := hWH hAc hAp hsol hρ hε (hsafe_cb.trans hcb4Ω)
      (ae_mono (Measure.restrict_mono hsafe_b le_rfl) hu_4r)
    have hch := hchain (gridPt g) hg_dist
    have hcomb : (⨍⁻ x in Metric.ball (gridPt g) (2 * ρ),
        ENNReal.ofReal (u x + ε) ^ lam ∂volume) ^ (1 / lam) ≤
        ENNReal.ofReal (C_WH * C_step ^ M_ch) * ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε) := by
      calc _ ≤ ENNReal.ofReal C_WH *
                (ENNReal.ofReal (C_step ^ M_ch) * ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) :=
              hwh.trans (mul_le_mul' le_rfl hch)
        _ = ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hC_WH.le]
    have havg := ENNReal.rpow_le_rpow hcomb hlam0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hlam0.ne', ENNReal.rpow_one, setLAverage_eq,
      ENNReal.div_le_iff (measure_ball_pos volume (gridPt g) (by positivity)).ne'
        measure_ball_lt_top.ne] at havg
    calc ∫⁻ x in Metric.ball (gridPt g) (2 * ρ),
            ENNReal.ofReal (u x + ε) ^ lam ∂volume
        ≤ (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
            ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam *
            volume (Metric.ball (gridPt g) (2 * ρ)) := havg
      _ ≤ (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
            ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam *
            volume (Metric.ball x₀ (2 * r)) := mul_le_mul' le_rfl (hvol_small g)
      _ = volume (Metric.ball x₀ (2 * r)) *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam := mul_comm _ _
  have hsum_le : ∫⁻ x in Metric.ball x₀ (2 * r),
      ENNReal.ofReal (u x + ε) ^ lam ∂volume ≤
      (ENNReal.ofReal N_grid *
        (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
          ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam) *
        volume (Metric.ball x₀ (2 * r)) := by
    calc ∫⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x + ε) ^ lam ∂volume
        ≤ ∫⁻ x in ⋃ g ∈ S_grid, Metric.ball (gridPt g) (2 * ρ),
            ENNReal.ofReal (u x + ε) ^ lam ∂volume := lintegral_mono_set hcover
      _ ≤ ∑ g ∈ S_grid, ∫⁻ x in Metric.ball (gridPt g) (2 * ρ),
            ENNReal.ofReal (u x + ε) ^ lam ∂volume := by
          refine Finset.induction_on S_grid (by simp) fun g s hgs ih ↦ ?_
          rw [Finset.set_biUnion_insert, Finset.sum_insert hgs]
          exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
      _ ≤ ∑ _ ∈ S_grid, volume (Metric.ball x₀ (2 * r)) *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam :=
          Finset.sum_le_sum hball_int
      _ = (S_grid.card : ℝ≥0∞) * (volume (Metric.ball x₀ (2 * r)) *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal N_grid * (volume (Metric.ball x₀ (2 * r)) *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam) :=
          mul_le_mul' hcard_le le_rfl
      _ = (ENNReal.ofReal N_grid *
            (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
              ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam) *
            volume (Metric.ball x₀ (2 * r)) := by ring
  have havg_big : ⨍⁻ x in Metric.ball x₀ (2 * r),
      ENNReal.ofReal (u x + ε) ^ lam ∂volume ≤
      ENNReal.ofReal N_grid *
        (ENNReal.ofReal (C_WH * C_step ^ M_ch) *
          ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε)) ^ lam := by
    rw [setLAverage_eq, ENNReal.div_le_iff (measure_ball_pos volume x₀ (by positivity)).ne'
      measure_ball_lt_top.ne]
    exact hsum_le
  have hrp := ENNReal.rpow_le_rpow havg_big (one_div_nonneg.mpr hlam0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hlam0.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hlam0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_pos hN_grid, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hrp
  have hu_r_bdd : ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x₀ r), m ≤ u y :=
    ⟨0, ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl) hu_4r⟩
  obtain ⟨T₀, hT₀_cov⟩ := (isCompact_closedBall x₀ r).elim_finite_subcover
    (fun y : EuclideanSpace ℝ (Fin N) ↦ Metric.ball y ρ)
    (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self hρ⟩)
  let T : Finset (EuclideanSpace ℝ (Fin N)) := T₀.filter fun y ↦ dist y x₀ < r + ρ
  have hT_dist : ∀ y ∈ T, dist y x₀ < r + ρ := fun y hy ↦ (Finset.mem_filter.mp hy).2
  have hT_cov : Metric.ball x₀ r ⊆ ⋃ y ∈ T, Metric.ball y ρ := fun x hx ↦ by
    obtain ⟨y, hyT₀, hxy⟩ := Set.mem_iUnion₂.mp (hT₀_cov (Metric.ball_subset_closedBall hx))
    have hy_dist : dist y x₀ < r + ρ := by
      rw [Metric.mem_ball] at hx hxy
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ = dist x y + dist x x₀ := by rw [dist_comm y x]
        _ < ρ + r := add_lt_add hxy hx
        _ = r + ρ := add_comm _ _
    exact Set.mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨hyT₀, hy_dist⟩, hxy⟩
  have hT_ne : T.Nonempty := by
    obtain ⟨y, hyT, _⟩ := Set.mem_iUnion₂.mp (hT_cov (Metric.mem_ball_self hr))
    exact ⟨y, hyT⟩
  set m_inf : ℝ := T.inf' hT_ne fun y ↦ ballEssInfReal u y ρ
  have hm_le_r : m_inf ≤ ballEssInfReal u x₀ r := by
    refine (le_ballEssInfReal_iff hr hu_r_bdd).mpr ?_
    have hall : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ r),
        ∀ y ∈ T, x ∈ Metric.ball y ρ → ballEssInfReal u y ρ ≤ u x := by
      refine (ae_ball_iff T.countable_toSet).mpr fun y hyT ↦ ?_
      have hy_d := hT_dist y hyT
      have hy_bdd : ∃ m : ℝ, ∀ᵐ z ∂volume.restrict (Metric.ball y ρ), m ≤ u z :=
        ⟨0, ae_mono (Measure.restrict_mono (fun z hz ↦ by
          rw [Metric.mem_ball] at hz ⊢
          calc dist z x₀ ≤ dist z y + dist y x₀ := dist_triangle z y x₀
            _ < ρ + (r + ρ) := add_lt_add hz hy_d
            _ < 4 * r := by linarith) le_rfl) hu_4r⟩
      have hae_y := ballEssInfReal_ae_le hy_bdd
      rw [ae_restrict_iff' measurableSet_ball] at hae_y ⊢
      exact hae_y.mono fun x hx _ hxy ↦ hx hxy
    filter_upwards [hall, ae_restrict_mem measurableSet_ball] with x hx hx_ball
    obtain ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.mp (hT_cov hx_ball)
    exact (Finset.inf'_le (fun z ↦ ballEssInfReal u z ρ) hyT).trans (hx y hyT hxy)
  obtain ⟨w₀, hw₀T, hw₀_eq⟩ := Finset.exists_mem_eq_inf' hT_ne (fun y ↦ ballEssInfReal u y ρ)
  have hw₀_dist : dist w₀ x₀ < r + ρ := hT_dist w₀ hw₀T
  have hrev := hchain_any w₀ x₀ hw₀_dist (by simpa using (by linarith : 0 < 2 * r + ρ))
  have hrev' : ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε) ≤
      ENNReal.ofReal (C_step ^ M_ch) * ENNReal.ofReal (ballEssInfReal u x₀ r + ε) := by
    have hm_le_r' : ballEssInfReal u w₀ ρ ≤ ballEssInfReal u x₀ r := hw₀_eq ▸ hm_le_r
    exact hrev.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by gcongr)))
  calc (⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x + ε) ^ lam ∂volume) ^ (1 / lam)
      ≤ ENNReal.ofReal (N_grid ^ (1 / lam) * (C_WH * C_step ^ M_ch)) *
          ENNReal.ofReal (ballEssInfReal u x₀ ρ + ε) := hrp
    _ ≤ ENNReal.ofReal (N_grid ^ (1 / lam) * (C_WH * C_step ^ M_ch)) *
          (ENNReal.ofReal (C_step ^ M_ch) * ENNReal.ofReal (ballEssInfReal u x₀ r + ε)) :=
        mul_le_mul' le_rfl hrev'
    _ = ENNReal.ofReal C_MWH * ENNReal.ofReal (ballEssInfReal u x₀ r + ε) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp only [C_MWH]
        rw [two_mul, pow_add]
        ring

/-- **Serrin–Trudinger weak Harnack inequality (nonnegative case)**: for `N ≥ 1`, `1 < p < N`,
a Carathéodory `p`-structure operator `A`, and `0 < lam < N(p - 1)/(N - p)`, there exists
`C_WH(N, p, C₁, C₂, lam) > 0` such that every weak supersolution `-div A(x, u, ∇u) ≥ 0` on `Ω`
satisfying `0 ≤ u` a.e. on `Metric.ball x₀ (4 * r)` (`Metric.closedBall x₀ (4 * r) ⊆ Ω`, `r > 0`)
obeys `(⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam) ^ (1 / lam) ≤
C_WH * ballEssInfReal u x₀ r`. -/
theorem exists_weakHarnack_const_nonneg [NeZero N] {p C₁ C₂ lam : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hlam0 : 0 < lam) (hlam_hi : lam < (N : ℝ) * (p - 1) / ((N : ℝ) - p)) :
    ∃ C_WH : ℝ, 0 < C_WH ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakQuasilinearSupersol p Ω A 0 u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ},
            0 < r →
            Metric.closedBall x₀ (4 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ (4 * r)), 0 ≤ u x) →
            (⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam ∂volume) ^ (1 / lam) ≤
              ENNReal.ofReal C_WH * ENNReal.ofReal (ballEssInfReal u x₀ r) := by
  obtain ⟨C_WH, hC_WH, hWH⟩ :=
    qe_exists_macro_weakHarnack_eps (N := N) hp1 hpN hC1 hC2 hlam0 hlam_hi
  refine ⟨C_WH, hC_WH, fun hAc hAp u hsol x₀ r hr hcb4Ω hu_4r ↦ ?_⟩
  have heps_j : ∀ j : ℕ,
      (⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam ∂volume) ^ (1 / lam) ≤
        ENNReal.ofReal C_WH * ENNReal.ofReal (ballEssInfReal u x₀ r + ((j : ℝ) + 1)⁻¹) := fun j ↦ by
    have hε : 0 < ((j : ℝ) + 1)⁻¹ := by positivity
    have hmono : (⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam ∂volume) ^ (1 / lam) ≤
        (⨍⁻ x in Metric.ball x₀ (2 * r),
          ENNReal.ofReal (u x + ((j : ℝ) + 1)⁻¹) ^ lam ∂volume) ^ (1 / lam) := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [setLAverage_eq, setLAverage_eq]
      refine ENNReal.div_le_div_right (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal (by linarith)) hlam0.le) _
    exact hmono.trans (hWH hAc hAp hsol hr hε hcb4Ω hu_4r)
  have htend : Tendsto (fun j : ℕ ↦
      ENNReal.ofReal C_WH * ENNReal.ofReal (ballEssInfReal u x₀ r + ((j : ℝ) + 1)⁻¹)) atTop
      (𝓝 (ENNReal.ofReal C_WH * ENNReal.ofReal (ballEssInfReal u x₀ r))) := by
    have h1 : Tendsto (fun j : ℕ ↦ ballEssInfReal u x₀ r + ((j : ℝ) + 1)⁻¹) atTop
        (𝓝 (ballEssInfReal u x₀ r)) := by
      have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [add_zero] using tendsto_const_nhds.add hinv
    have h2 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (ballEssInfReal u x₀ r + ((j : ℝ) + 1)⁻¹)) atTop
        (𝓝 (ENNReal.ofReal (ballEssInfReal u x₀ r))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp h1
    exact ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto htend (Eventually.of_forall heps_j)

/-- **Serrin–Trudinger weak Harnack inequality**: for `N ≥ 1`, `1 < p < N`, a Carathéodory
`p`-structure operator `A`, and `0 < lam < N(p - 1)/(N - p)`, there exists
`C_WH(N, p, C₁, C₂, lam) > 0` such that every weak supersolution `-div A(x, u, ∇u) ≥ 0` on `Ω`
satisfying `a ≤ u` a.e. on `Metric.ball x₀ (4 * r)` (`Metric.closedBall x₀ (4 * r) ⊆ Ω`,
`r > 0`, `a ≥ 0`) obeys
`(⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x - a) ^ lam) ^ (1 / lam) ≤
C_WH * (ballEssInfReal u x₀ r - a)`. -/
theorem exists_weakHarnack_const [NeZero N] {p C₁ C₂ lam : ℝ}
    (hp1 : 1 < p) (hpN : p < (N : ℝ)) (hC1 : 0 < C₁) (hC2 : 0 < C₂)
    (hlam0 : 0 < lam) (hlam_hi : lam < (N : ℝ) * (p - 1) / ((N : ℝ) - p)) :
    ∃ C_WH : ℝ, 0 < C_WH ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))}
        {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        IsCaratheodoryOp A → IsPStructure p C₁ C₂ A →
        ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
          IsWeakQuasilinearSupersol p Ω A 0 u →
          ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r a : ℝ},
            0 < r → 0 ≤ a →
            Metric.closedBall x₀ (4 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball x₀ (4 * r)), a ≤ u x) →
            (⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x - a) ^ lam ∂volume) ^ (1 / lam) ≤
              ENNReal.ofReal C_WH * ENNReal.ofReal (ballEssInfReal u x₀ r - a) := by
  obtain ⟨C_WH, hC_WH, hWH⟩ :=
    exists_weakHarnack_const_nonneg (N := N) hp1 hpN hC1 hC2 hlam0 hlam_hi
  refine ⟨C_WH, hC_WH, fun {Ω A} hAc hAp {u} hsol {x₀ r a} hr _ha hcb4Ω ha_4r ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x - a
  let A_shift :
      EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x s ξ ↦ A x (s + a) ξ
  have hAc_s : IsCaratheodoryOp A_shift :=
    ⟨fun s ξ ↦ hAc.1 (s + a) ξ, (hAc.2).mono fun x hx ↦
      hx.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)⟩
  have hAp_s : IsPStructure p C₁ C₂ A_shift :=
    ⟨hAp.1, hAp.2.1, hAp.2.2.1, hAp.2.2.2.mono fun x hx s ξ ↦ hx (s + a) ξ⟩
  rcases hsol with ⟨gu, hgu, _, hineq⟩
  have hgv : HasWeakGradLoc p Ω v gu := hgu.sub_const hp1.le a
  have hsol_v : IsWeakQuasilinearSupersol p Ω A_shift 0 v := by
    refine ⟨gu, hgv, locallyIntegrableOn_const 0, fun φ hφ ↦ ?_⟩
    simpa [A_shift, v, sub_add_cancel] using hineq φ hφ
  have hnonneg_v : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (4 * r)), 0 ≤ v x :=
    ha_4r.mono fun x hx ↦ sub_nonneg.mpr hx
  have hsub_4r : Metric.ball x₀ r ⊆ Metric.ball x₀ (4 * r) := Metric.ball_subset_ball (by linarith)
  have hbdd_r : ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x₀ r), m ≤ u y :=
    ⟨a, ae_mono (Measure.restrict_mono hsub_4r le_rfl) ha_4r⟩
  have hres := hWH hAc_s hAp_s hsol_v hr hcb4Ω hnonneg_v
  rwa [ballEssInfReal_sub_const hr hbdd_r a] at hres

end MacroWeakHarnack

/-! ### 3. Weak Divergence Supersolutions, Global Positivity, and Sublevel Source Bounds -/

section WeakDivHelpers

private lemma essInfOn_mono_ae {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : volume S ≠ 0) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : 0 ≤ᵐ[volume.restrict S] u) (hv : 0 ≤ᵐ[volume.restrict S] v)
    (huv : u ≤ᵐ[volume.restrict S] v) :
    essInfOn S u ≤ essInfOn S v := by
  refine (le_essInfOn_iff hS hv).2 ?_
  filter_upwards [(le_essInfOn_iff hS hu).1 le_rfl, huv] with x h1 h2
  exact h1.trans h2

private lemma tendsto_essInfOn_ball_zero_of_univ_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_nn : 0 ≤ᵐ[volume] u) (hinf : essInfOn Set.univ u = 0) :
    Tendsto (fun r : ℝ ↦ essInfOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) u)
      atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hpos_sub : 0 < volume {x | u x < η} := (essInfOn_univ_eq_zero_iff hu_nn).1 hinf η hη
  have h_union : {x | u x < η} =
      ⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) ∩ {x | u x < η} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball,
      dist_zero_right]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, lt_of_lt_of_le hm (by linarith), hx⟩
  have h_ex : ∃ m : ℕ,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) ∩ {x | u x < η}) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [h_union] at hpos_sub
    exact hpos_sub.ne' (measure_iUnion_null hall)
  obtain ⟨m, hm_pos⟩ := h_ex
  filter_upwards [eventually_ge_atTop ((m : ℝ) + 1)] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hB_pos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
    (measure_ball_pos volume 0 hr_pos).ne'
  have hBr_nn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)] u :=
    ae_restrict_of_ae hu_nn
  have hlt : essInfOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) u < η := by
    by_contra hge
    push Not at hge
    have hae := (le_essInfOn_iff hB_pos hBr_nn).1 hge
    rw [ae_iff, Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet] at hae
    have h_sub_eq : {x | ¬ η ≤ u x} ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | u x < η} := by
      ext x
      simp [and_comm]
    rw [h_sub_eq] at hae
    have h_mono :
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) ∩ {x | u x < η}) ≤
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | u x < η}) :=
      measure_mono (inter_subset_inter_left _ (Metric.ball_subset_ball hr))
    exact hm_pos (nonpos_iff_eq_zero.1 (hae ▸ h_mono))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (essInfOn_nonneg _ _)]
  exact hlt

private lemma nullMeasurableSet_ball_sdiff_lt {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : AEStronglyMeasurable u volume) (r ε : ℝ) :
    NullMeasurableSet
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ {x | u x < ε}) volume := by
  let u₀ := hu_sm.mk u
  have hm₀ : NullMeasurableSet
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ {x | u₀ x < ε}) volume :=
    (measurableSet_ball.diff
      (measurableSet_lt hu_sm.stronglyMeasurable_mk.measurable measurable_const)).nullMeasurableSet
  refine hm₀.congr ?_
  rw [eventuallyEqSet_iff]
  filter_upwards [hu_sm.ae_eq_mk] with x hx
  simp [u₀, hx]

private lemma setIntegral_ball_inter_lt_eq_ite {n : ℕ}
    {u a : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : AEStronglyMeasurable u volume)
    {r : ℝ} (ε : ℝ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | u x < ε}, a x ∂volume) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (if u x < ε then a x else 0) ∂volume := by
  classical
  let u₀ := hu_sm.mk u
  have hu₀_meas : Measurable u₀ := hu_sm.stronglyMeasurable_mk.measurable
  have hu_ae : u =ᵐ[volume] u₀ := hu_sm.ae_eq_mk
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | u₀ x < ε}
  have hS₀_meas : MeasurableSet S₀ :=
    measurableSet_ball.inter (measurableSet_lt hu₀_meas measurable_const)
  have h_ae_set :
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | u x < ε} :
          Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] S₀ := by
    rw [eventuallyEqSet_iff]
    filter_upwards [hu_ae] with x hx
    simp [S₀, u₀, hx]
  rw [setIntegral_congr_set h_ae_set, ← integral_indicator hS₀_meas,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (hu_ae.mono fun x hx ↦ ?_)
  by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  · by_cases hlt : u x < ε
    · have hlt₀ : u₀ x < ε := by simpa [hx] using hlt
      simp [S₀, hxB, hlt, hlt₀]
    · have hlt₀ : ¬ u₀ x < ε := by simpa [hx] using hlt
      simp [S₀, hxB, hlt, hlt₀]
  · simp [S₀, hxB]

end WeakDivHelpers

section WeakHarnackMain

/-- **Weak Harnack inequality for nonnegative weak divergence supersolutions** (`1 < p < n`):
for every subcritical exponent `λ ∈ (0, n (p - 1) / (n - p))`, there exist constants
`k_rad > 0` and `C_WH > 0` depending only on `(n, p, C₁, C₂, λ)` such that every nonnegative
weak divergence supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `Ω` with
`closedBall x₀ (k_rad * r) ⊆ Ω` (`r > 0`) satisfies `u^λ ∈ L¹(B(x₀, 2 r))` and
`(⨍_{B(x₀, 2 r)} u^λ)^(1 / λ) ≤ C_WH * essInf_{B(x₀, r)} u`. -/
theorem weakHarnack_supersol {n : ℕ} {p C₁ C₂ lam : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlam0 : 0 < lam) (hlam : lam < (n : ℝ) * (p - 1) / ((n : ℝ) - p)) :
    ∃ k_rad C_WH : ℝ, 0 < k_rad ∧ 0 < C_WH ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ},
        IsWeakDivSupersol p C₁ C₂ A Ω u gradU a →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u →
        0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a →
        0 < r → Metric.closedBall x₀ (k_rad * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        IntegrableOn (fun x ↦ u x ^ lam) (Metric.ball x₀ (2 * r)) volume ∧
          (⨍ x in Metric.ball x₀ (2 * r), u x ^ lam ∂volume) ^ (1 / lam) ≤
            C_WH * essInfOn (Metric.ball x₀ r) u := by
  have hn_pos : 0 < n := Nat.cast_pos.1 (zero_lt_one.trans (hp1.trans hpn))
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨C_WH, hC_WH, hWH⟩ :=
    exists_weakHarnack_const_nonneg (N := n) hp1 hpn hC₁ hC₂ hlam0 hlam
  refine ⟨4, C_WH, by norm_num, hC_WH, ?_⟩
  intro A Ω u gradU a x₀ r hu hu_nn ha_nn hr hBΩ
  let A' : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x _ ξ ↦ A x ξ
  have hAc : IsCaratheodoryOp A' :=
    ⟨fun _ ξ ↦ hu.elliptic.meas_left ξ,
      hu.elliptic.cont_right.mono fun _ hx ↦ hx.comp continuous_snd⟩
  have hAp : IsPStructure p C₁ C₂ A' :=
    ⟨hC₁, hC₂, hp1, by
      filter_upwards [hu.elliptic.elliptic, hu.elliptic.growth] with x he hg _ ξ
      exact ⟨he ξ, hg ξ⟩⟩
  have hgrad : HasWeakGradLoc p Ω u gradU := by
    refine ⟨hu.w1pLoc.hasWeakFDeriv, fun V hVc hVO ↦ ?_⟩
    obtain ⟨hVu, hVg⟩ := hu.w1pLoc.memLp_of_isCompact hVc hVO
    have hres : volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))) ≤
        volume.restrict (closure (V : Set (EuclideanSpace ℝ (Fin n)))) :=
      Measure.restrict_mono subset_closure le_rfl
    exact ⟨hVu.mono_measure hres, hVg.mono_measure hres⟩
  have hsol : IsWeakQuasilinearSupersol p Ω A' 0 u := by
    refine ⟨gradU, hgrad, locallyIntegrableOn_const 0, fun φ hφ ↦ ?_⟩
    have ha_int_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * φ x ∂volume :=
      integral_nonneg_of_ae (ha_nn.mono fun x hax ↦ mul_nonneg hax (hφ x))
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    exact ha_int_nn.trans
      (hu.weak_ineq (φ : EuclideanSpace ℝ (Fin n) → ℝ) φ.contDiff φ.hasCompactSupport
        φ.tsupport_subset hφ)
  have hB4_ball_Ω : Metric.ball x₀ (4 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    Metric.ball_subset_closedBall.trans hBΩ
  have hB2_ball_Ω : Metric.ball x₀ (2 * r) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.ball_subset_ball (by linarith : 2 * r ≤ 4 * r)).trans hB4_ball_Ω
  have hB1_ball_Ω : Metric.ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (Metric.ball_subset_ball (by linarith : r ≤ 4 * r)).trans hB4_ball_Ω
  have hu_4r : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ (4 * r))] u :=
    ae_restrict_of_ae_restrict_of_subset hB4_ball_Ω hu_nn
  have hu_2r : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ (2 * r))] u :=
    ae_restrict_of_ae_restrict_of_subset hB2_ball_Ω hu_nn
  have hu_1r : 0 ≤ᵐ[volume.restrict (Metric.ball x₀ r)] u :=
    ae_restrict_of_ae_restrict_of_subset hB1_ball_Ω hu_nn
  have hwh := hWH hAc hAp hsol hr hBΩ hu_4r
  have hB1_pos : volume (Metric.ball x₀ r) ≠ 0 := (measure_ball_pos volume x₀ hr).ne'
  have hB2_pos : volume (Metric.ball x₀ (2 * r)) ≠ 0 :=
    (measure_ball_pos volume x₀ (by positivity)).ne'
  have hB2_top : volume (Metric.ball x₀ (2 * r)) ≠ ⊤ := measure_ball_lt_top.ne
  have hinf_eq : ballEssInfReal u x₀ r = essInfOn (Metric.ball x₀ r) u := by
    refine le_antisymm ?_ ?_
    · exact (le_essInfOn_iff hB1_pos hu_1r).2 (ballEssInfReal_ae_le ⟨0, hu_1r⟩)
    · exact (le_ballEssInfReal_iff hr ⟨0, hu_1r⟩).2 ((le_essInfOn_iff hB1_pos hu_1r).1 le_rfl)
  rw [hinf_eq] at hwh
  have h_ae_enorm : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (2 * r)),
      ‖u x ^ lam‖ₑ = ENNReal.ofReal (u x) ^ lam := by
    filter_upwards [hu_2r] with x hux
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hux _),
      ENNReal.ofReal_rpow_of_nonneg hux hlam0.le]
  have h_avg_lt_top :
      ⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam ∂volume < ⊤ := by
    have hpow := ENNReal.rpow_le_rpow hwh hlam0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hlam0.ne', ENNReal.rpow_one] at hpow
    exact hpow.trans_lt (ENNReal.rpow_lt_top_of_nonneg hlam0.le
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have h_fin : HasFiniteIntegral (fun x ↦ u x ^ lam)
      (volume.restrict (Metric.ball x₀ (2 * r))) := by
    rw [HasFiniteIntegral, lintegral_congr_ae h_ae_enorm]
    have h_eq : ∫⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam ∂volume =
        (⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam ∂volume) *
          volume (Metric.ball x₀ (2 * r)) := by
      rw [setLAverage_eq, ENNReal.div_mul_cancel hB2_pos hB2_top]
    rw [h_eq]
    exact ENNReal.mul_lt_top h_avg_lt_top hB2_top.lt_top
  have h_sm : AEStronglyMeasurable (fun x ↦ u x ^ lam)
      (volume.restrict (Metric.ball x₀ (2 * r))) := by
    have hu_B2_sm := hu.w1pLoc.aestronglyMeasurable_val.mono_measure
      (Measure.restrict_mono hB2_ball_Ω le_rfl)
    have h0 : AEStronglyMeasurable (fun x ↦ (max (u x) 0) ^ lam)
        (volume.restrict (Metric.ball x₀ (2 * r))) :=
      ((Real.continuous_rpow_const hlam0.le).comp
        (continuous_id.max continuous_const)).comp_aestronglyMeasurable hu_B2_sm
    refine h0.congr (hu_2r.mono fun x hux ↦ ?_)
    have hux0 : 0 ≤ u x := hux
    dsimp only
    rw [max_eq_left hux0]
  have hint : IntegrableOn (fun x ↦ u x ^ lam) (Metric.ball x₀ (2 * r)) volume :=
    ⟨h_sm, h_fin⟩
  refine ⟨hint, ?_⟩
  have h_lint_eq : ∫⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam ∂volume =
      ENNReal.ofReal (∫ x in Metric.ball x₀ (2 * r), u x ^ lam ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (hu_2r.mono fun _ hux ↦ Real.rpow_nonneg hux _)]
    exact lintegral_congr_ae (hu_2r.mono fun _ hux ↦
      ENNReal.ofReal_rpow_of_nonneg hux hlam0.le)
  have h_avg_nn : 0 ≤ ⨍ x in Metric.ball x₀ (2 * r), u x ^ lam ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae (hu_2r.mono fun _ hux ↦ Real.rpow_nonneg hux _))
  have h_lavg_eq : ⨍⁻ x in Metric.ball x₀ (2 * r), ENNReal.ofReal (u x) ^ lam ∂volume =
      ENNReal.ofReal (⨍ x in Metric.ball x₀ (2 * r), u x ^ lam ∂volume) := by
    have hB2_rpos : 0 < (volume (Metric.ball x₀ (2 * r))).toReal :=
      ENNReal.toReal_pos hB2_pos hB2_top
    rw [setLAverage_eq, h_lint_eq, ← ENNReal.ofReal_toReal hB2_top,
      ← ENNReal.ofReal_div_of_pos hB2_rpos, setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    rfl
  rw [h_lavg_eq, ENNReal.ofReal_rpow_of_nonneg h_avg_nn (by positivity),
    ← ENNReal.ofReal_mul hC_WH.le] at hwh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_WH.le (essInfOn_nonneg _ _))).1 hwh

/-- **Global almost-everywhere positivity dichotomy** (`1 < p < n`): a nonnegative weak
divergence supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on all of `ℝⁿ` that is not
almost everywhere zero must be strictly positive almost everywhere on `ℝⁿ`. -/
theorem ae_pos_of_isWeakDivSupersol_ne_zero {n : ℕ} {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsWeakDivSupersol p C₁ C₂ A ⊤ u gradU a)
    (hu_nn : 0 ≤ᵐ[volume] u) (ha_nn : 0 ≤ᵐ[volume] a)
    (hne : ¬ (u =ᵐ[volume] 0)) :
    ∀ᵐ x ∂volume, 0 < u x := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hnp_pos : 0 < (n : ℝ) - p := sub_pos.2 hpn
  have hn_pos : 0 < (n : ℝ) := hp_pos.trans hpn
  set lam : ℝ := ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) / 2
  have hlam0 : 0 < lam := by
    dsimp only [lam]
    have _hnum : 0 < (n : ℝ) * (p - 1) := mul_pos hn_pos (sub_pos.2 hp1)
    positivity
  have hlam : lam < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    dsimp only [lam]
    exact half_lt_self (div_pos (mul_pos hn_pos (sub_pos.2 hp1)) hnp_pos)
  obtain ⟨_, _, _, _, hWH⟩ := weakHarnack_supersol hp1 hpn hC₁ hC₂ hlam0 hlam
  have hu_top : 0 ≤ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] u := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu_nn
  have ha_top : 0 ≤ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] a := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using ha_nn
  by_contra hnot
  have hzero_pos : volume {x | u x = 0} ≠ 0 := by
    intro h0
    apply hnot
    have hae_ne : ∀ᵐ x ∂volume, u x ≠ 0 := ae_iff.2 (by simpa only [ne_eq, not_not] using h0)
    filter_upwards [hu_nn, hae_ne] with x hx0 hxne
    exact lt_of_le_of_ne hx0 (Ne.symm hxne)
  have h_union : {x | u x = 0} =
      ⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) ∩ {x | u x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball,
      dist_zero_right]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, lt_of_lt_of_le hm (by linarith), hx⟩
  have h_ex : ∃ m : ℕ,
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) ∩ {x | u x = 0}) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [h_union] at hzero_pos
    exact hzero_pos (measure_iUnion_null hall)
  obtain ⟨m, hm_pos⟩ := h_ex
  set r₀ : ℝ := (m : ℝ) + 1
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hBr₀_pos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀) ≠ 0 :=
    (measure_ball_pos volume 0 hr₀_pos).ne'
  have hBr₀_nn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀)] u :=
    ae_restrict_of_ae hu_nn
  have h_inf_r₀ : essInfOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀) u = 0 := by
    refine le_antisymm ?_ (essInfOn_nonneg _ _)
    by_contra hgt
    push Not at hgt
    have hae := (le_essInfOn_iff hBr₀_pos hBr₀_nn).1 le_rfl
    rw [ae_iff, Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet] at hae
    have h_sub :
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀ ∩ {x | u x = 0} ⊆
          {x | ¬ essInfOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀) u ≤ u x} ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      intro x ⟨hxB, hx0⟩
      refine ⟨?_, hxB⟩
      have hux0 : u x = 0 := hx0
      simp only [Set.mem_ofPred_eq, not_le]
      linarith
    exact hm_pos (measure_mono_null h_sub hae)
  have h_ball_zero : ∀ k : ℕ,
      u =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + r₀)))] 0 := by
    intro k
    set R : ℝ := (k : ℝ) + r₀
    have hR_ge : r₀ ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hR_pos : 0 < R := hr₀_pos.trans_le hR_ge
    have h_inf_R : essInfOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) u = 0 :=
      le_antisymm ((essInfOn_anti (Metric.ball_subset_ball hR_ge) hBr₀_pos u).trans_eq h_inf_r₀)
        (essInfOn_nonneg _ _)
    obtain ⟨hint_R, hwh_R⟩ := hWH hu hu_top ha_top hR_pos (by simp)
    rw [h_inf_R, mul_zero] at hwh_R
    have hB2R_nn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R))] u :=
      ae_restrict_of_ae hu_nn
    have hB2R_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
    have h_avg_le0 :
        (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), u x ^ lam ∂volume) ≤ 0 := by
      by_contra havg_pos
      push Not at havg_pos
      linarith [Real.rpow_pos_of_pos havg_pos (1 / lam)]
    have h_int_eq0 :
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), u x ^ lam ∂volume = 0 := by
      have h_int_nn :
          0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), u x ^ lam ∂volume :=
        integral_nonneg_of_ae (hB2R_nn.mono fun _ hux ↦ Real.rpow_nonneg hux _)
      rw [setAverage_eq, smul_eq_mul] at h_avg_le0
      have h_nonpos :
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R), u x ^ lam ∂volume ≤ 0 :=
        nonpos_of_mul_nonpos_right h_avg_le0 (inv_pos.2 hB2R_pos)
      exact le_antisymm h_nonpos h_int_nn
    have hae_pow0 :
        ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)),
          u x ^ lam = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (hB2R_nn.mono fun _ hux ↦ Real.rpow_nonneg hux _) hint_R).1 h_int_eq0
    filter_upwards [hae_pow0, hB2R_nn] with x hx_pow hux
    exact (Real.rpow_eq_zero hux hlam0.ne').1 hx_pow
  apply hne
  have h_ne_union : {x : EuclideanSpace ℝ (Fin n) | u x ≠ 0} =
      ⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + r₀)) ∩
        {x | u x ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball,
      dist_zero_right]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, by nlinarith, hx⟩
  rw [Filter.EventuallyEq, ae_iff]
  have h_neg_eq : {x : EuclideanSpace ℝ (Fin n) | ¬ u x = (0 : EuclideanSpace ℝ (Fin n) → ℝ) x} =
      {x | u x ≠ 0} := rfl
  rw [h_neg_eq, h_ne_union]
  refine measure_iUnion_null fun k ↦ ?_
  have hbk := ae_iff.1 (h_ball_zero k)
  rw [Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet] at hbk
  have h_inter_eq :
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + r₀)) ∩ {x | u x ≠ 0} =
        {x | ¬ u x = (0 : EuclideanSpace ℝ (Fin n) → ℝ) x} ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * ((k : ℝ) + r₀)) := by
    ext x
    simp [ne_eq, and_comm]
  rwa [h_inter_eq]

/-- **Asymptotic sublevel density on large balls** (`1 < p < n`): for a nonnegative weak
divergence supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `ℝⁿ` with `essInfOn Set.univ u = 0`,
for every `ε > 0`, the relative measure of `{x ∈ B(0, r) | u(x) ≥ ε}` inside `B(0, r)` tends
to `0` as `r → ∞`. -/
theorem tendsto_measure_sdiff_sublevel_div_ball_zero {n : ℕ} {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsWeakDivSupersol p C₁ C₂ A ⊤ u gradU a)
    (hu_nn : 0 ≤ᵐ[volume] u) (ha_nn : 0 ≤ᵐ[volume] a)
    (hinf : essInfOn Set.univ u = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ ↦
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \ {x | u x < ε}) /
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
      atTop (nhds 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hnp_pos : 0 < (n : ℝ) - p := sub_pos.2 hpn
  have hn_pos : 0 < (n : ℝ) := hp_pos.trans hpn
  set lam : ℝ := ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) / 2
  have hlam0 : 0 < lam := by
    dsimp only [lam]
    have _hnum : 0 < (n : ℝ) * (p - 1) := mul_pos hn_pos (sub_pos.2 hp1)
    positivity
  have hlam : lam < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    dsimp only [lam]
    exact half_lt_self (div_pos (mul_pos hn_pos (sub_pos.2 hp1)) hnp_pos)
  obtain ⟨_, C_WH, _, hC_WH, hWH⟩ := weakHarnack_supersol hp1 hpn hC₁ hC₂ hlam0 hlam
  have hu_top : 0 ≤ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] u := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu_nn
  have ha_top : 0 ≤ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] a := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using ha_nn
  have hu_sm : AEStronglyMeasurable u volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu.w1pLoc.aestronglyMeasurable_val
  set C_const : ℝ := (2 : ℝ) ^ n * (C_WH / ε) ^ lam
  have h_upper :
      Tendsto (fun r : ℝ ↦ C_const * (essInfOn (Metric.ball 0 r) u) ^ lam) atTop (nhds 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (essInfOn (Metric.ball 0 r) u) ^ lam) atTop (nhds 0) := by
      have hcomp := ((Real.continuous_rpow_const hlam0.le).continuousAt.tendsto).comp
        (tendsto_essInfOn_ball_zero_of_univ_eq_zero hu_nn hinf)
      simpa only [Function.comp_def, Real.zero_rpow hlam0.ne'] using hcomp
    simpa only [mul_zero] using tendsto_const_nhds.mul h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun r ↦ div_nonneg measureReal_nonneg measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  obtain ⟨hint_r, hwh_r⟩ := hWH hu hu_top ha_top hr (by simp)
  set Br := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  set B2r := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)
  set Sr := Br \ {x | u x < ε}
  have hSr_sub : Sr ⊆ B2r := sdiff_subset.trans (Metric.ball_subset_ball (by linarith))
  have hSr_top : volume Sr ≠ ⊤ :=
    ne_of_lt ((measure_mono hSr_sub).trans_lt measure_ball_lt_top)
  have hBr_pos : 0 < volume.real Br :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hB2r_pos : 0 < volume.real B2r :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
  have h_int_lb :
      volume.real Sr * ε ^ lam ≤ ∫ x in B2r, u x ^ lam ∂volume := by
    have h1 : volume.real Sr * ε ^ lam = ∫ _ in Sr, ε ^ lam ∂volume := by
      rw [setIntegral_const, smul_eq_mul]
    have h2 : (∫ _ in Sr, ε ^ lam ∂volume) ≤ ∫ x in Sr, u x ^ lam ∂volume := by
      refine integral_mono_ae (integrableOn_const hSr_top) (hint_r.mono_set hSr_sub) ?_
      filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_ball_sdiff_lt hu_sm r ε)] with x hxS
      have hge : ε ≤ u x := not_lt.1 hxS.2
      exact Real.rpow_le_rpow hε.le hge hlam0.le
    have h3 : (∫ x in Sr, u x ^ lam ∂volume) ≤ ∫ x in B2r, u x ^ lam ∂volume := by
      refine setIntegral_mono_set hint_r ?_ hSr_sub.eventuallySubset
      filter_upwards [ae_restrict_of_ae hu_nn] with x hux
      exact Real.rpow_nonneg hux _
    exact h1.le.trans (h2.trans h3)
  have h_avg_rpow :
      (⨍ x in B2r, u x ^ lam ∂volume) ≤
        (C_WH * essInfOn Br u) ^ lam := by
    have h_avg_nn : 0 ≤ ⨍ x in B2r, u x ^ lam ∂volume := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hB2r_pos.le)
        (integral_nonneg_of_ae ((ae_restrict_of_ae hu_nn).mono fun _ hux ↦ Real.rpow_nonneg hux _))
    have h_pow := Real.rpow_le_rpow (Real.rpow_nonneg h_avg_nn _) hwh_r hlam0.le
    rw [← Real.rpow_mul h_avg_nn, one_div_mul_cancel hlam0.ne', Real.rpow_one] at h_pow
    exact h_pow
  have h_vol_2r : volume.real B2r = (2 : ℝ) ^ n * volume.real Br :=
    volume_real_ball_mul_pos 0 two_pos hr
  have h_int_ub :
      (∫ x in B2r, u x ^ lam ∂volume) ≤
        (2 : ℝ) ^ n * volume.real Br * (C_WH * essInfOn Br u) ^ lam := by
    have h_eq : (∫ x in B2r, u x ^ lam ∂volume) =
        volume.real B2r * ⨍ x in B2r, u x ^ lam ∂volume := by
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hB2r_pos.ne']
    rw [h_eq, h_vol_2r]
    exact mul_le_mul_of_nonneg_left h_avg_rpow (by positivity)
  have h_comb := h_int_lb.trans h_int_ub
  rw [div_le_iff₀ hBr_pos]
  calc volume.real Sr ≤
        ((2 : ℝ) ^ n * volume.real Br * (C_WH * essInfOn Br u) ^ lam) / ε ^ lam :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hε lam)).2 h_comb
    _ = (2 : ℝ) ^ n * ((C_WH * essInfOn Br u) / ε) ^ lam * volume.real Br := by
        rw [Real.div_rpow (mul_nonneg hC_WH.le (essInfOn_nonneg _ _)) hε.le]
        ring
    _ = C_const * (essInfOn Br u) ^ lam * volume.real Br := by
        dsimp only [C_const]
        rw [mul_div_right_comm, Real.mul_rpow (div_nonneg hC_WH.le hε.le) (essInfOn_nonneg _ _)]
        ring

/-- **Truncated sublevel source bound on global balls** (`1 < p < n`): for every nonnegative weak
divergence supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `ℝⁿ`, `r > 0`, and `ε > 0`,
`∫_{B(0, r) ∩ {u < ε}} a ≤ C r^(n - p) (essInf_{B(0, r)} min(u, ε))^(p - 1)`. -/
theorem setIntegral_sublevel_le_essInfOn_minConst {n : ℕ} {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {r ε : ℝ},
        IsWeakDivSupersol p C₁ C₂ A ⊤ u gradU a →
        0 ≤ᵐ[volume] u → 0 ≤ᵐ[volume] a → 0 < r → 0 < ε →
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {x | u x < ε}, a x ∂volume) ≤
          C * r ^ ((n : ℝ) - p) *
            (essInfOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) (fun x ↦ min (u x) ε)) ^
              (p - 1) := by
  have hp_sub1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hnp_pos : 0 < (n : ℝ) - p := sub_pos.2 hpn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := hp1.trans hpn
  have hn_pos : 0 < n := Nat.cast_pos.1 (zero_lt_one.trans hn_gt1)
  have hκ_gt1 : 1 < (n : ℝ) / ((n : ℝ) - p) := (one_lt_div hnp_pos).2 (by linarith)
  have hp1_lt_crit : p - 1 < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    calc p - 1 = 1 * (p - 1) := (one_mul _).symm
      _ < ((n : ℝ) / ((n : ℝ) - p)) * (p - 1) := mul_lt_mul_of_pos_right hκ_gt1 hp_sub1_pos
      _ = (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by ring
  set lam : ℝ := (p - 1 + min p ((n : ℝ) * (p - 1) / ((n : ℝ) - p))) / 2
  have hlam_gt : p - 1 < lam := by
    dsimp only [lam]
    have hmin : p - 1 < min p ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) :=
      lt_min (by linarith) hp1_lt_crit
    linarith
  have hlam_pos : 0 < lam := hp_sub1_pos.trans hlam_gt
  have hlam_lt : lam < (n : ℝ) * (p - 1) / ((n : ℝ) - p) := by
    dsimp only [lam]
    have hmin : min p ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) ≤ (n : ℝ) * (p - 1) / ((n : ℝ) - p) :=
      min_le_right _ _
    have _hmin_gt : p - 1 < min p ((n : ℝ) * (p - 1) / ((n : ℝ) - p)) :=
      lt_min (by linarith) hp1_lt_crit
    linarith
  obtain ⟨C_DM, hC_DM, hDM⟩ := dAmbrosioMitidieri_caccioppoli (n := n) hp1 hC₁ hC₂ hlam_gt
  obtain ⟨_, C_WH, _, hC_WH, hWH⟩ := weakHarnack_supersol hp1 hpn hC₁ hC₂ hlam_pos hlam_lt
  set ω_n : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have h2n_sub1_pos : 0 < (2 : ℝ) ^ n - 1 := by
    have h2n_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hn_pos)
    linarith
  set C_ann : ℝ := ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) ^ ((p - 1) / lam)
  set C : ℝ := ω_n * C_DM * C_ann * C_WH ^ (p - 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro A u gradU a r ε hu hu_nn ha_nn hr hε
  let uε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ min (u x) ε
  let gradUε : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if u x < ε then gradU x else 0
  let aε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if u x < ε then a x else 0
  have huε : IsWeakDivSupersol p C₁ C₂ A ⊤ uε gradUε aε := weakDivSupersol_minConst hu ε
  have huε_nn : 0 ≤ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] uε := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact hu_nn.mono fun _ hux ↦ le_min hux hε.le
  have haε_nn : 0 ≤ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] aε := by
    rw [Opens.coe_top, Measure.restrict_univ]
    refine ha_nn.mono fun x hax ↦ ?_
    dsimp only [aε]
    split_ifs
    · exact hax
    · exact le_rfl
  obtain ⟨hintε, hwhε⟩ := hWH huε huε_nn haε_nn hr (by simp)
  have hdmε := hDM huε huε_nn haε_nn hr (by simp) hintε
  set Br := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  set B2r := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)
  set Ann := B2r \ Br
  have hBr_sub : Br ⊆ B2r := Metric.ball_subset_ball (by linarith)
  have hBr_pos : 0 < volume.real Br :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hB2r_pos : 0 < volume.real B2r :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
  have h_vol_2r : volume.real B2r = (2 : ℝ) ^ n * volume.real Br :=
    volume_real_ball_mul_pos 0 two_pos hr
  have h_vol_ann : volume.real Ann = ((2 : ℝ) ^ n - 1) * volume.real Br := by
    dsimp only [Ann]
    rw [MeasureTheory.measureReal_sdiff (μ := volume) hBr_sub measurableSet_ball
      measure_ball_lt_top.ne, h_vol_2r]
    ring
  have hAnn_pos : 0 < volume.real Ann := by
    rw [h_vol_ann]
    exact mul_pos h2n_sub1_pos hBr_pos
  have h_ann_avg_le :
      (⨍ x in Ann, uε x ^ lam ∂volume) ≤
        ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) * ⨍ x in B2r, uε x ^ lam ∂volume := by
    have h_int_le : (∫ x in Ann, uε x ^ lam ∂volume) ≤ ∫ x in B2r, uε x ^ lam ∂volume := by
      refine setIntegral_mono_set hintε ?_ sdiff_subset.eventuallySubset
      filter_upwards [ae_restrict_of_ae hu_nn] with x hux
      exact Real.rpow_nonneg (le_min hux hε.le) _
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, h_vol_ann, h_vol_2r]
    have h_eq_rhs :
        ((2 : ℝ) ^ n / ((2 : ℝ) ^ n - 1)) *
            (((2 : ℝ) ^ n * volume.real Br)⁻¹ * ∫ x in B2r, uε x ^ lam ∂volume) =
          (((2 : ℝ) ^ n - 1) * volume.real Br)⁻¹ * ∫ x in B2r, uε x ^ lam ∂volume := by
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2n_ne, h2n_sub1_pos.ne', hBr_pos.ne']
    rw [h_eq_rhs]
    exact mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.2 (mul_nonneg h2n_sub1_pos.le hBr_pos.le))
  have h_ann_avg_nn : 0 ≤ ⨍ x in Ann, uε x ^ lam ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hAnn_pos.le)
      (integral_nonneg_of_ae ((ae_restrict_of_ae hu_nn).mono fun _ hux ↦
        Real.rpow_nonneg (le_min hux hε.le) _))
  have h_b2_avg_nn : 0 ≤ ⨍ x in B2r, uε x ^ lam ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hB2r_pos.le)
      (integral_nonneg_of_ae ((ae_restrict_of_ae hu_nn).mono fun _ hux ↦
        Real.rpow_nonneg (le_min hux hε.le) _))
  have h_ann_rpow :
      (⨍ x in Ann, uε x ^ lam ∂volume) ^ ((p - 1) / lam) ≤
        C_ann * (C_WH * essInfOn Br uε) ^ (p - 1) := by
    have h1 := Real.rpow_le_rpow h_ann_avg_nn h_ann_avg_le (div_nonneg hp_sub1_pos.le hlam_pos.le)
    rw [Real.mul_rpow (by positivity) h_b2_avg_nn] at h1
    have h_exp : (p - 1) / lam = (1 / lam) * (p - 1) := by ring
    have h2 : (⨍ x in B2r, uε x ^ lam ∂volume) ^ ((p - 1) / lam) ≤
        (C_WH * essInfOn Br uε) ^ (p - 1) := by
      rw [h_exp, Real.rpow_mul h_b2_avg_nn]
      exact Real.rpow_le_rpow (Real.rpow_nonneg h_b2_avg_nn _) hwhε hp_sub1_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h_vol_r : volume.real Br = r ^ n * ω_n := by
    have hr1 : r = r * 1 := (mul_one r).symm
    dsimp only [Br, ω_n]
    conv_lhs => rw [hr1]
    exact volume_real_ball_mul_pos 0 hr zero_lt_one
  have hu_sm : AEStronglyMeasurable u volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu.w1pLoc.aestronglyMeasurable_val
  rw [setIntegral_ball_inter_lt_eq_ite hu_sm ε]
  have h_int_aε :
      (∫ x in Br, aε x ∂volume) = volume.real Br * ⨍ x in Br, aε x ∂volume := by
    rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hBr_pos.ne']
  change (∫ x in Br, aε x ∂volume) ≤ C * r ^ ((n : ℝ) - p) * (essInfOn Br uε) ^ (p - 1)
  rw [h_int_aε]
  calc volume.real Br * ⨍ x in Br, aε x ∂volume
      ≤ volume.real Br * (C_DM * r ^ (-p) * (⨍ x in Ann, uε x ^ lam ∂volume) ^ ((p - 1) / lam)) :=
        mul_le_mul_of_nonneg_left hdmε hBr_pos.le
    _ ≤ volume.real Br * (C_DM * r ^ (-p) * (C_ann * (C_WH * essInfOn Br uε) ^ (p - 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h_ann_rpow (by positivity)) hBr_pos.le
    _ = (ω_n * C_DM * C_ann * C_WH ^ (p - 1)) * (r ^ n * r ^ (-p)) *
          (essInfOn Br uε) ^ (p - 1) := by
        rw [h_vol_r, Real.mul_rpow hC_WH.le (essInfOn_nonneg _ _)]
        ring
    _ = C * r ^ ((n : ℝ) - p) * (essInfOn Br uε) ^ (p - 1) := by
        rw [← Real.rpow_natCast r n, ← Real.rpow_add hr, ← sub_eq_add_neg]

/-- **Source bound on global balls via essential infimum** (`1 < p < n`): for every nonnegative
weak divergence supersolution `-div A(x, ∇u) ≥ a(x)` (`0 ≤ᵐ a`) on `ℝⁿ` and every `r > 0`,
`∫_{B(0, r)} a ≤ C r^(n - p) (essInf_{B(0, r)} u)^(p - 1)`. -/
theorem setIntegral_le_essInfOn {n : ℕ} {p C₁ C₂ : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {a : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ},
        IsWeakDivSupersol p C₁ C₂ A ⊤ u gradU a →
        0 ≤ᵐ[volume] u → 0 ≤ᵐ[volume] a → 0 < r →
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, a x ∂volume) ≤
          C * r ^ ((n : ℝ) - p) *
            (essInfOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) u) ^ (p - 1) := by
  classical
  obtain ⟨C, hC_pos, h_sub⟩ := setIntegral_sublevel_le_essInfOn_minConst (n := n) hp1 hpn hC₁ hC₂
  refine ⟨C, hC_pos, ?_⟩
  intro A u gradU a r hu hu_nn ha_nn hr
  set Br := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r
  have hBr_pos : volume Br ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hBr_nn : 0 ≤ᵐ[volume.restrict Br] u := ae_restrict_of_ae hu_nn
  have hu_sm : AEStronglyMeasurable u volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu.w1pLoc.aestronglyMeasurable_val
  have ha_int : IntegrableOn a Br volume := by
    exact (hu.source_locInt.integrableOn_compact_subset
      (Set.subset_univ _) (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
  let ε : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have h_seq_le : ∀ k : ℕ,
      (∫ x in Br, (if u x < ε k then a x else 0) ∂volume) ≤
        C * r ^ ((n : ℝ) - p) * (essInfOn Br u) ^ (p - 1) := by
    intro k
    rw [← setIntegral_ball_inter_lt_eq_ite hu_sm (ε k)]
    have h_inf_le : essInfOn Br (fun x ↦ min (u x) (ε k)) ≤ essInfOn Br u :=
      essInfOn_mono_ae hBr_pos
        (hBr_nn.mono fun _ hux ↦ le_min hux (hε_pos k).le)
        hBr_nn
        (ae_of_all _ fun _ ↦ min_le_left _ _)
    have h_rpow_le :
        (essInfOn Br (fun x ↦ min (u x) (ε k))) ^ (p - 1) ≤ (essInfOn Br u) ^ (p - 1) :=
      Real.rpow_le_rpow (essInfOn_nonneg _ _) h_inf_le (sub_pos.2 hp1).le
    exact (h_sub hu hu_nn ha_nn hr (hε_pos k)).trans
      (mul_le_mul_of_nonneg_left h_rpow_le (by positivity))
  have h_sm_seq : ∀ k : ℕ,
      AEStronglyMeasurable (fun x ↦ if u x < ε k then a x else 0) (volume.restrict Br) := by
    intro k
    let u₀ := hu_sm.mk u
    have h_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | u₀ x < ε k} :=
      measurableSet_lt hu_sm.stronglyMeasurable_mk.measurable measurable_const
    refine (ha_int.aestronglyMeasurable.indicator h_meas).congr ?_
    filter_upwards [ae_restrict_of_ae hu_sm.ae_eq_mk] with x hx
    simp [Set.indicator_apply, u₀, hx]
  have h_bound : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict Br,
      ‖if u x < ε k then a x else 0‖ ≤ ‖a x‖ := by
    intro k
    filter_upwards with x
    split_ifs <;> simp
  have h_lim : ∀ᵐ x ∂volume.restrict Br,
      Tendsto (fun k : ℕ ↦ if u x < ε k then a x else 0) atTop (nhds (a x)) := by
    filter_upwards with x
    obtain ⟨K, hK⟩ := exists_nat_gt (u x)
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hlt : u x < ε k := by
      dsimp only [ε]
      have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
      linarith
    simp [hlt]
  have h_tendsto :
      Tendsto (fun k : ℕ ↦ ∫ x in Br, (if u x < ε k then a x else 0) ∂volume) atTop
        (nhds (∫ x in Br, a x ∂volume)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖a x‖) h_sm_seq ha_int.norm h_bound h_lim
  exact le_of_tendsto h_tendsto (Eventually.of_forall h_seq_le)

end WeakHarnackMain

end PaperLib.PDE
