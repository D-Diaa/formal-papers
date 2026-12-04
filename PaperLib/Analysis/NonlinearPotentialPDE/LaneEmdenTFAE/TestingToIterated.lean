/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff

import PaperLib.Analysis.NonlinearPotentialPDE.DyadicMuckenhouptWheeden.QuasiSubadditivity
import PaperLib.Analysis.NonlinearPotentialPDE.LaneEmdenTFAE.HardyDoubling

/-!
# Phuc–Verbitsky Implication (3) → (4): Localized Wolff Testing to Iterated Wolff Bound

This module proves implication `(3) → (4)` of the Phuc–Verbitsky four-way Lane–Emden equivalence
(`SatisfiesWolffTestingCond` implies `SatisfiesIteratedWolffCond`, Lemma 3.1 of Phuc–Verbitsky
2008) in `TauCeti.PDE`:

1. **Self-testing ball Morrey bound**
   (`TauCeti.PDE.exists_ball_morrey_bound_of_wolffTestingCond`): extracts a uniform Morrey bound
   for `t ^ (p / (p - 1)) * h(x, t) ^ (q / (p - 1) - 1)` on `x ∈ Ω`, `t ∈ Ioc 0 (4 * D)` from
   `SatisfiesWolffTestingCond`.
2. **Main implication `(3) → (4)`**
   (`TauCeti.PDE.satisfiesIteratedWolffCond_of_wolffTestingCond`): establishes
   `SatisfiesIteratedWolffCond p q Ω μ` from `SatisfiesWolffTestingCond p q Ω μ` for
   `1 < p ≤ N`, `p - 1 < q`, measurable bounded `Ω`, and `μ Ω < ⊤`.

## Main declarations

* `TauCeti.PDE.exists_ball_morrey_bound_of_wolffTestingCond`
* `TauCeti.PDE.satisfiesIteratedWolffCond_of_wolffTestingCond`
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Self-Testing Ball Morrey Bound and Implication `(3) → (4)` -/

section TestingToIterated

private lemma volume_euclidean_ball_eq {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin N)) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) * r ^ N) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1,
      fun h ↦ by simpa using congrArg (· ⟨0, NeZero.pos N⟩) h⟩
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  rw [Measure.addHaar_ball volume x hr, hd,
    ← ofReal_measureReal (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1)).ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr N), mul_comm]

/-- Uniform self-testing ball Morrey bound derived from `SatisfiesWolffTestingCond`: for
$1 < p \le N$, $q > p - 1$, bounded $\Omega$ with $\mathrm{diam}(\Omega) > 0$ and
$\mu(\Omega) < \infty$, there exists $C_M \ge 0$ such that
$t^{p/(p-1)} h(x, t)^{q/(p-1) - 1} \le C_M$ for all $x \in \Omega$ and
$t \in (0, 4\,\mathrm{diam}(\Omega)]$. -/
theorem exists_ball_morrey_bound_of_wolffTestingCond {N : ℕ} [NeZero N] {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hq : p - 1 < q)
    (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤) (hD : 0 < Metric.diam Ω)
    (htest : SatisfiesWolffTestingCond p q Ω μ) :
    ∃ C_M : ℝ, 0 ≤ C_M ∧ ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) (4 * Metric.diam Ω),
      ENNReal.ofReal (t ^ (p / (p - 1))) *
        ((μ.restrict Ω (Metric.ball x t) *
          ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1))) ^ (q / (p - 1) - 1) ≤
        ENNReal.ofReal C_M := by
  obtain ⟨C_test, hC_test_nn, hC_test⟩ := satisfiesWolffTestingCond_iff.mp htest
  set D : ℝ := Metric.diam Ω
  set μΩ : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict Ω
  set v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) one_pos).ne'
    measure_ball_lt_top.ne
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hθ : 0 < 1 / (p - 1) := div_pos one_pos hp1_pos
  have hq0 : 0 < q := by linarith
  set γ : ℝ := q / (p - 1)
  have hγ : 1 < γ := (one_lt_div hp1_pos).mpr hq
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  set c₁ : ℝ := (1 / 2) * (4 : ℝ) ^ ((p - (N : ℝ)) / (p - 1))
  have hc₁ : 0 < c₁ := by positivity
  set C_small : ℝ := (C_test / (v₁ * c₁ ^ q)) ^ (1 / (p - 1))
  set C_large : ℝ :=
    ((2 ^ p * (1 / 4 : ℝ) ^ ((p - (N : ℝ)) * (γ - 1))) *
      (C_test / (v₁ * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ q))) ^ (1 / (p - 1))
  have hC_small_nn : 0 ≤ C_small := Real.rpow_nonneg (by positivity) _
  have hC_large_nn : 0 ≤ C_large := Real.rpow_nonneg (by positivity) _
  refine ⟨max C_small C_large, le_max_of_le_left hC_small_nn, fun x hx t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have hμt_lt : μΩ (Metric.ball x t) < ⊤ := by
    rw [Measure.restrict_apply measurableSet_ball]
    exact (measure_mono inter_subset_right).trans_lt hμ
  by_cases ht_half : t ≤ D / 2
  · set ν : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict (Metric.ball x t ∩ Ω)
    have hpt_W : ∀ y ∈ Metric.ball x t,
        ENNReal.ofReal c₁ *
          (μΩ (Metric.ball x t) * ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) ≤
          TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) (2 * D) y := fun y hy ↦ by
      have hIoc_sub : Ioc (2 * t) (4 * t) ⊆ Ioc (0 : ℝ) (2 * D) :=
        fun ρ hρ ↦ ⟨(mul_pos two_pos ht0).trans hρ.1, hρ.2.trans (by linarith)⟩
      have hρ_le : ∀ ρ ∈ Ioc (2 * t) (4 * t),
          ENNReal.ofReal (c₁ / (2 * t)) *
            (μΩ (Metric.ball x t) * ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) ≤
            TauCeti.wolffIntegrand ν 1 p (N : ℝ) y ρ := fun ρ hρ ↦ by
        have hball_sub : Metric.ball x t ⊆ Metric.ball y ρ := fun z hz ↦ by
          rw [Metric.mem_ball] at hz hy ⊢
          calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
            _ = dist z x + dist y x := by rw [dist_comm x y]
            _ < t + t := add_lt_add hz hy
            _ = 2 * t := by ring
            _ < ρ := hρ.1
        have hν_eq : ν (Metric.ball y ρ) = μΩ (Metric.ball x t) := by
          dsimp only [ν, μΩ]
          rw [Measure.restrict_apply measurableSet_ball, Measure.restrict_apply measurableSet_ball,
            inter_eq_right.mpr (inter_subset_left.trans hball_sub)]
        have hρ0 : 0 < ρ := (mul_pos two_pos ht0).trans hρ.1
        have hrpow : (4 * t) ^ (p - (N : ℝ)) ≤ ρ ^ (p - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hρ0 hρ.2 (sub_nonpos.mpr hpN)
        have h4t : (4 * t) ^ (p - (N : ℝ)) = 4 ^ (p - (N : ℝ)) * t ^ (p - (N : ℝ)) :=
          Real.mul_rpow (by norm_num) ht0.le
        have hpow_c : ENNReal.ofReal (c₁ / (2 * t)) *
            (μΩ (Metric.ball x t) * ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) =
            (μΩ (Metric.ball x t) * ENNReal.ofReal ((4 * t) ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) /
              ENNReal.ofReal (4 * t) := by
          have hc₁_eq : c₁ / (2 * t) =
              ((4 : ℝ) ^ (p - (N : ℝ))) ^ (1 / (p - 1)) / (4 * t) := by
            dsimp only [c₁]
            rw [← Real.rpow_mul (by norm_num)]
            field_simp [ht0.ne']; ring
          rw [hc₁_eq, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos (by positivity), mul_right_comm,
            ← ENNReal.ofReal_rpow_of_pos (by positivity),
            ← ENNReal.mul_rpow_of_nonneg _ _ hθ.le, mul_left_comm,
            ← ENNReal.ofReal_mul (by positivity), ← h4t, ← div_eq_mul_inv]
        rw [hpow_c, TauCeti.wolffIntegrand_def, one_mul, hν_eq]
        exact ENNReal.div_le_div (ENNReal.rpow_le_rpow
          (mul_le_mul_right (ENNReal.ofReal_le_ofReal hrpow) _) hθ.le)
          (ENNReal.ofReal_le_ofReal hρ.2)
      calc ENNReal.ofReal c₁ *
              (μΩ (Metric.ball x t) * ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
          = ENNReal.ofReal (c₁ / (2 * t)) *
              (μΩ (Metric.ball x t) * ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) *
              ENNReal.ofReal (2 * t) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
              div_mul_cancel₀ _ (by positivity)]
        _ = ∫⁻ _ in Ioc (2 * t) (4 * t),
              ENNReal.ofReal (c₁ / (2 * t)) *
                (μΩ (Metric.ball x t) * ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) := by
            rw [setLIntegral_const, Real.volume_Ioc, show 4 * t - 2 * t = 2 * t by ring]
        _ ≤ ∫⁻ ρ in Ioc (2 * t) (4 * t), TauCeti.wolffIntegrand ν 1 p (N : ℝ) y ρ :=
            setLIntegral_mono' measurableSet_Ioc hρ_le
        _ ≤ TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) (2 * D) y := by
            rw [TauCeti.truncatedWolffPotential_def]
            exact lintegral_mono_set hIoc_sub
    set a : ℝ := (μΩ (Metric.ball x t)).toReal * t ^ (p - (N : ℝ))
    have ha_nn : 0 ≤ a := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht0.le _)
    have ha_eq : ENNReal.ofReal a = μΩ (Metric.ball x t) * ENNReal.ofReal (t ^ (p - (N : ℝ))) := by
      dsimp only [a]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hμt_lt.ne]
    rcases ha_nn.eq_or_lt with ha0 | ha_pos
    · rw [← ha_eq, ← ha0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hθ,
        ENNReal.zero_rpow_of_pos hγ1, mul_zero]
      exact zero_le
    · have htest_t := hC_test x t ht0
      have hlow_int :
          ENNReal.ofReal (v₁ * t ^ N * c₁ ^ q * a ^ γ) ≤
            ∫⁻ y in Metric.ball x t,
              TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) (2 * D) y ^ q := by
        have hpt_q : ∀ y ∈ Metric.ball x t,
            ENNReal.ofReal (c₁ ^ q * a ^ γ) ≤
              TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) (2 * D) y ^ q := fun y hy ↦ by
          have ha_pow : (ENNReal.ofReal a ^ (1 / (p - 1))) ^ q = ENNReal.ofReal (a ^ γ) := by
            rw [← ENNReal.rpow_mul, one_div_mul_eq_div,
              ENNReal.ofReal_rpow_of_pos ha_pos]
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hc₁, ← ha_pow,
            ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ha_eq]
          exact ENNReal.rpow_le_rpow (hpt_W y hy) hq0.le
        calc ENNReal.ofReal (v₁ * t ^ N * c₁ ^ q * a ^ γ)
            = ENNReal.ofReal (c₁ ^ q * a ^ γ) * volume (Metric.ball x t) := by
              rw [volume_euclidean_ball_eq ht0.le x, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
          _ = ∫⁻ _ in Metric.ball x t, ENNReal.ofReal (c₁ ^ q * a ^ γ) := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ y in Metric.ball x t,
                TauCeti.truncatedWolffPotential ν 1 p (N : ℝ) (2 * D) y ^ q :=
              setLIntegral_mono' measurableSet_ball hpt_q
      have hrhs_eq : ENNReal.ofReal C_test * μ (Metric.ball x t ∩ Ω) =
          ENNReal.ofReal (C_test * (a * t ^ ((N : ℝ) - p))) := by
        have hμt_eq : μ (Metric.ball x t ∩ Ω) = ENNReal.ofReal (a * t ^ ((N : ℝ) - p)) := by
          rw [← Measure.restrict_apply measurableSet_ball, ← ENNReal.ofReal_toReal hμt_lt.ne]
          congr 1; dsimp only [a]
          rw [mul_assoc, ← Real.rpow_add ht0, show p - (N : ℝ) + ((N : ℝ) - p) = 0 by ring,
            Real.rpow_zero, mul_one]
        rw [hμt_eq, ← ENNReal.ofReal_mul hC_test_nn]
      have hineq_R : v₁ * t ^ N * c₁ ^ q * a ^ γ ≤ C_test * (a * t ^ ((N : ℝ) - p)) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
          ((hlow_int.trans htest_t).trans_eq hrhs_eq)
      have hineq_p : t ^ p * a ^ (γ - 1) ≤ C_test / (v₁ * c₁ ^ q) := by
        have htN : t ^ (N : ℝ) = t ^ p * t ^ ((N : ℝ) - p) := by
          rw [← Real.rpow_add ht0]; ring_nf
        have ha_split : a ^ γ = a * a ^ (γ - 1) := by
          conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
          rw [Real.rpow_add ha_pos, Real.rpow_one]
        rw [← Real.rpow_natCast t N, htN, ha_split] at hineq_R
        have hcancel : (v₁ * c₁ ^ q * (t ^ p * a ^ (γ - 1))) * (a * t ^ ((N : ℝ) - p)) ≤
            C_test * (a * t ^ ((N : ℝ) - p)) := by linarith only [hineq_R]
        have hpos_fac : 0 < a * t ^ ((N : ℝ) - p) := mul_pos ha_pos (Real.rpow_pos_of_pos ht0 _)
        have hvc_le := le_of_mul_le_mul_right hcancel hpos_fac
        exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hvc_le])
      have hpow_le := Real.rpow_le_rpow (by positivity) hineq_p hθ.le
      rw [Real.mul_rpow (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg ha_pos.le _),
        ← Real.rpow_mul ht0.le, ← Real.rpow_mul ha_pos.le, mul_one_div, mul_comm (γ - 1),
        Real.rpow_mul ha_pos.le] at hpow_le
      calc ENNReal.ofReal (t ^ (p / (p - 1))) *
              ((μΩ (Metric.ball x t) *
                ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1))) ^ (γ - 1)
          = ENNReal.ofReal (t ^ (p / (p - 1)) * (a ^ (1 / (p - 1))) ^ (γ - 1)) := by
            rw [← ha_eq, ENNReal.ofReal_rpow_of_pos ha_pos,
              ENNReal.ofReal_rpow_of_pos (by positivity),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
        _ ≤ ENNReal.ofReal C_small := ENNReal.ofReal_le_ofReal hpow_le
        _ ≤ ENNReal.ofReal (max C_small C_large) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · have ht_gt : D / 2 < t := not_le.mp ht_half
    set M : ℝ := (μ Ω).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hM_eq : ENNReal.ofReal M = μ Ω := ENNReal.ofReal_toReal hμ.ne
    rcases hM_nn.eq_or_lt with hM0 | hM_pos
    · have hμ_zero : μ Ω = 0 := by rw [← hM_eq, ← hM0, ENNReal.ofReal_zero]
      have hμt_zero : μΩ (Metric.ball x t) = 0 := by
        rw [Measure.restrict_apply measurableSet_ball]
        exact nonpos_iff_eq_zero.mp ((measure_mono inter_subset_right).trans_eq hμ_zero)
      rw [hμt_zero, zero_mul, ENNReal.zero_rpow_of_pos hθ, ENNReal.zero_rpow_of_pos hγ1, mul_zero]
      exact zero_le
    · set ν₀ : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict (Metric.ball x (2 * D) ∩ Ω)
      have hΩ_sub_2D : Ω ⊆ Metric.ball x (2 * D) := fun z hz ↦ by
        rw [Metric.mem_ball]
        exact (Metric.dist_le_diam_of_mem hΩb hz hx).trans_lt (by linarith)
      have hν₀_eq_μ : ν₀ = μΩ := by
        dsimp only [ν₀, μΩ]; rw [inter_eq_right.mpr hΩ_sub_2D]
      have hpt_W : ∀ y ∈ Metric.ball x (D / 2),
          ENNReal.ofReal (1 / 4 : ℝ) *
            (ENNReal.ofReal (M * (2 * D) ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) ≤
            TauCeti.truncatedWolffPotential ν₀ 1 p (N : ℝ) (2 * D) y := fun y hy ↦ by
        have hIoc_sub : Ioc (3 * D / 2) (2 * D) ⊆ Ioc (0 : ℝ) (2 * D) :=
          Ioc_subset_Ioc_left (by positivity)
        have hρ_le : ∀ ρ ∈ Ioc (3 * D / 2) (2 * D),
            (ENNReal.ofReal (M * (2 * D) ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) /
              ENNReal.ofReal (2 * D) ≤
              TauCeti.wolffIntegrand ν₀ 1 p (N : ℝ) y ρ := fun ρ hρ ↦ by
          have hΩ_sub_ρ : Ω ⊆ Metric.ball y ρ := fun z hz ↦ by
            rw [Metric.mem_ball] at hy ⊢
            calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
              _ = dist z x + dist y x := by rw [dist_comm x y]
              _ < D + D / 2 := add_lt_add_of_le_of_lt (Metric.dist_le_diam_of_mem hΩb hz hx) hy
              _ = 3 * D / 2 := by ring
              _ < ρ := hρ.1
          have hν_eq : ν₀ (Metric.ball y ρ) = ENNReal.ofReal M := by
            rw [hν₀_eq_μ, Measure.restrict_apply measurableSet_ball, inter_eq_right.mpr hΩ_sub_ρ,
              hM_eq]
          have hρ0 : 0 < ρ := by linarith [hρ.1]
          have hrpow : (2 * D) ^ (p - (N : ℝ)) ≤ ρ ^ (p - (N : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hρ0 hρ.2 (sub_nonpos.mpr hpN)
          rw [TauCeti.wolffIntegrand_def, one_mul, hν_eq,
            ← ENNReal.ofReal_mul hM_pos.le]
          exact ENNReal.div_le_div (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hrpow hM_pos.le)) hθ.le)
            (ENNReal.ofReal_le_ofReal hρ.2)
        calc ENNReal.ofReal (1 / 4 : ℝ) *
                (ENNReal.ofReal (M * (2 * D) ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
            = ((ENNReal.ofReal (M * (2 * D) ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) /
                ENNReal.ofReal (2 * D)) * ENNReal.ofReal (D / 2) := by
              have h14 : ENNReal.ofReal (1 / 4 : ℝ) =
                  ENNReal.ofReal (D / 2) / ENNReal.ofReal (2 * D) := by
                rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1; field_simp [hD.ne']; ring
              rw [h14]; simp only [div_eq_mul_inv]; ring
          _ = ∫⁻ _ in Ioc (3 * D / 2) (2 * D),
                (ENNReal.ofReal (M * (2 * D) ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) /
                  ENNReal.ofReal (2 * D) := by
              rw [setLIntegral_const, Real.volume_Ioc, show 2 * D - 3 * D / 2 = D / 2 by ring]
          _ ≤ ∫⁻ ρ in Ioc (3 * D / 2) (2 * D), TauCeti.wolffIntegrand ν₀ 1 p (N : ℝ) y ρ :=
              setLIntegral_mono' measurableSet_Ioc hρ_le
          _ ≤ TauCeti.truncatedWolffPotential ν₀ 1 p (N : ℝ) (2 * D) y := by
              rw [TauCeti.truncatedWolffPotential_def]
              exact lintegral_mono_set hIoc_sub
      set b : ℝ := M * (2 * D) ^ (p - (N : ℝ))
      have hb_pos : 0 < b := mul_pos hM_pos (Real.rpow_pos_of_pos (by positivity) _)
      have htest_2D := hC_test x (2 * D) (by positivity)
      have hlow_int :
          ENNReal.ofReal (v₁ * (D / 2) ^ N * (1 / 4 : ℝ) ^ q * b ^ γ) ≤
            ∫⁻ y in Metric.ball x (2 * D),
              TauCeti.truncatedWolffPotential ν₀ 1 p (N : ℝ) (2 * D) y ^ q := by
        have hpt_q : ∀ y ∈ Metric.ball x (D / 2),
            ENNReal.ofReal ((1 / 4 : ℝ) ^ q * b ^ γ) ≤
              TauCeti.truncatedWolffPotential ν₀ 1 p (N : ℝ) (2 * D) y ^ q := fun y hy ↦ by
          have hb_pow : (ENNReal.ofReal b ^ (1 / (p - 1))) ^ q = ENNReal.ofReal (b ^ γ) := by
            rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.ofReal_rpow_of_pos hb_pos]
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos (by positivity),
            ← hb_pow, ← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
          exact ENNReal.rpow_le_rpow (hpt_W y hy) hq0.le
        calc ENNReal.ofReal (v₁ * (D / 2) ^ N * (1 / 4 : ℝ) ^ q * b ^ γ)
            = ENNReal.ofReal ((1 / 4 : ℝ) ^ q * b ^ γ) * volume (Metric.ball x (D / 2)) := by
              rw [volume_euclidean_ball_eq (by positivity) x, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
          _ = ∫⁻ _ in Metric.ball x (D / 2), ENNReal.ofReal ((1 / 4 : ℝ) ^ q * b ^ γ) := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ y in Metric.ball x (D / 2),
                TauCeti.truncatedWolffPotential ν₀ 1 p (N : ℝ) (2 * D) y ^ q :=
              setLIntegral_mono' measurableSet_ball hpt_q
          _ ≤ ∫⁻ y in Metric.ball x (2 * D),
                TauCeti.truncatedWolffPotential ν₀ 1 p (N : ℝ) (2 * D) y ^ q :=
              lintegral_mono_set (Metric.ball_subset_ball (by linarith))
      have hrhs_eq : ENNReal.ofReal C_test * μ (Metric.ball x (2 * D) ∩ Ω) =
          ENNReal.ofReal (C_test * (b * (2 * D) ^ ((N : ℝ) - p))) := by
        rw [inter_eq_right.mpr hΩ_sub_2D, ← hM_eq, ← ENNReal.ofReal_mul hC_test_nn]
        congr 2; dsimp only [b]
        rw [mul_assoc, ← Real.rpow_add (by positivity),
          show p - (N : ℝ) + ((N : ℝ) - p) = 0 by ring, Real.rpow_zero, mul_one]
      have hineq_R : v₁ * (D / 2) ^ N * (1 / 4 : ℝ) ^ q * b ^ γ ≤
          C_test * (b * (2 * D) ^ ((N : ℝ) - p)) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
          ((hlow_int.trans htest_2D).trans_eq hrhs_eq)
      have hb_bound : (2 * D) ^ p * b ^ (γ - 1) ≤
          C_test / (v₁ * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ q) := by
        have hD_eq : (D / 2) ^ (N : ℝ) = (1 / 4 : ℝ) ^ (N : ℝ) * ((2 * D) ^ p *
            (2 * D) ^ ((N : ℝ) - p)) := by
          rw [← Real.rpow_add (by positivity), show p + ((N : ℝ) - p) = (N : ℝ) by ring,
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
        have hb_split : b ^ γ = b * b ^ (γ - 1) := by
          conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
          rw [Real.rpow_add hb_pos, Real.rpow_one]
        rw [← Real.rpow_natCast (D / 2) N, hD_eq, Real.rpow_natCast, hb_split] at hineq_R
        have hcancel : (v₁ * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ q * ((2 * D) ^ p * b ^ (γ - 1))) *
              (b * (2 * D) ^ ((N : ℝ) - p)) ≤
            C_test * (b * (2 * D) ^ ((N : ℝ) - p)) := by linarith only [hineq_R]
        have hpos_fac : 0 < b * (2 * D) ^ ((N : ℝ) - p) :=
          mul_pos hb_pos (Real.rpow_pos_of_pos (by positivity) _)
        have hvc_le := le_of_mul_le_mul_right hcancel hpos_fac
        exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hvc_le])
      set a : ℝ := (μΩ (Metric.ball x t)).toReal * t ^ (p - (N : ℝ))
      have ha_nn : 0 ≤ a := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht0.le _)
      have ha_eq :
          ENNReal.ofReal a = μΩ (Metric.ball x t) * ENNReal.ofReal (t ^ (p - (N : ℝ))) := by
        dsimp only [a]
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hμt_lt.ne]
      have ha_le_b : a ≤ (1 / 4 : ℝ) ^ (p - (N : ℝ)) * b := by
        have hμ_le_M : (μΩ (Metric.ball x t)).toReal ≤ M := by
          refine ENNReal.toReal_mono hμ.ne ?_
          rw [Measure.restrict_apply measurableSet_ball]
          exact measure_mono inter_subset_right
        have hrpow_t : t ^ (p - (N : ℝ)) ≤ ((1 / 4 : ℝ) * (2 * D)) ^ (p - (N : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (sub_nonpos.mpr hpN)
        calc a = (μΩ (Metric.ball x t)).toReal * t ^ (p - (N : ℝ)) := rfl
          _ ≤ M * ((1 / 4 : ℝ) * (2 * D)) ^ (p - (N : ℝ)) :=
              mul_le_mul hμ_le_M hrpow_t (Real.rpow_nonneg ht0.le _) hM_pos.le
          _ = (1 / 4 : ℝ) ^ (p - (N : ℝ)) * b := by
              rw [Real.mul_rpow (by positivity) (by positivity)]; dsimp only [b]; ring
      have htp_le : t ^ p ≤ 2 ^ p * (2 * D) ^ p := by
        calc t ^ p ≤ (2 * (2 * D)) ^ p :=
              Real.rpow_le_rpow ht0.le (by linarith [ht.2]) (by linarith)
          _ = 2 ^ p * (2 * D) ^ p := Real.mul_rpow zero_le_two (by positivity)
      have haγ_le : a ^ (γ - 1) ≤ (1 / 4 : ℝ) ^ ((p - (N : ℝ)) * (γ - 1)) * b ^ (γ - 1) := by
        calc a ^ (γ - 1) ≤ ((1 / 4 : ℝ) ^ (p - (N : ℝ)) * b) ^ (γ - 1) :=
              Real.rpow_le_rpow ha_nn ha_le_b hγ1.le
          _ = (1 / 4 : ℝ) ^ ((p - (N : ℝ)) * (γ - 1)) * b ^ (γ - 1) := by
              rw [Real.mul_rpow (by positivity) hb_pos.le, ← Real.rpow_mul (by positivity)]
      have hineq_p : t ^ p * a ^ (γ - 1) ≤
          (2 ^ p * (1 / 4 : ℝ) ^ ((p - (N : ℝ)) * (γ - 1))) *
            (C_test / (v₁ * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ q)) := by
        calc t ^ p * a ^ (γ - 1)
            ≤ (2 ^ p * (2 * D) ^ p) *
                ((1 / 4 : ℝ) ^ ((p - (N : ℝ)) * (γ - 1)) * b ^ (γ - 1)) :=
              mul_le_mul htp_le haγ_le (Real.rpow_nonneg ha_nn _) (by positivity)
          _ = (2 ^ p * (1 / 4 : ℝ) ^ ((p - (N : ℝ)) * (γ - 1))) * ((2 * D) ^ p * b ^ (γ - 1)) := by
              ring
          _ ≤ (2 ^ p * (1 / 4 : ℝ) ^ ((p - (N : ℝ)) * (γ - 1))) *
                (C_test / (v₁ * (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ q)) :=
              mul_le_mul_of_nonneg_left hb_bound (by positivity)
      have hpow_le := Real.rpow_le_rpow (by positivity) hineq_p hθ.le
      rw [Real.mul_rpow (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg ha_nn _),
        ← Real.rpow_mul ht0.le, ← Real.rpow_mul ha_nn, mul_one_div, mul_comm (γ - 1),
        Real.rpow_mul ha_nn] at hpow_le
      calc ENNReal.ofReal (t ^ (p / (p - 1))) *
              ((μΩ (Metric.ball x t) *
                ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1))) ^ (γ - 1)
          = ENNReal.ofReal (t ^ (p / (p - 1)) * (a ^ (1 / (p - 1))) ^ (γ - 1)) := by
            rw [← ha_eq, ENNReal.ofReal_rpow_of_nonneg ha_nn hθ.le,
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha_nn _) hγ1.le,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
        _ ≤ ENNReal.ofReal C_large := ENNReal.ofReal_le_ofReal hpow_le
        _ ≤ ENNReal.ofReal (max C_small C_large) := ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Phuc–Verbitsky implication `(3) → (4)`**: localized Wolff testing
(`SatisfiesWolffTestingCond`) implies the iterated Wolff self-improvement condition
(`SatisfiesIteratedWolffCond`) for $1 < p \le N$, $q > p - 1$, measurable bounded $\Omega$,
and $\mu(\Omega) < \infty$. -/
theorem satisfiesIteratedWolffCond_of_wolffTestingCond {N : ℕ} [NeZero N] {p q : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) (hq : p - 1 < q)
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) (hμ : μ Ω < ⊤)
    (htest : SatisfiesWolffTestingCond p q Ω μ) :
    SatisfiesIteratedWolffCond p q Ω μ := by
  rw [satisfiesIteratedWolffCond_iff]
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hθ : 0 < 1 / (p - 1) := div_pos one_pos hp1_pos
  have hq0 : 0 < q := by linarith
  by_cases hdiam : Metric.diam Ω ≤ 0
  · have h2diam : 2 * Metric.diam Ω ≤ 0 := by linarith
    refine ⟨?_, 0, le_rfl, Eventually.of_forall fun x ↦ ?_⟩
    · have h0 : ∀ y, TauCeti.truncatedWolffPotential (μ.restrict Ω) 1 p (N : ℝ)
          (2 * Metric.diam Ω) y ^ q = 0 := fun y ↦ by
        rw [TauCeti.truncatedWolffPotential_of_nonpos _ _ _ _ h2diam, ENNReal.zero_rpow_of_pos hq0]
      simp [h0]
    · simp [TauCeti.truncatedWolffPotential_of_nonpos _ _ _ _ h2diam]
  have hD : 0 < Metric.diam Ω := not_le.mp hdiam
  set D : ℝ := Metric.diam Ω
  set R : ℝ := 2 * D
  have hR : 0 < R := mul_pos two_pos hD
  set μΩ : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict Ω
  obtain ⟨C_test, hC_test_nn, hC_test⟩ := satisfiesWolffTestingCond_iff.mp htest
  have hΩ_ne : Ω.Nonempty := by
    by_contra h
    dsimp only [D] at hD
    rw [Set.not_nonempty_iff_eq_empty.mp h, Metric.diam_empty] at hD
    exact lt_irrefl 0 hD
  have hpart1 : ∫⁻ y in Ω,
      (TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) R y) ^ q < ⊤ := by
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    have hΩ_sub : Ω ⊆ Metric.ball x₀ R := fun y hy ↦ by
      rw [Metric.mem_ball]
      exact (Metric.dist_le_diam_of_mem hΩb hy hx₀).trans_lt (by linarith [hD])
    have hrest : μ.restrict (Metric.ball x₀ R ∩ Ω) = μΩ := by
      dsimp only [μΩ]; rw [inter_eq_right.mpr hΩ_sub]
    calc ∫⁻ y in Ω, (TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) R y) ^ q
        ≤ ∫⁻ y in Metric.ball x₀ R,
            (TauCeti.truncatedWolffPotential (μ.restrict (Metric.ball x₀ R ∩ Ω)) 1 p (N : ℝ)
              R y) ^ q := by
          rw [hrest]; exact lintegral_mono_set hΩ_sub
      _ ≤ ENNReal.ofReal C_test * μ (Metric.ball x₀ R ∩ Ω) := hC_test x₀ R hR
      _ = ENNReal.ofReal C_test * μ Ω := by rw [inter_eq_right.mpr hΩ_sub]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ
  obtain ⟨C_M, hC_M_nn, hC_M⟩ :=
    exists_ball_morrey_bound_of_wolffTestingCond hp1 hpN hq hΩb hμ hD htest
  set v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) one_pos).ne'
    measure_ball_lt_top.ne
  set α : ℝ := p / (p - 1)
  have hα : 0 < α := div_pos (zero_lt_one.trans hp1) hp1_pos
  set γ : ℝ := q / (p - 1)
  have hγ : 1 < γ := (one_lt_div hp1_pos).mpr hq
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  set K_q : ℝ := max 1 ((2 : ℝ) ^ (q - 1))
  set K_θ : ℝ := max 1 ((2 : ℝ) ^ (1 / (p - 1) - 1))
  set c₂ : ℝ := (2 : ℝ) ^ (((N : ℝ) - p) / (p - 1))
  set C_H : ℝ := ((α / (2 * (γ - 1)))⁻¹) ^ (γ - 1) * (α / 2)⁻¹
  set A_s : ℝ := K_θ * (K_q * C_test * (2 : ℝ) ^ ((N : ℝ) - p)) ^ (1 / (p - 1))
  set A_l : ℝ := K_θ * (K_q * c₂ ^ q * v₁) ^ (1 / (p - 1))
  set C₃ : ℝ := 3 * A_s + 3 * (A_l * C_H * (2 : ℝ) ^ (-α) * C_M)
  refine ⟨hpart1, C₃, by positivity, ?_⟩
  filter_upwards [ae_restrict_mem hΩm] with x hx
  set W : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
    fun y ↦ TauCeti.truncatedWolffPotential μΩ 1 p (N : ℝ) R y
  set σ : Measure (EuclideanSpace ℝ (Fin N)) := (volume.withDensity fun y ↦ W y ^ q).restrict Ω
  let h : ℝ → ℝ≥0∞ := fun s ↦
    (μΩ (Metric.ball x s) * ENNReal.ofReal (s ^ (p - (N : ℝ)))) ^ (1 / (p - 1))
  let L : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ t in Ioc r R, h (2 * t) / ENNReal.ofReal t
  have hh_meas : Measurable fun r ↦ h (2 * r) := by
    have hball : Measurable fun r : ℝ ↦ μΩ (Metric.ball x (2 * r)) :=
      Monotone.measurable fun _ _ hr ↦ measure_mono (Metric.ball_subset_ball (by linarith))
    exact (hball.mul (by fun_prop)).pow_const _
  have hL_meas : Measurable L :=
    Antitone.measurable fun _ _ hr ↦ lintegral_mono_set (Ioc_subset_Ioc_left hr)
  have hσ_ball_le : ∀ r ∈ Ioc (0 : ℝ) R,
      σ (Metric.ball x r) ≤
        ENNReal.ofReal (K_q * C_test) * μΩ (Metric.ball x (2 * r)) +
          ENNReal.ofReal (K_q * c₂ ^ q * v₁ * r ^ N) * L r ^ q := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    let ν_r : Measure (EuclideanSpace ℝ (Fin N)) := μ.restrict (Metric.ball x (2 * r) ∩ Ω)
    have hW_pt : ∀ y ∈ Metric.ball x r ∩ Ω,
        W y ≤ TauCeti.truncatedWolffPotential ν_r 1 p (N : ℝ) R y +
          ENNReal.ofReal c₂ * L r := fun y hy ↦ by
      have hy_ball : y ∈ Metric.ball x r := hy.1
      have hunion : Ioc (0 : ℝ) R = Ioc (0 : ℝ) r ∪ Ioc r R := by
        ext t; simp only [mem_union, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ if hle : t ≤ r then Or.inl ⟨h1, hle⟩ else Or.inr ⟨not_le.mp hle, h2⟩,
          fun h1 ↦ h1.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hr.2⟩) fun ⟨h1, h2⟩ ↦ ⟨hr0.trans h1, h2⟩⟩
      have hsplit : W y = (∫⁻ t in Ioc (0 : ℝ) r, TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) y t) +
          (∫⁻ t in Ioc r R, TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) y t) := by
        dsimp only [W]
        rw [TauCeti.truncatedWolffPotential_def, hunion,
          lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      have hsmall : ∫⁻ t in Ioc (0 : ℝ) r, TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) y t ≤
          TauCeti.truncatedWolffPotential ν_r 1 p (N : ℝ) R y := by
        have hcongr : ∀ t ∈ Ioc (0 : ℝ) r,
            TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) y t =
              TauCeti.wolffIntegrand ν_r 1 p (N : ℝ) y t := fun t ht ↦ by
          have hball_sub : Metric.ball y t ⊆ Metric.ball x (2 * r) := fun z hz ↦ by
            rw [Metric.mem_ball] at hz hy_ball ⊢
            calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
              _ < t + r := add_lt_add hz hy_ball
              _ ≤ 2 * r := by linarith [ht.2]
          have hμ_eq : μΩ (Metric.ball y t) = ν_r (Metric.ball y t) := by
            dsimp only [μΩ, ν_r]
            rw [Measure.restrict_apply measurableSet_ball,
              Measure.restrict_apply measurableSet_ball, ← inter_assoc,
              inter_eq_left.mpr hball_sub]
          simp only [TauCeti.wolffIntegrand_def, hμ_eq]
        rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, TauCeti.truncatedWolffPotential_def]
        exact lintegral_mono_set (Ioc_subset_Ioc_right hr.2)
      have hlarge : ∫⁻ t in Ioc r R, TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) y t ≤
          ENNReal.ofReal c₂ * L r := by
        have hpt_t : ∀ t ∈ Ioc r R,
            TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) y t ≤
              ENNReal.ofReal c₂ * (h (2 * t) / ENNReal.ofReal t) := fun t ht ↦ by
          have ht0 : 0 < t := hr0.trans ht.1
          have hball_sub : Metric.ball y t ⊆ Metric.ball x (2 * t) := fun z hz ↦ by
            rw [Metric.mem_ball] at hz hy_ball ⊢
            calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
              _ < t + r := add_lt_add hz hy_ball
              _ < 2 * t := by linarith [ht.1]
          have hpow_t : t ^ (p - (N : ℝ)) =
              (2 : ℝ) ^ ((N : ℝ) - p) * (2 * t) ^ (p - (N : ℝ)) := by
            rw [Real.mul_rpow zero_le_two ht0.le, ← mul_assoc, ← Real.rpow_add two_pos,
              show (N : ℝ) - p + (p - (N : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
          have hc₂_pow : ENNReal.ofReal c₂ =
              ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) - p)) ^ (1 / (p - 1)) := by
            dsimp only [c₂]
            rw [show ((N : ℝ) - p) / (p - 1) = ((N : ℝ) - p) * (1 / (p - 1)) by ring,
              Real.rpow_mul two_pos.le, ENNReal.ofReal_rpow_of_pos (by positivity)]
          have hc₂_eq : ENNReal.ofReal c₂ * (h (2 * t) / ENNReal.ofReal t) =
              (μΩ (Metric.ball x (2 * t)) * ENNReal.ofReal (t ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) /
                ENNReal.ofReal t := by
            dsimp only [h]
            rw [hc₂_pow, mul_div_assoc', ← ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
              ← mul_assoc, mul_comm (ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) - p))),
              mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hpow_t]
          rw [hc₂_eq, TauCeti.wolffIntegrand_def, one_mul]
          exact ENNReal.div_le_div (ENNReal.rpow_le_rpow
            (mul_le_mul_left (measure_mono hball_sub) _) hθ.le) le_rfl
        calc ∫⁻ t in Ioc r R, TauCeti.wolffIntegrand μΩ 1 p (N : ℝ) y t
            ≤ ∫⁻ t in Ioc r R, ENNReal.ofReal c₂ * (h (2 * t) / ENNReal.ofReal t) :=
              setLIntegral_mono' measurableSet_Ioc hpt_t
          _ = ENNReal.ofReal c₂ * L r :=
              lintegral_const_mul _ (hh_meas.div (by fun_prop))
      exact hsplit.symm ▸ add_le_add hsmall hlarge
    have hWq_pt : ∀ y ∈ Metric.ball x r ∩ Ω,
        W y ^ q ≤ ENNReal.ofReal K_q *
          (TauCeti.truncatedWolffPotential ν_r 1 p (N : ℝ) R y ^ q +
            ENNReal.ofReal (c₂ ^ q) * L r ^ q) := fun y hy ↦ by
      have hpow1 := ENNReal.rpow_le_rpow (hW_pt y hy) hq0.le
      have hpow2 := ennreal_rpow_add_le_of_pos hq0
        (TauCeti.truncatedWolffPotential ν_r 1 p (N : ℝ) R y) (ENNReal.ofReal c₂ * L r)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_pos (by positivity)] at hpow2
      exact hpow1.trans hpow2
    have htest_2r := hC_test x (2 * r) (by positivity)
    have hvol_le : volume (Metric.ball x r ∩ Ω) ≤ ENNReal.ofReal (v₁ * r ^ N) := by
      calc volume (Metric.ball x r ∩ Ω)
          ≤ volume (Metric.ball x r) := measure_mono inter_subset_left
        _ = ENNReal.ofReal (v₁ * r ^ N) := volume_euclidean_ball_eq hr0.le x
    calc σ (Metric.ball x r)
        = ∫⁻ y in Metric.ball x r ∩ Ω, W y ^ q := by
          dsimp only [σ]
          rw [Measure.restrict_apply measurableSet_ball,
            withDensity_apply _ (measurableSet_ball.inter hΩm)]
      _ ≤ ∫⁻ y in Metric.ball x r ∩ Ω, ENNReal.ofReal K_q *
            (TauCeti.truncatedWolffPotential ν_r 1 p (N : ℝ) R y ^ q +
              ENNReal.ofReal (c₂ ^ q) * L r ^ q) :=
          setLIntegral_mono' (measurableSet_ball.inter hΩm) hWq_pt
      _ = ENNReal.ofReal K_q *
            ((∫⁻ y in Metric.ball x r ∩ Ω,
                TauCeti.truncatedWolffPotential ν_r 1 p (N : ℝ) R y ^ q) +
              ENNReal.ofReal (c₂ ^ q) * L r ^ q * volume (Metric.ball x r ∩ Ω)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ ENNReal.ofReal K_q *
            ((ENNReal.ofReal C_test * μΩ (Metric.ball x (2 * r))) +
              ENNReal.ofReal (c₂ ^ q) * L r ^ q * ENNReal.ofReal (v₁ * r ^ N)) := by
          refine mul_le_mul_right (add_le_add ?_ (mul_le_mul_right hvol_le _)) _
          calc ∫⁻ y in Metric.ball x r ∩ Ω,
                  TauCeti.truncatedWolffPotential ν_r 1 p (N : ℝ) R y ^ q
              ≤ ∫⁻ y in Metric.ball x (2 * r),
                  TauCeti.truncatedWolffPotential ν_r 1 p (N : ℝ) R y ^ q :=
                lintegral_mono_set (inter_subset_left.trans (Metric.ball_subset_ball (by linarith)))
            _ ≤ ENNReal.ofReal C_test * μ (Metric.ball x (2 * r) ∩ Ω) := htest_2r
            _ = ENNReal.ofReal C_test * μΩ (Metric.ball x (2 * r)) := by
                dsimp only [μΩ]; rw [Measure.restrict_apply measurableSet_ball]
      _ = ENNReal.ofReal (K_q * C_test) * μΩ (Metric.ball x (2 * r)) +
            ENNReal.ofReal (K_q * c₂ ^ q * v₁ * r ^ N) * L r ^ q := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_left_comm (ENNReal.ofReal K_q) (ENNReal.ofReal (c₂ ^ q) * L r ^ q),
            mul_assoc (ENNReal.ofReal (c₂ ^ q)), mul_comm (L r ^ q), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hint_pt : ∀ r ∈ Ioc (0 : ℝ) R,
      TauCeti.wolffIntegrand σ 1 p (N : ℝ) x r ≤
        ENNReal.ofReal A_s * (h (2 * r) / ENNReal.ofReal r) +
          ENNReal.ofReal A_l * (ENNReal.ofReal (r ^ (α - 1)) * L r ^ γ) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have hmul_rpow :
        σ (Metric.ball x r) * ENNReal.ofReal (r ^ (p - (N : ℝ))) ≤
          ENNReal.ofReal (K_q * C_test * (2 : ℝ) ^ ((N : ℝ) - p)) *
              (μΩ (Metric.ball x (2 * r)) * ENNReal.ofReal ((2 * r) ^ (p - (N : ℝ)))) +
            ENNReal.ofReal (K_q * c₂ ^ q * v₁ * r ^ p) * L r ^ q := by
      have hpow_r : r ^ (p - (N : ℝ)) =
          (2 : ℝ) ^ ((N : ℝ) - p) * (2 * r) ^ (p - (N : ℝ)) := by
        rw [Real.mul_rpow zero_le_two hr0.le, ← mul_assoc, ← Real.rpow_add two_pos,
          show (N : ℝ) - p + (p - (N : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
      have hof_r : ENNReal.ofReal (r ^ (p - (N : ℝ))) =
          ENNReal.ofReal ((2 : ℝ) ^ ((N : ℝ) - p)) * ENNReal.ofReal ((2 * r) ^ (p - (N : ℝ))) := by
        rw [hpow_r, ENNReal.ofReal_mul (by positivity)]
      have hpow_N : r ^ N * r ^ (p - (N : ℝ)) = r ^ p := by
        rw [← Real.rpow_natCast r N, ← Real.rpow_add hr0, add_sub_cancel]
      calc σ (Metric.ball x r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))
          ≤ (ENNReal.ofReal (K_q * C_test) * μΩ (Metric.ball x (2 * r)) +
              ENNReal.ofReal (K_q * c₂ ^ q * v₁ * r ^ N) * L r ^ q) *
                ENNReal.ofReal (r ^ (p - (N : ℝ))) := mul_le_mul_left (hσ_ball_le r hr) _
        _ = ENNReal.ofReal (K_q * C_test * (2 : ℝ) ^ ((N : ℝ) - p)) *
              (μΩ (Metric.ball x (2 * r)) * ENNReal.ofReal ((2 * r) ^ (p - (N : ℝ)))) +
            ENNReal.ofReal (K_q * c₂ ^ q * v₁ * r ^ p) * L r ^ q := by
          rw [add_mul]
          congr 1
          · rw [hof_r, mul_assoc, mul_left_comm (μΩ (Metric.ball x (2 * r))),
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          · rw [mul_comm _ (L r ^ q), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              mul_comm (L r ^ q)]
            congr 2
            calc K_q * c₂ ^ q * v₁ * r ^ N * r ^ (p - (N : ℝ))
                = K_q * c₂ ^ q * v₁ * (r ^ N * r ^ (p - (N : ℝ))) := by ring
              _ = K_q * c₂ ^ q * v₁ * r ^ p := by rw [hpow_N]
    have hpow_θ :
        (σ (Metric.ball x r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) ≤
          ENNReal.ofReal A_s * h (2 * r) +
            ENNReal.ofReal A_l * (ENNReal.ofReal (r ^ α) * L r ^ γ) := by
      have h1 := ENNReal.rpow_le_rpow hmul_rpow hθ.le
      have h2 := ennreal_rpow_add_le_of_pos hθ
        (ENNReal.ofReal (K_q * C_test * (2 : ℝ) ^ ((N : ℝ) - p)) *
          (μΩ (Metric.ball x (2 * r)) * ENNReal.ofReal ((2 * r) ^ (p - (N : ℝ)))))
        (ENNReal.ofReal (K_q * c₂ ^ q * v₁ * r ^ p) * L r ^ q)
      have hs1 : ENNReal.ofReal K_θ *
          (ENNReal.ofReal (K_q * C_test * (2 : ℝ) ^ ((N : ℝ) - p)) *
            (μΩ (Metric.ball x (2 * r)) * ENNReal.ofReal ((2 * r) ^ (p - (N : ℝ))))) ^
              (1 / (p - 1)) = ENNReal.ofReal A_s * h (2 * r) := by
        dsimp only [A_s, h]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.le, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
      have hs2 : ENNReal.ofReal K_θ *
          (ENNReal.ofReal (K_q * c₂ ^ q * v₁ * r ^ p) * L r ^ q) ^ (1 / (p - 1)) =
          ENNReal.ofReal A_l * (ENNReal.ofReal (r ^ α) * L r ^ γ) := by
        dsimp only [A_l, α, γ]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hr0.le _),
          ← Real.rpow_mul hr0.le, mul_one_div, ← ENNReal.rpow_mul, mul_one_div,
          ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      rw [mul_add, hs1, hs2] at h2
      exact h1.trans h2
    rw [TauCeti.wolffIntegrand_def, one_mul]
    calc (σ (Metric.ball x r) * ENNReal.ofReal (r ^ (p - (N : ℝ)))) ^ (1 / (p - 1)) /
            ENNReal.ofReal r
        ≤ (ENNReal.ofReal A_s * h (2 * r) +
            ENNReal.ofReal A_l * (ENNReal.ofReal (r ^ α) * L r ^ γ)) / ENNReal.ofReal r :=
          ENNReal.div_le_div hpow_θ le_rfl
      _ = ENNReal.ofReal A_s * (h (2 * r) / ENNReal.ofReal r) +
            ENNReal.ofReal A_l * (ENNReal.ofReal (r ^ (α - 1)) * L r ^ γ) := by
          rw [ENNReal.add_div, mul_div_assoc (ENNReal.ofReal A_s),
            mul_div_assoc (ENNReal.ofReal A_l),
            div_eq_mul_inv (ENNReal.ofReal (r ^ α) * L r ^ γ),
            mul_assoc (ENNReal.ofReal (r ^ α)), mul_comm (L r ^ γ),
            ← mul_assoc (ENNReal.ofReal (r ^ α)), ← ENNReal.ofReal_inv_of_pos hr0,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _),
            ← Real.rpow_neg_one, ← Real.rpow_add hr0, sub_eq_add_neg]
  have hsmall_int : ∫⁻ r in Ioc (0 : ℝ) R, h (2 * r) / ENNReal.ofReal r ≤ 3 * W x :=
    lintegral_wolffIntegrand_two_mul_le_three_mul hp1 hpN hΩb hD hx
  have hlarge_int : ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (α - 1)) * L r ^ γ ≤
      ENNReal.ofReal (3 * C_H * (2 : ℝ) ^ (-α) * C_M) * W x := by
    have hhardy := lintegral_rpow_lintegral_Ioc_le (R := R) hα hγ (g := fun t ↦ h (2 * t)) hh_meas
    have hmorrey : ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (α - 1)) * h (2 * t) ^ γ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-α) * C_M) *
          ∫⁻ t in Ioc (0 : ℝ) R, h (2 * t) / ENNReal.ofReal t := by
      have hpt_t : ∀ t ∈ Ioc (0 : ℝ) R,
          ENNReal.ofReal (t ^ (α - 1)) * h (2 * t) ^ γ ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-α) * C_M) * (h (2 * t) / ENNReal.ofReal t) :=
        fun t ht ↦ by
          have ht0 : 0 < t := ht.1
          have h2t : 2 * t ∈ Ioc (0 : ℝ) (4 * D) := ⟨by positivity, by linarith [ht.2]⟩
          have hγ_split : h (2 * t) ^ γ = h (2 * t) ^ (γ - 1) * h (2 * t) := by
            conv_lhs => rw [show γ = (γ - 1) + 1 by ring]
            rw [ENNReal.rpow_add_of_nonneg _ _ hγ1.le zero_le_one, ENNReal.rpow_one]
          have hpow_2t : t ^ (α - 1) =
              (2 : ℝ) ^ (-α) * (2 * t) ^ α * t⁻¹ := by
            rw [Real.mul_rpow zero_le_two ht0.le, ← mul_assoc, ← Real.rpow_add two_pos,
              neg_add_cancel, Real.rpow_zero, one_mul, ← Real.rpow_neg_one, ← Real.rpow_add ht0,
              sub_eq_add_neg]
          calc ENNReal.ofReal (t ^ (α - 1)) * h (2 * t) ^ γ
              = ENNReal.ofReal ((2 : ℝ) ^ (-α)) *
                  (ENNReal.ofReal ((2 * t) ^ α) * h (2 * t) ^ (γ - 1)) *
                  (h (2 * t) / ENNReal.ofReal t) := by
                rw [hγ_split, hpow_2t,
                  ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_inv_of_pos ht0, div_eq_mul_inv]
                ring
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-α)) * ENNReal.ofReal C_M *
                  (h (2 * t) / ENNReal.ofReal t) := by
                gcongr
                exact hC_M x hx (2 * t) h2t
            _ = ENNReal.ofReal ((2 : ℝ) ^ (-α) * C_M) * (h (2 * t) / ENNReal.ofReal t) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
      calc ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (α - 1)) * h (2 * t) ^ γ
          ≤ ∫⁻ t in Ioc (0 : ℝ) R,
              ENNReal.ofReal ((2 : ℝ) ^ (-α) * C_M) * (h (2 * t) / ENNReal.ofReal t) :=
            setLIntegral_mono' measurableSet_Ioc hpt_t
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-α) * C_M) *
              ∫⁻ t in Ioc (0 : ℝ) R, h (2 * t) / ENNReal.ofReal t :=
            lintegral_const_mul _ (hh_meas.div (by fun_prop))
    calc ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (α - 1)) * L r ^ γ
        ≤ ENNReal.ofReal C_H *
            ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ (α - 1)) * h (2 * t) ^ γ := hhardy
      _ ≤ ENNReal.ofReal C_H *
            (ENNReal.ofReal ((2 : ℝ) ^ (-α) * C_M) *
              ∫⁻ t in Ioc (0 : ℝ) R, h (2 * t) / ENNReal.ofReal t) :=
          mul_le_mul_right hmorrey _
      _ ≤ ENNReal.ofReal C_H * (ENNReal.ofReal ((2 : ℝ) ^ (-α) * C_M) * (3 * W x)) :=
          mul_le_mul_right (mul_le_mul_right hsmall_int _) _
      _ = ENNReal.ofReal (3 * C_H * (2 : ℝ) ^ (-α) * C_M) * W x := by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hm1 : Measurable fun r ↦ ENNReal.ofReal A_s * (h (2 * r) / ENNReal.ofReal r) :=
    measurable_const.mul (hh_meas.div (by fun_prop))
  have hm2 : Measurable fun r ↦ ENNReal.ofReal A_l * (ENNReal.ofReal (r ^ (α - 1)) * L r ^ γ) :=
    measurable_const.mul ((by fun_prop :
      Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (α - 1))).mul (hL_meas.pow_const γ))
  calc TauCeti.truncatedWolffPotential σ 1 p (N : ℝ) R x
      = ∫⁻ r in Ioc (0 : ℝ) R, TauCeti.wolffIntegrand σ 1 p (N : ℝ) x r :=
        TauCeti.truncatedWolffPotential_def σ 1 p (N : ℝ) R x
    _ ≤ ∫⁻ r in Ioc (0 : ℝ) R,
          (ENNReal.ofReal A_s * (h (2 * r) / ENNReal.ofReal r) +
            ENNReal.ofReal A_l * (ENNReal.ofReal (r ^ (α - 1)) * L r ^ γ)) :=
        setLIntegral_mono' measurableSet_Ioc hint_pt
    _ = ENNReal.ofReal A_s * (∫⁻ r in Ioc (0 : ℝ) R, h (2 * r) / ENNReal.ofReal r) +
          ENNReal.ofReal A_l *
            (∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal (r ^ (α - 1)) * L r ^ γ) := by
        rw [lintegral_add_left hm1,
          lintegral_const_mul' (ENNReal.ofReal A_s) (fun r ↦ h (2 * r) / ENNReal.ofReal r)
            ENNReal.ofReal_ne_top,
          lintegral_const_mul' (ENNReal.ofReal A_l)
            (fun r ↦ ENNReal.ofReal (r ^ (α - 1)) * L r ^ γ) ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal A_s * (3 * W x) +
          ENNReal.ofReal A_l * (ENNReal.ofReal (3 * C_H * (2 : ℝ) ^ (-α) * C_M) * W x) :=
        add_le_add (mul_le_mul_right hsmall_int _) (mul_le_mul_right hlarge_int _)
    _ = ENNReal.ofReal C₃ * W x := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (ENNReal.ofReal A_l),
          ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; dsimp only [C₃]; ring

end TestingToIterated

end TauCeti.PDE
