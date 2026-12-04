/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Defs
public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.PovznerWeight

import PaperLib.Analysis.PDE.HomogeneousBoltzmann.Basic
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffMild
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffMoments
import PaperLib.Analysis.PDE.HomogeneousBoltzmann.CutoffOp

/-!
# Truncated Povzner Moment Estimates for Cutoff Homogeneous Boltzmann Solutions

Uniform-in-truncation Povzner collision estimates and existence of arbitrarily small positive
times in $L^1_{2 + \gamma}(\mathbb{R}^3)$ for energy-preserving weak solutions in
$C([0, \infty); L^1_2(\mathbb{R}^3))$ of the spatially homogeneous 3D Boltzmann equation with any
cutoff hard-potential kernel $(\gamma, b)$ ($\gamma \in (0, 1]$).

## Main results

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.cutoff_povzner_trunc_le`: uniform-in-cutoff Povzner
  upper bound with a strict $L^1_{p + \gamma}$ dissipative gain for $2 < p \le 2 + \gamma$.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povzner_trunc_diff_le`: integrated truncated Povzner
  differential inequality along energy-preserving weak solutions.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.exists_memWeightedVelL1_two_add_gamma`: existence of
  arbitrarily small positive times $t_0 \in (0, T_0)$ with
  $f(t_0) \in L^1_{2 + \gamma}(\mathbb{R}^3)$.

## References

* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. 123 (1993), 387–404, `doi:10.1007/bf00375586`.
* S. Mischler and B. Wennberg, *On the spatially homogeneous Boltzmann equation*,
  Ann. Inst. H. Poincaré C Anal. Non Linéaire 16 (1999), no. 4, 467–501,
  `doi:10.1016/s0294-1449(99)80025-0`.
* B. Wennberg, *Entropy dissipation and moment production for the Boltzmann equation*,
  J. Statist. Phys. 86 (1997), no. 5–6, 1053–1066, `doi:10.1007/bf02183613`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Convexity gap and uniform Povzner upper/lower estimates -/

private lemma rpow_add_rpow_convex_gap {q a t : ℝ} (hq : 1 < q) (ha0 : 0 < a) (ha1 : a ≤ 1 / 2)
    (ht1 : a ≤ t) (ht2 : t ≤ 1 - a) :
    t ^ q + (1 - t) ^ q ≤ a ^ q + (1 - a) ^ q ∧ a ^ q + (1 - a) ^ q < 1 := by
  have h1 : a ^ q + (1 - a) ^ q < 1 := by
    have ha_lt1 : a < 1 := by linarith
    have h1a_pos : 0 < 1 - a := by linarith
    have h1a_lt1 : 1 - a < 1 := by linarith
    have hp1 : a ^ q < a := by simpa using Real.rpow_lt_rpow_of_exponent_gt ha0 ha_lt1 hq
    have hp2 : (1 - a) ^ q < 1 - a := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt h1a_pos h1a_lt1 hq
    linarith
  refine ⟨?_, h1⟩
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := convexOn_rpow hq.le
  by_cases ha_eq : a = 1 / 2
  · have ht_eq : t = 1 / 2 := by linarith
    rw [ha_eq, ht_eq]
  · have hden_pos : 0 < 1 - 2 * a := by
      have : a < 1 / 2 := lt_of_le_of_ne ha1 ha_eq
      linarith
    set lam : ℝ := (1 - a - t) / (1 - 2 * a)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden_pos.le
    have hlam1 : 0 ≤ 1 - lam := by
      dsimp only [lam]; rw [sub_nonneg, div_le_one hden_pos]; linarith
    have hlam_mul : lam * (1 - 2 * a) = 1 - a - t := div_mul_cancel₀ _ hden_pos.ne'
    have ht_comb : lam * a + (1 - lam) * (1 - a) = t := by linarith
    have h1t_comb : (1 - lam) * a + lam * (1 - a) = 1 - t := by linarith
    have h1a_mem : 1 - a ∈ Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have hc1 := hconv.2 (Set.mem_Ici.mpr ha0.le) h1a_mem hlam0 hlam1 (add_sub_cancel lam 1)
    have hc2 := hconv.2 (Set.mem_Ici.mpr ha0.le) h1a_mem hlam1 hlam0 (sub_add_cancel 1 lam)
    simp only [smul_eq_mul] at hc1 hc2
    rw [ht_comb] at hc1; rw [h1t_comb] at hc2
    linarith

private lemma povznerTruncWeight_coll_upper {γ p A : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hp2 : 2 < p) (hp_le : p ≤ 2 + γ) (hA : 0 ≤ A)
    {v vStar σ : VelSpace3} (hσ : ‖σ‖ = 1) :
    ‖v - vStar‖ ^ γ *
      (povznerTruncWeight p A (‖sigmaPostVel v vStar σ‖ ^ 2) +
        povznerTruncWeight p A (‖sigmaPostVelStar v vStar σ‖ ^ 2) -
        povznerTruncWeight p A (‖v‖ ^ 2) -
        povznerTruncWeight p A (‖vStar‖ ^ 2)) ≤
      2 * p * velPolyWeight 2 v * velPolyWeight 2 vStar := by
  let g : ℝ → ℝ := fun u ↦ (p / 2) * (min (1 + A) (1 + max 0 u)) ^ (p / 2 - 1)
  have hg_cont : Continuous g :=
    continuous_const.mul (Continuous.rpow_const
      (continuous_const.min (continuous_const.add (continuous_const.max continuous_id)))
      fun u ↦ Or.inl (lt_min (by linarith) (by linarith [le_max_left (0 : ℝ) u])).ne')
  have hg_mono : Monotone g := fun x y hxy ↦ by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (le_min (by linarith) (by linarith [le_max_left (0 : ℝ) x]))
      (min_le_min_left _ (by linarith [max_le_max_left (0 : ℝ) hxy])) (by linarith)) (by linarith)
  have hg_nn : ∀ u : ℝ, 0 ≤ g u := fun u ↦
    mul_nonneg (by linarith) (Real.rpow_nonneg
      (le_min (by linarith) (by linarith [le_max_left (0 : ℝ) u])) _)
  set s : ℝ := ‖v‖ ^ 2
  set sStar : ℝ := ‖vStar‖ ^ 2
  set s' : ℝ := ‖sigmaPostVel v vStar σ‖ ^ 2
  set sStar' : ℝ := ‖sigmaPostVelStar v vStar σ‖ ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hsStar0 : 0 ≤ sStar := sq_nonneg _
  have hs'0 : 0 ≤ s' := sq_nonneg _
  have hsStar'0 : 0 ≤ sStar' := sq_nonneg _
  have hsum : s' + sStar' = s + sStar := norm_sigmaPostVel_sq_add_sq_unit v vStar hσ
  set M : ℝ := max s sStar
  set m : ℝ := min s sStar
  have hM0 : 0 ≤ M := le_trans hs0 (le_max_left _ _)
  have hm0 : 0 ≤ m := le_min hs0 hsStar0
  have hmM : m ≤ M := min_le_max
  have hMm : M + m = s + sStar := max_add_min s sStar
  have hdiff_le : povznerTruncWeight p A s' + povznerTruncWeight p A sStar' -
      povznerTruncWeight p A s - povznerTruncWeight p A sStar ≤
      p * m * (1 + M) ^ (p / 2 - 1) := by
    have hsup : (∫ u in (0 : ℝ)..s', g u) + (∫ u in (0 : ℝ)..sStar', g u) ≤
        ∫ u in (0 : ℝ)..(M + m), g u := by
      have hshift : (∫ u in (0 : ℝ)..sStar', g u) =
          ∫ u in s'..(s' + sStar'), g (u - s') := by
        rw [intervalIntegral.integral_comp_sub_right g s' (a := s') (b := s' + sStar'),
          sub_self, add_sub_cancel_left]
      have hmono_int : (∫ u in s'..(s' + sStar'), g (u - s')) ≤
          ∫ u in s'..(s' + sStar'), g u :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hg_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
          (hg_cont.intervalIntegrable _ _) (fun u _ ↦ hg_mono (by linarith))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 s')
        (hg_cont.intervalIntegrable (μ := volume) s' (s' + sStar'))
      rw [hMm, ← hsum, ← hadd, hshift]
      linarith
    have hpre : povznerTruncWeight p A M + 1 ≤
        povznerTruncWeight p A s + povznerTruncWeight p A sStar := by
      have hm_ge : 1 ≤ povznerTruncWeight p A m := by
        rw [povznerTruncWeight_def]
        have hpos : 0 ≤ ∫ u in (0 : ℝ)..m, g u :=
          intervalIntegral.integral_nonneg hm0 fun u _ ↦ hg_nn u
        linarith
      rcases le_total s sStar with h | h
      · have hMeq : M = sStar := max_eq_right h
        have hmeq : m = s := min_eq_left h
        rw [hMeq] at *; rw [hmeq] at hm_ge; linarith
      · have hMeq : M = s := max_eq_left h
        have hmeq : m = sStar := min_eq_right h
        rw [hMeq] at *; rw [hmeq] at hm_ge; linarith
    have hsub_int : povznerTruncWeight p A (M + m) - povznerTruncWeight p A M =
        ∫ u in M..(M + m), g u := by
      rw [povznerTruncWeight_def, povznerTruncWeight_def]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 M)
        (hg_cont.intervalIntegrable (μ := volume) M (M + m))
      change 1 + (∫ u in (0 : ℝ)..(M + m), g u) - (1 + ∫ u in (0 : ℝ)..M, g u) = _
      linarith
    have hstep1 : povznerTruncWeight p A s' + povznerTruncWeight p A sStar' -
        povznerTruncWeight p A s - povznerTruncWeight p A sStar ≤
        ∫ u in M..(M + m), g u := by
      have h1 : povznerTruncWeight p A s' + povznerTruncWeight p A sStar' ≤
          1 + povznerTruncWeight p A (M + m) := by
        rw [povznerTruncWeight_def, povznerTruncWeight_def, povznerTruncWeight_def]
        change (1 + ∫ u in (0 : ℝ)..s', g u) + (1 + ∫ u in (0 : ℝ)..sStar', g u) ≤
          1 + (1 + ∫ u in (0 : ℝ)..(M + m), g u)
        linarith
      linarith
    have hbound : (∫ u in M..(M + m), g u) ≤ p * m * (1 + M) ^ (p / 2 - 1) := by
      have hpt : ∀ u ∈ Icc M (M + m), g u ≤ p * (1 + M) ^ (p / 2 - 1) := fun u hu ↦ by
        dsimp only [g]
        have hu0 : 0 ≤ u := hM0.trans hu.1
        have hmin_le : min (1 + A) (1 + max 0 u) ≤ 2 * (1 + M) := by
          refine (min_le_right _ _).trans ?_
          rw [max_eq_right hu0]
          linarith [hu.2, hmM]
        have hr1 : (min (1 + A) (1 + max 0 u)) ^ (p / 2 - 1) ≤ (2 * (1 + M)) ^ (p / 2 - 1) :=
          Real.rpow_le_rpow (le_min (by linarith) (by linarith [le_max_left (0 : ℝ) u]))
            hmin_le (by linarith)
        have h2p : (2 : ℝ) ^ (p / 2 - 1) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
            (show p / 2 - 1 ≤ 1 by linarith)
        have hr2 : (2 * (1 + M)) ^ (p / 2 - 1) ≤ 2 * (1 + M) ^ (p / 2 - 1) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]
          exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (by linarith) _)
        calc (p / 2) * (min (1 + A) (1 + max 0 u)) ^ (p / 2 - 1)
            ≤ (p / 2) * (2 * (1 + M) ^ (p / 2 - 1)) :=
              mul_le_mul_of_nonneg_left (hr1.trans hr2) (by linarith)
          _ = p * (1 + M) ^ (p / 2 - 1) := by ring
      have hint_le := intervalIntegral.integral_mono_on (by linarith)
        (hg_cont.intervalIntegrable (μ := volume) M (M + m)) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      calc (∫ u in M..(M + m), g u) ≤ (M + m - M) * (p * (1 + M) ^ (p / 2 - 1)) := hint_le
        _ = p * m * (1 + M) ^ (p / 2 - 1) := by ring
    exact hstep1.trans hbound
  have hrel : ‖v - vStar‖ ^ γ ≤ 2 * (1 + M) ^ (γ / 2) := by
    have hsq : ‖v - vStar‖ ^ 2 ≤ 4 * (1 + M) := by
      have h1 : ‖v - vStar‖ ≤ ‖v‖ + ‖vStar‖ := norm_sub_le v vStar
      have h2 : (‖v‖ + ‖vStar‖) ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖vStar‖ ^ 2) := by
        nlinarith [sq_nonneg (‖v‖ - ‖vStar‖)]
      have h3 : ‖v - vStar‖ ^ 2 ≤ (‖v‖ + ‖vStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h4 : s + sStar ≤ 2 * M := by linarith [le_max_left s sStar, le_max_right s sStar]
      linarith
    have hpow : ‖v - vStar‖ ^ γ = (‖v - vStar‖ ^ 2) ^ (γ / 2) := by
      rw [← Real.rpow_natCast ‖v - vStar‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have h4g : (4 : ℝ) ^ (γ / 2) ≤ 2 := by
      have h1 : (4 : ℝ) ^ (γ / 2) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      linarith
    rw [hpow]
    calc (‖v - vStar‖ ^ 2) ^ (γ / 2)
        ≤ (4 * (1 + M)) ^ (γ / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq (by linarith)
      _ = (4 : ℝ) ^ (γ / 2) * (1 + M) ^ (γ / 2) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * (1 + M) ^ (γ / 2) :=
        mul_le_mul_of_nonneg_right h4g (Real.rpow_nonneg (by linarith) _)
  have hprod_mm : (1 + M) * (1 + m) = velPolyWeight 2 v * velPolyWeight 2 vStar := by
    rw [velPolyWeight_two, velPolyWeight_two]
    rcases le_total s sStar with h | h
    · rw [show M = sStar from max_eq_right h, show m = s from min_eq_left h, mul_comm]
    · rw [show M = s from max_eq_left h, show m = sStar from min_eq_right h]
  have hcomb : (1 + M) ^ (γ / 2) * (1 + M) ^ (p / 2 - 1) ≤ 1 + M := by
    rw [← Real.rpow_add (by linarith)]
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + M by linarith)
      (show γ / 2 + (p / 2 - 1) ≤ 1 by linarith)
  have hrhs_nn : 0 ≤ p * m * (1 + M) ^ (p / 2 - 1) :=
    mul_nonneg (mul_nonneg (by linarith) hm0) (Real.rpow_nonneg (by linarith) _)
  calc ‖v - vStar‖ ^ γ * (povznerTruncWeight p A s' + povznerTruncWeight p A sStar' -
          povznerTruncWeight p A s - povznerTruncWeight p A sStar)
      ≤ ‖v - vStar‖ ^ γ * (p * m * (1 + M) ^ (p / 2 - 1)) :=
        mul_le_mul_of_nonneg_left hdiff_le (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ (2 * (1 + M) ^ (γ / 2)) * (p * m * (1 + M) ^ (p / 2 - 1)) :=
        mul_le_mul_of_nonneg_right hrel hrhs_nn
    _ = 2 * p * m * ((1 + M) ^ (γ / 2) * (1 + M) ^ (p / 2 - 1)) := by ring
    _ ≤ 2 * p * m * (1 + M) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ ≤ 2 * p * (1 + m) * (1 + M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
          (by linarith)
    _ = 2 * p * ((1 + M) * (1 + m)) := by ring
    _ = 2 * p * velPolyWeight 2 v * velPolyWeight 2 vStar := by rw [hprod_mm]; ring

private lemma povznerTruncWeight_good_region_upper {γ p η R₀ M₁ A : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hp2 : 2 < p) (hp_le : p ≤ 2 + γ)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) (hR₀ : 1 ≤ R₀) (hA : 0 ≤ A)
    (hM₁_1 : 16 / (η / 8) ^ 2 ≤ M₁)
    (hM₁_2 : 6 / (1 - ((2 * (η / 8)) ^ (p / 2) + (1 - 2 * (η / 8)) ^ (p / 2))) ≤ M₁)
    {v vStar σ : VelSpace3} (hσ : ‖σ‖ = 1) (hvStar : ‖vStar‖ ≤ R₀)
    (hv_lo : M₁ * (1 + R₀ ^ 2) ≤ 1 + ‖v‖ ^ 2) (hv_hi : 1 + ‖v‖ ^ 2 ≤ 1 + A)
    (hcos : |⟪relVelDir v vStar, σ⟫| ≤ 1 - η) :
    ‖v - vStar‖ ^ γ *
      (povznerTruncWeight p A (‖sigmaPostVel v vStar σ‖ ^ 2) +
        povznerTruncWeight p A (‖sigmaPostVelStar v vStar σ‖ ^ 2) -
        povznerTruncWeight p A (‖v‖ ^ 2) -
        povznerTruncWeight p A (‖vStar‖ ^ 2)) ≤
      -((1 - ((2 * (η / 8)) ^ (p / 2) + (1 - 2 * (η / 8)) ^ (p / 2))) / 8) *
        velPolyWeight (p + γ) v := by
  set β : ℝ := η / 8
  set q : ℝ := p / 2
  set δ : ℝ := 1 - ((2 * β) ^ q + (1 - 2 * β) ^ q)
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 / 16 := by dsimp only [β]; linarith
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hq2 : q ≤ 2 := by dsimp only [q]; linarith
  have hδ0 : 0 < δ := by
    have hgap := (rpow_add_rpow_convex_gap hq1 (show 0 < 2 * β by linarith)
      (show 2 * β ≤ 1 / 2 by linarith) le_rfl (by linarith)).2
    dsimp only [δ]; linarith
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    have h1 : 0 ≤ (2 * β) ^ q := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ (1 - 2 * β) ^ q := Real.rpow_nonneg (by linarith) _
    linarith
  have hM₁_ge1 : 1 ≤ M₁ := by
    have h1 : (1 : ℝ) ≤ 6 / δ := by rw [le_div_iff₀ hδ0]; linarith
    exact h1.trans hM₁_2
  have hM₁_pos : 0 < M₁ := by linarith
  have hsep := cutoff_postVel_separation hγ0 hγ1 hη0 hη1 hR₀ hM₁_1 hσ hvStar hv_lo hcos
  obtain ⟨_, hrel_lb, h1lo, h1hi, h2lo, h2hi⟩ := hsep
  set s1 : ℝ := 1 + ‖v‖ ^ 2
  set s2 : ℝ := 1 + ‖vStar‖ ^ 2
  set s1' : ℝ := 1 + ‖sigmaPostVel v vStar σ‖ ^ 2
  set s2' : ℝ := 1 + ‖sigmaPostVelStar v vStar σ‖ ^ 2
  have hs1_pos : 0 < s1 := by dsimp only [s1]; positivity
  have hsum : s1' + s2' = s1 + s2 := by
    dsimp only [s1', s2', s1, s2]
    linarith [norm_sigmaPostVel_sq_add_sq_unit v vStar hσ]
  have hs2_le : s2 ≤ (1 / M₁) * s1 := by
    have h1 : M₁ * s2 ≤ s1 := by
      have hsq : s2 ≤ 1 + R₀ ^ 2 := by
        dsimp only [s2]; linarith [pow_le_pow_left₀ (norm_nonneg vStar) hvStar 2]
      exact (mul_le_mul_of_nonneg_left hsq hM₁_pos.le).trans hv_lo
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hM₁_pos, mul_comm]; exact h1
  have hv_leA : ‖v‖ ^ 2 ≤ A := by linarith
  have hvS_leA : ‖vStar‖ ^ 2 ≤ A := by
    have h1 : (1 / M₁) * s1 ≤ s1 := by
      have : 1 / M₁ ≤ 1 := (div_le_one hM₁_pos).mpr hM₁_ge1
      simpa using mul_le_mul_of_nonneg_right this hs1_pos.le
    linarith [hs2_le.trans h1]
  have hv'_leA : ‖sigmaPostVel v vStar σ‖ ^ 2 ≤ A := by
    have h1 : (1 - 3 * β) * s1 ≤ s1 := by
      simpa using mul_le_mul_of_nonneg_right (show 1 - 3 * β ≤ 1 by linarith) hs1_pos.le
    linarith [h1hi.trans h1]
  have hvS'_leA : ‖sigmaPostVelStar v vStar σ‖ ^ 2 ≤ A := by
    have h1 : (1 - 3 * β) * s1 ≤ s1 := by
      simpa using mul_le_mul_of_nonneg_right (show 1 - 3 * β ≤ 1 by linarith) hs1_pos.le
    linarith [h2hi.trans h1]
  rw [povznerTruncWeight_eq_rpow hA (sq_nonneg _) hv'_leA,
    povznerTruncWeight_eq_rpow hA (sq_nonneg _) hvS'_leA,
    povznerTruncWeight_eq_rpow hA (sq_nonneg _) hv_leA,
    povznerTruncWeight_eq_rpow hA (sq_nonneg _) hvS_leA]
  set S : ℝ := s1 + s2
  have hS_pos : 0 < S := by dsimp only [S, s1, s2]; positivity
  set t : ℝ := s1' / S
  have ht1 : 2 * β ≤ t := by
    dsimp only [t]; rw [le_div_iff₀ hS_pos]; exact h1lo
  have ht2 : t ≤ 1 - 2 * β := by
    dsimp only [t]; rw [div_le_iff₀ hS_pos]
    have h1 : (2 * β) * S ≤ s2' := h2lo
    linarith [hsum, h1]
  have hgap := (rpow_add_rpow_convex_gap hq1 (show 0 < 2 * β by linarith)
    (show 2 * β ≤ 1 / 2 by linarith) ht1 ht2).1
  have h1t : 1 - t = s2' / S := by
    dsimp only [t]; rw [one_sub_div hS_pos.ne']; congr 1; linarith [hsum]
  have hpost_sum : s1' ^ q + s2' ^ q ≤ (1 - δ) * S ^ q := by
    have hs1'_eq : s1' ^ q = t ^ q * S ^ q := by
      rw [← Real.mul_rpow (by linarith) hS_pos.le]; congr 1
      dsimp only [t]; exact (div_mul_cancel₀ s1' hS_pos.ne').symm
    have hs2'_eq : s2' ^ q = (1 - t) ^ q * S ^ q := by
      rw [h1t, ← Real.mul_rpow (div_nonneg (by dsimp only [s2']; positivity) hS_pos.le) hS_pos.le]
      congr 1; exact (div_mul_cancel₀ s2' hS_pos.ne').symm
    rw [hs1'_eq, hs2'_eq, ← add_mul]
    have hle : t ^ q + (1 - t) ^ q ≤ 1 - δ := by dsimp only [δ]; linarith
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hS_pos.le _)
  have hS_le : S ≤ (1 + 1 / M₁) * s1 := by
    dsimp only [S]; linarith [hs2_le]
  have hfac_q : (1 + 1 / M₁) ^ q ≤ 1 + δ / 2 := by
    have h1 : (1 + 1 / M₁) ^ q ≤ (1 + 1 / M₁) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg zero_le_one hM₁_pos.le]) hq2
    have hsq : (1 + 1 / M₁) ^ (2 : ℝ) = (1 + 1 / M₁) ^ (2 : ℕ) := by norm_cast
    have hinv_le1 : 1 / M₁ ≤ 1 := (div_le_one hM₁_pos).mpr hM₁_ge1
    have hinv_sq : (1 / M₁) ^ 2 ≤ 1 / M₁ := by
      simpa [sq] using mul_le_mul_of_nonneg_left hinv_le1 (by positivity : (0 : ℝ) ≤ 1 / M₁)
    have hM₁_2' : 6 / δ ≤ M₁ := hM₁_2
    have h3 : 3 / M₁ ≤ δ / 2 := by
      have h6 : 6 / M₁ ≤ δ := by
        rw [div_le_iff₀ hM₁_pos]; rw [div_le_iff₀ hδ0] at hM₁_2'; linarith
      have hdiv : 6 / M₁ = 2 * (3 / M₁) := by ring
      linarith
    have h4 : (1 + 1 / M₁) ^ (2 : ℕ) ≤ 1 + 3 / M₁ := by
      have ha : (1 + 1 / M₁) ^ (2 : ℕ) = 1 + 2 * (1 / M₁) + (1 / M₁) ^ 2 := by ring
      have hb' : 2 * (1 / M₁) + 1 / M₁ = 3 / M₁ := by ring
      linarith
    exact h1.trans (hsq.trans_le (h4.trans (by linarith)))
  have hSq_le : S ^ q ≤ (1 + δ / 2) * s1 ^ q := by
    calc S ^ q ≤ ((1 + 1 / M₁) * s1) ^ q := Real.rpow_le_rpow hS_pos.le hS_le (by linarith)
      _ = (1 + 1 / M₁) ^ q * s1 ^ q := Real.mul_rpow (by positivity) hs1_pos.le
      _ ≤ (1 + δ / 2) * s1 ^ q :=
        mul_le_mul_of_nonneg_right hfac_q (Real.rpow_nonneg hs1_pos.le _)
  have hcoeff : (1 - δ) * (1 + δ / 2) ≤ 1 - δ / 2 := by
    have : (1 - δ) * (1 + δ / 2) = 1 - δ / 2 - δ ^ 2 / 2 := by ring
    linarith [sq_nonneg δ]
  have hdiff_neg : s1' ^ q + s2' ^ q - s1 ^ q - s2 ^ q ≤ -(δ / 2) * s1 ^ q := by
    have h1 : s1' ^ q + s2' ^ q ≤ (1 - δ / 2) * s1 ^ q :=
      hpost_sum.trans ((mul_le_mul_of_nonneg_left hSq_le (by linarith)).trans
        ((by ring_nf : (1 - δ) * ((1 + δ / 2) * s1 ^ q) =
            ((1 - δ) * (1 + δ / 2)) * s1 ^ q).trans_le
          (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hs1_pos.le _))))
    have hs2q_nn : 0 ≤ s2 ^ q := Real.rpow_nonneg (by dsimp only [s2]; positivity) _
    have hexp : (1 - δ / 2) * s1 ^ q = s1 ^ q - (δ / 2) * s1 ^ q := by ring
    linarith
  have hprod : ‖v - vStar‖ ^ γ * (s1' ^ q + s2' ^ q - s1 ^ q - s2 ^ q) ≤
      -(δ / 8) * (s1 ^ (γ / 2) * s1 ^ q) := by
    have h1 : ‖v - vStar‖ ^ γ * (s1' ^ q + s2' ^ q - s1 ^ q - s2 ^ q) ≤
        ‖v - vStar‖ ^ γ * (-(δ / 2) * s1 ^ q) :=
      mul_le_mul_of_nonneg_left hdiff_neg (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : (1 / 4 : ℝ) * s1 ^ (γ / 2) * ((δ / 2) * s1 ^ q) ≤
        ‖v - vStar‖ ^ γ * ((δ / 2) * s1 ^ q) :=
      mul_le_mul_of_nonneg_right hrel_lb (mul_nonneg (by linarith) (Real.rpow_nonneg hs1_pos.le _))
    have h3 : (1 / 4 : ℝ) * s1 ^ (γ / 2) * ((δ / 2) * s1 ^ q) =
        (δ / 8) * (s1 ^ (γ / 2) * s1 ^ q) := by ring
    linarith
  have hweight : s1 ^ (γ / 2) * s1 ^ q = velPolyWeight (p + γ) v := by
    rw [← Real.rpow_add hs1_pos, velPolyWeight_def]
    congr 1; dsimp only [q]; ring
  rw [hweight] at hprod
  exact hprod

theorem cutoff_povzner_trunc_le {γ p M₀ E₀ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) (hp2 : 2 < p) (hp_le : p ≤ 2 + γ)
    (hM₀ : 0 < M₀) (hE₀ : 0 ≤ E₀) :
    ∃ (c_p K_p L_p : ℝ), 0 < c_p ∧ 0 ≤ K_p ∧ 0 ≤ L_p ∧
      ∀ {A : ℝ}, 0 ≤ A → ∀ {u : VelSpace3 → ℝ},
        0 ≤ᵐ[volume] u → MemWeightedVelL1 2 u →
        ∫ v, u v = M₀ → velKineticEnergy u = E₀ →
        sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u (povznerBoundedTest p A) ≤
          K_p - c_p * ∫ v,
            (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
              velPolyWeight (p + γ) v else 0) * u v := by
  have hγ0 : 0 < γ := hb.1
  have hγ1 : γ ≤ 1 := hb.2.1
  obtain ⟨η, ⟨hη0, hη1⟩, hIη_pos⟩ := exists_angular_window_of_isCutoff hb
  set β : ℝ := η / 8
  set q : ℝ := p / 2
  set δ : ℝ := 1 - ((2 * β) ^ q + (1 - 2 * β) ^ q)
  have hδ0 : 0 < δ := by
    have hgap := (rpow_add_rpow_convex_gap (show 1 < q by dsimp only [q]; linarith)
      (show 0 < 2 * β by dsimp only [β]; linarith)
      (show 2 * β ≤ 1 / 2 by dsimp only [β]; linarith) le_rfl
      (by dsimp only [β]; linarith)).2
    dsimp only [δ]; linarith
  set R₀ : ℝ := max 1 (Real.sqrt (2 * E₀ / M₀))
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  set M₁ : ℝ := max (16 / β ^ 2) (6 / δ)
  have hM₁_1 : 16 / β ^ 2 ≤ M₁ := le_max_left _ _
  have hM₁_2 : 6 / δ ≤ M₁ := le_max_right _ _
  set L_p : ℝ := M₁ * (1 + R₀ ^ 2)
  have hL_p0 : 0 ≤ L_p :=
    mul_nonneg ((by positivity : (0 : ℝ) ≤ 6 / δ).trans hM₁_2) (by positivity)
  set I_η : ℝ := ∫ θ in (0 : ℝ)..Real.pi,
    (if |Real.cos θ| ≤ 1 - η then b (Real.cos θ) * Real.sin θ else 0)
  set c_p : ℝ := (δ / 32) * (2 * Real.pi * I_η) * M₀
  have hc_p0 : 0 < c_p := by
    dsimp only [c_p]; positivity
  set K_p : ℝ := p * cutoffSphMass b * (M₀ + E₀) ^ 2
  have hK_p0 : 0 ≤ K_p :=
    mul_nonneg (mul_nonneg (by linarith) (cutoffSphMass_nonneg hb)) (sq_nonneg _)
  refine ⟨c_p, K_p, L_p, hc_p0, hK_p0, hL_p0, ?_⟩
  intro A hA u hu_nn hu_l2 hu_mass hu_kin
  have hφ : IsBoundedC1Vel (povznerBoundedTest p A) := isBoundedC1Vel_povznerBoundedTest hA
  rw [sigmaWeakCollisionForm_cutoff_symm_eq hb hu_l2 hφ]
  set μ : Measure ((VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1) :=
    (volume.prod volume).prod (volume : Measure VelSpace3).toSphere
  let F : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → ℝ := fun z ↦
    ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
      u z.1.1 * u z.1.2 *
      (povznerBoundedTest p A (sigmaPostVel z.1.1 z.1.2 z.2) +
        povznerBoundedTest p A (sigmaPostVelStar z.1.1 z.1.2 z.2) -
        povznerBoundedTest p A z.1.1 - povznerBoundedTest p A z.1.2)
  let G_up : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → ℝ := fun z ↦
    (2 * p) * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
      (velPolyWeight 2 z.1.1 * u z.1.1) * (velPolyWeight 2 z.1.2 * u z.1.2)
  let p_v : VelSpace3 → ℝ := fun v ↦
    if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
      velPolyWeight (p + γ) v * u v else 0
  let q_v : VelSpace3 → ℝ := fun vStar ↦ if ‖vStar‖ ≤ R₀ then u vStar else 0
  let G_good : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 → ℝ := fun z ↦
    if L_p ≤ 1 + ‖z.1.1‖ ^ 2 ∧ 1 + ‖z.1.1‖ ^ 2 ≤ 1 + A ∧ ‖z.1.2‖ ≤ R₀ ∧
        |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η then
      (δ / 8) * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
        (velPolyWeight (p + γ) z.1.1 * u z.1.1) * u z.1.2
    else 0
  have hdir_m : Measurable (fun x : VelSpace3 × VelSpace3 ↦ relVelDir x.1 x.2) := by
    simp only [relVelDir_def]; fun_prop
  have hrel_m : Measurable
      (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
        ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) :=
    continuous_inner.measurable.comp
      ((hdir_m.comp measurable_fst).prodMk (continuous_subtype_val.measurable.comp measurable_snd))
  have hw2_int : Integrable (fun v ↦ velPolyWeight 2 v * u v) volume := by
    have hadd : (fun v ↦ velPolyWeight 2 v * u v) = fun v ↦ u v + ‖v‖ ^ 2 * u v := by
      ext v; rw [velPolyWeight_two]; ring
    rw [hadd]
    exact (hu_l2.integrable zero_le_two).add (hu_l2.integrable_mul_norm_sq le_rfl)
  have hF_int : Integrable F μ := by
    obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ.2.1
    have hw2_abs : Integrable (fun v ↦ velPolyWeight 2 v * |u v|) volume := by
      simpa only [mul_comm (velPolyWeight 2 _)] using hu_l2.integrable_abs
    have hdom := (integral_cutoff_sphere_prod hb hw2_abs hw2_abs).1.const_mul (4 * Mφ)
    refine hdom.mono' ?_ ?_
    · have hmeas_rel : Measurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            ‖z.1.1 - z.1.2‖ ^ γ) :=
        ((continuous_fst.comp continuous_fst).sub
          (continuous_snd.comp continuous_fst)).norm.measurable.pow_const γ
      have hmeas_b : Measurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) := hb.2.2.1.comp hrel_m
      have hu_m : AEStronglyMeasurable u volume :=
        (hu_l2.integrable zero_le_two).aestronglyMeasurable
      have hu1_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ u z.1.1) μ :=
        hu_m.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
      have hu2_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ u z.1.2) μ :=
        hu_m.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)
      have hφ_c : Continuous (povznerBoundedTest p A) := hφ.1.continuous
      have hdiff_c : Continuous
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            povznerBoundedTest p A (sigmaPostVel z.1.1 z.1.2 z.2) +
              povznerBoundedTest p A (sigmaPostVelStar z.1.1 z.1.2 z.2) -
              povznerBoundedTest p A z.1.1 - povznerBoundedTest p A z.1.2) := by
        have h1 : Continuous
            (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
              sigmaPostVel z.1.1 z.1.2 z.2) := by
          simp only [sigmaPostVel_def]; fun_prop
        have h2 : Continuous
            (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
              sigmaPostVelStar z.1.1 z.1.2 z.2) := by
          simp only [sigmaPostVelStar_def]; fun_prop
        exact (((hφ_c.comp h1).add (hφ_c.comp h2)).sub
          (hφ_c.comp (continuous_fst.comp continuous_fst))).sub
          (hφ_c.comp (continuous_snd.comp continuous_fst))
      exact (((hmeas_rel.aestronglyMeasurable.mul hmeas_b.aestronglyMeasurable).mul hu1_m).mul
        hu2_m).mul hdiff_c.aestronglyMeasurable
    · filter_upwards [ae_b_nonneg_triple hb] with z hbz
      rw [Real.norm_eq_abs]
      dsimp only [F]
      have hdiff_le : |povznerBoundedTest p A (sigmaPostVel z.1.1 z.1.2 z.2) +
          povznerBoundedTest p A (sigmaPostVelStar z.1.1 z.1.2 z.2) -
          povznerBoundedTest p A z.1.1 - povznerBoundedTest p A z.1.2| ≤ 4 * Mφ := by
        have h1 := hMφ (sigmaPostVel z.1.1 z.1.2 z.2)
        have h2 := hMφ (sigmaPostVelStar z.1.1 z.1.2 z.2)
        have h3 := hMφ z.1.1
        have h4 := hMφ z.1.2
        have ha1 := abs_add_le (povznerBoundedTest p A (sigmaPostVel z.1.1 z.1.2 z.2))
          (povznerBoundedTest p A (sigmaPostVelStar z.1.1 z.1.2 z.2))
        have ha2 := abs_sub (povznerBoundedTest p A (sigmaPostVel z.1.1 z.1.2 z.2) +
          povznerBoundedTest p A (sigmaPostVelStar z.1.1 z.1.2 z.2))
          (povznerBoundedTest p A z.1.1)
        have ha3 := abs_sub (povznerBoundedTest p A (sigmaPostVel z.1.1 z.1.2 z.2) +
          povznerBoundedTest p A (sigmaPostVelStar z.1.1 z.1.2 z.2) -
          povznerBoundedTest p A z.1.1) (povznerBoundedTest p A z.1.2)
        linarith
      have hrel_le := norm_sub_rpow_le_velPolyWeight_two_mul hγ0 hγ1 z.1.1 z.1.2
      calc |‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
              u z.1.1 * u z.1.2 *
              (povznerBoundedTest p A (sigmaPostVel z.1.1 z.1.2 z.2) +
                povznerBoundedTest p A (sigmaPostVelStar z.1.1 z.1.2 z.2) -
                povznerBoundedTest p A z.1.1 - povznerBoundedTest p A z.1.2)|
          = ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
              |u z.1.1| * |u z.1.2| *
              |povznerBoundedTest p A (sigmaPostVel z.1.1 z.1.2 z.2) +
                povznerBoundedTest p A (sigmaPostVelStar z.1.1 z.1.2 z.2) -
                povznerBoundedTest p A z.1.1 - povznerBoundedTest p A z.1.2| := by
            simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              abs_of_nonneg hbz]
        _ ≤ (velPolyWeight 2 z.1.1 * velPolyWeight 2 z.1.2) *
              b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
              |u z.1.1| * |u z.1.2| * (4 * Mφ) := by
            have h1 : ‖z.1.1 - z.1.2‖ ^ γ * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
                |u z.1.1| * |u z.1.2| ≤
                (velPolyWeight 2 z.1.1 * velPolyWeight 2 z.1.2) *
                b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * |u z.1.1| * |u z.1.2| := by
              have ha := mul_le_mul_of_nonneg_right hrel_le hbz
              have hb' := mul_le_mul_of_nonneg_right ha (abs_nonneg (u z.1.1))
              exact mul_le_mul_of_nonneg_right hb' (abs_nonneg (u z.1.2))
            have hw_nn : 0 ≤ (velPolyWeight 2 z.1.1 * velPolyWeight 2 z.1.2) *
                b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ * |u z.1.1| * |u z.1.2| :=
              mul_nonneg (mul_nonneg (mul_nonneg
                (mul_nonneg (velPolyWeight_pos _ _).le (velPolyWeight_pos _ _).le) hbz)
                (abs_nonneg _)) (abs_nonneg _)
            exact mul_le_mul h1 hdiff_le (abs_nonneg _) hw_nn
        _ = (4 * Mφ) * (b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
              (velPolyWeight 2 z.1.1 * |u z.1.1|) * (velPolyWeight 2 z.1.2 * |u z.1.2|)) := by ring
  have hw2_eq : (∫ v, velPolyWeight 2 v * u v) = M₀ + E₀ := by
    have hadd : (fun v ↦ velPolyWeight 2 v * u v) = fun v ↦ u v + ‖v‖ ^ 2 * u v := by
      ext v; rw [velPolyWeight_two]; ring
    rw [hadd, integral_add (hu_l2.integrable zero_le_two) (hu_l2.integrable_mul_norm_sq le_rfl),
      hu_mass, ← velKineticEnergy_def, hu_kin]
  have hGup_prod := integral_cutoff_sphere_prod hb hw2_int hw2_int
  have hGup_int : Integrable G_up μ := by
    have h := hGup_prod.1.const_mul (2 * p)
    convert h using 1
    ext z; dsimp only [G_up]; ring
  have hGup_val : (∫ z, G_up z ∂μ) = (2 * p) * cutoffSphMass b * (M₀ + E₀) ^ 2 := by
    have heq : (∫ z, G_up z ∂μ) = (2 * p) * ∫ z,
        b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
          (velPolyWeight 2 z.1.1 * u z.1.1) * (velPolyWeight 2 z.1.2 * u z.1.2) ∂μ := by
      rw [← integral_const_mul]; congr 1; ext z; dsimp only [G_up]; ring
    rw [heq, hGup_prod.2, hw2_eq]; ring
  have hpv_int : Integrable p_v volume := by
    have hcm : Measurable fun v : VelSpace3 ↦ 1 + ‖v‖ ^ 2 :=
      (continuous_const.add (continuous_norm.pow 2)).measurable
    have hset : MeasurableSet
        {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A} :=
      (measurableSet_le measurable_const hcm).inter (measurableSet_le hcm measurable_const)
    have hdom : Integrable (fun v ↦ (1 + A) ^ ((p + γ) / 2) * |u v|) volume :=
      (hu_l2.integrable zero_le_two).norm.const_mul _
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
    · have hm : AEStronglyMeasurable (fun v ↦ velPolyWeight (p + γ) v * u v) volume :=
        (continuous_velPolyWeight _).aestronglyMeasurable.mul
          (hu_l2.integrable zero_le_two).aestronglyMeasurable
      have heq : p_v =
          {v : VelSpace3 | L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A}.indicator
            (fun v ↦ velPolyWeight (p + γ) v * u v) := by
        ext v; dsimp only [p_v]; simp [Set.indicator]
      rw [heq]; exact hm.indicator hset
    · dsimp only [p_v]; split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velPolyWeight_pos _ _).le, velPolyWeight_def]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) h.2 (by positivity)) (abs_nonneg _)
      · simp only [norm_zero]; positivity
  have hqv_int : Integrable q_v volume := by
    have heq : q_v = (Metric.closedBall (0 : VelSpace3) R₀).indicator u := by
      ext v; dsimp only [q_v]; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact (hu_l2.integrable zero_le_two).indicator measurableSet_closedBall
  have hGgood_int : Integrable G_good μ := by
    have hdom_prod := (integral_cutoff_sphere_prod hb hpv_int.abs hqv_int.abs).1.const_mul (δ / 8)
    refine hdom_prod.mono' ?_ ?_
    · have hs_good : MeasurableSet
          {z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 |
            L_p ≤ 1 + ‖z.1.1‖ ^ 2 ∧ 1 + ‖z.1.1‖ ^ 2 ≤ 1 + A ∧
              ‖z.1.2‖ ≤ R₀ ∧
                |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η} := by
        have h1 : MeasurableSet
            {z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 |
              L_p ≤ 1 + ‖z.1.1‖ ^ 2} :=
          measurableSet_le measurable_const
            (continuous_const.add (((continuous_fst.comp continuous_fst).norm).pow 2)).measurable
        have h2 : MeasurableSet
            {z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 |
              1 + ‖z.1.1‖ ^ 2 ≤ 1 + A} :=
          measurableSet_le
            (continuous_const.add (((continuous_fst.comp continuous_fst).norm).pow 2)).measurable
            measurable_const
        have h3 : MeasurableSet
            {z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 |
              ‖z.1.2‖ ≤ R₀} :=
          measurableSet_le (continuous_snd.comp continuous_fst).norm.measurable measurable_const
        have h4 : MeasurableSet
            {z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 |
              |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η} :=
          measurableSet_le (continuous_abs.measurable.comp hrel_m)
            measurable_const
        exact h1.inter (h2.inter (h3.inter h4))
      have hb_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫) μ :=
        (hb.2.2.1.comp hrel_m).aestronglyMeasurable
      have hu_m : AEStronglyMeasurable u volume :=
        (hu_l2.integrable zero_le_two).aestronglyMeasurable
      have hu1_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ u z.1.1) μ :=
        hu_m.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst)
      have hu2_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦ u z.1.2) μ :=
        hu_m.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst)
      have hw_m : AEStronglyMeasurable
          (fun z : (VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1 ↦
            velPolyWeight (p + γ) z.1.1) μ :=
        ((continuous_velPolyWeight _).comp
          (continuous_fst.comp continuous_fst)).aestronglyMeasurable
      have hraw := (((aestronglyMeasurable_const (b := δ / 8)).mul hb_m).mul
        (hw_m.mul hu1_m)).mul hu2_m
      let s_good : Set ((VelSpace3 × VelSpace3) × Metric.sphere (0 : VelSpace3) 1) :=
        {z | L_p ≤ 1 + ‖z.1.1‖ ^ 2 ∧ 1 + ‖z.1.1‖ ^ 2 ≤ 1 + A ∧
          ‖z.1.2‖ ≤ R₀ ∧ |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η}
      have heq : G_good = s_good.indicator (fun z ↦
          (δ / 8) * b ⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫ *
            (velPolyWeight (p + γ) z.1.1 * u z.1.1) * u z.1.2) := by
        ext z; dsimp only [G_good, s_good]; simp [Set.indicator]
      rw [heq]; exact hraw.indicator hs_good
    · filter_upwards [ae_b_nonneg_triple hb] with z hbz
      dsimp only [G_good, p_v, q_v]
      by_cases h : L_p ≤ 1 + ‖z.1.1‖ ^ 2 ∧ 1 + ‖z.1.1‖ ^ 2 ≤ 1 + A ∧
          ‖z.1.2‖ ≤ R₀ ∧ |⟪relVelDir z.1.1 z.1.2, (z.2 : VelSpace3)⟫| ≤ 1 - η
      · simp only [h, and_self, ite_true, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ δ / 8 by positivity), abs_of_nonneg hbz,
          abs_of_nonneg (velPolyWeight_pos _ _).le]
        exact le_of_eq (by ring)
      · simp only [h, ite_false, norm_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg hbz (abs_nonneg _)) (abs_nonneg _))
  have hGgood_val : (∫ z, G_good z ∂μ) =
      (δ / 8) * (2 * Real.pi * I_η) * (∫ v, p_v v) * (∫ vStar, q_v vStar) := by
    rw [integral_prod _ hGgood_int]
    have hinner : ∀ x : VelSpace3 × VelSpace3,
        (∫ σ : Metric.sphere (0 : VelSpace3) 1, G_good (x, σ)
          ∂(volume : Measure VelSpace3).toSphere) =
        (δ / 8) * (2 * Real.pi * I_η) * p_v x.1 * q_v x.2 := fun x ↦ by
      by_cases hxv :
          L_p ≤ 1 + ‖x.1‖ ^ 2 ∧ 1 + ‖x.1‖ ^ 2 ≤ 1 + A ∧ ‖x.2‖ ≤ R₀
      · have hne : x.1 ≠ x.2 := by
          intro heq
          have h1 : 1 + ‖x.2‖ ^ 2 ≤ 1 + R₀ ^ 2 := by
            linarith [pow_le_pow_left₀ (norm_nonneg x.2) hxv.2.2 2]
          have h2 : (2 : ℝ) ≤ M₁ := by
            have hβ_lt : β < 1 / 16 := by dsimp only [β]; linarith
            have hsq : β ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by dsimp only [β]; linarith) hβ_lt.le 2
            have : (2 : ℝ) ≤ 16 / β ^ 2 := by
              rw [le_div_iff₀ (pow_pos (by dsimp only [β]; linarith) 2)]
              linarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 by norm_num)]
            exact this.trans hM₁_1
          have h3 : 2 * (1 + R₀ ^ 2) ≤ 1 + ‖x.1‖ ^ 2 :=
            (mul_le_mul_of_nonneg_right h2 (by positivity)).trans hxv.1
          rw [heq] at h3; linarith [sq_nonneg R₀]
        have hn : ‖relVelDir x.1 x.2‖ = 1 := norm_relVelDir hne
        have hrew : (fun σ : Metric.sphere (0 : VelSpace3) 1 ↦ G_good (x, σ)) =
            fun σ : Metric.sphere (0 : VelSpace3) 1 ↦
              ((δ / 8) * (velPolyWeight (p + γ) x.1 * u x.1) * u x.2) *
                (if |⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫| ≤ 1 - η then
                  b ⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫ else 0) := by
          ext σ; dsimp only [G_good]
          by_cases hc : |⟪relVelDir x.1 x.2, (σ : VelSpace3)⟫| ≤ 1 - η
          · simp [hxv.1, hxv.2.1, hxv.2.2, hc]; ring
          · simp [hxv.1, hxv.2.1, hxv.2.2, hc]
        rw [hrew, integral_const_mul, integral_toSphere_window_eq hb hn]
        dsimp only [p_v, q_v, I_η]
        simp only [hxv.1, hxv.2.1, hxv.2.2, and_self, ite_true]; ring
      · have hz : ∀ σ : Metric.sphere (0 : VelSpace3) 1, G_good (x, σ) = 0 := fun σ ↦ by
          dsimp only [G_good]
          exact ite_eq_right_iff.mpr fun h ↦ (hxv ⟨h.1, h.2.1, h.2.2.1⟩).elim
        have hr0 : p_v x.1 * q_v x.2 = 0 := by
          dsimp only [p_v, q_v]
          by_cases h1 : L_p ≤ 1 + ‖x.1‖ ^ 2 ∧ 1 + ‖x.1‖ ^ 2 ≤ 1 + A
          · have h2 : ¬ ‖x.2‖ ≤ R₀ := fun h2 ↦ hxv ⟨h1.1, h1.2, h2⟩
            simp only [h1, h2, ite_false, mul_zero]
          · simp only [h1, ite_false, zero_mul]
        simp_rw [hz]; simp [mul_assoc, hr0]
    simp_rw [hinner]
    have hsplit : (fun x : VelSpace3 × VelSpace3 ↦
        (δ / 8) * (2 * Real.pi * I_η) * p_v x.1 * q_v x.2) =
        fun x ↦ ((δ / 8) * (2 * Real.pi * I_η)) * (p_v x.1 * q_v x.2) := by
      ext x; ring
    rw [hsplit, integral_const_mul, integral_prod_mul p_v q_v]; ring
  have hqv_lb : M₀ / 2 ≤ ∫ vStar, q_v vStar := by
    have heq : (∫ vStar, q_v vStar) =
        ∫ vStar in Metric.closedBall (0 : VelSpace3) R₀, u vStar := by
      rw [← integral_indicator measurableSet_closedBall]
      congr 1; ext vStar; dsimp only [q_v]
      simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact closedBall_mass_ge_half hM₀ hE₀ hu_nn hu_l2 hu_mass hu_kin
  have hpv_nn : 0 ≤ ∫ v, p_v v := by
    refine integral_nonneg_of_ae (hu_nn.mono fun v hv ↦ ?_)
    dsimp only [p_v]; split_ifs
    · exact mul_nonneg (velPolyWeight_pos _ _).le hv
    · exact le_rfl
  have hGgood_lb : 2 * c_p * (∫ v, p_v v) ≤ ∫ z, G_good z ∂μ := by
    rw [hGgood_val]
    have hcoeff_nn : 0 ≤ (δ / 8) * (2 * Real.pi * I_η) * (∫ v, p_v v) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hqv_lb hcoeff_nn
    have h2 : (δ / 8) * (2 * Real.pi * I_η) * (∫ v, p_v v) * (M₀ / 2) =
        2 * c_p * ∫ v, p_v v := by
      dsimp only [c_p]; ring
    linarith
  have hpt_le : F ≤ᵐ[μ] fun z ↦ G_up z - G_good z := by
    have hu1_nn : ∀ᵐ z ∂μ, 0 ≤ u z.1.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae hu_nn
    have hu2_nn : ∀ᵐ z ∂μ, 0 ≤ u z.1.2 :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae hu_nn
    filter_upwards [ae_b_nonneg_triple hb, hu1_nn, hu2_nn] with z hbz hu1 hu2
    set v : VelSpace3 := z.1.1
    set vStar : VelSpace3 := z.1.2
    set σ : VelSpace3 := (z.2 : VelSpace3)
    have hσ : ‖σ‖ = 1 := by simp [σ]
    have hsum_sq : ‖sigmaPostVel v vStar σ‖ ^ 2 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 =
        ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := norm_sigmaPostVel_sq_add_sq_unit v vStar hσ
    have hcancel : povznerBoundedTest p A (sigmaPostVel v vStar σ) +
        povznerBoundedTest p A (sigmaPostVelStar v vStar σ) -
        povznerBoundedTest p A v - povznerBoundedTest p A vStar =
        povznerTruncWeight p A (‖sigmaPostVel v vStar σ‖ ^ 2) +
        povznerTruncWeight p A (‖sigmaPostVelStar v vStar σ‖ ^ 2) -
        povznerTruncWeight p A (‖v‖ ^ 2) - povznerTruncWeight p A (‖vStar‖ ^ 2) := by
      simp only [povznerBoundedTest_def]
      set β_A : ℝ := (p / 2) * (1 + A) ^ (p / 2 - 1)
      linarith [congrArg (β_A * ·) hsum_sq]
    have hF_eq : F z = b ⟪relVelDir v vStar, σ⟫ * u v * u vStar *
        (‖v - vStar‖ ^ γ *
          (povznerTruncWeight p A (‖sigmaPostVel v vStar σ‖ ^ 2) +
            povznerTruncWeight p A (‖sigmaPostVelStar v vStar σ‖ ^ 2) -
            povznerTruncWeight p A (‖v‖ ^ 2) - povznerTruncWeight p A (‖vStar‖ ^ 2))) := by
      dsimp only [F]; rw [hcancel]; ring
    rw [hF_eq]
    by_cases hgood :
        L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A ∧ ‖vStar‖ ≤ R₀ ∧
          |⟪relVelDir v vStar, σ⟫| ≤ 1 - η
    · have hgd := povznerTruncWeight_good_region_upper hγ0 hγ1 hp2 hp_le hη0 hη1 hR₀ hA
        hM₁_1 hM₁_2 hσ hgood.2.2.1 hgood.1 hgood.2.1 hgood.2.2.2
      have hmul := mul_le_mul_of_nonneg_left hgd (mul_nonneg (mul_nonneg hbz hu1) hu2)
      have hGgood_eq : G_good z = (δ / 8) * b ⟪relVelDir v vStar, σ⟫ *
          (velPolyWeight (p + γ) v * u v) * u vStar := by
        dsimp only [G_good]; exact ite_eq_left_iff.mpr fun h ↦ (h hgood).elim
      have hGup_nn : 0 ≤ G_up z := by
        dsimp only [G_up]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hbz)
          (mul_nonneg (velPolyWeight_pos _ _).le hu1))
          (mul_nonneg (velPolyWeight_pos _ _).le hu2)
      rw [hGgood_eq]; linarith
    · have hGgood_z : G_good z = 0 := by
        dsimp only [G_good]; exact ite_eq_right_iff.mpr fun h ↦ (hgood h).elim
      have hup := povznerTruncWeight_coll_upper hγ0 hγ1 hp2 hp_le hA hσ (v := v) (vStar := vStar)
      have hmul := mul_le_mul_of_nonneg_left hup (mul_nonneg (mul_nonneg hbz hu1) hu2)
      rw [hGgood_z, sub_zero]
      have hGup_eq : G_up z = b ⟪relVelDir v vStar, σ⟫ * u v * u vStar *
          (2 * p * velPolyWeight 2 v * velPolyWeight 2 vStar) := by
        dsimp only [G_up, v, vStar, σ]; ring
      rw [hGup_eq]; exact hmul
  have hint_le : (∫ z, F z ∂μ) ≤ (∫ z, G_up z ∂μ) - ∫ z, G_good z ∂μ := by
    rw [← integral_sub hGup_int hGgood_int]
    exact integral_mono_ae hF_int (hGup_int.sub hGgood_int) hpt_le
  have hpv_eq : (∫ v, p_v v) = ∫ v,
      (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight (p + γ) v else 0) * u v := by
    congr 1; ext v; dsimp only [p_v]; split_ifs <;> ring
  rw [hpv_eq] at hGgood_lb
  have hF_le : (1 / 2 : ℝ) * ∫ z, F z ∂μ ≤ K_p - c_p * ∫ v,
      (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight (p + γ) v else 0) * u v := by
    have hK_eq : (1 / 2 : ℝ) * ((2 * p) * cutoffSphMass b * (M₀ + E₀) ^ 2) = K_p := by
      dsimp only [K_p]; ring
    linarith [hGup_val, hGgood_lb, hint_le]
  exact hF_le

/-! ### 2. Integrated truncated Povzner inequality and first `L^1_{2 + γ}` slice -/

theorem continuousOn_trunc_moment {s L A : ℝ} (_hA : 0 ≤ A)
    {f : ℝ → VelSpace3 → ℝ} (hf_cont : IsContWeightedVelL1 2 f) :
    ContinuousOn (fun τ ↦ ∫ v,
      (if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight s v else 0) * f τ v)
      (Ici 0) := by
  let w : VelSpace3 → ℝ := fun v ↦
    if L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then velPolyWeight s v else 0
  set W : ℝ := max 1 ((1 + A) ^ (s / 2))
  have hW0 : 0 ≤ W := le_trans zero_le_one (le_max_left _ _)
  have hw_le : ∀ v, |w v| ≤ W := fun v ↦ by
    dsimp only [w]
    split_ifs with h
    · rw [abs_of_nonneg (velPolyWeight_pos _ _).le, velPolyWeight_def]
      by_cases hs : 0 ≤ s
      · exact (Real.rpow_le_rpow (by positivity) h.2 (by linarith)).trans (le_max_right _ _)
      · push Not at hs
        have h1 : (1 + ‖v‖ ^ 2) ^ (s / 2) ≤ (1 + ‖v‖ ^ 2) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖]) (by linarith)
        rw [Real.rpow_zero] at h1
        exact h1.trans (le_max_left _ _)
    · simpa using hW0
  have hw_meas : Measurable w := by
    have hcm : Measurable fun v : VelSpace3 ↦ 1 + ‖v‖ ^ 2 :=
      (continuous_const.add (continuous_norm.pow 2)).measurable
    have hset : MeasurableSet
        {v : VelSpace3 | L ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A} :=
      (measurableSet_le measurable_const hcm).inter (measurableSet_le hcm measurable_const)
    exact Measurable.ite hset (continuous_velPolyWeight s).measurable measurable_const
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have htend := hf_cont.2 t₀ ht₀
  have hδ : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀,
      weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) < ε / (W + 1) :=
    htend.eventually (gt_mem_nhds (div_pos hε (by linarith)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hδ
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  refine ⟨δ, hδ0, fun t ht hdist ↦ ?_⟩
  have hlt := hδ hdist ht
  have hint_t : Integrable (fun v ↦ w v * f t v) volume :=
    ((hf_cont.1 t ht).integrable zero_le_two).bdd_mul hw_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hw_le v)
  have hint_t0 : Integrable (fun v ↦ w v * f t₀ v) volume :=
    ((hf_cont.1 t₀ ht₀).integrable zero_le_two).bdd_mul hw_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hw_le v)
  have hdiff_mem : MemWeightedVelL1 2 (fun v ↦ f t v - f t₀ v) := by
    rw [memWeightedVelL1_iff]
    have h1 := ((memWeightedVelL1_iff 2 (f t)).mp (hf_cont.1 t ht)).sub
      ((memWeightedVelL1_iff 2 (f t₀)).mp (hf_cont.1 t₀ ht₀))
    convert h1 using 1; ext v; dsimp only [Pi.sub_apply]; ring
  have hdiff_int : Integrable (fun v ↦ W * (|f t v - f t₀ v| * velPolyWeight 2 v)) volume :=
    hdiff_mem.integrable_abs.const_mul W
  rw [Real.dist_eq, ← integral_sub hint_t hint_t0]
  have hbound : |∫ v, (w v * f t v - w v * f t₀ v)| ≤
      W * weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) := by
    rw [weightedVelL1Norm_def, ← integral_const_mul]
    calc |∫ v, (w v * f t v - w v * f t₀ v)|
        ≤ ∫ v, |w v * f t v - w v * f t₀ v| := abs_integral_le_integral_abs
      _ ≤ ∫ v, W * (|f t v - f t₀ v| * velPolyWeight 2 v) := by
          refine integral_mono (hint_t.sub hint_t0).abs hdiff_int fun v ↦ ?_
          rw [← mul_sub, abs_mul]
          have h1 : |f t v - f t₀ v| ≤ |f t v - f t₀ v| * velPolyWeight 2 v := by
            simpa using mul_le_mul_of_nonneg_left
              (one_le_velPolyWeight zero_le_two v) (abs_nonneg _)
          exact (mul_le_mul_of_nonneg_right (hw_le v) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h1 hW0)
  have hlt2 : W * weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) < ε := by
    have hnn := weightedVelL1Norm_nonneg 2 (fun v ↦ f t v - f t₀ v)
    have h1 : W * weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) ≤
        (W + 1) * weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have h2 : (W + 1) * weightedVelL1Norm 2 (fun v ↦ f t v - f t₀ v) < ε := by
      rw [← lt_div_iff₀' (by linarith : (0 : ℝ) < W + 1)]; exact hlt
    linarith
  exact lt_of_le_of_lt hbound hlt2

theorem povzner_trunc_diff_le {γ p M₀ E₀ c_p K_p L_p A : ℝ} {b : ℝ → ℝ}
    (hA : 0 ≤ A) (_hc_p : 0 ≤ c_p)
    {f₀ : VelSpace3 → ℝ} (hf₀_mass : ∫ v, f₀ v = M₀)
    (hf₀_kin : velKineticEnergy f₀ = E₀)
    {f : ℝ → VelSpace3 → ℝ} (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t)
    (hf_cont : IsContWeightedVelL1 2 f)
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f)
    (hf_kin : PreservesVelKineticEnergy f₀ f)
    (hcoll : ∀ {u : VelSpace3 → ℝ}, 0 ≤ᵐ[volume] u → MemWeightedVelL1 2 u →
      ∫ v, u v = M₀ → velKineticEnergy u = E₀ →
      sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) u (povznerBoundedTest p A) ≤
        K_p - c_p * ∫ v,
          (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
            velPolyWeight (p + γ) v else 0) * u v)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f t v) -
      (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f s v) +
      c_p * ∫ τ in s..t, ∫ v,
        (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
          velPolyWeight (p + γ) v else 0) * f τ v ≤
      K_p * (t - s) := by
  have ht0 : 0 ≤ t := hs0.trans hst
  have hφ : IsBoundedC1Vel (povznerBoundedTest p A) := isBoundedC1Vel_povznerBoundedTest hA
  have hwt := hf_sol.eval_time_independent hφ ht0
  have hws := hf_sol.eval_time_independent hφ hs0
  have hsub_eq : (∫ v, povznerBoundedTest p A v * f t v) -
      (∫ v, povznerBoundedTest p A v * f s v) =
      ∫ τ in s..t, sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f τ)
        (povznerBoundedTest p A) := by
    have h1 := hwt.2
    have h2 := hws.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals hws.1 (hwt.1.mono_set
      (by rw [uIcc_of_le hst, uIcc_of_le ht0]; exact Icc_subset_Icc hs0 le_rfl))
    linarith
  set β_A : ℝ := (p / 2) * (1 + A) ^ (p / 2 - 1)
  have hpsi_eq : ∀ r ≥ (0 : ℝ),
      (∫ v, povznerBoundedTest p A v * f r v) =
        (∫ v, povznerTruncWeight p A (‖v‖ ^ 2) * f r v) - β_A * E₀ := fun r hr ↦ by
    have hbdd_int : Integrable (fun v ↦ povznerBoundedTest p A v * f r v) volume := by
      obtain ⟨Mφ, _, hMφ⟩ := hφ.2.1
      exact ((hf_cont.1 r hr).integrable zero_le_two).bdd_mul hφ.1.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hMφ v)
    have hkin_int : Integrable (fun v ↦ (β_A * ‖v‖ ^ 2) * f r v) volume := by
      have h := (hf_kin.2 r hr).1.const_mul β_A
      convert h using 1; ext v; ring
    have hadd : (fun v ↦ povznerTruncWeight p A (‖v‖ ^ 2) * f r v) =
        fun v ↦ povznerBoundedTest p A v * f r v + (β_A * ‖v‖ ^ 2) * f r v := by
      ext v; rw [povznerBoundedTest_def]; ring
    have hkin_val : (∫ v, (β_A * ‖v‖ ^ 2) * f r v) = β_A * E₀ := by
      have heq : (∫ v, (β_A * ‖v‖ ^ 2) * f r v) = β_A * ∫ v, ‖v‖ ^ 2 * f r v := by
        rw [← integral_const_mul]; congr 1; ext v; ring
      rw [heq, ← velKineticEnergy_def, (hf_kin.2 r hr).2, hf₀_kin]
    rw [hadd, integral_add hbdd_int hkin_int, hkin_val]; ring
  rw [hpsi_eq t ht0, hpsi_eq s hs0] at hsub_eq
  have hcont_trunc : ContinuousOn (fun τ ↦ K_p - c_p * ∫ v,
      (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight (p + γ) v else 0) * f τ v) (Icc s t) :=
    (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_trunc_moment hA hf_cont))).mono (fun τ hτ ↦ hs0.trans hτ.1)
  have hint_lhs : IntervalIntegrable
      (fun τ ↦ sigmaWeakCollisionForm (sigmaFactorizedKernel γ b) (f τ)
        (povznerBoundedTest p A)) volume s t :=
    hwt.1.mono_set (by rw [uIcc_of_le hst, uIcc_of_le ht0]; exact Icc_subset_Icc hs0 le_rfl)
  have hint_rhs : IntervalIntegrable (fun τ ↦ K_p - c_p * ∫ v,
      (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight (p + γ) v else 0) * f τ v) volume s t :=
    hcont_trunc.intervalIntegrable_of_Icc hst
  have hmono := intervalIntegral.integral_mono_on hst hint_lhs hint_rhs fun τ hτ ↦
    hcoll (hf_nn τ (hs0.trans hτ.1)) (hf_cont.1 τ (hs0.trans hτ.1))
      ((integral_eq_of_isWeakHomogBoltzmannSol hf_sol (hs0.trans hτ.1)).trans hf₀_mass)
      ((hf_kin.2 τ (hs0.trans hτ.1)).2.trans hf₀_kin)
  have htrunc_int : IntervalIntegrable (fun τ ↦ ∫ v,
      (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + A then
        velPolyWeight (p + γ) v else 0) * f τ v) volume s t :=
    ((continuousOn_trunc_moment hA hf_cont).mono
      (fun τ (hτ : τ ∈ Icc s t) ↦ hs0.trans hτ.1)).intervalIntegrable_of_Icc hst
  rw [intervalIntegral.integral_sub intervalIntegrable_const (htrunc_int.const_mul c_p),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
  linarith

theorem isContWeightedVelL1_shift {p : ℝ} {f : ℝ → VelSpace3 → ℝ}
    (hf : IsContWeightedVelL1 p f) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsContWeightedVelL1 p (fun τ ↦ f (t₀ + τ)) := by
  refine ⟨fun τ hτ ↦ hf.1 (t₀ + τ) (by linarith), fun τ₀ hτ₀ ↦ ?_⟩
  have htend_add : Tendsto (fun τ : ℝ ↦ t₀ + τ)
      (𝓝[Ici (0 : ℝ)] τ₀) (𝓝[Ici (0 : ℝ)] (t₀ + τ₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ by
        simp only [mem_Ici] at hτ ⊢; linarith)
  exact (hf.2 (t₀ + τ₀) (by linarith)).comp htend_add

theorem preservesVelKineticEnergy_shift {f₀ : VelSpace3 → ℝ} {f : ℝ → VelSpace3 → ℝ}
    (hf : PreservesVelKineticEnergy f₀ f) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    PreservesVelKineticEnergy (f t₀) (fun τ ↦ f (t₀ + τ)) :=
  ⟨(hf.2 t₀ ht₀).1, fun τ hτ ↦
    ⟨(hf.2 (t₀ + τ) (by linarith)).1,
      by rw [(hf.2 (t₀ + τ) (by linarith)).2, (hf.2 t₀ ht₀).2]⟩⟩

theorem exists_memWeightedVelL1_two_add_gamma {γ : ℝ} {b : ℝ → ℝ}
    (hb : IsCutoffHardPotentialKernel γ b) {f₀ : VelSpace3 → ℝ}
    (hf₀_nn : 0 ≤ᵐ[volume] f₀) (hf₀_mom : MemWeightedVelL1 2 f₀)
    (hf₀_mass : 0 < ∫ v, f₀ v)
    {f : ℝ → VelSpace3 → ℝ} (hf_nn : ∀ t ≥ (0 : ℝ), 0 ≤ᵐ[volume] f t)
    (hf_cont : IsContWeightedVelL1 2 f)
    (hf_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) f₀ f)
    (hf_kin : PreservesVelKineticEnergy f₀ f) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ t₀ ∈ Ioo 0 T₀, MemWeightedVelL1 (2 + γ) (f t₀) := by
  have hγ0 : 0 < γ := hb.1
  obtain ⟨t₁, ⟨ht₁_pos, ht₁_lt⟩, ht₁_mom⟩ :=
    exists_memWeightedVelL1_two_add_half_gamma hb hf₀_nn
      hf₀_mom hf₀_mass hf_nn hf_cont hf_sol hf_kin (show 0 < T₀ / 2 by linarith)
  let f₁ : ℝ → VelSpace3 → ℝ := fun τ ↦ f (t₁ + τ)
  have hf₁_nn : ∀ τ ≥ (0 : ℝ), 0 ≤ᵐ[volume] f₁ τ :=
    fun τ hτ ↦ hf_nn (t₁ + τ) (by linarith)
  have hf₁_cont : IsContWeightedVelL1 2 f₁ := isContWeightedVelL1_shift hf_cont ht₁_pos.le
  have hf₁_sol : IsWeakHomogBoltzmannSol (sigmaFactorizedKernel γ b) (f t₁) f₁ :=
    isWeakHomogBoltzmannSol_shift hb hf₀_mom hf_cont hf_sol ht₁_pos.le
  have hf₁_kin : PreservesVelKineticEnergy (f t₁) f₁ :=
    preservesVelKineticEnergy_shift hf_kin ht₁_pos.le
  set M₀ : ℝ := ∫ v, f t₁ v
  set E₀ : ℝ := velKineticEnergy (f t₁)
  have hM₀_pos : 0 < M₀ := by
    dsimp only [M₀]
    rw [integral_eq_of_isWeakHomogBoltzmannSol hf_sol ht₁_pos.le]
    exact hf₀_mass
  have hE₀_nn : 0 ≤ E₀ := by
    dsimp only [E₀]; rw [velKineticEnergy_def]
    exact integral_nonneg_of_ae
      ((hf_nn t₁ ht₁_pos.le).mono fun v hv ↦ mul_nonneg (sq_nonneg _) hv)
  set p : ℝ := 2 + γ / 2
  obtain ⟨c_p, K_p, L_p, hc_p0, hK_p0, hL_p0, hcoll⟩ :=
    cutoff_povzner_trunc_le hb (show 2 < p by dsimp only [p]; linarith)
      (show p ≤ 2 + γ by dsimp only [p]; linarith) hM₀_pos hE₀_nn
  set T₁ : ℝ := T₀ - t₁
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith
  set C : ℝ := (K_p * T₁ + weightedVelL1Norm p (f t₁)) / c_p
  have hC0 : 0 ≤ C := div_nonneg (add_nonneg (mul_nonneg hK_p0 hT₁_pos.le)
    (weightedVelL1Norm_nonneg p (f t₁))) hc_p0.le
  have htrunc_bd : ∀ n : ℕ, ∫ τ in (0 : ℝ)..T₁, ∫ v,
      (if L_p ≤ 1 + ‖v‖ ^ 2 ∧ 1 + ‖v‖ ^ 2 ≤ 1 + (n : ℝ) then
        velPolyWeight (p + γ) v else 0) * f₁ τ v ≤ C := fun n ↦ by
    have hdiff := povzner_trunc_diff_le (Nat.cast_nonneg n) hc_p0.le (rfl : ∫ v, f t₁ v = M₀)
      (rfl : velKineticEnergy (f t₁) = E₀) hf₁_nn hf₁_cont hf₁_sol hf₁_kin
      (fun hu_nn hu_l2 hu_m hu_k ↦ hcoll (Nat.cast_nonneg n) hu_nn hu_l2 hu_m hu_k)
      le_rfl hT₁_pos.le
    have hT₁_nn : 0 ≤ ∫ v, povznerTruncWeight p (n : ℝ) (‖v‖ ^ 2) * f₁ T₁ v :=
      integral_nonneg_of_ae ((hf₁_nn T₁ hT₁_pos.le).mono fun v hv ↦
        mul_nonneg ((by linarith [sq_nonneg ‖v‖] : (0 : ℝ) ≤ 1 + ‖v‖ ^ 2).trans
          (one_add_le_povznerTruncWeight (show 2 < p by dsimp only [p]; linarith)
            (Nat.cast_nonneg n) (sq_nonneg _))) hv)
    have h0_le : (∫ v, povznerTruncWeight p (n : ℝ) (‖v‖ ^ 2) * f₁ 0 v) ≤
        weightedVelL1Norm p (f t₁) := by
      have hf₁0 : f₁ 0 = f t₁ := by dsimp only [f₁]; rw [add_zero]
      rw [hf₁0, weightedVelL1Norm_def]
      have hψ_int : Integrable
          (fun v ↦ povznerTruncWeight p (n : ℝ) (‖v‖ ^ 2) * f t₁ v) volume := by
        have hφn : IsBoundedC1Vel (povznerBoundedTest p (n : ℝ)) :=
          isBoundedC1Vel_povznerBoundedTest (Nat.cast_nonneg n)
        have h1 : Integrable (fun v ↦ povznerBoundedTest p (n : ℝ) v * f t₁ v) volume := by
          obtain ⟨Mφ, _, hMφ⟩ := hφn.2.1
          exact ((hf_cont.1 t₁ ht₁_pos.le).integrable zero_le_two).bdd_mul
            hφn.1.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hMφ v)
        have h2 : Integrable
            (fun v ↦ ((p / 2) * (1 + (n : ℝ)) ^ (p / 2 - 1) * ‖v‖ ^ 2) * f t₁ v)
            volume := by
          have h :=
            (hf_kin.2 t₁ ht₁_pos.le).1.const_mul ((p / 2) * (1 + (n : ℝ)) ^ (p / 2 - 1))
          convert h using 1; ext v; ring
        have hadd : (fun v ↦ povznerTruncWeight p (n : ℝ) (‖v‖ ^ 2) * f t₁ v) =
            fun v ↦ povznerBoundedTest p (n : ℝ) v * f t₁ v +
              ((p / 2) * (1 + (n : ℝ)) ^ (p / 2 - 1) * ‖v‖ ^ 2) * f t₁ v := by
          ext v; rw [povznerBoundedTest_def]; ring
        rw [hadd]; exact h1.add h2
      refine integral_mono_ae hψ_int ht₁_mom.integrable_abs
        ((hf_nn t₁ ht₁_pos.le).mono fun v hv ↦ ?_)
      have hle := povznerTruncWeight_le_rpow (show 2 < p by dsimp only [p]; linarith)
        (Nat.cast_nonneg n) (sq_nonneg ‖v‖)
      rw [← velPolyWeight_def p v] at hle
      dsimp only
      rw [abs_of_nonneg hv, mul_comm (f t₁ v)]
      exact mul_le_mul_of_nonneg_right hle hv
    rw [le_div_iff₀' hc_p0]
    linarith
  obtain ⟨τ₀, ⟨hτ₀_pos, hτ₀_lt⟩, hτ₀_mom⟩ :=
    exists_memWeightedVelL1_of_trunc_integral_bound
      hT₁_pos (show 0 ≤ p + γ by dsimp only [p]; linarith) hL_p0 hC0
      (fun τ hτ ↦ hf₁_nn τ hτ.1)
      (fun τ hτ ↦ (hf₁_cont.1 τ hτ.1).integrable zero_le_two)
      (fun n ↦ (continuousOn_trunc_moment (Nat.cast_nonneg n) hf₁_cont).mono
        (fun τ hτ ↦ hτ.1))
      htrunc_bd
  refine ⟨t₁ + τ₀, ⟨by linarith, by dsimp only [T₁] at hτ₀_lt; linarith⟩, ?_⟩
  exact hτ₀_mom.of_le (show 2 + γ ≤ p + γ by dsimp only [p]; linarith)

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
