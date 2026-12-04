/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.QuarticWeylLower

import PaperLib.Analysis.Fourier.CosineSeries
import PaperLib.Analysis.Sobolev.RealLine
import PaperLib.Analysis.Sobolev.RealLineH2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Sets.Opens
import TauCeti.Analysis.Fourier.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Neumann Upper Bound and Semiclassical Weyl Law for the 1D Quartic Oscillator

Completes the Dirichlet–Neumann bracketing proof of the semiclassical Weyl counting law and
eigenvalue asymptotics for the one-dimensional quartic anharmonic oscillator
`H_{m,λ} = -(2 m)⁻¹ d²/dx² + λ x⁴` on `L²(ℝ; ℂ)` (`m, λ > 0`).

Using a Neumann cosine Poincaré inequality on `H¹(ℝ)` (via even reflection and Parseval's
identity) across a uniform partition of `[-(2Λ/λ)^{1/4}, (2Λ/λ)^{1/4}]` together with potential
dominance outside that interval, we establish the matching upper bound for the spectral counting
function, squeeze it against `eventually_le_eigenvalueCount_quarticOscillator1D_div_rpow`, and
invert the counting law to obtain the Weyl eigenvalue asymptotic `E_n(m, λ) ~ C_E(m, λ) n^{4/3}`.

All results are proved under standard Lean axioms.

## Main declarations

- `MagneticSchrodinger.eventually_eigenvalueCount_quarticOscillator1D_div_rpow_le`:
  asymptotic Weyl counting upper bound `N(Λ) / Λ^{3/4} ≤ C_N(m, λ) + ε` for all sufficiently
  large `Λ`.
- `MagneticSchrodinger.tendsto_eigenvalueCount_quarticOscillator1D_div_rpow`:
  Weyl counting law `N(Λ) / Λ^{3/4} → C_N(m, λ)` as `Λ → +∞`.
- `MagneticSchrodinger.isEquivalent_quarticOscillatorEigenvalue`:
  Weyl eigenvalue asymptotic `E_n(m, λ) ~ C_E(m, λ) n^{4/3}` as `n → ∞`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace MagneticSchrodinger

/-! ### Section 1: Upper Riemann-Sum Convergence on `[-1, 1]` -/

private theorem rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = x := by
  calc (x ^ ((1 : ℝ) / 4)) ^ (4 : ℕ)
      = (x ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := by norm_cast
    _ = x ^ (((1 : ℝ) / 4) * 4) := (Real.rpow_mul hx _ _).symm
    _ = x := by norm_num

private theorem pow_four_eq_abs_pow_four (x : ℝ) : x ^ (4 : ℕ) = |x| ^ (4 : ℕ) := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hle {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      Real.sqrt y - Real.sqrt x ≤ Real.sqrt (y - x) := by
    rw [sub_le_iff_le_add]
    have hsq : (Real.sqrt (y - x) + Real.sqrt x) ^ 2 =
        y + 2 * Real.sqrt (y - x) * Real.sqrt x := by
      rw [add_sq, Real.sq_sqrt (sub_nonneg.mpr hxy), Real.sq_sqrt hx]; ring
    have hnonneg : 0 ≤ 2 * Real.sqrt (y - x) * Real.sqrt x := by positivity
    nlinarith [Real.sq_sqrt (hx.trans hxy), Real.sqrt_nonneg (y - x), Real.sqrt_nonneg x]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hle ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hb hba

private theorem abs_pow_four_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a ^ 4 - b ^ 4| ≤ 4 * |a - b| := by
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  rw [hfac, abs_mul]
  have hsum_nonneg : 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
  rw [abs_of_nonneg hsum_nonneg, mul_comm]
  have hsum_le : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 := by
    nlinarith [pow_nonneg ha0 2, pow_nonneg hb0 2]
  exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)

private def unitNode (M k : ℕ) : ℝ := -1 + 2 * (k : ℝ) / (M : ℝ)

private theorem unitNode_sub_unitNode (M j : ℕ) :
    unitNode M (j + 1) - unitNode M j = 2 / (M : ℝ) := by
  simp only [unitNode, Nat.cast_add, Nat.cast_one]; ring

private theorem unitNode_lt_succ {M : ℕ} (hM : 0 < M) (j : ℕ) :
    unitNode M j < unitNode M (j + 1) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  linarith [unitNode_sub_unitNode M j, show (0 : ℝ) < 2 / M by positivity]

private theorem unitNode_mem_Icc {M : ℕ} (hM : 0 < M) {j : ℕ} (hj : j ≤ M) :
    unitNode M j ∈ Icc (-1 : ℝ) 1 := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hj' : (j : ℝ) ≤ M := Nat.cast_le.mpr hj
  refine ⟨by simp only [unitNode]; linarith [show (0 : ℝ) ≤ 2 * (j : ℝ) / M by positivity], ?_⟩
  simp only [unitNode]
  have hdiv : 2 * (j : ℝ) / (M : ℝ) ≤ 2 := by rw [div_le_iff₀ hM']; linarith
  linarith

private def unitMinAbs (M j : ℕ) : ℝ :=
  if unitNode M j ≤ 0 ∧ 0 ≤ unitNode M (j + 1) then 0
  else min |unitNode M j| |unitNode M (j + 1)|

private theorem unitMinAbs_nonneg (M j : ℕ) : 0 ≤ unitMinAbs M j := by
  dsimp only [unitMinAbs]; split_ifs
  · exact le_rfl
  · exact le_min (abs_nonneg _) (abs_nonneg _)

private theorem unitMinAbs_le_abs (M j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (unitNode M j) (unitNode M (j + 1))) :
    unitMinAbs M j ≤ |t| := by
  dsimp only [unitMinAbs]; split_ifs with h0
  · exact abs_nonneg t
  · push Not at h0
    rcases le_or_gt (unitNode M j) 0 with hle | hgt
    · have h1 : unitNode M (j + 1) < 0 := h0 hle
      rw [abs_of_neg h1, abs_of_neg (lt_of_le_of_lt ht.2 h1)]
      exact (min_le_right _ _).trans (neg_le_neg ht.2)
    · rw [abs_of_pos hgt, abs_of_pos (lt_of_lt_of_le hgt ht.1)]
      exact (min_le_left _ _).trans ht.1

private theorem unitMinAbs_le_one {M : ℕ} (hM : 0 < M) {j : ℕ} (hj : j < M) :
    unitMinAbs M j ≤ 1 :=
  (unitMinAbs_le_abs M j ⟨le_rfl, (unitNode_lt_succ hM j).le⟩).trans
    (abs_le.mpr (unitNode_mem_Icc hM (le_of_lt hj)))

private theorem abs_sub_unitMinAbs_le (M j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (unitNode M j) (unitNode M (j + 1))) :
    |t| - unitMinAbs M j ≤ 2 / (M : ℝ) := by
  have hsub := unitNode_sub_unitNode M j
  dsimp only [unitMinAbs]; split_ifs with h0
  · rw [sub_zero, abs_le]; exact ⟨by linarith [ht.1, h0.2], by linarith [ht.2, h0.1]⟩
  · have hle1 : |t| - |unitNode M j| ≤ |t - unitNode M j| := abs_sub_abs_le_abs_sub _ _
    have hle2 : |t| - |unitNode M (j + 1)| ≤ |t - unitNode M (j + 1)| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle1
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at hle2
    rcases le_total |unitNode M j| |unitNode M (j + 1)| with hmin | hmin
    · rw [min_eq_left hmin]; linarith [ht.2]
    · rw [min_eq_right hmin]; linarith [ht.1]

private def upperRiemannSum (M : ℕ) : ℝ :=
  ∑ j ∈ Finset.range M,
    (2 / (M : ℝ)) *
      ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4)))

private theorem integral_upper_rescale :
    (∫ t in (-1 : ℝ)..1, (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (max 0 (1 - 2 * t ^ 4))) =
      ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 4) := by
  set c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc4 : c ^ 4 = 2 := rpow_quarter_pow_four (by norm_num)
  have h1c : 1 < c := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hrew : (fun t : ℝ ↦ c * Real.sqrt (max 0 (1 - 2 * t ^ 4))) =
      fun t : ℝ ↦ c * Real.sqrt (max 0 (1 - (c * t) ^ 4)) := by
    ext t; congr 3; rw [mul_pow, hc4]
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sqrt (max 0 (1 - u ^ 4))) hc_pos.ne',
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_neg_one, mul_one]
  have hcont : Continuous (fun u : ℝ ↦ Real.sqrt (max 0 (1 - u ^ 4))) := by fun_prop
  have h1 : (∫ u in (-c)..c, Real.sqrt (max 0 (1 - u ^ 4))) =
      (∫ u in (-c)..(-1), Real.sqrt (max 0 (1 - u ^ 4))) +
        ∫ u in (-1 : ℝ)..c, Real.sqrt (max 0 (1 - u ^ 4)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.continuousOn.intervalIntegrable) (hcont.continuousOn.intervalIntegrable)).symm
  have h2 : (∫ u in (-1 : ℝ)..c, Real.sqrt (max 0 (1 - u ^ 4))) =
      (∫ u in (-1 : ℝ)..1, Real.sqrt (max 0 (1 - u ^ 4))) +
        ∫ u in (1 : ℝ)..c, Real.sqrt (max 0 (1 - u ^ 4)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.continuousOn.intervalIntegrable) (hcont.continuousOn.intervalIntegrable)).symm
  have hleft : (∫ u in (-c)..(-1), Real.sqrt (max 0 (1 - u ^ 4))) = 0 := by
    rw [← intervalIntegral.integral_zero (a := -c) (b := -1) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith)] at hu
    have hu4 : 1 ≤ u ^ 4 := by
      have : 1 ≤ (-u) ^ 4 := one_le_pow₀ (by linarith [hu.2])
      linarith [show (-u) ^ 4 = u ^ 4 by ring]
    simp [max_eq_left (by linarith : 1 - u ^ 4 ≤ 0)]
  have hright : (∫ u in (1 : ℝ)..c, Real.sqrt (max 0 (1 - u ^ 4))) = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1) (b := c) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le h1c.le] at hu
    have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu.1
    simp [max_eq_left (by linarith : 1 - u ^ 4 ≤ 0)]
  rw [h1, h2, hleft, hright, zero_add, add_zero]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hu
  have hu4 : u ^ 4 ≤ 1 := by
    rw [pow_four_eq_abs_pow_four]
    exact (pow_le_pow_left₀ (abs_nonneg u) (abs_le.mpr hu) 4).trans_eq (one_pow 4)
  simp [max_eq_right (by linarith : 0 ≤ 1 - u ^ 4)]

private theorem tendsto_upperRiemannSum :
    Tendsto upperRiemannSum atTop (𝓝 (∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4))) := by
  set c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hlim : Tendsto (fun M : ℕ ↦ 2 * c * Real.sqrt (16 / (M : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto 0 |>.comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [← integral_upper_rescale]
  have hsplit : ∑ j ∈ Finset.range M,
      ∫ t in (unitNode M j)..(unitNode M (j + 1)), c * Real.sqrt (max 0 (1 - 2 * t ^ 4)) =
      ∫ t in (-1 : ℝ)..1, c * Real.sqrt (max 0 (1 - 2 * t ^ 4)) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t : ℝ ↦ c * Real.sqrt (max 0 (1 - 2 * t ^ 4))) (a := unitNode M) (n := M)
      (μ := volume) (fun k _ ↦ (Continuous.continuousOn (by fun_prop)).intervalIntegrable)
    have ha0 : unitNode M 0 = -1 := by simp [unitNode]
    have haM : unitNode M M = 1 := by
      simp only [unitNode, mul_div_cancel_right₀ _ hM'.ne']; norm_num
    rwa [ha0, haM] at h
  have hterm : ∀ j ∈ Finset.range M,
      0 ≤ (2 / (M : ℝ)) * (c * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4))) -
          (∫ t in (unitNode M j)..(unitNode M (j + 1)),
            c * Real.sqrt (max 0 (1 - 2 * t ^ 4))) ∧
        (2 / (M : ℝ)) * (c * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4))) -
            (∫ t in (unitNode M j)..(unitNode M (j + 1)),
              c * Real.sqrt (max 0 (1 - 2 * t ^ 4))) ≤
          (2 / (M : ℝ)) * (c * Real.sqrt (16 / (M : ℝ))) := by
    intro j hj
    have hjM : j < M := Finset.mem_range.mp hj
    have hlt := unitNode_lt_succ hM j
    have hlen := unitNode_sub_unitNode M j
    have hc1 := unitMinAbs_le_one hM hjM
    have hc0 : 0 ≤ unitMinAbs M j := unitMinAbs_nonneg M j
    have hconst : (2 / (M : ℝ)) * (c * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4))) =
        ∫ _ in (unitNode M j)..(unitNode M (j + 1)),
          c * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    refine ⟨intervalIntegral.integral_nonneg hlt.le fun t ht ↦ ?_, ?_⟩
    · have hpow : (unitMinAbs M j) ^ 4 ≤ t ^ 4 := by
        rw [pow_four_eq_abs_pow_four t, pow_four_eq_abs_pow_four (unitMinAbs M j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          rw [abs_of_nonneg hc0]; exact unitMinAbs_le_abs M j ht) 4
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (max_le_max_left 0 (by linarith))) hc_pos.le)
    · have hbd : ∀ t ∈ Icc (unitNode M j) (unitNode M (j + 1)),
          c * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4)) -
            c * Real.sqrt (max 0 (1 - 2 * t ^ 4)) ≤ c * Real.sqrt (16 / (M : ℝ)) := by
        intro t ht
        have habs := unitMinAbs_le_abs M j ht
        have ht1 : |t| ≤ 1 := abs_le.mpr
          ⟨(unitNode_mem_Icc hM (le_of_lt hjM)).1.trans ht.1,
            ht.2.trans (unitNode_mem_Icc hM (Nat.succ_le_of_lt hjM)).2⟩
        rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
        have hmax_diff : |max (0 : ℝ) (1 - 2 * (unitMinAbs M j) ^ 4) - max 0 (1 - 2 * t ^ 4)| ≤
            |(1 - 2 * (unitMinAbs M j) ^ 4) - (1 - 2 * t ^ 4)| := by
          simpa only [max_comm (0 : ℝ)] using
            abs_max_sub_max_le_abs (1 - 2 * (unitMinAbs M j) ^ 4) (1 - 2 * t ^ 4) 0
        calc Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4)) -
              Real.sqrt (max 0 (1 - 2 * t ^ 4))
            ≤ |Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4)) -
                Real.sqrt (max 0 (1 - 2 * t ^ 4))| := le_abs_self _
          _ ≤ Real.sqrt |max 0 (1 - 2 * (unitMinAbs M j) ^ 4) - max 0 (1 - 2 * t ^ 4)| :=
              abs_sqrt_sub_sqrt_le (le_max_left _ _) (le_max_left _ _)
          _ ≤ Real.sqrt |(1 - 2 * (unitMinAbs M j) ^ 4) - (1 - 2 * t ^ 4)| :=
              Real.sqrt_le_sqrt hmax_diff
          _ = Real.sqrt (2 * |(|t| ^ 4 - (unitMinAbs M j) ^ 4)|) := by
              congr 1; rw [pow_four_eq_abs_pow_four t]
              rw [show (1 - 2 * (unitMinAbs M j) ^ 4) - (1 - 2 * |t| ^ 4) =
                2 * (|t| ^ 4 - (unitMinAbs M j) ^ 4) by ring, abs_mul, abs_of_pos two_pos]
          _ ≤ Real.sqrt (2 * (4 * abs (|t| - unitMinAbs M j))) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
                (abs_pow_four_sub_le (abs_nonneg t) ht1 hc0 hc1) two_pos.le)
          _ ≤ Real.sqrt (16 / (M : ℝ)) := Real.sqrt_le_sqrt (by
              rw [abs_of_nonneg (sub_nonneg.mpr habs)]
              calc 2 * (4 * (|t| - unitMinAbs M j))
                  ≤ 2 * (4 * (2 / (M : ℝ))) := by linarith [abs_sub_unitMinAbs_le M j ht]
                _ = 16 / (M : ℝ) := by ring)
      calc ∫ t in (unitNode M j)..(unitNode M (j + 1)),
              (c * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4)) -
                c * Real.sqrt (max 0 (1 - 2 * t ^ 4)))
          ≤ ∫ _ in (unitNode M j)..(unitNode M (j + 1)), c * Real.sqrt (16 / (M : ℝ)) :=
            intervalIntegral.integral_mono_on hlt.le
              (intervalIntegrable_const.sub
                (Continuous.continuousOn (by fun_prop)).intervalIntegrable)
              intervalIntegrable_const hbd
        _ = (2 / (M : ℝ)) * (c * Real.sqrt (16 / (M : ℝ))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
  have h1 : 0 ≤ upperRiemannSum M - (∫ t in (-1 : ℝ)..1,
      c * Real.sqrt (max 0 (1 - 2 * t ^ 4))) := by
    rw [← hsplit, upperRiemannSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun j hj ↦ (hterm j hj).1
  have h2 : upperRiemannSum M - (∫ t in (-1 : ℝ)..1, c * Real.sqrt (max 0 (1 - 2 * t ^ 4))) ≤
      2 * c * Real.sqrt (16 / (M : ℝ)) := by
    rw [← hsplit, upperRiemannSum, ← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.range M,
            ((2 / (M : ℝ)) * (c * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4))) -
              (∫ t in (unitNode M j)..(unitNode M (j + 1)),
                c * Real.sqrt (max 0 (1 - 2 * t ^ 4))))
        ≤ ∑ _ ∈ Finset.range M, (2 / (M : ℝ)) * (c * Real.sqrt (16 / (M : ℝ))) :=
          Finset.sum_le_sum fun j hj ↦ (hterm j hj).2
      _ = 2 * c * Real.sqrt (16 / (M : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            mul_div_cancel₀ _ hM'.ne', mul_assoc]
  rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2

/-! ### Section 2: Neumann Cosine Poincaré Inequality and Counting Upper Bound -/

private theorem ae_of_ae_restrict_top {p : ℝ → Prop}
    (h : ∀ᵐ x ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ), p x) :
    ∀ᵐ x ∂volume, p x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem memLp_of_memLp_restrict_top {f : ℝ → ℝ} {p : ℝ≥0∞}
    (h : MemLp f p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    MemLp f p volume := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem integrable_of_integrable_restrict_top {f : ℝ → ℝ}
    (h : Integrable f (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :
    Integrable f volume := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem neumannCosinePoincare_W1p {a b : ℝ} (hab : a < b) (K : ℕ)
    (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (horth : ∀ k : ℕ, k < K →
      ∫ x in a..b,
        TauCeti.W1p.realLineEval w x * Real.cos (Real.pi * k * (x - a) / (b - a)) = 0) :
    ((Real.pi * K) / (b - a)) ^ 2 * ∫ x in a..b, (TauCeti.W1p.realLineEval w x) ^ 2 ≤
      ∫ x in a..b, ((TauCeti.h1DerivL w : ℝ → ℝ) x) ^ 2 := by
  have hab' : 2 * a - b < b := by linarith
  have hlen' : b - (2 * a - b) = 2 * (b - a) := by ring
  let f : ℝ → ℝ := TauCeti.W1p.realLineEval w
  let f' : ℝ → ℝ := (TauCeti.h1DerivL w : ℝ → ℝ)
  let F : ℝ → ℂ := TauCeti.evenExtension a f
  let F' : ℝ → ℂ := fun x ↦ if a < x then (f' x : ℂ) else -((f' (2 * a - x) : ℂ))
  have hf_memLp : MemLp f 2 (volume.restrict (Ioc a b)) :=
    ((memLp_of_memLp_restrict_top (Lp.memLp (TauCeti.W1p.value w))).restrict (Ioc a b)).ae_eq
      (ae_restrict_of_ae (TauCeti.W1p.value_ae_eq_realLineEval w))
  have hf'_memLp : MemLp f' 2 (volume.restrict (Ioc a b)) :=
    (Lp.memLp (TauCeti.h1DerivL w)).restrict (Ioc a b)
  have hset1 : Ioi a ∩ Ioc (2 * a - b) b = Ioc a b := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
  have hset2 : (Ioi a)ᶜ ∩ Ioc (2 * a - b) b = Ioc (2 * a - b) a := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  have hmp : MeasurePreserving (fun x ↦ 2 * a - x) (volume.restrict (Ioc (2 * a - b) a))
      (volume.restrict (Ico a b)) := by
    have := ((volume : Measure ℝ).measurePreserving_sub_left (2 * a)).restrict_preimage
      (measurableSet_Ico (a := a) (b := b))
    rwa [preimage_const_sub_Ico, show 2 * a - a = a by ring] at this
  have hF_memLp : MemLp F 2 (volume.restrict (Ioc (2 * a - b) b)) := by
    change MemLp (TauCeti.evenExtension a f) 2 (volume.restrict (Ioc (2 * a - b) b))
    rw [TauCeti.evenExtension_def]
    refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
    · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]; exact hf_memLp.ofReal
    · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
      have hg' : MemLp f 2 (volume.restrict (Ico a b)) := by
        rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact hg'.ofReal.comp_measurePreserving hmp
  have hF'_memLp : MemLp F' 2 (volume.restrict (Ioc (2 * a - b) b)) := by
    have hrew : F' = (Ioi a).piecewise (fun x ↦ (f' x : ℂ))
        (fun x ↦ -((f' (2 * a - x) : ℂ))) := by
      ext x; by_cases hx : a < x <;> simp [F', Set.piecewise, hx]
    rw [hrew]
    refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
    · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]; exact hf'_memLp.ofReal
    · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
      have hg' : MemLp f' 2 (volume.restrict (Ico a b)) := by
        rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact (hg'.ofReal.comp_measurePreserving hmp).neg
  have hF'_int : IntervalIntegrable F' volume (2 * a - b) b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab'.le).2 (hF'_memLp.integrable one_le_two)
  have hF_ftc : ∀ x y : ℝ, x ∈ Icc (2 * a - b) b → y ∈ Icc (2 * a - b) b →
      F y - F x = ∫ t in x..y, F' t := by
    have hright : ∀ u v : ℝ, a ≤ u → a ≤ v → F v - F u = ∫ t in u..v, F' t := by
      intro u v hu hv
      have heq_u : F u = (f u : ℂ) := by
        rcases eq_or_lt_of_le hu with rfl | hgt
        · dsimp only [F]; rw [TauCeti.evenExtension_of_le le_rfl]; ring_nf
        · exact TauCeti.evenExtension_of_lt hgt
      have heq_v : F v = (f v : ℂ) := by
        rcases eq_or_lt_of_le hv with rfl | hgt
        · dsimp only [F]; rw [TauCeti.evenExtension_of_le le_rfl]; ring_nf
        · exact TauCeti.evenExtension_of_lt hgt
      rw [heq_u, heq_v, ← Complex.ofReal_sub,
        TauCeti.W1p.realLineEval_sub_eq_integral_h1DerivL w u v, ← intervalIntegral.integral_ofReal]
      have hae_ne_a : ∀ᵐ t : ℝ ∂volume, t ≠ a := by rw [ae_iff]; simp
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne_a] with t hta ht
      have hgt : a < t := by
        rcases uIoc_subset_uIcc ht with ⟨h1, _⟩
        rcases le_total u v with huv | hvu
        · rw [min_eq_left huv] at h1; exact lt_of_le_of_ne (hu.trans h1) hta.symm
        · rw [min_eq_right hvu] at h1; exact lt_of_le_of_ne (hv.trans h1) hta.symm
      simp [F', f', hgt]
    have hleft : ∀ u v : ℝ, u ≤ a → v ≤ a → F v - F u = ∫ t in u..v, F' t := by
      intro u v hu hv
      dsimp only [F]
      rw [TauCeti.evenExtension_of_le hu, TauCeti.evenExtension_of_le hv, ← Complex.ofReal_sub,
        TauCeti.W1p.realLineEval_sub_eq_integral_h1DerivL w (2 * a - u) (2 * a - v),
        ← intervalIntegral.integral_ofReal]
      change (∫ x in (2 * a - u)..(2 * a - v), (f' x : ℂ)) = ∫ t in u..v, F' t
      rw [← intervalIntegral.integral_comp_sub_left (fun t ↦ (f' t : ℂ)) (2 * a),
        intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have hlt : ¬ a < t := by
        rcases uIoc_subset_uIcc ht with ⟨_, h2⟩
        rcases le_total u v with huv | hvu
        · rw [max_eq_right huv] at h2; exact not_lt_of_ge (h2.trans hv)
        · rw [max_eq_left hvu] at h2; exact not_lt_of_ge (h2.trans hu)
      simp [F', f', hlt]
    intro x y hx hy
    rcases le_total x a with hxa | hax <;> rcases le_total y a with hya | hay
    · exact hleft x y hxa hya
    · have hi1 : IntervalIntegrable F' volume x a :=
        hF'_int.mono_set (by
          rw [uIcc_of_le hxa, uIcc_of_le hab'.le]; exact Icc_subset_Icc hx.1 hab.le)
      have hi2 : IntervalIntegrable F' volume a y :=
        hF'_int.mono_set (by
          rw [uIcc_of_le hay, uIcc_of_le hab'.le]; exact Icc_subset_Icc (by linarith) hy.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        ← hleft x a hxa le_rfl, ← hright a y le_rfl hay]; ring
    · have hi1 : IntervalIntegrable F' volume x a :=
        hF'_int.mono_set (by
          rw [uIcc_of_ge hax, uIcc_of_le hab'.le]; exact Icc_subset_Icc (by linarith) hx.2)
      have hi2 : IntervalIntegrable F' volume a y :=
        hF'_int.mono_set (by
          rw [uIcc_of_ge hya, uIcc_of_le hab'.le]; exact Icc_subset_Icc hy.1 hab.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        ← hright x a hax le_rfl, ← hleft a y le_rfl hya]; ring
    · exact hright x y hax hay
  have hF_ac : AbsolutelyContinuousOnInterval F (2 * a - b) b := by
    have hbase : (2 * a - b) ∈ uIcc (2 * a - b) b := by
      rw [uIcc_of_le hab'.le]; exact ⟨le_rfl, hab'.le⟩
    have hI := hF'_int.absolutelyContinuousOnInterval_intervalIntegral' hbase
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ F (2 * a - b)) (2 * a - b) b :=
      (LipschitzWith.const (F (2 * a - b))).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hc.add hI).congr fun t ht ↦ ?_
    rw [uIcc_of_le hab'.le] at ht
    simp only [Pi.add_apply]
    rw [← hF_ftc (2 * a - b) t ⟨le_rfl, hab'.le⟩ ht]; ring
  have hF_deriv : ∀ᵐ t, t ∈ uIoc (2 * a - b) b → HasDerivAt F (F' t) t := by
    have hbase : (2 * a - b) ∈ uIcc (2 * a - b) b := by
      rw [uIcc_of_le hab'.le]; exact ⟨le_rfl, hab'.le⟩
    have h0 := hF'_int.ae_hasDerivAt_integral
    have hae_ne_b : ∀ᵐ t : ℝ ∂volume, t ≠ b := by rw [ae_iff]; simp
    filter_upwards [h0, hae_ne_b] with t ht htb hmem
    have hdt : HasDerivAt (fun x ↦ ∫ v in (2 * a - b)..x, F' v) (F' t) t :=
      ht (uIoc_subset_uIcc hmem) (2 * a - b) hbase
    rw [uIoc_of_le hab'.le] at hmem
    have htb_lt : t < b := lt_of_le_of_ne hmem.2 htb
    refine (hdt.const_add (F (2 * a - b))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 htb_lt] with s hs
    rw [← hF_ftc (2 * a - b) s ⟨le_rfl, hab'.le⟩ ⟨hs.1.le, hs.2.le⟩]; ring
  have hF_closed : F (2 * a - b) = F b := by
    dsimp only [F]
    rw [TauCeti.evenExtension_of_le (by linarith), TauCeti.evenExtension_of_lt hab]; ring_nf
  have hF_int_sq : ∫ x in (2 * a - b)..b, ‖F x‖ ^ 2 = 2 * ∫ x in a..b, (f x) ^ 2 := by
    have hiL : IntervalIntegrable (fun x : ℝ ↦ ‖F x‖ ^ 2) volume (2 * a - b) a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hF_memLp.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hab.le)
          le_rfl)).norm.integrable_sq
    have hiR : IntervalIntegrable (fun x : ℝ ↦ ‖F x‖ ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
        (hF_memLp.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left (by linarith))
          le_rfl)).norm.integrable_sq
    have hR : ∫ x in a..b, ‖F x‖ ^ 2 = ∫ x in a..b, (f x) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hab.le]; filter_upwards with x hx
      dsimp only [F]
      rw [TauCeti.evenExtension_of_lt hx.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hL : ∫ x in (2 * a - b)..a, ‖F x‖ ^ 2 = ∫ x in a..b, (f x) ^ 2 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ (f x) ^ 2)
        (a := 2 * a - b) (b := a) (2 * a)
      simp only [show 2 * a - (2 * a - b) = b by ring, show 2 * a - a = a by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith)] at hx
      dsimp only [F]
      rw [TauCeti.evenExtension_of_le hx.2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR, hL, hR]; ring
  have hF'_int_sq : ∫ x in (2 * a - b)..b, ‖F' x‖ ^ 2 = 2 * ∫ x in a..b, (f' x) ^ 2 := by
    have hiL : IntervalIntegrable (fun x : ℝ ↦ ‖F' x‖ ^ 2) volume (2 * a - b) a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hF'_memLp.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hab.le)
          le_rfl)).norm.integrable_sq
    have hiR : IntervalIntegrable (fun x : ℝ ↦ ‖F' x‖ ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
        (hF'_memLp.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left (by linarith))
          le_rfl)).norm.integrable_sq
    have hR : ∫ x in a..b, ‖F' x‖ ^ 2 = ∫ x in a..b, (f' x) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hab.le]; filter_upwards with x hx; simp [F', hx.1, sq_abs]
    have hL : ∫ x in (2 * a - b)..a, ‖F' x‖ ^ 2 = ∫ x in a..b, (f' x) ^ 2 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ (f' x) ^ 2)
        (a := 2 * a - b) (b := a) (2 * a)
      simp only [show 2 * a - (2 * a - b) = b by ring, show 2 * a - a = a by ring] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (by linarith)]; filter_upwards with x hx
      have hnot : ¬ a < x := not_lt_of_ge hx.2
      simp [F', hnot, sq_abs]
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR, hL, hR]; ring
  have hcoeff_zero : ∀ n : ℤ, n.natAbs < K → fourierCoeffOn hab' F n = 0 := by
    intro n hn
    rw [fourierCoeffOn_eq_integral]; simp only [smul_eq_mul]
    have hgi : IntervalIntegrable (fun x : ℝ ↦ (f x : ℂ)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
        (hf_memLp.ofReal.integrable one_le_two)
    have hgi' : IntervalIntegrable (fun x : ℝ ↦ (f (2 * a - x) : ℂ)) volume (2 * a - b) a := by
      simpa [show 2 * a - a = a by ring] using (hgi.comp_sub_left (2 * a)).symm
    let E_n : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle (b - (2 * a - b)))
    have hEc : Continuous E_n := (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
    have hint1 : IntervalIntegrable (fun y ↦ E_n y * (f y : ℂ)) volume a b :=
      hgi.continuousOn_mul hEc.continuousOn
    have hint2 : IntervalIntegrable (fun y ↦ E_n (2 * a - y) * (f y : ℂ)) volume a b :=
      hgi.continuousOn_mul (hEc.comp (continuous_const.sub continuous_id)).continuousOn
    have hintL : IntervalIntegrable (fun x ↦ E_n x * F x) volume (2 * a - b) a := by
      refine (hgi'.continuousOn_mul hEc.continuousOn).congr_ae ?_
      rw [uIoc_of_le (by linarith)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp only [F]; rw [TauCeti.evenExtension_of_le hx.2]
    have hintR : IntervalIntegrable (fun x ↦ E_n x * F x) volume a b := by
      refine hint1.congr_ae ?_
      rw [uIoc_of_le hab.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp only [F]; rw [TauCeti.evenExtension_of_lt hx.1]
    have hfold : ∫ x in (2 * a - b)..b, E_n x * F x =
        ∫ y in a..b, (E_n y + E_n (2 * a - y)) * (f y : ℂ) := by
      have hleft_int : ∫ x in (2 * a - b)..a, E_n x * F x =
          ∫ y in a..b, E_n (2 * a - y) * (f y : ℂ) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun x ↦ E_n (2 * a - x) * (f x : ℂ)) (a := 2 * a - b) (b := a) (2 * a)
        simp only [show 2 * a - (2 * a - b) = b by ring, show 2 * a - a = a by ring,
          sub_sub_cancel] at hsub
        rw [← hsub]; refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by linarith)] at hx; dsimp only [F]; rw [TauCeti.evenExtension_of_le hx.2]
      have hright_int : ∫ x in a..b, E_n x * F x = ∫ y in a..b, E_n y * (f y : ℂ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hab.le]; filter_upwards with x hx
        dsimp only [F]; rw [TauCeti.evenExtension_of_lt hx.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft_int, hright_int,
        ← intervalIntegral.integral_add hint2 hint1]
      congr 1 with y; ring
    have hreflect : ∀ y : ℝ, (E_n y + E_n (2 * a - y)) * (f y : ℂ) =
        2 * Complex.exp (-(Real.pi * Complex.I * n * a / (b - a))) *
          ((f y * Real.cos (Real.pi * (n.natAbs : ℕ) * (y - a) / (b - a)) : ℝ) : ℂ) := by
      intro y
      have hba : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
      set C : ℂ := -(Real.pi * Complex.I * n * a / (b - a))
      set Y : ℂ := ((n * Real.pi * (y - a) / (b - a) : ℝ) : ℂ)
      have hcos_eq : Real.cos (Real.pi * (n.natAbs : ℕ) * (y - a) / (b - a)) =
          Real.cos (n * Real.pi * (y - a) / (b - a)) := by
        rcases n with k | k
        · simp [mul_comm]
        · have : (((k + 1 : ℕ) : ℝ)) = -((Int.negSucc k : ℤ) : ℝ) := by
            simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring
          rw [Int.natAbs_negSucc, this,
            show Real.pi * -((Int.negSucc k : ℤ) : ℝ) * (y - a) / (b - a) =
              -((Int.negSucc k : ℤ) * Real.pi * (y - a) / (b - a)) by ring, Real.cos_neg]
      rw [hcos_eq]
      have hsum_exp : E_n y + E_n (2 * a - y) = 2 * Complex.exp C * Complex.cos Y := by
        have hrhs : 2 * Complex.exp C * ((Complex.exp (Y * Complex.I) +
          Complex.exp (-Y * Complex.I)) / 2) =
            Complex.exp (C + -Y * Complex.I) + Complex.exp (C + Y * Complex.I) := by
          rw [Complex.exp_add, Complex.exp_add]; ring
        rw [Complex.cos, hrhs]
        dsimp only [E_n]
        rw [fourier_coe_apply, fourier_coe_apply]
        congr 1 <;> congr 1 <;>
        · dsimp only [C, Y]; push_cast
          rw [show (b : ℂ) - (2 * a - b) = 2 * (b - a) by ring]; field_simp; ring
      rw [Complex.ofReal_mul, Complex.ofReal_cos]
      change (E_n y + E_n (2 * a - y)) * (f y : ℂ) = 2 * Complex.exp C * ((f y : ℂ) * Complex.cos Y)
      rw [hsum_exp]; ring
    rw [hfold]; simp_rw [hreflect]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, horth n.natAbs hn]
    simp
  have hsum_F :=
    (hasSum_sq_fourierCoeffOn hab' hF_memLp).mul_left (((Real.pi * K) / (b - a)) ^ 2)
  have hsum_F' :=
    TauCeti.hasSum_sq_frequency_mul_sq_fourierCoeffOn hab' hF_ac hF_deriv hF_closed hF'_memLp
  have hle_sum : ((Real.pi * K) / (b - a)) ^ 2 *
      ((b - (2 * a - b))⁻¹ • ∫ x in (2 * a - b)..b, ‖F x‖ ^ 2) ≤
      (b - (2 * a - b))⁻¹ * ∫ t in (2 * a - b)..b, ‖F' t‖ ^ 2 := by
    refine hasSum_le (fun n ↦ ?_) hsum_F hsum_F'
    by_cases hn : n.natAbs < K
    · simp [hcoeff_zero n hn]
    · push Not at hn
      have hK_le : (K : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_le.mpr hn
      have hfreq : ((Real.pi * K) / (b - a)) ^ 2 ≤
        (2 * Real.pi * (n : ℝ) / (b - (2 * a - b))) ^ 2 := by
        have hrew : (2 * Real.pi * (n : ℝ) / (b - (2 * a - b))) ^ 2 =
            ((Real.pi * (n.natAbs : ℝ)) / (b - a)) ^ 2 := by
          have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
          have hn_sq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
            rw [← sq_abs (n : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [hlen', show (2 * Real.pi * (n : ℝ) / (2 * (b - a))) ^ 2 =
            (Real.pi / (b - a)) ^ 2 * (n : ℝ) ^ 2 by field_simp, hn_sq]
          ring
        rw [hrew]; gcongr
      exact mul_le_mul_of_nonneg_right hfreq (sq_nonneg _)
  rw [hlen', smul_eq_mul, hF_int_sq, hF'_int_sq] at hle_sum
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsimp1 : (2 * (b - a))⁻¹ * (2 * ∫ x in a..b, (f x) ^ 2) =
      (b - a)⁻¹ * ∫ x in a..b, (f x) ^ 2 := by field_simp
  have hsimp2 : (2 * (b - a))⁻¹ * (2 * ∫ x in a..b, (f' x) ^ 2) =
      (b - a)⁻¹ * ∫ x in a..b, (f' x) ^ 2 := by field_simp
  rw [hsimp1, hsimp2] at hle_sum
  calc ((Real.pi * K) / (b - a)) ^ 2 * ∫ x in a..b, (f x) ^ 2
      = (b - a) * (((Real.pi * K) / (b - a)) ^ 2 * ((b - a)⁻¹ * ∫ x in a..b, (f x) ^ 2)) := by
        field_simp
    _ ≤ (b - a) * ((b - a)⁻¹ * ∫ x in a..b, (f' x) ^ 2) :=
        mul_le_mul_of_nonneg_left hle_sum hba.le
    _ = ∫ x in a..b, (f' x) ^ 2 := by field_simp

private def neumannModeCount (m lam Λ : ℝ) (M j : ℕ) : ℝ :=
  ((2 * (2 * Λ / lam) ^ ((1 : ℝ) / 4) / (M : ℝ)) / Real.pi) *
    Real.sqrt (max 0 (2 * m * (Λ - lam * ((2 * Λ / lam) ^ ((1 : ℝ) / 4) * unitMinAbs M j) ^ 4)))

private theorem neumann_mode_freq_lb {m h Vmin Λ : ℝ} (hm : 0 < m) (hh : 0 < h) :
    Λ ≤ (2 * m)⁻¹ * ((Real.pi *
      ((Nat.floor ((h / Real.pi) * Real.sqrt (max 0 (2 * m * (Λ - Vmin)))) + 1 : ℕ))) / h) ^ 2 +
      Vmin := by
  set K : ℕ := Nat.floor ((h / Real.pi) * Real.sqrt (max 0 (2 * m * (Λ - Vmin)))) + 1
  rcases le_total Λ Vmin with hV | hV
  · have hnonneg : 0 ≤ (2 * m)⁻¹ * ((Real.pi * (K : ℝ)) / h) ^ 2 := by positivity
    linarith
  · have hgt : (h / Real.pi) * Real.sqrt (2 * m * (Λ - Vmin)) < (K : ℝ) := by
      have hmax : max 0 (2 * m * (Λ - Vmin)) = 2 * m * (Λ - Vmin) := max_eq_right (by positivity)
      dsimp only [K]; rw [hmax]; push_cast
      exact Nat.lt_floor_add_one _
    have hsq : 2 * m * (Λ - Vmin) ≤ ((Real.pi * (K : ℝ)) / h) ^ 2 := by
      have h1 : Real.sqrt (2 * m * (Λ - Vmin)) ≤ (Real.pi * (K : ℝ)) / h := by
        rw [le_div_iff₀ hh]
        rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos] at hgt
        linarith [mul_comm (Real.pi * (K : ℝ)) h, mul_comm Real.pi (K : ℝ)]
      calc 2 * m * (Λ - Vmin) = (Real.sqrt (2 * m * (Λ - Vmin))) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ ((Real.pi * (K : ℝ)) / h) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have : Λ - Vmin ≤ (2 * m)⁻¹ * ((Real.pi * (K : ℝ)) / h) ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    linarith

private theorem integrable_quartic_norm_sq (u : QuarticW12) :
    Integrable (fun x : ℝ ↦ x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) volume :=
  (Lp.memLp (QuarticW12.quarticWeight u)).norm.integrable_sq.congr (by
    filter_upwards [QuarticW12.quarticWeight_ae u] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), mul_pow]
    ring)

private theorem integrable_complexGrad_norm_sq (u : QuarticW12) :
    Integrable (fun x : ℝ ↦
      ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
        ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2) volume := by
  have h1 : Integrable (fun x : ℝ ↦
      ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2) volume :=
    (integrable_of_integrable_restrict_top
      (Lp.memLp (ComplexW12.reGrad (QuarticW12.toComplexW12 u))).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have h2 : Integrable (fun x : ℝ ↦
      ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2) volume :=
    (integrable_of_integrable_restrict_top
      (Lp.memLp (ComplexW12.imGrad (QuarticW12.toComplexW12 u))).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  exact h1.add h2

private theorem neumann_upper_bound {m lam Λ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hΛ : 0 < Λ)
    {M : ℕ} (hM : 0 < M) :
    eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ ≤
      ∑ j ∈ Finset.range M, (Nat.floor (neumannModeCount m lam Λ M j) + 1) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set R : ℝ := (2 * Λ / lam) ^ ((1 : ℝ) / 4)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR4 : lam * R ^ 4 = 2 * Λ := by
    rw [rpow_quarter_pow_four (by positivity), mul_div_cancel₀ _ hlam.ne']
  set h : ℝ := 2 * R / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  let a : ℕ → ℝ := fun j ↦ R * unitNode M j
  have ha_sub : ∀ j : ℕ, a (j + 1) - a j = h := fun j ↦ by
    dsimp only [a, h]; rw [← mul_sub, unitNode_sub_unitNode]; ring
  have ha_lt : ∀ j : ℕ, a j < a (j + 1) := fun j ↦ by linarith [ha_sub j]
  let Vmin : Fin M → ℝ := fun j ↦ lam * (R * unitMinAbs M j.1) ^ 4
  let K : Fin M → ℕ := fun j ↦ Nat.floor (neumannModeCount m lam Λ M j.1) + 1
  let Idx := Σ j : Fin M, Fin (K j)
  let eIdx := Fintype.equivFin Idx
  let L_coord : Idx → QuarticW12 →ₗ[ℂ] ℂ := fun p ↦
    { toFun := fun u ↦ ∫ x in (a p.1.1)..(a (p.1.1 + 1)),
        QuarticW12.toLp u x * (Real.cos (Real.pi * (p.2.1 : ℕ) * (x - a p.1.1) / h) : ℂ)
      map_add' := fun u v ↦ by
        have hcos_cont : Continuous (fun x : ℝ ↦
            (Real.cos (Real.pi * (p.2.1 : ℕ) * (x - a p.1.1) / h) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_cos.comp (by fun_prop))
        have hfin : IsFiniteMeasure (volume.restrict (Ioc (a p.1.1) (a (p.1.1 + 1)))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hu := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_lt p.1.1).le).2
          (((Lp.memLp (QuarticW12.toLp u)).restrict
            (Ioc (a p.1.1) (a (p.1.1 + 1)))).integrable one_le_two)).mul_continuousOn
          hcos_cont.continuousOn
        have hv := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_lt p.1.1).le).2
          (((Lp.memLp (QuarticW12.toLp v)).restrict
            (Ioc (a p.1.1) (a (p.1.1 + 1)))).integrable one_le_two)).mul_continuousOn
          hcos_cont.continuousOn
        rw [← intervalIntegral.integral_add hu hv]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (QuarticW12.toLp u) (QuarticW12.toLp v)] with x hx _
        rw [QuarticW12.toLp.map_add, hx, Pi.add_apply, add_mul]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (QuarticW12.toLp u)] with x hx _
        rw [QuarticW12.toLp.map_smul, hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  let L : QuarticW12 →ₗ[ℂ] (Fin (Fintype.card Idx) → ℂ) :=
    { toFun := fun u i ↦ L_coord (eIdx.symm i) u
      map_add' := fun u v ↦ by ext i; exact (L_coord (eIdx.symm i)).map_add u v
      map_smul' := fun c u ↦ by ext i; exact (L_coord (eIdx.symm i)).map_smul c u }
  have hL : ∀ u ∈ LinearMap.ker L,
      Λ * ‖QuarticW12.toLp u‖ ^ 2 ≤ (quarticForm m lam u u).re := by
    intro u hu; rw [LinearMap.mem_ker] at hu
    let ure := (QuarticW12.toComplexW12 u).re
    let uim := (QuarticW12.toComplexW12 u).im
    have hu_ae : (QuarticW12.toLp u : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ (TauCeti.W1p.realLineEval ure x : ℂ) +
          Complex.I * (TauCeti.W1p.realLineEval uim x : ℂ) := by
      have h1 := QuarticW12.toLp_apply_ae u
      have h2 := ae_of_ae_restrict_top (ComplexW12.toLp_apply_ae (QuarticW12.toComplexW12 u))
      filter_upwards [h1, h2, TauCeti.W1p.value_ae_eq_realLineEval ure,
        TauCeti.W1p.value_ae_eq_realLineEval uim] with x hx1 hx2 hre him
      rw [hx1, hx2, ComplexW12.rePart_apply, ComplexW12.imPart_apply]
      dsimp only [ure, uim] at hre him
      rw [hre, him]
    have horth_re_im : ∀ (j : Fin M) (k : ℕ), k < K j →
        (∫ x in (a j.1)..(a (j.1 + 1)),
          TauCeti.W1p.realLineEval ure x * Real.cos (Real.pi * k * (x - a j.1) / (a (j.1 +
            1) - a j.1)) = 0) ∧
        (∫ x in (a j.1)..(a (j.1 + 1)),
          TauCeti.W1p.realLineEval uim x * Real.cos (Real.pi * k * (x - a j.1) / (a (j.1 +
            1) - a j.1)) = 0) := by
      intro j k hk
      have hcoord : L_coord ⟨j, ⟨k, hk⟩⟩ u = 0 := by
        simpa [L] using congr_fun hu (eIdx ⟨j, ⟨k, hk⟩⟩)
      dsimp only [L_coord, LinearMap.coe_mk, AddHom.coe_mk] at hcoord
      have hcongr : ∫ x in (a j.1)..(a (j.1 + 1)),
          QuarticW12.toLp u x * (Real.cos (Real.pi * (k : ℕ) * (x - a j.1) / h) : ℂ) =
          ((∫ x in (a j.1)..(a (j.1 + 1)),
            TauCeti.W1p.realLineEval ure x * Real.cos (Real.pi * k * (x - a j.1) / (a (j.1 +
              1) - a j.1)) : ℝ) : ℂ) +
            Complex.I * ((∫ x in (a j.1)..(a (j.1 + 1)),
            TauCeti.W1p.realLineEval uim x * Real.cos (Real.pi * k * (x - a j.1) / (a (j.1 +
              1) - a j.1)) : ℝ) : ℂ) := by
        have h1c : IntervalIntegrable (fun x : ℝ ↦
            ((TauCeti.W1p.realLineEval ure x * Real.cos (Real.pi * k * (x - a j.1) / (a (j.1 +
              1) - a j.1)) : ℝ) : ℂ))
            volume (a j.1) (a (j.1 + 1)) :=
          (Complex.continuous_ofReal.comp ((TauCeti.W1p.continuous_realLineEval ure).mul
            (Real.continuous_cos.comp (by fun_prop)))).intervalIntegrable _ _
        have h2c : IntervalIntegrable (fun x : ℝ ↦
            ((TauCeti.W1p.realLineEval uim x * Real.cos (Real.pi * k * (x - a j.1) / (a (j.1 +
              1) - a j.1)) : ℝ) : ℂ))
            volume (a j.1) (a (j.1 + 1)) :=
          (Complex.continuous_ofReal.comp ((TauCeti.W1p.continuous_realLineEval uim).mul
            (Real.continuous_cos.comp (by fun_prop)))).intervalIntegrable _ _
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add h1c (h2c.const_mul Complex.I)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hu_ae] with x hx _; rw [hx, ha_sub]; push_cast; ring
      rw [hcongr] at hcoord
      have hre0 := congrArg Complex.re hcoord
      have him0 := congrArg Complex.im hcoord
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re,
        Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre0 him0
      exact ⟨hre0, him0⟩
    have hcell : ∀ j : Fin M,
        Λ * ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2 ≤
          ((2 * m)⁻¹ * ∫ x in (a j.1)..(a (j.1 + 1)),
            (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
              ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2)) +
          (lam * ∫ x in (a j.1)..(a (j.1 + 1)), x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) := by
      intro j
      have hpoinc_re := neumannCosinePoincare_W1p (ha_lt j.1) (K j) ure
        (fun k hk ↦ (horth_re_im j k hk).1)
      have hpoinc_im := neumannCosinePoincare_W1p (ha_lt j.1) (K j) uim
        (fun k hk ↦ (horth_re_im j k hk).2)
      rw [ha_sub] at hpoinc_re hpoinc_im
      have hfreq_lb : Λ ≤ (2 * m)⁻¹ * ((Real.pi * (K j)) / h) ^ 2 + Vmin j :=
        neumann_mode_freq_lb hm hh_pos
      have hval_eq : ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2 =
          (∫ x in (a j.1)..(a (j.1 + 1)), (TauCeti.W1p.realLineEval ure x) ^ 2) +
            ∫ x in (a j.1)..(a (j.1 + 1)), (TauCeti.W1p.realLineEval uim x) ^ 2 := by
        have hcre : Continuous fun x : ℝ ↦ (TauCeti.W1p.realLineEval ure x) ^ 2 :=
          (TauCeti.W1p.continuous_realLineEval ure).pow 2
        have hcim : Continuous fun x : ℝ ↦ (TauCeti.W1p.realLineEval uim x) ^ 2 :=
          (TauCeti.W1p.continuous_realLineEval uim).pow 2
        rw [← intervalIntegral.integral_add (hcre.intervalIntegrable _ _)
          (hcim.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hu_ae] with x hx _
        rw [hx, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hder_eq : ∫ x in (a j.1)..(a (j.1 + 1)),
          (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
            ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2) =
          (∫ x in (a j.1)..(a (j.1 + 1)), ((TauCeti.h1DerivL ure : ℝ → ℝ) x) ^ 2) +
            ∫ x in (a j.1)..(a (j.1 + 1)), ((TauCeti.h1DerivL uim : ℝ → ℝ) x) ^ 2 := by
        have h1 : IntervalIntegrable (fun x : ℝ ↦ ((TauCeti.h1DerivL ure : ℝ → ℝ) x) ^ 2)
            volume (a j.1) (a (j.1 + 1)) :=
          ((Lp.memLp (TauCeti.h1DerivL ure)).norm.integrable_sq.congr
            (Filter.Eventually.of_forall fun x ↦ by simp)).intervalIntegrable
        have h2 : IntervalIntegrable (fun x : ℝ ↦ ((TauCeti.h1DerivL uim : ℝ → ℝ) x) ^ 2)
            volume (a j.1) (a (j.1 + 1)) :=
          ((Lp.memLp (TauCeti.h1DerivL uim)).norm.integrable_sq.congr
            (Filter.Eventually.of_forall fun x ↦ by simp)).intervalIntegrable
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with x _
        rw [ComplexW12.reGrad_apply, ComplexW12.imGrad_apply, TauCeti.coeFn_h1DerivL,
          TauCeti.coeFn_h1DerivL]
      have hpot_cell : Vmin j * ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2 ≤
          lam * ∫ x in (a j.1)..(a (j.1 + 1)), x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (ha_lt j.1).le
          (((Lp.memLp (QuarticW12.toLp u)).norm.integrable_sq.const_mul _).intervalIntegrable)
          (((integrable_quartic_norm_sq u).const_mul _).intervalIntegrable)
          fun x hx ↦ ?_
        have hx_unit : x / R ∈ Icc (unitNode M j.1) (unitNode M (j.1 + 1)) := by
          rw [mem_Icc, div_le_iff₀ hR_pos, le_div_iff₀ hR_pos]; simpa [a, mul_comm] using hx
        have hmin_le : R * unitMinAbs M j.1 ≤ |x| := by
          have := unitMinAbs_le_abs M j.1 hx_unit
          rw [abs_div, abs_of_pos hR_pos, le_div_iff₀ hR_pos] at this
          linarith [mul_comm (unitMinAbs M j.1) R]
        have hVmin_le : Vmin j ≤ lam * x ^ 4 := by
          dsimp only [Vmin]; refine mul_le_mul_of_nonneg_left ?_ hlam.le
          rw [pow_four_eq_abs_pow_four x]
          exact pow_le_pow_left₀ (mul_nonneg hR_pos.le (unitMinAbs_nonneg M j.1)) hmin_le 4
        calc Vmin j * ‖QuarticW12.toLp u x‖ ^ 2
            ≤ (lam * x ^ 4) * ‖QuarticW12.toLp u x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hVmin_le (sq_nonneg _)
          _ = lam * (x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) := by ring
      have hint_nonneg : 0 ≤ ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2 :=
        intervalIntegral.integral_nonneg (ha_lt j.1).le fun _ _ ↦ sq_nonneg _
      have hkin_bound : (2 * m)⁻¹ * (((Real.pi * (K j)) / h) ^ 2 *
          ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2) ≤
          (2 * m)⁻¹ * ∫ x in (a j.1)..(a (j.1 + 1)),
            (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
              ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2) := by
        rw [hval_eq, hder_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      calc Λ * ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2
          ≤ ((2 * m)⁻¹ * ((Real.pi * (K j)) / h) ^ 2 + Vmin j) *
              ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hfreq_lb hint_nonneg
        _ = (2 * m)⁻¹ * (((Real.pi * (K j)) / h) ^ 2 *
              ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2) +
              Vmin j * ∫ x in (a j.1)..(a (j.1 + 1)), ‖QuarticW12.toLp u x‖ ^ 2 := by ring
        _ ≤ ((2 * m)⁻¹ * ∫ x in (a j.1)..(a (j.1 + 1)),
              (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
                ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2)) +
              (lam * ∫ x in (a j.1)..(a (j.1 + 1)), x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) :=
            add_le_add hkin_bound hpot_cell
    have ha0 : a 0 = -R := by simp [a, unitNode]
    have haM : a M = R := by
      dsimp only [a, unitNode]
      rw [mul_div_cancel_right₀ _ hM'.ne']; ring
    have hsplit_val : ∑ j ∈ Finset.range M,
        ∫ x in (a j)..(a (j + 1)), ‖QuarticW12.toLp u x‖ ^ 2 =
        ∫ x in (-R)..R, ‖QuarticW12.toLp u x‖ ^ 2 := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun x : ℝ ↦ ‖QuarticW12.toLp u x‖ ^ 2) (a := a) (n := M) (μ := volume)
        (fun k _ ↦ ((Lp.memLp (QuarticW12.toLp u)).norm.integrable_sq).intervalIntegrable)
      rwa [ha0, haM] at h
    have hsplit_der : ∑ j ∈ Finset.range M,
        ∫ x in (a j)..(a (j + 1)),
          (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
            ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2) =
        ∫ x in (-R)..R,
          (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
            ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun x : ℝ ↦
          ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
            ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2) (a := a) (n := M) (μ := volume)
        (fun k _ ↦ (integrable_complexGrad_norm_sq u).intervalIntegrable)
      rwa [ha0, haM] at h
    have hsplit_pot : ∑ j ∈ Finset.range M,
        ∫ x in (a j)..(a (j + 1)), x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2 =
        ∫ x in (-R)..R, x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2 := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun x : ℝ ↦ x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) (a := a) (n := M) (μ := volume)
        (fun k _ ↦ (integrable_quartic_norm_sq u).intervalIntegrable)
      rwa [ha0, haM] at h
    have hinner_tot : Λ * ∫ x in (-R)..R, ‖QuarticW12.toLp u x‖ ^ 2 ≤
        ((2 * m)⁻¹ * ∫ x in (-R)..R,
          (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
            ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2)) +
        (lam * ∫ x in (-R)..R, x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcell j
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      rw [Fin.sum_univ_eq_sum_range
          (fun j ↦ ∫ x in (a j)..(a (j + 1)), ‖QuarticW12.toLp u x‖ ^ 2) M,
        Fin.sum_univ_eq_sum_range (fun j ↦ ∫ x in (a j)..(a (j + 1)),
          (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
            ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2)) M,
        Fin.sum_univ_eq_sum_range
          (fun j ↦ ∫ x in (a j)..(a (j + 1)), x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) M,
        hsplit_val, hsplit_der, hsplit_pot] at hsum
      exact hsum
    have houter : Λ * ∫ x in (Ioc (-R) R)ᶜ, ‖QuarticW12.toLp u x‖ ^ 2 ≤
        ((2 * m)⁻¹ * ∫ x in (Ioc (-R) R)ᶜ,
          (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
            ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2)) +
        (lam * ∫ x in (Ioc (-R) R)ᶜ, x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) := by
      have hint_v := (Lp.memLp (QuarticW12.toLp u)).norm.integrable_sq
      have hint_p := integrable_quartic_norm_sq u
      have hkin_nn : 0 ≤ (2 * m)⁻¹ * ∫ x in (Ioc (-R) R)ᶜ,
          (ComplexW12.reGrad (QuarticW12.toComplexW12 u) x ^ 2 +
            ComplexW12.imGrad (QuarticW12.toComplexW12 u) x ^ 2) :=
        mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_Ioc.compl fun x _ ↦ by positivity)
      have hpot_out : Λ * ∫ x in (Ioc (-R) R)ᶜ, ‖QuarticW12.toLp u x‖ ^ 2 ≤
          lam * ∫ x in (Ioc (-R) R)ᶜ, x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2 := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_mono_on (hint_v.integrableOn.const_mul _)
          (hint_p.integrableOn.const_mul _)
          measurableSet_Ioc.compl fun x hx ↦ ?_
        rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hx
        have hR_le : R ≤ |x| := by
          rcases hx with hle | hgt
          · rw [abs_of_nonpos (hle.trans (by linarith))]; linarith
          · rw [abs_of_pos (hR_pos.trans hgt)]; exact hgt.le
        have hlamx : Λ ≤ lam * x ^ 4 := by
          have hx4 : R ^ 4 ≤ x ^ 4 := by
            rw [pow_four_eq_abs_pow_four x]; exact pow_le_pow_left₀ hR_pos.le hR_le 4
          have := mul_le_mul_of_nonneg_left hx4 hlam.le
          linarith
        calc Λ * ‖QuarticW12.toLp u x‖ ^ 2 ≤ (lam * x ^ 4) * ‖QuarticW12.toLp u x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hlamx (sq_nonneg _)
          _ = lam * (x ^ 4 * ‖QuarticW12.toLp u x‖ ^ 2) := by ring
      linarith
    simp only [intervalIntegral.integral_of_le (by linarith : -R ≤ R)] at hinner_tot
    have hs_meas : MeasurableSet (Ioc (-R) R) := measurableSet_Ioc
    rw [← Lp.integral_norm_sq_eq_norm_sq, quarticForm_re_eq_integral,
      ← integral_add_compl hs_meas ((Lp.memLp (QuarticW12.toLp u)).norm.integrable_sq),
      ← integral_add_compl hs_meas (integrable_complexGrad_norm_sq u),
      ← integral_add_compl hs_meas (integrable_quartic_norm_sq u)]
    linarith
  have hle_count := eigenvalueCount_formEigenvalue_le_of_linearMap
    not_finiteDimensional_Lp_complex_real QuarticW12.toLp_injective
    QuarticW12.denseRange_toLp QuarticW12.isCompactOperator_toLp
    (quarticForm_herm m lam) (isSesqCoercive_quarticForm hm hlam) L hL
  rw [Fintype.card_sigma] at hle_count
  simp only [Fintype.card_fin] at hle_count
  dsimp only [K] at hle_count
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Nat.floor (neumannModeCount m lam Λ M j) + 1) M]
    at hle_count
  simpa only [quarticOscillatorEigenvalue_def] using hle_count

private theorem neumann_term_algebra {m lam Λ : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hΛ : 0 < Λ)
    (M j : ℕ) :
    neumannModeCount m lam Λ M j =
      Λ ^ ((3 : ℝ) / 4) * (Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * (Real.pi)⁻¹) *
        ((2 / (M : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (max 0 (1 -
          2 * (unitMinAbs M j) ^ 4)))) := by
  dsimp only [neumannModeCount]
  set R : ℝ := (2 * Λ / lam) ^ ((1 : ℝ) / 4)
  have hR4 : lam * R ^ 4 = 2 * Λ := by
    rw [rpow_quarter_pow_four (by positivity), mul_div_cancel₀ _ hlam.ne']
  have hR_split : R = (2 : ℝ) ^ ((1 : ℝ) / 4) * Λ ^ ((1 : ℝ) / 4) * lam ^ (-(1 / 4 : ℝ)) := by
    dsimp only [R]
    rw [Real.div_rpow (by positivity) hlam.le, Real.mul_rpow (by norm_num) hΛ.le,
      Real.rpow_neg hlam.le, div_eq_mul_inv]
  have hpot : max 0 (2 * m * (Λ - lam * (R * unitMinAbs M j) ^ 4)) =
      (2 * m * Λ) * max 0 (1 - 2 * (unitMinAbs M j) ^ 4) := by
    have h1 : 2 * m * (Λ - lam * (R * unitMinAbs M j) ^ 4) =
        (2 * m * Λ) * (1 - 2 * (unitMinAbs M j) ^ 4) := by rw [mul_pow, ← mul_assoc, hR4]; ring
    rw [h1, mul_max_of_nonneg _ _ (by positivity)]; simp
  have hΛ_pow : Λ ^ ((1 : ℝ) / 4) * Real.sqrt Λ = Λ ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hΛ]; norm_num
  rw [hpot, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hR_split]
  calc (((2 * ((2 : ℝ) ^ ((1 : ℝ) / 4) * Λ ^ ((1 : ℝ) / 4) * lam ^ (-(1 / 4 : ℝ))) /
        (M : ℝ)) / Real.pi) *
        (Real.sqrt (2 * m) * Real.sqrt Λ * Real.sqrt (max 0 (1 - 2 * (unitMinAbs M j) ^ 4))))
      = (Λ ^ ((1 : ℝ) / 4) * Real.sqrt Λ) *
          (Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * (Real.pi)⁻¹) *
          ((2 / (M : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (max 0 (1 -
            2 * (unitMinAbs M j) ^ 4)))) := by
        ring
    _ = Λ ^ ((3 : ℝ) / 4) * (Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * (Real.pi)⁻¹) *
          ((2 / (M : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (max 0 (1 -
            2 * (unitMinAbs M j) ^ 4)))) := by
        rw [hΛ_pow]

/-! ### Section 3: Asymptotic Upper Bound, Weyl Counting Law, and Eigenvalue Asymptotics -/

/-- **Asymptotic Weyl counting upper bound** for the 1D quartic anharmonic oscillator:
for every `ε > 0`, `N(Λ) / Λ^{3/4} ≤ C_N(m, λ) + ε` holds for all sufficiently large `Λ`. -/
theorem eventually_eigenvalueCount_quarticOscillator1D_div_rpow_le
    {m lam ε : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hε : 0 < ε) :
    ∀ᶠ Λ : ℝ in atTop,
      (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ) /
        Λ ^ ((3 : ℝ) / 4) ≤ quarticWeylCountCoeff m lam + ε := by
  let M_of : ℝ → ℕ := fun Λ ↦ Nat.floor (Λ ^ ((1 : ℝ) / 8)) + 1
  have hM_tendsto : Tendsto M_of atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨B, hB⟩ :=
      tendsto_atTop_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)) (b : ℝ)
    refine ⟨max B 1, fun Λ hΛ ↦ ?_⟩
    have h1 := hB Λ ((le_max_left B 1).trans hΛ)
    have h2 : (b : ℝ) ≤ (M_of Λ : ℝ) := by
      dsimp only [M_of]; push_cast; linarith [Nat.lt_floor_add_one (Λ ^ ((1 : ℝ) / 8))]
    exact_mod_cast h2
  have hM_div_tendsto : Tendsto (fun Λ : ℝ ↦ (M_of Λ : ℝ) / Λ ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
    have hupper : ∀ᶠ Λ : ℝ in atTop,
        (M_of Λ : ℝ) / Λ ^ ((3 : ℝ) / 4) ≤ Λ ^ (-(5 / 8 : ℝ)) + Λ ^ (-(3 / 4 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
      have hfl : (M_of Λ : ℝ) ≤ Λ ^ ((1 : ℝ) / 8) + 1 := by
        dsimp only [M_of]; push_cast
        linarith [Nat.floor_le (Real.rpow_nonneg hΛ.le ((1 : ℝ) / 8))]
      calc (M_of Λ : ℝ) / Λ ^ ((3 : ℝ) / 4)
          ≤ (Λ ^ ((1 : ℝ) / 8) + 1) / Λ ^ ((3 : ℝ) / 4) :=
            div_le_div_of_nonneg_right hfl (Real.rpow_pos_of_pos hΛ _).le
        _ = Λ ^ ((1 : ℝ) / 8) / Λ ^ ((3 : ℝ) / 4) + 1 / Λ ^ ((3 : ℝ) / 4) := add_div _ _ _
        _ = Λ ^ (-(5 / 8 : ℝ)) + Λ ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_sub hΛ, one_div (Λ ^ _), ← Real.rpow_neg hΛ.le]; norm_num
    have hsum_lim :
        Tendsto (fun Λ : ℝ ↦ Λ ^ (-(5 / 8 : ℝ)) + Λ ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 8)).add
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4))
    refine squeeze_zero' ?_ hupper hsum_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hΛ.le _)
  set C₀ : ℝ := Real.sqrt (2 * m) * lam ^ (-(1 / 4 : ℝ)) * (Real.pi)⁻¹
  have hC_eq : C₀ * (∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 4)) =
      quarticWeylCountCoeff m lam := by
    simp only [C₀, quarticWeylCountCoeff_def, quarticWeylUnitConstant_def]; ring
  let highBound : ℝ → ℝ := fun Λ ↦
    C₀ * upperRiemannSum (M_of Λ) + ((M_of Λ : ℝ) / Λ ^ ((3 : ℝ) / 4))
  have hhigh_tendsto : Tendsto highBound atTop (𝓝 (quarticWeylCountCoeff m lam)) := by
    rw [← hC_eq]
    simpa [highBound] using
      (tendsto_const_nhds.mul (tendsto_upperRiemannSum.comp hM_tendsto)).add hM_div_tendsto
  have hhigh_lt : ∀ᶠ Λ : ℝ in atTop, highBound Λ < quarticWeylCountCoeff m lam + ε :=
    hhigh_tendsto.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hhigh_lt, eventually_gt_atTop (0 : ℝ)] with Λ hΛ_high hΛ
  have hM_pos : 0 < M_of Λ := Nat.succ_pos _
  have hΛ34 : 0 < Λ ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hΛ _
  have hneu' : (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ) ≤
      ∑ j ∈ Finset.range (M_of Λ), (neumannModeCount m lam Λ (M_of Λ) j + 1) := by
    have hcast : (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ) ≤
        (∑ j ∈ Finset.range (M_of Λ),
          ((Nat.floor (neumannModeCount m lam Λ (M_of Λ) j) + 1 : ℕ) : ℝ)) := by
      exact_mod_cast neumann_upper_bound hm hlam hΛ hM_pos
    refine hcast.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    push_cast; linarith [Nat.floor_le (by dsimp only [neumannModeCount]; positivity :
      0 ≤ neumannModeCount m lam Λ (M_of Λ) j)]
  have hsum_eq : (∑ j ∈ Finset.range (M_of Λ), (neumannModeCount m lam Λ (M_of Λ) j + 1)) =
      Λ ^ ((3 : ℝ) / 4) * C₀ * upperRiemannSum (M_of Λ) + (M_of Λ : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1; simp_rw [neumann_term_algebra hm hlam hΛ (M_of Λ)]; rw [← Finset.mul_sum,
      upperRiemannSum]
  rw [hsum_eq] at hneu'
  refine le_trans ?_ hΛ_high.le
  rw [div_le_iff₀ hΛ34]
  calc (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ)
      ≤ Λ ^ ((3 : ℝ) / 4) * C₀ * upperRiemannSum (M_of Λ) + (M_of Λ : ℝ) := hneu'
    _ = highBound Λ * Λ ^ ((3 : ℝ) / 4) := by dsimp only [highBound]; field_simp

/-- **Semiclassical Weyl counting law** for the 1D quartic anharmonic oscillator:
`N(Λ) / Λ^{3/4} → C_N(m, λ)` as `Λ → +∞`. -/
theorem tendsto_eigenvalueCount_quarticOscillator1D_div_rpow
    {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    Tendsto
      (fun Λ : ℝ ↦ (eigenvalueCount (quarticOscillatorEigenvalue m lam hm hlam) Λ : ℝ) /
        Λ ^ ((3 : ℝ) / 4))
      atTop (𝓝 (quarticWeylCountCoeff m lam)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards
    [eventually_le_eigenvalueCount_quarticOscillator1D_div_rpow hm hlam (half_pos hε),
     eventually_eigenvalueCount_quarticOscillator1D_div_rpow_le hm hlam (half_pos hε)]
    with Λ hlo hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Semiclassical Weyl eigenvalue asymptotic** for the 1D quartic anharmonic oscillator:
`E_n(m, λ) ~ C_E(m, λ) n^{4/3}` as `n → ∞`. -/
theorem isEquivalent_quarticOscillatorEigenvalue
    {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    Asymptotics.IsEquivalent atTop
      (quarticOscillatorEigenvalue m lam hm hlam)
      (fun n : ℕ ↦ quarticWeylEigenvalueCoeff m lam * (n : ℝ) ^ ((4 : ℝ) / 3)) := by
  have h := isEquivalent_of_tendsto_eigenvalueCount_div_rpow
    (monotone_quarticOscillatorEigenvalue hm hlam)
    (tendsto_quarticOscillatorEigenvalue_atTop hm hlam)
    (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)
    (quarticWeylCountCoeff_pos hm hlam)
    (tendsto_eigenvalueCount_quarticOscillator1D_div_rpow hm hlam)
  have hinv : -((3 : ℝ) / 4)⁻¹ = -(4 / 3 : ℝ) := by norm_num
  have hinv' : ((3 : ℝ) / 4)⁻¹ = (4 : ℝ) / 3 := by norm_num
  simpa only [quarticWeylEigenvalueCoeff_def, hinv, hinv'] using h

end MagneticSchrodinger
