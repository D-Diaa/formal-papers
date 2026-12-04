/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.CriticalLineMoments.GaussianCutoff
public import PaperLib.NumberTheory.ExponentialSum.KusminLandau

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log

/-!
# Near-Diagonal Logarithmic Phase Sums and Van der Corput Bounds

This module analyzes the near-diagonal oscillatory sums arising from Gaussian time-smoothing of
off-diagonal Dirichlet series:

1. **Smooth derivative-scale certificate for the logarithmic ratio phase**:
   for `logRatioPhase t₀ r x = (t₀ / (2π)) * log ((x + r) / x)` on `[B, B + h]` (`1 ≤ r ≤ B`,
   `0 ≤ h ≤ B`), establishes `CircleMethod.HasSmoothDerivScale` with derivative scale
   `A = t₀ * r / (2π * B ^ 2)` and constants `c₁(j) = j! / 4 ^ (j + 1)`, `c₂(j) = j!` independent
   of `t₀, r, B, h`.
2. **Uniform partial-sum van der Corput bound on dyadic blocks**:
   applies `CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale` to obtain a uniform
   bound `C_vdc * (√(t₀ * r / M₁) + M₁ ^ 2 / (t₀ * r))` on all partial sums over `(M₁, m]` with
   `M₁ ≤ m ≤ 2 * M₁`.
3. **Bounded total variation and near-diagonal double-sum estimate**:
   proves monotonicity of `x ↦ √(x * (x + r)) * log ((x + r) / x)`, bounds the total variation of
   the Gaussian-weighted near-diagonal amplitude by `O(1 / r)` on each dyadic block, and sums over
   dyadic blocks and shifts `r` to bound `∑ p ∈ nearDiagFinset N₀ η, nearDiagExactTerm t₀ G p`
   by `C * (1 + log N₀) * (√(t₀ * η) + N₀ ^ 2 / t₀)` for all `t₀ > 0`, `G : ℝ`, `1 ≤ N₀`, and
   `0 < η ≤ 1 / 4`.

## Main declarations

In `namespace PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta`:

- `logRatioPhase`, `logRatioPhase_def`, `cpow_mul_I_eq_stdExp_logRatioPhase`,
  `hasSmoothDerivScale_logRatioPhase`, `exists_norm_sum_Ioc_stdExp_logRatioPhase_le`:
  logarithmic ratio phase and uniform dyadic partial-sum van der Corput bound.
- `nearDiagExactTerm`, `nearDiagExactTerm_def`, `nearDiagFinset`, `nearDiagFinset_def`,
  `exists_norm_sum_nearDiagFinset_le`:
  Gaussian-smoothed off-diagonal terms on 1-indexed pairs `(m, n)` (`1 ≤ m < n`) and general
  near-diagonal double-sum bound.
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open PaperLib.RiemannZeta (gaussianCutoff exists_re_gaussianCutoff_le re_gaussianCutoff_nonneg
  hasDerivAt_gaussianCutoff_re)

namespace PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta

/-! ### 1. Logarithmic Ratio Phase and Smooth Derivative-Scale Certificate -/

/-- Logarithmic ratio phase `g(x) = (t₀ / (2π)) * log ((x + r) / x)` for fixed shift `r`. -/
@[expose] noncomputable def logRatioPhase (t₀ r x : ℝ) : ℝ :=
  (t₀ / (2 * Real.pi)) * Real.log ((x + r) / x)

/-- Definitional expansion of `logRatioPhase`. -/
theorem logRatioPhase_def (t₀ r x : ℝ) :
    logRatioPhase t₀ r x = (t₀ / (2 * Real.pi)) * Real.log ((x + r) / x) :=
  rfl

/-- `logRatioPhase` vanishes at height `t₀ = 0`. -/
@[simp]
theorem logRatioPhase_zero_left (r x : ℝ) : logRatioPhase 0 r x = 0 := by
  simp [logRatioPhase_def]

/-- Identification of `((x + r) / x) ^ (t₀ * I)` with `CircleMethod.stdExp (logRatioPhase t₀ r x)`
for `x > 0` and `r > 0`. -/
theorem cpow_mul_I_eq_stdExp_logRatioPhase {t₀ r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    (((x + r) / x : ℝ) : ℂ) ^ ((t₀ : ℂ) * Complex.I) =
      CircleMethod.stdExp (logRatioPhase t₀ r x) := by
  have hdiv_pos : 0 < (x + r) / x := div_pos (by linarith) hx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv_pos.ne'),
    ← Complex.ofReal_log hdiv_pos.le, CircleMethod.stdExp_def, logRatioPhase_def]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma iteratedDeriv_logRatioPhase_of_pos {t₀ r : ℝ} (hr : 0 < r) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv (k + 1) (logRatioPhase t₀ r) x =
        (t₀ / (2 * Real.pi)) * (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) *
          (x ^ (-((k + 1 : ℕ) : ℤ)) - (x + r) ^ (-((k + 1 : ℕ) : ℤ)))
  | 0, x, hx => by
    rw [iteratedDeriv_one]
    have hxr : 0 < x + r := by linarith
    have hd_sub : HasDerivAt
        (fun u : ℝ ↦ (t₀ / (2 * Real.pi)) * (Real.log (u + r) - Real.log u))
        ((t₀ / (2 * Real.pi)) * ((x + r)⁻¹ - x⁻¹)) x := by
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (u + r)) (x + r)⁻¹ x := by
        simpa using ((hasDerivAt_id x).add_const r).log hxr.ne'
      have hd2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
      exact ((hd1.sub hd2).const_mul (t₀ / (2 * Real.pi))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hev : logRatioPhase t₀ r =ᶠ[𝓝 x]
        fun u : ℝ ↦ (t₀ / (2 * Real.pi)) * (Real.log (u + r) - Real.log u) := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      have hu_pos : 0 < u := hu
      have hur : 0 < u + r := by linarith
      rw [logRatioPhase_def, Real.log_div hur.ne' hu_pos.ne']
    rw [(hd_sub.congr_of_eventuallyEq hev).deriv]
    simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one, zpow_neg_one]
    ring
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hxr : 0 < x + r := by linarith
    let n_z : ℤ := -((k + 1 : ℕ) : ℤ)
    have hev : iteratedDeriv (k + 1) (logRatioPhase t₀ r) =ᶠ[𝓝 x]
        fun u : ℝ ↦ (t₀ / (2 * Real.pi)) * (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) *
          (u ^ n_z - (u + r) ^ n_z) := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      exact iteratedDeriv_logRatioPhase_of_pos hr k hu
    have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ n_z) ((n_z : ℝ) * x ^ (n_z - 1)) x :=
      hasDerivAt_zpow n_z x (Or.inl hx.ne')
    have hd2 : HasDerivAt (fun u : ℝ ↦ (u + r) ^ n_z)
        ((n_z : ℝ) * (x + r) ^ (n_z - 1)) x := by
      have hc := (hasDerivAt_zpow n_z (x + r) (Or.inl hxr.ne')).comp x
        ((hasDerivAt_id x).add_const r)
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hd_all : HasDerivAt
        (fun u : ℝ ↦ (t₀ / (2 * Real.pi)) * (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) *
          (u ^ n_z - (u + r) ^ n_z))
        (((t₀ / (2 * Real.pi)) * (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ)) *
          ((n_z : ℝ) * x ^ (n_z - 1) - (n_z : ℝ) * (x + r) ^ (n_z - 1))) x :=
      ((hd1.sub hd2).const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hev.deriv_eq, hd_all.deriv, Nat.factorial_succ]
    have hnz : n_z - 1 = -((k + 2 : ℕ) : ℤ) := by
      dsimp only [n_z]
      omega
    rw [hnz, show k + 2 = (k + 1) + 1 from rfl, pow_succ (-1 : ℝ) (k + 1)]
    dsimp only [n_z]
    push_cast
    ring

private lemma zpow_neg_sub_bounds {m : ℕ} (hm : 1 ≤ m) {r B x : ℝ}
    (hr : 0 < r) (hrB : r ≤ B) (hB : 0 < B) (hx_lo : B ≤ x) (hx_hi : x ≤ 2 * B) :
    r * (m : ℝ) * (4 : ℝ) ^ (-(m + 1 : ℝ)) * B ^ (-((m + 1 : ℕ) : ℤ)) ≤
        x ^ (-(m : ℤ)) - (x + r) ^ (-(m : ℤ)) ∧
      x ^ (-(m : ℤ)) - (x + r) ^ (-(m : ℤ)) ≤
        r * (m : ℝ) * B ^ (-((m + 1 : ℕ) : ℤ)) := by
  have hx_pos : 0 < x := hB.trans_le hx_lo
  have hlt : x < x + r := by linarith
  let f : ℝ → ℝ := fun u ↦ -(u ^ (-(m : ℤ)))
  let f' : ℝ → ℝ := fun u ↦ (m : ℝ) * u ^ (-((m + 1 : ℕ) : ℤ))
  have hf_cont : ContinuousOn f (Set.Icc x (x + r)) := by
    refine ContinuousOn.neg (ContinuousOn.zpow₀ continuousOn_id (-(m : ℤ)) fun u hu ↦ Or.inl ?_)
    exact (hx_pos.trans_le hu.1).ne'
  have hf_deriv : ∀ u ∈ Set.Ioo x (x + r), HasDerivAt f (f' u) u := by
    intro u hu
    have hu_pos : 0 < u := hx_pos.trans hu.1
    have hd := (hasDerivAt_zpow (-(m : ℤ)) u (Or.inl hu_pos.ne')).neg
    refine hd.congr_deriv ?_
    dsimp only [f']
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega]
    push_cast
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hf_cont hf_deriv
  have hdiff_eq : x ^ (-(m : ℤ)) - (x + r) ^ (-(m : ℤ)) =
      r * (m : ℝ) * ξ ^ (-((m + 1 : ℕ) : ℤ)) := by
    have hr_ne : x + r - x ≠ 0 := by linarith
    have hmul := congrArg (· * (x + r - x)) hslope
    dsimp only [f, f'] at hmul
    rw [div_mul_cancel₀ _ hr_ne] at hmul
    linarith
  rw [hdiff_eq]
  have hξ_pos : 0 < ξ := hx_pos.trans hξ.1
  have hξ_ge_B : B ≤ ξ := hx_lo.trans hξ.1.le
  have hξ_le_4B : ξ ≤ 4 * B := by linarith [hξ.2]
  have hpow_hi : ξ ^ (-((m + 1 : ℕ) : ℤ)) ≤ B ^ (-((m + 1 : ℕ) : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_nonpos hB hξ_ge_B
      (by exact_mod_cast (by omega : -((m + 1 : ℕ) : ℤ) ≤ 0))
  have hpow_lo : (4 : ℝ) ^ (-(m + 1 : ℝ)) * B ^ (-((m + 1 : ℕ) : ℤ)) ≤
      ξ ^ (-((m + 1 : ℕ) : ℤ)) := by
    have h4B : (4 * B) ^ (-((m + 1 : ℕ) : ℤ)) ≤ ξ ^ (-((m + 1 : ℕ) : ℤ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le_4B
        (by exact_mod_cast (by omega : -((m + 1 : ℕ) : ℤ) ≤ 0))
    refine (le_of_eq ?_).trans h4B
    rw [← Real.rpow_intCast B, ← Real.rpow_intCast (4 * B),
      Real.mul_rpow (by norm_num) hB.le]
    congr 2
    push_cast
    ring
  have hrm_nn : 0 ≤ r * (m : ℝ) := mul_nonneg hr.le (Nat.cast_nonneg m)
  exact ⟨by
    calc r * (m : ℝ) * (4 : ℝ) ^ (-(m + 1 : ℝ)) * B ^ (-((m + 1 : ℕ) : ℤ))
        = (r * (m : ℝ)) * ((4 : ℝ) ^ (-(m + 1 : ℝ)) * B ^ (-((m + 1 : ℕ) : ℤ))) := by ring
      _ ≤ (r * (m : ℝ)) * ξ ^ (-((m + 1 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left hpow_lo hrm_nn
      _ = r * (m : ℝ) * ξ ^ (-((m + 1 : ℕ) : ℤ)) := by ring,
    mul_le_mul_of_nonneg_left hpow_hi hrm_nn⟩

/-- `logRatioPhase t₀ r` satisfies `CircleMethod.HasSmoothDerivScale` on `[B, B + h]` for
`t₀ > 0`, `0 < r ≤ B`, `1 ≤ B`, and `0 ≤ h ≤ B` with constants independent of `t₀, r, B, h`. -/
theorem hasSmoothDerivScale_logRatioPhase {t₀ r B h : ℝ}
    (ht₀ : 0 < t₀) (hr : 0 < r) (hrB : r ≤ B) (hB : 1 ≤ B) (_hh0 : 0 ≤ h) (hhB : h ≤ B) :
    CircleMethod.HasSmoothDerivScale (logRatioPhase t₀ r) B h
      (t₀ * r / (2 * Real.pi * B ^ 2))
      (fun j ↦ (j.factorial : ℝ) / (4 : ℝ) ^ (j + 1))
      (fun j ↦ (j.factorial : ℝ)) := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  rw [CircleMethod.hasSmoothDerivScale_iff]
  have hcd : ContDiffOn ℝ ⊤ (logRatioPhase t₀ r) (Set.Icc B (B + h)) := by
    intro x hx
    have hx_pos : 0 < x := hB_pos.trans_le hx.1
    have hxr_pos : 0 < x + r := by linarith
    have hdiv_pos : 0 < (x + r) / x := div_pos hxr_pos hx_pos
    have hc_arg : ContDiffAt ℝ ⊤ (fun u : ℝ ↦ (u + r) / u) x :=
      (contDiffAt_id.add contDiffAt_const).div contDiffAt_id hx_pos.ne'
    have hc_log : ContDiffAt ℝ ⊤ (fun u ↦ Real.log ((u + r) / u)) x :=
      ContDiffAt.comp (g := Real.log) (f := fun u : ℝ ↦ (u + r) / u) x
        ((Real.contDiffAt_log (n := ⊤)).mpr hdiv_pos.ne') hc_arg
    exact (contDiffAt_const.mul hc_log).contDiffWithinAt
  refine ⟨hcd, fun j hj ↦ ?_⟩
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hc1_pos : 0 < (j.factorial : ℝ) / (4 : ℝ) ^ (j + 1) := div_pos hfac_pos (by positivity)
  have hc1_le : (j.factorial : ℝ) / (4 : ℝ) ^ (j + 1) ≤ (j.factorial : ℝ) :=
    div_le_self hfac_pos.le (one_le_pow₀ (by norm_num))
  refine ⟨hc1_pos, hc1_le, fun x hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hx_pos : 0 < x := hB_pos.trans_le hx.1
  have hx_hi : x ≤ 2 * B := by linarith [hx.2, hhB]
  obtain ⟨hdiff_lo, hdiff_hi⟩ := zpow_neg_sub_bounds hj hr hrB hB_pos hx.1 hx_hi
  have hdiff_nn : 0 ≤ x ^ (-((k + 1 : ℕ) : ℤ)) - (x + r) ^ (-((k + 1 : ℕ) : ℤ)) :=
    le_trans (by positivity) hdiff_lo
  rw [iteratedDeriv_logRatioPhase_of_pos hr k hx_pos,
    abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < t₀ / (2 * Real.pi)),
    abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
    abs_of_nonneg hdiff_nn]
  have hfac_k : (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hB_alg : B ^ (-2 : ℤ) * B ^ (1 - ((k + 1 : ℕ) : ℤ)) = B ^ (-((k + 2 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hB_pos.ne']
    congr 1
    omega
  have h4_alg : ((4 : ℝ) ^ (k + 2))⁻¹ = (4 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) + 1)) := by
    rw [← Real.rpow_natCast 4 (k + 2), ← Real.rpow_neg (by norm_num)]
    congr 1
    push_cast
    ring
  constructor
  · calc ((((k + 1).factorial : ℝ) / (4 : ℝ) ^ (k + 1 + 1)) *
            ((t₀ * r / (2 * Real.pi * B ^ 2)) * B ^ (1 - ((k + 1 : ℕ) : ℤ))))
        = (t₀ / (2 * Real.pi)) * (k.factorial : ℝ) *
            (r * ((k + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ (k + 2))⁻¹ *
              (B ^ (-2 : ℤ) * B ^ (1 - ((k + 1 : ℕ) : ℤ)))) := by
            rw [← hfac_k, zpow_neg, zpow_ofNat]
            ring
      _ = (t₀ / (2 * Real.pi)) * (k.factorial : ℝ) *
            (r * ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) + 1)) *
              B ^ (-((k + 2 : ℕ) : ℤ))) := by
            rw [h4_alg, hB_alg]
      _ ≤ (t₀ / (2 * Real.pi)) * (k.factorial : ℝ) *
            (x ^ (-((k + 1 : ℕ) : ℤ)) - (x + r) ^ (-((k + 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left hdiff_lo (by positivity)
  · calc (t₀ / (2 * Real.pi)) * (k.factorial : ℝ) *
            (x ^ (-((k + 1 : ℕ) : ℤ)) - (x + r) ^ (-((k + 1 : ℕ) : ℤ)))
        ≤ (t₀ / (2 * Real.pi)) * (k.factorial : ℝ) *
            (r * ((k + 1 : ℕ) : ℝ) * B ^ (-((k + 2 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left hdiff_hi (by positivity)
      _ = (((k + 1).factorial : ℝ) *
            ((t₀ * r / (2 * Real.pi * B ^ 2)) * B ^ (1 - ((k + 1 : ℕ) : ℤ)))) := by
            rw [← hB_alg, ← hfac_k, zpow_neg, zpow_ofNat]
            ring

/-- Uniform dyadic partial-sum van der Corput bound for `logRatioPhase`: there exists an absolute
constant `C_vdc > 0` such that for all `t₀ > 0`, `1 ≤ r ≤ M₁`, and `M₁ ≤ m ≤ 2 * M₁`,
`‖∑ j ∈ Ioc M₁ m, stdExp (logRatioPhase t₀ r j)‖ ≤ C_vdc * (√(t₀ * r / M₁) + M₁ ^ 2 / (t₀ * r))`. -/
theorem exists_norm_sum_Ioc_stdExp_logRatioPhase_le :
    ∃ C_vdc : ℝ, 0 < C_vdc ∧ ∀ (t₀ : ℝ), 0 < t₀ → ∀ (r M₁ m : ℕ),
      1 ≤ r → r ≤ M₁ → M₁ ≤ m → m ≤ 2 * M₁ →
        ‖∑ j ∈ Finset.Ioc M₁ m, CircleMethod.stdExp (logRatioPhase t₀ r j)‖ ≤
          C_vdc * (√(t₀ * (r : ℝ) / (M₁ : ℝ)) + (M₁ : ℝ) ^ 2 / (t₀ * (r : ℝ))) := by
  let c₁ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) / (4 : ℝ) ^ (j + 1)
  let c₂ : ℕ → ℝ := fun j ↦ (j.factorial : ℝ)
  have hc1_1 : 0 < c₁ 1 := by
    dsimp only [c₁]
    positivity
  have hc1_2 : 0 < c₁ 2 := by
    dsimp only [c₁]
    positivity
  let C₀ : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / √(c₁ 2) + 1 / c₁ 1 + 3
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀, c₂]
    positivity
  let C_vdc : ℝ := C₀ * (2 * Real.pi)
  refine ⟨C_vdc, by positivity, fun t₀ ht₀ r M₁ m hr1 hrM hm1 hm2 ↦ ?_⟩
  have hM₁_pos : 0 < M₁ := Nat.lt_of_lt_of_le hr1 hrM
  have hr_pos_R : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hM₁_pos_R : (0 : ℝ) < M₁ := Nat.cast_pos.mpr hM₁_pos
  rcases eq_or_lt_of_le hm1 with rfl | hlt
  · simp only [Finset.Ioc_self, Finset.sum_empty, norm_zero]
    positivity
  · set B : ℝ := (M₁ : ℝ)
    set h : ℝ := ((m - M₁ : ℕ) : ℝ)
    have hB1 : 1 ≤ B := Nat.one_le_cast.mpr hM₁_pos
    have hh1 : 1 ≤ h := Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hlt)
    have hhB : h ≤ B := by
      dsimp only [h, B]
      exact_mod_cast (show m - M₁ ≤ M₁ by omega)
    set A : ℝ := t₀ * (r : ℝ) / (2 * Real.pi * B ^ 2)
    have hA_pos : 0 < A := by
      dsimp only [A]
      positivity
    have hrB_cast : (r : ℝ) ≤ B := by
      dsimp only [B]
      exact_mod_cast hrM
    have hscale := hasSmoothDerivScale_logRatioPhase ht₀ hr_pos_R
      hrB_cast hB1 (by positivity) hhB
    have hvdc := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale
      hB1 hh1 hhB hA_pos hscale
    have hfl_B : ⌊B⌋₊ = M₁ := Nat.floor_natCast M₁
    have hfl_Bh : ⌊B + h⌋₊ = m := by
      have heq : B + h = (m : ℝ) := by
        dsimp only [B, h]
        rw [Nat.cast_sub hm1]
        ring
      rw [heq, Nat.floor_natCast]
    rw [hfl_B, hfl_Bh] at hvdc
    have hterm1 : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤ √(t₀ * (r : ℝ) / B) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hA_pos.le]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [A]
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have h_eq : (t₀ * (r : ℝ) / (2 * Real.pi * B ^ 2)) * B =
          (t₀ * (r : ℝ) / B) / (2 * Real.pi) := by
        field_simp [hM₁_pos_R.ne', Real.pi_ne_zero]
      rw [h_eq]
      exact div_le_self (by positivity) h2pi_ge1
    have hterm2 : A⁻¹ = (2 * Real.pi) * (B ^ 2 / (t₀ * (r : ℝ))) := by
      dsimp only [A]
      field_simp [ht₀.ne', hr_pos_R.ne', hM₁_pos_R.ne', Real.pi_ne_zero]
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc ‖∑ j ∈ Finset.Ioc M₁ m, CircleMethod.stdExp (logRatioPhase t₀ r j)‖
        ≤ C₀ * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹) := hvdc
      _ ≤ C₀ * (√(t₀ * (r : ℝ) / B) + (2 * Real.pi) * (B ^ 2 / (t₀ * (r : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith [hterm1, hterm2]) hC₀_pos.le
      _ ≤ C₀ * ((2 * Real.pi) * √(t₀ * (r : ℝ) / B) +
            (2 * Real.pi) * (B ^ 2 / (t₀ * (r : ℝ)))) := by
          gcongr
          exact le_mul_of_one_le_left (Real.sqrt_nonneg _) h2pi_ge1
      _ = C_vdc * (√(t₀ * (r : ℝ) / (M₁ : ℝ)) + (M₁ : ℝ) ^ 2 / (t₀ * (r : ℝ))) := by
          dsimp only [C_vdc, B]
          ring

/-! ### 2. Amplitude Monotonicity, Abel Summation, and Near-Diagonal Double-Sum Bound -/

/-- Exact Gaussian-smoothed off-diagonal term at height `t₀` and smoothing width `G` for a pair
`p = (m, n)` with `1 ≤ m < n`. -/
@[expose] noncomputable def nearDiagExactTerm (t₀ G : ℝ) (p : ℕ × ℕ) : ℂ :=
  if 1 ≤ p.1 ∧ p.1 < p.2 then
    let m : ℝ := (p.1 : ℝ)
    let n : ℝ := (p.2 : ℝ)
    let ω : ℝ := Real.log (n / m)
    ((((m * n) ^ (-(1 / 2 : ℝ)) / ω *
        (gaussianCutoff (2 * Real.pi * (m * n) / t₀)).re *
        Real.exp (-(G ^ 2 * ω ^ 2 / 4)) : ℝ) : ℂ) / Complex.I) *
      ((n / m : ℝ) : ℂ) ^ ((t₀ : ℂ) * Complex.I)
  else 0

/-- Definitional expansion of `nearDiagExactTerm`. -/
theorem nearDiagExactTerm_def (t₀ G : ℝ) (p : ℕ × ℕ) :
    nearDiagExactTerm t₀ G p =
      if 1 ≤ p.1 ∧ p.1 < p.2 then
        let m : ℝ := (p.1 : ℝ)
        let n : ℝ := (p.2 : ℝ)
        let ω : ℝ := Real.log (n / m)
        ((((m * n) ^ (-(1 / 2 : ℝ)) / ω *
            (gaussianCutoff (2 * Real.pi * (m * n) / t₀)).re *
            Real.exp (-(G ^ 2 * ω ^ 2 / 4)) : ℝ) : ℂ) / Complex.I) *
          ((n / m : ℝ) : ℂ) ^ ((t₀ : ℂ) * Complex.I)
      else 0 :=
  rfl

/-- `nearDiagExactTerm` vanishes on the diagonal `(n, n)`. -/
@[simp]
theorem nearDiagExactTerm_diag (t₀ G : ℝ) (n : ℕ) : nearDiagExactTerm t₀ G (n, n) = 0 := by
  simp [nearDiagExactTerm_def]

/-- Finite near-diagonal index set `{p ∈ Icc 1 N₀ ×ˢ Icc 1 (2 * N₀) | p.1 < p.2 ∧
log (p.2 / p.1) ≤ η}` of 1-indexed pairs `(m, n)` with `1 ≤ m ≤ N₀`, `m < n ≤ 2 * N₀`, and
`log (n / m) ≤ η`. -/
@[expose] noncomputable def nearDiagFinset (N₀ : ℕ) (η : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 (2 * N₀)).filter fun p ↦
    p.1 < p.2 ∧ Real.log ((p.2 : ℝ) / (p.1 : ℝ)) ≤ η

/-- Definitional expansion of `nearDiagFinset`. -/
theorem nearDiagFinset_def (N₀ : ℕ) (η : ℝ) :
    nearDiagFinset N₀ η =
      (Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 (2 * N₀)).filter fun p ↦
        p.1 < p.2 ∧ Real.log ((p.2 : ℝ) / (p.1 : ℝ)) ≤ η :=
  rfl

/-- `nearDiagFinset 0 η` is empty. -/
@[simp]
theorem nearDiagFinset_zero (η : ℝ) : nearDiagFinset 0 η = ∅ := by
  simp [nearDiagFinset_def]

private lemma two_mul_le_add_mul_log_div {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    2 * r ≤ (2 * x + r) * Real.log ((x + r) / x) := by
  set u : ℝ := r / (2 * x + r)
  have hu0 : 0 < u := by
    dsimp only [u]
    positivity
  have hu1 : u < 1 := by
    dsimp only [u]
    rw [div_lt_one (by positivity)]
    linarith
  have hrat : (x + r) / x = (1 + u) / (1 - u) := by
    dsimp only [u]
    have hden : 2 * x + r ≠ 0 := by positivity
    field_simp [hx.ne', hden]
    ring
  let ψ : ℝ → ℝ := fun v ↦ Real.log ((1 + v) / (1 - v)) - 2 * v
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 u) := by
    intro v hv
    have hv1 : 0 < 1 - v := by linarith [hv.2]
    have hv2 : 0 < 1 + v := by linarith [hv.1]
    have hc_div : ContinuousAt (fun w : ℝ ↦ (1 + w) / (1 - w)) v :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hv1.ne'
    have hc_log : ContinuousAt (fun w : ℝ ↦ Real.log ((1 + w) / (1 - w))) v :=
      (Real.continuousAt_log (div_pos hv2 hv1).ne').comp
        (f := fun w : ℝ ↦ (1 + w) / (1 - w)) hc_div
    exact (hc_log.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hψ_deriv : ∀ v ∈ Set.Ioo 0 u, HasDerivAt ψ (2 * v ^ 2 / (1 - v ^ 2)) v := by
    intro v hv
    have hv1 : 0 < 1 - v := by linarith [hv.2]
    have hv2 : 0 < 1 + v := by linarith [hv.1]
    have hd1 : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) (1 + v)⁻¹ v := by
      simpa using ((hasDerivAt_const v (1 : ℝ)).add (hasDerivAt_id v)).log hv2.ne'
    have hd2 : HasDerivAt (fun w : ℝ ↦ Real.log (1 - w)) (-(1 - v)⁻¹) v := by
      have h := ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).log hv1.ne'
      have hf_eq : (fun w : ℝ ↦ Real.log (1 - w)) =ᶠ[𝓝 v]
          ((fun _ : ℝ ↦ (1 : ℝ)) - (id : ℝ → ℝ) |> fun g y ↦ Real.log (g y)) :=
        Eventually.of_forall fun _ ↦ rfl
      refine (h.congr_of_eventuallyEq hf_eq).congr_deriv ?_
      change (0 - 1) / (1 - v) = -(1 - v)⁻¹
      rw [div_eq_mul_inv]
      ring
    have hd_sub := (hd1.sub hd2).sub ((hasDerivAt_id v).const_mul (2 : ℝ))
    have hev : ψ =ᶠ[𝓝 v]
        (((fun w : ℝ ↦ Real.log (1 + w)) - fun w : ℝ ↦ Real.log (1 - w)) -
          fun w : ℝ ↦ 2 * id w) := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 v := Ioo_mem_nhds (by linarith [hv.1]) (by linarith [hv.2])
      filter_upwards [hmem] with w hw
      change ψ w = Real.log (1 + w) - Real.log (1 - w) - 2 * w
      dsimp only [ψ]
      rw [Real.log_div (by linarith [hw.1]) (by linarith [hw.2])]
    refine (hd_sub.congr_of_eventuallyEq hev).congr_deriv ?_
    have h1v_sq : 1 - v ^ 2 = (1 + v) * (1 - v) := by ring
    rw [h1v_sq]
    field_simp [hv1.ne', hv2.ne']
    ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun v ↦ 2 * v ^ 2 / (1 - v ^ 2))
    hu0 hψ_cont hψ_deriv
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hslope_nn : 0 ≤ 2 * ξ ^ 2 / (1 - ξ ^ 2) :=
    div_nonneg (by positivity) (by nlinarith [hξ.1, hξ.2, hu1])
  have hψu_nn : 0 ≤ ψ u := by
    rw [hψ0, sub_zero, sub_zero] at hslope
    have hmul := mul_nonneg hslope_nn hu0.le
    rwa [hslope, div_mul_cancel₀ _ hu0.ne'] at hmul
  have hlog_ge : 2 * u ≤ Real.log ((x + r) / x) := by
    rw [hrat]
    dsimp only [ψ] at hψu_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * x + r)
  have hlhs : (2 * x + r) * (2 * u) = 2 * r := by
    dsimp only [u]
    field_simp [(by positivity : 2 * x + r ≠ 0)]
  linarith

private lemma nearDiagDenom_mono_and_ge {r : ℝ} (hr : 0 < r) :
    (∀ x y : ℝ, r ≤ x → x ≤ y →
      √(x * (x + r)) * Real.log ((x + r) / x) ≤
        √(y * (y + r)) * Real.log ((y + r) / y)) ∧
    (∀ x : ℝ, r ≤ x → r / 2 ≤ √(x * (x + r)) * Real.log ((x + r) / x)) := by
  let D : ℝ → ℝ := fun x ↦ √(x * (x + r)) * Real.log ((x + r) / x)
  constructor
  · intro x y hrx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hx_pos : 0 < x := hr.trans_le hrx
      let D' : ℝ → ℝ := fun u ↦
        ((2 * u + r) * Real.log ((u + r) / u) - 2 * r) / (2 * √(u * (u + r)))
      have hD_cont : ContinuousOn D (Set.Icc x y) := by
        intro u hu
        have hu_pos : 0 < u := hx_pos.trans_le hu.1
        have hur_pos : 0 < u + r := by linarith
        have hc1 : ContinuousAt (fun w : ℝ ↦ √(w * (w + r))) u :=
          Real.continuous_sqrt.continuousAt.comp
            (continuousAt_id.mul (continuousAt_id.add continuousAt_const))
        have hc2 : ContinuousAt (fun w : ℝ ↦ Real.log ((w + r) / w)) u := by
          have hc_q : ContinuousAt (fun w : ℝ ↦ (w + r) / w) u :=
            (continuousAt_id.add continuousAt_const).div continuousAt_id hu_pos.ne'
          exact (Real.continuousAt_log (div_pos hur_pos hu_pos).ne').comp
            (f := fun w : ℝ ↦ (w + r) / w) hc_q
        exact (hc1.mul hc2).continuousWithinAt
      have hD_deriv : ∀ u ∈ Set.Ioo x y, HasDerivAt D (D' u) u := by
        intro u hu
        have hu_pos : 0 < u := hx_pos.trans hu.1
        have hur_pos : 0 < u + r := by linarith
        have hprod_pos : 0 < u * (u + r) := mul_pos hu_pos hur_pos
        have hsq_pos : 0 < √(u * (u + r)) := Real.sqrt_pos.mpr hprod_pos
        have hd_prod : HasDerivAt (fun w : ℝ ↦ w * (w + r)) (1 * (u + r) + u * 1) u :=
          (hasDerivAt_id u).mul ((hasDerivAt_id u).add_const r)
        have hd_sqrt : HasDerivAt (fun w : ℝ ↦ √(w * (w + r)))
            ((2 * u + r) / (2 * √(u * (u + r)))) u := by
          refine (hd_prod.sqrt hprod_pos.ne').congr_deriv ?_
          ring
        have hd_log_sub := (((hasDerivAt_id u).add_const r).log hur_pos.ne').sub
          (Real.hasDerivAt_log hu_pos.ne')
        have hev_log : (fun w : ℝ ↦ Real.log ((w + r) / w)) =ᶠ[𝓝 u]
            ((fun w : ℝ ↦ Real.log (id w + r)) - Real.log) := by
          filter_upwards [Ioi_mem_nhds hu_pos] with w hw
          have hw_pos : 0 < w := hw
          have hwr : 0 < w + r := by linarith
          change Real.log ((w + r) / w) = Real.log (w + r) - Real.log w
          exact Real.log_div hwr.ne' hw_pos.ne'
        have hd_log : HasDerivAt (fun w : ℝ ↦ Real.log ((w + r) / w))
            ((u + r)⁻¹ - u⁻¹) u :=
          (hd_log_sub.congr_of_eventuallyEq hev_log).congr_deriv (by simp [one_div])
        have hd_prod_all := hd_sqrt.mul hd_log
        refine (hd_prod_all.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        dsimp only [D']
        have hsq_eq : √(u * (u + r)) * √(u * (u + r)) = u * (u + r) :=
          Real.mul_self_sqrt hprod_pos.le
        field_simp [hu_pos.ne', hur_pos.ne', hsq_pos.ne']
        nlinarith [hsq_eq]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope D D' hlt hD_cont hD_deriv
      have hξ_pos : 0 < ξ := hx_pos.trans hξ.1
      have hnum_nn : 0 ≤ (2 * ξ + r) * Real.log ((ξ + r) / ξ) - 2 * r :=
        sub_nonneg.mpr (two_mul_le_add_mul_log_div hξ_pos hr)
      have hD'_nn : 0 ≤ D' ξ := by
        dsimp only [D']
        exact div_nonneg hnum_nn (by positivity)
      have hsub_pos : 0 < y - x := sub_pos.mpr hlt
      have hmul := mul_nonneg hD'_nn hsub_pos.le
      rw [hslope, div_mul_cancel₀ _ hsub_pos.ne'] at hmul
      dsimp only [D] at hmul
      linarith
  · intro x hrx
    have hx_pos : 0 < x := hr.trans_le hrx
    have hlog_lb := two_mul_le_add_mul_log_div hx_pos hr
    have h2xr_pos : 0 < 2 * x + r := by positivity
    have hlog_div : (2 * r) / (2 * x + r) ≤ Real.log ((x + r) / x) := by
      rw [div_le_iff₀ h2xr_pos, mul_comm (Real.log ((x + r) / x))]
      exact hlog_lb
    have hsqrt_ge : x ≤ √(x * (x + r)) := by
      conv_lhs => rw [← Real.sqrt_sq hx_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h2xr_le : 2 * x + r ≤ 3 * x := by linarith
    calc r / 2 ≤ (2 * r * x) / (3 * x) := by
          field_simp [hx_pos.ne']
          linarith
      _ ≤ (2 * r * x) / (2 * x + r) :=
          div_le_div_of_nonneg_left (by positivity) h2xr_pos h2xr_le
      _ = x * ((2 * r) / (2 * x + r)) := by ring
      _ ≤ √(x * (x + r)) * Real.log ((x + r) / x) :=
          mul_le_mul hsqrt_ge hlog_div (by positivity) (Real.sqrt_nonneg _)

private lemma sum_Ioc_abel_norm_le {M₁ M₂ : ℕ} (hM : M₁ < M₂) (w : ℕ → ℝ) (z : ℕ → ℂ) {M : ℝ}
    (hpart : ∀ m : ℕ, M₁ ≤ m → m ≤ M₂ → ‖∑ j ∈ Finset.Ioc M₁ m, z j‖ ≤ M) :
    ‖∑ k ∈ Finset.Ioc M₁ M₂, (w k : ℂ) * z k‖ ≤
      (|w M₂| + ∑ k ∈ Finset.Ico (M₁ + 1) M₂, |w k - w (k + 1)|) * M := by
  have habel_id : ∀ d : ℕ,
      ∑ k ∈ Finset.Ioc M₁ (M₁ + 1 + d), (w k : ℂ) * z k =
        (w (M₁ + 1 + d) : ℂ) * (∑ k ∈ Finset.Ioc M₁ (M₁ + 1 + d), z k) +
          ∑ k ∈ Finset.Ico (M₁ + 1) (M₁ + 1 + d),
            ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc M₁ k, z j) := by
    intro d
    induction d with
    | zero =>
      have hIoc : Finset.Ioc M₁ (M₁ + 1 + 0) = {M₁ + 1} := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_singleton]
        omega
      simp [hIoc]
    | succ d ih =>
      set m : ℕ := M₁ + 1 + d
      have hIoc_step : ∀ f : ℕ → ℂ,
          ∑ k ∈ Finset.Ioc M₁ (m + 1), f k = (∑ k ∈ Finset.Ioc M₁ m, f k) + f (m + 1) := by
        intro f
        have hset : Finset.Ioc M₁ (m + 1) = insert (m + 1) (Finset.Ioc M₁ m) := by
          ext k
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        rw [hset, Finset.sum_insert (by simp), add_comm]
      have hIco_step : ∀ f : ℕ → ℂ,
          ∑ k ∈ Finset.Ico (M₁ + 1) (m + 1), f k =
            (∑ k ∈ Finset.Ico (M₁ + 1) m, f k) + f m := by
        intro f
        have hset : Finset.Ico (M₁ + 1) (m + 1) = insert m (Finset.Ico (M₁ + 1) m) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hset, Finset.sum_insert (by simp), add_comm]
      rw [show M₁ + 1 + (d + 1) = m + 1 by omega, hIoc_step, ih, hIoc_step z, hIco_step]
      push_cast
      ring
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show M₁ + 1 ≤ M₂ by omega)
  rw [habel_id d]
  have h1 : ‖(w (M₁ + 1 + d) : ℂ) * (∑ k ∈ Finset.Ioc M₁ (M₁ + 1 + d), z k)‖ ≤
      |w (M₁ + 1 + d)| * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hpart _ (by omega) le_rfl) (abs_nonneg _)
  have h2 : ‖∑ k ∈ Finset.Ico (M₁ + 1) (M₁ + 1 + d),
        ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc M₁ k, z j)‖ ≤
      (∑ k ∈ Finset.Ico (M₁ + 1) (M₁ + 1 + d), |w k - w (k + 1)|) * M := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hkm := Finset.mem_Ico.mp hk
    exact mul_le_mul_of_nonneg_left (hpart k (by omega) (by omega)) (abs_nonneg _)
  calc ‖(w (M₁ + 1 + d) : ℂ) * (∑ k ∈ Finset.Ioc M₁ (M₁ + 1 + d), z k) +
          ∑ k ∈ Finset.Ico (M₁ + 1) (M₁ + 1 + d),
            ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc M₁ k, z j)‖
      ≤ ‖(w (M₁ + 1 + d) : ℂ) * (∑ k ∈ Finset.Ioc M₁ (M₁ + 1 + d), z k)‖ +
          ‖∑ k ∈ Finset.Ico (M₁ + 1) (M₁ + 1 + d),
            ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc M₁ k, z j)‖ := norm_add_le _ _
    _ ≤ |w (M₁ + 1 + d)| * M +
          (∑ k ∈ Finset.Ico (M₁ + 1) (M₁ + 1 + d), |w k - w (k + 1)|) * M := add_le_add h1 h2
    _ = _ := by ring

private lemma bounded_var_of_dec_mul_inc {M₁ M₂ : ℕ} (hM : M₁ < M₂)
    {P Q : ℕ → ℝ} {B_P : ℝ}
    (hP_nn : ∀ k ∈ Finset.Icc (M₁ + 1) M₂, 0 ≤ P k)
    (hP_ub : ∀ k ∈ Finset.Icc (M₁ + 1) M₂, P k ≤ B_P)
    (hP_dec : ∀ k ∈ Finset.Ico (M₁ + 1) M₂, P (k + 1) ≤ P k)
    (hQ_nn : ∀ k ∈ Finset.Icc (M₁ + 1) M₂, 0 ≤ Q k)
    (hQ_ub : ∀ k ∈ Finset.Icc (M₁ + 1) M₂, Q k ≤ 1)
    (hQ_inc : ∀ k ∈ Finset.Ico (M₁ + 1) M₂, Q k ≤ Q (k + 1)) :
    |P M₂ * Q M₂| + ∑ k ∈ Finset.Ico (M₁ + 1) M₂, |P k * Q k - P (k + 1) * Q (k + 1)| ≤
      3 * B_P := by
  have hM2_mem : M₂ ∈ Finset.Icc (M₁ + 1) M₂ := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hM1_mem : M₁ + 1 ∈ Finset.Icc (M₁ + 1) M₂ := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hBP_nn : 0 ≤ B_P := (hP_nn M₂ hM2_mem).trans (hP_ub M₂ hM2_mem)
  have hend : |P M₂ * Q M₂| ≤ B_P := by
    rw [abs_of_nonneg (mul_nonneg (hP_nn M₂ hM2_mem) (hQ_nn M₂ hM2_mem))]
    calc P M₂ * Q M₂ ≤ B_P * 1 :=
          mul_le_mul (hP_ub M₂ hM2_mem) (hQ_ub M₂ hM2_mem) (hQ_nn M₂ hM2_mem) hBP_nn
      _ = B_P := mul_one _
  have hstep : ∀ k ∈ Finset.Ico (M₁ + 1) M₂,
      |P k * Q k - P (k + 1) * Q (k + 1)| ≤
        (P k - P (k + 1)) + B_P * (Q (k + 1) - Q k) := by
    intro k hk
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
    have hk_mem : k ∈ Finset.Icc (M₁ + 1) M₂ :=
      Finset.mem_Icc.mpr ⟨hk_lo, hk_hi.le⟩
    have hk1_mem : k + 1 ∈ Finset.Icc (M₁ + 1) M₂ :=
      Finset.mem_Icc.mpr ⟨by omega, hk_hi⟩
    have hsplit : P k * Q k - P (k + 1) * Q (k + 1) =
        (P k - P (k + 1)) * Q k - P (k + 1) * (Q (k + 1) - Q k) := by ring
    rw [hsplit]
    have h1 := abs_sub_le ((P k - P (k + 1)) * Q k) 0 (P (k + 1) * (Q (k + 1) - Q k))
    rw [sub_zero, zero_sub, abs_neg] at h1
    have hdp : 0 ≤ P k - P (k + 1) := sub_nonneg.mpr (hP_dec k hk)
    have hdq : 0 ≤ Q (k + 1) - Q k := sub_nonneg.mpr (hQ_inc k hk)
    rw [abs_of_nonneg (mul_nonneg hdp (hQ_nn k hk_mem)),
      abs_of_nonneg (mul_nonneg (hP_nn (k + 1) hk1_mem) hdq)] at h1
    have hp1 : (P k - P (k + 1)) * Q k ≤ P k - P (k + 1) :=
      mul_le_of_le_one_right hdp (hQ_ub k hk_mem)
    have hq1 : P (k + 1) * (Q (k + 1) - Q k) ≤ B_P * (Q (k + 1) - Q k) :=
      mul_le_mul_of_nonneg_right (hP_ub (k + 1) hk1_mem) hdq
    linarith
  have htele_P : ∀ d : ℕ,
      ∑ k ∈ Finset.Ico (M₁ + 1) (M₁ + 1 + d), (P k - P (k + 1)) =
        P (M₁ + 1) - P (M₁ + 1 + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
      ring
  have htele_Q : ∀ d : ℕ,
      ∑ k ∈ Finset.Ico (M₁ + 1) (M₁ + 1 + d), (Q (k + 1) - Q k) =
        Q (M₁ + 1 + d) - Q (M₁ + 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
      ring
  have hsum_le : ∑ k ∈ Finset.Ico (M₁ + 1) M₂, |P k * Q k - P (k + 1) * Q (k + 1)| ≤
      2 * B_P := by
    refine (Finset.sum_le_sum hstep).trans ?_
    have hM2_eq : M₂ = M₁ + 1 + (M₂ - (M₁ + 1)) := by omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    conv_lhs => rw [hM2_eq]
    rw [htele_P, htele_Q, ← hM2_eq]
    have hP_diff : P (M₁ + 1) - P M₂ ≤ B_P := by
      linarith [hP_ub (M₁ + 1) hM1_mem, hP_nn M₂ hM2_mem]
    have hQ_diff : Q M₂ - Q (M₁ + 1) ≤ 1 := by
      linarith [hQ_ub M₂ hM2_mem, hQ_nn (M₁ + 1) hM1_mem]
    nlinarith
  linarith

private lemma sum_Ioc_dyadic_split {M₀ N₀ K : ℕ} (_hM₀ : 1 ≤ M₀) (hMN : M₀ ≤ N₀)
    (hcov : N₀ ≤ 2 ^ K * M₀) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Ioc M₀ N₀, f m =
      ∑ k ∈ Finset.range K,
        ∑ m ∈ Finset.Ioc (min N₀ (2 ^ k * M₀)) (min N₀ (2 ^ (k + 1) * M₀)), f m := by
  let a : ℕ → ℕ := fun k ↦ min N₀ (2 ^ k * M₀)
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦
    min_le_min_left N₀
      (Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k)))
  have hind : ∀ j : ℕ,
      ∑ k ∈ Finset.range j, ∑ m ∈ Finset.Ioc (a k) (a (k + 1)), f m =
        ∑ m ∈ Finset.Ioc (a 0) (a j), f m := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      have ha0_j : a 0 ≤ a j := by
        dsimp only [a]
        simp only [pow_zero, one_mul]
        exact min_le_min_left N₀ (Nat.le_mul_of_pos_left M₀ (by positivity))
      have haj_1 : a j ≤ a (j + 1) := ha_mono j
      have hunion : Finset.Ioc (a 0) (a j) ∪ Finset.Ioc (a j) (a (j + 1)) =
          Finset.Ioc (a 0) (a (j + 1)) := by
        ext m
        simp only [Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Ioc (a 0) (a j)) (Finset.Ioc (a j) (a (j + 1))) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Ioc] at hm1 hm2
        omega
      rw [← Finset.sum_union hdisj, hunion]
  have ha0 : a 0 = M₀ := by
    dsimp only [a]
    simp [hMN]
  have haK : a K = N₀ := by
    dsimp only [a]
    exact min_eq_left hcov
  have hres := hind K
  rw [ha0, haK] at hres
  exact hres.symm

private lemma sum_range_two_pow_neg_half_le (K : ℕ) :
    (∑ k ∈ Finset.range K, ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 4 := by
  let q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    positivity
  have hq_le : q ≤ 3 / 4 := by
    dsimp only [q]
    have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    nlinarith [hq_nn, hsq]
  have hterm_eq : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = q ^ k := fun k ↦ by
    dsimp only [q]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
  simp_rw [hterm_eq]
  have hind : ∀ n : ℕ, ∑ k ∈ Finset.range n, q ^ k ≤ 4 * (1 - q ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hqn_nn : 0 ≤ q ^ n := pow_nonneg hq_nn n
      nlinarith [mul_le_mul_of_nonneg_right hq_le hqn_nn]
  have hqn_nn : 0 ≤ q ^ K := pow_nonneg hq_nn K
  linarith [hind K]

private lemma sum_Icc_inv_le_one_add_log (N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, (r : ℝ)⁻¹) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp)]
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_pos
      have hk_pos_r : (0 : ℝ) < k := by linarith
      have hmax_k : max (k : ℝ) 1 = (k : ℝ) := max_eq_left hk1
      have hmax_succ : max ((k + 1 : ℕ) : ℝ) 1 = (k : ℝ) + 1 := by
        push_cast
        exact max_eq_left (by linarith)
      rw [hmax_k] at ih
      rw [hmax_succ]
      have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have h1 := Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity : (0 : ℝ) < k + 1) hk_pos_r)
        rw [inv_div, Real.log_div (by positivity) hk_pos_r.ne'] at h1
        have hsub : 1 - (k : ℝ) / ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma sum_Icc_inv_sq_le_two (N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, ((r : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have hind : ∀ n : ℕ,
      (∑ r ∈ Finset.Icc 1 n, ((r : ℝ) ^ 2)⁻¹) ≤ if n = 0 then 0 else 2 - (n : ℝ)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp)]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
        norm_num
      · simp only [hk_pos.ne', Nat.succ_ne_zero, ↓reduceIte] at ih ⊢
        have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        have hstep : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (k : ℝ)⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [inv_sub_inv hk_pos_r.ne' hk1_pos.ne', add_sub_cancel_left, one_div]
          exact inv_anti₀ (mul_pos hk_pos_r hk1_pos) (by nlinarith)
        linarith
  refine (hind N).trans ?_
  split_ifs with h0
  · norm_num
  · have hinv_nn : 0 ≤ (N : ℝ)⁻¹ := by positivity
    linarith

/-- Near-diagonal smoothed off-diagonal double-sum bound: there exists an absolute constant
`C > 0` such that for all `t₀ > 0`, `G : ℝ`, `N₀ : ℕ` with `1 ≤ N₀`, and `η : ℝ` with
`0 < η ≤ 1 / 4`,
`‖∑ p ∈ nearDiagFinset N₀ η, nearDiagExactTerm t₀ G p‖ ≤
  C * (1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀)`. -/
theorem exists_norm_sum_nearDiagFinset_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (t₀ G : ℝ) (N₀ : ℕ) (η : ℝ),
      0 < t₀ → 1 ≤ N₀ → 0 < η → η ≤ 1 / 4 →
        ‖∑ p ∈ nearDiagFinset N₀ η, nearDiagExactTerm t₀ G p‖ ≤
          C * (1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀) := by
  obtain ⟨C_Φ, hC_Φ, hΦ_bd⟩ := exists_re_gaussianCutoff_le (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨C_vdc, hC_vdc, hvdc_bd⟩ := exists_norm_sum_Ioc_stdExp_logRatioPhase_le
  let C : ℝ := 48 * C_Φ * C_vdc + 1
  refine ⟨C, by positivity, fun t₀ G N₀ η ht₀_pos hN₀ hη0 hη_le ↦ ?_⟩
  let amp : ℕ → ℕ → ℝ := fun r m ↦
    (((m : ℝ) * ((m + r : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) /
        Real.log (((m + r : ℕ) : ℝ) / (m : ℝ))) *
      (gaussianCutoff (2 * Real.pi * ((m : ℝ) * ((m + r : ℕ) : ℝ)) / t₀)).re *
      Real.exp (-(G ^ 2 * Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 4))
  let termRM : ℕ × ℕ → ℂ := fun q ↦
    ((amp q.1 q.2 : ℝ) : ℂ) * CircleMethod.stdExp (logRatioPhase t₀ q.1 q.2)
  let boxRM : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N₀ ×ˢ Finset.Icc 1 N₀).filter fun q ↦
      Real.log (((q.2 + q.1 : ℕ) : ℝ) / (q.2 : ℝ)) ≤ η
  -- Re-index `nearDiagFinset N₀ η` to `boxRM` via `(r, m) ↦ (m, m + r)`
  have hlog2_gt : (1 / 4 : ℝ) < Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos two_pos
    linarith
  have hreindex : (∑ p ∈ nearDiagFinset N₀ η, nearDiagExactTerm t₀ G p) =
      (Complex.I)⁻¹ * ∑ q ∈ boxRM, termRM q := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij'
      (fun p ↦ (p.2 - p.1, p.1))
      (fun q ↦ (q.2, q.2 + q.1))
      (fun p hp ↦ ?_)
      (fun q hq ↦ ?_)
      (fun p hp ↦ ?_)
      (fun q hq ↦ ?_)
      (fun p hp ↦ ?_)
    · rw [nearDiagFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_Icc] at hp
      obtain ⟨⟨⟨hp1_ge, hp1_le⟩, ⟨_, _⟩⟩, hp_lt, hp_log⟩ := hp
      have hm_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_lt : Real.log ((p.2 : ℝ) / (p.1 : ℝ)) < Real.log 2 :=
        hp_log.trans_lt (hη_le.trans_lt hlog2_gt)
      have hdiv_lt : (p.2 : ℝ) / (p.1 : ℝ) < 2 :=
        (Real.log_lt_log_iff (by positivity) two_pos).mp hlog_lt
      have hp2_lt : p.2 - p.1 ≤ N₀ := by
        have h1 : (p.2 : ℝ) < 2 * (p.1 : ℝ) := (div_lt_iff₀ hm_pos).mp hdiv_lt
        have h2 : p.2 < 2 * p.1 := by exact_mod_cast h1
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hp2_lt⟩, Finset.mem_Icc.mpr ⟨hp1_ge, hp1_le⟩⟩, ?_⟩
      have heq_n : ((p.1 + (p.2 - p.1) : ℕ) : ℝ) = (p.2 : ℝ) := by
        exact_mod_cast (show p.1 + (p.2 - p.1) = p.2 by omega)
      rwa [heq_n]
    · obtain ⟨hq_prod, hq_log⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
      rw [Finset.mem_Icc] at hq1 hq2
      rw [nearDiagFinset_def]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq2.1, hq2.2⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        ⟨by omega, hq_log⟩⟩
    · rw [nearDiagFinset_def, Finset.mem_filter] at hp
      have hp_lt := hp.2.1
      ext
      · rfl
      · dsimp only
        omega
    · obtain ⟨hq_prod, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
      rw [Finset.mem_Icc] at hq1 hq2
      ext
      · dsimp only
        omega
      · rfl
    · rw [nearDiagFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have hp1_ge : 1 ≤ p.1 := hp.1.1.1
      have hp_lt := hp.2.1
      rw [nearDiagExactTerm_def]
      simp only [hp1_ge, hp_lt, and_self, ↓reduceIte]
      dsimp only [termRM, amp]
      have hn_eq : ((p.1 + (p.2 - p.1) : ℕ) : ℝ) = (p.2 : ℝ) := by
        exact_mod_cast (show p.1 + (p.2 - p.1) = p.2 by omega)
      have hcpow := cpow_mul_I_eq_stdExp_logRatioPhase
        (t₀ := t₀) (r := ((p.2 - p.1 : ℕ) : ℝ)) (x := (p.1 : ℝ))
        (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      have hdiv_eq : ((p.1 : ℝ) + ((p.2 - p.1 : ℕ) : ℝ)) / (p.1 : ℝ) =
          (p.2 : ℝ) / (p.1 : ℝ) := by
        rw [← Nat.cast_add, hn_eq]
      rw [hdiv_eq] at hcpow
      rw [hcpow, hn_eq]
      simp only [div_eq_mul_inv]
      ring
  rw [hreindex, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
  -- Fiberwise outer sum over `r ∈ Icc 1 N₀`
  have hbox_eq : (∑ q ∈ boxRM, termRM q) =
      ∑ r ∈ Finset.Icc 1 N₀,
        ∑ m ∈ (Finset.Icc 1 N₀).filter
            (fun m ↦ Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) ≤ η),
          ((amp r m : ℝ) : ℂ) * CircleMethod.stdExp (logRatioPhase t₀ r m) := by
    dsimp only [boxRM, termRM]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hbox_eq]
  -- Bound each inner sum over `m` for fixed `r ∈ Icc 1 N₀`
  let K_blk : ℕ := Nat.log 2 N₀ + 1
  have hK_blk_le : (K_blk : ℝ) ≤ 2 * (1 + Real.log (N₀ : ℝ)) := by
    have hpow_le : (2 : ℝ) ^ Nat.log 2 N₀ ≤ (N₀ : ℝ) := by
      have h1 : 2 ^ Nat.log 2 N₀ ≤ N₀ := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ Nat.log 2 N₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr h1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h2
    have hlog_pow := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_pow
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos two_pos
      linarith
    have hnat_log_le : (Nat.log 2 N₀ : ℝ) ≤ 2 * Real.log (N₀ : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N₀)]
    have hN₀_log_nn : 0 ≤ Real.log (N₀ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN₀)
    dsimp only [K_blk]
    push_cast
    linarith
  have hinner_bd : ∀ r ∈ Finset.Icc 1 N₀,
      ‖∑ m ∈ (Finset.Icc 1 N₀).filter
            (fun m ↦ Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) ≤ η),
          ((amp r m : ℝ) : ℂ) * CircleMethod.stdExp (logRatioPhase t₀ r m)‖ ≤
        (6 * C_Φ * C_vdc) *
          (8 * √(t₀ * η) * (r : ℝ)⁻¹ +
            (K_blk : ℝ) * (N₀ : ℝ) ^ 2 / t₀ * ((r : ℝ) ^ 2)⁻¹) := by
    intro r hr_mem
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    set Sr : Finset ℕ := (Finset.Icc 1 N₀).filter
      (fun m ↦ Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) ≤ η)
    by_cases hne : Sr.Nonempty
    · let m_min : ℕ := Sr.min' hne
      let M₀ : ℕ := m_min - 1
      have hm_min_mem : m_min ∈ Sr := Finset.min'_mem Sr hne
      obtain ⟨hm_Icc, hm_log⟩ := Finset.mem_filter.mp hm_min_mem
      obtain ⟨hm_ge1, hm_le_N₀⟩ := Finset.mem_Icc.mp hm_Icc
      have hm_pos_r : (0 : ℝ) < m_min := Nat.cast_pos.mpr hm_ge1
      -- Lower bounds `3 * r ≤ m_min` and `(1 / (2 * η)) * r ≤ m_min`
      have hmr_pos_r : (0 : ℝ) < ((m_min + r : ℕ) : ℝ) := by positivity
      have hrat_lb : (r : ℝ) / ((m_min + r : ℕ) : ℝ) ≤
          Real.log (((m_min + r : ℕ) : ℝ) / (m_min : ℝ)) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hmr_pos_r hm_pos_r)
        rw [inv_div] at h1
        have halg : 1 - (m_min : ℝ) / ((m_min + r : ℕ) : ℝ) =
            (r : ℝ) / ((m_min + r : ℕ) : ℝ) := by
          push_cast
          field_simp [(by positivity : (m_min : ℝ) + r ≠ 0)]
          ring
        rwa [halg] at h1
      have hm_ge_3r : 3 * r ≤ m_min := by
        have hle_q : (r : ℝ) / ((m_min + r : ℕ) : ℝ) ≤ 1 / 4 := hrat_lb.trans (hm_log.trans hη_le)
        have hmul4 : 4 * (r : ℝ) ≤ ((m_min + r : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hmr_pos_r (by norm_num)] at hle_q
          linarith
        push_cast at hmul4
        have h3r : 3 * (r : ℝ) ≤ (m_min : ℝ) := by linarith
        exact_mod_cast h3r
      have hM₀_ge_r : r ≤ M₀ := by
        dsimp only [M₀]
        omega
      have hM₀_ge1 : 1 ≤ M₀ := le_trans hr1 hM₀_ge_r
      have hM₀_le_N₀ : M₀ ≤ N₀ := by
        dsimp only [M₀]
        omega
      have hM₀_scale : (1 / (4 * η)) * (r : ℝ) ≤ (M₀ : ℝ) := by
        have h2m : (r : ℝ) / (2 * (m_min : ℝ)) ≤ (r : ℝ) / ((m_min + r : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_left hr_pos.le hmr_pos_r ?_
          push_cast
          have h3 : (r : ℝ) ≤ m_min := by exact_mod_cast (show r ≤ m_min by omega)
          linarith
        have hle_η : (r : ℝ) / (2 * (m_min : ℝ)) ≤ η := h2m.trans (hrat_lb.trans hm_log)
        have hm_scale : (1 / (2 * η)) * (r : ℝ) ≤ (m_min : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at hle_η
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          linarith
        have hM₀_half : (m_min : ℝ) / 2 ≤ (M₀ : ℝ) := by
          have hm3 : (3 : ℝ) ≤ m_min := by exact_mod_cast (show 3 ≤ m_min by omega)
          have hsub : (M₀ : ℝ) = (m_min : ℝ) - 1 := by
            dsimp only [M₀]
            rw [Nat.cast_sub hm_ge1, Nat.cast_one]
          linarith
        calc (1 / (4 * η)) * (r : ℝ) = ((1 / (2 * η)) * (r : ℝ)) / 2 := by ring
          _ ≤ (m_min : ℝ) / 2 := div_le_div_of_nonneg_right hm_scale zero_le_two
          _ ≤ (M₀ : ℝ) := hM₀_half
      -- Identify `Sr = Finset.Ioc M₀ N₀` by monotonicity of `m ↦ log ((m + r) / m)`
      have hSr_eq : Sr = Finset.Ioc M₀ N₀ := by
        ext m
        refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
        · have hmin_le : m_min ≤ m := Finset.min'_le Sr m hm
          have hm_hi : m ≤ N₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          have hM₀_lt : M₀ < m := by
            dsimp only [M₀]
            omega
          exact Finset.mem_Ioc.mpr ⟨hM₀_lt, hm_hi⟩
        · obtain ⟨hm_gt, hm_hi⟩ := Finset.mem_Ioc.mp hm
          have hm_ge_min : m_min ≤ m := by
            dsimp only [M₀] at hm_gt
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm_hi⟩, ?_⟩
          refine (Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega))
            (Nat.cast_pos.mpr (by omega))) ?_).trans hm_log
          have hr_div : ((m + r : ℕ) : ℝ) / (m : ℝ) = 1 + (r : ℝ) / (m : ℝ) := by
            push_cast
            field_simp [(Nat.cast_pos.mpr (by omega : 0 < m)).ne']
          have hmin_div : ((m_min + r : ℕ) : ℝ) / (m_min : ℝ) = 1 + (r : ℝ) / (m_min : ℝ) := by
            push_cast
            field_simp [hm_pos_r.ne']
          rw [hr_div, hmin_div]
          have hdiv_le : (r : ℝ) / (m : ℝ) ≤ (r : ℝ) / (m_min : ℝ) :=
            div_le_div_of_nonneg_left hr_pos.le hm_pos_r (Nat.cast_le.mpr hm_ge_min)
          linarith
      rw [hSr_eq]
      have hcov : N₀ ≤ 2 ^ K_blk * M₀ := by
        have hlt_pow : N₀ < 2 ^ K_blk := by
          dsimp only [K_blk]
          exact Nat.lt_pow_succ_log_self one_lt_two N₀
        exact hlt_pow.le.trans (Nat.le_mul_of_pos_right _ hM₀_ge1)
      rw [sum_Ioc_dyadic_split hM₀_ge1 hM₀_le_N₀ hcov]
      -- Bound each dyadic block `k ∈ range K_blk`
      have hblk_bd : ∀ k ∈ Finset.range K_blk,
          ‖∑ m ∈ Finset.Ioc (min N₀ (2 ^ k * M₀)) (min N₀ (2 ^ (k + 1) * M₀)),
              ((amp r m : ℝ) : ℂ) * CircleMethod.stdExp (logRatioPhase t₀ r m)‖ ≤
            (6 * C_Φ * C_vdc) *
              (√(t₀ * (r : ℝ) / (M₀ : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / (r : ℝ) +
                (N₀ : ℝ) ^ 2 / t₀ * ((r : ℝ) ^ 2)⁻¹) := by
        intro k _
        set M₁ : ℕ := min N₀ (2 ^ k * M₀)
        set M₂ : ℕ := min N₀ (2 ^ (k + 1) * M₀)
        have hpow_step : 2 ^ k * M₀ ≤ 2 ^ (k + 1) * M₀ :=
          Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ k))
        have hM12_le : M₁ ≤ M₂ := min_le_min_left N₀ hpow_step
        rcases eq_or_lt_of_le hM12_le with heq_empty | hM_lt
        · rw [heq_empty, Finset.Ioc_self, Finset.sum_empty, norm_zero]
          positivity
        · have hM₁_eq : M₁ = 2 ^ k * M₀ := by
            by_contra h_ne
            have hle_N₀ : N₀ ≤ 2 ^ k * M₀ := by
              rcases min_cases N₀ (2 ^ k * M₀) with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact min_eq_left_iff.mp h1
              · exact absurd h1 h_ne
            have h1 : M₁ = N₀ := min_eq_left hle_N₀
            have h2 : M₂ = N₀ := min_eq_left (hle_N₀.trans hpow_step)
            omega
          have hM₂_le_2M₁ : M₂ ≤ 2 * M₁ := by
            calc M₂ ≤ 2 ^ (k + 1) * M₀ := min_le_right _ _
              _ = 2 * (2 ^ k * M₀) := by
                  rw [pow_succ']
                  ring
              _ = 2 * M₁ := by rw [hM₁_eq]
          have hM₂_le_N₀ : M₂ ≤ N₀ := min_le_left _ _
          have hM₁_le_N₀ : M₁ ≤ N₀ := hM_lt.le.trans hM₂_le_N₀
          have hr_le_M₁ : r ≤ M₁ := by
            rw [hM₁_eq]
            exact hM₀_ge_r.trans (Nat.le_mul_of_pos_left M₀ (by positivity))
          -- Decompose `amp r m = P m * Q m` (`P` decreasing, `Q` increasing)
          let P : ℕ → ℝ := fun m ↦
            ((√((m : ℝ) * ((m + r : ℕ) : ℝ)) *
                Real.log (((m + r : ℕ) : ℝ) / (m : ℝ))))⁻¹ *
              (gaussianCutoff (2 * Real.pi * ((m : ℝ) * ((m + r : ℕ) : ℝ)) / t₀)).re
          let Q : ℕ → ℝ := fun m ↦
            Real.exp (-(G ^ 2 * Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 4))
          have hamp_eq : ∀ m ∈ Finset.Ioc M₁ M₂, amp r m = P m * Q m := by
            intro m hm
            have hm_gt0 : 0 < m := lt_of_lt_of_le (by omega) (Finset.mem_Ioc.mp hm).1.le
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_gt0
            have hmr_pos : (0 : ℝ) < ((m + r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            dsimp only [amp, P, Q]
            rw [Real.rpow_neg (mul_pos hm_pos hmr_pos).le, Real.sqrt_eq_rpow]
            ring
          obtain ⟨hD_mono, hD_lb⟩ := nearDiagDenom_mono_and_ge hr_pos
          have hP_nn : ∀ m ∈ Finset.Icc (M₁ + 1) M₂, 0 ≤ P m := by
            intro m hm
            have hm_ge_r : (r : ℝ) ≤ m := by
              have h1 := (Finset.mem_Icc.mp hm).1
              exact_mod_cast (show r ≤ m by omega)
            have hD_pos : 0 < √((m : ℝ) * ((m + r : ℕ) : ℝ)) *
                Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) := by
              have h := hD_lb m hm_ge_r
              rw [Nat.cast_add]
              linarith
            have hu_pos : 0 < 2 * Real.pi * ((m : ℝ) * ((m + r : ℕ) : ℝ)) / t₀ := by
              have hm_p : (0 : ℝ) < m := hr_pos.trans_le hm_ge_r
              have hmr_p : (0 : ℝ) < ((m + r : ℕ) : ℝ) := by positivity
              positivity
            exact mul_nonneg (inv_nonneg.mpr hD_pos.le) (re_gaussianCutoff_nonneg hu_pos)
          have hP_ub : ∀ m ∈ Finset.Icc (M₁ + 1) M₂, P m ≤ 2 * C_Φ / (r : ℝ) := by
            intro m hm
            have hm_ge_r : (r : ℝ) ≤ m := by
              have h1 := (Finset.mem_Icc.mp hm).1
              exact_mod_cast (show r ≤ m by omega)
            have hD_ge : (r : ℝ) / 2 ≤ √((m : ℝ) * ((m + r : ℕ) : ℝ)) *
                Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) := by
              simpa [Nat.cast_add] using hD_lb m hm_ge_r
            have hinv_D : (√((m : ℝ) * ((m + r : ℕ) : ℝ)) *
                Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)))⁻¹ ≤ 2 / (r : ℝ) := by
              have h1 := inv_anti₀ (half_pos hr_pos) hD_ge
              rwa [inv_div] at h1
            have hm_p : (0 : ℝ) < m := hr_pos.trans_le hm_ge_r
            have hmr_p : (0 : ℝ) < ((m + r : ℕ) : ℝ) := by positivity
            have hu_pos : 0 < 2 * Real.pi * ((m : ℝ) * ((m + r : ℕ) : ℝ)) / t₀ := by positivity
            have hgc_le : (gaussianCutoff (2 * Real.pi * ((m : ℝ) * ((m + r : ℕ) : ℝ)) / t₀)).re ≤
                C_Φ := by
              have h := (hΦ_bd _ hu_pos).trans
                (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_Φ.le)
              rwa [mul_one] at h
            calc P m ≤ (2 / (r : ℝ)) * C_Φ :=
                  mul_le_mul hinv_D hgc_le (re_gaussianCutoff_nonneg hu_pos) (by positivity)
              _ = 2 * C_Φ / (r : ℝ) := by ring
          have hP_dec : ∀ m ∈ Finset.Ico (M₁ + 1) M₂, P (m + 1) ≤ P m := by
            intro m hm
            have hm_ge_r : (r : ℝ) ≤ m := by
              have h1 := (Finset.mem_Ico.mp hm).1
              exact_mod_cast (show r ≤ m by omega)
            have hm_p : (0 : ℝ) < m := hr_pos.trans_le hm_ge_r
            have hD_m_pos : 0 < √((m : ℝ) * ((m + r : ℕ) : ℝ)) *
                Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) := by
              have h := hD_lb m hm_ge_r
              rw [Nat.cast_add]
              linarith
            have hm_le_m1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
            have hD_le : √((m : ℝ) * ((m + r : ℕ) : ℝ)) *
                Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) ≤
                √(((m + 1 : ℕ) : ℝ) * ((m + 1 + r : ℕ) : ℝ)) *
                  Real.log (((m + 1 + r : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
              simpa [Nat.cast_add] using hD_mono m ((m + 1 : ℕ) : ℝ) hm_ge_r hm_le_m1
            have hinv_le := inv_anti₀ hD_m_pos hD_le
            set u₁ : ℝ := 2 * Real.pi * ((m : ℝ) * ((m + r : ℕ) : ℝ)) / t₀
            set u₂ : ℝ := 2 * Real.pi * (((m + 1 : ℕ) : ℝ) * ((m + 1 + r : ℕ) : ℝ)) / t₀
            have hu₁_pos : 0 < u₁ := by
              dsimp only [u₁]
              have hmr_p : (0 : ℝ) < ((m + r : ℕ) : ℝ) := by positivity
              positivity
            have hu₁_lt_u₂ : u₁ < u₂ := by
              dsimp only [u₁, u₂]
              refine div_lt_div_of_pos_right ?_ ht₀_pos
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              exact_mod_cast (show m * (m + r) < (m + 1) * (m + 1 + r) by nlinarith)
            have hgc_dec : (gaussianCutoff u₂).re ≤ (gaussianCutoff u₁).re := by
              let dg : ℝ → ℝ := fun v ↦
                -((2 * √Real.pi * v)⁻¹ * Real.exp (-(Real.log v ^ 2 / 4)))
              have hdg_cont : ContinuousOn dg (Set.uIcc u₁ u₂) := by
                rw [Set.uIcc_of_le hu₁_lt_u₂.le]
                refine ContinuousOn.neg (ContinuousOn.mul
                  (ContinuousOn.inv₀ (by fun_prop) fun v (hv : v ∈ Set.Icc u₁ u₂) ↦ ?_)
                  (Real.continuous_exp.comp_continuousOn
                    ((((Real.continuousOn_log.mono fun v (hv : v ∈ Set.Icc u₁ u₂) ↦
                      (hu₁_pos.trans_le hv.1).ne').pow 2).div_const 4).neg)))
                have hv_pos : 0 < v := hu₁_pos.trans_le hv.1
                positivity
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun v : ℝ ↦ (gaussianCutoff v).re) (f' := dg)
                (fun v hv ↦ by
                  rw [Set.uIcc_of_le hu₁_lt_u₂.le] at hv
                  exact hasDerivAt_gaussianCutoff_re (hu₁_pos.trans_le hv.1))
                hdg_cont.intervalIntegrable
              have hint_le0 : (∫ v in u₁..u₂, dg v) ≤ 0 := by
                have h0 := intervalIntegral.integral_nonneg (μ := volume) hu₁_lt_u₂.le fun v hv ↦ by
                  have hv_pos : 0 < v := hu₁_pos.trans_le hv.1
                  change 0 ≤ -dg v
                  dsimp only [dg]
                  rw [neg_neg]
                  positivity
                rw [intervalIntegral.integral_neg] at h0
                linarith
              linarith
            exact mul_le_mul hinv_le hgc_dec
              (re_gaussianCutoff_nonneg (hu₁_pos.trans hu₁_lt_u₂)) (by positivity)
          have hQ_nn : ∀ m ∈ Finset.Icc (M₁ + 1) M₂, 0 ≤ Q m := fun _ _ ↦ (Real.exp_pos _).le
          have hQ_ub : ∀ m ∈ Finset.Icc (M₁ + 1) M₂, Q m ≤ 1 := fun m _ ↦
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          have hQ_inc : ∀ m ∈ Finset.Ico (M₁ + 1) M₂, Q m ≤ Q (m + 1) := by
            intro m hm
            have hm_gt0 : 0 < m := lt_of_lt_of_le (by omega) (Finset.mem_Ico.mp hm).1
            have hm_p : (0 : ℝ) < m := Nat.cast_pos.mpr hm_gt0
            have hm1_p : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
            have hm1r_ge : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + r : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.le_add_right _ _)
            have hm1r_p : (0 : ℝ) < ((m + 1 + r : ℕ) : ℝ) := hm1_p.trans_le hm1r_ge
            have hlog1_nn : 0 ≤ Real.log (((m + 1 + r : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
              Real.log_nonneg ((one_le_div hm1_p).mpr hm1r_ge)
            have hlog_dec : Real.log (((m + 1 + r : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
                Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) := by
              refine Real.log_le_log (div_pos hm1r_p hm1_p) ?_
              have hd1 : ((m + 1 + r : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
                  1 + (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
                push_cast
                field_simp [hm1_p.ne']
              have hd2 : ((m + r : ℕ) : ℝ) / (m : ℝ) = 1 + (r : ℝ) / (m : ℝ) := by
                push_cast
                field_simp [hm_p.ne']
              rw [hd1, hd2]
              have hm_le_m1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ m)
              have hdiv_le : (r : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (r : ℝ) / (m : ℝ) :=
                div_le_div_of_nonneg_left hr_pos.le hm_p hm_le_m1
              linarith
            have hsq_le := pow_le_pow_left₀ hlog1_nn hlog_dec 2
            exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg G])
          have hvar := bounded_var_of_dec_mul_inc hM_lt hP_nn hP_ub hP_dec hQ_nn hQ_ub hQ_inc
          have hsum_congr : (∑ m ∈ Finset.Ioc M₁ M₂,
              ((amp r m : ℝ) : ℂ) * CircleMethod.stdExp (logRatioPhase t₀ r m)) =
              ∑ m ∈ Finset.Ioc M₁ M₂,
                ((P m * Q m : ℝ) : ℂ) * CircleMethod.stdExp (logRatioPhase t₀ r m) :=
            Finset.sum_congr rfl fun m hm ↦ by rw [hamp_eq m hm]
          rw [hsum_congr]
          have habel := sum_Ioc_abel_norm_le hM_lt (fun m ↦ P m * Q m)
            (fun m ↦ CircleMethod.stdExp (logRatioPhase t₀ r m))
            (M := C_vdc * (√(t₀ * (r : ℝ) / (M₁ : ℝ)) + (M₁ : ℝ) ^ 2 / (t₀ * (r : ℝ))))
            fun m hm_lo hm_hi ↦
              hvdc_bd t₀ ht₀_pos r M₁ m hr1 hr_le_M₁ hm_lo (hm_hi.trans hM₂_le_2M₁)
          have hsqrt_M₁ : √(t₀ * (r : ℝ) / (M₁ : ℝ)) =
              √(t₀ * (r : ℝ) / (M₀ : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [hM₁_eq, Nat.cast_mul,
              show t₀ * (r : ℝ) / (((2 ^ k : ℕ) : ℝ) * (M₀ : ℝ)) =
                (t₀ * (r : ℝ) / (M₀ : ℝ)) * (((2 ^ k : ℕ) : ℝ))⁻¹ by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow ((2 ^ k : ℕ) : ℝ),
              ← Real.rpow_neg (by positivity)]
          have hM₁_sq : (M₁ : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hM₁_le_N₀) 2
          have hpart_le : C_vdc * (√(t₀ * (r : ℝ) / (M₁ : ℝ)) + (M₁ : ℝ) ^ 2 / (t₀ * (r : ℝ))) ≤
              C_vdc * (√(t₀ * (r : ℝ) / (M₀ : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
                (N₀ : ℝ) ^ 2 / (t₀ * (r : ℝ))) := by
            rw [hsqrt_M₁]
            gcongr
          calc ‖∑ m ∈ Finset.Ioc M₁ M₂,
                  ((P m * Q m : ℝ) : ℂ) * CircleMethod.stdExp (logRatioPhase t₀ r m)‖
              ≤ (3 * (2 * C_Φ / (r : ℝ))) *
                  (C_vdc * (√(t₀ * (r : ℝ) / (M₀ : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
                    (N₀ : ℝ) ^ 2 / (t₀ * (r : ℝ)))) :=
                habel.trans (mul_le_mul hvar hpart_le (by positivity) (by positivity))
            _ = (6 * C_Φ * C_vdc) *
                  (√(t₀ * (r : ℝ) / (M₀ : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / (r : ℝ) +
                    (N₀ : ℝ) ^ 2 / t₀ * ((r : ℝ) ^ 2)⁻¹) := by
                field_simp [hr_pos.ne', ht₀_pos.ne']
                ring
      -- Sum `hblk_bd` over `k ∈ range K_blk`
      have hsum_k := (norm_sum_le _ _).trans (Finset.sum_le_sum hblk_bd)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hsum_k
      have hgeom : ∑ k ∈ Finset.range K_blk,
          √(t₀ * (r : ℝ) / (M₀ : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / (r : ℝ) ≤
          8 * √(t₀ * η) * (r : ℝ)⁻¹ := by
        have hrew : (∑ k ∈ Finset.range K_blk,
            √(t₀ * (r : ℝ) / (M₀ : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / (r : ℝ)) =
            (√(t₀ * (r : ℝ) / (M₀ : ℝ)) * (r : ℝ)⁻¹) *
              ∑ k ∈ Finset.range K_blk, ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hsqrt_scale : √(t₀ * (r : ℝ) / (M₀ : ℝ)) ≤ 2 * √(t₀ * η) := by
          have hdiv_le : t₀ * (r : ℝ) / (M₀ : ℝ) ≤ 4 * (t₀ * η) := by
            have h1 := div_le_div_of_nonneg_left (mul_nonneg ht₀_pos.le hr_pos.le)
              (by positivity : 0 < (1 / (4 * η)) * (r : ℝ)) hM₀_scale
            refine h1.trans_eq ?_
            field_simp [hr_pos.ne', hη0.ne']
          have hsq4 : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          calc √(t₀ * (r : ℝ) / (M₀ : ℝ))
              ≤ √(4 * (t₀ * η)) := Real.sqrt_le_sqrt hdiv_le
            _ = 2 * √(t₀ * η) := by
                rw [Real.sqrt_mul (by norm_num), hsq4]
        rw [hrew]
        calc (√(t₀ * (r : ℝ) / (M₀ : ℝ)) * (r : ℝ)⁻¹) *
              (∑ k ∈ Finset.range K_blk, ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
            ≤ ((2 * √(t₀ * η)) * (r : ℝ)⁻¹) * 4 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right hsqrt_scale (by positivity))
                (sum_range_two_pow_neg_half_le K_blk)
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 8 * √(t₀ * η) * (r : ℝ)⁻¹ := by ring
      exact hsum_k.trans (mul_le_mul_of_nonneg_left
        (add_le_add hgeom (le_of_eq (by ring))) (by positivity))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
      positivity
  -- Sum `hinner_bd` over `r ∈ Icc 1 N₀`
  have hsum_r := (norm_sum_le _ _).trans (Finset.sum_le_sum hinner_bd)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_r
  have hlog_max : 1 + Real.log (max (N₀ : ℝ) 1) = 1 + Real.log (N₀ : ℝ) := by
    rw [max_eq_left (Nat.one_le_cast.mpr hN₀)]
  have hN₀_log_nn : 0 ≤ 1 + Real.log (N₀ : ℝ) := by
    have h1 := Real.log_nonneg (Nat.one_le_cast.mpr hN₀)
    linarith
  have hterm_r1 : 8 * √(t₀ * η) * (∑ r ∈ Finset.Icc 1 N₀, (r : ℝ)⁻¹) ≤
      8 * (1 + Real.log (N₀ : ℝ)) * √(t₀ * η) := by
    have h := (sum_Icc_inv_le_one_add_log N₀).trans_eq hlog_max
    calc 8 * √(t₀ * η) * (∑ r ∈ Finset.Icc 1 N₀, (r : ℝ)⁻¹)
        ≤ 8 * √(t₀ * η) * (1 + Real.log (N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 8 * (1 + Real.log (N₀ : ℝ)) * √(t₀ * η) := by ring
  have hterm_r2 : (K_blk : ℝ) * (N₀ : ℝ) ^ 2 / t₀ * (∑ r ∈ Finset.Icc 1 N₀, ((r : ℝ) ^ 2)⁻¹) ≤
      4 * (1 + Real.log (N₀ : ℝ)) * ((N₀ : ℝ) ^ 2 / t₀) := by
    have h1 : (K_blk : ℝ) * ((N₀ : ℝ) ^ 2 / t₀) ≤
        (2 * (1 + Real.log (N₀ : ℝ))) * ((N₀ : ℝ) ^ 2 / t₀) :=
      mul_le_mul_of_nonneg_right hK_blk_le (by positivity)
    calc (K_blk : ℝ) * (N₀ : ℝ) ^ 2 / t₀ * (∑ r ∈ Finset.Icc 1 N₀, ((r : ℝ) ^ 2)⁻¹)
        = ((K_blk : ℝ) * ((N₀ : ℝ) ^ 2 / t₀)) * (∑ r ∈ Finset.Icc 1 N₀, ((r : ℝ) ^ 2)⁻¹) := by
          ring
      _ ≤ ((2 * (1 + Real.log (N₀ : ℝ))) * ((N₀ : ℝ) ^ 2 / t₀)) * 2 :=
          mul_le_mul h1 (sum_Icc_inv_sq_le_two N₀)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 4 * (1 + Real.log (N₀ : ℝ)) * ((N₀ : ℝ) ^ 2 / t₀) := by ring
  have hscale_nn : 0 ≤ (1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀) := by
    positivity
  calc ‖∑ r ∈ Finset.Icc 1 N₀,
          ∑ m ∈ (Finset.Icc 1 N₀).filter
              (fun m ↦ Real.log (((m + r : ℕ) : ℝ) / (m : ℝ)) ≤ η),
            ((amp r m : ℝ) : ℂ) * CircleMethod.stdExp (logRatioPhase t₀ r m)‖
      ≤ (6 * C_Φ * C_vdc) *
          (8 * (1 + Real.log (N₀ : ℝ)) * √(t₀ * η) +
            4 * (1 + Real.log (N₀ : ℝ)) * ((N₀ : ℝ) ^ 2 / t₀)) :=
        hsum_r.trans (mul_le_mul_of_nonneg_left (add_le_add hterm_r1 hterm_r2) (by positivity))
    _ ≤ (6 * C_Φ * C_vdc) *
          (8 * ((1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hb_nn : 0 ≤ (1 + Real.log (N₀ : ℝ)) * ((N₀ : ℝ) ^ 2 / t₀) := by positivity
        linarith
    _ = (48 * C_Φ * C_vdc) *
          (1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀) := by ring
    _ ≤ C * (1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀) := by
        have hC_le : 48 * C_Φ * C_vdc ≤ C := by
          dsimp only [C]
          linarith
        have h1 : 0 ≤ (1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀) := hscale_nn
        calc (48 * C_Φ * C_vdc) * (1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀)
            = (48 * C_Φ * C_vdc) *
                ((1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀)) := by ring
          _ ≤ C * ((1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀)) :=
              mul_le_mul_of_nonneg_right hC_le h1
          _ = C * (1 + Real.log (N₀ : ℝ)) * (√(t₀ * η) + (N₀ : ℝ) ^ 2 / t₀) := by ring

end PaperLib.NumberTheory.CriticalLineMoments.MeanSquareZeta
