/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_3.LocalEulerFactor
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P3.ComplexAnalysis
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.FiniteHeckeL
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Slow Growth of Reciprocal Partial Hecke `L`-Functions on Horizontal Segments

This module establishes the slow-growth estimates near poles of `1 / L_{Σ_K - S}(χ, s)` for
every continuous Hecke character `χ : TauCeti.GlobalNumberFields.HeckeCharacter K` of any number
field `K` and any finite set `S` of places of `K` containing all archimedean places (or finite
set `S_f` of finite places):

1. **Local logarithmic-derivative partial fraction** (`exists_logDeriv_partialHeckeL_sub_sum_le`):
   applying Titchmarsh's Lemma α (`exists_norm_logDeriv_sub_sum_le_of_closedBall`) to the
   polynomial vertical-strip bound (`exists_norm_partialHeckeL_le_on_strip`) and the right
   half-plane lower bound (`inv_norm_partialHeckeL_le_dedekindZeta`).
2. **Slow growth on horizontal segments, Part I** (`exists_slow_growth_partialHeckeL`,
   `exists_slow_growth_partialHeckeLOfPlaces`, `exists_slow_growth_partialHeckeL_two_sided`):
   existence of `A > 0` such that:
   - for all sufficiently large `T`, there exists `t ∈ (T, T + 1)` with
     `|t| ^ (-A) < ‖L_{Σ_K - S}(χ, σ + it)‖` uniformly for `-1 ≤ σ ≤ 2`;
   - for every `B > 1` and all sufficiently large `T` (independently of `B`), there exists a
     measurable subset `E ⊆ [T, T + 1]` of Lebesgue measure `1 / B` such that
     `T ^ (-A * B) < ‖L_{Σ_K - S}(χ, σ + it)‖` for all `t ∈ [T, T + 1] \ E` and all
     `-1 ≤ σ ≤ 2`.
3. **Slow growth of derivatives of `1 / L_{Σ_K - S}(χ, s)`, Part II**
   (`exists_seq_iteratedDeriv_inv_partialHeckeL_le`,
   `exists_seq_iteratedDeriv_inv_partialHeckeLOfPlaces_le`):
   for every `m : ℕ`, existence of `A, β > 0` and a strictly increasing sequence `{T_k}_{k ∈ ℤ}`
   with `lim_{|k| → ∞} |T_k| = ∞` and `T_k = O(|k|)` such that
   `sup_{σ ∈ [-1, 2]} ‖∂_s^m (1 / L_{Σ_K - S}(χ, σ + i T_k))‖ ≤ A * |T_k| ^ β` for all `k ∈ ℤ`.
4. **Canonical specializations & non-vacuity witnesses**:
   specializations to the Dedekind zeta function `dedekindZetaC K`, primitive ray class
   `L`-functions `heckeLFunctionC ψ.character`, the Riemann zeta function `riemannZeta`
   (recovering Titchmarsh Theorem 9.7), and a concrete witness over `ℚ` with a nonempty set of
   places containing the archimedean place.

## Main declarations

* `TauCeti.LFunctions.finitePlacesOf`, `TauCeti.LFunctions.partialHeckeLOfPlaces`:
  transparent compatibility alias for `TauCeti.GlobalNumberFields.finitePlacesOf` and
  `S`-imprimitive Hecke `L`-function indexed by `Finset (Place K)`.
* `TauCeti.LFunctions.exists_logDeriv_partialHeckeL_sub_sum_le`:
  local partial-fraction bound for `logDeriv (partialHeckeL χ S)`.
* `TauCeti.LFunctions.exists_slow_growth_partialHeckeL_two_sided`,
  `TauCeti.LFunctions.exists_slow_growth_partialHeckeL`,
  `TauCeti.LFunctions.exists_slow_growth_partialHeckeLOfPlaces`:
  existential and measure-exception horizontal lower bounds for `partialHeckeL`.
* `TauCeti.LFunctions.exists_seq_iteratedDeriv_inv_partialHeckeL_le`,
  `TauCeti.LFunctions.exists_seq_iteratedDeriv_inv_partialHeckeLOfPlaces_le`:
  polynomial bounds on `∂_s^m (1 / L_{Σ_K - S}(χ, s))` along a bilateral sequence `T : ℤ → ℝ`.
* `TauCeti.LFunctions.exists_slow_growth_dedekindZetaC`,
  `TauCeti.LFunctions.exists_seq_iteratedDeriv_inv_dedekindZetaC_le`,
  `TauCeti.LFunctions.exists_slow_growth_heckeLFunctionC`,
  `TauCeti.LFunctions.exists_seq_iteratedDeriv_inv_heckeLFunctionC_le`,
  `TauCeti.LFunctions.exists_slow_growth_riemannZeta`,
  `TauCeti.LFunctions.exists_seq_iteratedDeriv_inv_riemannZeta_le`:
  specializations to Dedekind zeta, ray class Hecke `L`-functions, and `riemannZeta`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Ch. III §3.9 (Lemma α)
  and Ch. IX §9.7 (Theorem 9.7).
* S. Lang, *Algebraic Number Theory*, Ch. XVII §2, Proposition 2.7.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory Metric NumberField Set
  TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal NumberField Topology

namespace TauCeti.LFunctions

open PaperLib.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### Section 1: Place-indexed partial Hecke `L`-functions -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The finite places contained in a finite set `S` of places of `K`.
Transparent compatibility alias for `TauCeti.GlobalNumberFields.finitePlacesOf`. -/
abbrev finitePlacesOf (S : Finset (Place K)) : Finset (HeightOneSpectrum (𝓞 K)) :=
  TauCeti.GlobalNumberFields.finitePlacesOf S

omit [NumberField K] in
/-- Defining formula for `TauCeti.LFunctions.finitePlacesOf` as the preimage along `Sum.inl`. -/
theorem finitePlacesOf_def (S : Finset (Place K)) :
    LFunctions.finitePlacesOf S = S.preimage Sum.inl Sum.inl_injective.injOn :=
  TauCeti.GlobalNumberFields.finitePlacesOf_def S

omit [NumberField K] in
/-- Membership characterization for `TauCeti.LFunctions.finitePlacesOf`. -/
theorem mem_finitePlacesOf {S : Finset (Place K)} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ LFunctions.finitePlacesOf S ↔ (Sum.inl v : Place K) ∈ S :=
  TauCeti.GlobalNumberFields.mem_finitePlacesOf_iff

/-- The `S`-imprimitive Hecke `L`-function `L_{Σ_K - S}(χ, s)` attached to a Hecke character `χ`
and a finite set `S` of places of `K` (deleting the Euler factors at all finite places in `S`,
as well as all archimedean factors). -/
def partialHeckeLOfPlaces (χ : HeckeCharacter K) (S : Finset (Place K)) (s : ℂ) : ℂ :=
  partialHeckeL χ (TauCeti.GlobalNumberFields.finitePlacesOf S) s

/-- Defining formula for `partialHeckeLOfPlaces`. -/
theorem partialHeckeLOfPlaces_def (χ : HeckeCharacter K) (S : Finset (Place K)) (s : ℂ) :
    partialHeckeLOfPlaces χ S s = partialHeckeL χ (LFunctions.finitePlacesOf S) s := (rfl)

/-- Functional equality expressing `partialHeckeLOfPlaces` via `partialHeckeL`. -/
@[simp]
theorem partialHeckeLOfPlaces_eq_partialHeckeL (χ : HeckeCharacter K) (S : Finset (Place K)) :
    partialHeckeLOfPlaces χ S = partialHeckeL χ (LFunctions.finitePlacesOf S) :=
  funext fun _ ↦ rfl

/-! ### Section 2: Local logarithmic-derivative partial fraction for `partialHeckeL` -/

/-- Local partial-fraction data on `closedBall (σ₀ + i (T + 1/2)) r` for `partialHeckeL χ S`:
uniformly for all `T : ℝ` with `T₀ ≤ |T|`, the logarithmic derivative minus the sum over zeros
in `closedBall s₀ (r / 2)` is bounded by `C_ld * Real.log |T|` on `closedBall s₀ (r / 4)`,
and the total zero multiplicity in `closedBall s₀ (r / 2)` is bounded by `C_cnt * Real.log |T|`. -/
theorem exists_logDeriv_partialHeckeL_sub_sum_le
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (σ₀ r C_cnt C_ld T₀ : ℝ),
      2 ≤ σ₀ ∧ 1 < σ₀ + χ.shift ∧ r = 4 * (σ₀ + 2) ∧ 0 < C_cnt ∧ 0 < C_ld ∧
      Real.exp 1 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ |T| →
        let s₀ : ℂ := (σ₀ : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I
        AnalyticOnNhd ℂ (partialHeckeL χ S) (closedBall s₀ r) ∧
        partialHeckeL χ S s₀ ≠ 0 ∧
        ∃ Z : Finset ℂ,
          (∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ closedBall s₀ (r / 2) ∧ partialHeckeL χ S ρ = 0) ∧
          (∑ ρ ∈ Z, (analyticOrderNatAt (partialHeckeL χ S) ρ : ℝ)) ≤ C_cnt * Real.log |T| ∧
          ∀ s ∈ closedBall s₀ (r / 4), partialHeckeL χ S s ≠ 0 →
            ‖logDeriv (partialHeckeL χ S) s -
              ∑ ρ ∈ Z, (analyticOrderNatAt (partialHeckeL χ S) ρ : ℂ) / (s - ρ)‖ ≤
                C_ld * Real.log |T| := by
  set σ₀ : ℝ := max 2 (2 - χ.shift)
  have hσ₀_ge2 : 2 ≤ σ₀ := le_max_left _ _
  have hσ₀_shift : 1 < σ₀ + χ.shift := by linarith [le_max_right (2 : ℝ) (2 - χ.shift)]
  set r : ℝ := 4 * (σ₀ + 2)
  have hr_pos : 0 < r := by positivity
  obtain ⟨N, A₁, T_s, hA₁, hT_s, hstrip⟩ :=
    exists_norm_partialHeckeL_le_on_strip χ S (a := σ₀ - r) (b := σ₀ + r) (by linarith)
  set ζ₀ : ℝ := (NumberField.dedekindZeta K ((σ₀ + χ.shift : ℝ) : ℂ)).re
  have hζ₀_pos : 0 < ζ₀ := by
    have h := inv_norm_partialHeckeL_le_dedekindZeta χ S (s := (σ₀ : ℂ)) (by simpa using hσ₀_shift)
    simpa [ζ₀] using h.2.1
  set t_avg : ℝ := heckeAvgImShift χ.unitaryPart
  set C_mul : ℝ := max 1 (A₁ * (2 : ℝ) ^ N * ζ₀)
  have hC_mul_ge1 : 1 ≤ C_mul := le_max_left _ _
  have hC_mul_pos : 0 < C_mul := lt_of_lt_of_le zero_lt_one hC_mul_ge1
  set A₂ : ℝ := (N : ℝ) + Real.log C_mul + 1
  have hA₂_pos : 0 < A₂ := by
    have hlog_nn : 0 ≤ Real.log C_mul := Real.log_nonneg hC_mul_ge1
    positivity
  set T₀ : ℝ := max (max (Real.exp 1) (T_s + r + 2)) (max (r + |t_avg| + 2) (r + 2))
  have hT₀_ge_e : Real.exp 1 ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨σ₀, r, A₂ / Real.log 2, 48 * A₂ / r, T₀,
    hσ₀_ge2, hσ₀_shift, rfl, div_pos hA₂_pos hlog2_pos, by positivity, hT₀_ge_e, ?_⟩
  intro T hT
  set s₀ : ℂ := (σ₀ : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I
  have hs₀_re : s₀.re = σ₀ := by simp [s₀]
  have hs₀_im : s₀.im = T + 1 / 2 := by simp [s₀]
  have hlogT_ge1 : 1 ≤ Real.log |T| := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (hT₀_ge_e.trans hT)
  have hT_pos : 0 < |T| := lt_of_lt_of_le (Real.exp_pos 1) (hT₀_ge_e.trans hT)
  have hT_gt_Ts : T_s + r + 2 ≤ |T| := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT_gt_avg : r + |t_avg| + 2 ≤ |T| := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT_gt_r : r + 2 ≤ |T| := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hz_bounds : ∀ z ∈ closedBall s₀ r,
      σ₀ - r ≤ z.re ∧ z.re ≤ σ₀ + r ∧ T_s < |z.im| ∧ |z.im| ≤ 2 * |T| ∧ z.im ≠ -t_avg := by
    intro z hz
    have hdist : ‖z - s₀‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hre_diff : |z.re - σ₀| ≤ r := by
      have h := Complex.abs_re_le_norm (z - s₀)
      simpa only [sub_re, hs₀_re] using h.trans hdist
    have him_diff : |z.im - (T + 1 / 2)| ≤ r := by
      have h := Complex.abs_im_le_norm (z - s₀)
      simpa only [sub_im, hs₀_im] using h.trans hdist
    have him_T : |z.im - T| ≤ r + 1 / 2 := by
      have htri : |z.im - T| ≤ |z.im - (T + 1 / 2)| + |(T + 1 / 2) - T| :=
        abs_sub_le z.im (T + 1 / 2) T
      have hhalf : |(T + 1 / 2) - T| = 1 / 2 := by norm_num
      linarith
    have habs_sub := abs_sub_abs_le_abs_sub T z.im
    rw [abs_sub_comm T z.im] at habs_sub
    have habs_add := abs_sub_abs_le_abs_sub z.im T
    refine ⟨by linarith [(abs_le.mp hre_diff).1], by linarith [(abs_le.mp hre_diff).2],
      by linarith, by linarith, fun hEq ↦ ?_⟩
    have hzim_eq : |z.im| = |t_avg| := by rw [hEq, abs_neg]
    linarith
  have hf_an : AnalyticOnNhd ℂ (partialHeckeL χ S) (closedBall s₀ r) := fun z hz ↦
    analyticOnNhd_partialHeckeL_of_im_ne_neg_avgImShift χ S z (hz_bounds z hz).2.2.2.2
  have hs₀_inv := inv_norm_partialHeckeL_le_dedekindZeta χ S (s := s₀)
    (by rw [hs₀_re]; exact hσ₀_shift)
  have hs₀_ne : partialHeckeL χ S s₀ ≠ 0 := hs₀_inv.1
  have hs₀_inv_le : ‖partialHeckeL χ S s₀‖⁻¹ ≤ ζ₀ := by simpa only [hs₀_re, ζ₀] using hs₀_inv.2.2
  have hM_pos : 0 < A₂ * Real.log |T| := mul_pos hA₂_pos (lt_of_lt_of_le zero_lt_one hlogT_ge1)
  have hbound : ∀ z ∈ closedBall s₀ r,
      ‖partialHeckeL χ S z‖ ≤ Real.exp (A₂ * Real.log |T|) * ‖partialHeckeL χ S s₀‖ := by
    intro z hz
    obtain ⟨hre_lo, hre_hi, him_gt, him_le, _⟩ := hz_bounds z hz
    have hfz : ‖partialHeckeL χ S z‖ ≤ A₁ * (2 * |T|) ^ N :=
      (hstrip z hre_lo hre_hi him_gt).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) him_le N) hA₁.le)
    have hnorm_s₀_pos : 0 < ‖partialHeckeL χ S s₀‖ := norm_pos_iff.mpr hs₀_ne
    have hζ_mul : 1 ≤ ζ₀ * ‖partialHeckeL χ S s₀‖ := by
      have h1 := (inv_le_iff_one_le_mul₀' hnorm_s₀_pos).mp hs₀_inv_le
      linarith
    have hpow_exp : C_mul * |T| ^ N ≤ Real.exp (A₂ * Real.log |T|) := by
      rw [← Real.exp_log hC_mul_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos hT_pos,
        ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlog_nn : 0 ≤ Real.log C_mul := Real.log_nonneg hC_mul_ge1
      dsimp only [A₂]
      nlinarith
    calc ‖partialHeckeL χ S z‖
        ≤ A₁ * (2 * |T|) ^ N := hfz
      _ = A₁ * (2 : ℝ) ^ N * |T| ^ N := by rw [mul_pow]; ring
      _ ≤ (A₁ * (2 : ℝ) ^ N * |T| ^ N) * (ζ₀ * ‖partialHeckeL χ S s₀‖) :=
          le_mul_of_one_le_right (by positivity) hζ_mul
      _ = (A₁ * (2 : ℝ) ^ N * ζ₀) * |T| ^ N * ‖partialHeckeL χ S s₀‖ := by ring
      _ ≤ C_mul * |T| ^ N * ‖partialHeckeL χ S s₀‖ := by
          gcongr; exact le_max_right _ _
      _ ≤ Real.exp (A₂ * Real.log |T|) * ‖partialHeckeL χ S s₀‖ :=
          mul_le_mul_of_nonneg_right hpow_exp hnorm_s₀_pos.le
  obtain ⟨Z, hZ_mem, hZ_cnt, hZ_ld⟩ :=
    exists_norm_logDeriv_sub_sum_le_of_closedBall hr_pos hM_pos hf_an hs₀_ne hbound
  refine ⟨hf_an, hs₀_ne, Z, hZ_mem, ?_, ?_⟩
  · simpa only [mul_div_right_comm] using hZ_cnt
  · intro s hs hfs
    have h := hZ_ld s hs hfs
    exact h.trans_eq (by ring)

/-! ### Section 3: Theorem B.6.1.7 (Slow growth near the poles of `1 / L_{Σ_K - S}(χ, s)` — I) -/

/-- **Two-sided measure-exception lower bound** for `partialHeckeL χ S`: there exist `A > 0` and
`T₀ ≥ exp 1` (independent of `B`) such that for every `B > 1` and every `T : ℝ` with `T₀ ≤ |T|`,
there is a measurable subset `E ⊆ [T, T + 1]` of Lebesgue measure `1 / B` away from which
`|T| ^ (-(A * B)) < ‖partialHeckeL χ S (σ + it)‖` uniformly for `-1 ≤ σ ≤ 2`. -/
theorem exists_slow_growth_partialHeckeL_measure_two_sided
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (A T₀ : ℝ), 0 < A ∧ Real.exp 1 ≤ T₀ ∧
      ∀ B : ℝ, 1 < B → ∀ T : ℝ, T₀ ≤ |T| →
        ∃ E : Set ℝ, E ⊆ Set.Icc T (T + 1) ∧ MeasurableSet E ∧
          volume E = ENNReal.ofReal (1 / B) ∧
          ∀ t ∈ Set.Icc T (T + 1) \ E, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
            |T| ^ (-(A * B)) < ‖partialHeckeL χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨σ₀, r, C_cnt, C_ld, T₁, hσ₀_ge2, hσ₀_shift, hr_eq, hC_cnt, hC_ld, hT₁_e, hld⟩ :=
    exists_logDeriv_partialHeckeL_sub_sum_le χ S
  have hr_pos : 0 < r := by linarith
  set ζ₀ : ℝ := (NumberField.dedekindZeta K ((σ₀ + χ.shift : ℝ) : ℂ)).re
  have hζ₀_pos : 0 < ζ₀ := by
    have h := inv_norm_partialHeckeL_le_dedekindZeta χ S (s := (σ₀ : ℂ)) (by simpa using hσ₀_shift)
    simpa [ζ₀] using h.2.1
  set A : ℝ := |Real.log ζ₀| + (2 + max 0 (Real.log r)) * C_cnt + C_ld * (σ₀ + 1) + 1
  have hA_pos : 0 < A := by
    have h1 : 0 ≤ |Real.log ζ₀| := abs_nonneg _
    have h2 : 0 ≤ (2 + max 0 (Real.log r)) * C_cnt :=
      mul_nonneg (by linarith [le_max_left (0 : ℝ) (Real.log r)]) hC_cnt.le
    have h3 : 0 ≤ C_ld * (σ₀ + 1) := mul_nonneg hC_ld.le (by linarith)
    linarith
  refine ⟨A, T₁, hA_pos, hT₁_e, fun B hB T hT ↦ ?_⟩
  obtain ⟨hf_an, _, Z, hZ_mem, hZ_cnt, hZ_ld⟩ := hld T hT
  set s₀ : ℂ := (σ₀ : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I
  set m : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt (partialHeckeL χ S) ρ
  obtain ⟨E, hE_sub, hE_meas, hE_vol, hE_good⟩ :=
    exists_measurableSet_measure_eq_and_sum_log_abs_sub_ge T hB Z m
  refine ⟨E, hE_sub, hE_meas, hE_vol, fun t ht σ hσ ↦ ?_⟩
  have ht_Icc : t ∈ Set.Icc T (T + 1) := ht.1
  obtain ⟨hZ_im, hsum_log_ge⟩ := hE_good t ht
  have hmem_quarter : ∀ u ∈ Set.Icc (-1 : ℝ) σ₀,
      ((u : ℂ) + (t : ℂ) * Complex.I) ∈ closedBall s₀ (r / 4) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm]
    have hsub : ((u : ℂ) + (t : ℂ) * Complex.I) - s₀ =
        ((u - σ₀ : ℝ) : ℂ) + ((t - (T + 1 / 2) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s₀]
    rw [hsub]
    have htri := Complex.norm_le_abs_re_add_abs_im
      (((u - σ₀ : ℝ) : ℂ) + ((t - (T + 1 / 2) : ℝ) : ℂ) * Complex.I)
    have hre : |(((u - σ₀ : ℝ) : ℂ) + ((t - (T + 1 / 2) : ℝ) : ℂ) * Complex.I).re| ≤ σ₀ + 1 := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have him : |(((u - σ₀ : ℝ) : ℂ) + ((t - (T + 1 / 2) : ℝ) : ℂ) * Complex.I).im| ≤ 1 / 2 := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, abs_le]
      exact ⟨by linarith [ht_Icc.1], by linarith [ht_Icc.2]⟩
    linarith
  have hf_an_seg : ∀ u ∈ Set.Icc (-1 : ℝ) σ₀,
      AnalyticAt ℂ (partialHeckeL χ S) ((u : ℂ) + (t : ℂ) * Complex.I) := fun u hu ↦
    hf_an _ (closedBall_subset_closedBall (by linarith) (hmem_quarter u hu))
  have hf_ne_seg : ∀ u ∈ Set.Icc (-1 : ℝ) σ₀,
      partialHeckeL χ S ((u : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro u hu h0
    have hmem_half : ((u : ℂ) + (t : ℂ) * Complex.I) ∈ closedBall s₀ (r / 2) :=
      closedBall_subset_closedBall (by linarith) (hmem_quarter u hu)
    have hmemZ : ((u : ℂ) + (t : ℂ) * Complex.I) ∈ Z := (hZ_mem _).mpr ⟨hmem_half, h0⟩
    have him := hZ_im _ hmemZ
    simp at him
  have hint := abs_log_norm_sub_sum_le_of_logDeriv_bound (by linarith : (-1 : ℝ) ≤ σ₀)
    hf_an_seg hf_ne_seg hZ_im
    (fun u hu ↦ hZ_ld _ (hmem_quarter u hu) (hf_ne_seg u hu))
    σ ⟨hσ.1, hσ.2.trans hσ₀_ge2⟩
  have hlog_σ₀ : -Real.log ζ₀ ≤ Real.log ‖partialHeckeL χ S ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have hinv := inv_norm_partialHeckeL_le_dedekindZeta χ S
      (s := (σ₀ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ₀_shift)
    have hnorm_pos : 0 < ‖partialHeckeL χ S ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr hinv.1
    have hle : Real.log (‖partialHeckeL χ S ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤ Real.log ζ₀ := by
      refine Real.log_le_log (inv_pos.mpr hnorm_pos) ?_
      simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, ζ₀] using hinv.2.2
    rw [Real.log_inv] at hle
    linarith
  have hsum_diff :
      ∑ ρ ∈ Z, (m ρ : ℝ) * Real.log |t - ρ.im| -
        (∑ ρ ∈ Z, (m ρ : ℝ)) * max 0 (Real.log r) ≤
      ∑ ρ ∈ Z, (m ρ : ℝ) *
        (Real.log ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ -
          Real.log ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ‖) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hne_im : t ≠ ρ.im := (hZ_im ρ hρ).symm
    have habs_pos : 0 < |t - ρ.im| := abs_pos.mpr (sub_ne_zero.mpr hne_im)
    have h1 : |t - ρ.im| ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := by
      have h := Complex.abs_im_le_norm (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
      simpa only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add] using h
    have hlog1 : Real.log |t - ρ.im| ≤ Real.log ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ :=
      Real.log_le_log habs_pos h1
    have hne_σ₀ : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, zero_im] at him
      exact hne_im (sub_eq_zero.mp him)
    have h2 : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ ≤ r := by
      have hρ_half : ‖ρ - s₀‖ ≤ r / 2 := by
        simpa only [mem_closedBall, dist_eq_norm] using ((hZ_mem ρ).mp hρ).1
      have hσ₀_q : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - s₀‖ ≤ r / 4 := by
        simpa only [mem_closedBall, dist_eq_norm] using
          hmem_quarter σ₀ ⟨by linarith, le_rfl⟩
      have htri : ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ ≤
          ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - s₀‖ + ‖s₀ - ρ‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - s₀) (s₀ - ρ)
      rw [norm_sub_rev s₀ ρ] at htri
      linarith
    have hlog2 : Real.log ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ ≤ max 0 (Real.log r) :=
      (Real.log_le_log (norm_pos_iff.mpr hne_σ₀) h2).trans (le_max_right _ _)
    linarith
  have hT_pos : 0 < |T| := lt_of_lt_of_le (Real.exp_pos 1) (hT₁_e.trans hT)
  have hlogT_ge1 : 1 ≤ Real.log |T| := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (hT₁_e.trans hT)
  have hN_nn : 0 ≤ ∑ ρ ∈ Z, (m ρ : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h1 : -(2 * B + max 0 (Real.log r)) * (C_cnt * Real.log |T|) ≤
      ∑ ρ ∈ Z, (m ρ : ℝ) * Real.log |t - ρ.im| -
        (∑ ρ ∈ Z, (m ρ : ℝ)) * max 0 (Real.log r) := by
    have hcoeff_nn : 0 ≤ 2 * B + max 0 (Real.log r) := by
      linarith [le_max_left (0 : ℝ) (Real.log r)]
    have hmul : (2 * B + max 0 (Real.log r)) * (∑ ρ ∈ Z, (m ρ : ℝ)) ≤
        (2 * B + max 0 (Real.log r)) * (C_cnt * Real.log |T|) :=
      mul_le_mul_of_nonneg_left hZ_cnt hcoeff_nn
    linarith
  have h2 : C_ld * Real.log |T| * (σ₀ - σ) ≤ C_ld * (σ₀ + 1) * Real.log |T| := by
    have hσ_diff : σ₀ - σ ≤ σ₀ + 1 := by linarith [hσ.1]
    have hnn : 0 ≤ C_ld * Real.log |T| := mul_nonneg hC_ld.le (by linarith)
    nlinarith
  have hlog_lower : -(A * B) * Real.log |T| <
      Real.log ‖partialHeckeL χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have habs_lo := (abs_le.mp hint).1
    have hneg_abs : -|Real.log ζ₀| ≤ -Real.log ζ₀ := neg_le_neg (le_abs_self _)
    have hB_ge1 : 1 ≤ B := hB.le
    have hmax_nn : 0 ≤ max 0 (Real.log r) := le_max_left _ _
    have hcomb1 : |Real.log ζ₀| ≤ |Real.log ζ₀| * B * Real.log |T| := by
      have hB1 : 1 ≤ B * Real.log |T| := by nlinarith
      nlinarith [abs_nonneg (Real.log ζ₀)]
    have hcomb2 : (2 * B + max 0 (Real.log r)) * C_cnt ≤
        (2 + max 0 (Real.log r)) * C_cnt * B := by
      nlinarith [mul_nonneg hmax_nn hC_cnt.le]
    have hcomb3 : C_ld * (σ₀ + 1) ≤ C_ld * (σ₀ + 1) * B := by
      nlinarith [mul_nonneg hC_ld.le (show 0 ≤ σ₀ + 1 by linarith)]
    have hstrict : (0 : ℝ) < B * Real.log |T| := by positivity
    have hAB_eq : A * B * Real.log |T| =
        |Real.log ζ₀| * B * Real.log |T| +
        ((2 + max 0 (Real.log r)) * C_cnt * B) * Real.log |T| +
        (C_ld * (σ₀ + 1) * B) * Real.log |T| +
        B * Real.log |T| := by
      dsimp only [A]; ring
    have hlogT_pos : 0 < Real.log |T| := lt_of_lt_of_le zero_lt_one hlogT_ge1
    nlinarith [mul_le_mul_of_nonneg_right hcomb2 hlogT_pos.le,
      mul_le_mul_of_nonneg_right hcomb3 hlogT_pos.le]
  have hnorm_pos : 0 < ‖partialHeckeL χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (hf_ne_seg σ ⟨hσ.1, hσ.2.trans hσ₀_ge2⟩)
  rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_log hnorm_pos, Real.exp_lt_exp]
  linarith

/-- **Two-sided existential slow-growth lower bound** for `partialHeckeL χ S`: there exist `A > 0`
and `T₀ > 1` such that for every `T : ℝ` with `T₀ ≤ |T|`, the open interval `(T, T + 1)` contains
a real number `t` satisfying `|t| ^ (-A) < ‖partialHeckeL χ S (σ + it)‖` for all
`-1 ≤ σ ≤ 2`. -/
theorem exists_slow_growth_partialHeckeL_two_sided
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (A T₀ : ℝ), 0 < A ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ |T| →
        ∃ t ∈ Set.Ioo T (T + 1), ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          |t| ^ (-A) < ‖partialHeckeL χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨A₁, T₁, hA₁, hT₁_e, hmeas⟩ :=
    exists_slow_growth_partialHeckeL_measure_two_sided χ S
  set T₀ : ℝ := max T₁ 4
  have hT₀_ge4 : 4 ≤ T₀ := le_max_right _ _
  refine ⟨4 * A₁, T₀, by positivity, by linarith, fun T hT ↦ ?_⟩
  have hT_ge_T₁ : T₁ ≤ |T| := (le_max_left _ _).trans hT
  have hT_ge4 : 4 ≤ |T| := hT₀_ge4.trans hT
  obtain ⟨E, hE_sub, hE_meas, hE_vol, hE_good⟩ := hmeas 2 one_lt_two T hT_ge_T₁
  have hne : (Set.Ioo T (T + 1) \ E).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle : volume (Set.Ioo T (T + 1)) ≤ volume E := measure_mono hempty
    rw [Real.volume_Ioo, add_sub_cancel_left, hE_vol] at hle
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < ENNReal.ofReal (1 : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact not_lt_of_ge hle hlt
  obtain ⟨t, ht_Ioo, ht_notE⟩ := hne
  refine ⟨t, ht_Ioo, fun σ hσ ↦ ?_⟩
  have hbd := hE_good t ⟨Set.Ioo_subset_Icc_self ht_Ioo, ht_notE⟩ σ hσ
  have ht_gt2 : 2 < |t| := by
    rcases le_or_gt 0 T with hTnn | hTneg
    · rw [abs_of_nonneg hTnn] at hT_ge4
      rw [abs_of_pos (by linarith [ht_Ioo.1])]
      linarith [ht_Ioo.1]
    · rw [abs_of_neg hTneg] at hT_ge4
      rw [abs_of_neg (by linarith [ht_Ioo.2])]
      linarith [ht_Ioo.2]
  have hT_le_sq : |T| ≤ |t| ^ (2 : ℕ) := by
    have habs_diff : |T| ≤ |t| + 1 := by
      rcases le_or_gt 0 T with hTnn | hTneg
      · rw [abs_of_nonneg hTnn, abs_of_pos (by linarith [ht_Ioo.1])]; linarith [ht_Ioo.1]
      · rw [abs_of_neg hTneg] at hT_ge4 ⊢
        rw [abs_of_neg (by linarith [ht_Ioo.2])]; linarith [ht_Ioo.2]
    nlinarith
  have hpow_le : |t| ^ (-(4 * A₁)) ≤ |T| ^ (-(A₁ * 2)) := by
    have hT_pos : 0 < |T| := by linarith
    have ht_pos : 0 < |t| := by linarith
    calc |t| ^ (-(4 * A₁))
        = (|t| ^ (2 : ℕ)) ^ (-(A₁ * 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
      _ ≤ |T| ^ (-(A₁ * 2)) :=
          Real.rpow_le_rpow_of_nonpos hT_pos hT_le_sq (by linarith)
  exact lt_of_le_of_lt hpow_le hbd

/-- **Slow growth near the poles of `1 / L_{Σ_K - S}(χ, s)` — Part I (finite-place form)**:
for every number field `K`, continuous Hecke character `χ`, and finite set `S` of finite places,
there exist `A > 0` and `T₀ > 1` (independent of `B`) such that:
1. For every `T ≥ T₀`, there exists `t ∈ (T, T + 1)` with
   `|t| ^ (-A) < ‖partialHeckeL χ S (σ + it)‖` for all `-1 ≤ σ ≤ 2`.
2. For every `B > 1` and every `T ≥ T₀`, there exists a measurable subset `E ⊆ [T, T + 1]` of
   Lebesgue measure `1 / B` such that `T ^ (-(A * B)) < ‖partialHeckeL χ S (σ + it)‖` for all
   `t ∈ [T, T + 1] \ E` and all `-1 ≤ σ ≤ 2`. -/
theorem exists_slow_growth_partialHeckeL
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ (A T₀ : ℝ), 0 < A ∧ 1 < T₀ ∧
      (∀ T : ℝ, T₀ ≤ T →
        ∃ t ∈ Set.Ioo T (T + 1), ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          |t| ^ (-A) < ‖partialHeckeL χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ∧
      (∀ B : ℝ, 1 < B → ∀ T : ℝ, T₀ ≤ T →
        ∃ E : Set ℝ, E ⊆ Set.Icc T (T + 1) ∧ MeasurableSet E ∧
          volume E = ENNReal.ofReal (1 / B) ∧
          ∀ t ∈ Set.Icc T (T + 1) \ E, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
            T ^ (-(A * B)) < ‖partialHeckeL χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  obtain ⟨A₁, T₁, hA₁, hT₁_e, hmeas⟩ :=
    exists_slow_growth_partialHeckeL_measure_two_sided χ S
  obtain ⟨A₂, T₂, hA₂, hT₂, hex⟩ := exists_slow_growth_partialHeckeL_two_sided χ S
  set A : ℝ := max A₁ A₂
  set T₀ : ℝ := max T₁ T₂
  have hA_pos : 0 < A := lt_of_lt_of_le hA₁ (le_max_left _ _)
  have hT₀_gt1 : 1 < T₀ := lt_of_lt_of_le hT₂ (le_max_right _ _)
  refine ⟨A, T₀, hA_pos, hT₀_gt1, ?_, ?_⟩
  · intro T hT
    have hT_pos : 0 < T := lt_of_lt_of_le (lt_trans zero_lt_one hT₀_gt1) hT
    have hT_abs : T₂ ≤ |T| := by
      rw [abs_of_pos hT_pos]; exact (le_max_right _ _).trans hT
    obtain ⟨t, ht, hbd⟩ := hex T hT_abs
    refine ⟨t, ht, fun σ hσ ↦ ?_⟩
    have ht_ge1 : 1 ≤ |t| := by
      rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    have hle : |t| ^ (-A) ≤ |t| ^ (-A₂) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (neg_le_neg (le_max_right _ _))
    exact lt_of_le_of_lt hle (hbd σ hσ)
  · intro B hB T hT
    have hT_pos : 0 < T := lt_of_lt_of_le (lt_trans zero_lt_one hT₀_gt1) hT
    have hT_ge1 : 1 ≤ T := (hT₀_gt1.trans_le hT).le
    have hT_abs : T₁ ≤ |T| := by
      rw [abs_of_pos hT_pos]; exact (le_max_left _ _).trans hT
    obtain ⟨E, hE_sub, hE_meas, hE_vol, hE_good⟩ := hmeas B hB T hT_abs
    refine ⟨E, hE_sub, hE_meas, hE_vol, fun t ht σ hσ ↦ ?_⟩
    have hbd := hE_good t ht σ hσ
    rw [abs_of_pos hT_pos] at hbd
    have hle : T ^ (-(A * B)) ≤ T ^ (-(A₁ * B)) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1
        (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    exact lt_of_le_of_lt hle hbd

/-- **Slow growth near the poles of `1 / L_{Σ_K - S}(χ, s)` — Part I (place-set form)**:
version indexed by a finite set `S : Finset (Place K)` of places of `K` containing all
archimedean places. -/
theorem exists_slow_growth_partialHeckeLOfPlaces
    (χ : HeckeCharacter K) (S : Finset (Place K))
    (_hS_inf : ∀ w : InfinitePlace K, (Sum.inr w : Place K) ∈ S) :
    ∃ (A T₀ : ℝ), 0 < A ∧ 1 < T₀ ∧
      (∀ T : ℝ, T₀ ≤ T →
        ∃ t ∈ Set.Ioo T (T + 1), ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          |t| ^ (-A) < ‖partialHeckeLOfPlaces χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ∧
      (∀ B : ℝ, 1 < B → ∀ T : ℝ, T₀ ≤ T →
        ∃ E : Set ℝ, E ⊆ Set.Icc T (T + 1) ∧ MeasurableSet E ∧
          volume E = ENNReal.ofReal (1 / B) ∧
          ∀ t ∈ Set.Icc T (T + 1) \ E, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
            T ^ (-(A * B)) < ‖partialHeckeLOfPlaces χ S ((σ : ℂ) + (t : ℂ) * Complex.I)‖) :=
  exists_slow_growth_partialHeckeL χ (TauCeti.GlobalNumberFields.finitePlacesOf S)

/-! ### Section 4: Corollary B.6.1.8 (Slow growth of `∂_s^m (1 / L_{Σ_K - S}(χ, s))` — II) -/

/-- **Slow growth of derivatives of `1 / L_{Σ_K - S}(χ, s)` — Part II (finite-place form)**:
for every number field `K`, continuous Hecke character `χ`, finite set `S` of finite places,
and derivative order `m : ℕ`, there exist `A > 0`, `β > 0`, and a strictly increasing bilateral
sequence `T : ℤ → ℝ` with `lim_{|k| → ∞} |T k| = +∞` and `T k = O(|k|)` such that
`partialHeckeL χ S (σ + i T k) ≠ 0` and
`‖iteratedDeriv m (fun s ↦ (partialHeckeL χ S s)⁻¹) (σ + i T k)‖ ≤ A * |T k| ^ β`
uniformly for `-1 ≤ σ ≤ 2` and all `k : ℤ` (equivalently for `sSup` over `[-1, 2]`). -/
theorem exists_seq_iteratedDeriv_inv_partialHeckeL_le
    (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) :
    ∃ (A β : ℝ) (T : ℤ → ℝ),
      0 < A ∧ 0 < β ∧ StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      (fun k : ℤ ↦ T k) =O[cofinite] (fun k : ℤ ↦ (|k| : ℝ)) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        partialHeckeL χ S ((σ : ℂ) + (T k : ℂ) * Complex.I) ≠ 0) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        ‖iteratedDeriv m (fun s ↦ (partialHeckeL χ S s)⁻¹)
          ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤ A * |T k| ^ β) ∧
      (∀ k : ℤ,
        sSup ((fun σ : ℝ ↦ ‖iteratedDeriv m (fun s ↦ (partialHeckeL χ S s)⁻¹)
          ((σ : ℂ) + (T k : ℂ) * Complex.I)‖) '' Set.Icc (-1 : ℝ) 2) ≤ A * |T k| ^ β) := by
  obtain ⟨A₁, T₁, hA₁, _, htwo⟩ := exists_slow_growth_partialHeckeL_two_sided χ S
  obtain ⟨N, A_s, T₂, hA_s, _, hstrip⟩ :=
    exists_norm_partialHeckeL_le_on_strip χ S (a := (-2 : ℝ)) (b := 3) (by norm_num)
  obtain ⟨C_m, hC_m, hderiv_inv⟩ := exists_norm_iteratedDeriv_inv_le m
  set t_avg : ℝ := heckeAvgImShift χ.unitaryPart
  set T₀ : ℝ := max (max T₁ (T₂ + 2)) (|t_avg| + 3)
  have hT₀_ge3 : 3 ≤ T₀ := (by linarith [abs_nonneg t_avg] : (3 : ℝ) ≤ |t_avg| + 3).trans
    (le_max_right _ _)
  have hT₀_ge_T₁ : T₁ ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₀_ge_T₂ : T₂ + 2 ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hT₀_ge_avg : |t_avg| + 3 ≤ T₀ := le_max_right _ _
  let start (k : ℤ) : ℝ := if 0 ≤ k then T₀ + (k : ℝ) else -T₀ + (k : ℝ)
  have hstart_abs (k : ℤ) : T₁ ≤ |start k| := by
    dsimp only [start]
    split_ifs with hk
    · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_pos (by linarith)]
      linarith
    · have hk_neg : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      rw [abs_of_neg (by linarith)]
      linarith
  choose T hT_mem hT_bd using fun k : ℤ ↦ htwo (start k) (hstart_abs k)
  have hT_ge_T₀ (k : ℤ) : T₀ ≤ |T k| := by
    have hm := hT_mem k
    dsimp only [start] at hm
    split_ifs at hm with hk
    · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [abs_of_pos (by linarith [hm.1])]
      linarith [hm.1]
    · have hk_neg : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      rw [abs_of_neg (by linarith [hm.2])]
      linarith [hm.2]
  have hT_strictMono : StrictMono T := by
    refine strictMono_int_of_lt_succ fun k ↦ ?_
    have h1 := (hT_mem k).2
    have h2 := (hT_mem (k + 1)).1
    dsimp only [start] at h1 h2
    split_ifs at h1 h2 with hk hk1
    · push_cast at h2; linarith
    · omega
    · have hkm1 : k = -1 := by omega
      subst hkm1
      have h0 : (-1 + 1 : ℤ) = 0 := rfl
      rw [h0] at h2 ⊢
      norm_num at h1 h2
      linarith
    · push_cast at h2; linarith
  have hT_abs_bounds (k : ℤ) :
      (|k| : ℝ) + T₀ - 1 ≤ |T k| ∧ |T k| ≤ (|k| : ℝ) + T₀ + 1 := by
    have hm := hT_mem k
    dsimp only [start] at hm
    split_ifs at hm with hk
    · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hTk_pos : 0 < T k := by linarith [hm.1]
      rw [abs_of_nonneg hk_nn, abs_of_pos hTk_pos]
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · have hk_neg : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hTk_neg : T k < 0 := by linarith [hm.2]
      rw [abs_of_neg (by linarith : (k : ℝ) < 0), abs_of_neg hTk_neg]
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hT_tendsto : Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    have hfin : {k : ℤ | ¬ b ≤ |T k|}.Finite := by
      refine (Set.finite_Icc (-(⌈max b 0⌉ + 1)) (⌈max b 0⌉ + 1)).subset fun k hk ↦ ?_
      simp only [Set.mem_ofPred_eq, not_le] at hk
      have hlo := (hT_abs_bounds k).1
      have hceil : max b 0 ≤ (⌈max b 0⌉ : ℝ) := Int.le_ceil _
      have habs_lt : (|k| : ℝ) < (⌈max b 0⌉ : ℝ) + 1 := by
        linarith [le_max_left b 0]
      have habs_int : |k| ≤ ⌈max b 0⌉ + 1 := by
        have hlt : ((|k| : ℤ) : ℝ) < ((⌈max b 0⌉ + 1 : ℤ) : ℝ) := by
          simpa only [Int.cast_abs, Int.cast_add, Int.cast_one] using habs_lt
        have hlt' : |k| < ⌈max b 0⌉ + 1 := by exact_mod_cast hlt
        omega
      rw [Set.mem_Icc]
      exact abs_le.mp habs_int
    exact Filter.mem_cofinite.mpr hfin
  have hT_bigO : (fun k : ℤ ↦ T k) =O[cofinite] (fun k : ℤ ↦ (|k| : ℝ)) := by
    refine IsBigO.of_bound (T₀ + 2) ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, not_le] at hk
    by_contra hk0
    have hk_ne : k ≠ 0 := by simpa only [Set.mem_singleton_iff] using hk0
    have hk_ge1 : (1 : ℝ) ≤ (|k| : ℝ) := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      simpa only [Int.cast_abs] using (show (1 : ℝ) ≤ ((|k| : ℤ) : ℝ) by exact_mod_cast this)
    have hhi := (hT_abs_bounds k).2
    have hle : |T k| ≤ (T₀ + 2) * |(|k| : ℝ)| := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (|k| : ℝ))]
      nlinarith
    linarith
  set M₀ : ℝ := max 1 ((m.factorial : ℝ) * A_s * (2 : ℝ) ^ N)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  set A : ℝ := C_m * M₀ ^ m
  set β : ℝ := (m * N : ℝ) + ((m + 1 : ℕ) : ℝ) * A₁
  have hA_pos : 0 < A := mul_pos hC_m (pow_pos (lt_of_lt_of_le zero_lt_one hM₀_ge1) m)
  have hβ_pos : 0 < β := by
    have h1 : (0 : ℝ) ≤ (m * N : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * A₁ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hA₁
    linarith
  have hne_all : ∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
      partialHeckeL χ S ((σ : ℂ) + (T k : ℂ) * Complex.I) ≠ 0 := by
    intro k σ hσ h0
    have hbd := hT_bd k σ hσ
    rw [h0, norm_zero] at hbd
    have hpos : 0 < |T k| ^ (-A₁) := Real.rpow_pos_of_pos (by linarith [hT_ge_T₀ k]) _
    linarith
  have hbound_all : ∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
      ‖iteratedDeriv m (fun s ↦ (partialHeckeL χ S s)⁻¹)
        ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤ A * |T k| ^ β := by
    intro k σ hσ
    set s : ℂ := (σ : ℂ) + (T k : ℂ) * Complex.I
    have hTk_ge3 : 3 ≤ |T k| := hT₀_ge3.trans (hT_ge_T₀ k)
    have hTk_pos : 0 < |T k| := by linarith
    have hz_ball : ∀ z ∈ closedBall s 1,
        (-2 : ℝ) ≤ z.re ∧ z.re ≤ 3 ∧ T₂ < |z.im| ∧ |z.im| ≤ 2 * |T k| ∧ z.im ≠ -t_avg := by
      intro z hz
      have hdist : ‖z - s‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 := by
        have h := Complex.abs_re_le_norm (z - s)
        simpa [s] using h.trans hdist
      have him : |z.im - T k| ≤ 1 := by
        have h := Complex.abs_im_le_norm (z - s)
        simpa [s] using h.trans hdist
      have habs_sub := abs_sub_abs_le_abs_sub (T k) z.im
      rw [abs_sub_comm (T k) z.im] at habs_sub
      have habs_add := abs_sub_abs_le_abs_sub z.im (T k)
      have hTk_ge_T₂ : T₂ + 2 ≤ |T k| := hT₀_ge_T₂.trans (hT_ge_T₀ k)
      have hTk_ge_avg : |t_avg| + 3 ≤ |T k| := hT₀_ge_avg.trans (hT_ge_T₀ k)
      refine ⟨by linarith [hσ.1, (abs_le.mp hre).1], by linarith [hσ.2, (abs_le.mp hre).2],
        by linarith, by linarith, fun hEq ↦ ?_⟩
      have hzim_eq : |z.im| = |t_avg| := by rw [hEq, abs_neg]
      linarith
    have hf_an_ball : AnalyticOnNhd ℂ (partialHeckeL χ S) (closedBall s 1) := fun z hz ↦
      analyticOnNhd_partialHeckeL_of_im_ne_neg_avgImShift χ S z (hz_ball z hz).2.2.2.2
    have hf_ball_bd : ∀ z ∈ closedBall s 1,
        ‖partialHeckeL χ S z‖ ≤ A_s * (2 : ℝ) ^ N * |T k| ^ N := by
      intro z hz
      obtain ⟨hre_lo, hre_hi, him_gt, him_le, _⟩ := hz_ball z hz
      calc ‖partialHeckeL χ S z‖
          ≤ A_s * |z.im| ^ N := hstrip z hre_lo hre_hi him_gt
        _ ≤ A_s * (2 * |T k|) ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) him_le N) hA_s.le
        _ = A_s * (2 : ℝ) ^ N * |T k| ^ N := by rw [mul_pow]; ring
    set M_k : ℝ := M₀ * |T k| ^ N
    have hM_k_ge1 : 1 ≤ M_k := by
      have hpow : (1 : ℝ) ≤ |T k| ^ N := one_le_pow₀ (by linarith)
      nlinarith
    have hderiv_j : ∀ j ≤ m, ‖iteratedDeriv j (partialHeckeL χ S) s‖ ≤ M_k := by
      intro j hj
      have hcauchy := norm_iteratedDeriv_le_of_closedBall_bound one_pos hf_an_ball hf_ball_bd j
      rw [one_pow, div_one] at hcauchy
      have hfac : (j.factorial : ℝ) ≤ (m.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le hj)
      have hM0_ge : (m.factorial : ℝ) * A_s * (2 : ℝ) ^ N ≤ M₀ := le_max_right _ _
      calc ‖iteratedDeriv j (partialHeckeL χ S) s‖
          ≤ (j.factorial : ℝ) * (A_s * (2 : ℝ) ^ N * |T k| ^ N) := hcauchy
        _ ≤ (m.factorial : ℝ) * (A_s * (2 : ℝ) ^ N * |T k| ^ N) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = ((m.factorial : ℝ) * A_s * (2 : ℝ) ^ N) * |T k| ^ N := by ring
        _ ≤ M₀ * |T k| ^ N := mul_le_mul_of_nonneg_right hM0_ge (by positivity)
    set L_k : ℝ := |T k| ^ (-A₁)
    have hL_k_pos : 0 < L_k := Real.rpow_pos_of_pos hTk_pos _
    have hL_k_le1 : L_k ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hL_k_le_f : L_k ≤ ‖partialHeckeL χ S s‖ := (hT_bd k σ hσ).le
    have hinv_bd := hderiv_inv (hf_an_ball s (mem_closedBall_self zero_le_one))
      hL_k_pos hL_k_le1 hL_k_le_f hM_k_ge1 hderiv_j
    have hpow_eq : C_m * M_k ^ m * L_k ^ (-(m + 1 : ℤ)) = A * |T k| ^ β := by
      dsimp only [M_k, L_k, A, β]
      rw [mul_pow, ← pow_mul, zpow_neg, ← Real.rpow_natCast |T k| (N * m),
        ← Real.rpow_intCast (|T k| ^ (-A₁)) (m + 1 : ℤ),
        ← Real.rpow_mul hTk_pos.le, ← Real.rpow_neg hTk_pos.le]
      calc C_m * (M₀ ^ m * |T k| ^ ((N * m : ℕ) : ℝ)) *
              |T k| ^ (-(-A₁ * ((m + 1 : ℤ) : ℝ)))
          = C_m * M₀ ^ m * (|T k| ^ ((N * m : ℕ) : ℝ) *
              |T k| ^ (-(-A₁ * ((m + 1 : ℤ) : ℝ)))) := by ring
        _ = C_m * M₀ ^ m * |T k| ^ (((N * m : ℕ) : ℝ) + -(-A₁ * ((m + 1 : ℤ) : ℝ))) := by
              rw [← Real.rpow_add hTk_pos]
        _ = C_m * M₀ ^ m * |T k| ^ ((m * N : ℝ) + ((m + 1 : ℕ) : ℝ) * A₁) := by
              congr 2; push_cast; ring
    rwa [hpow_eq] at hinv_bd
  have hsup_all : ∀ k : ℤ,
      sSup ((fun σ : ℝ ↦ ‖iteratedDeriv m (fun s ↦ (partialHeckeL χ S s)⁻¹)
        ((σ : ℂ) + (T k : ℂ) * Complex.I)‖) '' Set.Icc (-1 : ℝ) 2) ≤ A * |T k| ^ β := by
    intro k
    refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num, by norm_num⟩) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact hbound_all k σ hσ
  exact ⟨A, β, T, hA_pos, hβ_pos, hT_strictMono, hT_tendsto, hT_bigO,
    hne_all, hbound_all, hsup_all⟩

/-- **Slow growth of derivatives of `1 / L_{Σ_K - S}(χ, s)` — Part II (place-set form)**:
version indexed by any finite set `S : Finset (Place K)` of places of `K`. -/
theorem exists_seq_iteratedDeriv_inv_partialHeckeLOfPlaces_le
    (χ : HeckeCharacter K) (S : Finset (Place K)) (m : ℕ) :
    ∃ (A β : ℝ) (T : ℤ → ℝ),
      0 < A ∧ 0 < β ∧ StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      (fun k : ℤ ↦ T k) =O[cofinite] (fun k : ℤ ↦ (|k| : ℝ)) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        partialHeckeLOfPlaces χ S ((σ : ℂ) + (T k : ℂ) * Complex.I) ≠ 0) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        ‖iteratedDeriv m (fun s ↦ (partialHeckeLOfPlaces χ S s)⁻¹)
          ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤ A * |T k| ^ β) ∧
      (∀ k : ℤ,
        sSup ((fun σ : ℝ ↦ ‖iteratedDeriv m (fun s ↦ (partialHeckeLOfPlaces χ S s)⁻¹)
          ((σ : ℂ) + (T k : ℂ) * Complex.I)‖) '' Set.Icc (-1 : ℝ) 2) ≤ A * |T k| ^ β) :=
  exists_seq_iteratedDeriv_inv_partialHeckeL_le χ (TauCeti.GlobalNumberFields.finitePlacesOf S) m

/-! ### Section 5: Canonical specializations (`dedekindZetaC`, `heckeLFunctionC`, `riemannZeta`) -/

variable (K) in
/-- **Slow growth near the poles of `1 / ζ_K(s)` — Part I**: horizontal existential and
measure-exception lower bounds for the canonical continued Dedekind zeta function
`dedekindZetaC K`. -/
theorem exists_slow_growth_dedekindZetaC :
    ∃ (A T₀ : ℝ), 0 < A ∧ 1 < T₀ ∧
      (∀ T : ℝ, T₀ ≤ T →
        ∃ t ∈ Set.Ioo T (T + 1), ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          |t| ^ (-A) < ‖dedekindZetaC K ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ∧
      (∀ B : ℝ, 1 < B → ∀ T : ℝ, T₀ ≤ T →
        ∃ E : Set ℝ, E ⊆ Set.Icc T (T + 1) ∧ MeasurableSet E ∧
          volume E = ENNReal.ofReal (1 / B) ∧
          ∀ t ∈ Set.Icc T (T + 1) \ E, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
            T ^ (-(A * B)) < ‖dedekindZetaC K ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  have heq : partialHeckeL (1 : HeckeCharacter K) ∅ = dedekindZetaC K := by
    ext s; rw [partialHeckeL_empty, finiteHeckeL_one]
  simpa only [heq] using exists_slow_growth_partialHeckeL (1 : HeckeCharacter K) ∅

variable (K) in
/-- **Slow growth of derivatives of `1 / ζ_K(s)` — Part II**: polynomial bounds for
`iteratedDeriv m (fun s ↦ (dedekindZetaC K s)⁻¹)` along a bilateral sequence `T : ℤ → ℝ`. -/
theorem exists_seq_iteratedDeriv_inv_dedekindZetaC_le (m : ℕ) :
    ∃ (A β : ℝ) (T : ℤ → ℝ),
      0 < A ∧ 0 < β ∧ StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      (fun k : ℤ ↦ T k) =O[cofinite] (fun k : ℤ ↦ (|k| : ℝ)) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        dedekindZetaC K ((σ : ℂ) + (T k : ℂ) * Complex.I) ≠ 0) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        ‖iteratedDeriv m (fun s ↦ (dedekindZetaC K s)⁻¹)
          ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤ A * |T k| ^ β) := by
  have heq : partialHeckeL (1 : HeckeCharacter K) ∅ = dedekindZetaC K := by
    ext s; rw [partialHeckeL_empty, finiteHeckeL_one]
  obtain ⟨A, β, T, hA, hβ, hmono, htend, hO, hne, hbd, _⟩ :=
    exists_seq_iteratedDeriv_inv_partialHeckeL_le (1 : HeckeCharacter K) ∅ m
  simp only [heq] at hne hbd
  exact ⟨A, β, T, hA, hβ, hmono, htend, hO, hne, hbd⟩

/-- **Slow growth near the poles of `1 / L(s, ψ)` — Part I**: specialization to a primitive
ray class character `ψ : PrimitiveRayClassCharacter K`. -/
theorem exists_slow_growth_heckeLFunctionC (ψ : PrimitiveRayClassCharacter K) :
    ∃ (A T₀ : ℝ), 0 < A ∧ 1 < T₀ ∧
      (∀ T : ℝ, T₀ ≤ T →
        ∃ t ∈ Set.Ioo T (T + 1), ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          |t| ^ (-A) < ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ∧
      (∀ B : ℝ, 1 < B → ∀ T : ℝ, T₀ ≤ T →
        ∃ E : Set ℝ, E ⊆ Set.Icc T (T + 1) ∧ MeasurableSet E ∧
          volume E = ENNReal.ofReal (1 / B) ∧
          ∀ t ∈ Set.Icc T (T + 1) \ E, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
            T ^ (-(A * B)) < ‖heckeLFunctionC ψ.character ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  have heq : partialHeckeL (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character) ∅ =
      heckeLFunctionC ψ.character := by
    ext s; rw [partialHeckeL_empty, finiteHeckeL_ofRayClassCharacter]
  simpa only [heq] using
    exists_slow_growth_partialHeckeL (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character) ∅

/-- **Slow growth of derivatives of `1 / L(s, ψ)` — Part II**: specialization to a primitive
ray class character `ψ : PrimitiveRayClassCharacter K`. -/
theorem exists_seq_iteratedDeriv_inv_heckeLFunctionC_le
    (ψ : PrimitiveRayClassCharacter K) (m : ℕ) :
    ∃ (A β : ℝ) (T : ℤ → ℝ),
      0 < A ∧ 0 < β ∧ StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      (fun k : ℤ ↦ T k) =O[cofinite] (fun k : ℤ ↦ (|k| : ℝ)) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        heckeLFunctionC ψ.character ((σ : ℂ) + (T k : ℂ) * Complex.I) ≠ 0) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        ‖iteratedDeriv m (fun s ↦ (heckeLFunctionC ψ.character s)⁻¹)
          ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤ A * |T k| ^ β) := by
  have heq : partialHeckeL (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character) ∅ =
      heckeLFunctionC ψ.character := by
    ext s; rw [partialHeckeL_empty, finiteHeckeL_ofRayClassCharacter]
  obtain ⟨A, β, T, hA, hβ, hmono, htend, hO, hne, hbd, _⟩ :=
    exists_seq_iteratedDeriv_inv_partialHeckeL_le
      (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character) ∅ m
  simp only [heq] at hne hbd
  exact ⟨A, β, T, hA, hβ, hmono, htend, hO, hne, hbd⟩

/-- Over `ℚ`, `finiteHeckeL (1 : HeckeCharacter ℚ)` agrees with `riemannZeta` at every `s ≠ 1`. -/
theorem finiteHeckeL_one_rat_eq_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    finiteHeckeL (1 : HeckeCharacter ℚ) s = riemannZeta s := by
  have hU_open : IsOpen ({(1 : ℂ)}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hU_conn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hf_an : AnalyticOnNhd ℂ (finiteHeckeL (1 : HeckeCharacter ℚ)) {(1 : ℂ)}ᶜ := by
    intro z hz
    have hz' : z + ((1 : HeckeCharacter ℚ).shift : ℂ) +
        Complex.I * (heckeAvgImShift (1 : HeckeCharacter ℚ).unitaryPart : ℂ) ≠ 1 := by
      simpa [HeckeCharacter.shift_one, HeckeCharacter.unitaryPart_one, heckeAvgImShift_one] using hz
    exact analyticAt_finiteHeckeL_of_ne_pole (1 : HeckeCharacter ℚ) hz'
  have hζ_an : AnalyticOnNhd ℂ riemannZeta {(1 : ℂ)}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt) hU_open
  have h2_mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have hev : finiteHeckeL (1 : HeckeCharacter ℚ) =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hopen] with z hz
    exact finiteHeckeL_one_rat_eq_riemannZeta hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hζ_an hU_conn h2_mem hev hs

/-- **Horizontal slow growth for `riemannZeta`**: existential and measure-exception lower bounds
for `‖riemannZeta (σ + it)‖` on `-1 ≤ σ ≤ 2`. -/
theorem exists_slow_growth_riemannZeta :
    ∃ (A T₀ : ℝ), 0 < A ∧ 1 < T₀ ∧
      (∀ T : ℝ, T₀ ≤ T →
        ∃ t ∈ Set.Ioo T (T + 1), ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          |t| ^ (-A) < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ∧
      (∀ B : ℝ, 1 < B → ∀ T : ℝ, T₀ ≤ T →
        ∃ E : Set ℝ, E ⊆ Set.Icc T (T + 1) ∧ MeasurableSet E ∧
          volume E = ENNReal.ofReal (1 / B) ∧
          ∀ t ∈ Set.Icc T (T + 1) \ E, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
            T ^ (-(A * B)) < ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  obtain ⟨A, T₀, hA, hT₀, hex, hmeas⟩ :=
    exists_slow_growth_partialHeckeL (1 : HeckeCharacter ℚ) ∅
  refine ⟨A, T₀, hA, hT₀, ?_, ?_⟩
  · intro T hT
    obtain ⟨t, ht, hbd⟩ := hex T hT
    refine ⟨t, ht, fun σ hσ ↦ ?_⟩
    have hne1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h ↦ by
      have him : t = 0 := by
        simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, one_im] using congrArg Complex.im h
      linarith [ht.1]
    have h := hbd σ hσ
    rwa [partialHeckeL_empty, finiteHeckeL_one_rat_eq_riemannZeta_of_ne_one hne1] at h
  · intro B hB T hT
    obtain ⟨E, hE_sub, hE_meas, hE_vol, hE_good⟩ := hmeas B hB T hT
    refine ⟨E, hE_sub, hE_meas, hE_vol, fun t ht σ hσ ↦ ?_⟩
    have hne1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := fun h ↦ by
      have him : t = 0 := by
        simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, one_im] using congrArg Complex.im h
      linarith [ht.1.1]
    have h := hE_good t ht σ hσ
    rwa [partialHeckeL_empty, finiteHeckeL_one_rat_eq_riemannZeta_of_ne_one hne1] at h

/-- **Slow growth of derivatives of `1 / ζ(s)`**: polynomial bounds for
`iteratedDeriv m (fun s ↦ (riemannZeta s)⁻¹)` along a bilateral sequence `T : ℤ → ℝ`. -/
theorem exists_seq_iteratedDeriv_inv_riemannZeta_le (m : ℕ) :
    ∃ (A β : ℝ) (T : ℤ → ℝ),
      0 < A ∧ 0 < β ∧ StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      (fun k : ℤ ↦ T k) =O[cofinite] (fun k : ℤ ↦ (|k| : ℝ)) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        riemannZeta ((σ : ℂ) + (T k : ℂ) * Complex.I) ≠ 0) ∧
      (∀ k : ℤ, ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
        ‖iteratedDeriv m (fun s ↦ (riemannZeta s)⁻¹)
          ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤ A * |T k| ^ β) := by
  obtain ⟨A, β, T, hA, hβ, hmono, htend, hO, hne, hbd, _⟩ :=
    exists_seq_iteratedDeriv_inv_partialHeckeL_le (1 : HeckeCharacter ℚ) ∅ m
  have hTk_ne0 : ∀ k : ℤ, T k ≠ 0 := by
    intro k hk0
    have h1 := hne k 1 ⟨by norm_num, by norm_num⟩
    rw [hk0, partialHeckeL_empty, finiteHeckeL_one] at h1
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero] at h1
    have h0 : dedekindZetaC ℚ 1 = 0 := by
      have hnot : ¬ AnalyticAt ℂ (dedekindZetaC ℚ) 1 := by
        intro han
        have heq_ev : dedekindZetaC ℚ =ᶠ[𝓝[≠] (1 : ℂ)] riemannZeta := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          rw [← finiteHeckeL_one, finiteHeckeL_one_rat_eq_riemannZeta_of_ne_one hz]
        have hmul : Tendsto (fun z : ℂ ↦ (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 0) := by
          have h1' : Tendsto (fun z : ℂ ↦ (z - 1) * dedekindZetaC ℚ z) (𝓝[≠] 1) (𝓝 0) := by
            have hc : ContinuousAt (fun z : ℂ ↦ (z - 1) * dedekindZetaC ℚ z) 1 :=
              (continuousAt_id.sub continuousAt_const).mul han.continuousAt
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          exact h1'.congr' (by filter_upwards [heq_ev] with z hz; rw [hz])
        have hres := riemannZeta_residue_one
        exact one_ne_zero (tendsto_nhds_unique hres hmul)
      exact ((meromorphicNFAt_iff_analyticAt_or.mp
        (meromorphicNFOn_dedekindZetaC ℚ (Set.mem_univ (1 : ℂ)))).resolve_left hnot).2.2
    exact h1 h0
  refine ⟨A, β, T, hA, hβ, hmono, htend, hO, ?_, ?_⟩
  · intro k σ hσ
    have hne1 : ((σ : ℂ) + (T k : ℂ) * Complex.I) ≠ 1 := fun h ↦ by
      have him : T k = 0 := by
        simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, one_im] using congrArg Complex.im h
      exact hTk_ne0 k him
    have h := hne k σ hσ
    rwa [partialHeckeL_empty, finiteHeckeL_one_rat_eq_riemannZeta_of_ne_one hne1] at h
  · intro k σ hσ
    set s : ℂ := (σ : ℂ) + (T k : ℂ) * Complex.I
    have hne1 : s ≠ 1 := fun h ↦ by
      have him : T k = 0 := by
        simpa only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, one_im] using congrArg Complex.im h
      exact hTk_ne0 k him
    have hev : (fun z ↦ (partialHeckeL (1 : HeckeCharacter ℚ) ∅ z)⁻¹) =ᶠ[𝓝 s]
        (fun z ↦ (riemannZeta z)⁻¹) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hne1] with z hz
      rw [partialHeckeL_empty, finiteHeckeL_one_rat_eq_riemannZeta_of_ne_one hz]
    rw [← hev.iteratedDeriv_eq m]
    exact hbd k σ hσ

/-- **Non-vacuity witness**: there exists a finite set `S` of places of `ℚ` containing all
archimedean places of `ℚ` for which `partialHeckeLOfPlaces (1 : HeckeCharacter ℚ) S` is
nonvanishing at `s = 2` and satisfies both slow-growth theorems. -/
theorem exists_placeSet_witness_rat :
    ∃ S : Finset (Place ℚ),
      (∀ w : InfinitePlace ℚ, (Sum.inr w : Place ℚ) ∈ S) ∧
      partialHeckeLOfPlaces (1 : HeckeCharacter ℚ) S 2 ≠ 0 := by
  classical
  refine ⟨Finset.univ.image (Sum.inr : InfinitePlace ℚ → Place ℚ),
    fun w ↦ Finset.mem_image_of_mem _ (Finset.mem_univ w), ?_⟩
  have h := inv_norm_partialHeckeL_le_dedekindZeta (1 : HeckeCharacter ℚ)
    (TauCeti.GlobalNumberFields.finitePlacesOf
      (Finset.univ.image (Sum.inr : InfinitePlace ℚ → Place ℚ)))
    (s := (2 : ℂ)) (by simp [HeckeCharacter.shift_one])
  exact h.1

end TauCeti.LFunctions
