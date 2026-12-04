/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.Sieve.ProgressionSieve.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Discrete Maximal Bounds and Preissmann's Off-Diagonal Weighted Hilbert Estimate

This module establishes the elementary trigonometric and discrete maximal-function foundations
underlying Preissmann's proof of the Montgomery–Vaughan weighted Hilbert and large-sieve
inequalities (Montgomery–Vaughan 1973, *Mathematika* 20, 119–134; Preissmann 1984,
*Enseign. Math.* 30, 95–113):

1. **Nearest-integer distance, sine nonvanishing, cotangent bound, and circle packing**:
   `distNearestInt_neg`, `distNearestInt_eq_abs_of_abs_le_half`,
   `sin_pi_ne_zero_of_distNearestInt_pos`, `three_mul_cot_sq_add_one_le_inv_sq`, and
   `sum_le_one_of_isPerIndexSpacedModOne`.
2. **Discrete Riesz sunrise maximal inequality and weighted off-diagonal Hilbert bound**:
   via the discrete right-sided maximal weighted average, Riesz's sunrise decomposition, and Abel
   summation by parts, we prove `sum_upper_weighted_offDiag_sorted_le` and
   `sum_upper_weighted_offDiag_le` with constant `4` on arbitrary finite per-index separated
   point sets in `ℝ`.

## Main declarations

* `ProgressionSieve.distNearestInt_neg`, `ProgressionSieve.distNearestInt_eq_abs_of_abs_le_half`,
  `ProgressionSieve.sin_pi_ne_zero_of_distNearestInt_pos`.
* `ProgressionSieve.three_mul_cot_sq_add_one_le_inv_sq`,
  `ProgressionSieve.sum_le_one_of_isPerIndexSpacedModOne`.
* `ProgressionSieve.sum_upper_weighted_offDiag_sorted_le`,
  `ProgressionSieve.sum_upper_weighted_offDiag_le`.
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Sieve.ProgressionSieve

attribute [local simp] mem_selbergSupport_iff mem_coprimeSqfreeSupport_iff

/-! ### 1. Nearest-Integer Distance, Cotangent Bound, and Circle Packing -/

private lemma wc_pm_distNearestInt_eq (β : ℝ) : distNearestInt β = |β - round β| := rfl

private lemma wc_pm_distNearestInt_le_abs_sub_int (β : ℝ) (k : ℤ) :
    distNearestInt β ≤ |β - (k : ℝ)| := by
  rw [wc_pm_distNearestInt_eq]
  exact round_le β k

/-- Symmetry `distNearestInt (-β) = distNearestInt β` of distance to the nearest integer. -/
@[scoped simp]
theorem distNearestInt_neg (β : ℝ) : distNearestInt (-β) = distNearestInt β := by
  have hle : ∀ x : ℝ, distNearestInt (-x) ≤ distNearestInt x := fun x ↦ by
    refine (wc_pm_distNearestInt_le_abs_sub_int (-x) (-round x)).trans_eq ?_
    rw [Int.cast_neg, show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg,
      wc_pm_distNearestInt_eq]
  exact le_antisymm (hle β) (by simpa using hle (-β))

/-- On `[-1 / 2, 1 / 2]`, the nearest-integer distance `distNearestInt β` coincides with `|β|`. -/
theorem distNearestInt_eq_abs_of_abs_le_half {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    distNearestInt β = |β| := by
  apply le_antisymm
  · simpa using wc_pm_distNearestInt_le_abs_sub_int β 0
  · rw [wc_pm_distNearestInt_eq]
    set m : ℤ := round β
    by_cases hm : m = 0
    · simp [hm]
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have htri : |(m : ℝ)| ≤ |β - (m : ℝ)| + |β| := by
        rw [show |(m : ℝ)| = |((m : ℝ) - β) + β| by ring_nf, abs_sub_comm β]
        exact abs_add_le _ _
      linarith

/-- Whenever `0 < distNearestInt β`, `sin(π β) ≠ 0`. -/
theorem sin_pi_ne_zero_of_distNearestInt_pos {β : ℝ} (hpos : 0 < distNearestInt β) :
    Real.sin (Real.pi * β) ≠ 0 := by
  set k : ℤ := round β
  set d : ℝ := β - (k : ℝ)
  have hd_abs : |d| = distNearestInt β := (wc_pm_distNearestInt_eq β).symm
  have hd_pos : 0 < |d| := hd_abs ▸ hpos
  have hd_half : |d| ≤ 1 / 2 := hd_abs ▸ distNearestInt_le_half β
  have hsin_pos : 0 < Real.sin (Real.pi * |d|) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd_pos) (by nlinarith [Real.pi_pos])
  have hsin_d_ne : Real.sin (Real.pi * d) ≠ 0 := by
    rcases le_or_gt 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0] at hsin_pos
      exact hsin_pos.ne'
    · rw [abs_of_neg hd0, mul_neg, Real.sin_neg] at hsin_pos
      linarith
  have hpi : Real.pi * β = Real.pi * d + (k : ℤ) * Real.pi := by
    dsimp [d]
    ring
  rw [hpi, Real.sin_add_int_mul_pi]
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) hsin_d_ne

private lemma wc_pm_nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : ∀ t ≥ 0, 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x).deriv]
        exact hf' x (interior_subset hx))
  exact hf0 ▸ hmono (Set.mem_Ici.mpr le_rfl) ht ht

private lemma wc_pm_taylor7_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  have hcos_le : ∀ x ≥ 0, Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx ↦ by
    have h0 := wc_pm_nonneg_of_hasDerivAt_nonneg
      (f := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
      (f' := fun s ↦ -s + s ^ 3 / 6 + Real.sin s) (by norm_num)
      (fun s ↦ by
        convert (((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s) using 1
        ring)
      (fun s hs ↦ by linarith [Real.sin_ge_sub_cube hs]) hx
    linarith
  have hsin_le : ∀ x ≥ 0, Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx ↦ by
    have h0 := wc_pm_nonneg_of_hasDerivAt_nonneg
      (f := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
      (f' := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) (by norm_num)
      (fun s ↦ by
        convert (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s) using 1
        · ext y
          simp only [Pi.sub_apply, Pi.add_apply, id_eq]
        · ring)
      (fun s hs ↦ by linarith [hcos_le s hs]) hx
    linarith
  have hle_cos : ∀ x ≥ 0, 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := fun x hx ↦ by
    have h0 := wc_pm_nonneg_of_hasDerivAt_nonneg
      (f := fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (f' := fun s ↦ -Real.sin s + (s - s ^ 3 / 6 + s ^ 5 / 120)) (by norm_num)
      (fun s ↦ by
        convert (Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s 1).sub
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
          ((hasDerivAt_pow 6 s).div_const 720)) using 1
        ring)
      (fun s hs ↦ by linarith [hsin_le s hs]) hx
    linarith
  have h0 := wc_pm_nonneg_of_hasDerivAt_nonneg
    (f := fun s ↦ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
    (f' := fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (by norm_num)
    (fun s ↦ by
      convert (Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub
        ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5 s).div_const 120)).sub
        ((hasDerivAt_pow 7 s).div_const 5040)) using 1
      · ext y
        simp only [Pi.sub_apply, Pi.add_apply, id_eq]
      · ring)
    (fun s hs ↦ by linarith [hle_cos s hs]) ht
  linarith

/-- Elementary trigonometric bound `3 cot² t + 1 ≤ 3 / t²` on `(0, π / 2]`. -/
theorem three_mul_cot_sq_add_one_le_inv_sq {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi / 2) :
    3 * (Real.cos t / Real.sin t) ^ 2 + 1 ≤ 3 / t ^ 2 := by
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht0 (htpi.trans_lt (half_lt_self Real.pi_pos))
  set u : ℝ := t ^ 2
  have hu0 : 0 ≤ u := sq_nonneg t
  have hu_le : u ≤ 5 / 2 := by
    have ht_lt : t ≤ 1575 / 1000 := htpi.trans (by linarith [Real.pi_lt_d2])
    nlinarith
  set q : ℝ := 1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040
  have hq0 : 0 ≤ q := by
    have hq_id : q = (1 - u / 6) + u ^ 2 * (1 / 120 - u / 5040) := by
      dsimp [q]
      ring
    linarith [mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 1 / 120 - u / 5040 by linarith)]
  have hp_le : t * q ≤ Real.sin t := by
    have h := wc_pm_taylor7_le_sin ht0.le
    have hid : t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 = t * q := by
      dsimp [q, u]
      ring
    rwa [hid] at h
  have hpoly : 3 ≤ (3 + 2 * u) * q ^ 2 := by
    set w : ℝ := 5 / 2 - u
    have hw0 : 0 ≤ w := sub_nonneg.mpr hu_le
    have hid : (3 + 2 * u) * q ^ 2 - 3 =
        u * ((281 / 4032 + 1063 / 5040 * w + 65 / 1008 * w ^ 2) +
          u ^ 2 * (5 / 336 - 599 / 100800 * u) +
          u ^ 4 * (79 / 302400 - 11 / 1693440 * u) + u ^ 6 / 12700800) := by
      dsimp [q, w]
      ring
    have ha : 0 ≤ 281 / 4032 + 1063 / 5040 * w + 65 / 1008 * w ^ 2 := by positivity
    have hb : 0 ≤ u ^ 2 * (5 / 336 - 599 / 100800 * u) := mul_nonneg (sq_nonneg u) (by linarith)
    have hc : 0 ≤ u ^ 4 * (79 / 302400 - 11 / 1693440 * u) :=
      mul_nonneg (pow_nonneg hu0 4) (by linarith)
    have hd : 0 ≤ u ^ 6 / 12700800 := by positivity
    linarith [mul_nonneg hu0 (show 0 ≤ (281 / 4032 + 1063 / 5040 * w + 65 / 1008 * w ^ 2) +
      u ^ 2 * (5 / 336 - 599 / 100800 * u) + u ^ 4 * (79 / 302400 - 11 / 1693440 * u) +
      u ^ 6 / 12700800 by linarith)]
  have hp_sq : (t * q) ^ 2 ≤ Real.sin t ^ 2 := pow_le_pow_left₀ (mul_nonneg ht0.le hq0) hp_le 2
  have hmain : 3 * t ^ 2 ≤ Real.sin t ^ 2 * (3 + 2 * t ^ 2) := by
    have h1 : 3 * t ^ 2 ≤ (t * q) ^ 2 * (3 + 2 * t ^ 2) := by
      have hid : (t * q) ^ 2 * (3 + 2 * t ^ 2) = t ^ 2 * ((3 + 2 * u) * q ^ 2) := by
        dsimp [u]
        ring
      rw [hid]
      nlinarith [sq_nonneg t]
    exact h1.trans (mul_le_mul_of_nonneg_right hp_sq (by positivity))
  have hsin_sq : 0 < Real.sin t ^ 2 := sq_pos_of_pos hsin_pos
  rw [div_pow, ← mul_div_assoc, div_add_one hsin_sq.ne',
    div_le_div_iff₀ hsin_sq (sq_pos_of_pos ht0)]
  nlinarith [Real.cos_sq_add_sin_sq t]

/-- Total per-index spacing around the circle is at most `1`: for any `S : Finset ι` and any
per-index modulo-`1` spaced family `(η, θ)`, `∑_{m ∈ S} η_m ≤ 1`. -/
theorem sum_le_one_of_isPerIndexSpacedModOne {ι : Type*}
    {η θ : ι → ℝ} (hθ : IsPerIndexSpacedModOne η θ) (S : Finset ι) :
    ∑ m ∈ S, η m ≤ 1 := by
  classical
  by_cases hcard : S.card ≤ 1
  · rcases S.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
    · simp
    · have hsub : S = {m₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hm₀, fun m hm ↦ Finset.card_le_one.mp hcard m hm m₀ hm₀⟩
      rw [hsub, Finset.sum_singleton]
      linarith [(hθ.1 m₀).2]
  · push Not at hcard
    let f : ι → ℝ := fun m ↦ Int.fract (θ m)
    have hf_sep : ∀ m₁ m₂ : ι, m₁ ≠ m₂ → max (η m₁) (η m₂) ≤ |f m₁ - f m₂| := fun m₁ m₂ hne ↦ by
      have hdiff : f m₁ - f m₂ = θ m₁ - θ m₂ - ((⌊θ m₁⌋ - ⌊θ m₂⌋ : ℤ) : ℝ) := by
        dsimp [f]
        rw [← Int.self_sub_floor (θ m₁), ← Int.self_sub_floor (θ m₂)]
        push_cast
        ring
      rw [hdiff]
      exact (hθ.2 hne).trans
        (wc_pm_distNearestInt_le_abs_sub_int (θ m₁ - θ m₂) (⌊θ m₁⌋ - ⌊θ m₂⌋))
    have hf_inj : Set.InjOn f S := fun m₁ _ m₂ _ heq ↦ by
      by_contra hne
      have hge := (le_max_left _ _).trans (hf_sep m₁ m₂ hne)
      rw [heq, sub_self, abs_zero] at hge
      linarith [(hθ.1 m₁).1]
    set T : Finset ℝ := S.image f
    let M : ℕ := T.card
    have hM2 : 2 ≤ M := by
      have hM_eq : M = S.card := Finset.card_image_of_injOn hf_inj
      omega
    set e : Fin M ↪o ℝ := T.orderEmbOfFin rfl
    have hmem_S : ∀ i : Fin M, ∃ m ∈ S, f m = e i := fun i ↦
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl i)
    let idx : Fin M → ι := fun i ↦ Classical.choose (hmem_S i)
    have hidx_S : ∀ i : Fin M, idx i ∈ S := fun i ↦ (Classical.choose_spec (hmem_S i)).1
    have hidx_eq : ∀ i : Fin M, f (idx i) = e i := fun i ↦ (Classical.choose_spec (hmem_S i)).2
    have hidx_inj : Function.Injective idx := fun i j hij ↦
      e.injective (by rw [← hidx_eq i, ← hidx_eq j, hij])
    have hsum_idx : ∑ m ∈ S, η m = ∑ i : Fin M, η (idx i) := by
      have himg : (Finset.univ : Finset (Fin M)).image idx = S := by
        ext m
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨i, hm⟩ ↦ hm ▸ hidx_S i, fun hm ↦ ?_⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (by
          rw [Finset.image_orderEmbOfFin_univ T rfl]
          exact Finset.mem_image_of_mem f hm)
        exact ⟨i, hf_inj (hidx_S i) hm (by rw [hidx_eq i, hi])⟩
      conv_lhs => rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)]
    let ef : ℕ → ℝ := fun j ↦ if hj : j < M then e ⟨j, hj⟩ else 0
    let df : ℕ → ℝ := fun j ↦ if hj : j < M then η (idx ⟨j, hj⟩) else 0
    have hadj : ∀ j ∈ Finset.range (M - 1), df j + df (j + 1) ≤ 2 * (ef (j + 1) - ef j) := by
      intro j hj_mem
      have hj0 : j < M := by
        have hj := Finset.mem_range.mp hj_mem
        omega
      have hj1 : j + 1 < M := by
        have hj := Finset.mem_range.mp hj_mem
        omega
      simp only [ef, df, hj0, hj1, ↓reduceDIte]
      have hlt : e ⟨j, hj0⟩ < e ⟨j + 1, hj1⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hne : idx ⟨j + 1, hj1⟩ ≠ idx ⟨j, hj0⟩ := fun heq ↦
        (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))) (hidx_inj heq).symm
      have hs := hf_sep (idx ⟨j + 1, hj1⟩) (idx ⟨j, hj0⟩) hne
      rw [hidx_eq, hidx_eq, abs_of_pos (sub_pos.mpr hlt)] at hs
      linarith [(le_max_left _ _).trans hs, (le_max_right _ _).trans hs]
    have hwrap : df (M - 1) + df 0 ≤ 2 * (ef 0 + 1 - ef (M - 1)) := by
      have h0M : 0 < M := by omega
      have hlastM : M - 1 < M := by omega
      simp only [ef, df, h0M, hlastM, ↓reduceDIte]
      have hw_pos : 0 < e ⟨0, h0M⟩ + 1 - e ⟨M - 1, hlastM⟩ := by
        have h0_nn : 0 ≤ e ⟨0, h0M⟩ := hidx_eq ⟨0, h0M⟩ ▸ Int.fract_nonneg _
        have h1_lt : e ⟨M - 1, hlastM⟩ < 1 := hidx_eq ⟨M - 1, hlastM⟩ ▸ Int.fract_lt_one _
        linarith
      have hne : idx ⟨0, h0M⟩ ≠ idx ⟨M - 1, hlastM⟩ := fun heq ↦ by
        have hv := congrArg Fin.val (hidx_inj heq)
        dsimp at hv
        omega
      set k_wrap : ℤ := ⌊θ (idx ⟨0, h0M⟩)⌋ - ⌊θ (idx ⟨M - 1, hlastM⟩)⌋ - 1
      have hdiff : e ⟨0, h0M⟩ + 1 - e ⟨M - 1, hlastM⟩ =
          θ (idx ⟨0, h0M⟩) - θ (idx ⟨M - 1, hlastM⟩) - (k_wrap : ℝ) := by
        rw [← hidx_eq, ← hidx_eq]
        dsimp [f, k_wrap]
        rw [← Int.self_sub_floor (θ _), ← Int.self_sub_floor (θ _)]
        push_cast
        ring
      have hs := (hθ.2 hne).trans
        (wc_pm_distNearestInt_le_abs_sub_int (θ (idx ⟨0, h0M⟩) - θ (idx ⟨M - 1, hlastM⟩)) k_wrap)
      rw [← hdiff, abs_of_pos hw_pos] at hs
      linarith [(le_max_left _ _).trans hs, (le_max_right _ _).trans hs]
    have htel_ef : ∀ k, ∑ j ∈ Finset.range k, (ef (j + 1) - ef j) = ef k - ef 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk]
        ring
    have hsum_adj := Finset.sum_le_sum hadj
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel_ef (M - 1)] at hsum_adj
    have hdf_left : (∑ j ∈ Finset.range (M - 1), df j) + df (M - 1) =
        ∑ j ∈ Finset.range M, df j := by
      conv_rhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
    have hdf_right : df 0 + ∑ j ∈ Finset.range (M - 1), df (j + 1) =
        ∑ j ∈ Finset.range M, df j := by
      have htel_df : ∀ k, df 0 + ∑ j ∈ Finset.range k, df (j + 1) =
          ∑ j ∈ Finset.range (k + 1), df j := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ (f := fun j ↦ df (j + 1)) k, ← add_assoc, ihk,
            Finset.sum_range_succ (f := df) (k + 1)]
      have h := htel_df (M - 1)
      rwa [show M - 1 + 1 = M by omega] at h
    have hdf_sum_eq : ∑ j ∈ Finset.range M, df j = ∑ i : Fin M, η (idx i) := by
      rw [← Fin.sum_univ_eq_sum_range df M]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [df, i.2]
    rw [hsum_idx, ← hdf_sum_eq]
    linarith

/-! ### 2. Discrete Riesz Sunrise Maximal Bound and Weighted Off-Diagonal Estimate -/

private def wc_pm_maxRightAvg (N : ℕ) (g y : ℕ → ℝ) (r : ℕ) : ℝ :=
  if hr : r < N then
    (Finset.Icc r (N - 1)).sup' ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt hr⟩⟩
      (fun m ↦ (∑ j ∈ Finset.Icc r m, g j * y j) / (∑ j ∈ Finset.Icc r m, g j))
  else 0

private lemma wc_pm_maxRightAvg_nonneg {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j)
    (hy : ∀ j < N, 0 ≤ y j) (r : ℕ) : 0 ≤ wc_pm_maxRightAvg N g y r := by
  dsimp [wc_pm_maxRightAvg]
  split_ifs with hr
  · refine le_trans ?_ (Finset.le_sup' (f := fun m ↦ (∑ j ∈ Finset.Icc r m, g j * y j) /
      (∑ j ∈ Finset.Icc r m, g j)) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt hr⟩))
    exact div_nonneg (Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hg j ((Finset.mem_Icc.mp hj).2.trans_lt hr)).le
        (hy j ((Finset.mem_Icc.mp hj).2.trans_lt hr)))
      (Finset.sum_nonneg fun j hj ↦ (hg j ((Finset.mem_Icc.mp hj).2.trans_lt hr)).le)
  · exact le_rfl

private lemma wc_pm_sum_mul_le_maxRightAvg_mul_sum {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j)
    {r m : ℕ} (hrm : r ≤ m) (hm : m < N) :
    ∑ j ∈ Finset.Icc r m, g j * y j ≤ wc_pm_maxRightAvg N g y r * ∑ j ∈ Finset.Icc r m, g j := by
  have hr : r < N := lt_of_le_of_lt hrm hm
  have hden : 0 < ∑ j ∈ Finset.Icc r m, g j :=
    Finset.sum_pos (fun j hj ↦ hg j ((Finset.mem_Icc.mp hj).2.trans_lt hm))
      ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, hrm⟩⟩
  rw [← div_le_iff₀ hden]
  simp only [wc_pm_maxRightAvg, hr, ↓reduceDIte]
  exact Finset.le_sup'
    (f := fun k ↦ (∑ j ∈ Finset.Icc r k, g j * y j) / (∑ j ∈ Finset.Icc r k, g j))
    (Finset.mem_Icc.mpr ⟨hrm, Nat.le_sub_one_of_lt hm⟩)

private lemma wc_pm_exists_le_sum_ge_of_le_maxRightAvg {N : ℕ} {g y : ℕ → ℝ}
    (hg : ∀ j < N, 0 < g j) {r : ℕ} (hr : r < N) {t : ℝ} (ht : t ≤ wc_pm_maxRightAvg N g y r) :
    ∃ s ∈ Finset.Icc r (N - 1), t * ∑ j ∈ Finset.Icc r s, g j ≤
      ∑ j ∈ Finset.Icc r s, g j * y j := by
  have hne : (Finset.Icc r (N - 1)).Nonempty :=
    ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt hr⟩⟩
  simp only [wc_pm_maxRightAvg, hr, ↓reduceDIte] at ht
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup' hne
    (fun m ↦ (∑ j ∈ Finset.Icc r m, g j * y j) / (∑ j ∈ Finset.Icc r m, g j))
  have hs_lt : s < N := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hs).2 (Nat.sub_lt hr.bot_lt one_pos)
  have hden : 0 < ∑ j ∈ Finset.Icc r s, g j :=
    Finset.sum_pos (fun j hj ↦ hg j ((Finset.mem_Icc.mp hj).2.trans_lt hs_lt))
      ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hs).1⟩⟩
  exact ⟨s, hs, (le_div_iff₀ hden).mp (ht.trans_eq hsup)⟩

private lemma wc_pm_discrete_riesz_sunrise {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j) (t : ℝ) :
    ∀ a : ℕ, t * ∑ r ∈ (Finset.Ico a N).filter (fun r ↦ t ≤ wc_pm_maxRightAvg N g y r), g r ≤
      ∑ r ∈ (Finset.Ico a N).filter (fun r ↦ t ≤ wc_pm_maxRightAvg N g y r), g r * y r := by
  intro a
  induction hlen : N - a using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    classical
    set E := (Finset.Ico a N).filter (fun r ↦ t ≤ wc_pm_maxRightAvg N g y r)
    by_cases hE : E.Nonempty
    · let r₀ := E.min' hE
      have hr₀_mem : r₀ ∈ E := Finset.min'_mem E hE
      have ha_r₀ : a ≤ r₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₀_mem).1).1
      have hr₀_N : r₀ < N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr₀_mem).1).2
      have hr₀_ge : t ≤ wc_pm_maxRightAvg N g y r₀ := (Finset.mem_filter.mp hr₀_mem).2
      obtain ⟨s_wit, hs_wit_mem, hs_wit_ineq⟩ :=
        wc_pm_exists_le_sum_ge_of_le_maxRightAvg hg hr₀_N hr₀_ge
      let S := (Finset.Icc r₀ (N - 1)).filter
        (fun s ↦ t * ∑ j ∈ Finset.Icc r₀ s, g j ≤ ∑ j ∈ Finset.Icc r₀ s, g j * y j)
      have hS_ne : S.Nonempty := ⟨s_wit, Finset.mem_filter.mpr ⟨hs_wit_mem, hs_wit_ineq⟩⟩
      let s₀ := S.min' hS_ne
      have hs₀_mem : s₀ ∈ S := Finset.min'_mem S hS_ne
      have hs₀_Icc : s₀ ∈ Finset.Icc r₀ (N - 1) := (Finset.mem_filter.mp hs₀_mem).1
      have hr₀_s₀ : r₀ ≤ s₀ := (Finset.mem_Icc.mp hs₀_Icc).1
      have hs₀_N : s₀ < N :=
        Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hs₀_Icc).2 (Nat.sub_lt hr₀_N.bot_lt one_pos)
      have hs₀_ineq : t * ∑ j ∈ Finset.Icc r₀ s₀, g j ≤ ∑ j ∈ Finset.Icc r₀ s₀, g j * y j :=
        (Finset.mem_filter.mp hs₀_mem).2
      have hall_Icc : ∀ j ∈ Finset.Icc r₀ s₀, t ≤ wc_pm_maxRightAvg N g y j := fun j hj ↦ by
        have hr₀j : r₀ ≤ j := (Finset.mem_Icc.mp hj).1
        have hjs₀ : j ≤ s₀ := (Finset.mem_Icc.mp hj).2
        rcases eq_or_lt_of_le hr₀j with rfl | hgt
        · exact hr₀_ge
        · have hj1_lt : j - 1 < s₀ := by omega
          have hj1_notMem : j - 1 ∉ S := fun hmem ↦
            lt_irrefl _ (hj1_lt.trans_le (Finset.min'_le S _ hmem))
          have hj1_Icc : j - 1 ∈ Finset.Icc r₀ (N - 1) :=
            Finset.mem_Icc.mpr ⟨by omega,
              (Nat.le_of_lt hj1_lt).trans (Finset.mem_Icc.mp hs₀_Icc).2⟩
          have hlt_pre : ∑ i ∈ Finset.Icc r₀ (j - 1), g i * y i <
              t * ∑ i ∈ Finset.Icc r₀ (j - 1), g i := by
            by_contra hge
            exact hj1_notMem (Finset.mem_filter.mpr ⟨hj1_Icc, not_lt.mp hge⟩)
          have hIcc_eq : Finset.Icc r₀ s₀ = Finset.Icc r₀ (j - 1) ∪ Finset.Icc j s₀ := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_union]
            omega
          have hIcc_disj : Disjoint (Finset.Icc r₀ (j - 1)) (Finset.Icc j s₀) :=
            Finset.disjoint_left.mpr fun x h1 h2 ↦ by
              have h1' := (Finset.mem_Icc.mp h1).2
              have h2' := (Finset.mem_Icc.mp h2).1
              omega
          have hsplit_g := Finset.sum_union (f := g) hIcc_disj
          have hsplit_gy := Finset.sum_union (f := fun i ↦ g i * y i) hIcc_disj
          rw [← hIcc_eq] at hsplit_g hsplit_gy
          rw [hsplit_g, hsplit_gy, mul_add] at hs₀_ineq
          have hden : 0 < ∑ i ∈ Finset.Icc j s₀, g i :=
            Finset.sum_pos (fun i hi ↦ hg i ((Finset.mem_Icc.mp hi).2.trans_lt hs₀_N))
              ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, hjs₀⟩⟩
          exact ((le_div_iff₀ hden).mpr (by linarith)).trans
            ((div_le_iff₀ hden).mpr (wc_pm_sum_mul_le_maxRightAvg_mul_sum hg hjs₀ hs₀_N))
      let E_tail := (Finset.Ico (s₀ + 1) N).filter (fun r ↦ t ≤ wc_pm_maxRightAvg N g y r)
      have hE_eq : E = Finset.Icc r₀ s₀ ∪ E_tail := by
        ext x
        simp only [E, E_tail, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hax, hxN⟩, htx⟩
          have hr₀_le_x : r₀ ≤ x :=
            Finset.min'_le E x (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hax, hxN⟩, htx⟩)
          by_cases hxs₀ : x ≤ s₀
          · exact Or.inl ⟨hr₀_le_x, hxs₀⟩
          · exact Or.inr ⟨⟨by omega, hxN⟩, htx⟩
        · rintro (⟨hr₀x, hxs₀⟩ | ⟨⟨hs₀x, hxN⟩, htx⟩)
          · exact ⟨⟨by omega, Nat.lt_of_le_of_lt hxs₀ hs₀_N⟩,
              hall_Icc x (Finset.mem_Icc.mpr ⟨hr₀x, hxs₀⟩)⟩
          · exact ⟨⟨by omega, hxN⟩, htx⟩
      have hdisj : Disjoint (Finset.Icc r₀ s₀) E_tail :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          have h1' := (Finset.mem_Icc.mp h1).2
          have h2' := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
          omega
      rw [hE_eq, Finset.sum_union hdisj, Finset.sum_union hdisj, mul_add]
      exact add_le_add hs₀_ineq (ih (N - (s₀ + 1)) (by omega) (s₀ + 1) rfl)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE]
      simp

private lemma wc_pm_sum_mul_maxRightAvg_sq_le {N : ℕ} {g y : ℕ → ℝ} (hg : ∀ j < N, 0 < g j)
    (hy : ∀ j < N, 0 ≤ y j) :
    ∑ r ∈ Finset.range N, g r * wc_pm_maxRightAvg N g y r ^ 2 ≤
      4 * ∑ j ∈ Finset.range N, g j * y j ^ 2 := by
  classical
  let M : ℕ → ℝ := wc_pm_maxRightAvg N g y
  let V : Finset ℝ := insert 0 ((Finset.range N).image M)
  let L : ℕ := V.card
  let v : Fin L ↪o ℝ := V.orderEmbOfFin rfl
  let vf : ℕ → ℝ := fun i ↦ if hi : i < L then v ⟨i, hi⟩ else 0
  have h0_mem : (0 : ℝ) ∈ V := Finset.mem_insert_self 0 _
  have hL_pos : 0 < L := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hv_nonneg : ∀ i : Fin L, 0 ≤ v i := fun i ↦ by
    rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem V rfl i) with heq | hmem'
    · exact heq.ge
    · obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hmem'
      exact hr_eq ▸ wc_pm_maxRightAvg_nonneg hg hy r
  have hv0 : vf 0 = 0 := by
    simp only [vf, hL_pos, ↓reduceDIte]
    apply le_antisymm _ (hv_nonneg ⟨0, hL_pos⟩)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (by
      rw [Finset.image_orderEmbOfFin_univ V rfl]
      exact h0_mem)
    exact (v.monotone (Nat.zero_le i.1)).trans_eq hi
  have htelescope : ∀ (φ : ℝ → ℝ), φ 0 = 0 → ∀ r ∈ Finset.range N,
      φ (M r) = ∑ i ∈ Finset.range (L - 1),
        if vf (i + 1) ≤ M r then φ (vf (i + 1)) - φ (vf i) else 0 := fun φ hφ0 r hr ↦ by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (by
      rw [Finset.image_orderEmbOfFin_univ V rfl]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem M hr))
    have hfilter : ∑ i ∈ Finset.range (L - 1),
        (if vf (i + 1) ≤ M r then φ (vf (i + 1)) - φ (vf i) else 0) =
        ∑ i ∈ Finset.range q.1, (φ (vf (i + 1)) - φ (vf i)) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_sub_one_of_lt q.2))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < q.1 := Finset.mem_range.mp hi
        have hi1_lt : i + 1 < L := by omega
        have hle : vf (i + 1) ≤ M r := by
          simp only [vf, hi1_lt, ↓reduceDIte]
          exact (v.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hi_lt))).trans_eq hq
        simp [hle]
      · intro i hi hnot
        have hi1_lt : i + 1 < L := by
          have hi_m := Finset.mem_range.mp hi
          omega
        have hlt_v : M r < vf (i + 1) := by
          simp only [vf, hi1_lt, ↓reduceDIte]
          have hgt : q < (⟨i + 1, hi1_lt⟩ : Fin L) := Fin.mk_lt_mk.mpr (by
            have hnot' := not_lt.mp (mt Finset.mem_range.mpr hnot)
            omega)
          exact hq ▸ v.strictMono hgt
        simp [not_le.mpr hlt_v]
    have htel : ∀ m, ∑ i ∈ Finset.range m, (φ (vf (i + 1)) - φ (vf i)) = φ (vf m) - φ (vf 0) :=
      fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          ring
    rw [hfilter, htel q.1, hv0, hφ0, sub_zero, show vf q.1 = M r by
      have hqL : q.1 < L := q.2
      simp only [vf, hqL, ↓reduceDIte]
      exact hq]
  have hlayer : ∑ r ∈ Finset.range N, g r * M r ^ 2 ≤
      2 * ∑ r ∈ Finset.range N, g r * y r * M r := by
    have hlhs : ∑ r ∈ Finset.range N, g r * M r ^ 2 =
        ∑ i ∈ Finset.range (L - 1), (vf (i + 1) ^ 2 - vf i ^ 2) *
          ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r := by
      rw [Nat.Ico_zero_eq_range]
      calc ∑ r ∈ Finset.range N, g r * M r ^ 2
          = ∑ r ∈ Finset.range N, ∑ i ∈ Finset.range (L - 1),
              g r * (if vf (i + 1) ≤ M r then vf (i + 1) ^ 2 - vf i ^ 2 else 0) :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [htelescope (fun x ↦ x ^ 2) (by norm_num) r hr, Finset.mul_sum]
        _ = ∑ i ∈ Finset.range (L - 1), ∑ r ∈ Finset.range N,
              if vf (i + 1) ≤ M r then (vf (i + 1) ^ 2 - vf i ^ 2) * g r else 0 :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              split_ifs
              · ring
              · ring)
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hrhs : 2 * ∑ r ∈ Finset.range N, g r * y r * M r =
        ∑ i ∈ Finset.range (L - 1), 2 * (vf (i + 1) - vf i) *
          ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r * y r := by
      rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
      calc ∑ r ∈ Finset.range N, 2 * (g r * y r * M r)
          = ∑ r ∈ Finset.range N, ∑ i ∈ Finset.range (L - 1),
              2 * (g r * y r) * (if vf (i + 1) ≤ M r then vf (i + 1) - vf i else 0) :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [show 2 * (g r * y r * M r) = 2 * (g r * y r) * M r by ring, ← Finset.mul_sum]
              exact congr_arg (2 * (g r * y r) * ·) (htelescope id rfl r hr)
        _ = ∑ i ∈ Finset.range (L - 1), ∑ r ∈ Finset.range N,
              if vf (i + 1) ≤ M r then 2 * (vf (i + 1) - vf i) * (g r * y r) else 0 :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
              split_ifs
              · ring
              · ring)
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, ← Finset.mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < L - 1 := Finset.mem_range.mp hi
    have hi1_lt : i + 1 < L := by omega
    have hi0_lt : i < L := by omega
    have hv_le : vf i ≤ vf (i + 1) := by
      simp only [vf, hi0_lt, hi1_lt, ↓reduceDIte]
      exact v.monotone (Fin.mk_le_mk.mpr (Nat.le_succ i))
    have hdiff_nn : 0 ≤ vf (i + 1) - vf i := sub_nonneg.mpr hv_le
    have hsum_g_nn : 0 ≤ ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r :=
      Finset.sum_nonneg fun r hr ↦ (hg r (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2).le
    have hsq_le : vf (i + 1) ^ 2 - vf i ^ 2 ≤ 2 * (vf (i + 1) - vf i) * vf (i + 1) := by
      nlinarith [sq_nonneg (vf (i + 1) - vf i)]
    calc (vf (i + 1) ^ 2 - vf i ^ 2) *
          ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r
        ≤ (2 * (vf (i + 1) - vf i) * vf (i + 1)) *
            ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r :=
          mul_le_mul_of_nonneg_right hsq_le hsum_g_nn
      _ = 2 * (vf (i + 1) - vf i) * (vf (i + 1) *
            ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r) := by ring
      _ ≤ 2 * (vf (i + 1) - vf i) *
            ∑ r ∈ (Finset.Ico 0 N).filter (fun r ↦ vf (i + 1) ≤ M r), g r * y r :=
          mul_le_mul_of_nonneg_left (wc_pm_discrete_riesz_sunrise hg (vf (i + 1)) 0)
            (mul_nonneg zero_le_two hdiff_nn)
  set S_M : ℝ := ∑ r ∈ Finset.range N, g r * M r ^ 2
  set S_y : ℝ := ∑ r ∈ Finset.range N, g r * y r ^ 2
  have hSM_nn : 0 ≤ S_M := Finset.sum_nonneg fun r hr ↦
    mul_nonneg (hg r (Finset.mem_range.mp hr)).le (sq_nonneg _)
  have hcs : (∑ r ∈ Finset.range N, g r * y r * M r) ^ 2 ≤ S_y * S_M := by
    rw [show ∑ r ∈ Finset.range N, g r * y r * M r =
      ∑ r ∈ Finset.range N, (Real.sqrt (g r) * y r) * (Real.sqrt (g r) * M r) from
        Finset.sum_congr rfl fun r hr ↦ by
          rw [show (Real.sqrt (g r) * y r) * (Real.sqrt (g r) * M r) =
            Real.sqrt (g r) ^ 2 * y r * M r by ring,
            Real.sq_sqrt (hg r (Finset.mem_range.mp hr)).le]]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) _ _).trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun r hr ↦ by
        rw [mul_pow, Real.sq_sqrt (hg r (Finset.mem_range.mp hr)).le]
    · exact Finset.sum_congr rfl fun r hr ↦ by
        rw [mul_pow, Real.sq_sqrt (hg r (Finset.mem_range.mp hr)).le]
  by_cases h0 : S_M = 0
  · rw [h0]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r hr ↦
      mul_nonneg (hg r (Finset.mem_range.mp hr)).le (sq_nonneg _))
  · nlinarith [lt_of_le_of_ne hSM_nn (Ne.symm h0)]

private lemma wc_pm_abel_inner_bound {M : ℕ} {g y x : ℕ → ℝ} (hg : ∀ r < M, 0 < g r)
    (hy : ∀ r < M, 0 ≤ y r) {n : ℕ} (hn : n < M)
    (hx_eq : ∀ m, n ≤ m → m < M → x m = ∑ j ∈ Finset.Icc n m, g j) :
    ∑ k ∈ Finset.Icc n (M - 1), g k * y k / x k ^ 2 ≤ 2 * wc_pm_maxRightAvg M g y n / g n := by
  have hM_pos : 0 < M := lt_of_le_of_lt (Nat.zero_le n) hn
  let P : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Icc n m, g j * y j
  have hx_pos : ∀ m, n ≤ m → m < M → 0 < x m := fun m hnm hm ↦ by
    rw [hx_eq m hnm hm]
    exact Finset.sum_pos (fun j hj ↦ hg j ((Finset.mem_Icc.mp hj).2.trans_lt hm))
      ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩⟩
  have hP_le : ∀ m, n ≤ m → m < M → P m ≤ wc_pm_maxRightAvg M g y n * x m := fun m hnm hm ↦ by
    rw [hx_eq m hnm hm]
    exact wc_pm_sum_mul_le_maxRightAvg_mul_sum hg hnm hm
  have habel : ∀ m, n ≤ m → ∑ k ∈ Finset.Icc n m, g k * y k / x k ^ 2 =
      (∑ k ∈ Finset.Ico n m, P k * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2)) + P m / x m ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro hnm
      obtain rfl := Nat.eq_zero_of_le_zero hnm
      simp [P]
    | succ m ihm =>
      intro hnm
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · simp [P]
      · have hIcc : Finset.Icc n (m + 1) = insert (m + 1) (Finset.Icc n m) := by
          ext z
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hIco : Finset.Ico n (m + 1) = insert m (Finset.Ico n m) := by
          ext z
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hPm1 : P (m + 1) = P m + g (m + 1) * y (m + 1) := by
          dsimp [P]
          rw [hIcc, Finset.sum_insert (by simp)]
          ring
        rw [hIcc, Finset.sum_insert (by simp), ihm (by omega), hIco, Finset.sum_insert (by simp),
          hPm1]
        ring
  have htel : ∀ m, n ≤ m → ∑ k ∈ Finset.Ico n m, (2 / x k - 2 / x (k + 1)) = 2 / x n - 2 / x m :=
    fun m ↦ by
      induction m with
      | zero =>
        intro hnm
        obtain rfl := Nat.eq_zero_of_le_zero hnm
        simp
      | succ m ihm =>
        intro hnm
        rcases eq_or_lt_of_le hnm with rfl | hlt
        · simp
        · have hIco : Finset.Ico n (m + 1) = insert m (Finset.Ico n m) := by
            ext z
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hIco, Finset.sum_insert (by simp), ihm (by omega)]
          ring
  have hstep : ∀ {a b : ℝ}, 0 < a → a ≤ b → a * (1 / a ^ 2 - 1 / b ^ 2) ≤ 2 / a - 2 / b :=
    fun {a b} ha hab ↦ by
      have hb : 0 < b := lt_of_lt_of_le ha hab
      rw [show a * (1 / a ^ 2 - 1 / b ^ 2) = (b ^ 2 - a ^ 2) / (a * b ^ 2) by
          field_simp [ha.ne', hb.ne'],
        show 2 / a - 2 / b = (2 * b * (b - a)) / (a * b ^ 2) by field_simp [ha.ne', hb.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (b - a)]) (by positivity)
  have hnM : n ≤ M - 1 := Nat.le_sub_one_of_lt hn
  have hM1 : M - 1 < M := Nat.sub_lt hM_pos one_pos
  rw [habel (M - 1) hnM]
  have hsum_Ico : ∑ k ∈ Finset.Ico n (M - 1), P k * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2) ≤
      wc_pm_maxRightAvg M g y n * (2 / x n - 2 / x (M - 1)) := by
    rw [← htel (M - 1) hnM, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
    have hk1 : k + 1 < M := by
      have hk' := (Finset.mem_Ico.mp hk).2
      omega
    have hxk_pos : 0 < x k := hx_pos k hnk (by omega)
    have hxk_le : x k ≤ x (k + 1) := by
      rw [hx_eq k hnk (by omega), hx_eq (k + 1) (by omega) hk1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ k))
        fun j hj _ ↦ (hg j ((Finset.mem_Icc.mp hj).2.trans_lt hk1)).le
    have hinv_nn : 0 ≤ 1 / x k ^ 2 - 1 / x (k + 1) ^ 2 :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hxk_pos 2)
        (pow_le_pow_left₀ hxk_pos.le hxk_le 2))
    calc P k * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2)
        ≤ (wc_pm_maxRightAvg M g y n * x k) * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (hP_le k hnk (by omega)) hinv_nn
      _ = wc_pm_maxRightAvg M g y n * (x k * (1 / x k ^ 2 - 1 / x (k + 1) ^ 2)) := by ring
      _ ≤ wc_pm_maxRightAvg M g y n * (2 / x k - 2 / x (k + 1)) :=
          mul_le_mul_of_nonneg_left (hstep hxk_pos hxk_le) (wc_pm_maxRightAvg_nonneg hg hy n)
  have hlast : P (M - 1) / x (M - 1) ^ 2 ≤ 2 * wc_pm_maxRightAvg M g y n / x (M - 1) := by
    have hxM := hx_pos (M - 1) hnM hM1
    have hMn_nn := wc_pm_maxRightAvg_nonneg hg hy n
    calc P (M - 1) / x (M - 1) ^ 2
        ≤ (wc_pm_maxRightAvg M g y n * x (M - 1)) / x (M - 1) ^ 2 :=
          div_le_div_of_nonneg_right (hP_le (M - 1) hnM hM1) (sq_nonneg _)
      _ = wc_pm_maxRightAvg M g y n / x (M - 1) := by field_simp [hxM.ne']
      _ ≤ 2 * wc_pm_maxRightAvg M g y n / x (M - 1) :=
          div_le_div_of_nonneg_right (by linarith) hxM.le
  have hxn : x n = g n := by
    rw [hx_eq n le_rfl hn]
    simp
  rw [hxn] at hsum_Ico
  have hring : wc_pm_maxRightAvg M g y n * (2 / g n - 2 / x (M - 1)) +
      2 * wc_pm_maxRightAvg M g y n / x (M - 1) = 2 * wc_pm_maxRightAvg M g y n / g n := by ring
  linarith

/-- **Preissmann's sorted upper-triangular weighted inverse-square bound** (Preissmann 1984):
for strictly increasing points `e : Fin N → ℝ`, positive radii `d : Fin N → ℝ` with
`max (d i) (d j) ≤ |e i - e j|` (`i ≠ j`), and nonnegative `u : Fin N → ℝ`,
`∑_{i} ∑_{e_i < e_j} d_i √(d_i d_j) (e_j - e_i)⁻² u_i u_j ≤ 4 ∑_i u_i²`. -/
theorem sum_upper_weighted_offDiag_sorted_le {N : ℕ} {e d u : Fin N → ℝ}
    (he : StrictMono e) (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 ≤ u i)
    (hsep : ∀ i j : Fin N, i ≠ j → max (d i) (d j) ≤ |e i - e j|) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e i < e j),
        d i * Real.sqrt (d i * d j) * ((e j - e i)⁻¹) ^ 2 * (u i * u j) ≤
      4 * ∑ i : Fin N, u i ^ 2 := by
  classical
  by_cases hN1 : N ≤ 1
  · have hzero : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e i < e j),
        d i * Real.sqrt (d i * d j) * ((e j - e i)⁻¹) ^ 2 * (u i * u j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hij : i < j := he.lt_iff_lt.mp (Finset.mem_filter.mp hj).2
        omega
    rw [hzero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · push Not at hN1
    let M : ℕ := N - 1
    have hM_pos : 0 < M := by omega
    let ef : ℕ → ℝ := fun r ↦ if hr : r < N then e ⟨r, hr⟩ else 0
    let df : ℕ → ℝ := fun r ↦ if hr : r < N then d ⟨r, hr⟩ else 1
    let uf : ℕ → ℝ := fun r ↦ if hr : r < N then u ⟨r, hr⟩ else 0
    let g : ℕ → ℝ := fun r ↦ if r < M then ef (r + 1) - ef r else 1
    let y : ℕ → ℝ := fun r ↦ if r < M then Real.sqrt (df (r + 1)) * uf (r + 1) / g r else 0
    have hdf_pos : ∀ r < N, 0 < df r := fun r hr ↦ by
      simp only [df, hr, ↓reduceDIte]
      exact hd _
    have huf_nn : ∀ r < N, 0 ≤ uf r := fun r hr ↦ by
      simp only [uf, hr, ↓reduceDIte]
      exact hu _
    have hg_pos : ∀ r < M, 0 < g r := fun r hr ↦ by
      have hr0 : r < N := by omega
      have hr1 : r + 1 < N := by omega
      simp only [g, ef, hr, hr0, hr1, ↓reduceIte, ↓reduceDIte]
      exact sub_pos.mpr (he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
    have hy_nn : ∀ r < M, 0 ≤ y r := fun r hr ↦ by
      simp only [y, hr, ↓reduceIte]
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (huf_nn (r + 1) (by omega)))
        (hg_pos r hr).le
    have hsep_adj : ∀ r < M, max (df r) (df (r + 1)) ≤ g r := fun r hr ↦ by
      have hr0 : r < N := by omega
      have hr1 : r + 1 < N := by omega
      simp only [g, ef, df, hr, hr0, hr1, ↓reduceIte, ↓reduceDIte]
      have hlt : e ⟨r, hr0⟩ < e ⟨r + 1, hr1⟩ := he (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      have hne : (⟨r, hr0⟩ : Fin N) ≠ ⟨r + 1, hr1⟩ :=
        Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      have hs := hsep ⟨r, hr0⟩ ⟨r + 1, hr1⟩ hne
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hs
    have hsum_g : ∀ n m, n ≤ m → m < M → ∑ j ∈ Finset.Icc n m, g j = ef (m + 1) - ef n := by
      intro n m
      induction m with
      | zero =>
        intro hnm hm
        obtain rfl := Nat.eq_zero_of_le_zero hnm
        simp [g, hm]
      | succ m ihm =>
        intro hnm hm
        rcases eq_or_lt_of_le hnm with rfl | hlt
        · simp [g, hm]
        · have hIcc : Finset.Icc n (m + 1) = insert (m + 1) (Finset.Icc n m) := by
            ext z
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert (by simp), ihm (by omega) (by omega)]
          simp only [g, hm, ↓reduceIte]
          ring
    let A : ℕ → ℝ := fun n ↦ df n * Real.sqrt (df n) *
      ∑ k ∈ Finset.Icc n (M - 1), Real.sqrt (df (k + 1)) * uf (k + 1) / (ef (k + 1) - ef n) ^ 2
    have hA_sq : ∀ n ∈ Finset.range M,
        A n ^ 2 ≤ 4 * g n * wc_pm_maxRightAvg M g y n ^ 2 := fun n hn_m ↦ by
      have hn : n < M := Finset.mem_range.mp hn_m
      have hgn_pos := hg_pos n hn
      have hAn_nn : 0 ≤ A n :=
        mul_nonneg (mul_nonneg (hdf_pos n (by omega)).le (Real.sqrt_nonneg _))
          (Finset.sum_nonneg fun k hk ↦ div_nonneg
            (mul_nonneg (Real.sqrt_nonneg _) (huf_nn (k + 1) (by
              have hk' := (Finset.mem_Icc.mp hk).2
              omega))) (sq_nonneg _))
      have hinner : ∑ k ∈ Finset.Icc n (M - 1),
          Real.sqrt (df (k + 1)) * uf (k + 1) / (ef (k + 1) - ef n) ^ 2 ≤
          2 * wc_pm_maxRightAvg M g y n / g n := by
        have heq : ∑ k ∈ Finset.Icc n (M - 1),
            Real.sqrt (df (k + 1)) * uf (k + 1) / (ef (k + 1) - ef n) ^ 2 =
            ∑ k ∈ Finset.Icc n (M - 1), g k * y k / (ef (k + 1) - ef n) ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkM : k < M := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hk).2
              (Nat.sub_lt hM_pos one_pos)
            simp only [y, hkM, ↓reduceIte, mul_div_cancel₀ _ (hg_pos k hkM).ne']
        rw [heq]
        exact wc_pm_abel_inner_bound hg_pos hy_nn hn fun m hnm hm ↦ (hsum_g n m hnm hm).symm
      have hdn_g : df n ≤ g n := (le_max_left _ _).trans (hsep_adj n hn)
      have hAn_le : A n ≤ 2 * Real.sqrt (g n) * wc_pm_maxRightAvg M g y n := by
        calc A n
            ≤ (g n * Real.sqrt (g n)) * (2 * wc_pm_maxRightAvg M g y n / g n) :=
              mul_le_mul
                (mul_le_mul hdn_g (Real.sqrt_le_sqrt hdn_g) (Real.sqrt_nonneg _) hgn_pos.le)
                hinner (Finset.sum_nonneg fun k hk ↦ div_nonneg
                  (mul_nonneg (Real.sqrt_nonneg _) (huf_nn (k + 1) (by
                    have hk' := (Finset.mem_Icc.mp hk).2
                    omega))) (sq_nonneg _))
                (mul_nonneg hgn_pos.le (Real.sqrt_nonneg _))
          _ = 2 * Real.sqrt (g n) * wc_pm_maxRightAvg M g y n := by field_simp [hgn_pos.ne']
      calc A n ^ 2
          ≤ (2 * Real.sqrt (g n) * wc_pm_maxRightAvg M g y n) ^ 2 :=
            pow_le_pow_left₀ hAn_nn hAn_le 2
        _ = 4 * g n * wc_pm_maxRightAvg M g y n ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hgn_pos.le]
            ring
    have hsum_uf_eq : ∑ r ∈ Finset.range N, uf r ^ 2 = ∑ i : Fin N, u i ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ uf r ^ 2) N]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [uf, i.2]
    have hsum_gy2 : ∑ j ∈ Finset.range M, g j * y j ^ 2 ≤ ∑ i : Fin N, u i ^ 2 := by
      calc ∑ j ∈ Finset.range M, g j * y j ^ 2
          ≤ ∑ j ∈ Finset.range M, uf (j + 1) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
            have hjM : j < M := Finset.mem_range.mp hj
            have hgj := hg_pos j hjM
            simp only [y, hjM, ↓reduceIte, div_pow, mul_pow,
              Real.sq_sqrt (hdf_pos (j + 1) (by omega)).le]
            rw [show g j * (df (j + 1) * uf (j + 1) ^ 2 / g j ^ 2) =
              (df (j + 1) / g j) * uf (j + 1) ^ 2 by field_simp [hgj.ne']]
            exact mul_le_of_le_one_left (sq_nonneg _)
              ((div_le_one hgj).mpr ((le_max_right _ _).trans (hsep_adj j hjM)))
        _ = ∑ r ∈ Finset.Ico 1 N, uf r ^ 2 := by
            rw [show N = M + 1 by omega]
            exact Finset.sum_bij (fun j _ ↦ j + 1)
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by
                have hj' := Finset.mem_range.mp hj
                omega⟩)
              (fun _ _ _ _ h ↦ by omega)
              (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by
                have hr' := Finset.mem_Ico.mp hr
                omega), by
                have hr' := Finset.mem_Ico.mp hr
                omega⟩) (fun _ _ ↦ rfl)
        _ ≤ ∑ r ∈ Finset.range N, uf r ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2) fun _ _ _ ↦ sq_nonneg _
        _ = ∑ i : Fin N, u i ^ 2 := hsum_uf_eq
    have hlhs_eq : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e i < e j),
        d i * Real.sqrt (d i * d j) * ((e j - e i)⁻¹) ^ 2 * (u i * u j) =
        ∑ n ∈ Finset.range M, uf n * A n := by
      let G : ℕ → ℝ := fun n ↦ if hn : n < N then
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e ⟨n, hn⟩ < e j),
          d ⟨n, hn⟩ * Real.sqrt (d ⟨n, hn⟩ * d j) *
            ((e j - e ⟨n, hn⟩)⁻¹) ^ 2 * (u ⟨n, hn⟩ * u j) else 0
      have hstep1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ e i < e j),
          d i * Real.sqrt (d i * d j) * ((e j - e i)⁻¹) ^ 2 * (u i * u j) =
          ∑ n ∈ Finset.range N, G n := by
        rw [← Fin.sum_univ_eq_sum_range G N]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [G, i.2]
      rw [hstep1, show N = M + 1 by omega, Finset.sum_range_succ]
      have hlast0 : G M = 0 := by
        have hMN : M < N := by omega
        simp only [G, hMN, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j hj ↦ by
          have hjlt : M < j.1 := Fin.mk_lt_mk.mp (he.lt_iff_lt.mp (Finset.mem_filter.mp hj).2)
          have hj2 := j.2
          omega
      rw [hlast0, add_zero]
      refine Finset.sum_congr rfl fun n hn_m ↦ ?_
      have hn : n < M := Finset.mem_range.mp hn_m
      have hnN : n < N := by omega
      simp only [G, hnN, ↓reduceDIte, A, uf, df]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j.1 - 1)
        (fun j hj ↦ by
          have hjlt : n < j.1 := Fin.mk_lt_mk.mp (he.lt_iff_lt.mp (Finset.mem_filter.mp hj).2)
          have hj2 := j.2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb hab ↦ by
          have ha' : n < a.1 := Fin.mk_lt_mk.mp (he.lt_iff_lt.mp (Finset.mem_filter.mp ha).2)
          have hb' : n < b.1 := Fin.mk_lt_mk.mp (he.lt_iff_lt.mp (Finset.mem_filter.mp hb).2)
          exact Fin.ext (by omega))
        (fun k hk ↦ by
          have hk1N : k + 1 < N := by
            have hk' := (Finset.mem_Icc.mp hk).2
            omega
          exact ⟨⟨k + 1, hk1N⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            he (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).1))⟩, by simp⟩)
        (fun j hj ↦ by
          have hlt : (⟨n, hnN⟩ : Fin N) < j := he.lt_iff_lt.mp (Finset.mem_filter.mp hj).2
          have hjlt : n < j.1 := Fin.mk_lt_mk.mp hlt
          have hj2 := j.2
          have hj1 : j.1 - 1 + 1 < N := by omega
          have hfin : (⟨j.1 - 1 + 1, hj1⟩ : Fin N) = j :=
            Fin.ext (Nat.sub_add_cancel (Nat.one_le_of_lt hjlt))
          simp only [ef, hnN, hj1, ↓reduceDIte, hfin]
          rw [Real.sqrt_mul (hd _).le, inv_pow, div_eq_mul_inv]
          ring)
    have hsum_u_le : ∑ n ∈ Finset.range M, uf n ^ 2 ≤ ∑ i : Fin N, u i ^ 2 := by
      rw [← hsum_uf_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ sq_nonneg _
    have hsum_A2 : ∑ n ∈ Finset.range M, A n ^ 2 ≤ 16 * ∑ i : Fin N, u i ^ 2 := by
      calc ∑ n ∈ Finset.range M, A n ^ 2
          ≤ ∑ n ∈ Finset.range M, 4 * g n * wc_pm_maxRightAvg M g y n ^ 2 := Finset.sum_le_sum hA_sq
        _ = 4 * ∑ n ∈ Finset.range M, g n * wc_pm_maxRightAvg M g y n ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 4 * (4 * ∑ j ∈ Finset.range M, g j * y j ^ 2) :=
            mul_le_mul_of_nonneg_left (wc_pm_sum_mul_maxRightAvg_sq_le hg_pos hy_nn) (by norm_num)
        _ ≤ 4 * (4 * ∑ i : Fin N, u i ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_gy2 (by norm_num))
              (by norm_num)
        _ = 16 * ∑ i : Fin N, u i ^ 2 := by ring
    have hcs_sq : (∑ n ∈ Finset.range M, uf n * A n) ^ 2 ≤ (4 * ∑ i : Fin N, u i ^ 2) ^ 2 := by
      calc (∑ n ∈ Finset.range M, uf n * A n) ^ 2
          ≤ (∑ n ∈ Finset.range M, uf n ^ 2) * ∑ n ∈ Finset.range M, A n ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) _ _
        _ ≤ (∑ i : Fin N, u i ^ 2) * (16 * ∑ i : Fin N, u i ^ 2) :=
            mul_le_mul hsum_u_le hsum_A2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (4 * ∑ i : Fin N, u i ^ 2) ^ 2 := by ring
    rw [hlhs_eq]
    exact (Real.le_sqrt_of_sq_le hcs_sq).trans_eq (Real.sqrt_sq (by positivity))

/-- **Preissmann's upper-triangular weighted inverse-square bound** on any finite type `κ`
(Preissmann 1984): if `d : κ → (0, ∞)` and `f : κ → ℝ` satisfy
`max (d p) (d q) ≤ |f p - f q|` for all `p ≠ q`, then for all nonnegative `u : κ → ℝ`,
`∑_p ∑_{f_p < f_q} d_p √(d_p d_q) (f_q - f_p)⁻² u_p u_q ≤ 4 ∑_p u_p²`. -/
theorem sum_upper_weighted_offDiag_le {κ : Type*} [Fintype κ] {f d u : κ → ℝ}
    (hd : ∀ p, 0 < d p) (hu : ∀ p, 0 ≤ u p)
    (hsep : Pairwise (fun p q ↦ max (d p) (d q) ≤ |f p - f q|)) :
    ∑ p : κ, ∑ q ∈ Finset.univ.filter (fun q ↦ f p < f q),
        d p * Real.sqrt (d p * d q) * ((f q - f p)⁻¹) ^ 2 * (u p * u q) ≤
      4 * ∑ p : κ, u p ^ 2 := by
  classical
  have hfinj : Function.Injective f := fun p q hpq ↦ by
    by_contra hne
    have hle := (le_max_left _ _).trans (hsep hne)
    rw [hpq, sub_self, abs_zero] at hle
    linarith [hd p]
  set T : Finset ℝ := Finset.univ.image f
  let N : ℕ := T.card
  set e : Fin N ↪o ℝ := T.orderEmbOfFin rfl
  have hmem_T : ∀ i : Fin N, ∃ m : κ, f m = e i := fun i ↦ by
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem T rfl i)
    exact ⟨m, hm⟩
  let idx : Fin N → κ := fun i ↦ Classical.choose (hmem_T i)
  have hidx_eq : ∀ i : Fin N, f (idx i) = e i := fun i ↦ Classical.choose_spec (hmem_T i)
  have hidx_bij : Function.Bijective idx := by
    refine (Fintype.bijective_iff_injective_and_card idx).mpr ⟨fun i j hij ↦
      e.injective (by rw [← hidx_eq i, ← hidx_eq j, hij]), ?_⟩
    simp [N, T, Finset.card_image_of_injective _ hfinj]
  let eqv : Fin N ≃ κ := Equiv.ofBijective idx hidx_bij
  have hfe : ∀ i : Fin N, f (eqv i) = e i := hidx_eq
  have hred := sum_upper_weighted_offDiag_sorted_le e.strictMono (fun i ↦ hd (eqv i))
    (fun i ↦ hu (eqv i)) (fun i j hij ↦ by
      simpa only [hfe] using hsep (eqv.injective.ne hij))
  rw [Equiv.sum_comp eqv (fun m ↦ u m ^ 2)] at hred
  refine le_trans (le_of_eq ?_) hred
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp eqv]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [hfe]

end PaperLib.NumberTheory.Sieve.ProgressionSieve
