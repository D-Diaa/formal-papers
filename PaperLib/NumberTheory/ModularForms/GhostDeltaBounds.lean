/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostDeltaLaplacian
import PaperLib.NumberTheory.ModularForms.GhostDualityPairing
import PaperLib.NumberTheory.ModularForms.GhostGouveaLayers
import PaperLib.NumberTheory.ModularForms.GhostNearSteinberg

/-!
# Quadratic Lower Bounds on `Δ - Δ'` for Ghost Series

This module proves unconditionally under standard Lean axioms Corollary 5.10 of
Liu–Truong–Xiao–Zhao (`[LTXZ24]`) on quadratic lower bounds for
`ghostDelta p a s k_bullet ℓ'' - ghostDeltaPrime p a s k_bullet ℓ`.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostDelta_sub_deltaPrime_bounds`:
  for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and `k_bullet : ℕ`, proves both parts of the
  `Δ - Δ'` quadratic lower bound unconditionally under standard Lean axioms.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Corollary 5.10.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

open _root_.ModularForm.GhostSeries

/-! ### 2. Second-difference telescoping and `p`-scaling lower bound on `Δ² Δ'` -/

private lemma sum_Ico_max_eq {m b : ℕ} (hm : m ≤ b) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 1 b, max ((m : ℝ) - (j : ℝ)) 0 * g j =
      ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) * g j := by
  symm
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right hm)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := (Finset.mem_Ico.mp hj).2
    have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj_lt.le
    rw [Nat.cast_sub hj_lt.le, max_eq_left (by linarith)]
  · intro j hj hjm
    simp only [Finset.mem_Ico] at hj hjm
    have hmj : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : m ≤ j)
    rw [max_eq_right (by linarith), zero_mul]

private lemma even_secondDiff_sum {f : ℤ → ℝ} (heven1 : f (-1) = f 1) (m : ℕ) :
    f (m : ℤ) - f 0 =
      (m : ℝ) / 2 * (f 1 - 2 * f 0 + f (-1)) +
        ∑ j ∈ Finset.Ico 1 m,
          ((m - j : ℕ) : ℝ) * (f ((j : ℤ) + 1) - 2 * f (j : ℤ) + f ((j : ℤ) - 1)) := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hstep_sum : f ((r : ℤ) + 1) - f (r : ℤ) = (f 1 - 2 * f 0 + f (-1)) / 2 +
        ∑ j ∈ Finset.Ico 1 (r + 1), (f ((j : ℤ) + 1) - 2 * f (j : ℤ) + f ((j : ℤ) - 1)) := by
      clear ih
      induction r with
      | zero => simp; linarith
      | succ q ihq =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1)]
        push_cast at ihq ⊢; simp only [add_sub_cancel_right]; linarith
    rcases r with _ | q
    · simp; linarith
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1)]
      have hsub_split :
          ∑ j ∈ Finset.Ico 1 (q + 1),
            ((q + 1 + 1 - j : ℕ) : ℝ) * (f ((j : ℤ) + 1) - 2 * f (j : ℤ) + f ((j : ℤ) - 1)) =
          ∑ j ∈ Finset.Ico 1 (q + 1),
            ((q + 1 - j : ℕ) : ℝ) * (f ((j : ℤ) + 1) - 2 * f (j : ℤ) + f ((j : ℤ) - 1)) +
          ∑ j ∈ Finset.Ico 1 (q + 1), (f ((j : ℤ) + 1) - 2 * f (j : ℤ) + f ((j : ℤ) - 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < q + 1 := (Finset.mem_Ico.mp hj).2
        have hc : ((q + 1 + 1 - j : ℕ) : ℝ) = ((q + 1 - j : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : q + 1 + 1 - j = (q + 1 - j) + 1)
        rw [hc]; ring
      rw [hsub_split, show ((q + 1 + 1 - (q + 1) : ℕ) : ℝ) = 1 by simp, one_mul]
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1)] at hstep_sum
      push_cast at ih hstep_sum ⊢; linarith

private def deltaWeight (a b ℓ : ℕ) (α β : ℝ) (t : ℕ) : ℝ :=
  α * max ((a : ℝ) - (t : ℝ)) 0 + β * max ((b : ℝ) - (t : ℝ)) 0 - max ((ℓ : ℝ) - (t : ℝ)) 0

private lemma convex_comb_sub_eq_weight_sum {f : ℤ → ℝ} (heven1 : f (-1) = f 1)
    {a b ℓ : ℕ} (hab : a ≤ b) (hℓb : ℓ ≤ b) {α β : ℝ} (hαβ : α + β = 1) :
    α * f (a : ℤ) + β * f (b : ℤ) - f (ℓ : ℤ) =
      deltaWeight a b ℓ α β 0 / 2 * (f 1 - 2 * f 0 + f (-1)) +
        ∑ j ∈ Finset.Ico 1 b,
          deltaWeight a b ℓ α β j * (f ((j : ℤ) + 1) - 2 * f (j : ℤ) + f ((j : ℤ) - 1)) := by
  let g : ℕ → ℝ := fun j ↦ f ((j : ℤ) + 1) - 2 * f (j : ℤ) + f ((j : ℤ) - 1)
  have hfa := even_secondDiff_sum heven1 a; rw [← sum_Ico_max_eq hab g] at hfa
  have hfb := even_secondDiff_sum heven1 b; rw [← sum_Ico_max_eq le_rfl g] at hfb
  have hfℓ := even_secondDiff_sum heven1 ℓ; rw [← sum_Ico_max_eq hℓb g] at hfℓ
  have hcomb : α * f (a : ℤ) + β * f (b : ℤ) - f (ℓ : ℤ) =
      α * (f (a : ℤ) - f 0) + β * (f (b : ℤ) - f 0) - (f (ℓ : ℤ) - f 0) := by
    linear_combination hαβ * f 0
  have hw0 : deltaWeight a b ℓ α β 0 = α * (a : ℝ) + β * (b : ℝ) - (ℓ : ℝ) := by simp [deltaWeight]
  have hsum_eq : ∑ j ∈ Finset.Ico 1 b, deltaWeight a b ℓ α β j * g j =
      α * (∑ j ∈ Finset.Ico 1 b, max ((a : ℝ) - (j : ℝ)) 0 * g j) +
      β * (∑ j ∈ Finset.Ico 1 b, max ((b : ℝ) - (j : ℝ)) 0 * g j) -
      (∑ j ∈ Finset.Ico 1 b, max ((ℓ : ℝ) - (j : ℝ)) 0 * g j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [deltaWeight]; ring
  change _ = _ + ∑ j ∈ Finset.Ico 1 b, deltaWeight a b ℓ α β j * g j
  rw [hcomb, hfa, hfb, hfℓ, hw0, hsum_eq]; ring

/-! ### 3. Unimodal weight properties, closed-form base sum, and multiple-sum bounds -/

private lemma deltaWeight_ge_triangle {a b ℓ ℓ'' : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (hℓ'' : (ℓ'' : ℝ) ≤ α * (a : ℝ) + β * (b : ℝ)) (hℓ : ℓ ≤ ℓ'') (t : ℕ) :
    max ((ℓ'' : ℝ) - max (ℓ : ℝ) (t : ℝ)) 0 ≤ deltaWeight a b ℓ α β t := by
  dsimp [deltaWeight]
  have h1 : (ℓ'' : ℝ) - (t : ℝ) ≤
      α * max ((a : ℝ) - (t : ℝ)) 0 + β * max ((b : ℝ) - (t : ℝ)) 0 := by
    nlinarith [le_max_left ((a : ℝ) - (t : ℝ)) 0, le_max_left ((b : ℝ) - (t : ℝ)) 0]
  have h2 : 0 ≤ α * max ((a : ℝ) - (t : ℝ)) 0 + β * max ((b : ℝ) - (t : ℝ)) 0 :=
    add_nonneg (mul_nonneg hα (le_max_right _ _)) (mul_nonneg hβ (le_max_right _ _))
  have h3 := max_le h1 h2
  have hℓ_r : (ℓ : ℝ) ≤ (ℓ'' : ℝ) := by exact_mod_cast hℓ
  rcases le_total (t : ℝ) (ℓ : ℝ) with htl | hlt
  · rw [max_eq_left (by linarith : 0 ≤ (ℓ'' : ℝ) - (t : ℝ))] at h3
    rw [max_eq_left htl, max_eq_left (by linarith : 0 ≤ (ℓ : ℝ) - (t : ℝ)),
      max_eq_left (by linarith : 0 ≤ (ℓ'' : ℝ) - (ℓ : ℝ))]
    linarith
  · rw [max_eq_right hlt, max_eq_right (by linarith : (ℓ : ℝ) - (t : ℝ) ≤ 0), sub_zero]
    exact h3

private lemma deltaWeight_nonneg {a b ℓ ℓ'' : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (hℓ'' : (ℓ'' : ℝ) ≤ α * (a : ℝ) + β * (b : ℝ)) (hℓ : ℓ ≤ ℓ'') (t : ℕ) :
    0 ≤ deltaWeight a b ℓ α β t :=
  (le_max_right _ _).trans (deltaWeight_ge_triangle hα hβ hαβ hℓ'' hℓ t)

private lemma deltaWeight_mono_left {a b ℓ : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2ℓ : t₂ ≤ ℓ) :
    deltaWeight a b ℓ α β t₁ ≤ deltaWeight a b ℓ α β t₂ := by
  dsimp [deltaWeight]
  have h12_r : (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h12
  have h2ℓ_r : (t₂ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h2ℓ
  rw [max_eq_left (by linarith : 0 ≤ (ℓ : ℝ) - (t₁ : ℝ)),
    max_eq_left (by linarith : 0 ≤ (ℓ : ℝ) - (t₂ : ℝ))]
  have hstep : ∀ x : ℝ, max (x - (t₁ : ℝ)) 0 ≤ max (x - (t₂ : ℝ)) 0 + ((t₂ : ℝ) - (t₁ : ℝ)) :=
    fun x ↦ max_le (by linarith [le_max_left (x - (t₂ : ℝ)) 0])
      (by linarith [le_max_right (x - (t₂ : ℝ)) 0])
  nlinarith [hstep (a : ℝ), hstep (b : ℝ)]

private lemma deltaWeight_anti_right {a b ℓ : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {t₁ t₂ : ℕ} (hℓ1 : ℓ ≤ t₁) (h12 : t₁ ≤ t₂) :
    deltaWeight a b ℓ α β t₂ ≤ deltaWeight a b ℓ α β t₁ := by
  dsimp [deltaWeight]
  have hℓ1_r : (ℓ : ℝ) ≤ (t₁ : ℝ) := by exact_mod_cast hℓ1
  have h12_r : (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h12
  rw [max_eq_right (by linarith : (ℓ : ℝ) - (t₁ : ℝ) ≤ 0),
    max_eq_right (by linarith : (ℓ : ℝ) - (t₂ : ℝ) ≤ 0), sub_zero, sub_zero]
  nlinarith [max_le_max_right (0 : ℝ) (by linarith : (a : ℝ) - (t₂ : ℝ) ≤ (a : ℝ) - (t₁ : ℝ)),
    max_le_max_right (0 : ℝ) (by linarith : (b : ℝ) - (t₂ : ℝ) ≤ (b : ℝ) - (t₁ : ℝ))]

private lemma base_sum_closed_form {p u₀ u₁ : ℕ} (hu : u₀ + u₁ = p + 1) (m : ℕ) :
    (m : ℝ) / 2 * (u₀ : ℝ) +
      ∑ j ∈ Finset.Ico 1 m,
        ((m - j : ℕ) : ℝ) * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) =
      ((p : ℝ) - 3) / 4 * (m : ℝ) ^ 2 + (m : ℝ) +
        ((u₀ : ℝ) - ((p : ℝ) + 1) / 2) / 2 * ((m % 2 : ℕ) : ℝ) := by
  have hu_r : (u₀ : ℝ) + (u₁ : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hu
  induction m with
  | zero => simp
  | succ r ih =>
    rcases r with _ | q
    · simp; linarith
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1)]
      have hsplit :
          ∑ j ∈ Finset.Ico 1 (q + 1),
            ((q + 1 + 1 - j : ℕ) : ℝ) * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) =
          ∑ j ∈ Finset.Ico 1 (q + 1),
            ((q + 1 - j : ℕ) : ℝ) * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) +
          ∑ j ∈ Finset.Ico 1 (q + 1), (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < q + 1 := (Finset.mem_Ico.mp hj).2
        have hc : ((q + 1 + 1 - j : ℕ) : ℝ) = ((q + 1 - j : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : q + 1 + 1 - j = (q + 1 - j) + 1)
        rw [hc]; ring
      have hlin_sum : ∀ n : ℕ,
          ∑ j ∈ Finset.Ico 1 (n + 1), (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) =
            ((p : ℝ) - 3) / 2 * (n : ℝ) +
              (((p : ℝ) + 1) / 2 - (u₀ : ℝ)) * ((n % 2 : ℕ) : ℝ) := by
        intro n; induction n with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ihk]
          by_cases hk : k % 2 = 0
          · rw [ite_eq_right (by omega), hk, show (k + 1) % 2 = 1 by omega]; push_cast; linarith
          · rw [ite_eq_left (by omega), show k % 2 = 1 by omega, show (k + 1) % 2 = 0 by omega]
            push_cast; linarith
      rw [hsplit, hlin_sum q, show ((q + 1 + 1 - (q + 1) : ℕ) : ℝ) = 1 by simp, one_mul]
      by_cases hq : (q + 1) % 2 = 0
      · rw [ite_eq_left hq, show q % 2 = 1 by omega, show (q + 1 + 1) % 2 = 1 by omega]
        rw [hq] at ih; push_cast at ih ⊢; linarith
      · rw [ite_eq_right hq, show q % 2 = 0 by omega, show (q + 1 + 1) % 2 = 0 by omega]
        rw [show (q + 1) % 2 = 1 by omega] at ih; push_cast at ih ⊢; linarith

private lemma sum_Ico_triangle (m : ℕ) :
    ∑ j ∈ Finset.Ico 1 m, ((m - j : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ r ih =>
    rcases r with _ | q
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1)]
      have hsplit : ∑ j ∈ Finset.Ico 1 (q + 1), ((q + 1 + 1 - j : ℕ) : ℝ) =
          (∑ j ∈ Finset.Ico 1 (q + 1), ((q + 1 - j : ℕ) : ℝ)) + (q : ℝ) := by
        have hc : ∑ j ∈ Finset.Ico 1 (q + 1), ((q + 1 + 1 - j : ℕ) : ℝ) =
            ∑ j ∈ Finset.Ico 1 (q + 1), (((q + 1 - j : ℕ) : ℝ) + 1) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have := (Finset.mem_Ico.mp hj).2
            exact_mod_cast (by omega : q + 1 + 1 - j = (q + 1 - j) + 1)
        rw [hc, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]; simp
      rw [hsplit, ih, show ((q + 1 + 1 - (q + 1) : ℕ) : ℝ) = 1 by simp]; push_cast; ring

private lemma sum_Ico_deltaWeight_eq {a b ℓ : ℕ} (hab : a ≤ b) (hℓb : ℓ ≤ b) {α β : ℝ} :
    ∑ j ∈ Finset.Ico 1 b, deltaWeight a b ℓ α β j =
      (α * (a : ℝ) ^ 2 + β * (b : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2 -
        (α * (a : ℝ) + β * (b : ℝ) - (ℓ : ℝ)) / 2 := by
  have hext : ∀ m ≤ b,
      ∑ j ∈ Finset.Ico 1 b, max ((m : ℝ) - (j : ℝ)) 0 = (m : ℝ) * ((m : ℝ) - 1) / 2 := fun m hm ↦ by
    have h := sum_Ico_max_eq hm (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h; rw [h, sum_Ico_triangle]
  simp only [deltaWeight, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hext a hab, hext b le_rfl, hext ℓ hℓb]; ring

private lemma base_deltaWeight_closed_form {p u₀ u₁ a b ℓ : ℕ} (hu : u₀ + u₁ = p + 1)
    (hab : a ≤ b) (hℓb : ℓ ≤ b) {α β : ℝ} :
    deltaWeight a b ℓ α β 0 / 2 * (u₀ : ℝ) +
      ∑ j ∈ Finset.Ico 1 b,
        deltaWeight a b ℓ α β j * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) =
      ((p : ℝ) - 3) / 4 * (α * (a : ℝ) ^ 2 + β * (b : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) +
        (α * (a : ℝ) + β * (b : ℝ) - (ℓ : ℝ)) +
        ((u₀ : ℝ) - ((p : ℝ) + 1) / 2) / 2 *
          (α * ((a % 2 : ℕ) : ℝ) + β * ((b % 2 : ℕ) : ℝ) - ((ℓ % 2 : ℕ) : ℝ)) := by
  let g : ℕ → ℝ := fun j ↦ (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2)
  have hsum : ∑ j ∈ Finset.Ico 1 b, deltaWeight a b ℓ α β j * g j =
      α * (∑ j ∈ Finset.Ico 1 a, ((a - j : ℕ) : ℝ) * g j) +
      β * (∑ j ∈ Finset.Ico 1 b, ((b - j : ℕ) : ℝ) * g j) -
      (∑ j ∈ Finset.Ico 1 ℓ, ((ℓ - j : ℕ) : ℝ) * g j) := by
    rw [← sum_Ico_max_eq hab g, ← sum_Ico_max_eq le_rfl g, ← sum_Ico_max_eq hℓb g,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [deltaWeight]; ring
  have hw0 : deltaWeight a b ℓ α β 0 = α * (a : ℝ) + β * (b : ℝ) - (ℓ : ℝ) := by simp [deltaWeight]
  change deltaWeight a b ℓ α β 0 / 2 * (u₀ : ℝ) +
      ∑ j ∈ Finset.Ico 1 b, deltaWeight a b ℓ α β j * g j = _
  rw [hsum, hw0]
  linear_combination α * base_sum_closed_form hu a + β * base_sum_closed_form hu b -
    base_sum_closed_form hu ℓ

private lemma sum_factorization_eq_sum_multiples {p b K : ℕ} [Fact p.Prime] (hbK : b ≤ p ^ K)
    (W : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 1 b, W j * ((j.factorization p : ℕ) : ℝ) =
      ∑ e ∈ Finset.Ico 1 K, ∑ i ∈ Finset.Icc 1 ((b - 1) / p ^ e), W (i * p ^ e) := by
  have hp_prime : p.Prime := Fact.out
  have hfac : ∀ j ∈ Finset.Ico 1 b,
      ((j.factorization p : ℕ) : ℝ) = ∑ e ∈ Finset.Ico 1 K, if p ^ e ∣ j then (1 : ℝ) else 0 := by
    intro j hj
    have hj_pos : 0 < j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < p ^ K := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbK
    have hv_lt : j.factorization p < K := by
      by_contra hge
      have hle : p ^ K ≤ j := Nat.le_of_dvd hj_pos
        ((Nat.pow_dvd_pow p (by omega : K ≤ j.factorization p)).trans (Nat.ordProj_dvd j p))
      omega
    have hfilt :
        (Finset.Ico 1 K).filter (fun e ↦ p ^ e ∣ j) = Finset.Icc 1 (j.factorization p) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      rw [hp_prime.pow_dvd_iff_le_factorization hj_pos.ne']; omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
  calc
    ∑ j ∈ Finset.Ico 1 b, W j * ((j.factorization p : ℕ) : ℝ)
      = ∑ j ∈ Finset.Ico 1 b, ∑ e ∈ Finset.Ico 1 K, if p ^ e ∣ j then W j else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hfac j hj, Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    _ = ∑ e ∈ Finset.Ico 1 K, ∑ j ∈ (Finset.Ico 1 b).filter (fun j ↦ p ^ e ∣ j), W j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_filter]
    _ = ∑ e ∈ Finset.Ico 1 K, ∑ i ∈ Finset.Icc 1 ((b - 1) / p ^ e), W (i * p ^ e) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hq_pos : 0 < p ^ e := pow_pos hp_prime.pos e
          refine (Finset.sum_bij (fun i _ ↦ i * p ^ e) ?_
            (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hq_pos h) ?_ (fun _ _ ↦ rfl)).symm
          · intro i hi
            simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_filter, Finset.mem_Ico]
            have hle : i * p ^ e ≤ b - 1 :=
              (Nat.mul_le_mul_right (p ^ e) hi.2).trans (Nat.div_mul_le_self (b - 1) (p ^ e))
            have hb_pos : 1 ≤ b := by by_contra hb0; simp [show b = 0 by omega] at hi; omega
            exact ⟨⟨Nat.mul_pos (by omega) hq_pos, by omega⟩, dvd_mul_left (p ^ e) i⟩
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_Ico] at hj
            rcases hj.2 with ⟨i, rfl⟩
            refine ⟨i, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < p ^ e * i), ?_⟩,
              mul_comm i (p ^ e)⟩
            rw [Nat.le_div_iff_mul_le hq_pos, mul_comm]; omega

private lemma sum_disjoint_blocks_le {I : Finset ℕ} {f : ℕ → Finset ℕ} {S : Finset ℕ} {W : ℕ → ℝ}
    (hW : ∀ j, 0 ≤ W j) (hsub : ∀ i ∈ I, f i ⊆ S) (hdisj : (I : Set ℕ).PairwiseDisjoint f) :
    ∑ i ∈ I, ∑ j ∈ f i, W j ≤ ∑ j ∈ S, W j := by
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub) (fun j _ _ ↦ hW j)

private lemma sum_anti_blocks_le {W : ℕ → ℝ} {lo hi q m R : ℕ} (hW : ∀ j, 0 ≤ W j)
    (hanti : ∀ t₁ t₂, m ≤ t₁ → t₁ ≤ t₂ → W t₂ ≤ W t₁) (hlo : 1 ≤ lo) (hq : 1 ≤ q)
    (hm : m ≤ (lo - 1) * q + 1) (hR : hi * q ≤ R) :
    (q : ℝ) * ∑ i ∈ Finset.Icc lo hi, W (i * q) ≤ ∑ j ∈ Finset.Icc ((lo - 1) * q + 1) R, W j := by
  let blk : ℕ → Finset ℕ := fun i ↦ Finset.Icc ((i - 1) * q + 1) (i * q)
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ Finset.Icc lo hi, (q : ℝ) * W (i * q)
      ≤ ∑ i ∈ Finset.Icc lo hi, ∑ j ∈ blk i, W j := by
        refine Finset.sum_le_sum fun i hi' ↦ ?_
        have hhi := Finset.mem_Icc.mp hi'
        have hcard : (blk i).card = q := by
          dsimp [blk]; rw [Nat.card_Icc]
          have : (i - 1) * q + q = i * q := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
        calc
          (q : ℝ) * W (i * q) = ∑ _j ∈ blk i, W (i * q) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ j ∈ blk i, W j := by
            refine Finset.sum_le_sum fun j hj ↦ hanti j (i * q) ?_ (Finset.mem_Icc.mp hj).2
            have : (lo - 1) * q ≤ (i - 1) * q := Nat.mul_le_mul_right q (by omega)
            have := (Finset.mem_Icc.mp hj).1; omega
    _ ≤ ∑ j ∈ Finset.Icc ((lo - 1) * q + 1) R, W j := by
        refine sum_disjoint_blocks_le hW ?_ ?_
        · intro i hi' j hj
          have hhi := Finset.mem_Icc.mp hi'
          have h1 : (lo - 1) * q ≤ (i - 1) * q := Nat.mul_le_mul_right q (by omega)
          have h2 : i * q ≤ hi * q := Nat.mul_le_mul_right q hhi.2
          simp only [blk, Finset.mem_Icc] at hj ⊢; omega
        · intro i₁ _ i₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]; intro j hj1 hj2
          simp only [blk, Finset.mem_Icc] at hj1 hj2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : i₁ * q ≤ (i₂ - 1) * q := Nat.mul_le_mul_right q (by omega); omega
          · have : i₂ * q ≤ (i₁ - 1) * q := Nat.mul_le_mul_right q (by omega); omega

private lemma sum_multiples_tail_bound {W : ℕ → ℝ} {b ℓ'' q : ℕ} (hW : ∀ j, 0 ≤ W j)
    (hanti : ∀ t₁ t₂, ℓ'' ≤ t₁ → t₁ ≤ t₂ → W t₂ ≤ W t₁) (hℓ''_pos : 1 ≤ ℓ'') (hq : ℓ'' ≤ q) :
    ((q - (ℓ'' - 1) : ℕ) : ℝ) * ∑ i ∈ Finset.Icc 1 ((b - 1) / q), W (i * q) ≤
      ∑ j ∈ Finset.Ico ℓ'' b, W j := by
  have hq_pos : 0 < q := by omega
  by_cases hdiv0 : (b - 1) / q = 0
  · rw [hdiv0, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ hW _
  · have hdiv_pos : 1 ≤ (b - 1) / q := Nat.one_le_iff_ne_zero.mpr hdiv0
    have hb_ge : q ≤ b - 1 := by
      have h1 : 1 * q ≤ ((b - 1) / q) * q := Nat.mul_le_mul_right q hdiv_pos
      rw [one_mul] at h1; exact h1.trans (Nat.div_mul_le_self (b - 1) q)
    have h1_mem : 1 ∈ Finset.Icc 1 ((b - 1) / q) := Finset.mem_Icc.mpr ⟨le_rfl, hdiv_pos⟩
    have herase : (Finset.Icc 1 ((b - 1) / q)).erase 1 = Finset.Icc 2 ((b - 1) / q) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hfirst : ((q - (ℓ'' - 1) : ℕ) : ℝ) * W (1 * q) ≤ ∑ j ∈ Finset.Icc ℓ'' q, W j := by
      have hcard : (Finset.Icc ℓ'' q).card = q - (ℓ'' - 1) := by rw [Nat.card_Icc]; omega
      calc
        ((q - (ℓ'' - 1) : ℕ) : ℝ) * W (1 * q) = ∑ _j ∈ Finset.Icc ℓ'' q, W q := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j hj ↦
          hanti j q (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have hrest : ((q - (ℓ'' - 1) : ℕ) : ℝ) * ∑ i ∈ Finset.Icc 2 ((b - 1) / q), W (i * q) ≤
        ∑ j ∈ Finset.Icc (q + 1) (b - 1), W j := by
      have hle_q : ((q - (ℓ'' - 1) : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q (ℓ'' - 1)
      have hb := sum_anti_blocks_le (lo := 2) (hi := (b - 1) / q) (q := q) (m := ℓ'')
        (R := b - 1) hW hanti (by omega) hq_pos (by simp; omega) (Nat.div_mul_le_self (b - 1) q)
      simp only [Nat.reduceSub, one_mul] at hb
      exact (mul_le_mul_of_nonneg_right hle_q (Finset.sum_nonneg fun _ _ ↦ hW _)).trans hb
    have hsplit : Finset.Ico ℓ'' b = Finset.Icc ℓ'' q ∪ Finset.Icc (q + 1) (b - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc ℓ'' q) (Finset.Icc (q + 1) (b - 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← Finset.add_sum_erase _ _ h1_mem, herase, mul_add, hsplit, Finset.sum_union hdisj]
    linarith

private lemma sum_multiples_gt_ell_bound {W : ℕ → ℝ} {b ℓ q : ℕ} (hW : ∀ j, 0 ≤ W j)
    (hmono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ ℓ → W t₁ ≤ W t₂)
    (hanti : ∀ t₁ t₂, ℓ ≤ t₁ → t₁ ≤ t₂ → W t₂ ≤ W t₁) (hq : ℓ < q) :
    (q : ℝ) * ∑ i ∈ Finset.Icc 1 ((b - 1) / q), W (i * q) ≤
      (∑ j ∈ Finset.Ico 1 b, W j) + (ℓ : ℝ) * (W ℓ - W 0) := by
  have hq_pos : 0 < q := by omega
  by_cases hdiv0 : (b - 1) / q = 0
  · rw [hdiv0, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
    linarith [Finset.sum_nonneg (s := Finset.Ico 1 b) fun j _ ↦ hW j,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) (sub_nonneg.mpr (hmono 0 ℓ (Nat.zero_le _) le_rfl))]
  · have hdiv_pos : 1 ≤ (b - 1) / q := Nat.one_le_iff_ne_zero.mpr hdiv0
    have hb_ge : q ≤ b - 1 := by
      have h1 : 1 * q ≤ ((b - 1) / q) * q := Nat.mul_le_mul_right q hdiv_pos
      rw [one_mul] at h1; exact h1.trans (Nat.div_mul_le_self (b - 1) q)
    have h1_mem : 1 ∈ Finset.Icc 1 ((b - 1) / q) := Finset.mem_Icc.mpr ⟨le_rfl, hdiv_pos⟩
    have herase : (Finset.Icc 1 ((b - 1) / q)).erase 1 = Finset.Icc 2 ((b - 1) / q) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hblk1 : (q : ℝ) * W (1 * q) ≤ (∑ j ∈ Finset.Icc 1 q, W j) + (ℓ : ℝ) * (W ℓ - W 0) := by
      rw [one_mul]
      have hsplit : Finset.Icc 1 q = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) q := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 ℓ) (Finset.Icc (ℓ + 1) q) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hleft : (ℓ : ℝ) * W q ≤ (∑ j ∈ Finset.Icc 1 ℓ, W j) + (ℓ : ℝ) * (W ℓ - W 0) := by
        have hsum_ge : (ℓ : ℝ) * W 0 ≤ ∑ j ∈ Finset.Icc 1 ℓ, W j := by
          calc
            (ℓ : ℝ) * W 0 = ∑ _j ∈ Finset.Icc 1 ℓ, W 0 := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
            _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hmono 0 j (Nat.zero_le _) (Finset.mem_Icc.mp hj).2
        have := mul_le_mul_of_nonneg_left (hanti ℓ q le_rfl hq.le) (Nat.cast_nonneg (α := ℝ) ℓ)
        linarith
      have hright : ((q - ℓ : ℕ) : ℝ) * W q ≤ ∑ j ∈ Finset.Icc (ℓ + 1) q, W j := by
        calc
          ((q - ℓ : ℕ) : ℝ) * W q = ∑ _j ∈ Finset.Icc (ℓ + 1) q, W q := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega
          _ ≤ _ := Finset.sum_le_sum fun j hj ↦
            hanti j q (by have := (Finset.mem_Icc.mp hj).1; omega) (Finset.mem_Icc.mp hj).2
      have hcast : (ℓ : ℝ) + ((q - ℓ : ℕ) : ℝ) = (q : ℝ) := by
        exact_mod_cast (by omega : ℓ + (q - ℓ) = q)
      have hmul : (q : ℝ) * W q = (ℓ : ℝ) * W q + ((q - ℓ : ℕ) : ℝ) * W q := by
        rw [← add_mul, hcast]
      linarith
    have hrest : (q : ℝ) * ∑ i ∈ Finset.Icc 2 ((b - 1) / q), W (i * q) ≤
        ∑ j ∈ Finset.Icc (q + 1) (b - 1), W j := by
      have hb := sum_anti_blocks_le (lo := 2) (hi := (b - 1) / q) (q := q) (m := ℓ)
        (R := b - 1) hW hanti (by omega) hq_pos (by simp; omega) (Nat.div_mul_le_self (b - 1) q)
      simpa only [Nat.reduceSub, one_mul] using hb
    have hsplit : Finset.Ico 1 b = Finset.Icc 1 q ∪ Finset.Icc (q + 1) (b - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) (b - 1)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← Finset.add_sum_erase _ _ h1_mem, herase, mul_add, hsplit, Finset.sum_union hdisj]
    linarith

private lemma sum_multiples_le_ell_bound {W : ℕ → ℝ} {b ℓ q : ℕ} (hW : ∀ j, 0 ≤ W j)
    (hmono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ ℓ → W t₁ ≤ W t₂)
    (hanti : ∀ t₁ t₂, ℓ ≤ t₁ → t₁ ≤ t₂ → W t₂ ≤ W t₁) (hq2 : 2 ≤ q) (hqℓ : q ≤ ℓ) (hℓb : ℓ < b) :
    (q : ℝ) * ∑ i ∈ Finset.Icc 1 ((b - 1) / q), W (i * q) ≤
      (∑ j ∈ Finset.Ico 1 b, W j) + W 0 + (q : ℝ) * (W ℓ - W 0) := by
  have hq_pos : 0 < q := by omega
  set i₀ : ℕ := ℓ / q
  have hi₀_pos : 1 ≤ i₀ := Nat.div_pos hqℓ hq_pos
  have hi₀_mul_le : i₀ * q ≤ ℓ := Nat.div_mul_le_self ℓ q
  have hℓ_lt_next : ℓ < (i₀ + 1) * q := by
    have := Nat.lt_div_mul_add (a := ℓ) hq_pos
    have : (i₀ + 1) * q = i₀ * q + q := by ring
    dsimp only [i₀] at *; omega
  set M : ℕ := (b - 1) / q
  have hi₀_le_M : i₀ ≤ M := Nat.div_le_div_right (by omega : ℓ ≤ b - 1)
  let I0 : Finset ℕ := Finset.Icc 1 (q - 1)
  let I1 : Finset ℕ := Finset.Icc q (i₀ * q - 1)
  let I2 : Finset ℕ := Finset.Icc (i₀ * q) (min (b - 1) ((i₀ + 1) * q))
  let I3 : Finset ℕ := Finset.Icc ((i₀ + 1) * q + 1) (b - 1)
  have hI0_le : ((q - 1 : ℕ) : ℝ) * W 0 ≤ ∑ j ∈ I0, W j := by
    calc
      ((q - 1 : ℕ) : ℝ) * W 0 = ∑ _j ∈ I0, W 0 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦
        hmono 0 j (Nat.zero_le _) (by have := (Finset.mem_Icc.mp hj).2; omega)
  have hI1_ge : (q : ℝ) * ∑ i ∈ Finset.Icc 1 (i₀ - 1), W (i * q) ≤ ∑ j ∈ I1, W j := by
    rw [Finset.mul_sum]
    let blk1 : ℕ → Finset ℕ := fun i ↦ Finset.Icc (i * q) (i * q + q - 1)
    calc
      ∑ i ∈ Finset.Icc 1 (i₀ - 1), (q : ℝ) * W (i * q)
        ≤ ∑ i ∈ Finset.Icc 1 (i₀ - 1), ∑ j ∈ blk1 i, W j :=
          Finset.sum_le_sum fun i hi ↦ by
            have hhi := Finset.mem_Icc.mp hi
            have hcard : (blk1 i).card = q := by dsimp [blk1]; rw [Nat.card_Icc]; omega
            calc
              (q : ℝ) * W (i * q) = ∑ _j ∈ blk1 i, W (i * q) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
              _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hmono (i * q) j (Finset.mem_Icc.mp hj).1 (by
                have := (Finset.mem_Icc.mp hj).2
                have : (i + 1) * q ≤ i₀ * q := Nat.mul_le_mul_right q (by omega)
                have : i * q + q ≤ i₀ * q := by linarith
                omega)
      _ ≤ ∑ j ∈ I1, W j :=
          sum_disjoint_blocks_le hW
            (fun i hi j hj ↦ by
              have hhi := Finset.mem_Icc.mp hi; simp only [blk1, Finset.mem_Icc, I1] at hj ⊢
              have : q ≤ i * q := Nat.le_mul_of_pos_left q (by omega)
              have : (i + 1) * q ≤ i₀ * q := Nat.mul_le_mul_right q (by omega)
              have : i * q + q ≤ i₀ * q := by linarith
              omega)
            (fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
              simp only [blk1, Finset.mem_Icc] at hj1 hj2
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : i₁ * q + q ≤ i₂ * q := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q (by omega)
                omega
              · have : i₂ * q + q ≤ i₁ * q := by
                  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q (by omega)
                omega)
  have hI3_ge : (q : ℝ) * ∑ i ∈ Finset.Icc (i₀ + 2) M, W (i * q) ≤ ∑ j ∈ I3, W j := by
    have hsub : i₀ + 2 - 1 = i₀ + 1 := by omega
    have hb := sum_anti_blocks_le (lo := i₀ + 2) (hi := M) (q := q) (m := ℓ) (R := b - 1)
      hW hanti (by omega) hq_pos (by rw [hsub]; omega) (Nat.div_mul_le_self (b - 1) q)
    rwa [hsub] at hb
  have hpart_sum : (∑ j ∈ I0, W j) + (∑ j ∈ I1, W j) + (∑ j ∈ I2, W j) + (∑ j ∈ I3, W j) ≤
      ∑ j ∈ Finset.Ico 1 b, W j := by
    have hdisj01 : Disjoint I0 I1 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [I0, I1, Finset.mem_Icc] at h1 h2; omega
    have hdisj01_2 : Disjoint (I0 ∪ I1) I2 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [I0, I1, I2, Finset.mem_union, Finset.mem_Icc] at h1 h2
      have : q ≤ i₀ * q := Nat.le_mul_of_pos_left q hi₀_pos
      rcases h1 with h1 | h1 <;> omega
    have hdisj012_3 : Disjoint ((I0 ∪ I1) ∪ I2) I3 := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [I0, I1, I2, I3, Finset.mem_union, Finset.mem_Icc] at h1 h2
      have : q ≤ (i₀ + 1) * q := Nat.le_mul_of_pos_left q (by omega)
      rcases h1 with (h1 | h1) | h1 <;> omega
    have hsub : ((I0 ∪ I1) ∪ I2) ∪ I3 ⊆ Finset.Ico 1 b := fun j hj ↦ by
      simp only [I0, I1, I2, I3, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
      have : q ≤ i₀ * q := Nat.le_mul_of_pos_left q hi₀_pos
      rcases hj with ((h | h) | h) | h <;> omega
    rw [← Finset.sum_union hdisj01, ← Finset.sum_union hdisj01_2, ← Finset.sum_union hdisj012_3]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ hW j)
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [hq1_cast] at hI0_le
  by_cases hM_case : i₀ + 1 ≤ M
  · have hnext_le : (i₀ + 1) * q ≤ b - 1 :=
      (Nat.mul_le_mul_right q hM_case).trans (Nat.div_mul_le_self (b - 1) q)
    have hI2_eq : I2 = Finset.Icc (i₀ * q) ℓ ∪ Finset.Icc (ℓ + 1) ((i₀ + 1) * q) := by
      ext j; simp only [I2, Finset.mem_Icc, Finset.mem_union]; omega
    have hI2_disj : Disjoint (Finset.Icc (i₀ * q) ℓ) (Finset.Icc (ℓ + 1) ((i₀ + 1) * q)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hI2_ge : (q : ℝ) * (W (i₀ * q) + W ((i₀ + 1) * q)) ≤ (∑ j ∈ I2, W j) + (q : ℝ) * W ℓ := by
      set m_min : ℝ := min (W (i₀ * q)) (W ((i₀ + 1) * q))
      have hsum_m : (q : ℝ) * m_min ≤ ∑ j ∈ I2, W j := by
        rw [hI2_eq, Finset.sum_union hI2_disj]
        have hL : ((ℓ - i₀ * q + 1 : ℕ) : ℝ) * m_min ≤ ∑ j ∈ Finset.Icc (i₀ * q) ℓ, W j := by
          calc
            ((ℓ - i₀ * q + 1 : ℕ) : ℝ) * m_min = ∑ _j ∈ Finset.Icc (i₀ * q) ℓ, m_min := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega
            _ ≤ _ := Finset.sum_le_sum fun j hj ↦ (min_le_left _ _).trans
              (hmono (i₀ * q) j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
        have hR : (((i₀ + 1) * q - ℓ : ℕ) : ℝ) * m_min ≤
            ∑ j ∈ Finset.Icc (ℓ + 1) ((i₀ + 1) * q), W j := by
          calc
            (((i₀ + 1) * q - ℓ : ℕ) : ℝ) * m_min =
                ∑ _j ∈ Finset.Icc (ℓ + 1) ((i₀ + 1) * q), m_min := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega
            _ ≤ _ := Finset.sum_le_sum fun j hj ↦ (min_le_right _ _).trans
              (hanti j ((i₀ + 1) * q) (by have := (Finset.mem_Icc.mp hj).1; omega)
                (Finset.mem_Icc.mp hj).2)
        have hlen : (q : ℝ) ≤ ((ℓ - i₀ * q + 1 : ℕ) : ℝ) + (((i₀ + 1) * q - ℓ : ℕ) : ℝ) := by
          have : (i₀ + 1) * q = i₀ * q + q := by ring
          exact_mod_cast (by omega : q ≤ (ℓ - i₀ * q + 1) + ((i₀ + 1) * q - ℓ))
        nlinarith [le_min (hW (i₀ * q)) (hW ((i₀ + 1) * q))]
      have hmax_le : max (W (i₀ * q)) (W ((i₀ + 1) * q)) ≤ W ℓ :=
        max_le (hmono (i₀ * q) ℓ hi₀_mul_le le_rfl) (hanti ℓ ((i₀ + 1) * q) le_rfl hℓ_lt_next.le)
      have hsum_mm : W (i₀ * q) + W ((i₀ + 1) * q) = m_min + max (W (i₀ * q)) (W ((i₀ + 1) * q)) :=
        (min_add_max _ _).symm
      rw [hsum_mm]; nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hIcc_split : Finset.Icc 1 M =
        (Finset.Icc 1 (i₀ - 1) ∪ {i₀, i₀ + 1}) ∪ Finset.Icc (i₀ + 2) M := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hd1 : Disjoint (Finset.Icc 1 (i₀ - 1)) ({i₀, i₀ + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc 1 (i₀ - 1) ∪ ({i₀, i₀ + 1} : Finset ℕ))
        (Finset.Icc (i₀ + 2) M) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      omega
    rw [hIcc_split, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_pair (by omega : i₀ ≠ i₀ + 1)]
    linarith
  · have hM_eq : M = i₀ := by omega
    have hIcc_split : Finset.Icc 1 M = Finset.Icc 1 (i₀ - 1) ∪ {i₀} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Icc 1 (i₀ - 1)) ({i₀} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
    rw [hIcc_split, Finset.sum_union hd1, Finset.sum_singleton]
    have hWi0 : W (i₀ * q) ≤ W ℓ := hmono (i₀ * q) ℓ hi₀_mul_le le_rfl
    have hI2_nn : 0 ≤ ∑ j ∈ I2, W j := Finset.sum_nonneg fun _ _ ↦ hW _
    have hI3_nn : 0 ≤ ∑ j ∈ I3, W j := Finset.sum_nonneg fun _ _ ↦ hW _
    nlinarith [Nat.cast_nonneg (α := ℝ) q]

/-! ### 4. Analytic inequalities and assembly of `ghostDelta_sub_deltaPrime_bounds` -/

private lemma log_seven_gt_three_halves : (3 : ℝ) / 2 < Real.log 7 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : Real.exp 3 < 49 := by
    rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [(Real.exp_pos 1).le, sq_nonneg (Real.exp 1)]
  have h2 : (3 : ℝ) < Real.log (7 ^ 2 : ℝ) := by
    rw [← Real.log_exp 3]; exact Real.log_lt_log (Real.exp_pos 3) (by norm_num; exact h1)
  rw [Real.log_pow] at h2; norm_num at h2; linarith

private lemma geom_inv_pow_sum_le {p : ℕ} (hp : 7 ≤ p) (K : ℕ) :
    ∑ e ∈ Finset.Ico 1 K, ((p : ℝ) ^ e)⁻¹ ≤ 1 / ((p : ℝ) - 1) := by
  have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  suffices hmul : ((p : ℝ) - 1) * ∑ e ∈ Finset.Ico 1 K, ((p : ℝ) ^ e)⁻¹ ≤ 1 by
    rwa [le_div_iff₀' (by linarith)]
  have htel : ∀ n : ℕ, 1 ≤ n →
      ((p : ℝ) - 1) * ∑ e ∈ Finset.Ico 1 n, ((p : ℝ) ^ e)⁻¹ = 1 - ((p : ℝ) ^ (n - 1))⁻¹ := by
    intro n hn; induction n with
    | zero => omega
    | succ k ihk =>
      rcases k with _ | q
      · simp
      · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1), mul_add, ihk (by omega),
          Nat.add_sub_cancel, show q + 1 + 1 - 1 = q + 1 by omega, pow_succ]
        field_simp [hp_pos.ne', pow_ne_zero q hp_pos.ne']; ring
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [htel K hK]; linarith [inv_nonneg.mpr (pow_nonneg hp_pos.le (K - 1))]

private lemma tail_inv_sum_le {p ℓ'' K : ℕ} (hp : 7 ≤ p) (hℓ''1 : 1 ≤ ℓ'') (hℓ''3 : ℓ'' ≤ 3) :
    2 * ∑ e ∈ Finset.Ico 1 K, (((p ^ e - (ℓ'' - 1) : ℕ) : ℝ))⁻¹ ≤ 1 := by
  have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rcases le_or_gt K 1 with hK1 | hK1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]; norm_num
  · have h1_mem : 1 ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨le_rfl, hK1⟩
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have ht1 : (((p ^ 1 - (ℓ'' - 1) : ℕ) : ℝ))⁻¹ ≤ 1 / 5 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by exact_mod_cast (by rw [pow_one]; omega : 5 ≤ p ^ 1 - (ℓ'' - 1)))
    have hrest : ∑ e ∈ (Finset.Ico 1 K).erase 1, (((p ^ e - (ℓ'' - 1) : ℕ) : ℝ))⁻¹ ≤ 1 / 21 := by
      have hterm : ∀ e ∈ (Finset.Ico 1 K).erase 1,
          (((p ^ e - (ℓ'' - 1) : ℕ) : ℝ))⁻¹ ≤ 2 * ((p : ℝ) ^ e)⁻¹ := by
        intro e he
        have he2 : 2 ≤ e := by
          have := Finset.mem_erase.mp he; have := (Finset.mem_Ico.mp this.2).1; omega
        have hpe_ge : 4 ≤ p ^ e := by
          have := (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) he2); omega
        have hhalf : (p : ℝ) ^ e / 2 ≤ ((p ^ e - (ℓ'' - 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : ℓ'' - 1 ≤ p ^ e), Nat.cast_pow]
          have : ((ℓ'' - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : ℓ'' - 1 ≤ 2)
          have : (4 : ℝ) ≤ (p : ℝ) ^ e := by exact_mod_cast hpe_ge
          linarith
        rw [inv_eq_one_div]
        exact (one_div_le_one_div_of_le (by positivity) hhalf).trans (by ring_nf; exact le_rfl)
      have hshift : ∑ e ∈ (Finset.Ico 1 K).erase 1, ((p : ℝ) ^ e)⁻¹ ≤
          (p : ℝ)⁻¹ * ∑ e ∈ Finset.Ico 1 K, ((p : ℝ) ^ e)⁻¹ := by
        rw [Finset.mul_sum, show (Finset.Ico 1 K).erase 1 = Finset.Ico 2 K by
          ext e; simp only [Finset.mem_erase, Finset.mem_Ico]; omega]
        have hbij : ∑ e ∈ Finset.Ico 2 K, ((p : ℝ) ^ e)⁻¹ =
            ∑ e ∈ Finset.Ico 1 (K - 1), (p : ℝ)⁻¹ * ((p : ℝ) ^ e)⁻¹ := by
          refine Finset.sum_bij (fun e _ ↦ e - 1)
            (fun e he ↦ by simp only [Finset.mem_Ico] at he ⊢; omega)
            (fun _ h₁ _ h₂ h ↦ by simp only [Finset.mem_Ico] at h₁ h₂; omega)
            (fun e he ↦ by
              simp only [Finset.mem_Ico] at he
              exact ⟨e + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun e he ↦ by
              have : e = (e - 1) + 1 := by have := (Finset.mem_Ico.mp he).1; omega
              conv_lhs => rw [this, pow_succ', mul_inv])
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.sub_le K 1))
          (fun _ _ _ ↦ by positivity)
      calc
        ∑ e ∈ (Finset.Ico 1 K).erase 1, (((p ^ e - (ℓ'' - 1) : ℕ) : ℝ))⁻¹
          ≤ 2 * ∑ e ∈ (Finset.Ico 1 K).erase 1, ((p : ℝ) ^ e)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ 2 * ((p : ℝ)⁻¹ * ∑ e ∈ Finset.Ico 1 K, ((p : ℝ) ^ e)⁻¹) := by linarith
        _ ≤ 2 * ((p : ℝ)⁻¹ * (1 / ((p : ℝ) - 1))) := by
            have := mul_le_mul_of_nonneg_left (geom_inv_pow_sum_le hp K)
              (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
            linarith
        _ ≤ 1 / 21 := by
            rw [show 2 * ((p : ℝ)⁻¹ * (1 / ((p : ℝ) - 1))) = 2 / ((p : ℝ) * ((p : ℝ) - 1)) by
                field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith],
              div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by norm_num)]
            nlinarith
    linarith

private lemma weight_diff_log_coeff_le {p ℓ K : ℕ} (hp : 7 ≤ p) (hℓ1 : 1 ≤ ℓ) :
    ∑ e ∈ Finset.Ico 1 K, (if p ^ e ≤ ℓ then (1 : ℝ) else (ℓ : ℝ) / (p : ℝ) ^ e) ≤
      Real.log (ℓ : ℝ) / Real.log (p : ℝ) + 1 / ((p : ℝ) - 1) := by
  have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  set L : ℕ := Nat.log p ℓ
  have hpL_le : p ^ L ≤ ℓ := Nat.pow_log_le_self p (by omega)
  have hℓ_lt : ℓ < p ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) ℓ
  have hiff : ∀ e : ℕ, p ^ e ≤ ℓ ↔ e ≤ L := fun e ↦
    ⟨fun h ↦ Nat.le_log_of_pow_le (by omega) h,
     fun h ↦ (Nat.pow_le_pow_right (by omega) h).trans hpL_le⟩
  have hsplit : ∑ e ∈ Finset.Ico 1 K, (if p ^ e ≤ ℓ then (1 : ℝ) else (ℓ : ℝ) / (p : ℝ) ^ e) =
      (∑ _e ∈ (Finset.Ico 1 K).filter (fun e ↦ e ≤ L), (1 : ℝ)) +
      (∑ e ∈ (Finset.Ico 1 K).filter (fun e ↦ ¬ e ≤ L), (ℓ : ℝ) / (p : ℝ) ^ e) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Ico 1 K) (p := fun e ↦ e ≤ L)]
    congr 1
    · exact Finset.sum_congr rfl fun e he ↦ ite_eq_left ((hiff e).mpr (Finset.mem_filter.mp he).2)
    · exact Finset.sum_congr rfl fun e he ↦
        ite_eq_right (fun h ↦ (Finset.mem_filter.mp he).2 ((hiff e).mp h))
  have hleft_le : ∑ _e ∈ (Finset.Ico 1 K).filter (fun e ↦ e ≤ L), (1 : ℝ) ≤ (L : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard := Finset.card_le_card (show (Finset.Ico 1 K).filter (fun e ↦ e ≤ L) ⊆ Finset.Icc 1 L
      from fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at he ⊢; omega)
    rw [Nat.card_Icc] at hcard
    exact_mod_cast (by omega : ((Finset.Ico 1 K).filter (fun e ↦ e ≤ L)).card ≤ L)
  have hright_le : ∑ e ∈ (Finset.Ico 1 K).filter (fun e ↦ ¬ e ≤ L), (ℓ : ℝ) / (p : ℝ) ^ e ≤
      ((ℓ : ℝ) / (p : ℝ) ^ L) * (1 / ((p : ℝ) - 1)) := by
    have hbij : ∑ e ∈ (Finset.Ico 1 K).filter (fun e ↦ ¬ e ≤ L), (ℓ : ℝ) / (p : ℝ) ^ e =
        ((ℓ : ℝ) / (p : ℝ) ^ L) * ∑ d ∈ Finset.Ico 1 (K - L), ((p : ℝ) ^ d)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun e _ ↦ e - L)
        (fun e he ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at he ⊢; omega)
        (fun _ h₁ _ h₂ h ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at h₁ h₂; omega)
        (fun d hd ↦ by
          simp only [Finset.mem_Ico] at hd
          exact ⟨d + L, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩,
            by omega⟩)
        (fun e he ↦ by
          have : e = L + (e - L) := by have := (Finset.mem_filter.mp he).2; omega
          conv_lhs => rw [this, pow_add]
          field_simp [pow_ne_zero L hp_pos.ne', pow_ne_zero (e - L) hp_pos.ne'])
    rw [hbij]
    exact mul_le_mul_of_nonneg_left (geom_inv_pow_sum_le hp (K - L)) (by positivity)
  set x : ℝ := (ℓ : ℝ) / (p : ℝ) ^ L
  have hx1 : 1 ≤ x := by
    dsimp [x]; rw [le_div_iff₀ (pow_pos hp_pos L), one_mul]; exact_mod_cast hpL_le
  have hxp : x ≤ (p : ℝ) := by
    dsimp [x]; rw [div_le_iff₀ (pow_pos hp_pos L), ← pow_succ']; exact_mod_cast hℓ_lt.le
  have hconc : (x - 1) / ((p : ℝ) - 1) ≤ Real.log x / Real.log (p : ℝ) := by
    set t : ℝ := (x - 1) / ((p : ℝ) - 1)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hcomb : (1 - t) • (1 : ℝ) + t • (p : ℝ) = x := by
      simp only [smul_eq_mul]; dsimp [t]; field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    have hcv := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by simp)
      (show (p : ℝ) ∈ Set.Ioi 0 by simp [hp_pos]) (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul, Real.log_one, mul_zero, zero_add] at hcv
    rwa [le_div_iff₀ hlogp]
  have hlog_eq : Real.log (ℓ : ℝ) / Real.log (p : ℝ) = (L : ℝ) + Real.log x / Real.log (p : ℝ) := by
    have hx_eq : (ℓ : ℝ) = (p : ℝ) ^ L * x := by dsimp [x]; field_simp [pow_ne_zero L hp_pos.ne']
    rw [hx_eq, Real.log_mul (pow_ne_zero L hp_pos.ne') (by linarith), Real.log_pow, add_div]
    congr 1; field_simp [hlogp.ne']
  rw [hsplit, hlog_eq]
  have : x * (1 / ((p : ℝ) - 1)) = (x - 1) / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) := by ring
  linarith

private lemma gamma_upper_small {p ℓ'' : ℕ} (hp : 7 ≤ p) (hℓ''1 : 1 ≤ ℓ'') (hℓ''6 : ℓ'' ≤ 6) :
    ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) ≤ 2 := by
  have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlt : ((p : ℝ) + 1) * (ℓ'' : ℝ) < (p : ℝ) ^ 2 := by
    have : (ℓ'' : ℝ) ≤ 6 := by exact_mod_cast hℓ''6
    nlinarith
  have hlog_lt : Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) < 2 := by
    rw [div_lt_iff₀ hlogp]
    have h1 := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  have hfl : ⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ < 3 := by
    rw [Int.floor_lt]; norm_num; linarith
  exact_mod_cast (by omega : ⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ ≤ 2)

private lemma gamma_upper_large {p ℓ'' : ℕ} (hp : 7 ≤ p) (hℓ''7 : 7 ≤ ℓ'') :
    ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) ≤
      7 / 3 + 16 / 147 * (ℓ'' : ℝ) := by
  have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hℓ''_r : (7 : ℝ) ≤ (ℓ'' : ℝ) := by exact_mod_cast hℓ''7
  have hlogp : (3 : ℝ) / 2 < Real.log (p : ℝ) :=
    log_seven_gt_three_halves.trans_le (Real.log_le_log (by norm_num) hp_r)
  have hfl_le : ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) ≤
      Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1 := Int.floor_le _
  by_cases hlt : ((p : ℝ) + 1) * (ℓ'' : ℝ) < (p : ℝ) ^ 2
  · have hlog_lt : Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      have h1 := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    linarith
  · push Not at hlt
    set u : ℝ := ((p : ℝ) + 1) * (ℓ'' : ℝ) / (p : ℝ) ^ 2
    have hu1 : 1 ≤ u := by dsimp [u]; rw [one_le_div (by positivity)]; exact hlt
    have hlog_split : Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) =
        2 + Real.log u / Real.log (p : ℝ) := by
      have hprod : ((p : ℝ) + 1) * (ℓ'' : ℝ) = (p : ℝ) ^ 2 * u := by
        dsimp [u]; field_simp [show (p : ℝ) ≠ 0 by linarith]
      rw [hprod, Real.log_mul (pow_ne_zero 2 (by linarith)) (by linarith), Real.log_pow, add_div]
      norm_num; field_simp [show Real.log (p : ℝ) ≠ 0 by linarith]
    have hdiv_le : Real.log u / Real.log (p : ℝ) ≤ (2 / 3) * (u - 1) := by
      have h1 := div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (by linarith : 0 < u))
        (by linarith : (0 : ℝ) ≤ Real.log (p : ℝ))
      have h2 := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ u - 1) (by norm_num) hlogp.le
      linarith
    have hu_le : u ≤ 8 / 49 * (ℓ'' : ℝ) := by
      dsimp [u]; rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ ((p : ℝ) - 7) * (8 * (p : ℝ) + 7) * (ℓ'' : ℝ) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    linarith

private lemma base_sub_penalty_large_cases {p ℓ ℓ'' : ℕ} (hp : 7 ≤ p) (hℓ_lt : ℓ < ℓ'')
    (hℓ''4 : 4 ≤ ℓ'') {Qcvx Wdiff BsubV : ℝ} (hWdiff_nn : 0 ≤ Wdiff)
    (hQcvx_ge : Wdiff * (((ℓ'' : ℝ) - (ℓ : ℝ)) + Wdiff) / 2 ≤ Qcvx)
    (hbase_red :
      let D0 : ℝ := (ℓ'' : ℝ) - (ℓ : ℝ)
      let Q0 : ℝ := ((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2
      let M_val : ℝ :=
        if ℓ = 0 then 0 else 2 * (Real.log (ℓ : ℝ) / Real.log (p : ℝ)) + 2 / ((p : ℝ) - 1)
      Q0 + (2 / 3) * Q0 + (5 / 6) * D0 - 1 / 2 + (5 / 3) * Qcvx - M_val * Wdiff ≤ BsubV) :
    ((ℓ'' - ℓ : ℕ) : ℝ) *
        ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) +
      (((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2) ≤ BsubV := by
  dsimp only at hbase_red
  have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set D0 : ℝ := (ℓ'' : ℝ) - (ℓ : ℝ)
  set Q0 : ℝ := ((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2
  set M_val : ℝ :=
    if ℓ = 0 then 0 else 2 * (Real.log (ℓ : ℝ) / Real.log (p : ℝ)) + 2 / ((p : ℝ) - 1)
  have hD0_ge1 : (1 : ℝ) ≤ D0 := by
    dsimp [D0]; exact_mod_cast (by omega : (1 : ℤ) ≤ (ℓ'' : ℤ) - (ℓ : ℤ))
  have hdiv2 : 2 / ((p : ℝ) - 1) ≤ 1 / 3 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 6)
      (by linarith : (6 : ℝ) ≤ (p : ℝ) - 1)
    linarith
  have hsq : ∀ M_ub : ℝ, M_val ≤ M_ub →
      -((3 : ℝ) / 10) * (max (M_ub - (5 / 6) * D0) 0) ^ 2 ≤
        (5 / 3) * Qcvx - M_val * Wdiff := by
    intro M_ub hM
    have hM' := mul_le_mul_of_nonneg_right hM hWdiff_nn
    have h1 : (5 / 6) * Wdiff * (D0 + Wdiff) - M_ub * Wdiff ≤
        (5 / 3) * Qcvx - M_val * Wdiff := by linarith
    set R : ℝ := max (M_ub - (5 / 6) * D0) 0
    have hR : (M_ub - (5 / 6) * D0) * Wdiff ≤ R * Wdiff :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hWdiff_nn
    have hcomp : 0 ≤ (5 / 6) * (Wdiff - (3 / 5) * R) ^ 2 := by positivity
    linarith
  have hD0_cast : ((ℓ'' - ℓ : ℕ) : ℝ) = D0 := Nat.cast_sub hℓ_lt.le
  rw [hD0_cast]
  have hQ0_fac : (2 / 3) * Q0 = (1 / 3) * D0 * ((ℓ'' : ℝ) + (ℓ : ℝ)) := by dsimp [Q0, D0]; ring
  have hM_bound_le3 : 1 ≤ ℓ → ℓ ≤ 3 → M_val ≤ 5 / 3 := by
    intro h1 h3; dsimp only [M_val]; rw [ite_eq_right (by omega : ℓ ≠ 0)]
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hpow : ((ℓ : ℝ)) ^ 3 ≤ (p : ℝ) ^ 2 := by
      have hℓ3_r : (ℓ : ℝ) ≤ 3 := by exact_mod_cast h3
      have h1' : (ℓ : ℝ) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by positivity) hℓ3_r 3
      have h2' : (7 : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hp_r 2
      linarith
    have hlog : Real.log (ℓ : ℝ) / Real.log (p : ℝ) ≤ 2 / 3 := by
      rw [div_le_iff₀ hlogp]
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hl; norm_num at hl; linarith
    linarith
  have hM_bound_le6 : 1 ≤ ℓ → ℓ ≤ 6 → M_val ≤ 7 / 3 := by
    intro h1 h6; dsimp only [M_val]; rw [ite_eq_right (by omega : ℓ ≠ 0)]
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hℓ6_r : (ℓ : ℝ) ≤ 6 := by exact_mod_cast h6
    have hlog : Real.log (ℓ : ℝ) / Real.log (p : ℝ) ≤ 1 := by
      rw [div_le_one hlogp]; exact Real.log_le_log (by positivity) (by linarith)
    linarith
  have hM_bound_ge7 : 7 ≤ ℓ → M_val ≤ 8 / 3 * Real.sqrt ((ℓ : ℝ) / 7) - 1 / 3 := by
    intro h7; dsimp only [M_val]; rw [ite_eq_right (by omega : ℓ ≠ 0)]
    have hℓ_r : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h7
    have hlog7 : (3 : ℝ) / 2 < Real.log 7 := log_seven_gt_three_halves
    have hlog_div : Real.log (ℓ : ℝ) / Real.log (p : ℝ) ≤ Real.log (ℓ : ℝ) / Real.log 7 :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith)
        (Real.log_le_log (by norm_num) hp_r)
    set s : ℝ := Real.sqrt ((ℓ : ℝ) / 7)
    have hs1 : 1 ≤ s := by dsimp [s]; rw [Real.one_le_sqrt]; linarith
    have hs_sq : 7 * s ^ 2 = (ℓ : ℝ) := by dsimp [s]; rw [Real.sq_sqrt (by positivity)]; ring
    have hlog_s : Real.log (ℓ : ℝ) / Real.log 7 ≤ 1 + 4 / 3 * (s - 1) := by
      have hsp : Real.log (ℓ : ℝ) = Real.log 7 + 2 * Real.log s := by
        rw [← hs_sq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      rw [hsp, add_div, div_self (by linarith)]
      have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have h1 : 2 * Real.log s / Real.log 7 ≤ 2 * (s - 1) / Real.log 7 :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : 2 * (s - 1) / Real.log 7 ≤ 2 * (s - 1) / (3 / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog7.le
      linarith
    linarith
  have hR7_sq : (max ((7 : ℝ) / 3 - 5 / 6 * D0) 0) ^ 2 ≤ (3 / 2) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by norm_num)) 2
  by_cases hℓ''6 : ℓ'' ≤ 6
  · have hgam_mul : D0 *
        ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) ≤
        2 * D0 := by
      have := mul_le_mul_of_nonneg_left (gamma_upper_small hp (by omega) hℓ''6)
        (by linarith : 0 ≤ D0)
      linarith
    have hℓ''_r : (4 : ℝ) ≤ (ℓ'' : ℝ) := by exact_mod_cast hℓ''4
    by_cases hℓ0 : ℓ = 0
    · have hsq0 := hsq 0 (by simp [M_val, hℓ0])
      rw [max_eq_right (by linarith)] at hsq0
      have hD_eq : D0 = (ℓ'' : ℝ) := by dsimp [D0]; rw [hℓ0]; simp
      have hℓ_eq : (ℓ : ℝ) = 0 := by simp [hℓ0]
      have hprod : D0 * 4 ≤ D0 * (ℓ'' : ℝ) :=
        mul_le_mul_of_nonneg_left hℓ''_r (by linarith)
      rw [hℓ_eq, add_zero] at hQ0_fac; linarith
    · by_cases hℓ3 : ℓ ≤ 3
      · have hsq3 := hsq (5 / 3) (hM_bound_le3 (by omega) hℓ3)
        by_cases hD1 : D0 = 1
        · rw [hD1, show max ((5 : ℝ) / 3 - 5 / 6 * 1) 0 = 5 / 6 by norm_num] at hsq3
          have hℓ_ge3 : (3 : ℝ) ≤ (ℓ : ℝ) := by dsimp [D0] at hD1; linarith
          rw [hD1] at hQ0_fac hbase_red hgam_mul ⊢; linarith
        · have hD2 : (2 : ℝ) ≤ D0 := by
            have : 2 ≤ ℓ'' - ℓ := by
              by_contra hlt; have : ℓ'' - ℓ = 1 := by omega
              exact hD1 (by rw [← hD0_cast, this]; norm_num)
            rw [← hD0_cast]; exact_mod_cast this
          rw [max_eq_right (by linarith)] at hsq3
          have hℓ1_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
          have hprod : D0 * 5 ≤ D0 * ((ℓ'' : ℝ) + (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
      · have hsq6 := hsq (7 / 3) (hM_bound_le6 (by omega) (by omega))
        have hℓ4_r : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 4 ≤ ℓ)
        have hℓ''5_r : (5 : ℝ) ≤ (ℓ'' : ℝ) := by exact_mod_cast (by omega : 5 ≤ ℓ'')
        have hprod : D0 * 9 ≤ D0 * ((ℓ'' : ℝ) + (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
  · have hℓ''7 : 7 ≤ ℓ'' := by omega
    have hℓ''_r : (7 : ℝ) ≤ (ℓ'' : ℝ) := by exact_mod_cast hℓ''7
    have hgam_mul : D0 *
        ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) ≤
        D0 * (7 / 3 + 16 / 147 * (ℓ'' : ℝ)) :=
      mul_le_mul_of_nonneg_left (gamma_upper_large hp hℓ''7) (by linarith)
    have hdiff_id : (1 / 3) * D0 * ((ℓ'' : ℝ) + (ℓ : ℝ)) + (5 / 6) * D0 -
        D0 * (7 / 3 + 16 / 147 * (ℓ'' : ℝ)) =
        D0 * (11 / 49 * (ℓ'' : ℝ) + 1 / 3 * (ℓ : ℝ) - 3 / 2) := by ring
    by_cases hℓ0 : ℓ = 0
    · have hsq0 := hsq 0 (by simp [M_val, hℓ0])
      rw [max_eq_right (by linarith)] at hsq0
      have hD_eq : D0 = (ℓ'' : ℝ) := by dsimp [D0]; rw [hℓ0]; simp
      have hℓ_eq : (ℓ : ℝ) = 0 := by simp [hℓ0]
      have hmain : D0 * (1 / 14) ≤ D0 * (11 / 49 * (ℓ'' : ℝ) + 1 / 3 * (ℓ : ℝ) - 3 / 2) :=
        mul_le_mul_of_nonneg_left (by rw [hℓ_eq]; linarith) (by linarith)
      linarith
    · by_cases hℓ6 : ℓ ≤ 6
      · have hsq6 := hsq (7 / 3) (hM_bound_le6 (by omega) hℓ6)
        have hℓ1_r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
        by_cases hD3 : 3 ≤ ℓ'' - ℓ
        · have hD3_r : (3 : ℝ) ≤ D0 := by rw [← hD0_cast]; exact_mod_cast hD3
          rw [max_eq_right (by linarith)] at hsq6
          have hmain : D0 * (2 / 5) ≤ D0 * (11 / 49 * (ℓ'' : ℝ) + 1 / 3 * (ℓ : ℝ) - 3 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        · have hℓ5_r : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 5 ≤ ℓ)
          have hmain : D0 * (3 / 2) ≤ D0 * (11 / 49 * (ℓ'' : ℝ) + 1 / 3 * (ℓ : ℝ) - 3 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
      · have hℓ7 : 7 ≤ ℓ := by omega
        have hℓ_r : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ7
        set s : ℝ := Real.sqrt ((ℓ : ℝ) / 7)
        have hs1 : 1 ≤ s := by dsimp [s]; rw [Real.one_le_sqrt]; linarith
        have hs_sq : s ^ 2 = (ℓ : ℝ) / 7 := Real.sq_sqrt (by positivity)
        have hsq7 := hsq (8 / 3 * s - 1 / 3) (hM_bound_ge7 hℓ7)
        have hR_sq :
            (max (8 / 3 * s - 1 / 3 - 5 / 6 * D0) 0) ^ 2 ≤ (8 / 3 * s - 7 / 6) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by linarith)) 2
        have hlin_s : (8 / 3 * s - 7 / 6) ^ 2 ≤ 64 / 63 * (ℓ : ℝ) - 175 / 36 := by
          have : (8 / 3 * s - 7 / 6) ^ 2 = 64 / 9 * s ^ 2 - 56 / 9 * s + 49 / 36 := by ring
          rw [this, hs_sq]; linarith
        have hD1_mul : 1 * (11 / 49 * (ℓ'' : ℝ) + 1 / 3 * (ℓ : ℝ) - 3 / 2) ≤
            D0 * (11 / 49 * (ℓ'' : ℝ) + 1 / 3 * (ℓ : ℝ) - 3 / 2) :=
          mul_le_mul_of_nonneg_right hD0_ge1 (by linarith)
        have hℓ''_ge : (ℓ : ℝ) + 1 ≤ (ℓ'' : ℝ) := by dsimp [D0] at hD0_ge1; linarith
        linarith

private lemma base_sub_penalty_large {p u₀ u₁ a b ℓ ℓ'' : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (hu0_l : 3 ≤ u₀) (hu0_u : u₀ ≤ p - 2) (hu_sum : u₀ + u₁ = p + 1) (hab : a ≤ b)
    (hℓ_lt : ℓ < ℓ'') (hℓ''4 : 4 ≤ ℓ'') (hℓ''_le : ℓ'' ≤ b) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (hconv : (ℓ'' : ℝ) ≤ α * (a : ℝ) + β * (b : ℝ)) :
    let W := deltaWeight a b ℓ α β
    let B := W 0 / 2 * (u₀ : ℝ) +
      ∑ j ∈ Finset.Ico 1 b, W j * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2)
    let V := 2 * ∑ j ∈ Finset.Ico 1 b, W j * ((j.factorization p : ℕ) : ℝ)
    ((ℓ'' - ℓ : ℕ) : ℝ) *
        ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) +
      (((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2) ≤ B - V := by
  intro W B V
  have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_prime : p.Prime := Fact.out
  have hW_nn : ∀ t, 0 ≤ W t := deltaWeight_nonneg hα hβ hαβ hconv hℓ_lt.le
  have hW_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ ℓ → W t₁ ≤ W t₂ :=
    fun _ _ h1 h2 ↦ deltaWeight_mono_left hα hβ hαβ h1 h2
  have hW_anti : ∀ t₁ t₂, ℓ ≤ t₁ → t₁ ≤ t₂ → W t₂ ≤ W t₁ :=
    fun _ _ h1 h2 ↦ deltaWeight_anti_right hα hβ h1 h2
  obtain ⟨K, hbK⟩ : ∃ K : ℕ, b ≤ p ^ K := ⟨b, (Nat.lt_pow_self hp_prime.one_lt).le⟩
  have hV_eq :
      V = 2 * ∑ e ∈ Finset.Ico 1 K, ∑ i ∈ Finset.Icc 1 ((b - 1) / p ^ e), W (i * p ^ e) := by
    dsimp only [V]; rw [sum_factorization_eq_sum_multiples hbK W]
  set t2 : ℝ := α * (a : ℝ) + β * (b : ℝ)
  set D : ℝ := t2 - (ℓ : ℝ)
  set D0 : ℝ := (ℓ'' : ℝ) - (ℓ : ℝ)
  set Q0 : ℝ := ((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2
  set Qt : ℝ := (t2 ^ 2 - (ℓ : ℝ) ^ 2) / 2
  set Qcvx : ℝ := α * β * ((b : ℝ) - (a : ℝ)) ^ 2 / 2
  set Q : ℝ := Qt + Qcvx
  set Wdiff : ℝ := W ℓ - W 0
  have hD_ge_D0 : D0 ≤ D := by dsimp [D, D0, t2]; linarith
  have hD0_ge1 : (1 : ℝ) ≤ D0 := by
    dsimp [D0]; exact_mod_cast (by omega : (1 : ℤ) ≤ (ℓ'' : ℤ) - (ℓ : ℤ))
  have hQ_eq : (α * (a : ℝ) ^ 2 + β * (b : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2 = Q := by
    dsimp [Q, Qt, Qcvx, t2]
    have : α * (a : ℝ) ^ 2 + β * (b : ℝ) ^ 2 - (α * (a : ℝ) + β * (b : ℝ)) ^ 2 =
        α * β * ((b : ℝ) - (a : ℝ)) ^ 2 := by
      linear_combination -((a : ℝ) ^ 2 * α + (b : ℝ) ^ 2 * β) * hαβ
    linarith
  have hW0_eq : W 0 = D := by dsimp [W, deltaWeight, D, t2]; simp
  have hWdiff_eq : Wdiff = α * max ((ℓ : ℝ) - (a : ℝ)) 0 := by
    dsimp [Wdiff, W, deltaWeight]
    have hℓb_r : (ℓ : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : ℓ ≤ b)
    simp only [Nat.cast_zero, sub_zero, max_eq_left (Nat.cast_nonneg (α := ℝ) a),
      max_eq_left (Nat.cast_nonneg (α := ℝ) b), max_eq_left (Nat.cast_nonneg (α := ℝ) ℓ),
      max_eq_left (by linarith : 0 ≤ (b : ℝ) - (ℓ : ℝ)), sub_self, max_self, sub_zero]
    rcases le_total (a : ℝ) (ℓ : ℝ) with haℓ | hℓa
    · rw [max_eq_right (by linarith : (a : ℝ) - (ℓ : ℝ) ≤ 0),
        max_eq_left (by linarith : 0 ≤ (ℓ : ℝ) - (a : ℝ))]
      linear_combination -(ℓ : ℝ) * hαβ
    · rw [max_eq_left (by linarith : 0 ≤ (a : ℝ) - (ℓ : ℝ)),
        max_eq_right (by linarith : (ℓ : ℝ) - (a : ℝ) ≤ 0)]
      linear_combination -(ℓ : ℝ) * hαβ
  have hWdiff_nn : 0 ≤ Wdiff := by rw [hWdiff_eq]; exact mul_nonneg hα (le_max_right _ _)
  have hQcvx_ge : Wdiff * (D0 + Wdiff) / 2 ≤ Qcvx := by
    rcases le_total (ℓ : ℝ) (a : ℝ) with hℓa | haℓ
    · have h0 : Wdiff = 0 := by rw [hWdiff_eq, max_eq_right (by linarith), mul_zero]
      rw [h0, zero_mul, zero_div]; dsimp [Qcvx]; positivity
    · have hwd : Wdiff = α * ((ℓ : ℝ) - (a : ℝ)) := by
        rw [hWdiff_eq, max_eq_left (by linarith)]
      have hℓb_r : (ℓ : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : ℓ ≤ b)
      have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      have hba1 : Wdiff ≤ α * ((b : ℝ) - (a : ℝ)) := by
        rw [hwd]; exact mul_le_mul_of_nonneg_left (by linarith) hα
      have hba2 : D0 + Wdiff ≤ β * ((b : ℝ) - (a : ℝ)) := by
        have h1 : β * ((b : ℝ) - (a : ℝ)) = t2 - (a : ℝ) := by
          dsimp [t2]; linear_combination -(a : ℝ) * hαβ
        have h2 : Wdiff ≤ (ℓ : ℝ) - (a : ℝ) := by
          rw [hwd]; exact mul_le_of_le_one_left (by linarith) (by linarith)
        dsimp [D0] at *; linarith
      have hmul : Wdiff * (D0 + Wdiff) ≤
          (α * ((b : ℝ) - (a : ℝ))) * (β * ((b : ℝ) - (a : ℝ))) :=
        mul_le_mul hba1 hba2 (by linarith) (mul_nonneg hα (by linarith))
      dsimp [Qcvx]; linarith
  have hB_lb : ((p : ℝ) - 3) / 2 * Q + D - ((p : ℝ) - 5) / 4 ≤ B := by
    dsimp only [B]
    rw [base_deltaWeight_closed_form hu_sum hab (by omega : ℓ ≤ b), ← hQ_eq]
    have hpar : -(((p : ℝ) - 5) / 4) ≤
        ((u₀ : ℝ) - ((p : ℝ) + 1) / 2) / 2 *
          (α * ((a % 2 : ℕ) : ℝ) + β * ((b % 2 : ℕ) : ℝ) - ((ℓ % 2 : ℕ) : ℝ)) := by
      have hd_abs : |(u₀ : ℝ) - ((p : ℝ) + 1) / 2| ≤ ((p : ℝ) - 5) / 2 := by
        rw [abs_le]
        have hu0_lr : (3 : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu0_l
        have hu0_ur : (u₀ : ℝ) ≤ (p : ℝ) - 2 := by
          have : (u₀ : ℝ) ≤ ((p - 2 : ℕ) : ℝ) := by exact_mod_cast hu0_u
          rw [Nat.cast_sub (by omega)] at this; norm_num at this; exact this
        constructor <;> linarith
      have hm_abs :
          |α * ((a % 2 : ℕ) : ℝ) + β * ((b % 2 : ℕ) : ℝ) - ((ℓ % 2 : ℕ) : ℝ)| ≤ 1 := by
        have ha0 : 0 ≤ α * ((a % 2 : ℕ) : ℝ) := mul_nonneg hα (Nat.cast_nonneg _)
        have ha1 : α * ((a % 2 : ℕ) : ℝ) ≤ α :=
          mul_le_of_le_one_right hα (by exact_mod_cast (by omega : a % 2 ≤ 1))
        have hb0 : 0 ≤ β * ((b % 2 : ℕ) : ℝ) := mul_nonneg hβ (Nat.cast_nonneg _)
        have hb1 : β * ((b % 2 : ℕ) : ℝ) ≤ β :=
          mul_le_of_le_one_right hβ (by exact_mod_cast (by omega : b % 2 ≤ 1))
        have hℓ0 : (0 : ℝ) ≤ ((ℓ % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hℓ1 : ((ℓ % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : ℓ % 2 ≤ 1)
        rw [abs_le]; constructor <;> linarith
      have hprod := mul_le_mul hd_abs hm_abs (abs_nonneg _) (by linarith)
      rw [← abs_mul] at hprod; linarith [(abs_le.mp hprod).1]
    dsimp [D, t2]; linarith
  set M_val : ℝ :=
    if ℓ = 0 then 0 else 2 * (Real.log (ℓ : ℝ) / Real.log (p : ℝ)) + 2 / ((p : ℝ) - 1)
  have h2div_eq : 2 / ((p : ℝ) - 1) = 2 * (1 / ((p : ℝ) - 1)) := by ring
  have hV_ub : V ≤ 2 / ((p : ℝ) - 1) * (Q - D / 2) + 2 / ((p : ℝ) - 1) * D + M_val * Wdiff := by
    rw [hV_eq]
    have hsumW : ∑ j ∈ Finset.Ico 1 b, W j = Q - D / 2 := by
      dsimp only [W, D, t2]; rw [sum_Ico_deltaWeight_eq hab (by omega : ℓ ≤ b), hQ_eq]
    have hpe_bound : ∀ e ∈ Finset.Ico 1 K,
        ∑ i ∈ Finset.Icc 1 ((b - 1) / p ^ e), W (i * p ^ e) ≤
          ((p : ℝ) ^ e)⁻¹ * (Q - D / 2) +
          (if p ^ e ≤ ℓ then ((p : ℝ) ^ e)⁻¹ * D else 0) +
          (if p ^ e ≤ ℓ then (1 : ℝ) else (ℓ : ℝ) / (p : ℝ) ^ e) * Wdiff := by
      intro e he
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc 2 ≤ p := by omega
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (Finset.mem_Ico.mp he).1
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := by positivity
      by_cases hle : p ^ e ≤ ℓ
      · have hb := sum_multiples_le_ell_bound (b := b) (ℓ := ℓ) (q := p ^ e) hW_nn
          hW_mono hW_anti hpe_ge2 hle (by omega)
        rw [Nat.cast_pow, hsumW] at hb
        have hhb : (p : ℝ) ^ e * ∑ i ∈ Finset.Icc 1 ((b - 1) / p ^ e), W (i * p ^ e) ≤
            (Q - D / 2) + D + (p : ℝ) ^ e * Wdiff := by dsimp [Wdiff]; linarith [hW0_eq]
        rw [ite_eq_left hle, ite_eq_left hle, one_mul, ← mul_le_mul_iff_right₀ hpe_pos]
        have : (p : ℝ) ^ e * (((p : ℝ) ^ e)⁻¹ * (Q - D / 2) + ((p : ℝ) ^ e)⁻¹ * D + Wdiff) =
            (Q - D / 2) + D + (p : ℝ) ^ e * Wdiff := by field_simp [hpe_pos.ne']
        linarith
      · have hb := sum_multiples_gt_ell_bound (b := b) (ℓ := ℓ) (q := p ^ e) hW_nn
          hW_mono hW_anti (by omega)
        rw [Nat.cast_pow, hsumW] at hb
        rw [ite_eq_right hle, ite_eq_right hle, add_zero, ← mul_le_mul_iff_right₀ hpe_pos]
        have : (p : ℝ) ^ e * (((p : ℝ) ^ e)⁻¹ * (Q - D / 2) + (ℓ : ℝ) / (p : ℝ) ^ e * Wdiff) =
            (Q - D / 2) + (ℓ : ℝ) * Wdiff := by field_simp [hpe_pos.ne']
        dsimp [Wdiff] at *; linarith
    have hsum_all := Finset.sum_le_sum hpe_bound
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul] at hsum_all
    have hQ_sub_nn : 0 ≤ Q - D / 2 := by
      rw [← hsumW]; exact Finset.sum_nonneg fun _ _ ↦ hW_nn _
    have h1_le : (∑ e ∈ Finset.Ico 1 K, ((p : ℝ) ^ e)⁻¹) * (Q - D / 2) ≤
        1 / ((p : ℝ) - 1) * (Q - D / 2) :=
      mul_le_mul_of_nonneg_right (geom_inv_pow_sum_le hp K) hQ_sub_nn
    have h2_le : (∑ e ∈ Finset.Ico 1 K, if p ^ e ≤ ℓ then ((p : ℝ) ^ e)⁻¹ * D else 0) ≤
        1 / ((p : ℝ) - 1) * D := by
      calc
        _ ≤ ∑ e ∈ Finset.Ico 1 K, ((p : ℝ) ^ e)⁻¹ * D :=
            Finset.sum_le_sum fun e _ ↦ by
              split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (by linarith)]
        _ = (∑ e ∈ Finset.Ico 1 K, ((p : ℝ) ^ e)⁻¹) * D := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 / ((p : ℝ) - 1) * D :=
            mul_le_mul_of_nonneg_right (geom_inv_pow_sum_le hp K) (by linarith)
    have h3_le : 2 * ((∑ e ∈ Finset.Ico 1 K,
        if p ^ e ≤ ℓ then (1 : ℝ) else (ℓ : ℝ) / (p : ℝ) ^ e) * Wdiff) ≤ M_val * Wdiff := by
      dsimp only [M_val]
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0; rw [show Wdiff = 0 by rw [hWdiff_eq]; simp]; simp
      · rw [ite_eq_right hℓ0]
        have hwl := mul_le_mul_of_nonneg_right
          (weight_diff_log_coeff_le hp (by omega : 1 ≤ ℓ) (K := K)) hWdiff_nn
        have halg : 2 * ((Real.log (ℓ : ℝ) / Real.log (p : ℝ) + 1 / ((p : ℝ) - 1)) * Wdiff) =
            (2 * (Real.log (ℓ : ℝ) / Real.log (p : ℝ)) + 2 / ((p : ℝ) - 1)) * Wdiff := by ring
        linarith
    have halg_v : 2 * (1 / ((p : ℝ) - 1) * (Q - D / 2)) + 2 * (1 / ((p : ℝ) - 1) * D) =
        2 / ((p : ℝ) - 1) * (Q - D / 2) + 2 / ((p : ℝ) - 1) * D := by ring
    linarith
  have hdiv1 : 1 / ((p : ℝ) - 1) ≤ 1 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hdiv2 : 2 / ((p : ℝ) - 1) ≤ 1 / 3 := by linarith
  have hQt_ge_Q0 : Q0 ≤ Qt := by
    dsimp [Q0, Qt]
    have h1 : (0 : ℝ) ≤ (t2 - (ℓ'' : ℝ)) * (t2 + (ℓ'' : ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hQ0_ge : (7 : ℝ) / 2 ≤ Q0 := by
    dsimp [Q0]
    have h1 : (4 : ℝ) ≤ (ℓ'' : ℝ) := by exact_mod_cast hℓ''4
    have h2 : (ℓ : ℝ) ≤ (ℓ'' : ℝ) - 1 := by dsimp [D0] at hD0_ge1; linarith
    have h3 : ((ℓ'' : ℝ) - 1) ^ 2 ≥ (ℓ : ℝ) ^ 2 := by
      have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ ((ℓ'' : ℝ) - 1 - (ℓ : ℝ)) * ((ℓ'' : ℝ) - 1 + (ℓ : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have hbase_red : Q0 + (2 / 3) * Q0 + (5 / 6) * D0 - 1 / 2 + (5 / 3) * Qcvx - M_val * Wdiff ≤
      B - V := by
    have hQcvx_nn : 0 ≤ Qcvx := by dsimp [Qcvx]; positivity
    have hQt_ge : (7 : ℝ) / 2 ≤ Qt := hQ0_ge.trans hQt_ge_Q0
    have hcQ_ge : (5 : ℝ) / 3 ≤ ((p : ℝ) - 3) / 2 - 2 / ((p : ℝ) - 1) := by linarith
    have hBV_raw : (((p : ℝ) - 3) / 2 - 2 / ((p : ℝ) - 1)) * (Qt + Qcvx) +
        (1 - 1 / ((p : ℝ) - 1)) * D - ((p : ℝ) - 5) / 4 - M_val * Wdiff ≤ B - V := by
      dsimp [Q] at hB_lb hV_ub
      have halg : 2 / ((p : ℝ) - 1) * (Qt + Qcvx - D / 2) + 2 / ((p : ℝ) - 1) * D =
          2 / ((p : ℝ) - 1) * (Qt + Qcvx) + 1 / ((p : ℝ) - 1) * D := by ring
      linarith
    have hD_term : (5 / 6) * D0 ≤ (1 - 1 / ((p : ℝ) - 1)) * D := by
      have h2 : (5 / 6) * D ≤ (1 - 1 / ((p : ℝ) - 1)) * D :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hQcvx_term := mul_le_mul_of_nonneg_right hcQ_ge hQcvx_nn
    have hQt_term : Q0 + (2 / 3) * Q0 - 1 / 2 ≤
        (((p : ℝ) - 3) / 2 - 2 / ((p : ℝ) - 1)) * Qt - ((p : ℝ) - 5) / 4 := by
      have hp7 : (0 : ℝ) ≤ ((p : ℝ) - 7) / 2 * (Qt - 1 / 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hdiv_Qt : (2 / ((p : ℝ) - 1)) * Qt ≤ (1 / 3) * Qt :=
        mul_le_mul_of_nonneg_right hdiv2 (by linarith)
      linarith
    linarith
  exact base_sub_penalty_large_cases hp hℓ_lt hℓ''4 hWdiff_nn hQcvx_ge hbase_red

private lemma base_sub_penalty_lower {p u₀ u₁ a b ℓ ℓ'' : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (hu0_l : 3 ≤ u₀) (hu0_u : u₀ ≤ p - 2) (hu1_l : 3 ≤ u₁) (_hu1_u : u₁ ≤ p - 2)
    (hu_sum : u₀ + u₁ = p + 1) (hab : a ≤ b) (hℓ_lt : ℓ < ℓ'') (hℓ''_le : ℓ'' ≤ b)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hconv : (ℓ'' : ℝ) ≤ α * (a : ℝ) + β * (b : ℝ)) :
    let W := deltaWeight a b ℓ α β
    let B := W 0 / 2 * (u₀ : ℝ) +
      ∑ j ∈ Finset.Ico 1 b, W j * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2)
    let V := 2 * ∑ j ∈ Finset.Ico 1 b, W j * ((j.factorization p : ℕ) : ℝ)
    (ℓ'' = 1 → (3 : ℝ) / 2 ≤ B - V) ∧
    (2 ≤ ℓ'' →
      ((ℓ'' - ℓ : ℕ) : ℝ) *
          ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) +
        (((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2) ≤ B - V) := by
  intro W B V
  have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_prime : p.Prime := Fact.out
  have hW_nn : ∀ t, 0 ≤ W t := deltaWeight_nonneg hα hβ hαβ hconv hℓ_lt.le
  have hW_anti : ∀ t₁ t₂, ℓ ≤ t₁ → t₁ ≤ t₂ → W t₂ ≤ W t₁ :=
    fun _ _ h1 h2 ↦ deltaWeight_anti_right hα hβ h1 h2
  have hW_tri : ∀ t : ℕ, max ((ℓ'' : ℝ) - max (ℓ : ℝ) (t : ℝ)) 0 ≤ W t :=
    deltaWeight_ge_triangle hα hβ hαβ hconv hℓ_lt.le
  obtain ⟨K, hbK⟩ : ∃ K : ℕ, b ≤ p ^ K := ⟨b, (Nat.lt_pow_self hp_prime.one_lt).le⟩
  have htail_small : ℓ'' ≤ 3 → V ≤ ∑ j ∈ Finset.Ico ℓ'' b, W j := by
    intro hℓ''3
    dsimp only [V]; rw [sum_factorization_eq_sum_multiples hbK W]
    have heach : ∀ e ∈ Finset.Ico 1 K,
        ∑ i ∈ Finset.Icc 1 ((b - 1) / p ^ e), W (i * p ^ e) ≤
          (((p ^ e - (ℓ'' - 1) : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.Ico ℓ'' b, W j := by
      intro e he
      have hpe_ge : p ≤ p ^ e :=
        (pow_one p).symm.le.trans (Nat.pow_le_pow_right (by omega) (Finset.mem_Ico.mp he).1)
      have hpos : (0 : ℝ) < ((p ^ e - (ℓ'' - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < p ^ e - (ℓ'' - 1))
      have htb := sum_multiples_tail_bound (b := b) (ℓ'' := ℓ'') (q := p ^ e) hW_nn
        (fun t₁ t₂ ht1 h12 ↦ hW_anti t₁ t₂ (by omega) h12) (by omega) (by omega)
      rw [← le_div_iff₀' hpos] at htb; simpa [div_eq_inv_mul] using htb
    calc
      2 * ∑ e ∈ Finset.Ico 1 K, ∑ i ∈ Finset.Icc 1 ((b - 1) / p ^ e), W (i * p ^ e)
        ≤ (2 * ∑ e ∈ Finset.Ico 1 K, (((p ^ e - (ℓ'' - 1) : ℕ) : ℝ))⁻¹) *
            ∑ j ∈ Finset.Ico ℓ'' b, W j := by
          rw [mul_assoc, Finset.sum_mul]; linarith [Finset.sum_le_sum heach]
      _ ≤ 1 * ∑ j ∈ Finset.Ico ℓ'' b, W j :=
          mul_le_mul_of_nonneg_right (tail_inv_sum_le hp (by omega) hℓ''3)
            (Finset.sum_nonneg fun _ _ ↦ hW_nn _)
      _ = ∑ j ∈ Finset.Ico ℓ'' b, W j := one_mul _
  have htail_ge : ∀ m : ℕ, 1 ≤ m → m ≤ b →
      ∑ j ∈ Finset.Ico m b, W j ≤
        ∑ j ∈ Finset.Ico m b, W j * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) :=
    fun _ _ _ ↦ Finset.sum_le_sum fun j _ ↦ by
      have h3 : (3 : ℝ) ≤ ((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) := by
        split_ifs <;> [exact_mod_cast hu0_l; exact_mod_cast hu1_l]
      have h1 : (1 : ℝ) ≤ ((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2 := by linarith
      linarith [mul_le_mul_of_nonneg_left h1 (hW_nn j)]
  constructor
  · intro hℓ''1
    have hℓ0 : ℓ = 0 := by omega
    have hW0 : (1 : ℝ) ≤ W 0 := by
      have := hW_tri 0; rw [hℓ''1, hℓ0] at this; norm_num at this; exact this
    have ht1 := htail_small (by omega); rw [hℓ''1] at ht1
    have ht2 := htail_ge 1 le_rfl (by omega)
    have hu0_r : (3 : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu0_l
    have := mul_le_mul (by linarith : (1 : ℝ) / 2 ≤ W 0 / 2) hu0_r (by norm_num) (by linarith)
    dsimp only [B]; linarith
  · intro hℓ''2
    by_cases hℓ''3 : ℓ'' ≤ 3
    · have ht1 := htail_small hℓ''3
      have ht2 := htail_ge ℓ'' (by omega) hℓ''_le
      have hB_ge : W 0 / 2 * (u₀ : ℝ) +
          ∑ j ∈ Finset.Ico 1 ℓ'', W j * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) ≤
          B - V := by
        dsimp only [B]
        rw [← Finset.sum_Ico_consecutive
          (fun j ↦ W j * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2)) (by omega) hℓ''_le]
        linarith
      have hu_r : (u₀ : ℝ) + (u₁ : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hu_sum
      have hu0_lr : (3 : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu0_l
      have hu1_lr : (3 : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast hu1_l
      have hgam_mul : ((ℓ'' - ℓ : ℕ) : ℝ) *
          ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) ≤
          ((ℓ'' - ℓ : ℕ) : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left (gamma_upper_small hp (by omega) (by omega)) (Nat.cast_nonneg _)
      rcases (by omega : ℓ'' = 2 ∨ ℓ'' = 3) with rfl | rfl
      · rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton] at hB_ge
        norm_num at hB_ge
        rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;>
          · have h0 := hW_tri 0; have h1 := hW_tri 1; norm_num at h0 h1 hgam_mul ⊢
            have := mul_le_mul_of_nonneg_right h0 (by linarith : (0 : ℝ) ≤ (u₀ : ℝ) / 2)
            have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (u₁ : ℝ) - 2)
            linarith
      · rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)] at hB_ge
        norm_num at hB_ge
        rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl <;>
          · have h0 := hW_tri 0; have h1 := hW_tri 1; have h2 := hW_tri 2
            norm_num at h0 h1 h2 hgam_mul ⊢
            have := mul_le_mul_of_nonneg_right h0 (by linarith : (0 : ℝ) ≤ (u₀ : ℝ) / 2)
            have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (u₁ : ℝ) - 2)
            have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ (u₀ : ℝ) - 2)
            linarith
    · exact base_sub_penalty_large hp hu0_l hu0_u hu_sum hab hℓ_lt (by omega) hℓ''_le
        hα hβ hαβ hconv

/-- **Liu–Truong–Xiao–Zhao `Δ - Δ'` quadratic lower bounds** (proved unconditionally under
standard Lean axioms; Corollary 5.10 of *Peking Math. J.* **7** (2024), 247–344). -/
theorem ghostDelta_sub_deltaPrime_bounds
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k_bullet : ℕ) :
    (∀ (ℓ ℓ' ℓ'' k'_bullet : ℕ), ℓ ≤ ℓ' → ℓ' ≤ ℓ'' → ℓ < ℓ'' →
      2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s k_bullet →
      ¬ (ℓ = 0 ∧ ℓ' = 1 ∧ ℓ'' = 1) →
      k'_bullet ≠ k_bullet →
      (|unramifiedClassicalRank p a s k'_bullet - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤
          (ℓ' : ℤ) ∨
        |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k'_bullet) -
          ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (ℓ' : ℤ)) →
      ((ℓ' - ℓ : ℕ) : ℝ) *
          ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) +
        (((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2) ≤
      ghostDelta p a s k_bullet (ℓ'' : ℤ) - ghostDeltaPrime p a s k_bullet (ℓ : ℤ) -
        ((ℓ'' - ℓ' : ℕ) : ℝ) *
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) ∧
    (∀ (ℓ ℓ'' : ℕ), ℓ < ℓ'' → 2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s k_bullet →
      (((ℓ'' : ℝ) ^ 2 - (ℓ : ℝ) ^ 2) / 2) + 1 ≤
        ghostDelta p a s k_bullet (ℓ'' : ℤ) - ghostDeltaPrime p a s k_bullet (ℓ : ℤ)) := by
  let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  let u₀ : ℕ := (ghostUnramifiedKmax p a s c_k - ghostUnramifiedKmax p a s (c_k - 1)).toNat
  let u₁ : ℕ := (ghostUnramifiedKmax p a s (c_k + 1) - ghostUnramifiedKmax p a s c_k).toNat
  obtain ⟨hu0_l, hu0_u, hu1_l, hu1_u, hu_sum, E, hE_nn, hE0, hEj, hEk'⟩ :=
    ghostDeltaPrime_secondDiff_data hp ha1 ha2 hs k_bullet
  have hcore : ∀ (ℓ ℓ'' : ℕ), ℓ < ℓ'' → 2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s k_bullet →
      ∃ (u v : ℕ) (α β : ℝ), u ≤ v ∧ v ≤ L_max ∧ ℓ'' ≤ v ∧ 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
        (ℓ'' : ℝ) ≤ α * (u : ℝ) + β * (v : ℝ) ∧
        (let W := deltaWeight u v ℓ α β
         let B := W 0 / 2 * (u₀ : ℝ) +
           ∑ j ∈ Finset.Ico 1 v, W j * (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2)
         let V := 2 * ∑ j ∈ Finset.Ico 1 v, W j * ((j.factorization p : ℕ) : ℝ)
         B - V + ∑ j ∈ Finset.range v, W j * E j ≤
           ghostDelta p a s k_bullet (ℓ'' : ℤ) - ghostDeltaPrime p a s k_bullet (ℓ : ℤ)) := by
    intro ℓ ℓ'' hℓ_lt hℓ''_le
    have hL_ge1 : 1 ≤ L_max := by dsimp [L_max]; omega
    obtain ⟨u, v, α, β, huv, hvL, hℓ''v, hα, hβ, hαβ, hconv, hdelta_eq⟩ :=
      ghostDelta_eq_convex_comb hp ha1 ha2 hs k_bullet (by omega) hℓ''_le
    refine ⟨u, v, α, β, huv, hvL, hℓ''v, hα, hβ, hαβ, hconv, ?_⟩
    rw [hdelta_eq]
    have heven1 : ghostDeltaPrime p a s k_bullet (-1) = ghostDeltaPrime p a s k_bullet 1 := by
      have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
        have := newClassicalRank_eq p a s k_bullet; dsimp [L_max]; omega
      have hdual := ghostPuncturedDuality p hp ha1 ha2 hs k_bullet (L_max - 1) (by omega)
      have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega) hs k_bullet
      have hidx_p : (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
          unramifiedClassicalRank p a s k_bullet - ((L_max - 1 : ℕ) : ℤ)).toNat =
          ((k_bullet : ℤ) + 1 - deltaShift p a s + 1).toNat := by
        have := newClassicalRank_eq p a s k_bullet; omega
      have hidx_m : (unramifiedClassicalRank p a s k_bullet + ((L_max - 1 : ℕ) : ℤ)).toNat =
          ((k_bullet : ℤ) + 1 - deltaShift p a s + (-1)).toNat := by
        have := newClassicalRank_eq p a s k_bullet; omega
      rw [hidx_p, hidx_m] at hdual
      have hsdiff : ∀ idx : ℕ, ghostHatFactor p a s idx {k_bullet} =
          ∏ k' ∈ (Finset.range (ghostSupportBound p idx)).erase k_bullet,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s idx k' :=
        fun idx ↦ by rw [ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
      rw [hsdiff, hsdiff] at hdual
      have hrhs : (newClassicalRank p a s k_bullet : ℝ) / 2 - ((L_max - 1 : ℕ) : ℝ) = 1 := by
        have h1 : (newClassicalRank p a s k_bullet : ℝ) = 2 * (L_max : ℝ) := by
          exact_mod_cast hnew_even
        rw [h1, Nat.cast_sub hL_ge1, Nat.cast_one]; ring
      rw [hrhs] at hdual; rw [ghostDeltaPrime_eq, ghostDeltaPrime_eq]; push_cast; linarith
    rw [convex_comb_sub_eq_weight_sum heven1 huv (by omega : ℓ ≤ v) hαβ, hE0 hL_ge1]
    have hW_nn : ∀ t, 0 ≤ deltaWeight u v ℓ α β t := deltaWeight_nonneg hα hβ hαβ hconv hℓ_lt.le
    have hsum_ge :
        ∑ j ∈ Finset.Ico 1 v, deltaWeight u v ℓ α β j *
          ((((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) + E j -
            2 * ((j.factorization p : ℕ) : ℝ)) ≤
        ∑ j ∈ Finset.Ico 1 v, deltaWeight u v ℓ α β j *
          (ghostDeltaPrime p a s k_bullet ((j : ℤ) + 1) -
            2 * ghostDeltaPrime p a s k_bullet (j : ℤ) +
            ghostDeltaPrime p a s k_bullet ((j : ℤ) - 1)) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (hEj j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega)) (hW_nn j)
    have hrange_split : ∑ j ∈ Finset.range v, deltaWeight u v ℓ α β j * E j =
        deltaWeight u v ℓ α β 0 * E 0 + ∑ j ∈ Finset.Ico 1 v, deltaWeight u v ℓ α β j * E j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < v))]
      exact congrArg (deltaWeight u v ℓ α β 0 * E 0 + ·) (Finset.sum_congr (by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega) fun _ _ ↦ rfl)
    have hexpand :
        ∑ j ∈ Finset.Ico 1 v, deltaWeight u v ℓ α β j *
          ((((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) + E j -
            2 * ((j.factorization p : ℕ) : ℝ)) =
        (∑ j ∈ Finset.Ico 1 v, deltaWeight u v ℓ α β j *
            (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2)) +
        (∑ j ∈ Finset.Ico 1 v, deltaWeight u v ℓ α β j * E j) -
        2 * (∑ j ∈ Finset.Ico 1 v, deltaWeight u v ℓ α β j * ((j.factorization p : ℕ) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only; rw [hrange_split]; linarith
  have hgam_ge2 : ∀ ℓ'' : ℕ, 1 ≤ ℓ'' →
      (2 : ℝ) ≤ ((⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋ : ℤ) : ℝ) := by
    intro ℓ'' hℓ''1
    have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hgt : (p : ℝ) < ((p : ℝ) + 1) * (ℓ'' : ℝ) := by
      have : (1 : ℝ) ≤ (ℓ'' : ℝ) := by exact_mod_cast hℓ''1
      nlinarith
    have hlog_gt1 : 1 < Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) := by
      rw [one_lt_div (Real.log_pos (by linarith))]; exact Real.log_lt_log (by linarith) hgt
    exact_mod_cast (Int.le_floor.mpr (by norm_num; linarith) :
      (2 : ℤ) ≤ ⌊Real.log (((p : ℝ) + 1) * (ℓ'' : ℝ)) / Real.log (p : ℝ) + 1⌋)
  constructor
  · intro ℓ ℓ' ℓ'' k'_bullet hℓℓ' hℓ'ℓ'' hℓ_lt hℓ''_le hnot_011 hne hcond
    obtain ⟨u, v, α, β, huv, hvL, hℓ''v, hα, hβ, hαβ, hconv, hdecomp⟩ :=
      hcore ℓ ℓ'' hℓ_lt hℓ''_le
    have hbp := base_sub_penalty_lower hp hu0_l hu0_u hu1_l hu1_u hu_sum huv hℓ_lt hℓ''v
      hα hβ hαβ hconv
    have hW_nn : ∀ t, 0 ≤ deltaWeight u v ℓ α β t :=
      deltaWeight_nonneg hα hβ hαβ hconv hℓ_lt.le
    have hE_sum_ge :
        ((ℓ'' - ℓ' : ℕ) : ℝ) *
          ((padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ - 1) ≤
        ∑ j ∈ Finset.range v, deltaWeight u v ℓ α β j * E j := by
      by_cases heq : ℓ' = ℓ''
      · rw [heq, Nat.sub_self, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW_nn j) (hE_nn j)
      · have hℓ'_lt : ℓ' < ℓ'' := by omega
        have hex_j0 : ∃ j₀ : ℕ, j₀ ≤ ℓ' ∧
            (|unramifiedClassicalRank p a s k'_bullet - c_k| = (j₀ : ℤ) ∨
              |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
                  unramifiedClassicalRank p a s k'_bullet) - c_k| = (j₀ : ℤ)) := by
          dsimp only [c_k]
          rcases hcond with h1 | h2
          · refine ⟨(|unramifiedClassicalRank p a s k'_bullet -
                ((k_bullet : ℤ) + 1 - deltaShift p a s)|).toNat, by omega, Or.inl ?_⟩
            have := abs_nonneg (unramifiedClassicalRank p a s k'_bullet -
              ((k_bullet : ℤ) + 1 - deltaShift p a s)); omega
          · refine ⟨(|(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
                unramifiedClassicalRank p a s k'_bullet) -
                ((k_bullet : ℤ) + 1 - deltaShift p a s)|).toNat, by omega, Or.inr ?_⟩
            have := abs_nonneg ((2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
                unramifiedClassicalRank p a s k'_bullet) -
                ((k_bullet : ℤ) + 1 - deltaShift p a s)); omega
        obtain ⟨j₀, hj0_le, hj0_cond⟩ := hex_j0
        have hW_j0 : ((ℓ'' - ℓ' : ℕ) : ℝ) ≤ deltaWeight u v ℓ α β j₀ := by
          have htri := deltaWeight_ge_triangle hα hβ hαβ hconv hℓ_lt.le j₀
          have h1 : ((ℓ'' - ℓ' : ℕ) : ℝ) ≤ (ℓ'' : ℝ) - max (ℓ : ℝ) (j₀ : ℝ) := by
            rw [Nat.cast_sub hℓ'ℓ'']
            linarith [max_le (by exact_mod_cast hℓℓ' : (ℓ : ℝ) ≤ (ℓ' : ℝ))
              (by exact_mod_cast hj0_le : (j₀ : ℝ) ≤ (ℓ' : ℝ))]
          exact h1.trans ((le_max_left _ _).trans htri)
        have hterm_le := Finset.single_le_sum (s := Finset.range v)
          (f := fun j ↦ deltaWeight u v ℓ α β j * E j)
          (fun j _ ↦ mul_nonneg (hW_nn j) (hE_nn j)) (Finset.mem_range.mpr (by omega : j₀ < v))
        have hv_ge0 : (0 : ℝ) ≤
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
                ((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ -
              1 := by
          rw [padicNormAddVal_weight_sub_eq_factorization (by omega) hne.symm]
          push_cast; linarith [Nat.cast_nonneg (α := ℝ)
            ((Int.natAbs ((k_bullet : ℤ) - (k'_bullet : ℤ))).factorization p)]
        exact (mul_le_mul hW_j0 (hEk' k'_bullet j₀ hne (by omega) hj0_cond) hv_ge0
          (hW_nn j₀)).trans hterm_le
    by_cases hℓ''1 : ℓ'' = 1
    · have hℓ0 : ℓ = 0 := by omega
      have hℓ'0 : ℓ' = 0 := by omega
      have h32 := hbp.1 hℓ''1
      have hle : (3 : ℝ) / 2 + ∑ j ∈ Finset.range v, deltaWeight u v ℓ α β j * E j ≤
          ghostDelta p a s k_bullet (ℓ'' : ℤ) - ghostDeltaPrime p a s k_bullet (ℓ : ℤ) := by
        dsimp only at h32 hdecomp; linarith
      rw [hℓ''1, hℓ0] at hle; rw [hℓ''1, hℓ0, hℓ'0] at hE_sum_ge ⊢
      norm_num at hle hE_sum_ge ⊢; linarith
    · have hmain := hbp.2 (by omega)
      have hsub_split : ((ℓ'' - ℓ : ℕ) : ℝ) = ((ℓ' - ℓ : ℕ) : ℝ) + ((ℓ'' - ℓ' : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ℓ'' - ℓ = (ℓ' - ℓ) + (ℓ'' - ℓ'))
      have hcost := mul_le_mul_of_nonneg_left (hgam_ge2 ℓ'' (by omega))
        (Nat.cast_nonneg (α := ℝ) (ℓ'' - ℓ'))
      rw [hsub_split, add_mul] at hmain
      dsimp only at hmain hdecomp; linarith
  · intro ℓ ℓ'' hℓ_lt hℓ''_le
    obtain ⟨u, v, α, β, huv, hvL, hℓ''v, hα, hβ, hαβ, hconv, hdecomp⟩ :=
      hcore ℓ ℓ'' hℓ_lt hℓ''_le
    have hbp := base_sub_penalty_lower hp hu0_l hu0_u hu1_l hu1_u hu_sum huv hℓ_lt hℓ''v
      hα hβ hαβ hconv
    have hE_sum_nn : 0 ≤ ∑ j ∈ Finset.range v, deltaWeight u v ℓ α β j * E j :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (deltaWeight_nonneg hα hβ hαβ hconv hℓ_lt.le j) (hE_nn j)
    by_cases hℓ''1 : ℓ'' = 1
    · have hℓ0 : ℓ = 0 := by omega
      have h32 := hbp.1 hℓ''1
      have hle : (3 : ℝ) / 2 ≤
          ghostDelta p a s k_bullet (ℓ'' : ℤ) - ghostDeltaPrime p a s k_bullet (ℓ : ℤ) := by
        dsimp only at h32 hdecomp; linarith
      rw [hℓ''1, hℓ0] at hle ⊢; norm_num at hle ⊢; linarith
    · have hmain := hbp.2 (by omega)
      have hD_ge1 : (1 : ℝ) ≤ ((ℓ'' - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ'' - ℓ)
      have hprod := mul_le_mul hD_ge1 (hgam_ge2 ℓ'' (by omega)) (by norm_num) (by linarith)
      dsimp only at hmain hdecomp; linarith

end PaperLib.ModularForm.GhostSeries
