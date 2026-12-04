/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.ProgressionFree

/-!
# Behrend Sphere Subsets Avoiding Positive-Integer-Weighted Convex Linear Relations

This module extends the carry-free Behrend sphere construction
(`Finset.exists_behrend_sphere_subset` in `PaperLib.Combinatorics.Additive.ProgressionFree`) to
simultaneously rule out all nontrivial positive-integer-weighted convex linear relations of bounded
total weight `M`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Given `M : ℕ`, a finite set `R : Finset ℤ` satisfies `R.AvoidsConvexRel M` if whenever `k ≥ 1`,
`d : Fin k → ℕ` has `1 ≤ d i` for all `i` and `∑ i, d i ≤ M`, `r : Fin k → ℤ` has `r i ∈ R`, and
`r₀ ∈ R` satisfies
`∑ i : Fin k, (d i : ℤ) * r i = (∑ i : Fin k, (d i : ℤ)) * r₀`,
every term is trivial (`r i = r₀` for all `i`).

Choosing multiplier `m_B = max 2 (2 * M + 1)` in `Finset.exists_behrend_sphere_subset` ensures that
any relation of total weight at most `M` lifts without base-`(m_B * d)` carry to the Euclidean
sphere `∑ j, v_j ^ 2 = R_sq` in `{0, ..., d - 1} ^ n`. Strict convexity of the Euclidean norm on
the sphere (`∑ i, d_i * ∑ j, (u_{i, j} - u_{0, j}) ^ 2 = 0`) then forces `u_i = u_0` for every `i`.
Combining the `N * exp (-C * √(log N))` lower bound with `√(log N) = o(log N)` also gives the
power-saving corollary `#R ≥ N ^ (1 - η)` for every `η > 0` and sufficiently large `N`.

## Main definitions

* `Finset.AvoidsConvexRel`: avoidance of nontrivial positive-integer-weighted convex linear
  relations of total weight at most `M`.

## Main results

* `Finset.avoidsConvexRel_def`, `Finset.avoidsConvexRel_iff`, `Finset.avoidsConvexRel_empty`,
  `Finset.avoidsConvexRel_singleton`, `Finset.AvoidsConvexRel.subset`,
  `Finset.AvoidsConvexRel.mono_weight`, `Finset.AvoidsConvexRel.eq_of_two`: definitional
  unfolding, characterization, structural monotonicity, and two-term weighted-average corollary.
* `Finset.exists_behrend_convex_free_subset`: Behrend subset `R ⊆ Finset.Icc (1 : ℤ) N` satisfying
  `R.AvoidsConvexRel M` and `(N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (#R : ℝ)`.
* `Finset.exists_rpow_convex_free_subset`: power-density corollary yielding `R ⊆ Finset.Icc 1 N`
  with `R.AvoidsConvexRel M` and `(N : ℝ) ^ (1 - η) ≤ (#R : ℝ)` for all `N ≥ N₀`.
* `Finset.avoidsConvexRel_one_two_four_two`, `Finset.not_avoidsConvexRel_one_two_three_two`:
  concrete positive and negative evaluations (`{1, 2, 4}` vs. `{1, 2, 3}` at `M = 2`).

## References

* F. A. Behrend, "On sets of integers which contain no three terms in arithmetical progression",
  *Proceedings of the National Academy of Sciences* **32** (1946), no. 12, 331–332,
  doi:10.1073/pnas.32.12.331.
* I. Z. Ruzsa, "Solving a linear equation in a set of integers I", *Acta Arithmetica* **65**
  (1993), no. 3, 259–282, doi:10.4064/aa-65-3-259-282.
* M. B. Nathanson, *Additive Number Theory: The Classical Bases*, Graduate Texts in Mathematics,
  vol. 164, Springer-Verlag, New York, 1996, doi:10.1007/978-1-4757-3845-2.

## Tags

additive combinatorics, Behrend construction, progression-free sets, convex linear relations
-/

public section

open Finset
open scoped BigOperators

namespace Finset

section AvoidsConvexRel

/-- A finite integer set `R` *avoids nontrivial convex relations of weight at most `M`* if every
identity `∑ i : Fin k, d_i * r_i = (∑ i : Fin k, d_i) * r_0` with `k ≥ 1`, positive integer
weights `1 ≤ d_i`, total weight `∑ i, d_i ≤ M`, and elements `r_i, r_0 ∈ R` forces `r_i = r_0`
for all `i`. -/
@[expose] def AvoidsConvexRel (R : Finset ℤ) (M : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (d : Fin k → ℕ), (∀ i, 1 ≤ d i) → ∑ i, d i ≤ M →
    ∀ (r : Fin k → ℤ), (∀ i, r i ∈ R) → ∀ r₀ ∈ R,
      ∑ i, (d i : ℤ) * r i = (∑ i, (d i : ℤ)) * r₀ → ∀ i, r i = r₀

/-- Definitional unfolding of `Finset.AvoidsConvexRel`. -/
lemma avoidsConvexRel_def (R : Finset ℤ) (M : ℕ) :
    R.AvoidsConvexRel M =
      (∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (d : Fin k → ℕ), (∀ i, 1 ≤ d i) → ∑ i, d i ≤ M →
        ∀ (r : Fin k → ℤ), (∀ i, r i ∈ R) → ∀ r₀ ∈ R,
          ∑ i, (d i : ℤ) * r i = (∑ i, (d i : ℤ)) * r₀ → ∀ i, r i = r₀) := rfl

/-- Characterization of `Finset.AvoidsConvexRel`. -/
lemma avoidsConvexRel_iff {R : Finset ℤ} {M : ℕ} :
    R.AvoidsConvexRel M ↔
      ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ (d : Fin k → ℕ), (∀ i, 1 ≤ d i) → ∑ i, d i ≤ M →
        ∀ (r : Fin k → ℤ), (∀ i, r i ∈ R) → ∀ r₀ ∈ R,
          ∑ i, (d i : ℤ) * r i = (∑ i, (d i : ℤ)) * r₀ → ∀ i, r i = r₀ := Iff.rfl

/-- The empty set trivially avoids all convex relations. -/
lemma avoidsConvexRel_empty (M : ℕ) : (∅ : Finset ℤ).AvoidsConvexRel M :=
  fun _ _ _ _ _ _ _ _ hr₀ _ _ ↦ (notMem_empty _ hr₀).elim

/-- Any singleton avoids all nontrivial convex relations. -/
lemma avoidsConvexRel_singleton (a : ℤ) (M : ℕ) : ({a} : Finset ℤ).AvoidsConvexRel M := by
  intro k _ d _ _ r hr r₀ hr₀ _ i
  rw [mem_singleton.mp (hr i), mem_singleton.mp hr₀]

/-- `AvoidsConvexRel` is hereditary under subsets. -/
lemma AvoidsConvexRel.subset {R₁ R₂ : Finset ℤ} {M : ℕ} (h : R₂.AvoidsConvexRel M)
    (hsub : R₁ ⊆ R₂) : R₁.AvoidsConvexRel M :=
  fun _ hk d hd hsum r hr r₀ hr₀ heq i ↦
    h hk d hd hsum r (fun j ↦ hsub (hr j)) r₀ (hsub hr₀) heq i

/-- `AvoidsConvexRel` is antitone in the weight bound `M`. -/
lemma AvoidsConvexRel.mono_weight {R : Finset ℤ} {M₁ M₂ : ℕ} (h : R.AvoidsConvexRel M₂)
    (hM : M₁ ≤ M₂) : R.AvoidsConvexRel M₁ :=
  fun _ hk d hd hsum r hr r₀ hr₀ heq i ↦ h hk d hd (hsum.trans hM) r hr r₀ hr₀ heq i

/-- Specialization of `AvoidsConvexRel` to a two-term weighted average
`d₁ * r₁ + d₂ * r₂ = (d₁ + d₂) * r₀`. -/
lemma AvoidsConvexRel.eq_of_two {R : Finset ℤ} {M : ℕ} (h : R.AvoidsConvexRel M)
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd : d₁ + d₂ ≤ M)
    {r₁ r₂ r₀ : ℤ} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hr₀ : r₀ ∈ R)
    (heq : (d₁ : ℤ) * r₁ + (d₂ : ℤ) * r₂ = ((d₁ : ℤ) + (d₂ : ℤ)) * r₀) :
    r₁ = r₀ ∧ r₂ = r₀ := by
  let d : Fin 2 → ℕ := ![d₁, d₂]
  let r : Fin 2 → ℤ := ![r₁, r₂]
  have hd_pos : ∀ i, 1 ≤ d i := fun i ↦ by fin_cases i <;> assumption
  have hd_sum : ∑ i, d i ≤ M := by simpa [Fin.sum_univ_two, d] using hd
  have hr_mem : ∀ i, r i ∈ R := fun i ↦ by fin_cases i <;> assumption
  have hsum : ∑ i, (d i : ℤ) * r i = (∑ i, (d i : ℤ)) * r₀ := by
    simpa [Fin.sum_univ_two, d, r] using heq
  exact ⟨h (by decide) d hd_pos hd_sum r hr_mem r₀ hr₀ hsum 0,
    h (by decide) d hd_pos hd_sum r hr_mem r₀ hr₀ hsum 1⟩

end AvoidsConvexRel

/-! ### Behrend Sphere Construction Avoiding Bounded-Weight Convex Relations -/

section BehrendConvex

/-- Signed base-`B` expansion vanishes whenever a weighted relation of total weight at most `M`
holds on digits in `{0, ..., d - 1}` with `2 * M * d < B` or, more generally, `mB * d = B` and
`2 * M < mB`. -/
private lemma convexRel_digit_weighted_diff_eq_zero
    {k n d mB M : ℕ} (hd : 1 ≤ d) (hmB : 2 * M < mB)
    (d_wt : Fin k → ℕ) (hd_sum : ∑ i, d_wt i ≤ M)
    (u : Fin k → Fin n → ℕ) (u₀ : Fin n → ℕ)
    (hu_bd : ∀ i j, u i j < d) (hu₀_bd : ∀ j, u₀ j < d)
    (heq :
      ∑ i : Fin k, (d_wt i : ℤ) * (1 + ∑ j : Fin n, (u i j : ℤ) * ((mB * d : ℕ) : ℤ) ^ j.val) =
        (∑ i : Fin k, (d_wt i : ℤ)) *
          (1 + ∑ j : Fin n, (u₀ j : ℤ) * ((mB * d : ℕ) : ℤ) ^ j.val)) :
    ∀ j : Fin n, ∑ i : Fin k, (d_wt i : ℤ) * ((u i j : ℤ) - (u₀ j : ℤ)) = 0 := by
  let B : ℕ := mB * d
  let encZ : (Fin n → ℕ) → ℤ := fun v ↦ 1 + ∑ j : Fin n, (v j : ℤ) * (B : ℤ) ^ j.val
  let c : Fin n → ℤ := fun j ↦ ∑ i : Fin k, (d_wt i : ℤ) * ((u i j : ℤ) - (u₀ j : ℤ))
  have hc_pow_zero : ∑ j : Fin n, c j * (B : ℤ) ^ j.val = 0 := by
    have hdiff_zero : ∑ i : Fin k, (d_wt i : ℤ) * (encZ (u i) - encZ u₀) = 0 := by
      have h1 : ∑ i : Fin k, (d_wt i : ℤ) * (encZ (u i) - encZ u₀) =
          (∑ i : Fin k, (d_wt i : ℤ) * encZ (u i)) -
            (∑ i : Fin k, (d_wt i : ℤ)) * encZ u₀ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1]
      dsimp only [encZ, B]
      exact sub_eq_zero.mpr heq
    have hexpand : ∀ i : Fin k,
        encZ (u i) - encZ u₀ = ∑ j : Fin n, ((u i j : ℤ) - (u₀ j : ℤ)) * (B : ℤ) ^ j.val := by
      intro i
      dsimp only [encZ]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    calc ∑ j : Fin n, c j * (B : ℤ) ^ j.val
        = ∑ j : Fin n, ∑ i : Fin k,
            (d_wt i : ℤ) * (((u i j : ℤ) - (u₀ j : ℤ)) * (B : ℤ) ^ j.val) := by
          refine sum_congr rfl fun j _ ↦ ?_
          dsimp only [c]
          rw [Finset.sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i : Fin k, (d_wt i : ℤ) *
            ∑ j : Fin n, ((u i j : ℤ) - (u₀ j : ℤ)) * (B : ℤ) ^ j.val := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin k, (d_wt i : ℤ) * (encZ (u i) - encZ u₀) :=
          sum_congr rfl fun i _ ↦ by rw [hexpand i]
      _ = 0 := hdiff_zero
  have hc_lt : ∀ j : Fin n, |c j| < (B : ℤ) := by
    intro j
    have hterm : ∀ i : Fin k, |(u i j : ℤ) - (u₀ j : ℤ)| ≤ (d : ℤ) := by
      intro i
      have h1 : u i j < d := hu_bd i j
      have h2 : u₀ j < d := hu₀_bd j
      rw [abs_le]
      omega
    have habs_le : |c j| ≤ (M : ℤ) * (d : ℤ) := by
      calc |c j|
          ≤ ∑ i : Fin k, |(d_wt i : ℤ) * ((u i j : ℤ) - (u₀ j : ℤ))| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin k, (d_wt i : ℤ) * |(u i j : ℤ) - (u₀ j : ℤ)| := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ i : Fin k, (d_wt i : ℤ) * (d : ℤ) :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (Nat.cast_nonneg _)
        _ = (∑ i : Fin k, (d_wt i : ℤ)) * (d : ℤ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (M : ℤ) * (d : ℤ) := by
            have hcast_sum : ∑ i : Fin k, (d_wt i : ℤ) ≤ (M : ℤ) := by exact_mod_cast hd_sum
            exact mul_le_mul_of_nonneg_right hcast_sum (Nat.cast_nonneg _)
    have hMd_lt_B : (M : ℤ) * (d : ℤ) < (B : ℤ) := by
      have hnat : M * d < mB * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
      exact_mod_cast hnat
    exact lt_of_le_of_lt habs_le hMd_lt_B
  exact eq_zero_of_sum_mul_pow_eq_zero hc_lt hc_pow_zero

/-- Strict convexity on a Euclidean sphere: if all vectors `u i` and `u₀` lie on the same sphere
of squared radius `Rsq`, all weights `d_wt i` are positive, and the weighted digitwise differences
vanish, then `u i = u₀` for every `i`. -/
private lemma eq_of_sphere_weighted_diff_eq_zero
    {k n Rsq : ℕ} (d_wt : Fin k → ℕ) (hd_pos : ∀ i, 1 ≤ d_wt i)
    (u : Fin k → Fin n → ℕ) (u₀ : Fin n → ℕ)
    (hsq_u : ∀ i : Fin k, ∑ j : Fin n, (u i j : ℤ) ^ 2 = (Rsq : ℤ))
    (hsq_u₀ : ∑ j : Fin n, (u₀ j : ℤ) ^ 2 = (Rsq : ℤ))
    (hc_zero : ∀ j : Fin n, ∑ i : Fin k, (d_wt i : ℤ) * ((u i j : ℤ) - (u₀ j : ℤ)) = 0) :
    ∀ i : Fin k, u i = u₀ := by
  let c : Fin n → ℤ := fun j ↦ ∑ i : Fin k, (d_wt i : ℤ) * ((u i j : ℤ) - (u₀ j : ℤ))
  have hquad_zero :
      ∑ i : Fin k, (d_wt i : ℤ) * ∑ j : Fin n, ((u i j : ℤ) - (u₀ j : ℤ)) ^ 2 = 0 := by
    have hclean :
        ∑ i : Fin k, (d_wt i : ℤ) * ∑ j : Fin n, ((u i j : ℤ) - (u₀ j : ℤ)) ^ 2 =
          (∑ i : Fin k,
            (d_wt i : ℤ) * (∑ j : Fin n, (u i j : ℤ) ^ 2 - ∑ j : Fin n, (u₀ j : ℤ) ^ 2)) -
          ∑ j : Fin n, 2 * (u₀ j : ℤ) * c j := by
      have h1 : ∀ i : Fin k,
          (d_wt i : ℤ) * ∑ j : Fin n, ((u i j : ℤ) - (u₀ j : ℤ)) ^ 2 =
            (d_wt i : ℤ) * (∑ j : Fin n, (u i j : ℤ) ^ 2 - ∑ j : Fin n, (u₀ j : ℤ) ^ 2) -
              ∑ j : Fin n, 2 * (u₀ j : ℤ) * ((d_wt i : ℤ) * ((u i j : ℤ) - (u₀ j : ℤ))) := by
        intro i
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [h1, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]
      rw [Finset.mul_sum]
    rw [hclean]
    have hfirst :
        ∑ i : Fin k,
            (d_wt i : ℤ) * (∑ j : Fin n, (u i j : ℤ) ^ 2 - ∑ j : Fin n, (u₀ j : ℤ) ^ 2) = 0 :=
      sum_eq_zero fun i _ ↦ by rw [hsq_u i, hsq_u₀, sub_self, mul_zero]
    have hsecond : ∑ j : Fin n, 2 * (u₀ j : ℤ) * c j = 0 :=
      sum_eq_zero fun j _ ↦ by
        dsimp only [c]
        rw [hc_zero j, mul_zero]
    rw [hfirst, hsecond, sub_zero]
  have hterm_nonneg : ∀ i ∈ (univ : Finset (Fin k)),
      0 ≤ (d_wt i : ℤ) * ∑ j : Fin n, ((u i j : ℤ) - (u₀ j : ℤ)) ^ 2 :=
    fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  intro i₀
  have hi₀_zero :
      (d_wt i₀ : ℤ) * ∑ j : Fin n, ((u i₀ j : ℤ) - (u₀ j : ℤ)) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hquad_zero i₀ (mem_univ i₀)
  have hd_i₀_pos : (0 : ℤ) < (d_wt i₀ : ℤ) := Nat.cast_pos.mpr (hd_pos i₀)
  have hsum_sq_zero : ∑ j : Fin n, ((u i₀ j : ℤ) - (u₀ j : ℤ)) ^ 2 = 0 :=
    (mul_eq_zero.mp hi₀_zero).resolve_left hd_i₀_pos.ne'
  funext j
  have hj0 : ((u i₀ j : ℤ) - (u₀ j : ℤ)) ^ 2 = 0 :=
    (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_sq_zero j (mem_univ j)
  have hsub0 : (u i₀ j : ℤ) - (u₀ j : ℤ) = 0 := sq_eq_zero_iff.mp hj0
  omega

/-- **Behrend construction avoiding bounded-weight convex relations**: for every weight bound
`M : ℕ`, there exists `C > 0` such that for every `N ≥ 1`, there is a subset
`R ⊆ Finset.Icc (1 : ℤ) N` satisfying `R.AvoidsConvexRel M` and
`(N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ #R`. -/
theorem exists_behrend_convex_free_subset (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ R ⊆ Finset.Icc (1 : ℤ) (N : ℤ),
        R.AvoidsConvexRel M ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (#R : ℝ) := by
  -- Step 1: Select multiplier `mB = max 2 (2 * M + 1)` and extract a carry-free sphere slice.
  set mB : ℕ := max 2 (2 * M + 1)
  have hmB : 2 ≤ mB := le_max_left _ _
  have hmB_gt : 2 * M < mB := Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * M)) (le_max_right _ _)
  obtain ⟨C, hC_pos, hBeh⟩ := exists_behrend_sphere_subset mB hmB
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  obtain ⟨d, n, Rsq, S, hd, _hn, hS_sphere, hS_Icc, hS_inj, hS_card⟩ := hBeh N hN
  -- Step 2: Embed the sphere slice `S` injectively into `Finset.Icc 1 N` in base `mB * d`.
  let B : ℕ := mB * d
  let encZ : (Fin n → ℕ) → ℤ := fun v ↦ 1 + ∑ j : Fin n, (v j : ℤ) * (B : ℤ) ^ j.val
  have henc_eq : ∀ v : Fin n → ℕ,
      encZ v = ((1 + ∑ j : Fin n, v j * B ^ j.val : ℕ) : ℤ) := fun v ↦ by
    simp [encZ, B]
  let R : Finset ℤ := S.image encZ
  have henc_inj : Set.InjOn encZ S := by
    intro u hu v hv heq
    apply hS_inj hu hv
    have : ((1 + ∑ j : Fin n, u j * B ^ j.val : ℕ) : ℤ) =
        ((1 + ∑ j : Fin n, v j * B ^ j.val : ℕ) : ℤ) := by
      rwa [← henc_eq u, ← henc_eq v]
    exact Int.ofNat.inj this
  have hR_card : #R = #S := card_image_of_injOn henc_inj
  have hR_sub : R ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    have hv_mem := hS_Icc v hv
    rw [Finset.mem_Icc] at hv_mem ⊢
    rw [henc_eq v]
    exact ⟨by exact_mod_cast hv_mem.1, by exact_mod_cast hv_mem.2⟩
  -- Step 3: Lift any convex relation on `R` to vanishing base-`B` weighted digit differences,
  -- then conclude equality on the Euclidean sphere.
  refine ⟨R, hR_sub, ?_, by rwa [hR_card]⟩
  intro k _hk d_wt hd_pos hd_sum r hr r₀ hr₀ heq i₀
  have hchoose : ∀ i : Fin k, ∃ u ∈ S, encZ u = r i := fun i ↦ by
    obtain ⟨u, hu, hu_eq⟩ := mem_image.mp (hr i)
    exact ⟨u, hu, hu_eq⟩
  choose u hu_mem hu_enc using hchoose
  obtain ⟨u₀, hu₀_mem, hu₀_enc⟩ := mem_image.mp hr₀
  have heq_enc :
      ∑ i : Fin k, (d_wt i : ℤ) * (1 + ∑ j : Fin n, (u i j : ℤ) * ((mB * d : ℕ) : ℤ) ^ j.val) =
        (∑ i : Fin k, (d_wt i : ℤ)) *
          (1 + ∑ j : Fin n, (u₀ j : ℤ) * ((mB * d : ℕ) : ℤ) ^ j.val) := by
    simpa only [encZ, B] using by simpa only [← hu_enc, ← hu₀_enc] using heq
  have hc_zero :=
    convexRel_digit_weighted_diff_eq_zero hd hmB_gt d_wt hd_sum u u₀
      (fun i j ↦ (hS_sphere (u i) (hu_mem i)).1 j)
      (fun j ↦ (hS_sphere u₀ hu₀_mem).1 j)
      heq_enc
  have hui₀_eq :=
    eq_of_sphere_weighted_diff_eq_zero d_wt hd_pos u u₀
      (fun i ↦ by exact_mod_cast (hS_sphere (u i) (hu_mem i)).2)
      (by exact_mod_cast (hS_sphere u₀ hu₀_mem).2)
      hc_zero i₀
  rw [← hu_enc i₀, ← hu₀_enc, hui₀_eq]

/-- **Power-saving corollary of the convex-free Behrend construction**: for every weight bound
`M : ℕ` and every exponent loss `η > 0`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`,
`Finset.Icc (1 : ℤ) N` contains a subset `R` satisfying `R.AvoidsConvexRel M` and
`(N : ℝ) ^ (1 - η) ≤ #R`. -/
theorem exists_rpow_convex_free_subset (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ R ⊆ Finset.Icc (1 : ℤ) (N : ℤ),
        R.AvoidsConvexRel M ∧ (N : ℝ) ^ (1 - η) ≤ (#R : ℝ) := by
  obtain ⟨C, _, hBeh⟩ := exists_behrend_convex_free_subset M
  set N₀ : ℕ := max 1 ⌈Real.exp ((C / η) ^ 2)⌉₊
  refine ⟨N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨R, hR_sub, hR_av, hR_card⟩ := hBeh N hN1
  refine ⟨R, hR_sub, hR_av, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge_exp : Real.exp ((C / η) ^ 2) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hN))
  have hlog_ge : (C / η) ^ 2 ≤ Real.log (N : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at hlog
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := (sq_nonneg _).trans hlog_ge
  have hsqrt_ge : C / η ≤ Real.sqrt (Real.log (N : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt hlog_ge
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hC_le : C * Real.sqrt (Real.log (N : ℝ)) ≤ η * Real.log (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hη).mp hsqrt_ge) (Real.sqrt_nonneg (Real.log (N : ℝ)))
    calc C * Real.sqrt (Real.log (N : ℝ))
        ≤ (Real.sqrt (Real.log (N : ℝ)) * η) * Real.sqrt (Real.log (N : ℝ)) := hmul
      _ = η * (Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))) := by ring
      _ = η * Real.log (N : ℝ) := by rw [Real.mul_self_sqrt hlog_nonneg]
  have hrpow_le :
      (N : ℝ) ^ (1 - η) ≤ (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) := by
    rw [Real.rpow_def_of_pos hN_pos]
    have hrhs_eq :
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) =
          Real.exp (Real.log (N : ℝ) + -C * Real.sqrt (Real.log (N : ℝ))) := by
      rw [Real.exp_add, Real.exp_log hN_pos]
    rw [hrhs_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  exact hrpow_le.trans hR_card

end BehrendConvex

/-! ### Finite Evaluations -/

section Witnesses

/-- `{1, 2, 4}` avoids all nontrivial convex relations of total weight at most `2` (equivalently,
`{1, 2, 4}` contains no nontrivial three-term arithmetic progression). -/
theorem avoidsConvexRel_one_two_four_two :
    ({1, 2, 4} : Finset ℤ).AvoidsConvexRel 2 := by
  intro k hk d hd hsum r hr r₀ hr₀ heq i
  have hk_le : k ≤ 2 := by
    have h1 : k = ∑ _j : Fin k, 1 := by simp
    have hle : ∑ _j : Fin k, 1 ≤ ∑ j : Fin k, d j := sum_le_sum fun j _ ↦ hd j
    omega
  have hr₀_cases : r₀ = 1 ∨ r₀ = 2 ∨ r₀ = 4 := by simpa using hr₀
  rcases eq_or_lt_of_le hk with rfl | hk2
  · fin_cases i
    have hd0 : d 0 ≠ 0 := by have := hd 0; omega
    simp only [Fin.sum_univ_one] at heq
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd0) heq
  · have hk_eq : k = 2 := by omega
    subst hk_eq
    have hd_sum2 : d 0 + d 1 ≤ 2 := by simpa [Fin.sum_univ_two] using hsum
    have hd0_pos := hd 0
    have hd1_pos := hd 1
    have hd0 : d 0 = 1 := by omega
    have hd1 : d 1 = 1 := by omega
    have heq2 : r 0 + r 1 = 2 * r₀ := by
      simpa [Fin.sum_univ_two, hd0, hd1] using heq
    have hr0 : r 0 = 1 ∨ r 0 = 2 ∨ r 0 = 4 := by simpa using hr 0
    have hr1 : r 1 = 1 ∨ r 1 = 2 ∨ r 1 = 4 := by simpa using hr 1
    have hall : r 0 = r₀ ∧ r 1 = r₀ := by
      rcases hr0 with h0 | h0 | h0 <;>
        rcases hr1 with h1 | h1 | h1 <;>
        rcases hr₀_cases with h2 | h2 | h2 <;>
        omega
    fin_cases i <;> [exact hall.1; exact hall.2]

/-- `{1, 2, 3}` fails `AvoidsConvexRel 2` because `1 * 1 + 1 * 3 = (1 + 1) * 2`. -/
theorem not_avoidsConvexRel_one_two_three_two :
    ¬ ({1, 2, 3} : Finset ℤ).AvoidsConvexRel 2 := by
  intro h
  have h1 : (1 : ℤ) ∈ ({1, 2, 3} : Finset ℤ) := by decide
  have h2 : (2 : ℤ) ∈ ({1, 2, 3} : Finset ℤ) := by decide
  have h3 : (3 : ℤ) ∈ ({1, 2, 3} : Finset ℤ) := by decide
  have heq := h.eq_of_two (d₁ := 1) (d₂ := 1) le_rfl le_rfl (by decide) h1 h3 h2 (by norm_num)
  omega

end Witnesses

end Finset
