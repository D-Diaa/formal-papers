/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.FiniteFieldRestriction.Paraboloid.NullRestriction

import Mathlib.Tactic.Positivity

/-!
# Three-Regime Bourgain Dyadic Endpoint Assembly for `P_4` at `r = 3`

Unconditional sharp $L^2(P_4, d\sigma) \to L^3(F^3 \times F)$ Fourier extension bound over every
finite field $F$ of odd characteristic, obtained by Bourgain dyadic level-set decomposition at
exponent $s = 3 / 2$ (dual to $r = 3$, with zero $\varepsilon$ loss):

* **Three-regime dyadic scale bound** (`fourDimNullScaleTerm`): combines Stein--Tomas for
  $X \le |F|^2$, the null-coordinate support bound
  (`paraboloidLpNorm_two_ffFourier_le_null_support`) for $|F|^2 < X \le |F|^3$, and Parseval for
  $X > |F|^3$.
* **Uniform geometric-series summation**: weighted by $(2^j)^{-2/3}$, each of the three dyadic
  regimes sums to a field-independent geometric constant because the regimes meet at the exact
  critical scales $X = |F|^2$ and $X = |F|^3$ with zero polynomial loss.
* **Sharp endpoint theorem** (`paraboloidExt_dim_four_three_le`): yields a field-independent
  constant $C > 0$ valid uniformly across all finite fields $F$ of characteristic $\neq 2$.

## Main declarations

* `PaperLib.FiniteFieldRestriction.fourDimNullScaleTerm`,
  `PaperLib.FiniteFieldRestriction.fourDimNullScaleTerm_def`,
  `PaperLib.FiniteFieldRestriction.fourDimNullScaleTerm_zero_zero`,
  `PaperLib.FiniteFieldRestriction.fourDimNullScaleTerm_nonneg`: three-regime dyadic scale bound at
  $r = 3$ ($s = 3 / 2$).
* `PaperLib.FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_fourDimNullScaleTerm`,
  `PaperLib.FiniteFieldRestriction.sum_fourDimNullScaleTerm_le`,
  `PaperLib.FiniteFieldRestriction.paraboloidExt_dim_four_three_le`: piecewise dyadic restriction
  bound, uniform geometric-series bound, and sharp $L^2(P_4, d\sigma) \to L^3(F^3 \times F)$
  extension theorem.
-/

public section

open FiniteFieldRestriction
open scoped BigOperators

namespace PaperLib.FiniteFieldRestriction

/-! ### 1. Three-Regime Dyadic Scale Function and Piecewise Restriction Bound -/

section DyadicScale

/-- Three-regime dyadic scale bound for $\|\widehat{h}\|_{L^2(P_4, d\sigma)}$ at dyadic support
scale $X = 2^j$ over a finite field of cardinality $q$: Stein--Tomas for $X \le q^2$, the
null-coordinate bound for $q^2 < X \le q^3$, and Parseval for $X > q^3$. -/
noncomputable def fourDimNullScaleTerm (q : ℝ) (j : ℕ) : ℝ :=
  let X : ℝ := (2 : ℝ) ^ j
  if X ≤ q ^ (2 : ℝ) then
    2 * X ^ (1 / 2 : ℝ) + 2 * q ^ (-3 / 4 : ℝ) * X
  else if X ≤ q ^ (3 : ℝ) then
    4 * q ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) + 4 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)
  else
    2 * q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `fourDimNullScaleTerm`. -/
theorem fourDimNullScaleTerm_def (q : ℝ) (j : ℕ) :
    fourDimNullScaleTerm q j =
      let X : ℝ := (2 : ℝ) ^ j
      if X ≤ q ^ (2 : ℝ) then
        2 * X ^ (1 / 2 : ℝ) + 2 * q ^ (-3 / 4 : ℝ) * X
      else if X ≤ q ^ (3 : ℝ) then
        4 * q ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) + 4 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)
      else
        2 * q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by rw [fourDimNullScaleTerm]

@[simp]
theorem fourDimNullScaleTerm_zero_zero : fourDimNullScaleTerm 0 0 = 0 := by
  rw [fourDimNullScaleTerm_def]
  norm_num

/-- Nonnegativity of `fourDimNullScaleTerm q j` whenever `0 ≤ q`. -/
theorem fourDimNullScaleTerm_nonneg {q : ℝ} (hq : 0 ≤ q) (j : ℕ) :
    0 ≤ fourDimNullScaleTerm q j := by
  rw [fourDimNullScaleTerm_def]
  dsimp only
  split_ifs
  · positivity
  · positivity
  · positivity

private theorem rpow_two_mul_le_local {X p : ℝ} (hX : 0 ≤ X) (hp1 : p ≤ 1) :
    (2 * X) ^ p ≤ 2 * X ^ p := by
  rw [Real.mul_rpow (by norm_num) hX]
  have h2 : (2 : ℝ) ^ p ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1).trans_eq (Real.rpow_one 2)
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX p)

/-- Piecewise dyadic restriction bound at scale $j = \lfloor \log_2 |A| \rfloor$: for every
$A \subseteq F^3 \times F$ and $\|h(x)\| \le M\,\mathbf{1}_A(x)$,
$\|\widehat{h}\|_{L^2(P_4, d\sigma)} \le
M\,\mathrm{fourDimNullScaleTerm}(|F|, \lfloor\log_2 |A|\rfloor)$. -/
theorem paraboloidLpNorm_two_ffFourier_le_fourDimNullScaleTerm
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (A : Finset ((Fin 3 → F) × F)) {M : ℝ} (hM : 0 ≤ M)
    {h : (Fin 3 → F) × F → ℂ} (hh : ∀ x, ‖h x‖ ≤ if x ∈ A then M else 0) :
    paraboloidLpNorm 2 (ffFourier e h) ≤
      M * fourDimNullScaleTerm (Fintype.card F) (Nat.log 2 A.card) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set j := Nat.log 2 A.card
  set X : ℝ := (2 : ℝ) ^ j
  have hX_nn : 0 ≤ X := by positivity
  have hA_le : (A.card : ℝ) ≤ 2 * X := by
    have hle : A.card ≤ 2 * 2 ^ j := by
      simpa [pow_succ'] using (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) A.card).le
    simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hle
  have hc12 : (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)).trans
      (rpow_two_mul_le_local hX_nn (by norm_num))
  have hc34 : (A.card : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * X ^ (3 / 4 : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)).trans
      (rpow_two_mul_le_local hX_nn (by norm_num))
  rw [fourDimNullScaleTerm_def]
  change paraboloidLpNorm 2 (ffFourier e h) ≤ M *
    if X ≤ q ^ (2 : ℝ) then
      2 * X ^ (1 / 2 : ℝ) + 2 * q ^ (-3 / 4 : ℝ) * X
    else if X ≤ q ^ (3 : ℝ) then
      4 * q ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) + 4 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)
    else
      2 * q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)
  split_ifs with h1 h2
  · have hst := paraboloidLpNorm_two_ffFourier_le_add_ffLpNorm_one (m := 3) hF he h
    rw [show -((3 : ℕ) : ℝ) / 4 = -3 / 4 by norm_num] at hst
    have hh2 : ffLpNorm 2 h ≤ M * (2 * X ^ (1 / 2 : ℝ)) :=
      (ffLpNorm_le_of_support_bound (by norm_num) hM hh).trans
        (mul_le_mul_of_nonneg_left hc12 hM)
    have hh1 : ffLpNorm 1 h ≤ M * (2 * X) := by
      have h1' := ffLpNorm_le_of_support_bound (r := 1) (by norm_num) hM hh
      rw [div_one, Real.rpow_one] at h1'
      exact h1'.trans (mul_le_mul_of_nonneg_left hA_le hM)
    have hmul := mul_le_mul_of_nonneg_left hh1 (Real.rpow_nonneg hq_pos.le (-3 / 4 : ℝ))
    linarith
  · have hnull := paraboloidLpNorm_two_ffFourier_le_null_support hF he hM hh
    have hm1 : q ^ (1 / 4 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) ≤
        2 * q ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hc12 (Real.rpow_nonneg hq_pos.le (1 / 4 : ℝ))
      linarith
    have hm2 : q ^ (-1 / 4 : ℝ) * (A.card : ℝ) ^ (3 / 4 : ℝ) ≤
        2 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hc34 (Real.rpow_nonneg hq_pos.le (-1 / 4 : ℝ))
      linarith
    have hmid : 2 * M * (q ^ (1 / 4 : ℝ) * (A.card : ℝ) ^ (1 / 2 : ℝ) +
          q ^ (-1 / 4 : ℝ) * (A.card : ℝ) ^ (3 / 4 : ℝ)) ≤
        2 * M * (2 * q ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) +
          2 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by positivity)
    linarith
  · have hp := paraboloidLpNorm_two_ffFourier_le (m := 3) he h
    have hh2 : ffLpNorm 2 h ≤ M * (2 * X ^ (1 / 2 : ℝ)) :=
      (ffLpNorm_le_of_support_bound (by norm_num) hM hh).trans
        (mul_le_mul_of_nonneg_left hc12 hM)
    exact (hp.trans (mul_le_mul_of_nonneg_left hh2 (by positivity))).trans_eq (by ring)

end DyadicScale

/-! ### 2. Bourgain Level-Set Summation and Sharp `L^2 → L^3` Endpoint Theorem -/

section EndpointAssembly

private theorem geom_sum_rpow_le_local {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ d ∈ Finset.range N, ρ ^ d ≤ (1 - ρ)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hρ1)]
  linarith [geom_sum_mul ρ N, pow_nonneg hρ0 N]

private theorem sum_two_zpow_neg_le_of_le_local {S : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ k ∈ S, (2 : ℝ) ^ (-(k : ℤ)) ≤ B) :
    ∑ k ∈ S, (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * B := by
  by_cases hne : S.Nonempty
  · set k₀ := S.min' hne
    have hk₀ : k₀ ∈ S := Finset.min'_mem S hne
    set N := S.max' hne - k₀ + 1
    have hsub : S.image (· - k₀) ⊆ Finset.range N := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
      have hmin : k₀ ≤ k := Finset.min'_le S k hk
      have hmax : k ≤ S.max' hne := Finset.le_max' S k hk
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (· - k₀) S := fun a ha b hb hab ↦ by
      have ha' : k₀ ≤ a := Finset.min'_le S a ha
      have hb' : k₀ ≤ b := Finset.min'_le S b hb
      dsimp only at hab
      omega
    have hterm : ∀ k ∈ S,
        (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k₀ : ℤ)) * (1 / 2 : ℝ) ^ (k - k₀) := fun k hk ↦ by
      have hle : k₀ ≤ k := Finset.min'_le S k hk
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, one_div, ← inv_pow, ← inv_pow,
        ← pow_add, Nat.add_sub_of_le hle]
    calc ∑ k ∈ S, (2 : ℝ) ^ (-(k : ℤ))
        = (2 : ℝ) ^ (-(k₀ : ℤ)) * ∑ k ∈ S, (1 / 2 : ℝ) ^ (k - k₀) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl hterm
      _ = (2 : ℝ) ^ (-(k₀ : ℤ)) * ∑ d ∈ S.image (· - k₀), (1 / 2 : ℝ) ^ d := by
          rw [Finset.sum_image hinj]
      _ ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) * ∑ d ∈ Finset.range N, (1 / 2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
            (zpow_nonneg (by norm_num) _)
      _ ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) * (1 - (1 / 2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_rpow_le_local (by norm_num) (by norm_num) N)
            (zpow_nonneg (by norm_num) _)
      _ = 2 * (2 : ℝ) ^ (-(k₀ : ℤ)) := by ring
      _ ≤ 2 * B := by linarith [hS k₀ hk₀]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

private theorem sum_two_pow_rpow_le_of_le_local {S : Finset ℕ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hS : ∀ j ∈ S, (2 : ℝ) ^ j ≤ T) :
    ∑ j ∈ S, ((2 : ℝ) ^ j) ^ α ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * T ^ α := by
  have hρ0 : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
  have hρ1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  by_cases hne : S.Nonempty
  · set j₁ := S.max' hne
    have hj₁ : j₁ ∈ S := Finset.max'_mem S hne
    set N := j₁ - S.min' hne + 1
    have hsub : S.image (j₁ - ·) ⊆ Finset.range N := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      have hmin : S.min' hne ≤ j := Finset.min'_le S j hj
      have hmax : j ≤ j₁ := Finset.le_max' S j hj
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (j₁ - ·) S := fun a ha b hb hab ↦ by
      have ha' : a ≤ j₁ := Finset.le_max' S a ha
      have hb' : b ≤ j₁ := Finset.le_max' S b hb
      dsimp only at hab
      omega
    have hterm : ∀ j ∈ S,
        ((2 : ℝ) ^ j) ^ α = ((2 : ℝ) ^ j₁) ^ α * ((2 : ℝ) ^ (-α)) ^ (j₁ - j) := fun j hj ↦ by
      have hle : j ≤ j₁ := Finset.le_max' S j hj
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) j₁, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) (j₁ - j), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by norm_num)]
      congr 1
      rw [Nat.cast_sub hle]
      ring
    have hmax_le : ((2 : ℝ) ^ j₁) ^ α ≤ T ^ α :=
      Real.rpow_le_rpow (pow_nonneg (by norm_num) _) (hS j₁ hj₁) hα.le
    calc ∑ j ∈ S, ((2 : ℝ) ^ j) ^ α
        = ((2 : ℝ) ^ j₁) ^ α * ∑ j ∈ S, ((2 : ℝ) ^ (-α)) ^ (j₁ - j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl hterm
      _ = ((2 : ℝ) ^ j₁) ^ α * ∑ d ∈ S.image (j₁ - ·), ((2 : ℝ) ^ (-α)) ^ d := by
          rw [Finset.sum_image hinj]
      _ ≤ ((2 : ℝ) ^ j₁) ^ α * ∑ d ∈ Finset.range N, ((2 : ℝ) ^ (-α)) ^ d :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _)
            (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ ≤ ((2 : ℝ) ^ j₁) ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_rpow_le_local hρ0 hρ1 N)
            (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ ≤ T ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
          mul_le_mul_of_nonneg_right hmax_le (inv_nonneg.mpr (sub_pos.mpr hρ1).le)
      _ = (1 - (2 : ℝ) ^ (-α))⁻¹ * T ^ α := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hρ1).le) (Real.rpow_nonneg hT.le _)

private theorem sum_two_pow_rpow_le_of_ge_local {S : Finset ℕ} {β T : ℝ}
    (hβ : β < 0) (hT : 0 < T) (hS : ∀ j ∈ S, T ≤ (2 : ℝ) ^ j) :
    ∑ j ∈ S, ((2 : ℝ) ^ j) ^ β ≤ (1 - (2 : ℝ) ^ β)⁻¹ * T ^ β := by
  have hρ0 : 0 ≤ (2 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hρ1 : (2 : ℝ) ^ β < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  by_cases hne : S.Nonempty
  · set j₀ := S.min' hne
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hne
    set N := S.max' hne - j₀ + 1
    have hsub : S.image (· - j₀) ⊆ Finset.range N := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      have hmin : j₀ ≤ j := Finset.min'_le S j hj
      have hmax : j ≤ S.max' hne := Finset.le_max' S j hj
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (· - j₀) S := fun a ha b hb hab ↦ by
      have ha' : j₀ ≤ a := Finset.min'_le S a ha
      have hb' : j₀ ≤ b := Finset.min'_le S b hb
      dsimp only at hab
      omega
    have hterm : ∀ j ∈ S,
        ((2 : ℝ) ^ j) ^ β = ((2 : ℝ) ^ j₀) ^ β * ((2 : ℝ) ^ β) ^ (j - j₀) := fun j hj ↦ by
      have hle : j₀ ≤ j := Finset.min'_le S j hj
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) j₀, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ β) (j - j₀), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by norm_num)]
      congr 1
      rw [Nat.cast_sub hle]
      ring
    have hmin_le : ((2 : ℝ) ^ j₀) ^ β ≤ T ^ β :=
      Real.rpow_le_rpow_of_nonpos hT (hS j₀ hj₀) hβ.le
    calc ∑ j ∈ S, ((2 : ℝ) ^ j) ^ β
        = ((2 : ℝ) ^ j₀) ^ β * ∑ j ∈ S, ((2 : ℝ) ^ β) ^ (j - j₀) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl hterm
      _ = ((2 : ℝ) ^ j₀) ^ β * ∑ d ∈ S.image (· - j₀), ((2 : ℝ) ^ β) ^ d := by
          rw [Finset.sum_image hinj]
      _ ≤ ((2 : ℝ) ^ j₀) ^ β * ∑ d ∈ Finset.range N, ((2 : ℝ) ^ β) ^ d :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _)
            (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ ≤ ((2 : ℝ) ^ j₀) ^ β * (1 - (2 : ℝ) ^ β)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_rpow_le_local hρ0 hρ1 N)
            (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ ≤ T ^ β * (1 - (2 : ℝ) ^ β)⁻¹ :=
          mul_le_mul_of_nonneg_right hmin_le (inv_nonneg.mpr (sub_pos.mpr hρ1).le)
      _ = (1 - (2 : ℝ) ^ β)⁻¹ * T ^ β := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hρ1).le) (Real.rpow_nonneg hT.le _)

private theorem paraboloidLpNorm_two_ffFourier_le_ffLpNorm_one_local
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤ ffLpNorm 1 g := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ ξ : (Fin m → F) × F, ‖ffFourier e g ξ‖ ≤ ffLpNorm 1 g := fun ξ ↦ by
    rw [ffFourier_def, ffLpNorm_one]
    calc ‖∑ x : (Fin m → F) × F, g x * e (-(dotProdExt x ξ))‖
        ≤ ∑ x : (Fin m → F) × F, ‖g x * e (-(dotProdExt x ξ))‖ := norm_sum_le _ _
      _ = ∑ x : (Fin m → F) × F, ‖g x‖ :=
          Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_addChar_eq_one, mul_one]
  have hsq : paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤ ffLpNorm 1 g ^ 2 := by
    rw [paraboloidLpNorm_two_sq]
    calc (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ ξ ∈ paraboloid F m, ‖ffFourier e g ξ‖ ^ 2
        ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ _ξ ∈ paraboloid F m, ffLpNorm 1 g ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ξ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt ξ) 2)
            (Real.rpow_nonneg hcard_pos.le _)
      _ = (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
            ((Fintype.card F : ℝ) ^ (m : ℝ) * ffLpNorm 1 g ^ 2) := by
          rw [Finset.sum_const, card_paraboloid, nsmul_eq_mul, Nat.cast_pow, Real.rpow_natCast]
      _ = ffLpNorm 1 g ^ 2 := by
          rw [← mul_assoc, ← Real.rpow_add hcard_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  nlinarith [paraboloidLpNorm_nonneg 2 (ffFourier e g), ffLpNorm_nonneg 1 g]

private theorem paraboloidLpNorm_two_ffFourier_le_of_dyadic_scale_local
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (e : AddChar F ℂ) {s : ℝ} (hs : 0 < s) (Ψ : ℕ → ℝ) (hΨ_nn : ∀ j, 0 ≤ Ψ j)
    {C_res : ℝ}
    (hC_res : 1 + ∑ j ∈ Finset.range (Nat.log 2 (Fintype.card F ^ (m + 1)) + 1),
        4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j ≤ C_res)
    (hpiece : ∀ (A : Finset ((Fin m → F) × F)) (M : ℝ) (h : (Fin m → F) × F → ℂ),
      0 ≤ M → (∀ x, ‖h x‖ ≤ if x ∈ A then M else 0) →
      paraboloidLpNorm 2 (ffFourier e h) ≤ M * Ψ (Nat.log 2 A.card))
    (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤ C_res * ffLpNorm s g := by
  classical
  by_cases hg0 : g = 0
  · subst hg0
    have hf0 : ffFourier e (0 : (Fin m → F) × F → ℂ) = 0 := by
      ext ξ
      simp
    rw [hf0, paraboloidLpNorm_zero (by norm_num), ffLpNorm_zero hs.ne', mul_zero]
  have hng_pos : 0 < ffLpNorm s g :=
    lt_of_le_of_ne (ffLpNorm_nonneg s g)
      (Ne.symm (mt (ffLpNorm_eq_zero_iff hs g).mp hg0))
  set f : (Fin m → F) × F → ℂ := ((ffLpNorm s g)⁻¹ : ℂ) • g
  have hnf : ffLpNorm s f = 1 := by
    rw [ffLpNorm_smul hs, norm_inv, Complex.norm_real, Real.norm_of_nonneg hng_pos.le,
      inv_mul_cancel₀ hng_pos.ne']
  have hf_le1 : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ hnf ▸ norm_le_ffLpNorm hs f x
  set K : ℕ := Nat.log 2 (Fintype.card F ^ (m + 1)) + 1
  let A : ℕ → Finset ((Fin m → F) × F) := fun k ↦
    Finset.univ.filter fun x ↦
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖f x‖ ∧ ‖f x‖ ≤ (2 : ℝ) ^ (-(k : ℤ))
  let piece : ℕ → (Fin m → F) × F → ℂ := fun k x ↦ if x ∈ A k then f x else 0
  let tail : (Fin m → F) × F → ℂ := fun x ↦
    if ‖f x‖ ≤ (2 : ℝ) ^ (-(K : ℤ)) then f x else 0
  have hdecomp : f = (∑ k ∈ Finset.range K, piece k) + tail := by
    ext x
    rw [Pi.add_apply, Finset.sum_apply]
    by_cases hx : ‖f x‖ ≤ (2 : ℝ) ^ (-(K : ℤ))
    · have htail : tail x = f x := ite_eq_left_iff.mpr fun h ↦ absurd hx h
      have hsum0 : ∑ k ∈ Finset.range K, piece k x = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : k + 1 ≤ K := Finset.mem_range.mp hk
        have hpow_le : (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk1)
        have hnot : x ∉ A k := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro hlt
          exfalso
          linarith
        exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot
      rw [htail, hsum0, zero_add]
    · have htail : tail x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hx
      have hgt : (2 : ℝ) ^ (-(K : ℤ)) < ‖f x‖ := lt_of_not_ge hx
      have hK_eq : (-((K - 1 + 1 : ℕ) : ℤ)) = -(K : ℤ) := by omega
      have hgt' : (2 : ℝ) ^ (-((K - 1 + 1 : ℕ) : ℤ)) < ‖f x‖ := by
        rw [hK_eq]
        exact hgt
      have hex : ∃ j : ℕ, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) < ‖f x‖ := ⟨K - 1, hgt'⟩
      let k₀ := Nat.find hex
      have hk₀_lt : k₀ < K := by
        have hle : k₀ ≤ K - 1 := Nat.find_min' hex hgt'
        omega
      have hk₀_lo : (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℤ)) < ‖f x‖ := Nat.find_spec hex
      have hk₀_hi : ‖f x‖ ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) := by
        cases hk : k₀ with
        | zero => simpa using hf_le1 x
        | succ j => exact not_lt.mp (Nat.find_min hex (show j < k₀ by omega))
      have huniq : ∀ k, x ∈ A k ↔ k = k₀ := fun k ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨_hlo, _hhi⟩ ↦ by_contra fun hne ↦ ?_,
          fun h ↦ h ▸ ⟨hk₀_lo, hk₀_hi⟩⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt_k
        · have : (2 : ℝ) ^ (-(k₀ : ℤ)) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlt)
          linarith
        · have : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hgt_k)
          linarith
      have hsum_k₀ : ∑ k ∈ Finset.range K, piece k x = f x := by
        rw [Finset.sum_eq_single k₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd ((huniq k₀).mpr rfl) h
        · intro k _ hk
          exact ite_eq_right_iff.mpr fun hmem ↦ absurd ((huniq k).mp hmem) hk
        · intro hk
          exact absurd (Finset.mem_range.mpr hk₀_lt) hk
      rw [hsum_k₀, htail, add_zero]
  have htail_le : paraboloidLpNorm 2 (ffFourier e tail) ≤ 1 := by
    refine (paraboloidLpNorm_two_ffFourier_le_ffLpNorm_one_local e tail).trans ?_
    rw [ffLpNorm_one]
    calc ∑ x : (Fin m → F) × F, ‖tail x‖
        ≤ ∑ _x : (Fin m → F) × F, (2 : ℝ) ^ (-(K : ℤ)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          dsimp only [tail]
          split_ifs with h
          · exact h
          · rw [norm_zero]
            exact zpow_nonneg (by norm_num) _
      _ = ((Fintype.card F ^ (m + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, pow_succ, nsmul_eq_mul]
      _ ≤ 1 := by
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
          exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).le
  have hpiece_empty : ∀ k, ¬ (A k).Nonempty →
      paraboloidLpNorm 2 (ffFourier e (piece k)) = 0 := fun k hne ↦ by
    have hemp : A k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hp0 : piece k = 0 := by
      ext x
      simp [piece, hemp]
    have hf0 : ffFourier e (0 : (Fin m → F) × F → ℂ) = 0 := by
      ext ξ
      simp
    rw [hp0, hf0, paraboloidLpNorm_zero (by norm_num)]
  have hmaps : ∀ k ∈ (Finset.range K).filter (fun k ↦ (A k).Nonempty),
      Nat.log 2 (A k).card ∈ Finset.range K := fun k _ ↦ by
    have hcard_le : (A k).card ≤ Fintype.card F ^ (m + 1) := by
      calc (A k).card ≤ Fintype.card ((Fin m → F) × F) := Finset.card_le_univ _
        _ = Fintype.card F ^ (m + 1) := by simp [Fintype.card_prod, pow_succ]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hcard_le))
  have hfib_sum :
      ∑ k ∈ Finset.range K, paraboloidLpNorm 2 (ffFourier e (piece k)) =
        ∑ j ∈ Finset.range K,
          ∑ k ∈ ((Finset.range K).filter (fun k ↦ (A k).Nonempty)).filter
              (fun k ↦ Nat.log 2 (A k).card = j),
            paraboloidLpNorm 2 (ffFourier e (piece k)) := by
    have hfilt : ∑ k ∈ Finset.range K, paraboloidLpNorm 2 (ffFourier e (piece k)) =
        ∑ k ∈ (Finset.range K).filter (fun k ↦ (A k).Nonempty),
          paraboloidLpNorm 2 (ffFourier e (piece k)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hne : (A k).Nonempty
      · exact (ite_eq_left_iff.mpr fun h ↦ absurd hne h).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hpiece_empty k hne]
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hgroup_le : ∀ j ∈ Finset.range K,
      ∑ k ∈ ((Finset.range K).filter (fun k ↦ (A k).Nonempty)).filter
          (fun k ↦ Nat.log 2 (A k).card = j),
        paraboloidLpNorm 2 (ffFourier e (piece k)) ≤
          4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j := by
    intro j _
    set Sj := ((Finset.range K).filter (fun k ↦ (A k).Nonempty)).filter
      (fun k ↦ Nat.log 2 (A k).card = j)
    have hk_bound : ∀ k ∈ Sj, (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * ((2 : ℝ) ^ j) ^ (-(1 / s)) := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hne : (A k).Nonempty := (Finset.mem_filter.mp hk_mem.1).2
      have hj_eq : Nat.log 2 (A k).card = j := hk_mem.2
      have h2j_le : (2 : ℝ) ^ j ≤ ((A k).card : ℝ) := by
        rw [← hj_eq]
        exact_mod_cast Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hne)
      have hcheb : ((A k).card : ℝ) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s ≤ 1 := by
        calc ((A k).card : ℝ) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s
            = ∑ _x ∈ A k, ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ A k, ‖f x‖ ^ s := Finset.sum_le_sum fun x hx ↦
              Real.rpow_le_rpow (zpow_nonneg (by norm_num) _)
                (Finset.mem_filter.mp hx).2.1.le hs.le
          _ ≤ ∑ x : (Fin m → F) × F, ‖f x‖ ^ s :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) s
          _ = 1 := by rw [← ffLpNorm_rpow hs.ne' f, hnf, Real.one_rpow]
      have h2j_cheb : (2 : ℝ) ^ j * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s ≤ 1 :=
        (mul_le_mul_of_nonneg_right h2j_le (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _)).trans
          hcheb
      have hrpow_le :
          ((2 : ℝ) ^ j) ^ (1 / s) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 := by
        have h1 := Real.rpow_le_rpow (by positivity) h2j_cheb (one_div_pos.mpr hs).le
        rw [Real.one_rpow, Real.mul_rpow (pow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _),
          ← Real.rpow_mul (zpow_nonneg (by norm_num) _), mul_one_div_cancel hs.ne',
          Real.rpow_one] at h1
        exact h1
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
      have hk1_le : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ ((2 : ℝ) ^ j) ^ (-(1 / s)) := by
        rw [Real.rpow_neg h2j_pos.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos h2j_pos _),
          mul_comm]
        exact hrpow_le
      have hdouble : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ']
        field_simp
      linarith
    have hterm_le : ∀ k ∈ Sj,
        paraboloidLpNorm 2 (ffFourier e (piece k)) ≤ (2 : ℝ) ^ (-(k : ℤ)) * Ψ j := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hj_eq : Nat.log 2 (A k).card = j := hk_mem.2
      have hbound : ∀ x, ‖piece k x‖ ≤ if x ∈ A k then (2 : ℝ) ^ (-(k : ℤ)) else 0 := fun x ↦ by
        dsimp only [piece]
        split_ifs with hx
        · exact (Finset.mem_filter.mp hx).2.2
        · rw [norm_zero]
      have hp := hpiece (A k) ((2 : ℝ) ^ (-(k : ℤ))) (piece k) (zpow_nonneg (by norm_num) _) hbound
      rwa [hj_eq] at hp
    calc ∑ k ∈ Sj, paraboloidLpNorm 2 (ffFourier e (piece k))
        ≤ ∑ k ∈ Sj, (2 : ℝ) ^ (-(k : ℤ)) * Ψ j := Finset.sum_le_sum hterm_le
      _ = (∑ k ∈ Sj, (2 : ℝ) ^ (-(k : ℤ))) * Ψ j := by rw [← Finset.sum_mul]
      _ ≤ (2 * (2 * ((2 : ℝ) ^ j) ^ (-(1 / s)))) * Ψ j :=
          mul_le_mul_of_nonneg_right
            (sum_two_zpow_neg_le_of_le_local (by positivity) hk_bound) (hΨ_nn j)
      _ = 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j := by ring
  have hf_bound : paraboloidLpNorm 2 (ffFourier e f) ≤ C_res := by
    have hff : ffFourier e f = (∑ k ∈ Finset.range K, ffFourier e (piece k)) +
        ffFourier e tail := by
      ext ξ
      rw [hdecomp, ffFourier_add, ffFourier_sum, Pi.add_apply, Finset.sum_apply]
    calc paraboloidLpNorm 2 (ffFourier e f)
        ≤ paraboloidLpNorm 2 (∑ k ∈ Finset.range K, ffFourier e (piece k)) +
            paraboloidLpNorm 2 (ffFourier e tail) := by
          rw [hff]
          exact paraboloidLpNorm_two_add_le _ _
      _ ≤ (∑ k ∈ Finset.range K, paraboloidLpNorm 2 (ffFourier e (piece k))) + 1 :=
          add_le_add (paraboloidLpNorm_two_sum_le _ _) htail_le
      _ = 1 + ∑ j ∈ Finset.range K,
            ∑ k ∈ ((Finset.range K).filter (fun k ↦ (A k).Nonempty)).filter
                (fun k ↦ Nat.log 2 (A k).card = j),
              paraboloidLpNorm 2 (ffFourier e (piece k)) := by rw [hfib_sum, add_comm]
      _ ≤ 1 + ∑ j ∈ Finset.range K, 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j :=
          add_le_add le_rfl (Finset.sum_le_sum hgroup_le)
      _ ≤ C_res := hC_res
  let c : ℂ := ((ffLpNorm s g : ℝ) : ℂ)
  have hg_eq : g = c • f := by
    ext x
    simp only [c, f, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hng_pos.ne', Complex.ofReal_one, one_mul]
  have hnorm_g : paraboloidLpNorm 2 (ffFourier e g) =
      ffLpNorm s g * paraboloidLpNorm 2 (ffFourier e f) := by
    have hff_smul : ffFourier e (c • f) = c • ffFourier e f := by
      ext ξ
      exact ffFourier_smul e c f ξ
    conv_lhs => rw [hg_eq, hff_smul]
    rw [paraboloidLpNorm_two_smul]
    simp only [c, Complex.norm_real, Real.norm_of_nonneg hng_pos.le]
  rw [hnorm_g, mul_comm]
  exact mul_le_mul_of_nonneg_right hf_bound hng_pos.le

/-- Uniform geometric-series bound on `fourDimNullScaleTerm q` weighted by $(2^j)^{-2/3}$ for all
$q \ge 1$ and every finite range `K`. -/
theorem sum_fourDimNullScaleTerm_le {q : ℝ} (hq1 : 1 ≤ q) (K : ℕ) :
    1 + ∑ j ∈ Finset.range K,
        4 * ((2 : ℝ) ^ j) ^ (-(1 / (3 / 2 : ℝ))) * fourDimNullScaleTerm q j ≤
      1 + 32 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ +
        8 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ +
        16 * (1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)))⁻¹ := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hd6 : 0 < 1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hd3 : 0 < 1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have _hd12 : 0 < 1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  set J₁ := (Finset.range K).filter fun j ↦ (2 : ℝ) ^ j ≤ q ^ (2 : ℝ)
  set J₂ := (Finset.range K).filter fun j ↦ ¬ (2 : ℝ) ^ j ≤ q ^ (2 : ℝ) ∧
    (2 : ℝ) ^ j ≤ q ^ (3 : ℝ)
  set J₃ := (Finset.range K).filter fun j ↦ ¬ (2 : ℝ) ^ j ≤ q ^ (2 : ℝ) ∧
    ¬ (2 : ℝ) ^ j ≤ q ^ (3 : ℝ)
  let t₁ : ℕ → ℝ := fun j ↦
    8 * ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ)) + 8 * q ^ (-3 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ)
  let t₂ : ℕ → ℝ := fun j ↦
    16 * q ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ)) +
      16 * q ^ (-1 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 12 : ℝ)
  let t₃ : ℕ → ℝ := fun j ↦ 8 * q ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ))
  have hterm_le : ∀ j ∈ Finset.range K,
      4 * ((2 : ℝ) ^ j) ^ (-(1 / (3 / 2 : ℝ))) * fourDimNullScaleTerm q j ≤
        (if j ∈ J₁ then t₁ j else 0) + (if j ∈ J₂ then t₂ j else 0) +
          (if j ∈ J₃ then t₃ j else 0) := by
    intro j hj
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
    rw [show -(1 / (3 / 2 : ℝ)) = -(2 / 3 : ℝ) by norm_num, fourDimNullScaleTerm_def]
    dsimp only
    have ha12 : ((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) =
        ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_add h2j_pos]
      norm_num
    by_cases h1 : (2 : ℝ) ^ j ≤ q ^ (2 : ℝ)
    · have hj1 : j ∈ J₁ := Finset.mem_filter.mpr ⟨hj, h1⟩
      have hj2 : j ∉ J₂ := fun h ↦ (Finset.mem_filter.mp h).2.1 h1
      have hj3 : j ∉ J₃ := fun h ↦ (Finset.mem_filter.mp h).2.1 h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd hj1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj2, ite_eq_right_iff.mpr fun h ↦ absurd h hj3,
        add_zero, add_zero]
      dsimp only [t₁]
      have hb : ((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ j) =
          ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) := by
        nth_rw 2 [← Real.rpow_one ((2 : ℝ) ^ j)]
        rw [← Real.rpow_add h2j_pos]
        norm_num
      calc 4 * ((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) *
              (2 * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) + 2 * q ^ (-3 / 4 : ℝ) * (2 : ℝ) ^ j)
          = 8 * (((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) +
              8 * q ^ (-3 / 4 : ℝ) * (((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ j) := by ring
        _ = 8 * ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ)) +
              8 * q ^ (-3 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) := by rw [ha12, hb]
        _ ≤ _ := le_rfl
    · by_cases h2 : (2 : ℝ) ^ j ≤ q ^ (3 : ℝ)
      · have hj1 : j ∉ J₁ := fun h ↦ h1 (Finset.mem_filter.mp h).2
        have hj2 : j ∈ J₂ := Finset.mem_filter.mpr ⟨hj, h1, h2⟩
        have hj3 : j ∉ J₃ := fun h ↦ (Finset.mem_filter.mp h).2.2 h2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj1, ite_eq_left_iff.mpr fun h ↦ absurd hj2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj3, zero_add, add_zero]
        dsimp only [t₂]
        have hb : ((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ) =
            ((2 : ℝ) ^ j) ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_add h2j_pos]
          norm_num
        calc 4 * ((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) *
                (4 * q ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) +
                  4 * q ^ (-1 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ))
            = 16 * q ^ (1 / 4 : ℝ) *
                (((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) +
                16 * q ^ (-1 / 4 : ℝ) *
                  (((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ)) := by ring
          _ = _ := by rw [ha12, hb]
          _ ≤ _ := le_rfl
      · have hj1 : j ∉ J₁ := fun h ↦ h1 (Finset.mem_filter.mp h).2
        have hj2 : j ∉ J₂ := fun h ↦ h2 (Finset.mem_filter.mp h).2.2
        have hj3 : j ∈ J₃ := Finset.mem_filter.mpr ⟨hj, h1, h2⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj1, ite_eq_right_iff.mpr fun h ↦ absurd h hj2,
          ite_eq_left_iff.mpr fun h ↦ absurd hj3 h, zero_add, zero_add]
        dsimp only [t₃]
        calc 4 * ((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) *
                (2 * q ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ))
            = 8 * q ^ (1 / 2 : ℝ) *
                (((2 : ℝ) ^ j) ^ (-(2 / 3 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [ha12]
          _ ≤ _ := le_rfl
  have hsumJ₁ : ∑ j ∈ J₁, t₁ j ≤
      8 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ +
        8 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ := by
    dsimp only [t₁]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have ha : ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
      simpa using sum_two_pow_rpow_le_of_ge_local (S := J₁) (β := -(1 / 6 : ℝ)) (T := 1)
        (by norm_num) one_pos fun j _ ↦ one_le_pow₀ (by norm_num)
    have hb : ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) ≤
        (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ * q ^ (2 / 3 : ℝ) := by
      have h := sum_two_pow_rpow_le_of_le_local (S := J₁) (α := 1 / 3) (T := q ^ (2 : ℝ))
        (by norm_num) (by positivity) fun j hj ↦ (Finset.mem_filter.mp hj).2
      rw [← Real.rpow_mul hq_pos.le, show (2 : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at h
      exact h
    have hq_le1 : q ^ (-3 / 4 : ℝ) * q ^ (2 / 3 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hq_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
    have hb_mul : 8 * q ^ (-3 / 4 : ℝ) * ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ) ≤
        8 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ := by
      calc 8 * q ^ (-3 / 4 : ℝ) * ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (1 / 3 : ℝ)
          ≤ 8 * q ^ (-3 / 4 : ℝ) * ((1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ * q ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 8 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ *
              (q ^ (-3 / 4 : ℝ) * q ^ (2 / 3 : ℝ)) := by ring
        _ ≤ 8 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hq_le1 (by positivity)
        _ = 8 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ := mul_one _
    linarith [mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 8)]
  have hsumJ₂ : ∑ j ∈ J₂, t₂ j ≤
      16 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ +
        16 * (1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)))⁻¹ := by
    dsimp only [t₂]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have ha : ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * q ^ (-1 / 3 : ℝ) := by
      have h := sum_two_pow_rpow_le_of_ge_local (S := J₂) (β := -(1 / 6 : ℝ)) (T := q ^ (2 : ℝ))
        (by norm_num) (by positivity) fun j hj ↦ (not_le.mp (Finset.mem_filter.mp hj).2.1).le
      rw [← Real.rpow_mul hq_pos.le, show (2 : ℝ) * (-(1 / 6 : ℝ)) = -1 / 3 by norm_num] at h
      exact h
    have hqa_le1 : q ^ (1 / 4 : ℝ) * q ^ (-1 / 3 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hq_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
    have ha_mul : 16 * q ^ (1 / 4 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ)) ≤
        16 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
      calc 16 * q ^ (1 / 4 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ))
          ≤ 16 * q ^ (1 / 4 : ℝ) * ((1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * q ^ (-1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left ha (by positivity)
        _ = 16 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ *
              (q ^ (1 / 4 : ℝ) * q ^ (-1 / 3 : ℝ)) := by ring
        _ ≤ 16 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hqa_le1 (by positivity)
        _ = 16 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := mul_one _
    have hb : ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (1 / 12 : ℝ) ≤
        (1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)))⁻¹ * q ^ (1 / 4 : ℝ) := by
      have h := sum_two_pow_rpow_le_of_le_local (S := J₂) (α := 1 / 12) (T := q ^ (3 : ℝ))
        (by norm_num) (by positivity) fun j hj ↦ (Finset.mem_filter.mp hj).2.2
      rw [← Real.rpow_mul hq_pos.le, show (3 : ℝ) * (1 / 12 : ℝ) = 1 / 4 by norm_num] at h
      exact h
    have hb_mul : 16 * q ^ (-1 / 4 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (1 / 12 : ℝ) ≤
        16 * (1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)))⁻¹ := by
      calc 16 * q ^ (-1 / 4 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (1 / 12 : ℝ)
          ≤ 16 * q ^ (-1 / 4 : ℝ) * ((1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)))⁻¹ * q ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 16 * (1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)))⁻¹ *
              (q ^ (-1 / 4 : ℝ) * q ^ (1 / 4 : ℝ)) := by ring
        _ = 16 * (1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)))⁻¹ := by
            rw [← Real.rpow_add hq_pos, show (-1 / 4 : ℝ) + 1 / 4 = 0 by norm_num,
              Real.rpow_zero, mul_one]
    linarith
  have hsumJ₃ : ∑ j ∈ J₃, t₃ j ≤ 8 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
    dsimp only [t₃]
    rw [← Finset.mul_sum]
    have ha : ∑ j ∈ J₃, ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * q ^ (-1 / 2 : ℝ) := by
      have h := sum_two_pow_rpow_le_of_ge_local (S := J₃) (β := -(1 / 6 : ℝ)) (T := q ^ (3 : ℝ))
        (by norm_num) (by positivity) fun j hj ↦ (not_le.mp (Finset.mem_filter.mp hj).2.2).le
      rw [← Real.rpow_mul hq_pos.le, show (3 : ℝ) * (-(1 / 6 : ℝ)) = -1 / 2 by norm_num] at h
      exact h
    calc 8 * q ^ (1 / 2 : ℝ) * ∑ j ∈ J₃, ((2 : ℝ) ^ j) ^ (-(1 / 6 : ℝ))
        ≤ 8 * q ^ (1 / 2 : ℝ) * ((1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * q ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 8 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ * (q ^ (1 / 2 : ℝ) * q ^ (-1 / 2 : ℝ)) := by
          ring
      _ = 8 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ := by
          rw [← Real.rpow_add hq_pos, show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num,
            Real.rpow_zero, mul_one]
  have hsplit : ∑ j ∈ Finset.range K,
      4 * ((2 : ℝ) ^ j) ^ (-(1 / (3 / 2 : ℝ))) * fourDimNullScaleTerm q j ≤
        (∑ j ∈ J₁, t₁ j) + (∑ j ∈ J₂, t₂ j) + (∑ j ∈ J₃, t₃ j) := by
    calc ∑ j ∈ Finset.range K,
          4 * ((2 : ℝ) ^ j) ^ (-(1 / (3 / 2 : ℝ))) * fourDimNullScaleTerm q j
        ≤ ∑ j ∈ Finset.range K, ((if j ∈ J₁ then t₁ j else 0) +
            (if j ∈ J₂ then t₂ j else 0) + (if j ∈ J₃ then t₃ j else 0)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ j ∈ Finset.range K, if j ∈ J₁ then t₁ j else 0) +
            (∑ j ∈ Finset.range K, if j ∈ J₂ then t₂ j else 0) +
            (∑ j ∈ Finset.range K, if j ∈ J₃ then t₃ j else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ j ∈ J₁, t₁ j) + (∑ j ∈ J₂, t₂ j) + (∑ j ∈ J₃, t₃ j) := by
          rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
            Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  linarith

/-- **Sharp four-dimensional paraboloid Fourier extension theorem (`L^2(P_4, dσ) → L^3(F^4)`)**:
there exists an explicit field-independent constant $C > 0$ such that for every finite field $F$ of
characteristic $\neq 2$, every primitive additive character $e : F \to \mathbb{C}^\times$, and
every $f : F^3 \times F \to \mathbb{C}$,
$$\|(f\,d\sigma)^\vee\|_{L^3(F^3 \times F)} \le C\,\|f\|_{L^2(P_4, d\sigma)}.$$ -/
theorem paraboloidExt_dim_four_three_le :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin 3 → F) × F → ℂ,
        ffLpNorm 3 (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f := by
  let C : ℝ :=
    1 + 32 * (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ +
      8 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))⁻¹ +
      16 * (1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)))⁻¹
  have hd6 : 0 < 1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hd3 : 0 < 1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have _hd12 : 0 < 1 - (2 : ℝ) ^ (-(1 / 12 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  have hconj : (3 : ℝ).HolderConjugate (3 / 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by norm_num, by norm_num⟩
  refine ⟨C, hC_pos, fun {F} _ _ _ hF {e} he ↦
    (paraboloidExt_bound_iff_ffFourier_bound e hconj hC_pos.le).mpr fun g ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hq_nn : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  exact paraboloidLpNorm_two_ffFourier_le_of_dyadic_scale_local e (s := 3 / 2) (by norm_num)
    (fourDimNullScaleTerm (Fintype.card F)) (fourDimNullScaleTerm_nonneg hq_nn)
    (sum_fourDimNullScaleTerm_le hq1 _)
    (fun A M h hM hh ↦ paraboloidLpNorm_two_ffFourier_le_fourDimNullScaleTerm hF he A hM hh) g

end EndpointAssembly

/-! ### 3. Concrete Endpoint Example over `ZMod 3` -/

section Examples

private theorem zmod3_ringChar_ne_two_p4d : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

example :
    ∃ C > (0 : ℝ), ∃ f : (Fin 3 → ZMod 3) × ZMod 3 → ℂ,
      paraboloidLpNorm 2 f = 1 ∧
      0 < ffLpNorm 3 (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ∧
      ffLpNorm 3 (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤ C * paraboloidLpNorm 2 f := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_dim_four_three_le
  let f : (Fin 3 → ZMod 3) × ZMod 3 → ℂ := fun _ ↦ 1
  have hf_norm : paraboloidLpNorm 2 f = 1 := by
    have hsq : paraboloidLpNorm 2 f ^ 2 = 1 := by
      rw [paraboloidLpNorm_two_sq]
      simp only [f, norm_one, one_pow, Finset.sum_const, card_paraboloid, nsmul_eq_mul, mul_one,
        ZMod.card]
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num,
        show ((3 ^ 3 : ℕ) : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      norm_num
    nlinarith [paraboloidLpNorm_nonneg 2 f]
  have hext0 : paraboloidExt (ZMod.stdAddChar (N := 3)) f 0 = 1 := by
    rw [paraboloidExt_def, sum_paraboloid]
    simp only [f, dotProdExt_zero_left, AddChar.map_zero_eq_one, mul_one, Finset.sum_const,
      ZMod.card, nsmul_eq_mul]
    norm_num
  have hpos : 0 < ffLpNorm 3 (paraboloidExt (ZMod.stdAddChar (N := 3)) f) := by
    have hle := norm_le_ffLpNorm (by norm_num : (0 : ℝ) < 3)
      (paraboloidExt (ZMod.stdAddChar (N := 3)) f) 0
    rw [hext0, norm_one] at hle
    linarith
  have hinst := @hbound (ZMod 3) (@ZMod.instField 3 ⟨Nat.prime_three⟩) inferInstance inferInstance
    zmod3_ringChar_ne_two_p4d _ (ZMod.isPrimitive_stdAddChar 3) f
  exact ⟨C, hC, f, hf_norm, hpos, hinst⟩

end Examples

end PaperLib.FiniteFieldRestriction
