/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite Products of Perturbed Idempotents in Banach Rings and Matrices

This module develops convergence and annihilator-preservation theory for left-to-right and
right-to-left infinite products `∏ (Y + Δᵢ)` of exponentially decaying perturbations of an
idempotent element `Y` (`Y * Y = Y`) in any complete normed ring (`NormedRing A`,
`CompleteSpace A`), together with specializations to square matrices under the `ℓ^∞` operator norm
(`Matrix.Norms.Operator`) and concrete `2 × 2` real matrix witnesses:

1. **Left-to-right and right-to-left partial products** (`prodIdemLeft`, `prodIdemRight`):
   0-indexed recursive definitions with `@[simp]` evaluation rules and bridges to `List.prod` and
   `MulOpposite`.
2. **General geometric-decay convergence** (`tendsto_prodIdemLeft_of_norm_le`,
   `tendsto_prodIdemRight_of_norm_le`): if `IsIdempotentElem Y`, `0 ≤ q < 1`, `0 ≤ ε`,
   `‖Δ i‖ ≤ ε * q ^ (i + 1)`, and `2 * ε * ‖Y‖ * q ^ 2 ≤ 1 - q`, then the partial products
   converge to `X` satisfying `‖X - Y‖ ≤ 2 * ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2)`,
   `X * Y = X` (respectively `Y * X = X`), and annihilator preservation `Y * z = 0 → X * z = 0`
   (respectively `z * Y = 0 → z * X = 0`).
3. **Dyadic `q = 1 / 2` specialization** (`tendsto_prodIdemLeft_half`,
   `tendsto_prodIdemRight_half`): recovers the sharp bound `‖X - Y‖ ≤ 2 * ε * (‖Y‖ + ‖Y‖ ^ 2)`
   under `‖Δ i‖ ≤ ε / 2 ^ (i + 1)` and `ε * ‖Y‖ ≤ 1 / 2`.
4. **Matrix specializations** (`Matrix.tendsto_prodIdemLeft_of_norm_le`,
   `Matrix.tendsto_prodIdemLeft_half`, `Matrix.tendsto_prodIdemRight_of_norm_le`,
   `Matrix.tendsto_prodIdemRight_half`): over any complete nontrivially normed field with
   `Matrix.Norms.Operator`, including kernel inclusion `LinearMap.ker Y.mulVecLin ≤
   LinearMap.ker X.mulVecLin` and row-annihilator preservation `v ᵥ* Z = 0 → v ᵥ* X = 0`.
5. **Non-vacuity and sharpness witnesses on `Matrix (Fin 2) (Fin 2) ℝ`**: positive convergence with
   `X ≠ Y` and nontrivial kernel (`Matrix.exists_prodIdemLeft_limit_ne_finTwo`), zero-idempotent
   convergence (`Matrix.tendsto_prodIdemLeft_zero_finTwo`), and divergence when idempotency or
   summability is dropped (`Matrix.exists_not_tendsto_prodIdemLeft_not_isIdempotentElem`,
   `Matrix.exists_not_tendsto_prodIdemLeft_not_summable`).

## Main declarations

* `prodIdemLeft`, `prodIdemLeft_def`, `prodIdemLeft_zero`, `prodIdemLeft_succ`,
  `prodIdemLeft_eq_list_prod`, `prodIdemLeft_zero_perturbation`,
  `prodIdemLeft_zero_perturbation_of_isIdempotentElem`.
* `prodIdemRight`, `prodIdemRight_def`, `prodIdemRight_zero`, `prodIdemRight_succ`,
  `prodIdemRight_eq_list_prod`, `prodIdemRight_zero_perturbation`,
  `prodIdemRight_zero_perturbation_of_isIdempotentElem`, `op_prodIdemRight`, `unop_prodIdemLeft`.
* `tendsto_prodIdemLeft_of_norm_le`, `tendsto_prodIdemLeft_half`,
  `tendsto_prodIdemRight_of_norm_le`, `tendsto_prodIdemRight_half`.
* `Matrix.tendsto_prodIdemLeft_of_norm_le`, `Matrix.tendsto_prodIdemLeft_half`,
  `Matrix.tendsto_prodIdemRight_of_norm_le`, `Matrix.tendsto_prodIdemRight_half`.
* `Matrix.exists_prodIdemLeft_limit_ne_finTwo`, `Matrix.tendsto_prodIdemLeft_zero_finTwo`,
  `Matrix.exists_not_tendsto_prodIdemLeft_not_isIdempotentElem`,
  `Matrix.exists_not_tendsto_prodIdemLeft_not_summable`.
-/

public section

open Filter Topology

section PartialProducts

/-- Left-to-right finite partial product `(Y + Δ 0) * (Y + Δ 1) * ... * (Y + Δ k)`. -/
@[expose]
def prodIdemLeft {A : Type*} [Mul A] [Add A] (Y : A) (Δ : ℕ → A) : ℕ → A
  | 0 => Y + Δ 0
  | k + 1 => prodIdemLeft Y Δ k * (Y + Δ (k + 1))

/-- Case-split definitional equation for `prodIdemLeft`. -/
theorem prodIdemLeft_def {A : Type*} [Mul A] [Add A] (Y : A) (Δ : ℕ → A) (k : ℕ) :
    prodIdemLeft Y Δ k = match k with
      | 0 => Y + Δ 0
      | m + 1 => prodIdemLeft Y Δ m * (Y + Δ (m + 1)) := by
  cases k <;> rfl

@[simp, grind =]
theorem prodIdemLeft_zero {A : Type*} [Mul A] [Add A] (Y : A) (Δ : ℕ → A) :
    prodIdemLeft Y Δ 0 = Y + Δ 0 := rfl

@[simp, grind =]
theorem prodIdemLeft_succ {A : Type*} [Mul A] [Add A] (Y : A) (Δ : ℕ → A) (k : ℕ) :
    prodIdemLeft Y Δ (k + 1) = prodIdemLeft Y Δ k * (Y + Δ (k + 1)) := rfl

/-- Bridge expressing `prodIdemLeft` as a `List.prod` over `List.range (k + 1)`. -/
theorem prodIdemLeft_eq_list_prod {A : Type*} [Monoid A] [Add A]
    (Y : A) (Δ : ℕ → A) (k : ℕ) :
    prodIdemLeft Y Δ k = ((List.range (k + 1)).map fun i ↦ Y + Δ i).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prodIdemLeft_succ, ih, List.range_succ (n := k + 1), List.map_append, List.prod_append]
    simp

/-- With zero perturbation `Δ = 0`, `prodIdemLeft Y 0 k` equals `Y ^ (k + 1)`. -/
@[simp]
theorem prodIdemLeft_zero_perturbation {A : Type*} [Monoid A] [AddMonoid A]
    (Y : A) (k : ℕ) :
    prodIdemLeft Y 0 k = Y ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [prodIdemLeft_succ, ih, Pi.zero_apply, add_zero, ← pow_succ]

/-- With zero perturbation `Δ = 0` and idempotent `Y`, `prodIdemLeft Y 0 k` equals `Y`. -/
theorem prodIdemLeft_zero_perturbation_of_isIdempotentElem {A : Type*} [Monoid A] [AddMonoid A]
    {Y : A} (hY : IsIdempotentElem Y) (k : ℕ) :
    prodIdemLeft Y 0 k = Y := by
  rw [prodIdemLeft_zero_perturbation]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, hY.eq]

/-- Right-to-left finite partial product `(Z + Δ k) * ... * (Z + Δ 1) * (Z + Δ 0)`. -/
@[expose]
def prodIdemRight {A : Type*} [Mul A] [Add A] (Z : A) (Δ : ℕ → A) : ℕ → A
  | 0 => Z + Δ 0
  | k + 1 => (Z + Δ (k + 1)) * prodIdemRight Z Δ k

/-- Case-split definitional equation for `prodIdemRight`. -/
theorem prodIdemRight_def {A : Type*} [Mul A] [Add A] (Z : A) (Δ : ℕ → A) (k : ℕ) :
    prodIdemRight Z Δ k = match k with
      | 0 => Z + Δ 0
      | m + 1 => (Z + Δ (m + 1)) * prodIdemRight Z Δ m := by
  cases k <;> rfl

@[simp, grind =]
theorem prodIdemRight_zero {A : Type*} [Mul A] [Add A] (Z : A) (Δ : ℕ → A) :
    prodIdemRight Z Δ 0 = Z + Δ 0 := rfl

@[simp, grind =]
theorem prodIdemRight_succ {A : Type*} [Mul A] [Add A] (Z : A) (Δ : ℕ → A) (k : ℕ) :
    prodIdemRight Z Δ (k + 1) = (Z + Δ (k + 1)) * prodIdemRight Z Δ k := rfl

/-- Bridge expressing `prodIdemRight` as a `List.prod` over `(List.range (k + 1)).reverse`. -/
theorem prodIdemRight_eq_list_prod {A : Type*} [Monoid A] [Add A]
    (Z : A) (Δ : ℕ → A) (k : ℕ) :
    prodIdemRight Z Δ k = ((List.range (k + 1)).reverse.map fun i ↦ Z + Δ i).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prodIdemRight_succ, ih, List.range_succ (n := k + 1), List.reverse_append, List.map_append,
      List.prod_append]
    simp

/-- `MulOpposite.op` converts `prodIdemRight` into `prodIdemLeft`. -/
@[simp]
theorem op_prodIdemRight {A : Type*} [Mul A] [Add A] (Z : A) (Δ : ℕ → A) (k : ℕ) :
    MulOpposite.op (prodIdemRight Z Δ k) =
      prodIdemLeft (MulOpposite.op Z) (fun i ↦ MulOpposite.op (Δ i)) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- `MulOpposite.unop` converts `prodIdemLeft` on `Aᵐᵒᵖ` into `prodIdemRight` on `A`. -/
@[simp]
theorem unop_prodIdemLeft {A : Type*} [Mul A] [Add A] (Z : Aᵐᵒᵖ) (Δ : ℕ → Aᵐᵒᵖ) (k : ℕ) :
    MulOpposite.unop (prodIdemLeft Z Δ k) =
      prodIdemRight (MulOpposite.unop Z) (fun i ↦ MulOpposite.unop (Δ i)) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- With zero perturbation `Δ = 0`, `prodIdemRight Z 0 k` equals `Z ^ (k + 1)`. -/
@[simp]
theorem prodIdemRight_zero_perturbation {A : Type*} [Monoid A] [AddMonoid A]
    (Z : A) (k : ℕ) :
    prodIdemRight Z 0 k = Z ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [prodIdemRight_succ, ih, Pi.zero_apply, add_zero, ← pow_succ']

/-- With zero perturbation `Δ = 0` and idempotent `Z`, `prodIdemRight Z 0 k` equals `Z`. -/
theorem prodIdemRight_zero_perturbation_of_isIdempotentElem {A : Type*} [Monoid A] [AddMonoid A]
    {Z : A} (hZ : IsIdempotentElem Z) (k : ℕ) :
    prodIdemRight Z 0 k = Z := by
  rw [prodIdemRight_zero_perturbation]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, hZ.eq]

end PartialProducts

section NormedRingBounds

variable {A : Type*} [NormedRing A]

private lemma tendsto_prodIdemLeft_of_zero {Δ : ℕ → A} {ε q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hΔ : ∀ i, ‖Δ i‖ ≤ ε * q ^ (i + 1)) :
    Tendsto (prodIdemLeft (0 : A) Δ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i : ℕ ↦ ε * q ^ (i + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).comp (tendsto_add_atTop_nat 1)).const_mul ε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  have hhalf : ∀ i, N ≤ i → ‖Δ i‖ ≤ 1 / 2 := fun i hi ↦ by
    have h2 := hN i hi
    rw [Real.dist_eq, sub_zero] at h2
    exact (hΔ i).trans ((le_abs_self _).trans h2.le)
  have hpow : ∀ m : ℕ, ‖prodIdemLeft (0 : A) Δ (N + m)‖ ≤
      ‖prodIdemLeft (0 : A) Δ N‖ * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, prodIdemLeft_succ, zero_add]
      calc
        ‖prodIdemLeft (0 : A) Δ (N + m) * Δ (N + m + 1)‖
          ≤ ‖prodIdemLeft (0 : A) Δ (N + m)‖ * ‖Δ (N + m + 1)‖ := norm_mul_le _ _
        _ ≤ (‖prodIdemLeft (0 : A) Δ N‖ * (1 / 2 : ℝ) ^ m) * (1 / 2) := by
          gcongr; exact hhalf (N + m + 1) (by omega)
        _ = ‖prodIdemLeft (0 : A) Δ N‖ * (1 / 2 : ℝ) ^ (m + 1) := by ring
  have hbound : ∀ᶠ k in atTop, ‖prodIdemLeft (0 : A) Δ k‖ ≤
      ‖prodIdemLeft (0 : A) Δ N‖ * (1 / 2 : ℝ) ^ (k - N) := by
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    simpa [Nat.add_sub_cancel' hk] using hpow (k - N)
  have hzero : Tendsto (fun k : ℕ ↦ ‖prodIdemLeft (0 : A) Δ N‖ * (1 / 2 : ℝ) ^ (k - N))
      atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsub : Tendsto (fun k : ℕ ↦ k - N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + N, fun k hk ↦ by omega⟩
    simpa [mul_zero] using (hpow_lim.comp hsub).const_mul ‖prodIdemLeft (0 : A) Δ N‖
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

private lemma geom_sum_shift_two_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 2) ≤ q ^ 2 / (1 - q) := by
  have hq_sub : 0 < 1 - q := sub_pos.mpr hq₁
  have h1 : (1 - q) * ∑ j ∈ Finset.range m, q ^ (j + 2) = q ^ 2 * (1 - q ^ m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀ hq_sub, mul_comm, h1]
  nlinarith [pow_nonneg hq₀ m, sq_nonneg q]

private lemma norm_mul_idempotent_remainder_le
    {Y : A} (hY : IsIdempotentElem Y) {Δ : ℕ → A} {ε q : ℝ}
    (hΔ : ∀ i, ‖Δ i‖ ≤ ε * q ^ (i + 1)) (m : ℕ) :
    ‖(prodIdemLeft Y Δ m - Y) * Y‖ ≤ ε * q * ‖Y‖ +
      ε * ‖Y‖ ^ 2 * (∑ j ∈ Finset.range m, q ^ (j + 2)) +
      ε * ‖Y‖ * (∑ j ∈ Finset.range m, ‖prodIdemLeft Y Δ j - Y‖ * q ^ (j + 2)) := by
  let S : ℕ → A := fun k ↦ prodIdemLeft Y Δ k - Y
  have hS_succ : ∀ k, S (k + 1) = Y * Δ (k + 1) + S k * Y + S k * Δ (k + 1) := fun k ↦ by
    have hsplit : prodIdemLeft Y Δ k = Y + S k := by simp [S]
    change prodIdemLeft Y Δ (k + 1) - Y = _
    rw [prodIdemLeft_succ, hsplit, add_mul, mul_add, mul_add, hY.eq]
    abel
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, prodIdemLeft_zero,
      add_sub_cancel_left]
    calc
      ‖Δ 0 * Y‖ ≤ ‖Δ 0‖ * ‖Y‖ := norm_mul_le _ _
      _ ≤ (ε * q ^ 1) * ‖Y‖ := by gcongr; exact hΔ 0
      _ = ε * q * ‖Y‖ := by ring
  | succ m ih =>
    have hSY_succ : S (m + 1) * Y = Y * Δ (m + 1) * Y + S m * Y + S m * Δ (m + 1) * Y := by
      rw [hS_succ, add_mul, add_mul, mul_assoc (S m), hY.eq]
    have hstep : ‖S (m + 1) * Y‖ ≤ ‖S m * Y‖ + ε * ‖Y‖ ^ 2 * q ^ (m + 2) +
        ε * ‖Y‖ * ‖S m‖ * q ^ (m + 2) := by
      rw [hSY_succ]
      calc
        ‖Y * Δ (m + 1) * Y + S m * Y + S m * Δ (m + 1) * Y‖
          ≤ ‖Y * Δ (m + 1) * Y + S m * Y‖ + ‖S m * Δ (m + 1) * Y‖ := norm_add_le _ _
        _ ≤ (‖Y * Δ (m + 1) * Y‖ + ‖S m * Y‖) + ‖S m * Δ (m + 1)‖ * ‖Y‖ := by
          gcongr
          · exact norm_add_le _ _
          · exact norm_mul_le _ _
        _ ≤ (‖Y * Δ (m + 1)‖ * ‖Y‖ + ‖S m * Y‖) + (‖S m‖ * ‖Δ (m + 1)‖) * ‖Y‖ := by
          gcongr
          · exact norm_mul_le _ _
          · exact norm_mul_le _ _
        _ ≤ ((‖Y‖ * ‖Δ (m + 1)‖) * ‖Y‖ + ‖S m * Y‖) + (‖S m‖ * ‖Δ (m + 1)‖) * ‖Y‖ := by
          gcongr; exact norm_mul_le _ _
        _ ≤ ((‖Y‖ * (ε * q ^ (m + 2))) * ‖Y‖ + ‖S m * Y‖) +
            (‖S m‖ * (ε * q ^ (m + 2))) * ‖Y‖ := by
          gcongr
          · exact hΔ (m + 1)
          · exact hΔ (m + 1)
        _ = ‖S m * Y‖ + ε * ‖Y‖ ^ 2 * q ^ (m + 2) + ε * ‖Y‖ * ‖S m‖ * q ^ (m + 2) := by ring
    change ‖S (m + 1) * Y‖ ≤ _
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [ih]

private lemma norm_remainder_bound_of_isIdempotentElem
    {Y : A} (hY : IsIdempotentElem Y) (hYne : Y ≠ 0) {Δ : ℕ → A} {ε q : ℝ}
    (hε : 0 ≤ ε) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hΔ : ∀ i, ‖Δ i‖ ≤ ε * q ^ (i + 1)) (hsmall : 2 * ε * ‖Y‖ * q ^ 2 ≤ 1 - q) :
    ∀ k, ‖prodIdemLeft Y Δ k - Y‖ ≤ 2 * ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2) := by
  let S : ℕ → A := fun k ↦ prodIdemLeft Y Δ k - Y
  let C0 : ℝ := 2 * ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2)
  have hY_ge_one : 1 ≤ ‖Y‖ := by
    have hsq : ‖Y‖ ≤ ‖Y‖ * ‖Y‖ := by simpa [hY.eq] using norm_mul_le Y Y
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hsq) (norm_pos_iff.mpr hYne)
  have hq_sub_pos : 0 < 1 - q := sub_pos.mpr hq₁
  have hC0_nn : 0 ≤ C0 := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [prodIdemLeft_zero, add_sub_cancel_left]
      have hq_le : q ≤ q / (1 - q) := le_div_iff₀ hq_sub_pos |>.mpr (by nlinarith)
      have hY_sum : 1 ≤ ‖Y‖ + ‖Y‖ ^ 2 := by nlinarith [sq_nonneg ‖Y‖]
      calc
        ‖Δ 0‖ ≤ ε * q ^ 1 := hΔ 0
        _ = ε * q := by ring
        _ ≤ ε * (q / (1 - q)) * 1 := by rw [mul_one]; gcongr
        _ ≤ ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2) := by gcongr
        _ ≤ C0 := by dsimp [C0]; nlinarith [div_nonneg hq₀ hq_sub_pos.le, sq_nonneg ‖Y‖]
    | succ k =>
      change ‖S (k + 1)‖ ≤ C0
      have hS_succ : S (k + 1) = Y * Δ (k + 1) + S k * Y + S k * Δ (k + 1) := by
        have hsplit : prodIdemLeft Y Δ k = Y + S k := by simp [S]
        change prodIdemLeft Y Δ (k + 1) - Y = _
        rw [prodIdemLeft_succ, hsplit, add_mul, mul_add, mul_add, hY.eq]
        abel
      have hstep : ‖S (k + 1)‖ ≤ ‖Y‖ * ‖Δ (k + 1)‖ + ‖S k * Y‖ + ‖S k‖ * ‖Δ (k + 1)‖ := by
        rw [hS_succ]
        calc
          ‖Y * Δ (k + 1) + S k * Y + S k * Δ (k + 1)‖
            ≤ ‖Y * Δ (k + 1) + S k * Y‖ + ‖S k * Δ (k + 1)‖ := norm_add_le _ _
          _ ≤ (‖Y * Δ (k + 1)‖ + ‖S k * Y‖) + ‖S k‖ * ‖Δ (k + 1)‖ := by
            gcongr
            · exact norm_add_le _ _
            · exact norm_mul_le _ _
          _ ≤ ‖Y‖ * ‖Δ (k + 1)‖ + ‖S k * Y‖ + ‖S k‖ * ‖Δ (k + 1)‖ := by
            gcongr; exact norm_mul_le _ _
      have hΔk : ‖Δ (k + 1)‖ ≤ ε * q ^ (k + 2) := hΔ (k + 1)
      have hSk_le_Y : ‖S k‖ * (ε * q ^ (k + 2)) ≤ ε * ‖Y‖ * ‖S k‖ * q ^ (k + 2) := by
        have h1 : 1 * (ε * ‖S k‖ * q ^ (k + 2)) ≤ ‖Y‖ * (ε * ‖S k‖ * q ^ (k + 2)) := by gcongr
        linarith
      have hsum_S : ∑ j ∈ Finset.range (k + 1), ‖S j‖ * q ^ (j + 2) ≤
          C0 * (q ^ 2 / (1 - q)) := by
        calc
          ∑ j ∈ Finset.range (k + 1), ‖S j‖ * q ^ (j + 2)
            ≤ ∑ j ∈ Finset.range (k + 1), C0 * q ^ (j + 2) :=
              Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_right (ih j (Finset.mem_range.mp hj)) (pow_nonneg hq₀ _)
          _ = C0 * ∑ j ∈ Finset.range (k + 1), q ^ (j + 2) := by rw [← Finset.mul_sum]
          _ ≤ C0 * (q ^ 2 / (1 - q)) := by gcongr; exact geom_sum_shift_two_le hq₀ hq₁ (k + 1)
      have hq_add : q + q ^ (k + 2) ≤ q / (1 - q) := by
        have hpow_le : q ^ (k + 2) ≤ q ^ 2 := by
          rw [pow_add]
          exact mul_le_of_le_one_left (pow_nonneg hq₀ 2) (pow_le_one₀ hq₀ hq₁.le)
        refine (le_div_iff₀ hq_sub_pos).mpr ?_
        have hq_sq_cube : q ^ 3 ≤ q ^ 2 := by
          calc
            q ^ 3 = q * q ^ 2 := by ring
            _ ≤ 1 * q ^ 2 := by gcongr
            _ = q ^ 2 := one_mul _
        nlinarith [sq_nonneg q, pow_nonneg hq₀ 3]
      have hgeom_k : ∑ j ∈ Finset.range k, q ^ (j + 2) ≤ q / (1 - q) :=
        (geom_sum_shift_two_le hq₀ hq₁ k).trans
          (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg q]) hq_sub_pos.le)
      have hSYk := norm_mul_idempotent_remainder_le hY hΔ k
      have hmerge : ε * ‖Y‖ * (∑ j ∈ Finset.range k, ‖S j‖ * q ^ (j + 2)) +
          ‖S k‖ * (ε * q ^ (k + 2)) ≤ ε * ‖Y‖ * (C0 * (q ^ 2 / (1 - q))) := by
        have h1 : ε * ‖Y‖ * (∑ j ∈ Finset.range k, ‖S j‖ * q ^ (j + 2)) +
            ε * ‖Y‖ * ‖S k‖ * q ^ (k + 2) =
            ε * ‖Y‖ * (∑ j ∈ Finset.range (k + 1), ‖S j‖ * q ^ (j + 2)) := by
          rw [Finset.sum_range_succ]; ring
        linarith [mul_le_mul_of_nonneg_left hsum_S (mul_nonneg hε (norm_nonneg Y))]
      have hfirst : ε * ‖Y‖ * (q + q ^ (k + 2)) +
          ε * ‖Y‖ ^ 2 * (∑ j ∈ Finset.range k, q ^ (j + 2)) ≤ C0 / 2 := by
        have ha : ε * ‖Y‖ * (q + q ^ (k + 2)) ≤ ε * ‖Y‖ * (q / (1 - q)) := by gcongr
        have hb : ε * ‖Y‖ ^ 2 * (∑ j ∈ Finset.range k, q ^ (j + 2)) ≤
            ε * ‖Y‖ ^ 2 * (q / (1 - q)) := by gcongr
        have hC0_half : C0 / 2 = ε * ‖Y‖ * (q / (1 - q)) + ε * ‖Y‖ ^ 2 * (q / (1 - q)) := by
          dsimp [C0]; ring
        linarith
      have hsecond : ε * ‖Y‖ * (C0 * (q ^ 2 / (1 - q))) ≤ C0 / 2 := by
        have hb_le : ε * ‖Y‖ * (q ^ 2 / (1 - q)) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hq_sub_pos]; linarith
        have heq : ε * ‖Y‖ * (C0 * (q ^ 2 / (1 - q))) =
            (ε * ‖Y‖ * (q ^ 2 / (1 - q))) * C0 := by ring
        rw [heq]
        linarith [mul_le_mul_of_nonneg_right hb_le hC0_nn]
      calc
        ‖S (k + 1)‖ ≤ ‖Y‖ * ‖Δ (k + 1)‖ + ‖S k * Y‖ + ‖S k‖ * ‖Δ (k + 1)‖ := hstep
        _ ≤ ‖Y‖ * (ε * q ^ (k + 2)) + ‖S k * Y‖ + ‖S k‖ * (ε * q ^ (k + 2)) := by gcongr
        _ ≤ ε * ‖Y‖ * (q + q ^ (k + 2)) + ε * ‖Y‖ ^ 2 * (∑ j ∈ Finset.range k, q ^ (j + 2)) +
            (ε * ‖Y‖ * (∑ j ∈ Finset.range k, ‖S j‖ * q ^ (j + 2)) +
              ‖S k‖ * (ε * q ^ (k + 2))) := by linarith
        _ ≤ C0 / 2 + C0 / 2 := add_le_add hfirst (hmerge.trans hsecond)
        _ = C0 := by ring

end NormedRingBounds

section BanachRing

variable {A : Type*} [NormedRing A] [CompleteSpace A]

/-- **Geometric-decay convergence for left-to-right perturbed idempotent products**: in a complete
normed ring `A`, if `Y` is idempotent (`Y * Y = Y`), `0 ≤ q < 1`, `0 ≤ ε`,
`‖Δ i‖ ≤ ε * q ^ (i + 1)` for all `i`, and `2 * ε * ‖Y‖ * q ^ 2 ≤ 1 - q`, then
`prodIdemLeft Y Δ` converges to an element `X : A` satisfying
`‖X - Y‖ ≤ 2 * ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2)`, `X * Y = X`, and right-annihilator
preservation `Y * z = 0 → X * z = 0`. -/
theorem tendsto_prodIdemLeft_of_norm_le
    {Y : A} (hY : IsIdempotentElem Y) {Δ : ℕ → A} {ε q : ℝ}
    (hε : 0 ≤ ε) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hΔ : ∀ i, ‖Δ i‖ ≤ ε * q ^ (i + 1))
    (hsmall : 2 * ε * ‖Y‖ * q ^ 2 ≤ 1 - q) :
    ∃ X : A, Tendsto (prodIdemLeft Y Δ) atTop (𝓝 X) ∧
      ‖X - Y‖ ≤ 2 * ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2) ∧
      X * Y = X ∧
      ∀ z : A, Y * z = 0 → X * z = 0 := by
  by_cases hY0 : Y = 0
  · subst hY0
    refine ⟨0, tendsto_prodIdemLeft_of_zero hq₀ hq₁ hΔ, ?_, by simp, fun _ _ ↦ by simp⟩
    have hq_sub : 0 ≤ 1 - q := sub_nonneg.mpr hq₁.le
    rw [sub_zero, norm_zero]
    positivity
  · let S : ℕ → A := fun k ↦ prodIdemLeft Y Δ k - Y
    let C0 : ℝ := 2 * ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2)
    have hS_bound : ∀ k, ‖S k‖ ≤ C0 :=
      norm_remainder_bound_of_isIdempotentElem hY hY0 hε hq₀ hq₁ hΔ hsmall
    have hS_succ : ∀ k, S (k + 1) = (Y + S k) * Δ (k + 1) + S k * Y := fun k ↦ by
      have hsplit : prodIdemLeft Y Δ k = Y + S k := by simp [S]
      change prodIdemLeft Y Δ (k + 1) - Y = _
      rw [prodIdemLeft_succ, hsplit, mul_add, add_mul, hY.eq]
      abel
    have hSY_diff : ∀ k, dist (S k * Y) (S (k + 1) * Y) ≤
        ((‖Y‖ + C0) * ε * ‖Y‖ * q ^ 2) * q ^ k := fun k ↦ by
      rw [dist_comm, dist_eq_norm, hS_succ, add_mul, mul_assoc (S k), hY.eq, add_sub_cancel_right]
      calc
        ‖(Y + S k) * Δ (k + 1) * Y‖
          ≤ ‖(Y + S k) * Δ (k + 1)‖ * ‖Y‖ := norm_mul_le _ _
        _ ≤ (‖Y + S k‖ * ‖Δ (k + 1)‖) * ‖Y‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ((‖Y‖ + ‖S k‖) * ‖Δ (k + 1)‖) * ‖Y‖ := by gcongr; exact norm_add_le _ _
        _ ≤ ((‖Y‖ + C0) * (ε * q ^ (k + 2))) * ‖Y‖ := by
          gcongr
          · exact hS_bound k
          · exact hΔ (k + 1)
        _ = ((‖Y‖ + C0) * ε * ‖Y‖ * q ^ 2) * q ^ k := by ring
    have hsumm : Summable (fun k ↦ dist (S k * Y) (S (k + 1) * Y)) :=
      Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hSY_diff
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left _)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsumm)
    have hdiff_lim : Tendsto (fun k ↦ S (k + 1) - S k * Y) atTop (𝓝 0) := by
      have hdiff_bound : ∀ k, ‖S (k + 1) - S k * Y‖ ≤ ((‖Y‖ + C0) * ε * q ^ 2) * q ^ k := fun k ↦ by
        have hC0_nn : 0 ≤ C0 := by positivity
        rw [hS_succ, add_sub_cancel_right]
        calc
          ‖(Y + S k) * Δ (k + 1)‖ ≤ ‖Y + S k‖ * ‖Δ (k + 1)‖ := norm_mul_le _ _
          _ ≤ (‖Y‖ + ‖S k‖) * ‖Δ (k + 1)‖ := by gcongr; exact norm_add_le _ _
          _ ≤ (‖Y‖ + C0) * (ε * q ^ (k + 2)) := by
            gcongr
            · exact hS_bound k
            · exact hΔ (k + 1)
          _ = ((‖Y‖ + C0) * ε * q ^ 2) * q ^ k := by ring
      have hgeom_lim : Tendsto (fun k : ℕ ↦ ((‖Y‖ + C0) * ε * q ^ 2) * q ^ k) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul _
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hdiff_bound)
    have hS_succ_lim : Tendsto (fun k ↦ S (k + 1)) atTop (𝓝 L) := by
      have hadd := hdiff_lim.add hL
      simpa only [sub_add_cancel, zero_add] using hadd
    have hS_lim : Tendsto S atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mp hS_succ_lim
    have hP_eq : prodIdemLeft Y Δ = fun k ↦ Y + S k := by ext k; simp [S]
    have hXY : (Y + L) * Y = Y + L := by
      have h1 : Tendsto (fun k ↦ prodIdemLeft Y Δ k * Y) atTop (𝓝 ((Y + L) * Y)) := by
        rw [hP_eq]; exact (tendsto_const_nhds.add hS_lim).mul tendsto_const_nhds
      have h2 : Tendsto (fun k ↦ prodIdemLeft Y Δ k * Y) atTop (𝓝 (Y + L)) := by
        have hPY : (fun k ↦ prodIdemLeft Y Δ k * Y) = fun k ↦ Y + S k * Y := by
          ext k; rw [congr_fun hP_eq k, add_mul, hY.eq]
        rw [hPY]; exact tendsto_const_nhds.add hL
      exact tendsto_nhds_unique h1 h2
    refine ⟨Y + L, ?_, ?_, hXY, fun z hz ↦ ?_⟩
    · rw [hP_eq]; exact tendsto_const_nhds.add hS_lim
    · rw [add_sub_cancel_left]
      exact le_of_tendsto hS_lim.norm (Eventually.of_forall hS_bound)
    · rw [← hXY, mul_assoc, hz, mul_zero]

/-- **Dyadic (`q = 1 / 2`) convergence lemma for left-to-right perturbed idempotents**:
if `IsIdempotentElem Y`, `0 ≤ ε`, `‖Δ i‖ ≤ ε / 2 ^ (i + 1)`, and `ε * ‖Y‖ ≤ 1 / 2`, then
`prodIdemLeft Y Δ` converges to `X` with `‖X - Y‖ ≤ 2 * ε * (‖Y‖ + ‖Y‖ ^ 2)`, `X * Y = X`, and
`∀ z, Y * z = 0 → X * z = 0`. -/
theorem tendsto_prodIdemLeft_half
    {Y : A} (hY : IsIdempotentElem Y) {Δ : ℕ → A} {ε : ℝ}
    (hε : 0 ≤ ε) (hΔ : ∀ i, ‖Δ i‖ ≤ ε / 2 ^ (i + 1)) (hsmall : ε * ‖Y‖ ≤ 1 / 2) :
    ∃ X : A, Tendsto (prodIdemLeft Y Δ) atTop (𝓝 X) ∧
      ‖X - Y‖ ≤ 2 * ε * (‖Y‖ + ‖Y‖ ^ 2) ∧ X * Y = X ∧ ∀ z : A, Y * z = 0 → X * z = 0 := by
  have hΔ' : ∀ i, ‖Δ i‖ ≤ ε * (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
    simpa [div_eq_mul_inv, one_div, inv_pow] using hΔ i
  obtain ⟨X, hlim, hnorm, hmul, hann⟩ :=
    tendsto_prodIdemLeft_of_norm_le hY hε (by norm_num) (by norm_num) hΔ' (by linarith)
  exact ⟨X, hlim, by convert hnorm using 1; ring, hmul, hann⟩

/-- **Geometric-decay convergence for right-to-left perturbed idempotent products**: dual of
`tendsto_prodIdemLeft_of_norm_le` via `MulOpposite`, giving `Z * X = X` and left-annihilator
preservation `z * Z = 0 → z * X = 0`. -/
theorem tendsto_prodIdemRight_of_norm_le
    {Z : A} (hZ : IsIdempotentElem Z) {Δ : ℕ → A} {ε q : ℝ}
    (hε : 0 ≤ ε) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hΔ : ∀ i, ‖Δ i‖ ≤ ε * q ^ (i + 1)) (hsmall : 2 * ε * ‖Z‖ * q ^ 2 ≤ 1 - q) :
    ∃ X : A, Tendsto (prodIdemRight Z Δ) atTop (𝓝 X) ∧
      ‖X - Z‖ ≤ 2 * ε * (q / (1 - q)) * (‖Z‖ + ‖Z‖ ^ 2) ∧
      Z * X = X ∧ ∀ z : A, z * Z = 0 → z * X = 0 := by
  have hZop : IsIdempotentElem (MulOpposite.op Z) := by
    change MulOpposite.op Z * MulOpposite.op Z = MulOpposite.op Z
    rw [← MulOpposite.op_mul, hZ.eq]
  have hΔop : ∀ i, ‖MulOpposite.op (Δ i)‖ ≤ ε * q ^ (i + 1) := fun i ↦ by
    simpa [MulOpposite.norm_op] using hΔ i
  have hsmallop : 2 * ε * ‖MulOpposite.op Z‖ * q ^ 2 ≤ 1 - q := by
    simpa [MulOpposite.norm_op] using hsmall
  obtain ⟨X', hlim', hnorm', hmul', hann'⟩ :=
    tendsto_prodIdemLeft_of_norm_le hZop hε hq₀ hq₁ hΔop hsmallop
  refine ⟨MulOpposite.unop X', ?_, ?_, ?_, ?_⟩
  · have hcomp : Tendsto (fun k ↦ MulOpposite.unop (prodIdemLeft (MulOpposite.op Z)
        (fun i ↦ MulOpposite.op (Δ i)) k)) atTop (𝓝 (MulOpposite.unop X')) :=
      MulOpposite.continuous_unop.continuousAt.tendsto.comp hlim'
    simpa [unop_prodIdemLeft] using hcomp
  · have hsub_eq : ‖MulOpposite.unop X' - Z‖ = ‖X' - MulOpposite.op Z‖ := by
      rw [← MulOpposite.norm_op (MulOpposite.unop X' - Z), MulOpposite.op_sub,
        MulOpposite.op_unop]
    rwa [hsub_eq]
  · exact MulOpposite.op_injective (by simpa [MulOpposite.op_mul] using hmul')
  · intro z hz
    apply MulOpposite.op_injective
    have hz' : MulOpposite.op Z * MulOpposite.op z = 0 := by
      rw [← MulOpposite.op_mul, hz, MulOpposite.op_zero]
    simpa [MulOpposite.op_mul, MulOpposite.op_zero] using hann' (MulOpposite.op z) hz'

/-- **Dyadic (`q = 1 / 2`) convergence lemma for right-to-left perturbed idempotents**:
dual of `tendsto_prodIdemLeft_half`. -/
theorem tendsto_prodIdemRight_half
    {Z : A} (hZ : IsIdempotentElem Z) {Δ : ℕ → A} {ε : ℝ}
    (hε : 0 ≤ ε) (hΔ : ∀ i, ‖Δ i‖ ≤ ε / 2 ^ (i + 1)) (hsmall : ε * ‖Z‖ ≤ 1 / 2) :
    ∃ X : A, Tendsto (prodIdemRight Z Δ) atTop (𝓝 X) ∧
      ‖X - Z‖ ≤ 2 * ε * (‖Z‖ + ‖Z‖ ^ 2) ∧ Z * X = X ∧ ∀ z : A, z * Z = 0 → z * X = 0 := by
  have hΔ' : ∀ i, ‖Δ i‖ ≤ ε * (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
    simpa [div_eq_mul_inv, one_div, inv_pow] using hΔ i
  obtain ⟨X, hlim, hnorm, hmul, hann⟩ :=
    tendsto_prodIdemRight_of_norm_le hZ hε (by norm_num) (by norm_num) hΔ' (by linarith)
  exact ⟨X, hlim, by convert hnorm using 1; ring, hmul, hann⟩

end BanachRing

namespace Matrix

section MatrixConvergence

open scoped Matrix.Norms.Operator

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- **Matrix geometric-decay convergence (left-to-right)**: under the `ℓ^∞` operator norm
`Matrix.Norms.Operator`, an exponentially decaying perturbation of an idempotent square matrix `Y`
converges to a matrix `X` with `‖X - Y‖ ≤ 2 * ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2)`, `X * Y = X`,
and kernel inclusion `LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin`. -/
theorem tendsto_prodIdemLeft_of_norm_le
    {Y : Matrix n n 𝕜} (hY : IsIdempotentElem Y) {Δ : ℕ → Matrix n n 𝕜} {ε q : ℝ}
    (hε : 0 ≤ ε) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hΔ : ∀ i, ‖Δ i‖ ≤ ε * q ^ (i + 1)) (hsmall : 2 * ε * ‖Y‖ * q ^ 2 ≤ 1 - q) :
    ∃ X : Matrix n n 𝕜, Tendsto (prodIdemLeft Y Δ) atTop (𝓝 X) ∧
      ‖X - Y‖ ≤ 2 * ε * (q / (1 - q)) * (‖Y‖ + ‖Y‖ ^ 2) ∧
      X * Y = X ∧ LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  have : CompleteSpace (Matrix n n 𝕜) := FiniteDimensional.completeSpace 𝕜 (Matrix n n 𝕜)
  obtain ⟨X, hlim, hnorm, hmul, _⟩ :=
    _root_.tendsto_prodIdemLeft_of_norm_le hY hε hq₀ hq₁ hΔ hsmall
  refine ⟨X, hlim, hnorm, hmul, fun v hv ↦ ?_⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  rw [← hmul, ← mulVec_mulVec, hv, mulVec_zero]

/-- **Matrix dyadic (`q = 1 / 2`) convergence (left-to-right)** under `Matrix.Norms.Operator`. -/
theorem tendsto_prodIdemLeft_half
    {Y : Matrix n n 𝕜} (hY : IsIdempotentElem Y) {Δ : ℕ → Matrix n n 𝕜} {ε : ℝ}
    (hε : 0 ≤ ε) (hΔ : ∀ i, ‖Δ i‖ ≤ ε / 2 ^ (i + 1)) (hsmall : ε * ‖Y‖ ≤ 1 / 2) :
    ∃ X : Matrix n n 𝕜, Tendsto (prodIdemLeft Y Δ) atTop (𝓝 X) ∧
      ‖X - Y‖ ≤ 2 * ε * (‖Y‖ + ‖Y‖ ^ 2) ∧
      X * Y = X ∧ LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  have hΔ' : ∀ i, ‖Δ i‖ ≤ ε * (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
    simpa [div_eq_mul_inv, one_div, inv_pow] using hΔ i
  obtain ⟨X, hlim, hnorm, hmul, hker⟩ :=
    Matrix.tendsto_prodIdemLeft_of_norm_le hY hε (by norm_num) (by norm_num) hΔ' (by linarith)
  exact ⟨X, hlim, by convert hnorm using 1; ring, hmul, hker⟩

/-- **Matrix geometric-decay convergence (right-to-left)**: under `Matrix.Norms.Operator`, an
exponentially decaying perturbation of an idempotent square matrix `Z` converges to `X` with
`‖X - Z‖ ≤ 2 * ε * (q / (1 - q)) * (‖Z‖ + ‖Z‖ ^ 2)`, `Z * X = X`, and left-annihilator
preservation `∀ v : n → 𝕜, v ᵥ* Z = 0 → v ᵥ* X = 0`. -/
theorem tendsto_prodIdemRight_of_norm_le
    {Z : Matrix n n 𝕜} (hZ : IsIdempotentElem Z) {Δ : ℕ → Matrix n n 𝕜} {ε q : ℝ}
    (hε : 0 ≤ ε) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hΔ : ∀ i, ‖Δ i‖ ≤ ε * q ^ (i + 1)) (hsmall : 2 * ε * ‖Z‖ * q ^ 2 ≤ 1 - q) :
    ∃ X : Matrix n n 𝕜, Tendsto (prodIdemRight Z Δ) atTop (𝓝 X) ∧
      ‖X - Z‖ ≤ 2 * ε * (q / (1 - q)) * (‖Z‖ + ‖Z‖ ^ 2) ∧
      Z * X = X ∧ ∀ v : n → 𝕜, v ᵥ* Z = 0 → v ᵥ* X = 0 := by
  have : CompleteSpace (Matrix n n 𝕜) := FiniteDimensional.completeSpace 𝕜 (Matrix n n 𝕜)
  obtain ⟨X, hlim, hnorm, hmul, _⟩ :=
    _root_.tendsto_prodIdemRight_of_norm_le hZ hε hq₀ hq₁ hΔ hsmall
  refine ⟨X, hlim, hnorm, hmul, fun v hv ↦ ?_⟩
  rw [← hmul, ← vecMul_vecMul, hv, zero_vecMul]

/-- **Matrix dyadic (`q = 1 / 2`) convergence (right-to-left)** under `Matrix.Norms.Operator`. -/
theorem tendsto_prodIdemRight_half
    {Z : Matrix n n 𝕜} (hZ : IsIdempotentElem Z) {Δ : ℕ → Matrix n n 𝕜} {ε : ℝ}
    (hε : 0 ≤ ε) (hΔ : ∀ i, ‖Δ i‖ ≤ ε / 2 ^ (i + 1)) (hsmall : ε * ‖Z‖ ≤ 1 / 2) :
    ∃ X : Matrix n n 𝕜, Tendsto (prodIdemRight Z Δ) atTop (𝓝 X) ∧
      ‖X - Z‖ ≤ 2 * ε * (‖Z‖ + ‖Z‖ ^ 2) ∧
      Z * X = X ∧ ∀ v : n → 𝕜, v ᵥ* Z = 0 → v ᵥ* X = 0 := by
  have hΔ' : ∀ i, ‖Δ i‖ ≤ ε * (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
    simpa [div_eq_mul_inv, one_div, inv_pow] using hΔ i
  obtain ⟨X, hlim, hnorm, hmul, hann⟩ :=
    Matrix.tendsto_prodIdemRight_of_norm_le hZ hε (by norm_num) (by norm_num) hΔ' (by linarith)
  exact ⟨X, hlim, by convert hnorm using 1; ring, hmul, hann⟩

end MatrixConvergence

section Witnesses

open scoped Matrix.Norms.Operator

/-- **Positive `2 × 2` real witness**: for the rank-1 idempotent `Y = diag(1, 0)` and
dyadic perturbation `Δ i = (1 / 2) ^ (i + 2) • Y`, the partial products converge to a limit
`X ≠ Y` satisfying `‖X - Y‖ ≤ 2`, `X * Y = X`, and `⊥ < LinearMap.ker Y.mulVecLin ≤
LinearMap.ker X.mulVecLin`. -/
theorem exists_prodIdemLeft_limit_ne_finTwo :
    ∃ (Y : Matrix (Fin 2) (Fin 2) ℝ) (Δ : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℝ),
      IsIdempotentElem Y ∧
      (∀ i, ‖Δ i‖ ≤ (1 / 2 : ℝ) / 2 ^ (i + 1)) ∧
      (1 / 2 : ℝ) * ‖Y‖ ≤ 1 / 2 ∧
      Tendsto (prodIdemLeft Y Δ) atTop (𝓝 X) ∧
      ‖X - Y‖ ≤ 2 ∧
      X ≠ Y ∧
      X * Y = X ∧
      LinearMap.ker Y.mulVecLin ≠ ⊥ ∧
      LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := diagonal v
  let Δ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ ((1 / 2 : ℝ) ^ (i + 2)) • Y
  have hY_idem : IsIdempotentElem Y := by
    change Y * Y = Y; ext i j; fin_cases i <;> fin_cases j <;> simp [Y, v]
  have hY_norm : ‖Y‖ = 1 := by
    have hv_norm : ‖v‖ = 1 := by rw [Pi.norm_def]; norm_num [v, Fin.univ_succ]
    simpa [Y] using (linfty_opNorm_diagonal v).trans hv_norm
  have hΔ : ∀ i, ‖Δ i‖ ≤ (1 / 2 : ℝ) / 2 ^ (i + 1) := fun i ↦ by
    rw [norm_smul, hY_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ (i + 2) = (1 / 2 : ℝ) / 2 ^ (i + 1) := by
      rw [pow_succ']; simp [div_eq_mul_inv, inv_pow]
    exact hpow.le
  have hsmall : (1 / 2 : ℝ) * ‖Y‖ ≤ 1 / 2 := by rw [hY_norm, mul_one]
  obtain ⟨X, hlim, hnorm, hmul, hker⟩ :=
    Matrix.tendsto_prodIdemLeft_half hY_idem (by norm_num) hΔ hsmall
  have hnorm' : ‖X - Y‖ ≤ 2 := by rw [hY_norm] at hnorm; linarith
  have hprod_ge : ∀ k : ℕ, (5 / 4 : ℝ) ≤ (prodIdemLeft Y Δ k) 0 0 := by
    intro k
    induction k with
    | zero =>
      have h0 : (prodIdemLeft Y Δ 0) 0 0 = 1 + (1 / 2 : ℝ) ^ 2 * 1 := by simp [Y, Δ, v]
      rw [h0]; norm_num
    | succ k ih =>
      rw [prodIdemLeft_succ]
      have hmul_entry : (prodIdemLeft Y Δ k * (Y + Δ (k + 1))) 0 0 =
          (prodIdemLeft Y Δ k) 0 0 * (1 + (1 / 2 : ℝ) ^ (k + 3)) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, Y, Δ, v]
      rw [hmul_entry]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 3)]
  have hX00 : (5 / 4 : ℝ) ≤ X 0 0 := by
    have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) :=
      (continuous_apply 0).comp (continuous_apply 0)
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim) (Eventually.of_forall hprod_ge)
  have hXY_ne : X ≠ Y := fun hEq ↦ by
    rw [hEq] at hX00
    simp only [Y, diagonal_apply_eq, v, ↓reduceIte] at hX00
    norm_num at hX00
  have hker_ne : LinearMap.ker Y.mulVecLin ≠ ⊥ := fun hbot ↦ by
    let e1 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have he1_mem : e1 ∈ LinearMap.ker Y.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i <;> simp [Y, v, e1, mulVec, dotProduct]
    rw [hbot, Submodule.mem_bot] at he1_mem
    have h0 := congr_fun he1_mem 1
    simp [e1] at h0
  exact ⟨Y, Δ, X, hY_idem, hΔ, hsmall, hlim, hnorm', hXY_ne, hmul, hker_ne, hker⟩

/-- **Zero-idempotent edge case witness**: for `Y = 0` on `Matrix (Fin 2) (Fin 2) ℝ` and
`Δ i = (1 / 2) ^ (i + 1) • 1`, `prodIdemLeft Y Δ` converges to `0`. -/
theorem tendsto_prodIdemLeft_zero_finTwo :
    Tendsto (prodIdemLeft (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun i ↦ ((1 / 2 : ℝ) ^ (i + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) atTop (𝓝 0) := by
  have hY : IsIdempotentElem (0 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [IsIdempotentElem]
  have hΔ : ∀ i, ‖((1 / 2 : ℝ) ^ (i + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
      (1 : ℝ) / 2 ^ (i + 1) := fun i ↦ by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    simp [div_eq_mul_inv, inv_pow]
  obtain ⟨X, hlim, hnorm, _, _⟩ := Matrix.tendsto_prodIdemLeft_half hY zero_le_one hΔ (by simp)
  have hX0 : X = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hnorm) (norm_nonneg X))
  rwa [hX0] at hlim

/-- **Sharpness witness (idempotency required)**: taking `Y = 2 • 1` (non-idempotent) and
`Δ = 0` (`ε = 0`) on `Matrix (Fin 2) (Fin 2) ℝ` yields an unbounded sequence `2 ^ (k + 1) • 1`
that does not converge. -/
theorem exists_not_tendsto_prodIdemLeft_not_isIdempotentElem :
    ∃ (Y : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ IsIdempotentElem Y ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℝ, ¬ Tendsto (prodIdemLeft Y 0) atTop (𝓝 X) := by
  refine ⟨(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), ?_, fun X hlim ↦ ?_⟩
  · intro hIdem
    have h00 := congr_fun (congr_fun hIdem.eq 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  · have hpow : (fun k : ℕ ↦ (prodIdemLeft ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 k) 0 0) =
        fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) := by
      ext k; rw [prodIdemLeft_zero_perturbation]; simp [smul_pow]
    have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) :=
      (continuous_apply 0).comp (continuous_apply 0)
    have hlim00 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) atTop (𝓝 (X 0 0)) := by
      have hcomp := hcont.continuousAt.tendsto.comp hlim
      rwa [Function.comp_def, hpow] at hcomp
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim00) 1 one_pos
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (X 0 0 + 1) (by norm_num : (1 : ℝ) < 2)
    have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (max k N + 1) := by
      gcongr
      · norm_num
      · omega
    have hksmall := hN (max k N) (le_max_right _ _)
    rw [Real.dist_eq] at hksmall
    linarith [hk.le.trans h1, abs_lt.mp hksmall]

/-- **Sharpness witness (geometric decay required)**: taking `Y = 1` (idempotent) and
constant non-decaying perturbation `Δ _ = (-2 : ℝ) • 1` on `Matrix (Fin 2) (Fin 2) ℝ` yields the
oscillating sequence `(-1) ^ (k + 1) • 1`, which does not converge. -/
theorem exists_not_tendsto_prodIdemLeft_not_summable :
    ∃ (Y : Matrix (Fin 2) (Fin 2) ℝ) (Δ : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      IsIdempotentElem Y ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℝ, ¬ Tendsto (prodIdemLeft Y Δ) atTop (𝓝 X) := by
  let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Δ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨Y, Δ, by simp [IsIdempotentElem, Y], fun X hlim ↦ ?_⟩
  have hstep_neg : Y + (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h12 : (1 : ℝ) + (-2 : ℝ) = -1 := by norm_num
    rw [← h12, add_smul, one_smul]
  have hform : ∀ k : ℕ, prodIdemLeft Y Δ k =
      ((-1 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro k
    induction k with
    | zero => rw [prodIdemLeft_zero, pow_one]; exact hstep_neg
    | succ k ih =>
      rw [prodIdemLeft_succ, ih]
      change ((-1 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (Y + (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = _
      rw [hstep_neg, smul_mul_smul_comm, mul_one, ← pow_succ]
  have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) :=
    (continuous_apply 0).comp (continuous_apply 0)
  have hlim00 : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1)) atTop (𝓝 (X 0 0)) := by
    have hcomp := hcont.continuousAt.tendsto.comp hlim
    have heq : (fun k : ℕ ↦ (prodIdemLeft Y Δ k) 0 0) = fun k ↦ (-1 : ℝ) ^ (k + 1) := by
      ext k; rw [hform k]; simp
    rwa [Function.comp_def, heq] at hcomp
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim00) (1 / 2) (by norm_num)
  have heven := hN (2 * N + 1) (by omega)
  have hodd := hN (2 * N) (by omega)
  have h1 : (-1 : ℝ) ^ (2 * N + 1 + 1) = 1 := by
    rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega, pow_mul]; norm_num
  have h2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [h1, Real.dist_eq] at heven
  rw [h2, Real.dist_eq] at hodd
  linarith [abs_lt.mp heven, abs_lt.mp hodd]

end Witnesses

end Matrix
