module

public import PaperLib.NumberTheory.NumberField.SimplestCubic.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Adjoin.Basic

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.PowerBasis

/-!
# Simplest Cubic Orders, Integral Bases, and Real Embeddings

This module defines Shanks's simplest cubic order
$\mathcal{O}_n = \mathbb{Z}[\lambda_0] \subset \mathbb{R}$ and number field
$K_n = \mathbb{Q}(\lambda_0)$ for integers $n \ge 2$, establishes the unit structure of the
three real roots $\lambda_0 > \lambda_1 > \lambda_2$, proves that $\{1, \lambda_0, \lambda_2\}$
is a free $\mathbb{Z}$-basis of $\mathcal{O}_n$, computes $[K_n : \mathbb{Q}] = 3$, and defines
the three real embeddings of $K_n$ and $\mathcal{O}_n$ together with norm $\pm 1$ for units.

## Main declarations

* `PaperLib.NumberField.simplestCubicOrder`, `PaperLib.NumberField.simplestCubicOrder_def`,
  `PaperLib.NumberField.mem_simplestCubicOrder_iff`: the cubic order
  $\mathbb{Z}[\lambda_0] \subset \mathbb{R}$.
* `PaperLib.NumberField.simplestCubicRoot₀_mem_order`,
  `PaperLib.NumberField.simplestCubicRoot₁_mem_order`,
  `PaperLib.NumberField.simplestCubicRoot₂_mem_order`,
  `PaperLib.NumberField.simplestCubicRoot₀_inv_mem_order`,
  `PaperLib.NumberField.simplestCubicRoot₁_inv_mem_order`,
  `PaperLib.NumberField.simplestCubicRoot₂_inv_mem_order`,
  `PaperLib.NumberField.simplestCubicUnit₀`, `PaperLib.NumberField.simplestCubicUnit₁`,
  `PaperLib.NumberField.simplestCubicUnit₂`: membership and unit structure of
  $\lambda_0, \lambda_1, \lambda_2$ in $\mathcal{O}_n^\times$ for $n \ge 2$.
* `PaperLib.NumberField.mem_simplestCubicOrder_iff_exists_int`,
  `PaperLib.NumberField.simplestCubicOrder_basis_unique`: the free $\mathbb{Z}$-basis
  $\{1, \lambda_0, \lambda_2\}$ of $\mathcal{O}_n$ for $n \ge 2$.
* `PaperLib.NumberField.SimplestCubicField`, `PaperLib.NumberField.simplestCubicField_finrank`:
  the cubic number field $K_n = \mathbb{Q}(\lambda_0)$ and $[K_n : \mathbb{Q}] = 3$ for $n \ge 2$.
* `PaperLib.NumberField.simplestCubicEmb₀`, `PaperLib.NumberField.simplestCubicEmb₁`,
  `PaperLib.NumberField.simplestCubicEmb₂`, `PaperLib.NumberField.simplestCubicConj₀`,
  `PaperLib.NumberField.simplestCubicConj₁`, `PaperLib.NumberField.simplestCubicConj₂`,
  `PaperLib.NumberField.abs_simplestCubicConj_prod_eq_one`,
  `PaperLib.NumberField.abs_simplestCubic_conjugates_prod_eq_one`: the three real embeddings of
  $K_n$ and $\mathcal{O}_n$ and norm $\pm 1$ for units in $\mathcal{O}_n^\times$.
-/

public section

open IntermediateField Polynomial

namespace PaperLib.NumberField

/-! ### 1. Simplest cubic order and unit structure of `λ₀, λ₁, λ₂` -/

/-- Shanks's simplest cubic order `ℤ[simplestCubicRoot₀ n] ⊆ ℝ`. -/
noncomputable def simplestCubicOrder (n : ℤ) : Subring ℝ :=
  (Algebra.adjoin ℤ {simplestCubicRoot₀ n}).toSubring

/-- Definitional expansion of `PaperLib.NumberField.simplestCubicOrder`. -/
theorem simplestCubicOrder_def (n : ℤ) :
    simplestCubicOrder n = (Algebra.adjoin ℤ {simplestCubicRoot₀ n}).toSubring := by
  rfl

/-- Membership characterization for `PaperLib.NumberField.simplestCubicOrder`. -/
theorem mem_simplestCubicOrder_iff (n : ℤ) (x : ℝ) :
    x ∈ simplestCubicOrder n ↔ x ∈ Algebra.adjoin ℤ {simplestCubicRoot₀ n} := by
  rfl

private lemma simplestCubicRoot₀_add_one_ne_zero {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n + 1 ≠ 0 := by
  linarith [simplestCubicRoot₀_pos hn]

private lemma simplestCubicRoot₁_neg {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n < 0 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  have hid : -1 / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := neg_div _ _
  linarith [simplestCubicRoot₁_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 2)]

private lemma simplestCubicRoot₂_lt_neg_one {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n < -1 := by
  have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr (by omega)
  linarith [simplestCubicRoot₂_lt hn, one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1)]

private lemma simplestCubicRoot₂_eq_poly {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n =
      -(simplestCubicRoot₀ n) ^ 2 + ((n : ℝ) - 1) * simplestCubicRoot₀ n + ((n : ℝ) + 1) := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hev := simplestCubicRoot₀_eval hn
  rw [Polynomial.simplestCubic_eval] at hev
  rw [simplestCubicRoot₂_def]
  field_simp
  linear_combination hev

private lemma simplestCubicRoot₀_inv_eq {n : ℤ} (hn : 2 ≤ n) :
    (simplestCubicRoot₀ n)⁻¹ = -1 - simplestCubicRoot₂ n := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  rw [simplestCubicRoot₂_def]
  field_simp
  ring

private lemma simplestCubicRoot₁_inv_eq {n : ℤ} (hn : 2 ≤ n) :
    (simplestCubicRoot₁ n)⁻¹ = -1 - simplestCubicRoot₀ n := by
  have _hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := simplestCubicRoot₀_add_one_ne_zero hn
  rw [simplestCubicRoot₁_def]
  field_simp
  ring

private lemma simplestCubicRoot₂_inv_eq {n : ℤ} (hn : 2 ≤ n) :
    (simplestCubicRoot₂ n)⁻¹ =
      -(n : ℝ) + simplestCubicRoot₀ n + simplestCubicRoot₂ n := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := simplestCubicRoot₀_add_one_ne_zero hn
  have hev := simplestCubicRoot₀_eval hn
  rw [Polynomial.simplestCubic_eval] at hev
  rw [simplestCubicRoot₂_def]
  field_simp
  linear_combination -hev

/-- For `n ≥ 2`, `simplestCubicRoot₀ n` belongs to `simplestCubicOrder n`. -/
theorem simplestCubicRoot₀_mem_order {n : ℤ} (_hn : 2 ≤ n) :
    simplestCubicRoot₀ n ∈ simplestCubicOrder n :=
  Algebra.subset_adjoin rfl

/-- For `n ≥ 2`, `simplestCubicRoot₂ n` belongs to `simplestCubicOrder n`. -/
theorem simplestCubicRoot₂_mem_order {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₂ n ∈ simplestCubicOrder n := by
  rw [simplestCubicRoot₂_eq_poly hn]
  have hr0 : simplestCubicRoot₀ n ∈ simplestCubicOrder n := simplestCubicRoot₀_mem_order hn
  have hn' : ((n - 1 : ℤ) : ℝ) ∈ simplestCubicOrder n := intCast_mem _ _
  have hn1 : ((n + 1 : ℤ) : ℝ) ∈ simplestCubicOrder n := intCast_mem _ _
  push_cast at hn' hn1
  exact add_mem (add_mem (neg_mem (pow_mem hr0 2)) (mul_mem hn' hr0)) hn1

/-- For `n ≥ 2`, `simplestCubicRoot₁ n` belongs to `simplestCubicOrder n`. -/
theorem simplestCubicRoot₁_mem_order {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₁ n ∈ simplestCubicOrder n := by
  have hid : simplestCubicRoot₁ n =
      ((n - 1 : ℤ) : ℝ) - simplestCubicRoot₀ n - simplestCubicRoot₂ n := by
    push_cast
    linarith [simplestCubicRoot_sum_eq hn]
  rw [hid]
  exact sub_mem (sub_mem (intCast_mem _ _) (simplestCubicRoot₀_mem_order hn))
    (simplestCubicRoot₂_mem_order hn)

/-- For `n ≥ 2`, `(simplestCubicRoot₀ n)⁻¹` belongs to `simplestCubicOrder n`. -/
theorem simplestCubicRoot₀_inv_mem_order {n : ℤ} (hn : 2 ≤ n) :
    (simplestCubicRoot₀ n)⁻¹ ∈ simplestCubicOrder n := by
  rw [simplestCubicRoot₀_inv_eq hn]
  exact sub_mem (neg_mem (one_mem _)) (simplestCubicRoot₂_mem_order hn)

/-- For `n ≥ 2`, `(simplestCubicRoot₁ n)⁻¹` belongs to `simplestCubicOrder n`. -/
theorem simplestCubicRoot₁_inv_mem_order {n : ℤ} (hn : 2 ≤ n) :
    (simplestCubicRoot₁ n)⁻¹ ∈ simplestCubicOrder n := by
  rw [simplestCubicRoot₁_inv_eq hn]
  exact sub_mem (neg_mem (one_mem _)) (simplestCubicRoot₀_mem_order hn)

/-- For `n ≥ 2`, `(simplestCubicRoot₂ n)⁻¹` belongs to `simplestCubicOrder n`. -/
theorem simplestCubicRoot₂_inv_mem_order {n : ℤ} (hn : 2 ≤ n) :
    (simplestCubicRoot₂ n)⁻¹ ∈ simplestCubicOrder n := by
  rw [simplestCubicRoot₂_inv_eq hn]
  exact add_mem (add_mem (neg_mem (intCast_mem _ n)) (simplestCubicRoot₀_mem_order hn))
    (simplestCubicRoot₂_mem_order hn)

/-- For `n ≥ 2`, `simplestCubicRoot₀ n` as a unit of `simplestCubicOrder n`. -/
noncomputable def simplestCubicUnit₀ (n : ℤ) (hn : 2 ≤ n) : (simplestCubicOrder n)ˣ where
  val := ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩
  inv := ⟨(simplestCubicRoot₀ n)⁻¹, simplestCubicRoot₀_inv_mem_order hn⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (simplestCubicRoot₀_pos hn).ne')
  inv_val := Subtype.ext (inv_mul_cancel₀ (simplestCubicRoot₀_pos hn).ne')

/-- For `n ≥ 2`, `simplestCubicRoot₁ n` as a unit of `simplestCubicOrder n`. -/
noncomputable def simplestCubicUnit₁ (n : ℤ) (hn : 2 ≤ n) : (simplestCubicOrder n)ˣ where
  val := ⟨simplestCubicRoot₁ n, simplestCubicRoot₁_mem_order hn⟩
  inv := ⟨(simplestCubicRoot₁ n)⁻¹, simplestCubicRoot₁_inv_mem_order hn⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (simplestCubicRoot₁_neg hn).ne)
  inv_val := Subtype.ext (inv_mul_cancel₀ (simplestCubicRoot₁_neg hn).ne)

/-- For `n ≥ 2`, `simplestCubicRoot₂ n` as a unit of `simplestCubicOrder n`. -/
noncomputable def simplestCubicUnit₂ (n : ℤ) (hn : 2 ≤ n) : (simplestCubicOrder n)ˣ where
  val := ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩
  inv := ⟨(simplestCubicRoot₂ n)⁻¹, simplestCubicRoot₂_inv_mem_order hn⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (by linarith [simplestCubicRoot₂_lt_neg_one hn]))
  inv_val := Subtype.ext (inv_mul_cancel₀ (by linarith [simplestCubicRoot₂_lt_neg_one hn]))

/-- Real coercion of `PaperLib.NumberField.simplestCubicUnit₀`. -/
@[simp, grind =]
theorem coe_simplestCubicUnit₀ (n : ℤ) (hn : 2 ≤ n) :
    ((simplestCubicUnit₀ n hn : simplestCubicOrder n) : ℝ) = simplestCubicRoot₀ n := by
  rfl

/-- Real coercion of `PaperLib.NumberField.simplestCubicUnit₁`. -/
@[simp, grind =]
theorem coe_simplestCubicUnit₁ (n : ℤ) (hn : 2 ≤ n) :
    ((simplestCubicUnit₁ n hn : simplestCubicOrder n) : ℝ) = simplestCubicRoot₁ n := by
  rfl

/-- Real coercion of `PaperLib.NumberField.simplestCubicUnit₂`. -/
@[simp, grind =]
theorem coe_simplestCubicUnit₂ (n : ℤ) (hn : 2 ≤ n) :
    ((simplestCubicUnit₂ n hn : simplestCubicOrder n) : ℝ) = simplestCubicRoot₂ n := by
  rfl

/-! ### 2. Integral basis `{1, λ₀, λ₂}` and cubic number field `ℚ(λ₀)` -/

private lemma simplestCubicRoot₀_mul_root₂ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n * simplestCubicRoot₂ n = -1 - simplestCubicRoot₀ n := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  rw [simplestCubicRoot₂_def]
  field_simp
  ring

private lemma pow_simplestCubicRoot₀_mem_basis_span {n : ℤ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ∃ p q r : ℤ,
      simplestCubicRoot₀ n ^ k =
        (p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n
  | 0 => ⟨1, 0, 0, by simp⟩
  | k + 1 => by
    obtain ⟨p, q, r, hk⟩ := pow_simplestCubicRoot₀_mem_basis_span hn k
    refine ⟨q * (n + 1) - r, p + q * (n - 1) - r, -q, ?_⟩
    have hsq : simplestCubicRoot₀ n ^ 2 =
        ((n : ℝ) + 1) + ((n : ℝ) - 1) * simplestCubicRoot₀ n - simplestCubicRoot₂ n := by
      linarith [simplestCubicRoot₂_eq_poly hn]
    have hmul : simplestCubicRoot₀ n * simplestCubicRoot₂ n = -1 - simplestCubicRoot₀ n :=
      simplestCubicRoot₀_mul_root₂ hn
    rw [pow_succ, hk]
    push_cast
    linear_combination (q : ℝ) * hsq + (r : ℝ) * hmul

/-- Integral basis representation for `simplestCubicOrder n` (`n ≥ 2`): every element of
`ℤ[simplestCubicRoot₀ n]` is an integer linear combination of `1`, `simplestCubicRoot₀ n`, and
`simplestCubicRoot₂ n`. -/
theorem mem_simplestCubicOrder_iff_exists_int {n : ℤ} (hn : 2 ≤ n) (x : ℝ) :
    x ∈ simplestCubicOrder n ↔
      ∃ p q r : ℤ,
        x = (p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n := by
  constructor
  · intro hx
    rw [mem_simplestCubicOrder_iff, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨P, rfl⟩ := hx
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      obtain ⟨p₁, q₁, r₁, h₁⟩ := hP
      obtain ⟨p₂, q₂, r₂, h₂⟩ := hQ
      refine ⟨p₁ + p₂, q₁ + q₂, r₁ + r₂, ?_⟩
      rw [map_add, h₁, h₂]
      push_cast
      ring
    | monomial k a =>
      obtain ⟨p, q, r, hk⟩ := pow_simplestCubicRoot₀_mem_basis_span hn k
      refine ⟨a * p, a * q, a * r, ?_⟩
      simp [hk]
      ring
  · rintro ⟨p, q, r, rfl⟩
    exact add_mem (add_mem (intCast_mem _ p)
      (mul_mem (intCast_mem _ q) (simplestCubicRoot₀_mem_order hn)))
      (mul_mem (intCast_mem _ r) (simplestCubicRoot₂_mem_order hn))

private lemma aeval_simplestCubic_rat (n : ℤ) (x : ℝ) :
    Polynomial.aeval x ((Polynomial.simplestCubic n).map (Int.castRingHom ℚ)) =
      ((Polynomial.simplestCubic n).map (Int.castRingHom ℝ)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
  exact congrArg (fun f : ℤ →+* ℝ ↦ Polynomial.eval₂ f x (Polynomial.simplestCubic n))
    (Subsingleton.elim _ _)

private lemma aeval_simplestCubic_dvd_of_aeval_eq_zero {n : ℤ} (hn : 2 ≤ n) {P : ℚ[X]}
    (hP : Polynomial.aeval (simplestCubicRoot₀ n) P = 0) :
    (Polynomial.simplestCubic n).map (Int.castRingHom ℚ) ∣ P := by
  by_contra hndvd
  obtain ⟨A, B, hAB⟩ :=
    (Polynomial.irreducible_simplestCubic_rat n).coprime_iff_not_dvd.mpr hndvd
  have hev := congrArg (Polynomial.aeval (simplestCubicRoot₀ n)) hAB
  simp [aeval_simplestCubic_rat, simplestCubicRoot₀_eval hn, hP] at hev

/-- Uniqueness of coordinates in the integral basis `{1, simplestCubicRoot₀ n,
simplestCubicRoot₂ n}` of `simplestCubicOrder n` for `n ≥ 2`. -/
theorem simplestCubicOrder_basis_unique {n : ℤ} (hn : 2 ≤ n) {p q r : ℤ}
    (h : (p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  let P : ℚ[X] :=
    C (-r : ℚ) * X ^ 2 + C (q + r * (n - 1) : ℚ) * X + C (p + r * (n + 1) : ℚ)
  have hP_eval : Polynomial.aeval (simplestCubicRoot₀ n) P = 0 := by
    simp only [P, map_add, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast]
    push_cast
    rw [simplestCubicRoot₂_eq_poly hn] at h
    linear_combination h
  have hdvd := aeval_simplestCubic_dvd_of_aeval_eq_zero hn hP_eval
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
      Polynomial.simplestCubic_natDegree] at hdeg
    have hP_deg : P.natDegree ≤ 2 := by simp only [P]; compute_degree!
    omega
  have hr : r = 0 := by
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 2) hP_zero
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
    norm_num at hc
    exact hc
  subst hr
  have hq : q = 0 := by
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hP_zero
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
    norm_num at hc
    exact hc
  subst hq
  have hp : p = 0 := by
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 0) hP_zero
    simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
    norm_num at hc
    exact hc
  exact ⟨hp, rfl, rfl⟩

/-- Shanks's simplest cubic number field `ℚ(simplestCubicRoot₀ n) ⊆ ℝ`. -/
abbrev SimplestCubicField (n : ℤ) : Type :=
  IntermediateField.adjoin ℚ ({simplestCubicRoot₀ n} : Set ℝ)

private lemma isIntegral_int_simplestCubicRoot₀ {n : ℤ} (hn : 2 ≤ n) :
    IsIntegral ℤ (simplestCubicRoot₀ n) := by
  refine ⟨Polynomial.simplestCubic n, Polynomial.simplestCubic_monic n, ?_⟩
  have h := simplestCubicRoot₀_eval hn
  rw [Polynomial.eval_map] at h
  exact (congrArg (fun f : ℤ →+* ℝ ↦ Polynomial.eval₂ f (simplestCubicRoot₀ n)
    (Polynomial.simplestCubic n)) (Subsingleton.elim _ _)).trans h

private lemma minpoly_rat_simplestCubicRoot₀ {n : ℤ} (hn : 2 ≤ n) :
    minpoly ℚ (simplestCubicRoot₀ n) =
      (Polynomial.simplestCubic n).map (Int.castRingHom ℚ) := by
  refine (minpoly.eq_of_irreducible_of_monic
    (Polynomial.irreducible_simplestCubic_rat n) ?_
    ((Polynomial.simplestCubic_monic n).map _)).symm
  rw [aeval_simplestCubic_rat]
  exact simplestCubicRoot₀_eval hn

/-- For `n ≥ 2`, the degree `[ℚ(simplestCubicRoot₀ n) : ℚ]` equals `3`. -/
theorem simplestCubicField_finrank {n : ℤ} (hn : 2 ≤ n) :
    Module.finrank ℚ (SimplestCubicField n) = 3 := by
  have hintQ : IsIntegral ℚ (simplestCubicRoot₀ n) :=
    (isIntegral_int_simplestCubicRoot₀ hn).tower_top
  rw [IntermediateField.adjoin.finrank hintQ, minpoly_rat_simplestCubicRoot₀ hn,
    Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
    Polynomial.simplestCubic_natDegree]

/-! ### 3. Conjugate embeddings and norm `±1` for units -/

private lemma mem_simplestCubicField_of_mem_order {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n) :
    w.1 ∈ IntermediateField.adjoin ℚ ({simplestCubicRoot₀ n} : Set ℝ) := by
  obtain ⟨p, q, r, hw⟩ := (mem_simplestCubicOrder_iff_exists_int hn w.1).mp w.2
  have h0 : simplestCubicRoot₀ n ∈ IntermediateField.adjoin ℚ ({simplestCubicRoot₀ n} : Set ℝ) :=
    IntermediateField.mem_adjoin_simple_self ℚ _
  have h2 : simplestCubicRoot₂ n ∈ IntermediateField.adjoin ℚ ({simplestCubicRoot₀ n} : Set ℝ) := by
    rw [simplestCubicRoot₂_eq_poly hn]
    have hn1 : ((n : ℝ) - 1) ∈
        IntermediateField.adjoin ℚ ({simplestCubicRoot₀ n} : Set ℝ) :=
      sub_mem (intCast_mem _ n) (one_mem _)
    have hn2 : ((n : ℝ) + 1) ∈
        IntermediateField.adjoin ℚ ({simplestCubicRoot₀ n} : Set ℝ) :=
      add_mem (intCast_mem _ n) (one_mem _)
    exact add_mem (add_mem (neg_mem (pow_mem h0 2)) (mul_mem hn1 h0)) hn2
  rw [hw]
  exact add_mem (add_mem (intCast_mem _ p) (mul_mem (intCast_mem _ q) h0))
    (mul_mem (intCast_mem _ r) h2)

private noncomputable def orderToField {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicOrder n →+* SimplestCubicField n where
  toFun w := ⟨w.1, mem_simplestCubicField_of_mem_order hn w⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma aeval_minpoly_rat_gen_root₁ {n : ℤ} (hn : 2 ≤ n) :
    Polynomial.aeval (simplestCubicRoot₁ n)
      (minpoly ℚ (IntermediateField.adjoin.powerBasis (K := ℚ) (L := ℝ)
        (isIntegral_int_simplestCubicRoot₀ hn).tower_top).gen) = 0 := by
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
    minpoly_rat_simplestCubicRoot₀ hn, aeval_simplestCubic_rat]
  exact simplestCubicRoot₁_eval hn

private lemma aeval_minpoly_rat_gen_root₂ {n : ℤ} (hn : 2 ≤ n) :
    Polynomial.aeval (simplestCubicRoot₂ n)
      (minpoly ℚ (IntermediateField.adjoin.powerBasis (K := ℚ) (L := ℝ)
        (isIntegral_int_simplestCubicRoot₀ hn).tower_top).gen) = 0 := by
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
    minpoly_rat_simplestCubicRoot₀ hn, aeval_simplestCubic_rat]
  exact simplestCubicRoot₂_eval hn

/-- The identity real embedding `SimplestCubicField n →ₐ[ℚ] ℝ` sending
`simplestCubicRoot₀ n ↦ simplestCubicRoot₀ n` (`n ≥ 2`). -/
noncomputable def simplestCubicEmb₀ {n : ℤ} (_hn : 2 ≤ n) : SimplestCubicField n →ₐ[ℚ] ℝ :=
  (IntermediateField.adjoin ℚ ({simplestCubicRoot₀ n} : Set ℝ)).val

/-- The second real embedding `SimplestCubicField n →ₐ[ℚ] ℝ` sending
`simplestCubicRoot₀ n ↦ simplestCubicRoot₁ n` (`n ≥ 2`). -/
noncomputable def simplestCubicEmb₁ {n : ℤ} (hn : 2 ≤ n) : SimplestCubicField n →ₐ[ℚ] ℝ :=
  (IntermediateField.adjoin.powerBasis (K := ℚ) (L := ℝ)
    (isIntegral_int_simplestCubicRoot₀ hn).tower_top).lift
    (simplestCubicRoot₁ n) (aeval_minpoly_rat_gen_root₁ hn)

/-- The third real embedding `SimplestCubicField n →ₐ[ℚ] ℝ` sending
`simplestCubicRoot₀ n ↦ simplestCubicRoot₂ n` (`n ≥ 2`). -/
noncomputable def simplestCubicEmb₂ {n : ℤ} (hn : 2 ≤ n) : SimplestCubicField n →ₐ[ℚ] ℝ :=
  (IntermediateField.adjoin.powerBasis (K := ℚ) (L := ℝ)
    (isIntegral_int_simplestCubicRoot₀ hn).tower_top).lift
    (simplestCubicRoot₂ n) (aeval_minpoly_rat_gen_root₂ hn)

/-- The identity real ring embedding `simplestCubicOrder n →+* ℝ` (`n ≥ 2`). -/
noncomputable def simplestCubicConj₀ {n : ℤ} (hn : 2 ≤ n) : simplestCubicOrder n →+* ℝ :=
  (simplestCubicEmb₀ hn).toRingHom.comp (orderToField hn)

/-- The second real ring embedding `simplestCubicOrder n →+* ℝ` sending
`simplestCubicRoot₀ n ↦ simplestCubicRoot₁ n` (`n ≥ 2`). -/
noncomputable def simplestCubicConj₁ {n : ℤ} (hn : 2 ≤ n) : simplestCubicOrder n →+* ℝ :=
  (simplestCubicEmb₁ hn).toRingHom.comp (orderToField hn)

/-- The third real ring embedding `simplestCubicOrder n →+* ℝ` sending
`simplestCubicRoot₀ n ↦ simplestCubicRoot₂ n` (`n ≥ 2`). -/
noncomputable def simplestCubicConj₂ {n : ℤ} (hn : 2 ≤ n) : simplestCubicOrder n →+* ℝ :=
  (simplestCubicEmb₂ hn).toRingHom.comp (orderToField hn)

@[simp]
theorem simplestCubicConj₀_apply {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n) :
    simplestCubicConj₀ hn w = (w : ℝ) := by
  rfl

@[simp]
theorem simplestCubicConj₁_root₀ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₁ hn ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ =
      simplestCubicRoot₁ n := by
  let pb := IntermediateField.adjoin.powerBasis (K := ℚ) (L := ℝ)
    (isIntegral_int_simplestCubicRoot₀ hn).tower_top
  have hgen : orderToField hn ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ =
      pb.gen :=
    (IntermediateField.adjoin.powerBasis_gen (K := ℚ) (L := ℝ)
      (isIntegral_int_simplestCubicRoot₀ hn).tower_top).symm
  rw [simplestCubicConj₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hgen]
  exact pb.lift_gen _ _

@[simp]
theorem simplestCubicConj₂_root₀ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₂ hn ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ =
      simplestCubicRoot₂ n := by
  let pb := IntermediateField.adjoin.powerBasis (K := ℚ) (L := ℝ)
    (isIntegral_int_simplestCubicRoot₀ hn).tower_top
  have hgen : orderToField hn ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ =
      pb.gen :=
    (IntermediateField.adjoin.powerBasis_gen (K := ℚ) (L := ℝ)
      (isIntegral_int_simplestCubicRoot₀ hn).tower_top).symm
  rw [simplestCubicConj₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hgen]
  exact pb.lift_gen _ _

@[simp]
theorem simplestCubicConj₁_root₂ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₁ hn ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ =
      simplestCubicRoot₀ n := by
  have heq : (⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ : simplestCubicOrder n) =
      -⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ ^ 2 +
        ((n - 1 : ℤ) : simplestCubicOrder n) *
          ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ +
        ((n + 1 : ℤ) : simplestCubicOrder n) := by
    ext; push_cast; exact simplestCubicRoot₂_eq_poly hn
  rw [heq, map_add, map_add, map_neg, map_pow, map_mul, map_intCast, map_intCast,
    simplestCubicConj₁_root₀ hn]
  have _hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := simplestCubicRoot₀_add_one_ne_zero hn
  have hev := simplestCubicRoot₀_eval hn
  rw [Polynomial.simplestCubic_eval] at hev
  rw [simplestCubicRoot₁_def]
  push_cast; field_simp; linear_combination -hev

@[simp]
theorem simplestCubicConj₂_root₂ {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicConj₂ hn ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ =
      simplestCubicRoot₁ n := by
  have heq : (⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ : simplestCubicOrder n) =
      -⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ ^ 2 +
        ((n - 1 : ℤ) : simplestCubicOrder n) *
          ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ +
        ((n + 1 : ℤ) : simplestCubicOrder n) := by
    ext; push_cast; exact simplestCubicRoot₂_eq_poly hn
  rw [heq, map_add, map_add, map_neg, map_pow, map_mul, map_intCast, map_intCast,
    simplestCubicConj₂_root₀ hn]
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := simplestCubicRoot₀_add_one_ne_zero hn
  have hev := simplestCubicRoot₀_eval hn
  rw [Polynomial.simplestCubic_eval] at hev
  rw [simplestCubicRoot₁_def, simplestCubicRoot₂_def]
  push_cast; field_simp; linear_combination hev

/-- Explicit conjugate formulas on `{1, simplestCubicRoot₀ n, simplestCubicRoot₂ n}` coordinates
for `n ≥ 2`. -/
theorem simplestCubicConj_eq_of_basis {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n)
    {p q r : ℤ}
    (hw : (w : ℝ) = (p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n) :
    simplestCubicConj₀ hn w =
        (p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n ∧
      simplestCubicConj₁ hn w =
        (p : ℝ) + (q : ℝ) * simplestCubicRoot₁ n + (r : ℝ) * simplestCubicRoot₀ n ∧
      simplestCubicConj₂ hn w =
        (p : ℝ) + (q : ℝ) * simplestCubicRoot₂ n + (r : ℝ) * simplestCubicRoot₁ n := by
  have heq : w = (p : simplestCubicOrder n) +
      (q : simplestCubicOrder n) * ⟨simplestCubicRoot₀ n, simplestCubicRoot₀_mem_order hn⟩ +
      (r : simplestCubicOrder n) * ⟨simplestCubicRoot₂ n, simplestCubicRoot₂_mem_order hn⟩ := by
    ext; push_cast; exact hw
  refine ⟨by rw [simplestCubicConj₀_apply, hw], ?_, ?_⟩ <;> · rw [heq]; simp

private lemma simplestCubicRoot_pair_sum {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n * simplestCubicRoot₁ n +
        simplestCubicRoot₁ n * simplestCubicRoot₂ n +
        simplestCubicRoot₂ n * simplestCubicRoot₀ n =
      -((n : ℝ) + 2) := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := simplestCubicRoot₀_add_one_ne_zero hn
  have hev := simplestCubicRoot₀_eval hn
  rw [Polynomial.simplestCubic_eval] at hev
  rw [simplestCubicRoot₁_def, simplestCubicRoot₂_def]
  field_simp; linear_combination -hev

private lemma simplestCubicRoot_cyclic_sq_mul {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n ^ 2 * simplestCubicRoot₁ n +
        simplestCubicRoot₁ n ^ 2 * simplestCubicRoot₂ n +
        simplestCubicRoot₂ n ^ 2 * simplestCubicRoot₀ n = 3 := by
  have hr0 : simplestCubicRoot₀ n ≠ 0 := (simplestCubicRoot₀_pos hn).ne'
  have hr1 : simplestCubicRoot₀ n + 1 ≠ 0 := simplestCubicRoot₀_add_one_ne_zero hn
  rw [simplestCubicRoot₁_def, simplestCubicRoot₂_def]
  field_simp; ring

private lemma simplestCubicRoot_cyclic_mul_sq {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n * simplestCubicRoot₁ n ^ 2 +
        simplestCubicRoot₁ n * simplestCubicRoot₂ n ^ 2 +
        simplestCubicRoot₂ n * simplestCubicRoot₀ n ^ 2 =
      -((n : ℝ) ^ 2 + (n : ℝ) + 4) := by
  have hs1 := simplestCubicRoot_sum_eq hn
  have hs2 := simplestCubicRoot_pair_sum hn
  have hs3 := simplestCubicRoot_prod_eq_one hn
  have hc1 := simplestCubicRoot_cyclic_sq_mul hn
  linear_combination
    (simplestCubicRoot₀ n * simplestCubicRoot₁ n +
      simplestCubicRoot₁ n * simplestCubicRoot₂ n +
      simplestCubicRoot₂ n * simplestCubicRoot₀ n) * hs1 +
    ((n : ℝ) - 1) * hs2 - 3 * hs3 - hc1

private lemma simplestCubicRoot_sum_sq {n : ℤ} (hn : 2 ≤ n) :
    simplestCubicRoot₀ n ^ 2 + simplestCubicRoot₁ n ^ 2 + simplestCubicRoot₂ n ^ 2 =
      (n : ℝ) ^ 2 + 5 := by
  have hs1 := simplestCubicRoot_sum_eq hn
  have hs2 := simplestCubicRoot_pair_sum hn
  linear_combination
    (simplestCubicRoot₀ n + simplestCubicRoot₁ n + simplestCubicRoot₂ n + ((n : ℝ) - 1)) * hs1 -
    2 * hs2

private def simplestCubicNormInt (n p q r : ℤ) : ℤ :=
  p ^ 3 + p ^ 2 * (q + r) * (n - 1) - p * (q ^ 2 + r ^ 2) * (n + 2) +
    p * q * r * (n ^ 2 - n + 3) + q ^ 3 + r ^ 3 -
    q ^ 2 * r * (n ^ 2 + n + 4) + 3 * q * r ^ 2

private lemma simplestCubicConj_prod_eq_normInt {n : ℤ} (hn : 2 ≤ n)
    (w : simplestCubicOrder n) {p q r : ℤ}
    (hw : (w : ℝ) = (p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n) :
    simplestCubicConj₀ hn w * simplestCubicConj₁ hn w * simplestCubicConj₂ hn w =
      (simplestCubicNormInt n p q r : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := simplestCubicConj_eq_of_basis hn w hw
  rw [h0, h1, h2, simplestCubicNormInt]
  have hs1 := simplestCubicRoot_sum_eq hn
  have hs2 := simplestCubicRoot_pair_sum hn
  have hs3 := simplestCubicRoot_prod_eq_one hn
  have hsq := simplestCubicRoot_sum_sq hn
  have hc1 := simplestCubicRoot_cyclic_sq_mul hn
  have hc2 := simplestCubicRoot_cyclic_mul_sq hn
  push_cast
  linear_combination
    ((p : ℝ) ^ 2 * ((q : ℝ) + (r : ℝ))) * hs1 +
    ((p : ℝ) * ((q : ℝ) ^ 2 + (r : ℝ) ^ 2) + (p : ℝ) * (q : ℝ) * (r : ℝ)) * hs2 +
    ((p : ℝ) * (q : ℝ) * (r : ℝ)) * hsq +
    ((q : ℝ) ^ 3 + (r : ℝ) ^ 3) * hs3 +
    ((q : ℝ) ^ 2 * (r : ℝ)) * hc2 +
    ((q : ℝ) * (r : ℝ) ^ 2) * hc1

/-- Every element `w` of `simplestCubicOrder n` (`n ≥ 2`) has integer norm
`simplestCubicConj₀ hn w * simplestCubicConj₁ hn w * simplestCubicConj₂ hn w ∈ ℤ`. -/
theorem exists_int_simplestCubicConj_prod {n : ℤ} (hn : 2 ≤ n) (w : simplestCubicOrder n) :
    ∃ m : ℤ, simplestCubicConj₀ hn w * simplestCubicConj₁ hn w * simplestCubicConj₂ hn w = m := by
  obtain ⟨p, q, r, hw⟩ := (mem_simplestCubicOrder_iff_exists_int hn w.1).mp w.2
  exact ⟨simplestCubicNormInt n p q r, simplestCubicConj_prod_eq_normInt hn w hw⟩

/-- Every unit `u` of `simplestCubicOrder n` (`n ≥ 2`) has norm `±1`:
`|simplestCubicConj₀ hn u * simplestCubicConj₁ hn u * simplestCubicConj₂ hn u| = 1`. -/
theorem abs_simplestCubicConj_prod_eq_one {n : ℤ} (hn : 2 ≤ n) (u : (simplestCubicOrder n)ˣ) :
    |simplestCubicConj₀ hn u * simplestCubicConj₁ hn u * simplestCubicConj₂ hn u| = 1 := by
  obtain ⟨m, hm⟩ := exists_int_simplestCubicConj_prod hn u
  obtain ⟨m', hm'⟩ := exists_int_simplestCubicConj_prod hn (u⁻¹ : (simplestCubicOrder n)ˣ)
  have hmul : (m : ℝ) * (m' : ℝ) = 1 := by
    rw [← hm, ← hm']
    calc (simplestCubicConj₀ hn u * simplestCubicConj₁ hn u * simplestCubicConj₂ hn u) *
          (simplestCubicConj₀ hn (u⁻¹ : (simplestCubicOrder n)ˣ) *
            simplestCubicConj₁ hn (u⁻¹ : (simplestCubicOrder n)ˣ) *
            simplestCubicConj₂ hn (u⁻¹ : (simplestCubicOrder n)ˣ))
        = (simplestCubicConj₀ hn u * simplestCubicConj₀ hn (u⁻¹ : (simplestCubicOrder n)ˣ)) *
          (simplestCubicConj₁ hn u * simplestCubicConj₁ hn (u⁻¹ : (simplestCubicOrder n)ˣ)) *
          (simplestCubicConj₂ hn u * simplestCubicConj₂ hn (u⁻¹ : (simplestCubicOrder n)ˣ)) := by
            ring
      _ = simplestCubicConj₀ hn ((u * u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) *
          simplestCubicConj₁ hn ((u * u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) *
          simplestCubicConj₂ hn ((u * u⁻¹ : (simplestCubicOrder n)ˣ) : simplestCubicOrder n) := by
            simp only [Units.val_mul, map_mul]
      _ = 1 := by simp
  have hmulZ : m * m' = 1 := by exact_mod_cast hmul
  rw [hm]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmulZ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num

/-- Coordinate form of norm `±1` for units in `(simplestCubicOrder n)ˣ` (`n ≥ 2`). -/
theorem abs_simplestCubic_conjugates_prod_eq_one {n : ℤ} (hn : 2 ≤ n)
    (u : (simplestCubicOrder n)ˣ) {p q r : ℤ}
    (hu : (u : ℝ) = (p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n) :
    |((p : ℝ) + (q : ℝ) * simplestCubicRoot₀ n + (r : ℝ) * simplestCubicRoot₂ n) *
      ((p : ℝ) + (q : ℝ) * simplestCubicRoot₁ n + (r : ℝ) * simplestCubicRoot₀ n) *
      ((p : ℝ) + (q : ℝ) * simplestCubicRoot₂ n + (r : ℝ) * simplestCubicRoot₁ n)| = 1 := by
  obtain ⟨h0, h1, h2⟩ := simplestCubicConj_eq_of_basis hn u hu
  rw [← h0, ← h1, ← h2]
  exact abs_simplestCubicConj_prod_eq_one hn u

end PaperLib.NumberField

end
