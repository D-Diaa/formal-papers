module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Graded Hilbert Polynomials for Homogeneous Ideals in Polynomial Rings

This module develops the elementary Hilbert–Serre polynomial theory for homogeneous ideals in
`S = MvPolynomial (Fin (m + 1)) F` over an arbitrary field `F : Type u`:

1. **Graded exact sequence** (`hilbertFn_eq_colon_add_sup`): for any homogeneous ideal `I ⊆ S` and
   homogeneous `f ∈ S_Δ`, `hilbertFn I t = hilbertFn (I : {f}) (t - Δ) + hilbertFn (I ⊔ ⟨f⟩) t`
   for all `t ≥ Δ`.
2. **Hilbert–Serre polynomial theorem** (`hasHilbertPoly_hilbertPoly`): by Noetherian induction on
   homogeneous ideals, `hilbertFn I t` eventually equals a unique rational polynomial
   `hilbertPoly I : Polynomial ℚ`.
3. **Dimension upper bound** (`hilbertPoly_natDegree_add_one_le_ringKrullDim`): whenever
   `hilbertPoly I ≠ 0`, `(hilbertPoly I).natDegree + 1 ≤ ringKrullDim (S ⧸ I)`.

## Main definitions

- `PaperLib.GradedAlgebra.polyDiff`: backward difference `P(X) - P(X - Δ)` on `Polynomial ℚ`.
- `PaperLib.GradedAlgebra.IsHomogeneousIdeal`: componentwise homogeneity predicate for ideals of
  `MvPolynomial (Fin (m + 1)) F`.
- `PaperLib.GradedAlgebra.gradedQuotientPiece`: degree-`t` graded piece of `S ⧸ I`.
- `PaperLib.GradedAlgebra.hilbertFn`: Hilbert function `t ↦ finrank F (gradedQuotientPiece I t)`.
- `PaperLib.GradedAlgebra.HasHilbertPoly`: eventual polynomial agreement predicate.
- `PaperLib.GradedAlgebra.hilbertPoly`: Hilbert polynomial of a homogeneous ideal `I`.
- `PaperLib.GradedAlgebra.hilbertDegQ`: normalized projective degree `r! * leadingCoeff`.

## Main results

- `PaperLib.GradedAlgebra.hilbertFn_eq_colon_add_sup`
- `PaperLib.GradedAlgebra.hasHilbertPoly_hilbertPoly`
- `PaperLib.GradedAlgebra.hilbertPoly_natDegree_add_one_le_ringKrullDim`

## References

- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, Chapter 12 and Section 13.1.
- W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, Section 8.4.
-/

public section

namespace PaperLib.GradedAlgebra

open Finset MvPolynomial

universe u

/-! ### 1. Rational Polynomial Backward-Difference and Asymptotic Lemmas -/

section PolyHelpers

/-- Backward difference `P(X) - P(X - Δ)` of a rational polynomial. -/
public noncomputable def polyDiff (Δ : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  P - P.comp (Polynomial.X - Polynomial.C (Δ : ℚ))

/-- Backward difference of the zero polynomial is zero. -/
@[simp]
public theorem polyDiff_zero (Δ : ℕ) : polyDiff Δ 0 = 0 := by
  simp [polyDiff]

private lemma polyDiff_add (Δ : ℕ) (P Q : Polynomial ℚ) :
    polyDiff Δ (P + Q) = polyDiff Δ P + polyDiff Δ Q := by
  simp only [polyDiff, Polynomial.add_comp]
  ring

private lemma polyDiff_C_mul (Δ : ℕ) (a : ℚ) (P : Polynomial ℚ) :
    polyDiff Δ (Polynomial.C a * P) = Polynomial.C a * polyDiff Δ P := by
  simp only [polyDiff, Polynomial.mul_comp, Polynomial.C_comp]
  ring

/-- Evaluation of the backward difference `polyDiff Δ P` at `x`. -/
@[simp]
public theorem polyDiff_eval (Δ : ℕ) (P : Polynomial ℚ) (x : ℚ) :
    (polyDiff Δ P).eval x = P.eval x - P.eval (x - (Δ : ℚ)) := by
  simp [polyDiff, Polynomial.eval_comp]

private lemma coeff_X_sub_C_pow (c : ℚ) (k j : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ k).coeff j =
      if j ≤ k then (-c) ^ (k - j) * (k.choose j : ℚ) else 0 := by
  have hsub : Polynomial.X - Polynomial.C c = Polynomial.X + Polynomial.C (-c) := by
    rw [map_neg, sub_eq_add_neg]
  rw [hsub, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (Polynomial.X ^ i * Polynomial.C (-c) ^ (k - i) * (k.choose i : Polynomial ℚ)).coeff j =
        if i = j then (-c) ^ (k - j) * (k.choose j : ℚ) else 0 := by
    intro i _
    rw [← map_pow, mul_comm (Polynomial.X ^ i), mul_assoc, ← Polynomial.C_eq_natCast,
      mul_comm (Polynomial.X ^ i), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [Finset.sum_congr rfl hterm]
  by_cases hjk : j ≤ k
  · have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq' _ _ _]
    simp [hmem, hjk]
  · have hmem : j ∉ Finset.range (k + 1) := by simp [Finset.mem_range]; omega
    rw [Finset.sum_ite_eq' _ _ _]
    simp [hmem, hjk]

private lemma coeff_polyDiff_X_pow_eq_zero_of_ge (Δ k j : ℕ) (hjk : k ≤ j) :
    (polyDiff Δ (Polynomial.X ^ k)).coeff j = 0 := by
  simp only [polyDiff, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, coeff_X_sub_C_pow]
  by_cases h : j = k
  · subst h; simp
  · have hgt : ¬ j ≤ k := by omega
    simp [h, hgt]

private lemma coeff_polyDiff_X_pow_pred (Δ k : ℕ) (hk : 1 ≤ k) :
    (polyDiff Δ (Polynomial.X ^ k)).coeff (k - 1) = (Δ : ℚ) * (k : ℚ) := by
  simp only [polyDiff, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, coeff_X_sub_C_pow]
  have hle : k - 1 ≤ k := Nat.sub_le k 1
  have hne : k - 1 ≠ k := by omega
  have hsub : k - (k - 1) = 1 := by omega
  have hch : k.choose (k - 1) = k := by
    conv_lhs => rw [← Nat.choose_symm hle, hsub, Nat.choose_one_right]
  simp [hle, hne, hsub, hch]

private lemma coeff_polyDiff_eq_zero_of_ge (Δ : ℕ) (P : Polynomial ℚ) {j : ℕ}
    (hj : P.natDegree ≤ j) : (polyDiff Δ P).coeff j = 0 := by
  have hdecomp : P = ∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    P.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hdecomp]
  have hlin : polyDiff Δ (∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff k) * polyDiff Δ (Polynomial.X ^ k) := by
    induction Finset.range (P.natDegree + 1) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, polyDiff_add, polyDiff_C_mul, ih, Finset.sum_insert ha]
  rw [hlin, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Polynomial.coeff_C_mul, coeff_polyDiff_X_pow_eq_zero_of_ge Δ k j
    (by have := Finset.mem_range.mp hk; omega), mul_zero]

private lemma coeff_polyDiff_pred (Δ : ℕ) (P : Polynomial ℚ) (hd : 1 ≤ P.natDegree) :
    (polyDiff Δ P).coeff (P.natDegree - 1) =
      (Δ : ℚ) * (P.natDegree : ℚ) * P.leadingCoeff := by
  set d := P.natDegree
  have hdecomp : P = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ k := P.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hdecomp]
  have hlin : polyDiff Δ (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff k) * polyDiff Δ (Polynomial.X ^ k) := by
    induction Finset.range (d + 1) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, polyDiff_add, polyDiff_C_mul, ih, Finset.sum_insert ha]
  rw [hlin, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range d,
      (Polynomial.C (P.coeff k) * polyDiff Δ (Polynomial.X ^ k)).coeff (d - 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < d := Finset.mem_range.mp hk
    rw [Polynomial.coeff_C_mul, coeff_polyDiff_X_pow_eq_zero_of_ge Δ k (d - 1) (by omega),
      mul_zero]
  rw [hlow, zero_add, Polynomial.coeff_C_mul, coeff_polyDiff_X_pow_pred Δ d hd,
    Polynomial.leadingCoeff]
  ring

/-- Degree and leading coefficient of the backward difference `polyDiff Δ P` for `Δ ≥ 1` and
`P.natDegree ≥ 1`. -/
public theorem natDegree_polyDiff_eq (Δ : ℕ) (hΔ : 1 ≤ Δ) (P : Polynomial ℚ)
    (hd : 1 ≤ P.natDegree) :
    (polyDiff Δ P).natDegree = P.natDegree - 1 ∧
      (polyDiff Δ P).leadingCoeff = (Δ : ℚ) * (P.natDegree : ℚ) * P.leadingCoeff := by
  have hP0 : P ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hd; omega
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hcoeff : (polyDiff Δ P).coeff (P.natDegree - 1) ≠ 0 := by
    rw [coeff_polyDiff_pred Δ P hd]
    have hΔq : (Δ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdq : (P.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero hΔq hdq) hlc
  have hdeg_le : (polyDiff Δ P).natDegree ≤ P.natDegree - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    exact coeff_polyDiff_eq_zero_of_ge Δ P (by omega)
  have hdeg_ge : P.natDegree - 1 ≤ (polyDiff Δ P).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff
  have hdeg : (polyDiff Δ P).natDegree = P.natDegree - 1 := le_antisymm hdeg_le hdeg_ge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, coeff_polyDiff_pred Δ P hd]

private lemma polyDiff_eq_zero_of_natDegree_zero (Δ : ℕ) (P : Polynomial ℚ)
    (hd : P.natDegree = 0) : polyDiff Δ P = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
  simp [polyDiff]

private lemma exists_polyDiff_one_eq (Q : Polynomial ℚ) :
    ∃ A : Polynomial ℚ, polyDiff 1 A = Q := by
  suffices ∀ n : ℕ, ∀ Q : Polynomial ℚ, Q.natDegree ≤ n → ∃ A : Polynomial ℚ, polyDiff 1 A = Q from
    this Q.natDegree Q le_rfl
  intro n
  induction n with
  | zero =>
    intro Q hQ
    refine ⟨Polynomial.C (Q.coeff 0) * Polynomial.X, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hQ]
    simp [polyDiff]
    ring
  | succ n ih =>
    intro Q hQ
    by_cases hlt : Q.natDegree ≤ n
    · exact ih Q hlt
    · have hdeg : Q.natDegree = n + 1 := by omega
      let a : ℚ := Q.leadingCoeff / ((n + 2 : ℕ) : ℚ)
      let A₀ : Polynomial ℚ := Polynomial.C a * Polynomial.X ^ (n + 2)
      let R : Polynomial ℚ := Q - polyDiff 1 A₀
      have hR_deg : R.natDegree ≤ n := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
        simp only [R, Polynomial.coeff_sub]
        by_cases hjeq : j = n + 1
        · subst hjeq
          have hpred : (polyDiff 1 (Polynomial.X ^ (n + 2))).coeff (n + 1) =
              ((n + 2 : ℕ) : ℚ) := by
            simpa using coeff_polyDiff_X_pow_pred 1 (n + 2) (by omega)
          rw [polyDiff_C_mul, Polynomial.coeff_C_mul, hpred]
          have hne : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          have hlc : Q.coeff (n + 1) = Q.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hdeg]
          rw [hlc]
          simp only [a]
          field_simp [hne]
          ring
        · have hjgt : Q.natDegree < j := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjgt, polyDiff_C_mul,
            Polynomial.coeff_C_mul,
            coeff_polyDiff_X_pow_eq_zero_of_ge 1 (n + 2) j (by omega), mul_zero, sub_self]
      obtain ⟨A₁, hA₁⟩ := ih R hR_deg
      refine ⟨A₀ + A₁, ?_⟩
      rw [polyDiff_add, hA₁]
      simp [R]

private lemma poly_eq_of_eventually_eval_nat_eq {P₁ P₂ : Polynomial ℚ}
    (h : ∃ t₀ : ℕ, ∀ t ≥ t₀, P₁.eval (t : ℚ) = P₂.eval (t : ℚ)) : P₁ = P₂ := by
  rcases h with ⟨t₀, ht⟩
  by_contra hne
  have hsub : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  let s : Finset ℚ := (Finset.Ico t₀ (t₀ + (P₁ - P₂).natDegree + 1)).image (fun t : ℕ ↦ (t : ℚ))
  have hscard : s.card = (P₁ - P₂).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]
    omega
  have hroots : ∀ x ∈ s, (P₁ - P₂).eval x = 0 := by
    intro x hx
    obtain ⟨t, htmem, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.eval_sub, ht t (Finset.mem_Ico.mp htmem).1, sub_self]
  exact hsub (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P₁ - P₂) s hroots
    (by omega))

private lemma exists_eval_neg_of_leadingCoeff_neg {R : Polynomial ℚ} (_hR : R ≠ 0)
    (hlc : R.leadingCoeff < 0) (t₀ : ℕ) :
    ∃ t ≥ t₀, R.eval (t : ℚ) < 0 := by
  cases hd : R.natDegree with
  | zero =>
    refine ⟨t₀, le_rfl, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval_C]
    simpa [Polynomial.leadingCoeff, hd] using hlc
  | succ k =>
    let a : ℚ := -R.leadingCoeff
    have ha : 0 < a := by simp only [a]; linarith
    let B : ℚ := ∑ j ∈ Finset.range (k + 1), |R.coeff j|
    let M : ℕ := (B / a).num.toNat + 1
    have hM : B / a < (M : ℚ) := by
      have hden : (1 : ℚ) ≤ ((B / a).den : ℚ) := by exact_mod_cast (B / a).den_pos
      have hnum : ((B / a).num : ℚ) ≤ ((B / a).num.toNat : ℚ) := by
        exact_mod_cast Int.self_le_toNat (B / a).num
      have hle : B / a ≤ ((B / a).num.toNat : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den (B / a)]
        have hpos : (0 : ℚ) < ((B / a).den : ℚ) := by linarith
        rw [div_le_iff₀ hpos]
        have hnn : (0 : ℚ) ≤ ((B / a).num.toNat : ℚ) := by positivity
        nlinarith
      simp only [M, Nat.cast_add, Nat.cast_one]
      linarith
    let t : ℕ := max (max t₀ 1) (M + 1)
    have ht0 : t₀ ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    have htM : (B / a : ℚ) < (t : ℚ) := by
      have hle : M < t := by omega
      exact lt_trans hM (Nat.cast_lt.mpr hle)
    have hBt : B < a * (t : ℚ) := by linarith [(div_lt_iff₀ ha).mp htM]
    refine ⟨t, ht0, ?_⟩
    have heval : R.eval (t : ℚ) =
        ∑ j ∈ Finset.range (k + 2), R.coeff j * (t : ℚ) ^ j := by
      rw [Polynomial.eval_eq_sum_range, hd]
    rw [heval, Finset.sum_range_succ]
    have htpos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
    have htge1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht1
    have hsum_le : ∑ j ∈ Finset.range (k + 1), R.coeff j * (t : ℚ) ^ j ≤
        B * (t : ℚ) ^ k := by
      calc ∑ j ∈ Finset.range (k + 1), R.coeff j * (t : ℚ) ^ j
          ≤ ∑ j ∈ Finset.range (k + 1), |R.coeff j| * (t : ℚ) ^ k := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
            calc R.coeff j * (t : ℚ) ^ j
                ≤ |R.coeff j| * (t : ℚ) ^ j :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
              _ ≤ |R.coeff j| * (t : ℚ) ^ k :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ htge1 hjk) (abs_nonneg _)
        _ = B * (t : ℚ) ^ k := by rw [← Finset.sum_mul]
    have hlead : R.coeff (k + 1) = -a := by
      simp only [a, Polynomial.leadingCoeff, hd, neg_neg]
    rw [hlead, pow_succ]
    have htkpos : (0 : ℚ) < (t : ℚ) ^ k := pow_pos htpos k
    have hmul : B * (t : ℚ) ^ k < a * (t : ℚ) * (t : ℚ) ^ k :=
      mul_lt_mul_of_pos_right hBt htkpos
    nlinarith

/-- Asymptotic comparison of rational polynomials on large natural arguments. -/
public theorem poly_leading_le_of_eventually_le {P₁ P₂ : Polynomial ℚ}
    (h : ∃ t₀ : ℕ, ∀ t ≥ t₀, P₁.eval (t : ℚ) ≤ P₂.eval (t : ℚ))
    (hP₁ : P₁ ≠ 0) (hlc₁ : 0 < P₁.leadingCoeff) :
    P₂ ≠ 0 ∧ P₁.natDegree ≤ P₂.natDegree ∧
      (P₁.natDegree = P₂.natDegree → P₁.leadingCoeff ≤ P₂.leadingCoeff) := by
  rcases h with ⟨t₀, ht⟩
  have hnot_neg : ∀ R : Polynomial ℚ, (∀ t ≥ t₀, 0 ≤ R.eval (t : ℚ)) →
      R ≠ 0 → 0 ≤ R.leadingCoeff := by
    intro R hRge hRne
    by_contra hlt
    push Not at hlt
    obtain ⟨t, htt₀, htneg⟩ := exists_eval_neg_of_leadingCoeff_neg hRne hlt t₀
    linarith [hRge t htt₀]
  have hQge : ∀ t ≥ t₀, 0 ≤ (P₂ - P₁).eval (t : ℚ) := by
    intro t htt₀; rw [Polynomial.eval_sub]; linarith [ht t htt₀]
  have hP₂_ne : P₂ ≠ 0 := by
    intro h2
    have hne : P₂ - P₁ ≠ 0 := by simp [h2, hP₁]
    have hge := hnot_neg (P₂ - P₁) hQge hne
    simp [h2] at hge
    linarith
  have hdeg_le : P₁.natDegree ≤ P₂.natDegree := by
    by_contra hgt
    push Not at hgt
    have hne : P₂ - P₁ ≠ 0 := by
      intro h0
      have heq : P₂ = P₁ := sub_eq_zero.mp h0
      rw [heq] at hgt; exact lt_irrefl _ hgt
    have hdeg_eq : (P₂ - P₁).natDegree = P₁.natDegree := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt
        (by simpa [Polynomial.natDegree_neg] using hgt), Polynomial.natDegree_neg]
    have hlc_eq : (P₂ - P₁).leadingCoeff = -P₁.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg_eq, Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_sub, Polynomial.leadingCoeff]
    have hge := hnot_neg (P₂ - P₁) hQge hne
    linarith
  refine ⟨hP₂_ne, hdeg_le, ?_⟩
  intro hdegeq
  by_contra hlt
  push Not at hlt
  have hcoeff_ne : (P₂ - P₁).coeff P₁.natDegree ≠ 0 := by
    have h1 : P₁.coeff P₁.natDegree = P₁.leadingCoeff := rfl
    have h2 : P₂.coeff P₁.natDegree = P₂.leadingCoeff := by rw [hdegeq]; rfl
    rw [Polynomial.coeff_sub, h1, h2]
    linarith
  have hne : P₂ - P₁ ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  have hdeg_le' : (P₂ - P₁).natDegree ≤ P₁.natDegree :=
    (Polynomial.natDegree_sub_le P₂ P₁).trans (by rw [hdegeq, max_self])
  have hdeg_eq : (P₂ - P₁).natDegree = P₁.natDegree :=
    le_antisymm hdeg_le' (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  have hlc_eq : (P₂ - P₁).leadingCoeff = P₂.leadingCoeff - P₁.leadingCoeff := by
    have h1 : P₁.coeff P₁.natDegree = P₁.leadingCoeff := rfl
    have h2 : P₂.coeff P₁.natDegree = P₂.leadingCoeff := by rw [hdegeq]; rfl
    rw [Polynomial.leadingCoeff, hdeg_eq, Polynomial.coeff_sub, h1, h2]
  have hge := hnot_neg (P₂ - P₁) hQge hne
  linarith

/-- Degree preservation under horizontal translation `X ↦ X - c`. -/
private lemma natDegree_comp_X_sub_C (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.X - Polynomial.C c)).natDegree = P.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]

/-- Leading coefficient preservation under horizontal translation `X ↦ X - c`. -/
private lemma leadingCoeff_comp_X_sub_C (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.X - Polynomial.C c)).leadingCoeff = P.leadingCoeff := by
  have hmon : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_sub_C]; omega),
    hmon.leadingCoeff, one_pow, mul_one]

/-- Evaluation formula for horizontal translation `X ↦ X - c`. -/
private lemma poly_eval_comp_X_sub_C (P : Polynomial ℚ) (c x : ℚ) :
    (P.comp (Polynomial.X - Polynomial.C c)).eval x = P.eval (x - c) := by
  simp [Polynomial.eval_comp]

end PolyHelpers

/-! ### 2. Graded Hilbert Function and Exact Sequence -/

section HilbertFunction

variable {F : Type u} [Field F] {m : ℕ}

/-- Componentwise homogeneity predicate for an ideal in `MvPolynomial (Fin (m + 1)) F`: an ideal
is homogeneous iff it contains every homogeneous component of every element in it. -/
public def IsHomogeneousIdeal (I : Ideal (MvPolynomial (Fin (m + 1)) F)) : Prop :=
  ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I

/-- Characterization of `IsHomogeneousIdeal` by closure under homogeneous components. -/
public theorem isHomogeneousIdeal_iff {I : Ideal (MvPolynomial (Fin (m + 1)) F)} :
    IsHomogeneousIdeal I ↔ ∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I := by
  rfl

/-- Every homogeneous component of an element in a homogeneous ideal lies in the ideal. -/
public theorem IsHomogeneousIdeal.homogeneousComponent_mem
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I)
    {p : MvPolynomial (Fin (m + 1)) F} (hp : p ∈ I) (d : ℕ) :
    homogeneousComponent d p ∈ I := by
  exact hI p hp d

/-- Degree-`t` graded piece of the quotient `MvPolynomial (Fin (m + 1)) F ⧸ I`. -/
public noncomputable def gradedQuotientPiece
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) (t : ℕ) :
    Submodule F (MvPolynomial (Fin (m + 1)) F ⧸ I) :=
  (homogeneousSubmodule (Fin (m + 1)) F t).map (Ideal.Quotient.mkₐ F I).toLinearMap

/-- Image characterization of the degree-`t` graded quotient piece. -/
public theorem gradedQuotientPiece_eq_map
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) (t : ℕ) :
    gradedQuotientPiece I t =
      (homogeneousSubmodule (Fin (m + 1)) F t).map (Ideal.Quotient.mkₐ F I).toLinearMap := by
  rfl

/-- Every homogeneous polynomial of degree `t` projects into `gradedQuotientPiece I t`. -/
public theorem mk_mem_gradedQuotientPiece
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) {t : ℕ}
    {p : MvPolynomial (Fin (m + 1)) F} (hp : p.IsHomogeneous t) :
    Ideal.Quotient.mkₐ F I p ∈ gradedQuotientPiece I t := by
  exact ⟨p, (mem_homogeneousSubmodule t p).mpr hp, rfl⟩

/-- An element lies in `gradedQuotientPiece I t` iff it admits a degree-`t` homogeneous lift. -/
public theorem mem_gradedQuotientPiece_iff
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} {t : ℕ}
    {x : MvPolynomial (Fin (m + 1)) F ⧸ I} :
    x ∈ gradedQuotientPiece I t ↔
      ∃ p : MvPolynomial (Fin (m + 1)) F, p.IsHomogeneous t ∧ Ideal.Quotient.mkₐ F I p = x := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (mem_homogeneousSubmodule t p).mp hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (mem_homogeneousSubmodule t p).mpr hp, rfl⟩

/-- Hilbert function of an ideal `I` in `MvPolynomial (Fin (m + 1)) F`: the `F`-vector-space
dimension of the degree-`t` graded piece of the quotient. -/
public noncomputable def hilbertFn
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) (t : ℕ) : ℕ :=
  Module.finrank F (gradedQuotientPiece I t)

/-- Finrank formula for `hilbertFn`. -/
public theorem hilbertFn_eq_finrank
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) (t : ℕ) :
    hilbertFn I t = Module.finrank F (gradedQuotientPiece I t) := by
  rfl

/-- Each graded piece of `MvPolynomial (Fin (m + 1)) F ⧸ I` is finite-dimensional over `F`. -/
public theorem finite_gradedQuotientPiece
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) (t : ℕ) :
    Module.Finite F (gradedQuotientPiece I t) := by
  have : Module.Finite F (homogeneousSubmodule (Fin (m + 1)) F t) :=
    TauCeti.homogeneousSubmodule_moduleFinite t
  exact Module.Finite.map (homogeneousSubmodule (Fin (m + 1)) F t)
    (Ideal.Quotient.mkₐ F I).toLinearMap

/-- The zero ideal is homogeneous. -/
@[simp]
public theorem isHomogeneousIdeal_bot :
    IsHomogeneousIdeal (⊥ : Ideal (MvPolynomial (Fin (m + 1)) F)) := by
  intro p hp d
  rw [Ideal.mem_bot] at hp ⊢
  rw [hp, map_zero]

/-- The unit ideal is homogeneous. -/
@[simp]
public theorem isHomogeneousIdeal_top :
    IsHomogeneousIdeal (⊤ : Ideal (MvPolynomial (Fin (m + 1)) F)) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Every graded quotient piece modulo the unit ideal is trivial. -/
@[simp]
public theorem gradedQuotientPiece_top (t : ℕ) :
    gradedQuotientPiece (⊤ : Ideal (MvPolynomial (Fin (m + 1)) F)) t = ⊥ := by
  ext x
  simp only [Submodule.mem_bot, mem_gradedQuotientPiece_iff]
  constructor
  · rintro ⟨p, _, rfl⟩
    change Ideal.Quotient.mk (⊤ : Ideal _) p = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
  · rintro rfl
    exact ⟨0, isHomogeneous_zero _ _ t, map_zero _⟩

/-- The Hilbert function of the unit ideal vanishes identically. -/
@[simp]
public theorem hilbertFn_top (t : ℕ) :
    hilbertFn (⊤ : Ideal (MvPolynomial (Fin (m + 1)) F)) t = 0 := by
  simp [hilbertFn_eq_finrank, gradedQuotientPiece_top]

/-- Adjoining a homogeneous generator preserves homogeneity of an ideal. -/
public theorem isHomogeneousIdeal_sup_span_singleton
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I)
    {f : MvPolynomial (Fin (m + 1)) F} {Δ : ℕ} (hf : f.IsHomogeneous Δ) :
    IsHomogeneousIdeal (I ⊔ Ideal.span {f}) := by
  intro p hp d
  rw [Submodule.mem_sup] at hp
  rcases hp with ⟨a, ha, c, hc, rfl⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
  rw [map_add, mul_comm f b, hf.homogeneousComponent_mul_right b d]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (hI a ha d)) ?_
  split_ifs
  · exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ f⟩)
  · exact Ideal.zero_mem _

/-- Taking the colon ideal by a homogeneous element preserves homogeneity. -/
public theorem isHomogeneousIdeal_colon_singleton
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I)
    {f : MvPolynomial (Fin (m + 1)) F} {Δ : ℕ} (hf : f.IsHomogeneous Δ) :
    IsHomogeneousIdeal (I.colon ({f} : Set (MvPolynomial (Fin (m + 1)) F))) := by
  intro p hp d
  rw [Submodule.mem_colon_singleton] at hp ⊢
  change (homogeneousComponent d p) * f ∈ I
  have hp' : p * f ∈ I := hp
  have hcomp := hI (p * f) hp' (d + Δ)
  rw [hf.homogeneousComponent_mul_right p (d + Δ)] at hcomp
  simpa using hcomp

/-- **Graded exact-sequence identity**: for a homogeneous ideal `I` and homogeneous `f` of degree
`Δ`, `hilbertFn I t = hilbertFn (I : {f}) (t - Δ) + hilbertFn (I ⊔ ⟨f⟩) t` for all `t ≥ Δ`. -/
public theorem hilbertFn_eq_colon_add_sup
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I)
    {f : MvPolynomial (Fin (m + 1)) F} {Δ : ℕ} (hf : f.IsHomogeneous Δ)
    {t : ℕ} (ht : Δ ≤ t) :
    hilbertFn I t =
      hilbertFn (I.colon ({f} : Set (MvPolynomial (Fin (m + 1)) F))) (t - Δ) +
        hilbertFn (I ⊔ Ideal.span {f}) t := by
  let S := MvPolynomial (Fin (m + 1)) F
  let J : Ideal S := I ⊔ Ideal.span {f}
  let K : Ideal S := I.colon ({f} : Set S)
  have := finite_gradedQuotientPiece I t
  have := finite_gradedQuotientPiece J t
  have := finite_gradedQuotientPiece K (t - Δ)
  let proj : S ⧸ I →ₗ[F] S ⧸ J :=
    (Ideal.Quotient.factorₐ F (le_sup_left : I ≤ J)).toLinearMap
  have hproj_maps : ∀ x ∈ gradedQuotientPiece I t, proj x ∈ gradedQuotientPiece J t := by
    rintro x ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  let ψ : gradedQuotientPiece I t →ₗ[F] gradedQuotientPiece J t :=
    proj.restrict hproj_maps
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, p, hp, rfl⟩
    exact ⟨⟨Ideal.Quotient.mkₐ F I p, p, hp, rfl⟩, Subtype.ext rfl⟩
  -- Build the `F`-linear map `mulQ : S ⧸ K →ₗ[F] S ⧸ I` sending `mk K q ↦ mk I (q * f)` via
  -- `S`-linear quotient lifting and restricting scalars to `F`.
  let mulS : S →ₗ[S] S ⧸ I :=
    (Submodule.mkQ I).comp (LinearMap.mulRight S f)
  have hker_mulS : K ≤ LinearMap.ker mulS := by
    intro q hq
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk I (q * f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.mem_colon_singleton.mp hq
  let mulQ : S ⧸ K →ₗ[F] S ⧸ I :=
    (Submodule.liftQ K mulS hker_mulS).restrictScalars F
  have hmulQ_inj : Function.Injective mulQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker] at hx
    have hqf : Ideal.Quotient.mk I (q * f) = 0 := hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hqf
    change Ideal.Quotient.mk K q = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.mem_colon_singleton.mpr hqf
  have hmulQ_maps : ∀ x ∈ gradedQuotientPiece K (t - Δ), mulQ x ∈ gradedQuotientPiece I t := by
    rintro x ⟨q, hq, rfl⟩
    have hq' : q.IsHomogeneous (t - Δ) := (mem_homogeneousSubmodule (t - Δ) q).mp hq
    have hqf : (q * f).IsHomogeneous t := by
      have h := hq'.mul hf
      rwa [Nat.sub_add_cancel ht] at h
    exact ⟨q * f, (mem_homogeneousSubmodule t _).mpr hqf, rfl⟩
  let φ : gradedQuotientPiece K (t - Δ) →ₗ[F] gradedQuotientPiece I t :=
    mulQ.restrict hmulQ_maps
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (hmulQ_inj (congrArg Subtype.val hab))
  have hrange_eq_ker : LinearMap.range φ = LinearMap.ker ψ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
    constructor
    · rintro ⟨⟨y, q, hq, rfl⟩, hxy⟩
      change proj x = 0
      rw [← hxy]
      change Ideal.Quotient.mk J (q * f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨q, mul_comm q f⟩)
    · intro hpx
      obtain ⟨p, hp, rfl⟩ := hx
      have hpJ : p ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp hpx
      rw [Submodule.mem_sup] at hpJ
      rcases hpJ with ⟨a, haI, c, hc, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
      have hphom : (a + f * b).IsHomogeneous t := (mem_homogeneousSubmodule t _).mp hp
      have hcomp_eq :
          a + f * b = homogeneousComponent t a + homogeneousComponent (t - Δ) b * f := by
        have h1 : homogeneousComponent t (a + f * b) = a + f * b := by
          ext d
          rw [coeff_homogeneousComponent]
          split_ifs with hd
          · rfl
          · exact (hphom.coeff_eq_zero hd).symm
        rw [← h1, map_add, mul_comm f b, hf.homogeneousComponent_mul_right b t]
        simp [ht]
      have ha_comp : homogeneousComponent t a ∈ I := hI a haI t
      have hq_mem : homogeneousComponent (t - Δ) b ∈ homogeneousSubmodule (Fin (m + 1)) F (t - Δ) :=
        (mem_homogeneousSubmodule (t - Δ) _).mpr (homogeneousComponent_isHomogeneous (t - Δ) b)
      refine ⟨⟨Ideal.Quotient.mkₐ F K (homogeneousComponent (t - Δ) b),
        homogeneousComponent (t - Δ) b, hq_mem, rfl⟩, ?_⟩
      change Ideal.Quotient.mk I (homogeneousComponent (t - Δ) b * f) =
        Ideal.Quotient.mk I (a + f * b)
      rw [hcomp_eq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha_comp, zero_add]
  have hrn : Module.finrank F (LinearMap.range ψ) + Module.finrank F (LinearMap.ker ψ) =
      Module.finrank F (gradedQuotientPiece I t) := by
    rw [← LinearEquiv.finrank_eq ψ.quotKerEquivRange]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.ker ψ)
  have hrange_ψ : Module.finrank F (LinearMap.range ψ) = hilbertFn J t := by
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top]
    rfl
  have hker_ψ : Module.finrank F (LinearMap.ker ψ) = hilbertFn K (t - Δ) := by
    rw [← hrange_eq_ker, ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective φ hφ_inj)]
    rfl
  change Module.finrank F (gradedQuotientPiece I t) = hilbertFn K (t - Δ) + hilbertFn J t
  omega

private lemma hilbertFn_eq_zero_of_forall_X_mem
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hX : ∀ i : Fin (m + 1), X i ∈ I)
    {t : ℕ} (ht : 1 ≤ t) : hilbertFn I t = 0 := by
  have hsub : gradedQuotientPiece I t = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨p, hp, rfl⟩
    change Ideal.Quotient.mk I p = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hphom : p.IsHomogeneous t := (mem_homogeneousSubmodule t p).mp hp
    rw [p.as_sum]
    refine Ideal.sum_mem I fun s hs ↦ ?_
    have hsdeg : s.degree = t := by
      have h := hphom (mem_support_iff.mp hs)
      change ∑ i ∈ s.support, s i = t
      simpa [Finsupp.weight_apply, Finsupp.sum] using h
    have hsne : s ≠ 0 := by
      intro h0; rw [h0] at hsdeg; simp at hsdeg; omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hsne
    have hpos : 0 < s i := Nat.pos_of_ne_zero hi
    rw [monomial_eq]
    refine I.mul_mem_left _ ?_
    have hdvd : X i ∣ ∏ j ∈ s.support, (X j : MvPolynomial (Fin (m + 1)) F) ^ s j := by
      have himem : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ himem)
      exact dvd_pow_self _ (Nat.ne_of_gt hpos)
    rcases hdvd with ⟨q, hq⟩
    rw [Finsupp.prod, hq]
    exact I.mul_mem_right q (hX i)
  rw [hilbertFn, hsub, finrank_bot]

/-- A proper homogeneous ideal is contained in the irrelevant maximal ideal `ker (eval 0)`. -/
public theorem homogeneous_le_ker_eval_zero
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I) (hne : I ≠ ⊤) :
    I ≤ RingHom.ker (MvPolynomial.eval (0 : Fin (m + 1) → F)) := by
  intro p hp
  rw [RingHom.mem_ker]
  have h0 : homogeneousComponent 0 p ∈ I := hI p hp 0
  have h0eq : homogeneousComponent 0 p = C (MvPolynomial.eval 0 p) := by
    rw [homogeneousComponent_zero, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [h0eq] at h0
  by_contra hev
  apply hne
  rw [Ideal.eq_top_iff_one]
  have h1 : (C (MvPolynomial.eval 0 p)⁻¹ * C (MvPolynomial.eval 0 p) :
      MvPolynomial (Fin (m + 1)) F) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hev, map_one]
  rw [← h1]
  exact I.mul_mem_left _ h0

end HilbertFunction

/-! ### 3. Hilbert–Serre Polynomial and Dimension Upper Bound -/

section HilbertPolynomial

variable {F : Type u} [Field F] {m : ℕ}

/-- Predicate stating that `P : Polynomial ℚ` is the Hilbert polynomial of `I`. -/
public def HasHilbertPoly (I : Ideal (MvPolynomial (Fin (m + 1)) F)) (P : Polynomial ℚ) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, (hilbertFn I t : ℚ) = P.eval (t : ℚ)

/-- Eventual evaluation characterization of `HasHilbertPoly`. -/
public theorem hasHilbertPoly_iff {I : Ideal (MvPolynomial (Fin (m + 1)) F)} {P : Polynomial ℚ} :
    HasHilbertPoly I P ↔ ∃ t₀ : ℕ, ∀ t ≥ t₀, (hilbertFn I t : ℚ) = P.eval (t : ℚ) := by
  rfl

/-- Uniqueness of the Hilbert polynomial. -/
public theorem HasHilbertPoly.unique {I : Ideal (MvPolynomial (Fin (m + 1)) F)}
    {P₁ P₂ : Polynomial ℚ} (h₁ : HasHilbertPoly I P₁) (h₂ : HasHilbertPoly I P₂) :
    P₁ = P₂ := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  refine poly_eq_of_eventually_eval_nat_eq ⟨max t₁ t₂, fun t ht ↦ ?_⟩
  rw [← ht₁ t (le_trans (le_max_left _ _) ht), ← ht₂ t (le_trans (le_max_right _ _) ht)]

private theorem exists_hasHilbertPoly_and_dim_le
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) (hI : IsHomogeneousIdeal I) :
    ∃ P : Polynomial ℚ, HasHilbertPoly I P ∧
      (P ≠ 0 → ((P.natDegree + 1 : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (MvPolynomial (Fin (m + 1)) F ⧸ I)) := by
  let S := MvPolynomial (Fin (m + 1)) F
  have : IsNoetherianRing S := MvPolynomial.isNoetherianRing_fin
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases hall : ∀ i : Fin (m + 1), (X i : S) ∈ I
    · refine ⟨0, ⟨1, fun t ht ↦ ?_⟩, fun h0 ↦ absurd rfl h0⟩
      rw [hilbertFn_eq_zero_of_forall_X_mem hall ht, Nat.cast_zero, Polynomial.eval_zero]
    · push Not at hall
      rcases hall with ⟨i, hi⟩
      let J₁ : Ideal S := I ⊔ Ideal.span {(X i : S)}
      let J₂ : Ideal S := I.colon ({(X i : S)} : Set S)
      have hJ₁_hom : IsHomogeneousIdeal J₁ :=
        isHomogeneousIdeal_sup_span_singleton hI (isHomogeneous_X F i)
      have hJ₂_hom : IsHomogeneousIdeal J₂ :=
        isHomogeneousIdeal_colon_singleton hI (isHomogeneous_X F i)
      have hI_lt_J₁ : I < J₁ := lt_of_le_of_ne le_sup_left fun heq ↦
        hi (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
      obtain ⟨P₁, hP₁, hdim₁⟩ := ih J₁ hI_lt_J₁ hJ₁_hom
      by_cases hJ₂_eq : J₂ = I
      · obtain ⟨A, hA⟩ := exists_polyDiff_one_eq P₁
        rcases hP₁ with ⟨t₁, ht₁⟩
        let c : ℚ := (hilbertFn I t₁ : ℚ) - A.eval (t₁ : ℚ)
        let P : Polynomial ℚ := A + Polynomial.C c
        have hP_diff : polyDiff 1 P = P₁ := by
          simp only [P]
          rw [polyDiff_add, hA]
          simp [polyDiff]
        have hP : HasHilbertPoly I P := by
          refine ⟨t₁, fun t ht ↦ ?_⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
          induction k with
          | zero =>
            simp only [add_zero, P, c, Polynomial.eval_add, Polynomial.eval_C]
            ring
          | succ k ihk =>
            have hstep := hilbertFn_eq_colon_add_sup hI (isHomogeneous_X F i)
              (t := t₁ + (k + 1)) (by omega)
            have hsub : t₁ + (k + 1) - 1 = t₁ + k := by omega
            rw [show I.colon ({(X i : S)} : Set S) = I from hJ₂_eq, hsub] at hstep
            have h1 : (hilbertFn I (t₁ + (k + 1)) : ℚ) =
                (hilbertFn I (t₁ + k) : ℚ) + (hilbertFn J₁ (t₁ + (k + 1)) : ℚ) := by
              exact_mod_cast hstep
            rw [h1, ihk (by omega), ht₁ (t₁ + (k + 1)) (by omega), ← hP_diff, polyDiff_eval]
            have hcast : ((t₁ + (k + 1) : ℕ) : ℚ) - (1 : ℕ) = ((t₁ + k : ℕ) : ℚ) := by
              push_cast; ring
            rw [hcast]
            ring
        refine ⟨P, hP, fun hPne ↦ ?_⟩
        have hreg : Ideal.Quotient.mk I (X i) ∈ nonZeroDivisors (S ⧸ I) := by
          rw [mem_nonZeroDivisors_iff_right]
          intro y hy
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk I (q * X i) = 0 at hy
          rw [Ideal.Quotient.eq_zero_iff_mem] at hy
          have hq : q ∈ J₂ := Submodule.mem_colon_singleton.mpr hy
          rw [hJ₂_eq] at hq
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
        have hkrull_drop : ringKrullDim (S ⧸ J₁) + 1 ≤ ringKrullDim (S ⧸ I) := by
          let f : S ⧸ I →+* S ⧸ J₁ := Ideal.Quotient.factor (le_sup_left : I ≤ J₁)
          have hf_surj : Function.Surjective f := fun y ↦ by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I a, rfl⟩
          have hf_zero : f (Ideal.Quotient.mk I (X i)) = 0 := by
            change Ideal.Quotient.mk J₁ (X i) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span rfl))
          exact ringKrullDim_succ_le_of_surjective f hf_surj hreg hf_zero
        have hI_ne_top : I ≠ ⊤ := by
          intro htop
          have hzero : HasHilbertPoly I 0 := ⟨0, fun t _ ↦ by
            have hsub : gradedQuotientPiece I t = ⊥ := by
              rw [Submodule.eq_bot_iff]
              rintro x ⟨p, _, rfl⟩
              change Ideal.Quotient.mk I p = 0
              rw [htop]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr trivial
            rw [hilbertFn, hsub, finrank_bot, Nat.cast_zero, Polynomial.eval_zero]⟩
          exact hPne (hP.unique hzero)
        by_cases hP₁_zero : P₁ = 0
        · have hdegP : P.natDegree = 0 := by
            by_contra hne0
            have h1 := (natDegree_polyDiff_eq 1 le_rfl P (by omega)).2
            rw [hP_diff, hP₁_zero, Polynomial.leadingCoeff_zero] at h1
            have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
            have hdn : (P.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
            have : (1 : ℚ) * (P.natDegree : ℚ) * P.leadingCoeff ≠ 0 :=
              mul_ne_zero (mul_ne_zero one_ne_zero hdn) hlc
            exact this h1.symm
          have hJ₁_ne_top : J₁ ≠ ⊤ := by
            have hle : J₁ ≤ RingHom.ker (MvPolynomial.eval (0 : Fin (m + 1) → F)) := by
              refine sup_le (homogeneous_le_ker_eval_zero hI hI_ne_top) ?_
              rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, eval_X, Pi.zero_apply]
            intro htop
            have h1 : (1 : S) ∈ RingHom.ker (MvPolynomial.eval (0 : Fin (m + 1) → F)) :=
              hle (htop.symm ▸ trivial)
            rw [RingHom.mem_ker, map_one] at h1
            exact one_ne_zero h1
          have : Nontrivial (S ⧸ J₁) := Ideal.Quotient.nontrivial_iff.mpr hJ₁_ne_top
          have h0le : (0 : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ J₁) :=
            ringKrullDim_nonneg_of_nontrivial
          rw [hdegP, zero_add]
          calc ((1 : ℕ) : WithBot ℕ∞) = 0 + 1 := by simp
            _ ≤ ringKrullDim (S ⧸ J₁) + 1 := by gcongr
            _ ≤ ringKrullDim (S ⧸ I) := hkrull_drop
        · have hP_deg_pos : 1 ≤ P.natDegree := by
            by_contra h0
            have hdeg0 : P.natDegree = 0 := by omega
            have := polyDiff_eq_zero_of_natDegree_zero 1 P hdeg0
            rw [hP_diff] at this
            exact hP₁_zero this
          have hdeg_eq : P₁.natDegree = P.natDegree - 1 := by
            rw [← hP_diff]
            exact (natDegree_polyDiff_eq 1 le_rfl P hP_deg_pos).1
          have hstep1 := hdim₁ hP₁_zero
          have hcast : ((P.natDegree + 1 : ℕ) : WithBot ℕ∞) =
              ((P₁.natDegree + 1 : ℕ) : WithBot ℕ∞) + 1 := by
            have : P.natDegree + 1 = (P₁.natDegree + 1) + 1 := by omega
            rw [this]
            push_cast
            rfl
          rw [hcast]
          exact le_trans (by gcongr) hkrull_drop
      · have hI_lt_J₂ : I < J₂ := lt_of_le_of_ne Ideal.le_colon (Ne.symm hJ₂_eq)
        obtain ⟨P₂, hP₂, hdim₂⟩ := ih J₂ hI_lt_J₂ hJ₂_hom
        let P : Polynomial ℚ := P₂.comp (Polynomial.X - Polynomial.C 1) + P₁
        have hP : HasHilbertPoly I P := by
          rcases hP₁ with ⟨t₁, ht₁⟩
          rcases hP₂ with ⟨t₂, ht₂⟩
          refine ⟨max (max t₁ (t₂ + 1)) 1, fun t ht ↦ ?_⟩
          have ht1 : t₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
          have ht2 : t₂ ≤ t - 1 := by
            have : t₂ + 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
            omega
          have htpos : 1 ≤ t := le_trans (le_max_right _ _) ht
          have hstep := hilbertFn_eq_colon_add_sup hI (isHomogeneous_X F i) htpos
          have hq : (hilbertFn I t : ℚ) =
              (hilbertFn J₂ (t - 1) : ℚ) + (hilbertFn J₁ t : ℚ) := by
            exact_mod_cast hstep
          rw [hq, ht₂ (t - 1) ht2, ht₁ t ht1]
          simp only [P, Polynomial.eval_add, poly_eval_comp_X_sub_C]
          rw [Nat.cast_sub htpos, Nat.cast_one]
        refine ⟨P, hP, fun hPne ↦ ?_⟩
        have hkrull₁ : ringKrullDim (S ⧸ J₁) ≤ ringKrullDim (S ⧸ I) := by
          let f : S ⧸ I →+* S ⧸ J₁ := Ideal.Quotient.factor (le_sup_left : I ≤ J₁)
          have hsurj : Function.Surjective f := fun y ↦ by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I a, rfl⟩
          exact ringKrullDim_le_of_surjective f hsurj
        have hkrull₂ : ringKrullDim (S ⧸ J₂) ≤ ringKrullDim (S ⧸ I) := by
          let f : S ⧸ I →+* S ⧸ J₂ := Ideal.Quotient.factor Ideal.le_colon
          have hsurj : Function.Surjective f := fun y ↦ by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            exact ⟨Ideal.Quotient.mk I a, rfl⟩
          exact ringKrullDim_le_of_surjective f hsurj
        have hdeg_max : P.natDegree ≤ max P₂.natDegree P₁.natDegree := by
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          rw [natDegree_comp_X_sub_C]
        by_cases hP₂_zero : P₂ = 0
        · have hP₁_ne : P₁ ≠ 0 := by
            intro h1; apply hPne; simp [P, hP₂_zero, h1]
          have hPeq : P = P₁ := by simp [P, hP₂_zero]
          rw [hPeq]
          exact le_trans (hdim₁ hP₁_ne) hkrull₁
        · by_cases hP₁_zero : P₁ = 0
          · have hPeq : P = P₂.comp (Polynomial.X - Polynomial.C 1) := by simp [P, hP₁_zero]
            rw [hPeq, natDegree_comp_X_sub_C]
            exact le_trans (hdim₂ hP₂_zero) hkrull₂
          · by_cases hcmp : P₁.natDegree ≤ P₂.natDegree
            · have hle : P.natDegree ≤ P₂.natDegree := hdeg_max.trans (max_le le_rfl hcmp)
              exact le_trans (by exact_mod_cast Nat.add_le_add_right hle 1)
                (le_trans (hdim₂ hP₂_zero) hkrull₂)
            · push Not at hcmp
              have hle : P.natDegree ≤ P₁.natDegree :=
                hdeg_max.trans (max_le (le_of_lt hcmp) le_rfl)
              exact le_trans (by exact_mod_cast Nat.add_le_add_right hle 1)
                (le_trans (hdim₁ hP₁_zero) hkrull₁)

/-- The Hilbert polynomial of a homogeneous ideal `I` in `MvPolynomial (Fin (m + 1)) F` (defined as
`0` for non-homogeneous ideals). -/
public noncomputable def hilbertPoly
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) : Polynomial ℚ := by
  classical
  exact if hI : IsHomogeneousIdeal I then
    Classical.choose (exists_hasHilbertPoly_and_dim_le I hI)
  else 0

/-- **Hilbert–Serre polynomial theorem**: for every homogeneous ideal `I`, `hilbertFn I t` agrees
with `(hilbertPoly I).eval t` for all sufficiently large `t`. -/
public theorem hasHilbertPoly_hilbertPoly
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I) :
    HasHilbertPoly I (hilbertPoly I) := by
  classical
  simp only [hilbertPoly, hI, ↓reduceDIte]
  exact (Classical.choose_spec (exists_hasHilbertPoly_and_dim_le I hI)).1

/-- Any polynomial eventually equal to `hilbertFn I` equals `hilbertPoly I`. -/
public theorem hilbertPoly_eq_of_hasHilbertPoly
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I)
    {P : Polynomial ℚ} (hP : HasHilbertPoly I P) :
    hilbertPoly I = P :=
  (hasHilbertPoly_hilbertPoly hI).unique hP

/-- **Hilbert dimension upper bound**: for any homogeneous ideal `I` with `hilbertPoly I ≠ 0`,
`(hilbertPoly I).natDegree + 1 ≤ ringKrullDim (S ⧸ I)`. -/
public theorem hilbertPoly_natDegree_add_one_le_ringKrullDim
    {I : Ideal (MvPolynomial (Fin (m + 1)) F)} (hI : IsHomogeneousIdeal I)
    (hne : hilbertPoly I ≠ 0) :
    (((hilbertPoly I).natDegree + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (Fin (m + 1)) F ⧸ I) := by
  classical
  simp only [hilbertPoly, hI, ↓reduceDIte] at hne ⊢
  exact (Classical.choose_spec (exists_hasHilbertPoly_and_dim_le I hI)).2 hne

/-- Normalized projective degree `r! * leadingCoeff (hilbertPoly I)` (as a rational number). -/
public noncomputable def hilbertDegQ
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) : ℚ :=
  ((hilbertPoly I).natDegree.factorial : ℚ) * (hilbertPoly I).leadingCoeff

/-- Formula for `hilbertDegQ` in terms of the degree and leading coefficient of `hilbertPoly`. -/
public theorem hilbertDegQ_eq_factorial_mul_leadingCoeff
    (I : Ideal (MvPolynomial (Fin (m + 1)) F)) :
    hilbertDegQ I = ((hilbertPoly I).natDegree.factorial : ℚ) * (hilbertPoly I).leadingCoeff := by
  rfl

end HilbertPolynomial

/-! ### 4. Non-Degenerate Sanity Witness -/

section Witnesses

private example : hilbertFn (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) 3 = 4 := by
  have hinj : Function.Injective
      (Ideal.Quotient.mkₐ ℚ (⊥ : Ideal (MvPolynomial (Fin 2) ℚ))).toLinearMap := by
    intro a b hab
    have h0 : Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) ℚ)) (a - b) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr hab
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h0
    exact sub_eq_zero.mp h0
  rw [hilbertFn, gradedQuotientPiece,
    ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _),
    TauCeti.finrank_homogeneousSubmodule_fin_two]

end Witnesses

end PaperLib.GradedAlgebra
