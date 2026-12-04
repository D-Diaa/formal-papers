/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import PaperLib.RingTheory.Ideal.Colon
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Reverse-Lexicographic Saturation and Gröbner Bases

This module develops maximal variable-power division for multivariate polynomials, the
graded reverse-lexicographic (`TauCeti.MonomialOrder.degRevLex`) leading-term divisibility
property for homogeneous polynomials, and the reverse-lexicographic saturation Gröbner basis
theorem (Bayer–Stillman; Herzog–Hibi–Ohsugi, *Binomial Ideals*, Proposition 1.40). All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

In `TauCeti.MonomialOrder.degRevLex` on `[LinearOrder σ] [WellFoundedGT σ]`, variables are ordered
antitonely (`X i ≼ X j ↔ j ≤ i`), so a greatest index `i₀ : σ` (`∀ i : σ, i ≤ i₀`) corresponds to
the smallest variable `X i₀`. For any nonzero homogeneous polynomial `p` of total degree `d`, every
monomial in `p.support` has `i₀`-exponent at least `(degRevLex.degree p) i₀`, whence `X i₀ ^ k ∣ p`
if and only if `k ≤ (degRevLex.degree p) i₀`. Consequently, if `G` is a homogeneous `degRevLex`
Gröbner basis of an ideal `I` in `MvPolynomial σ K` (`[Field K]`), then dividing each nonzero
element of `G` by its maximal power of `X i₀` produces a `degRevLex` Gröbner basis of the
principal saturation `I.elemSaturation (X i₀)`.

## Main definitions

- `PaperLib.MvPolynomial.divXPow`: quotient obtained by subtracting `k` from the `i₀`-exponent
  of every monomial in `p.support`.
- `PaperLib.MvPolynomial.maxXPow`: largest exponent `k` such that `X i₀ ^ k ∣ p` (`0` if `p = 0`).
- `PaperLib.MvPolynomial.divMaxXPow`: `divXPow p i₀ (maxXPow p i₀)`, dividing `p` by its maximal
  dividing power of `X i₀`.

## Main results

- `PaperLib.MvPolynomial.X_pow_dvd_iff`, `PaperLib.MvPolynomial.X_pow_mul_divXPow`,
  `PaperLib.MvPolynomial.X_pow_mul_divMaxXPow`, `PaperLib.MvPolynomial.not_X_dvd_divMaxXPow`,
  `PaperLib.MvPolynomial.isHomogeneous_divXPow`,
  `PaperLib.MvPolynomial.eq_divMaxXPow_and_eq_maxXPow`,
  `PaperLib.MonomialOrder.degree_divXPow`, `PaperLib.MonomialOrder.degree_divMaxXPow`:
  divisibility, non-divisibility, homogeneity, uniqueness, and leading-monomial identities for
  maximal variable-power division.
- `PaperLib.MonomialOrder.le_of_mem_support_of_isHomogeneous_degRevLex`,
  `PaperLib.MonomialOrder.X_pow_dvd_iff_le_degree_degRevLex`,
  `PaperLib.MonomialOrder.X_dvd_iff_pos_degree_degRevLex`,
  `PaperLib.MonomialOrder.degree_apply_eq_zero_of_not_X_dvd_degRevLex`,
  `PaperLib.MonomialOrder.maxXPow_eq_degree_degRevLex`,
  `PaperLib.MonomialOrder.degree_divMaxXPow_apply_eq_zero_degRevLex`: homogeneous `degRevLex`
  leading-term divisibility criteria for the smallest variable.
- `PaperLib.MvPolynomial.ideal_isHomogeneous_iff_weighted_one`,
  `PaperLib.MvPolynomial.ideal_isHomogeneous_elemSaturation_X`,
  `PaperLib.MvPolynomial.ideal_isHomogeneous_weighted_one_elemSaturation_X`: grading compatibility
  and homogeneity of principal saturation by `X i₀`.
- `PaperLib.MonomialOrder.setOf_X_pow_mul_eq_not_X_dvd_eq_image_divMaxXPow`,
  `PaperLib.MonomialOrder.IsGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow`,
  `PaperLib.MonomialOrder.IsGroebnerBasis.degRevLex_elemSaturation_X`,
  `PaperLib.MonomialOrder.IsReducedGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow`,
  `PaperLib.MonomialOrder.IsReducedGroebnerBasis.degRevLex_elemSaturation_X`: reverse-lexicographic
  saturation Gröbner basis theorem for homogeneous and reduced Gröbner bases.
- `PaperLib.MonomialOrder.isReducedGroebnerBasis_degRevLex_span_X0_mul_X1`,
  `PaperLib.MonomialOrder.isGroebnerBasis_degRevLex_elemSaturation_X0_mul_X1`,
  `PaperLib.MonomialOrder.elemSaturation_span_X0_mul_X1_eq_span_X0`,
  `PaperLib.MonomialOrder.not_X0_dvd_homogeneous_degRevLex_sharpness`: positive saturation and
  non-maximal variable sharpness witnesses in `MvPolynomial (Fin 2) ℚ`.

## References

- D. Bayer and M. Stillman, *A theorem on refining division orders by the reverse lexicographic
  order*, Duke Math. J. **55** (1987), no. 2, 321–328, `doi:10.1215/s0012-7094-87-05517-7`.
- J. Herzog, T. Hibi, and H. Ohsugi, *Binomial Ideals*, Graduate Texts in Mathematics **279**,
  Springer, Cham, 2018, Proposition 1.40, `doi:10.1007/978-3-319-95349-6`.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer, New York, 1995, `doi:10.1007/978-1-4612-5350-1`.
- D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms: An Introduction to
  Computational Algebraic Geometry and Commutative Algebra*, 2nd ed., Springer, New York, 1997,
  `doi:10.1007/978-1-4757-2693-0`.

## Tags

reverse lexicographic order, degRevLex, Gröbner basis, saturation, Bayer-Stillman
-/

public section

open scoped _root_.MonomialOrder

/-! ### 1. Maximal variable-power division for multivariate polynomials -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- Quotient of `p : MvPolynomial σ R` obtained by decreasing the `i₀`-exponent of every monomial
in `p.support` by `k` (via truncated subtraction on `σ →₀ ℕ`). Whenever `∀ α ∈ p.support, k ≤ α i₀`
(equivalently `X i₀ ^ k ∣ p`), this is the exact quotient satisfying
`X i₀ ^ k * divXPow p i₀ k = p`. -/
@[expose] noncomputable def divXPow (p : MvPolynomial σ R) (i₀ : σ) (k : ℕ) : MvPolynomial σ R :=
  ∑ α ∈ p.support, monomial (α - Finsupp.single i₀ k) (p.coeff α)

/-- Definitional expansion of `PaperLib.MvPolynomial.divXPow`. -/
theorem divXPow_def (p : MvPolynomial σ R) (i₀ : σ) (k : ℕ) :
    divXPow p i₀ k = ∑ α ∈ p.support, monomial (α - Finsupp.single i₀ k) (p.coeff α) := rfl

/-- The largest power `k` such that `X i₀ ^ k ∣ p`, defined as the minimum `i₀`-exponent over
`p.support` when `p ≠ 0`, and `0` when `p = 0`. -/
@[expose] noncomputable def maxXPow (p : MvPolynomial σ R) (i₀ : σ) : ℕ :=
  if h : p.support.Nonempty then p.support.inf' h (fun α ↦ α i₀) else 0

/-- Definitional expansion of `PaperLib.MvPolynomial.maxXPow`. -/
theorem maxXPow_def (p : MvPolynomial σ R) (i₀ : σ) :
    maxXPow p i₀ = if h : p.support.Nonempty then p.support.inf' h (fun α ↦ α i₀) else 0 := rfl

/-- Divide `p` by the maximal power `X i₀ ^ (maxXPow p i₀)` dividing `p`. -/
@[expose] noncomputable def divMaxXPow (p : MvPolynomial σ R) (i₀ : σ) : MvPolynomial σ R :=
  divXPow p i₀ (maxXPow p i₀)

/-- Definitional expansion of `PaperLib.MvPolynomial.divMaxXPow`. -/
theorem divMaxXPow_def (p : MvPolynomial σ R) (i₀ : σ) :
    divMaxXPow p i₀ = divXPow p i₀ (maxXPow p i₀) := rfl

@[simp, grind =]
theorem divXPow_zero (i₀ : σ) (k : ℕ) : divXPow (0 : MvPolynomial σ R) i₀ k = 0 := by
  simp [divXPow_def]

@[simp, grind =]
theorem divXPow_zero_pow (p : MvPolynomial σ R) (i₀ : σ) : divXPow p i₀ 0 = p := by
  rw [divXPow_def]
  conv_rhs => rw [p.as_sum]
  simp

@[simp, grind =]
theorem maxXPow_zero (i₀ : σ) : maxXPow (0 : MvPolynomial σ R) i₀ = 0 := by
  simp [maxXPow_def]

@[simp, grind =]
theorem divMaxXPow_zero (i₀ : σ) : divMaxXPow (0 : MvPolynomial σ R) i₀ = 0 := by
  simp [divMaxXPow_def]

private lemma single_add_tsub_single {α : σ →₀ ℕ} {i₀ : σ} {k : ℕ} (hk : k ≤ α i₀) :
    Finsupp.single i₀ k + (α - Finsupp.single i₀ k) = α := by
  classical
  ext j
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · omega

private lemma coeff_X_pow_mul' (p : MvPolynomial σ R) (i₀ : σ) (k : ℕ) (α : σ →₀ ℕ) :
    (X i₀ ^ k * p).coeff α =
      if k ≤ α i₀ then p.coeff (α - Finsupp.single i₀ k) else 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  have hle : Finsupp.single i₀ k ≤ α ↔ k ≤ α i₀ := by
    rw [Finsupp.single_le_iff]
  simp only [hle, one_mul]

/-- Exact division identity: if every monomial of `p` has `i₀`-exponent at least `k`, then
`X i₀ ^ k * divXPow p i₀ k = p`. -/
theorem X_pow_mul_divXPow {p : MvPolynomial σ R} {i₀ : σ} {k : ℕ}
    (h : ∀ α ∈ p.support, k ≤ α i₀) :
    X i₀ ^ k * divXPow p i₀ k = p := by
  rw [divXPow_def, Finset.mul_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, single_add_tsub_single (h α hα)]

/-- Divisibility by `X i₀ ^ k` holds if and only if every monomial in `p.support` has
`i₀`-exponent at least `k`. -/
theorem X_pow_dvd_iff {p : MvPolynomial σ R} {i₀ : σ} {k : ℕ} :
    X i₀ ^ k ∣ p ↔ ∀ α ∈ p.support, k ≤ α i₀ := by
  constructor
  · rintro ⟨q, rfl⟩ α hα
    have hne : (X i₀ ^ k * q).coeff α ≠ 0 := mem_support_iff.mp hα
    rw [coeff_X_pow_mul'] at hne
    by_contra hk
    simp [hk] at hne
  · intro h
    exact ⟨divXPow p i₀ k, (X_pow_mul_divXPow h).symm⟩

/-- Divisibility by `X i₀` holds if and only if every monomial in `p.support` has positive
`i₀`-exponent. -/
theorem X_dvd_iff {p : MvPolynomial σ R} {i₀ : σ} :
    X i₀ ∣ p ↔ ∀ α ∈ p.support, 1 ≤ α i₀ := by
  simpa only [pow_one] using (X_pow_dvd_iff (p := p) (i₀ := i₀) (k := 1))

/-- Coefficient formula for `divXPow p i₀ k` when `X i₀ ^ k ∣ p`. -/
theorem coeff_divXPow {p : MvPolynomial σ R} {i₀ : σ} {k : ℕ}
    (h : ∀ α ∈ p.support, k ≤ α i₀) (β : σ →₀ ℕ) :
    (divXPow p i₀ k).coeff β = p.coeff (Finsupp.single i₀ k + β) := by
  have hmul := congrArg (fun f : MvPolynomial σ R ↦ f.coeff (Finsupp.single i₀ k + β))
    (X_pow_mul_divXPow h)
  rw [coeff_X_pow_mul'] at hmul
  have hk : k ≤ (Finsupp.single i₀ k + β) i₀ := by simp
  rw [ite_eq_left hk, add_tsub_cancel_left] at hmul
  exact hmul

/-- Support characterization for `divXPow p i₀ k` when `∀ α ∈ p.support, k ≤ α i₀`. -/
theorem mem_support_divXPow_iff {p : MvPolynomial σ R} {i₀ : σ} {k : ℕ}
    (h : ∀ α ∈ p.support, k ≤ α i₀) {β : σ →₀ ℕ} :
    β ∈ (divXPow p i₀ k).support ↔ Finsupp.single i₀ k + β ∈ p.support := by
  rw [mem_support_iff, mem_support_iff, coeff_divXPow h]

/-- Every monomial in `p.support` has `i₀`-exponent at least `maxXPow p i₀`. -/
theorem maxXPow_le_of_mem_support {p : MvPolynomial σ R} {i₀ : σ} {α : σ →₀ ℕ}
    (hα : α ∈ p.support) : maxXPow p i₀ ≤ α i₀ := by
  rw [maxXPow_def, dite_eq_left ⟨α, hα⟩]
  exact Finset.inf'_le (fun β ↦ β i₀) hα

/-- For `p ≠ 0`, `k ≤ maxXPow p i₀` if and only if `X i₀ ^ k ∣ p`. -/
theorem le_maxXPow_iff_X_pow_dvd {p : MvPolynomial σ R} {i₀ : σ} {k : ℕ} (hp : p ≠ 0) :
    k ≤ maxXPow p i₀ ↔ X i₀ ^ k ∣ p := by
  have hne : p.support.Nonempty := support_nonempty.mpr hp
  rw [maxXPow_def, dite_eq_left hne, Finset.le_inf'_iff, X_pow_dvd_iff]

/-- For `p ≠ 0`, there exists a monomial `α ∈ p.support` achieving `α i₀ = maxXPow p i₀`. -/
theorem exists_mem_support_eq_maxXPow {p : MvPolynomial σ R} {i₀ : σ} (hp : p ≠ 0) :
    ∃ α ∈ p.support, α i₀ = maxXPow p i₀ := by
  have hne : p.support.Nonempty := support_nonempty.mpr hp
  obtain ⟨α, hα, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun β : σ →₀ ℕ ↦ β i₀)
  exact ⟨α, hα, by rw [maxXPow_def, dite_eq_left hne, hmin]⟩

/-- Multiplying `divMaxXPow p i₀` by `X i₀ ^ (maxXPow p i₀)` always recovers `p`. -/
@[simp, grind =]
theorem X_pow_mul_divMaxXPow (p : MvPolynomial σ R) (i₀ : σ) :
    X i₀ ^ (maxXPow p i₀) * divMaxXPow p i₀ = p := by
  rw [divMaxXPow_def]
  exact X_pow_mul_divXPow fun α hα ↦ maxXPow_le_of_mem_support hα

/-- `X i₀ ^ (maxXPow p i₀)` always divides `p`. -/
theorem X_pow_maxXPow_dvd (p : MvPolynomial σ R) (i₀ : σ) :
    X i₀ ^ (maxXPow p i₀) ∣ p :=
  ⟨divMaxXPow p i₀, (X_pow_mul_divMaxXPow p i₀).symm⟩

/-- `divXPow p i₀ k` is nonzero whenever `p ≠ 0` and `∀ α ∈ p.support, k ≤ α i₀`. -/
theorem divXPow_ne_zero {p : MvPolynomial σ R} {i₀ : σ} {k : ℕ}
    (hp : p ≠ 0) (h : ∀ α ∈ p.support, k ≤ α i₀) : divXPow p i₀ k ≠ 0 := by
  intro h0
  apply hp
  rw [← X_pow_mul_divXPow h, h0, mul_zero]

/-- `divMaxXPow p i₀` is nonzero whenever `p ≠ 0`. -/
theorem divMaxXPow_ne_zero {p : MvPolynomial σ R} {i₀ : σ} (hp : p ≠ 0) :
    divMaxXPow p i₀ ≠ 0 :=
  divXPow_ne_zero hp fun _ hα ↦ maxXPow_le_of_mem_support hα

/-- `X i₀` does not divide `divMaxXPow p i₀` for any nonzero `p : MvPolynomial σ R`. -/
theorem not_X_dvd_divMaxXPow {p : MvPolynomial σ R} {i₀ : σ} (hp : p ≠ 0) :
    ¬ (X i₀ ∣ divMaxXPow p i₀) := by
  intro hdvd
  obtain ⟨α, hα, hαeq⟩ := exists_mem_support_eq_maxXPow (i₀ := i₀) hp
  have hmem : α - Finsupp.single i₀ (maxXPow p i₀) ∈ (divMaxXPow p i₀).support := by
    rw [divMaxXPow_def, mem_support_divXPow_iff (fun _ hβ ↦ maxXPow_le_of_mem_support hβ),
      single_add_tsub_single (maxXPow_le_of_mem_support hα)]
    exact hα
  have h1 := X_dvd_iff.mp hdvd _ hmem
  simp [Finsupp.tsub_apply, hαeq] at h1

/-- Left cancellation of `X i₀ ^ k`: `divXPow (X i₀ ^ k * q) i₀ k = q`. -/
@[simp, grind =]
theorem divXPow_X_pow_mul (q : MvPolynomial σ R) (i₀ : σ) (k : ℕ) :
    divXPow (X i₀ ^ k * q) i₀ k = q := by
  ext β
  rw [coeff_divXPow (X_pow_dvd_iff.mp (dvd_mul_right _ _)), coeff_X_pow_mul']
  have hk : k ≤ (Finsupp.single i₀ k + β) i₀ := by simp
  rw [ite_eq_left hk, add_tsub_cancel_left]

/-- Exact division by `X i₀ ^ k` preserves homogeneity of total degree `d`
(yielding degree `d - k`). -/
theorem isHomogeneous_divXPow {p : MvPolynomial σ R} {i₀ : σ} {k d : ℕ}
    (hp : p.IsHomogeneous d) (h : ∀ α ∈ p.support, k ≤ α i₀) :
    (divXPow p i₀ k).IsHomogeneous (d - k) := by
  intro β hβ
  have hmem : Finsupp.single i₀ k + β ∈ p.support :=
    (mem_support_divXPow_iff h).mp (mem_support_iff.mpr hβ)
  have hdeg : Finsupp.weight (1 : σ → ℕ) (Finsupp.single i₀ k + β) = d :=
    hp (mem_support_iff.mp hmem)
  rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  omega

/-- Exact division by `X i₀ ^ k` preserves weighted homogeneity with weight `fun _ ↦ (1 : ℕ)`. -/
theorem isWeightedHomogeneous_divXPow {p : MvPolynomial σ R} {i₀ : σ} {k d : ℕ}
    (hp : IsWeightedHomogeneous (fun _ : σ ↦ (1 : ℕ)) p d) (h : ∀ α ∈ p.support, k ≤ α i₀) :
    IsWeightedHomogeneous (fun _ : σ ↦ (1 : ℕ)) (divXPow p i₀ k) (d - k) :=
  isHomogeneous_divXPow hp h

/-- Dividing a homogeneous polynomial `p` of degree `d` by its maximal power of `X i₀` yields a
homogeneous polynomial of degree `d - maxXPow p i₀`. -/
theorem isHomogeneous_divMaxXPow {p : MvPolynomial σ R} {i₀ : σ} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    (divMaxXPow p i₀).IsHomogeneous (d - maxXPow p i₀) :=
  isHomogeneous_divXPow hp fun _ hα ↦ maxXPow_le_of_mem_support hα

/-- Weighted-homogeneous form of `PaperLib.MvPolynomial.isHomogeneous_divMaxXPow`. -/
theorem isWeightedHomogeneous_divMaxXPow {p : MvPolynomial σ R} {i₀ : σ} {d : ℕ}
    (hp : IsWeightedHomogeneous (fun _ : σ ↦ (1 : ℕ)) p d) :
    IsWeightedHomogeneous (fun _ : σ ↦ (1 : ℕ)) (divMaxXPow p i₀) (d - maxXPow p i₀) :=
  isHomogeneous_divMaxXPow hp

/-- If `X i₀ ^ k * q = p`, then `q = divXPow p i₀ k`. -/
theorem eq_divXPow_of_X_pow_mul_eq {p q : MvPolynomial σ R} {i₀ : σ} {k : ℕ}
    (h : X i₀ ^ k * q = p) : q = divXPow p i₀ k := by
  rw [← h, divXPow_X_pow_mul]

/-- Uniqueness of maximal `X i₀`-power factorization over any commutative semiring: if `p ≠ 0`,
`X i₀ ^ k * q = p`, and `¬ (X i₀ ∣ q)`, then `q = divMaxXPow p i₀` and `k = maxXPow p i₀`. -/
theorem eq_divMaxXPow_and_eq_maxXPow {p q : MvPolynomial σ R} {i₀ : σ} {k : ℕ}
    (hmul : X i₀ ^ k * q = p) (hndvd : ¬ (X i₀ ∣ q)) (hp : p ≠ 0) :
    q = divMaxXPow p i₀ ∧ k = maxXPow p i₀ := by
  have hk_le : k ≤ maxXPow p i₀ :=
    (le_maxXPow_iff_X_pow_dvd hp).mpr ⟨q, hmul.symm⟩
  have hle_k : maxXPow p i₀ ≤ k := by
    by_contra hlt
    push Not at hlt
    have hstep : k + 1 ≤ maxXPow p i₀ := hlt
    obtain ⟨r, hr⟩ := (le_maxXPow_iff_X_pow_dvd hp).mp hstep
    apply hndvd
    refine ⟨r, ?_⟩
    have heq : X i₀ ^ k * (X i₀ * r) = X i₀ ^ k * q := by
      rw [← mul_assoc, ← pow_succ, ← hr, hmul]
    have hq := congrArg (fun f ↦ divXPow f i₀ k) heq
    simpa only [divXPow_X_pow_mul] using hq.symm
  have hkeq : k = maxXPow p i₀ := le_antisymm hk_le hle_k
  refine ⟨?_, hkeq⟩
  rw [divMaxXPow_def, ← hkeq]
  exact eq_divXPow_of_X_pow_mul_eq hmul

end CommSemiring

/-! ### 2. Compatibility between standard and unit-weight gradings on `MvPolynomial` -/

section GradingBridge

variable {σ R : Type*} [CommSemiring R]

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
attribute [local instance] _root_.MvPolynomial.weightedGradedAlgebra in
/-- On `MvPolynomial σ R`, ideal homogeneity with respect to `homogeneousSubmodule σ R` coincides
with homogeneity with respect to `weightedHomogeneousSubmodule R (fun _ : σ ↦ (1 : ℕ))`. -/
theorem ideal_isHomogeneous_iff_weighted_one (I : Ideal (MvPolynomial σ R)) :
    I.IsHomogeneous (homogeneousSubmodule σ R) ↔
      I.IsHomogeneous (weightedHomogeneousSubmodule R (fun _ : σ ↦ (1 : ℕ))) := by
  rfl

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
/-- If `I` is homogeneous for `homogeneousSubmodule σ R`, then its principal saturation
`I.elemSaturation (X i₀)` is also homogeneous for `homogeneousSubmodule σ R`. -/
theorem ideal_isHomogeneous_elemSaturation_X {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) (i₀ : σ) :
    (I.elemSaturation (X i₀)).IsHomogeneous (homogeneousSubmodule σ R) :=
  hI.elemSaturation ⟨1, isHomogeneous_X R i₀⟩

attribute [local instance] _root_.MvPolynomial.weightedGradedAlgebra in
/-- If `I` is homogeneous for `weightedHomogeneousSubmodule R (fun _ : σ ↦ (1 : ℕ))`, then its
principal saturation `I.elemSaturation (X i₀)` is also homogeneous for that grading. -/
theorem ideal_isHomogeneous_weighted_one_elemSaturation_X {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule R (fun _ : σ ↦ (1 : ℕ)))) (i₀ : σ) :
    (I.elemSaturation (X i₀)).IsHomogeneous
      (weightedHomogeneousSubmodule R (fun _ : σ ↦ (1 : ℕ))) :=
  hI.elemSaturation ⟨1, isWeightedHomogeneous_X R (fun _ : σ ↦ (1 : ℕ)) i₀⟩

end GradingBridge

end PaperLib.MvPolynomial

/-! ### 3. Leading monomials of `divXPow` and `divMaxXPow` -/

namespace PaperLib.MonomialOrder

open _root_.MonomialOrder _root_.MvPolynomial PaperLib.MvPolynomial

private lemma leadingCoeff_X_pow_mem_nonZeroDivisors {σ R : Type*} [CommSemiring R]
    (m : _root_.MonomialOrder σ) (i₀ : σ) (k : ℕ) :
    m.leadingCoeff (X i₀ ^ k : MvPolynomial σ R) ∈ nonZeroDivisors R := by
  rw [(m.monic_X (s := i₀)).pow.leadingCoeff_eq_one]
  exact Submonoid.one_mem _

private lemma degree_X_pow_mul {σ R : Type*} [CommSemiring R] [Nontrivial R]
    (m : _root_.MonomialOrder σ) {q : MvPolynomial σ R} (hq : q ≠ 0) (i₀ : σ) (k : ℕ) :
    m.degree (X i₀ ^ k * q) = Finsupp.single i₀ k + m.degree q := by
  rw [m.degree_mul_of_left_mem_nonZeroDivisors (leadingCoeff_X_pow_mem_nonZeroDivisors m i₀ k) hq,
    m.degree_pow_of_pow_leadingCoeff_ne_zero (by rw [m.leadingCoeff_X]; simp),
    m.degree_X, Finsupp.smul_single, smul_eq_mul, mul_one]

section MonomialOrderDiv

variable {σ R : Type*} [CommSemiring R]

/-- For any monomial order `m` and any `p` divisible by `X i₀ ^ k`, the leading exponent of
`divXPow p i₀ k` equals `m.degree p - Finsupp.single i₀ k`. -/
theorem degree_divXPow (m : _root_.MonomialOrder σ) {p : MvPolynomial σ R} {i₀ : σ} {k : ℕ}
    (h : ∀ α ∈ p.support, k ≤ α i₀) :
    m.degree (divXPow p i₀ k) = m.degree p - Finsupp.single i₀ k := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hnt : Nontrivial R := nontrivial_of_ne _ _ (m.leadingCoeff_ne_zero_iff.mpr hp)
  have hq : divXPow p i₀ k ≠ 0 := divXPow_ne_zero hp h
  have hmul := degree_X_pow_mul m hq i₀ k
  rw [X_pow_mul_divXPow h] at hmul
  rw [hmul, add_tsub_cancel_left]

/-- For any monomial order `m`, the leading exponent of `divMaxXPow p i₀` equals
`m.degree p - Finsupp.single i₀ (maxXPow p i₀)`. -/
theorem degree_divMaxXPow (m : _root_.MonomialOrder σ) (p : MvPolynomial σ R) (i₀ : σ) :
    m.degree (divMaxXPow p i₀) = m.degree p - Finsupp.single i₀ (maxXPow p i₀) :=
  degree_divXPow m fun _ hα ↦ maxXPow_le_of_mem_support hα

/-- Multiplying by `X i₀ ^ k` preserves leading coefficients under any monomial order. -/
theorem leadingCoeff_divXPow (m : _root_.MonomialOrder σ) {p : MvPolynomial σ R} {i₀ : σ} {k : ℕ}
    (h : ∀ α ∈ p.support, k ≤ α i₀) :
    m.leadingCoeff (divXPow p i₀ k) = m.leadingCoeff p := by
  have hmul := m.leadingCoeff_mul_of_left_mem_nonZeroDivisors (g := divXPow p i₀ k)
    (leadingCoeff_X_pow_mem_nonZeroDivisors m i₀ k)
  rw [X_pow_mul_divXPow h, (m.monic_X (s := i₀)).pow.leadingCoeff_eq_one, one_mul] at hmul
  exact hmul.symm

/-- Dividing by the maximal power of `X i₀` preserves leading coefficients. -/
theorem leadingCoeff_divMaxXPow (m : _root_.MonomialOrder σ) (p : MvPolynomial σ R) (i₀ : σ) :
    m.leadingCoeff (divMaxXPow p i₀) = m.leadingCoeff p :=
  leadingCoeff_divXPow m fun _ hα ↦ maxXPow_le_of_mem_support hα

end MonomialOrderDiv

/-! ### 4. Homogeneous `degRevLex` leading-term divisibility -/

private lemma finsupp_degree_eq_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) {α : σ →₀ ℕ} (hα : α ∈ p.support) :
    α.degree = d := by
  rw [Finsupp.degree_eq_weight_one]
  exact hp (mem_support_iff.mp hα)

section DegRevLexHomogeneous

variable {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ] [CommSemiring R]

/-- **Homogeneous `degRevLex` minimality at the greatest index.** If `i₀ : σ` is the greatest index
(`∀ i, i ≤ i₀`, so `X i₀` is the smallest variable for `TauCeti.MonomialOrder.degRevLex`) and `p`
is homogeneous of degree `d`, then every monomial `α ∈ p.support` has `i₀`-exponent at least the
`i₀`-exponent of `degRevLex.degree p`. -/
theorem le_of_mem_support_of_isHomogeneous_degRevLex {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) {α : σ →₀ ℕ} (hα : α ∈ p.support) :
    (TauCeti.MonomialOrder.degRevLex.degree p) i₀ ≤ α i₀ := by
  have hp0 : p ≠ 0 := support_nonempty.mp ⟨α, hα⟩
  have hdeg_mem : TauCeti.MonomialOrder.degRevLex.degree p ∈ p.support :=
    TauCeti.MonomialOrder.degRevLex.degree_mem_support hp0
  have hle : α ≼[TauCeti.MonomialOrder.degRevLex] TauCeti.MonomialOrder.degRevLex.degree p :=
    TauCeti.MonomialOrder.degRevLex.le_degree hα
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hαeq : α = TauCeti.MonomialOrder.degRevLex.degree p :=
      TauCeti.MonomialOrder.degRevLex.toSyn.injective heq
    rw [hαeq]
  · rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists] at hlt
    have hdeg_eq : α.degree = (TauCeti.MonomialOrder.degRevLex.degree p).degree := by
      rw [finsupp_degree_eq_of_isHomogeneous hp hα,
        finsupp_degree_eq_of_isHomogeneous hp hdeg_mem]
    rcases hlt with hdeg_lt | ⟨-, i, hi_eq, hi_lt⟩
    · simp only [TauCeti.ofDegRevLex_toDegRevLex] at hdeg_lt
      omega
    · simp only [TauCeti.ofDegRevLex_toDegRevLex] at hi_eq hi_lt
      rcases eq_or_lt_of_le (hi₀ i) with rfl | hlt_i₀
      · exact le_of_lt hi_lt
      · exact le_of_eq (hi_eq i₀ hlt_i₀).symm

/-- Weighted-homogeneous form of
`PaperLib.MonomialOrder.le_of_mem_support_of_isHomogeneous_degRevLex` for weight
`fun _ : σ ↦ (1 : ℕ)`. -/
theorem le_of_mem_support_of_isWeightedHomogeneous_degRevLex {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {p : MvPolynomial σ R} {d : ℕ}
    (hp : IsWeightedHomogeneous (fun _ : σ ↦ (1 : ℕ)) p d) {α : σ →₀ ℕ} (hα : α ∈ p.support) :
    (TauCeti.MonomialOrder.degRevLex.degree p) i₀ ≤ α i₀ :=
  le_of_mem_support_of_isHomogeneous_degRevLex hi₀ hp hα

/-- **Homogeneous `degRevLex` power-divisibility criterion.** For a greatest index `i₀` and a
nonzero homogeneous polynomial `p`, `X i₀ ^ k ∣ p` if and only if
`k ≤ (TauCeti.MonomialOrder.degRevLex.degree p) i₀`. -/
theorem X_pow_dvd_iff_le_degree_degRevLex {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) (k : ℕ) :
    X i₀ ^ k ∣ p ↔ k ≤ (TauCeti.MonomialOrder.degRevLex.degree p) i₀ := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h
    exact h _ (TauCeti.MonomialOrder.degRevLex.degree_mem_support hp0)
  · intro hk α hα
    exact hk.trans (le_of_mem_support_of_isHomogeneous_degRevLex hi₀ hp hα)

/-- Weighted-homogeneous form of `PaperLib.MonomialOrder.X_pow_dvd_iff_le_degree_degRevLex` for
weight `fun _ : σ ↦ (1 : ℕ)`. -/
theorem X_pow_dvd_iff_le_degree_degRevLex_of_isWeightedHomogeneous {i₀ : σ}
    (hi₀ : ∀ i : σ, i ≤ i₀) {p : MvPolynomial σ R} {d : ℕ}
    (hp : IsWeightedHomogeneous (fun _ : σ ↦ (1 : ℕ)) p d) (hp0 : p ≠ 0) (k : ℕ) :
    X i₀ ^ k ∣ p ↔ k ≤ (TauCeti.MonomialOrder.degRevLex.degree p) i₀ :=
  X_pow_dvd_iff_le_degree_degRevLex hi₀ hp hp0 k

/-- For a greatest index `i₀` and a nonzero homogeneous polynomial `p`, `X i₀ ∣ p` if and only if
`0 < (TauCeti.MonomialOrder.degRevLex.degree p) i₀`. -/
theorem X_dvd_iff_pos_degree_degRevLex {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) :
    X i₀ ∣ p ↔ 0 < (TauCeti.MonomialOrder.degRevLex.degree p) i₀ := by
  simpa only [pow_one, Nat.succ_le_iff] using
    X_pow_dvd_iff_le_degree_degRevLex hi₀ hp hp0 1

/-- Weighted-homogeneous form of `PaperLib.MonomialOrder.X_dvd_iff_pos_degree_degRevLex` for
weight `fun _ : σ ↦ (1 : ℕ)`. -/
theorem X_dvd_iff_pos_degree_degRevLex_of_isWeightedHomogeneous {i₀ : σ}
    (hi₀ : ∀ i : σ, i ≤ i₀) {p : MvPolynomial σ R} {d : ℕ}
    (hp : IsWeightedHomogeneous (fun _ : σ ↦ (1 : ℕ)) p d) (hp0 : p ≠ 0) :
    X i₀ ∣ p ↔ 0 < (TauCeti.MonomialOrder.degRevLex.degree p) i₀ :=
  X_dvd_iff_pos_degree_degRevLex hi₀ hp hp0

/-- If `p` is nonzero and homogeneous and not divisible by the smallest `degRevLex` variable `X i₀`,
then `X i₀` does not appear in the `degRevLex` leading monomial of `p`. -/
theorem degree_apply_eq_zero_of_not_X_dvd_degRevLex {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (hp0 : p ≠ 0)
    (hndvd : ¬ (X i₀ ∣ p)) :
    (TauCeti.MonomialOrder.degRevLex.degree p) i₀ = 0 := by
  have hnotpos : ¬ 0 < (TauCeti.MonomialOrder.degRevLex.degree p) i₀ :=
    (X_dvd_iff_pos_degree_degRevLex hi₀ hp hp0).not.mp hndvd
  omega

/-- For a nonzero homogeneous polynomial `p` and greatest index `i₀`, the maximal `X i₀`-power
dividing `p` equals the `i₀`-exponent of `TauCeti.MonomialOrder.degRevLex.degree p`. -/
theorem maxXPow_eq_degree_degRevLex {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) :
    maxXPow p i₀ = (TauCeti.MonomialOrder.degRevLex.degree p) i₀ := by
  apply le_antisymm
  · exact maxXPow_le_of_mem_support (TauCeti.MonomialOrder.degRevLex.degree_mem_support hp0)
  · exact (le_maxXPow_iff_X_pow_dvd hp0).mpr
      ((X_pow_dvd_iff_le_degree_degRevLex hi₀ hp hp0 _).mpr le_rfl)

/-- After dividing a nonzero homogeneous polynomial `p` by its maximal power of the smallest
`degRevLex` variable `X i₀`, the `degRevLex` leading monomial has `i₀`-exponent `0`. -/
theorem degree_divMaxXPow_apply_eq_zero_degRevLex {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (hp0 : p ≠ 0) :
    (TauCeti.MonomialOrder.degRevLex.degree (divMaxXPow p i₀)) i₀ = 0 := by
  rw [degree_divMaxXPow, Finsupp.tsub_apply, Finsupp.single_eq_same,
    maxXPow_eq_degree_degRevLex hi₀ hp hp0, Nat.sub_self]

end DegRevLexHomogeneous

/-! ### 5. Reverse-lexicographic saturation Gröbner basis theorem -/

/-- The set of polynomials obtained from nonzero members `g ∈ G` by factoring out a power of `X i₀`
until `X i₀` no longer divides the quotient coincides with `(fun g ↦ divMaxXPow g i₀) '' (G \ {0})`.
-/
theorem setOf_X_pow_mul_eq_not_X_dvd_eq_image_divMaxXPow {σ R : Type*} [CommSemiring R]
    (G : Set (MvPolynomial σ R)) (i₀ : σ) :
    {q | ∃ g ∈ G, g ≠ 0 ∧ ∃ k : ℕ, X i₀ ^ k * q = g ∧ ¬ (X i₀ ∣ q)} =
      (fun g ↦ divMaxXPow g i₀) '' (G \ {0}) := by
  ext q
  constructor
  · rintro ⟨g, hgG, hg0, k, hmul, hndvd⟩
    refine ⟨g, ⟨hgG, hg0⟩, ?_⟩
    exact (eq_divMaxXPow_and_eq_maxXPow hmul hndvd hg0).1.symm
  · rintro ⟨g, ⟨hgG, hg0⟩, rfl⟩
    exact ⟨g, hgG, hg0, maxXPow g i₀, X_pow_mul_divMaxXPow g i₀, not_X_dvd_divMaxXPow hg0⟩

section RevLexSaturation

variable {σ K : Type*} [LinearOrder σ] [WellFoundedGT σ] [Field K]

attribute [local instance] _root_.MvPolynomial.weightedGradedAlgebra in
/-- **Reverse-lexicographic saturation theorem (image form).** Let `i₀ : σ` be the greatest index
(`∀ i, i ≤ i₀`, so `X i₀` is the smallest variable for `TauCeti.MonomialOrder.degRevLex`), and let
`G` be a `degRevLex` Gröbner basis of `I : Ideal (MvPolynomial σ K)` consisting of homogeneous
polynomials. Then `(fun g ↦ divMaxXPow g i₀) '' (G \ {0})` is a `degRevLex` Gröbner basis of the
principal saturation `I.elemSaturation (X i₀)`. -/
theorem IsGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow {i₀ : σ}
    (hi₀ : ∀ i : σ, i ≤ i₀) {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis G I)
    (hhom : ∀ g ∈ G, ∃ d : ℕ, g.IsHomogeneous d) :
    TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis
      ((fun g ↦ divMaxXPow g i₀) '' (G \ {0})) (I.elemSaturation (X i₀)) := by
  let m : _root_.MonomialOrder σ := TauCeti.MonomialOrder.degRevLex
  -- Step 1: Homogeneity of `I` transfers to the saturation ideal `I.elemSaturation (X i₀)`.
  have hIhom : I.IsHomogeneous (weightedHomogeneousSubmodule K (fun _ : σ ↦ (1 : ℕ))) :=
    hG.isHomogeneous hhom
  have hSathom :
      (I.elemSaturation (X i₀)).IsHomogeneous
        (weightedHomogeneousSubmodule K (fun _ : σ ↦ (1 : ℕ))) :=
    ideal_isHomogeneous_weighted_one_elemSaturation_X hIhom i₀
  rw [isGroebnerBasis_iff_forall_exists_degree_le_degree
    (fun _ _ hq0 ↦ m.isUnit_leadingCoeff.mpr hq0)]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨g, ⟨hgG, -⟩, rfl⟩
    exact Ideal.mem_elemSaturation_iff.mpr
      ⟨maxXPow g i₀, by rw [X_pow_mul_divMaxXPow]; exact hG.subset hgG⟩
  · -- Step 2: Replace nonzero `f ∈ I.elemSaturation (X i₀)` by its top homogeneous component.
    intro f hf hf0
    let w : σ → ℕ := fun _ ↦ 1
    let f₀ : MvPolynomial σ K :=
      weightedHomogeneousComponent w (Finsupp.weight w (m.degree f)) f
    have hf₀_mem : f₀ ∈ I.elemSaturation (X i₀) :=
      weightedHomogeneousComponent_mem_of_mem K w hSathom hf _
    have hf₀_deg : m.degree f₀ = m.degree f :=
      m.degree_weightedHomogeneousComponent_weight_degree w f
    have hf₀_ne : f₀ ≠ 0 := by
      rw [← m.leadingCoeff_ne_zero_iff,
        m.leadingCoeff_weightedHomogeneousComponent_weight_degree w f,
        m.leadingCoeff_ne_zero_iff]
      exact hf0
    -- Step 3: Lift `f₀` into `I` by `X i₀ ^ n` and apply the Gröbner basis property of `G`.
    obtain ⟨n, hn⟩ := Ideal.mem_elemSaturation_iff.mp hf₀_mem
    have hXnf₀_ne : X i₀ ^ n * f₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (X_ne_zero i₀)) hf₀_ne
    obtain ⟨g, hgG, hg0, hg_le⟩ := hG.exists_degree_le_degree hn hXnf₀_ne
    obtain ⟨d, hgd⟩ := hhom g hgG
    refine ⟨divMaxXPow g i₀, ⟨g, ⟨hgG, hg0⟩, rfl⟩, divMaxXPow_ne_zero hg0, ?_⟩
    -- Step 4: Compare leading exponents coordinatewise using homogeneous `degRevLex` minimality.
    have hdegX := degree_X_pow_mul m hf₀_ne i₀ n
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [degree_divMaxXPow_apply_eq_zero_degRevLex hi₀ hgd hg0]
      exact Nat.zero_le _
    · have hle_i := hg_le i
      rw [hdegX, Finsupp.add_apply, Finsupp.single_eq_of_ne hi, zero_add, hf₀_deg] at hle_i
      rw [degree_divMaxXPow, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi, tsub_zero]
      exact hle_i

/-- **Reverse-lexicographic saturation theorem.** Let `i₀ : σ` be the greatest index
(`∀ i, i ≤ i₀`, so `X i₀` is the smallest variable for `TauCeti.MonomialOrder.degRevLex`), and let
`G` be a homogeneous `degRevLex` Gröbner basis of `I : Ideal (MvPolynomial σ K)`. Then the
polynomials `q` obtained from nonzero `g ∈ G` by dividing out the maximal power of `X i₀`
(`X i₀ ^ k * q = g` with `¬ (X i₀ ∣ q)`) form a `degRevLex` Gröbner basis of
`I.elemSaturation (X i₀)`. -/
theorem IsGroebnerBasis.degRevLex_elemSaturation_X {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis G I)
    (hhom : ∀ g ∈ G, ∃ d : ℕ, g.IsHomogeneous d) :
    TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis
      {q | ∃ g ∈ G, g ≠ 0 ∧ ∃ k : ℕ, X i₀ ^ k * q = g ∧ ¬ (X i₀ ∣ q)}
      (I.elemSaturation (X i₀)) := by
  rw [setOf_X_pow_mul_eq_not_X_dvd_eq_image_divMaxXPow]
  exact IsGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow hi₀ hG hhom

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
attribute [local instance] _root_.MvPolynomial.weightedGradedAlgebra in
/-- **Reverse-lexicographic saturation theorem for reduced Gröbner bases (image form).** If `G` is
the reduced monic `degRevLex` Gröbner basis of a homogeneous ideal `I : Ideal (MvPolynomial σ K)`,
then `(fun g ↦ divMaxXPow g i₀) '' G` is a `degRevLex` Gröbner basis of
`I.elemSaturation (X i₀)`. -/
theorem IsReducedGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow {i₀ : σ}
    (hi₀ : ∀ i : σ, i ≤ i₀) {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : TauCeti.MonomialOrder.degRevLex.IsReducedGroebnerBasis G I)
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis
      ((fun g ↦ divMaxXPow g i₀) '' G) (I.elemSaturation (X i₀)) := by
  have hI' : I.IsHomogeneous (weightedHomogeneousSubmodule K (fun _ : σ ↦ (1 : ℕ))) := hI
  have hdiff : G \ {0} = G := by
    ext g
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact hG.ne_zero g
  have hhom : ∀ g ∈ G, ∃ d : ℕ, g.IsHomogeneous d := fun g hg ↦
    ⟨_, hG.isWeightedHomogeneous hI' hg⟩
  simpa only [hdiff] using
    IsGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow hi₀ hG.isGroebnerBasis hhom

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
/-- **Reverse-lexicographic saturation theorem for reduced Gröbner bases.** If `G` is the reduced
monic `degRevLex` Gröbner basis of a homogeneous ideal `I : Ideal (MvPolynomial σ K)`, then the
polynomials `q` satisfying `X i₀ ^ k * q = g` with `¬ (X i₀ ∣ q)` for some `g ∈ G` and `k : ℕ`
form a `degRevLex` Gröbner basis of `I.elemSaturation (X i₀)`. -/
theorem IsReducedGroebnerBasis.degRevLex_elemSaturation_X {i₀ : σ} (hi₀ : ∀ i : σ, i ≤ i₀)
    {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : TauCeti.MonomialOrder.degRevLex.IsReducedGroebnerBasis G I)
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K)) :
    TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis
      {q | ∃ g ∈ G, ∃ k : ℕ, X i₀ ^ k * q = g ∧ ¬ (X i₀ ∣ q)}
      (I.elemSaturation (X i₀)) := by
  have hdiff : G \ {0} = G := by
    ext g
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact hG.ne_zero g
  have hset :
      {q | ∃ g ∈ G, ∃ k : ℕ, X i₀ ^ k * q = g ∧ ¬ (X i₀ ∣ q)} =
        (fun g ↦ divMaxXPow g i₀) '' G := by
    have h1 :
        {q | ∃ g ∈ G, ∃ k : ℕ, X i₀ ^ k * q = g ∧ ¬ (X i₀ ∣ q)} =
          {q | ∃ g ∈ G, g ≠ 0 ∧ ∃ k : ℕ, X i₀ ^ k * q = g ∧ ¬ (X i₀ ∣ q)} := by
      ext q
      exact ⟨fun ⟨g, hgG, hrest⟩ ↦ ⟨g, hgG, hG.ne_zero g hgG, hrest⟩,
        fun ⟨g, hgG, _, hrest⟩ ↦ ⟨g, hgG, hrest⟩⟩
    rw [h1, setOf_X_pow_mul_eq_not_X_dvd_eq_image_divMaxXPow, hdiff]
  rw [hset]
  exact IsReducedGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow hi₀ hG hI

end RevLexSaturation

/-! ### 6. Concrete witnesses and sharpness in `MvPolynomial (Fin 2) ℚ` -/

section Witnesses

private lemma degree_X0_mul_X1_fin_two (m : _root_.MonomialOrder (Fin 2)) :
    m.degree (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
  rw [m.degree_mul_of_mul_leadingCoeff_ne_zero
    (by rw [m.leadingCoeff_X, m.leadingCoeff_X]; simp), m.degree_X, m.degree_X]

private lemma monic_X0_mul_X1_fin_two (m : _root_.MonomialOrder (Fin 2)) :
    m.Monic (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ) := by
  rw [Monic, m.leadingCoeff_mul_of_mul_leadingCoeff_ne_zero
    (by rw [m.leadingCoeff_X, m.leadingCoeff_X]; simp), m.leadingCoeff_X, m.leadingCoeff_X,
    mul_one]

/-- Positive witness: `{X 0 * X 1}` is a reduced monic `degRevLex` Gröbner basis of
`Ideal.span {X 0 * X 1}` in `MvPolynomial (Fin 2) ℚ`. -/
theorem isReducedGroebnerBasis_degRevLex_span_X0_mul_X1 :
    let p : MvPolynomial (Fin 2) ℚ := X 0 * X 1
    TauCeti.MonomialOrder.degRevLex.IsReducedGroebnerBasis {p} (Ideal.span {p}) := by
  intro p
  let m : _root_.MonomialOrder (Fin 2) := TauCeti.MonomialOrder.degRevLex
  have hp_ne : p ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  have hgb : m.IsGroebnerBasis {p} (Ideal.span {p}) := by
    rw [isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.mpr hg0)]
    refine ⟨Ideal.subset_span, fun f hf hf0 ↦ ?_⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    have hq0 : q ≠ 0 := right_ne_zero_of_mul hf0
    refine ⟨p, Set.mem_singleton p, hp_ne, ?_⟩
    have hmul : m.leadingCoeff p * m.leadingCoeff q ≠ 0 :=
      mul_ne_zero (m.leadingCoeff_ne_zero_iff.mpr hp_ne) (m.leadingCoeff_ne_zero_iff.mpr hq0)
    rw [m.degree_mul_of_mul_leadingCoeff_ne_zero hmul]
    exact le_self_add
  refine ⟨hgb, ?_, ?_, ?_⟩
  · rintro _ rfl; exact hp_ne
  · rintro _ rfl; exact monic_X0_mul_X1_fin_two m
  · rintro _ rfl _ _ _ rfl hne; exact (hne rfl).elim

attribute [local instance] _root_.MvPolynomial.gradedAlgebra in
/-- Positive saturation witness: applying
`PaperLib.MonomialOrder.IsReducedGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow` to
`I = Ideal.span {X 0 * X 1}` with `i₀ = 1` (the greatest index in `Fin 2`) yields that `{X 0}` is a
`degRevLex` Gröbner basis of `I.elemSaturation (X 1)`. -/
theorem isGroebnerBasis_degRevLex_elemSaturation_X0_mul_X1 :
    TauCeti.MonomialOrder.degRevLex.IsGroebnerBasis
      ({X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))
      ((Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ))).elemSaturation
        (X 1)) := by
  let p : MvPolynomial (Fin 2) ℚ := X 0 * X 1
  have hIhom : (Ideal.span {p}).IsHomogeneous (homogeneousSubmodule (Fin 2) ℚ) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ rfl
    exact ⟨1 + 1, (isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ 1)⟩
  have hred := isReducedGroebnerBasis_degRevLex_span_X0_mul_X1
  have hsat := IsReducedGroebnerBasis.degRevLex_elemSaturation_X_image_divMaxXPow
    (i₀ := (1 : Fin 2)) (fun i ↦ Fin.le_last i) hred hIhom
  have hdiv : divMaxXPow p 1 = X 0 := by
    have hp_ne : p ≠ 0 := mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
    have hmul : X (1 : Fin 2) ^ 1 * X 0 = p := by simp [p, mul_comm]
    have hndvd : ¬ (X (1 : Fin 2) ∣ (X 0 : MvPolynomial (Fin 2) ℚ)) := by
      rw [X_dvd_iff]
      intro h
      have h0 :
          Finsupp.single (0 : Fin 2) 1 ∈ (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).support := by
        simp [X]
      have hle := h _ h0
      simp at hle
    exact (eq_divMaxXPow_and_eq_maxXPow hmul hndvd hp_ne).1.symm
  have himg : (fun g ↦ divMaxXPow g (1 : Fin 2)) '' ({p} : Set (MvPolynomial (Fin 2) ℚ)) =
      {X 0} := by
    rw [Set.image_singleton, hdiv]
  rwa [himg] at hsat

/-- Concrete ideal identity witnessed by reverse-lexicographic saturation:
`(Ideal.span {X 0 * X 1}).elemSaturation (X 1) = Ideal.span {X 0}` in `MvPolynomial (Fin 2) ℚ`. -/
theorem elemSaturation_span_X0_mul_X1_eq_span_X0 :
    (Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ))).elemSaturation (X 1) =
      Ideal.span ({X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)) :=
  isGroebnerBasis_degRevLex_elemSaturation_X0_mul_X1.ideal_eq_span

/-- Sharpness witness for the maximality hypothesis `∀ i, i ≤ i₀`: in `MvPolynomial (Fin 2) ℚ`,
taking the non-maximal index `i₀ = 0`, the polynomial `p = X 0 * X 1 - X 1 ^ 2` is nonzero and
homogeneous of degree `2`, has `(TauCeti.MonomialOrder.degRevLex.degree p) 0 = 1`, yet is not
divisible by `X 0`. -/
theorem not_X0_dvd_homogeneous_degRevLex_sharpness :
    let p : MvPolynomial (Fin 2) ℚ := X 0 * X 1 - X 1 ^ 2
    p ≠ 0 ∧ p.IsHomogeneous 2 ∧
      (TauCeti.MonomialOrder.degRevLex.degree p) 0 = 1 ∧
      ¬ (X (0 : Fin 2) ∣ p) := by
  intro p
  let m : _root_.MonomialOrder (Fin 2) := TauCeti.MonomialOrder.degRevLex
  -- Step 1: `X 1 ^ 2` is strictly smaller than `X 0 * X 1` in `degRevLex`, fixing `m.degree p`.
  have hlt : m.degree (-(X (1 : Fin 2) ^ 2) : MvPolynomial (Fin 2) ℚ) ≺[m]
      m.degree (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ) := by
    rw [m.degree_neg, m.degree_pow_of_pow_leadingCoeff_ne_zero (by rw [m.leadingCoeff_X]; simp),
      m.degree_X, Finsupp.smul_single, smul_eq_mul, mul_one, degree_X0_mul_X1_fin_two,
      TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
    refine Or.inr ⟨by simp, 1, fun j hj ↦ absurd hj (Fin.not_lt.2 (Fin.le_last j)), by simp⟩
  have hdeg : m.degree p = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    change m.degree (X 0 * X 1 - X 1 ^ 2) = _
    rw [sub_eq_add_neg, m.degree_add_of_lt hlt, degree_X0_mul_X1_fin_two]
  -- Step 2: Verify `p ≠ 0` and homogeneity of total degree `2`.
  have hp_ne : p ≠ 0 := by
    intro h0
    have hd := congrArg (fun f : MvPolynomial (Fin 2) ℚ ↦ (m.degree f) 0) h0
    simp [hdeg] at hd
  have hp_hom : p.IsHomogeneous 2 := by
    have h1 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ 1)
    have h2 : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℚ (1 : Fin 2)).pow 2
    exact h1.sub h2
  -- Step 3: Rule out `X 0 ∣ p` via the uncancelled support monomial `X 1 ^ 2`.
  have hndvd : ¬ (X (0 : Fin 2) ∣ p) := by
    rw [X_dvd_iff]
    intro h
    have hmem : Finsupp.single (1 : Fin 2) 2 ∈ p.support := by
      have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (1 : Fin 2) 2 := fun heq ↦ by
        have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) heq
        simp at this
      have hX01 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℚ) =
          monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        simp [X, monomial_mul_monomial]
      have hX12 : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) =
          monomial (Finsupp.single 1 2) 1 := by
        rw [X_pow_eq_monomial]
      rw [mem_support_iff]
      change (X 0 * X 1 - X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 2) ≠ 0
      rw [coeff_sub, hX01, hX12, coeff_monomial, ite_eq_right hne, coeff_monomial,
        ite_eq_left rfl]
      norm_num
    have hle := h _ hmem
    simp at hle
  refine ⟨hp_ne, hp_hom, ?_, hndvd⟩
  simp [m, hdeg]

end Witnesses

end PaperLib.MonomialOrder
