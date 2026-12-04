module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Module Endomorphism Polynomials, Height Additivity, and Iterates

This module develops the algebraic theory of Lubin-Tate polynomials, formal
$\mathcal{O}_K$-endomorphism polynomials and power series of height $n$ modulo an ideal $I$,
Weierstrass reduction modulo $I$, height additivity under polynomial composition and formal power
series substitution, $m$-fold uniformizer multiplication iterates $[\pi^m](X)$, arithmetic
witnesses over $\mathbb{Z}$ and $\mathbb{Z}/p^2\mathbb{Z}$, and sharpness over
$\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

- `ShimuraVarieties.FormalModuleHeight.lubinTatePoly`,
  `ShimuraVarieties.FormalModuleHeight.lubinTatePoly_def`,
  `ShimuraVarieties.FormalModuleHeight.coeff_lubinTatePoly`,
  `ShimuraVarieties.FormalModuleHeight.natDegree_lubinTatePoly_of_isUnit`,
  `ShimuraVarieties.FormalModuleHeight.natDegree_lubinTatePoly_of_isRegular`,
  `ShimuraVarieties.FormalModuleHeight.monic_lubinTatePoly`,
  `ShimuraVarieties.FormalModuleHeight.isDistinguishedAt_lubinTatePoly_one`: Lubin-Tate
  polynomials $\pi X + u X^{q^n}$, coefficients, derivatives, degrees, and distinguishedness.
- `ShimuraVarieties.FormalModuleHeight.IsHeightEndoPoly`,
  `ShimuraVarieties.FormalModuleHeight.isHeightEndoPoly_def`,
  `ShimuraVarieties.FormalModuleHeight.IsHeightEndoPoly.map_mk_eq`,
  `ShimuraVarieties.FormalModuleHeight.isHeightEndoPoly_iff_map_mk_eq`,
  `ShimuraVarieties.FormalModuleHeight.IsHeightEndoPoly.height_unique`,
  `ShimuraVarieties.FormalModuleHeight.IsDistinguishedHeightPoly`,
  `ShimuraVarieties.FormalModuleHeight.isDistinguishedHeightPoly_def`,
  `ShimuraVarieties.FormalModuleHeight.isDistinguishedHeightPoly_iff_isDistinguishedAt`:
  height-$n$ and distinguished height-$n$ endomorphism polynomials and mod-$I$ reduction.
- `ShimuraVarieties.FormalModuleHeight.coeff_one_comp_of_coeff_zero`,
  `ShimuraVarieties.FormalModuleHeight.IsHeightEndoPoly.map_mk_comp`,
  `ShimuraVarieties.FormalModuleHeight.IsHeightEndoPoly.comp`,
  `ShimuraVarieties.FormalModuleHeight.natDegree_comp_of_monic_height`,
  `ShimuraVarieties.FormalModuleHeight.monic_comp_of_monic_height`,
  `ShimuraVarieties.FormalModuleHeight.IsDistinguishedHeightPoly.comp`: linear chain rule at the
  origin, mod-$I$ monomial composition, and height additivity under polynomial composition.
- `ShimuraVarieties.FormalModuleHeight.IsHeightEndoSeries`,
  `ShimuraVarieties.FormalModuleHeight.isHeightEndoSeries_def`,
  `ShimuraVarieties.FormalModuleHeight.IsHeightEndoSeries.order_map_mk_eq`,
  `ShimuraVarieties.FormalModuleHeight.coe_lubinTatePoly`,
  `ShimuraVarieties.FormalModuleHeight.coe_comp_eq_subst`,
  `ShimuraVarieties.FormalModuleHeight.IsHeightEndoPoly.isHeightEndoSeries`,
  `ShimuraVarieties.FormalModuleHeight.IsHeightEndoSeries.subst`: formal power series height
  predicates, mod-$I$ order, coercion bridge, and height additivity under substitution.
- `ShimuraVarieties.FormalModuleHeight.iterEndoPoly`,
  `ShimuraVarieties.FormalModuleHeight.iterEndoPoly_zero`,
  `ShimuraVarieties.FormalModuleHeight.iterEndoPoly_succ`,
  `ShimuraVarieties.FormalModuleHeight.iterEndoPoly_one`,
  `ShimuraVarieties.FormalModuleHeight.iterEndoPoly_add`,
  `ShimuraVarieties.FormalModuleHeight.iterEndoPoly_comm`,
  `ShimuraVarieties.FormalModuleHeight.coeff_one_iterEndoPoly`,
  `ShimuraVarieties.FormalModuleHeight.IsHeightEndoPoly.iterEndoPoly`,
  `ShimuraVarieties.FormalModuleHeight.IsDistinguishedHeightPoly.iterEndoPoly`,
  `ShimuraVarieties.FormalModuleHeight.iterEndoPoly_lubinTatePoly_summary`: $m$-fold iterates
  $[\pi^m](X)$, tower identities, exact degree $q^{mn}$, linear coefficient $\pi^m$, and mod-$I$
  reduction $X^{q^{mn}}$.
- `ShimuraVarieties.FormalModuleHeight.isDistinguishedHeightPoly_int_prime_iter`,
  `ShimuraVarieties.FormalModuleHeight.isDistinguishedHeightPoly_int_two_iter_two`,
  `ShimuraVarieties.FormalModuleHeight.isDistinguishedHeightPoly_int_three_iter_two`,
  `ShimuraVarieties.FormalModuleHeight.isDistinguishedHeightPoly_zmod_four_iter_two`,
  `ShimuraVarieties.FormalModuleHeight.isDistinguishedHeightPoly_zmod_nine_iter_two`,
  `ShimuraVarieties.FormalModuleHeight.nilpotentQuadPoly`,
  `ShimuraVarieties.FormalModuleHeight.comp_nilpotentQuadPoly_self`,
  `ShimuraVarieties.FormalModuleHeight.natDegree_comp_nilpotentQuadPoly_ne_mul`,
  `ShimuraVarieties.FormalModuleHeight.not_isHeightEndoPoly_comp_nilpotentQuadPoly`: arithmetic
  witnesses over $\mathbb{Z}$ and $\mathbb{Z}/p^2\mathbb{Z}$ and sharpness over
  $\mathbb{Z}/4\mathbb{Z}$.

## Source correspondence

- J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. (2) 81
  (1965), 380-387; N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of
  Mathematics Studies 108, Princeton Univ. Press (1985), Ch. 1; M. Harris and R. Taylor, *The
  Geometry and Cohomology of Some Simple Shimura Varieties*, Annals of Mathematics Studies 151,
  Princeton Univ. Press (2001), Ch. II.
- Companion exposition labels: `\label{def:sv-fmh-lubin-tate}`,
  `\label{prop:sv-fmh-lubin-tate-basic}`, `\label{def:sv-fmh-height-poly}`,
  `\label{thm:sv-fmh-weierstrass-mod}`, `\label{thm:sv-fmh-height-comp}`,
  `\label{def:sv-fmh-height-series}`, `\label{thm:sv-fmh-series-subst}`,
  `\label{def:sv-fmh-iterate}`, `\label{thm:sv-fmh-iterate-height}`,
  `\label{prop:sv-fmh-witnesses}`, `\label{def:sv-fmh-nilpotent-quad}`,
  `\label{thm:sv-fmh-sharpness}`.
-/

@[expose] public section

namespace ShimuraVarieties.FormalModuleHeight

open Polynomial

/-! ### 1. Lubin-Tate endomorphism polynomials -/

section LubinTatePoly

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

/-- The Lubin-Tate polynomial $\pi X + u X^{q^n}$ over a commutative ring $R$, modeling
uniformizer multiplication on a formal module of height $n$ and residue base $q$. -/
noncomputable def lubinTatePoly (π u : R) (q n : ℕ) : Polynomial R :=
  C π * X + C u * X ^ (q ^ n)

/-- Definitional unfolding of `lubinTatePoly`. -/
@[simp] theorem lubinTatePoly_def (π u : R) (q n : ℕ) :
    lubinTatePoly π u q n = C π * X + C u * X ^ (q ^ n) := rfl

private lemma one_lt_pow_of_two_le {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : 1 < q ^ n :=
  Nat.one_lt_pow (by omega) (by omega)

private lemma pos_pow_of_one_le {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : 0 < q ^ n :=
  Nat.pow_pos (by omega)

/-- Explicit coefficient formula for `lubinTatePoly π u q n` when $q \ge 2$ and $n \ge 1$. -/
theorem coeff_lubinTatePoly (π u : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (k : ℕ) :
    (lubinTatePoly π u q n).coeff k = if k = 1 then π else if k = q ^ n then u else 0 := by
  have h1lt : 1 < q ^ n := one_lt_pow_of_two_le hq hn
  rw [lubinTatePoly_def, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
  by_cases hk1 : k = 1
  · subst hk1
    have hne : (1 : ℕ) ≠ q ^ n := ne_of_lt h1lt
    simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero]
  · by_cases hkq : k = q ^ n
    · subst hkq
      have h1q : ¬ ((1 : ℕ) = q ^ n) := ne_of_lt h1lt
      simp only [h1q, hk1, ↓reduceIte, mul_zero, mul_one, zero_add]
    · have h1k : ¬ ((1 : ℕ) = k) := fun h ↦ hk1 h.symm
      simp only [h1k, hk1, hkq, ↓reduceIte, mul_zero, add_zero]

/-- For $q \ge 1$, the constant term of `lubinTatePoly π u q n` vanishes. -/
theorem coeff_zero_lubinTatePoly (π u : R) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (lubinTatePoly π u q n).coeff 0 = 0 := by
  have hne : (0 : ℕ) ≠ q ^ n := ne_of_lt (pos_pow_of_one_le hq n)
  rw [lubinTatePoly_def, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
  simp only [Nat.one_ne_zero, hne, ↓reduceIte, mul_zero, add_zero]

/-- For $q \ge 2$ and $n \ge 1$, the linear coefficient of `lubinTatePoly π u q n` equals $\pi$. -/
theorem coeff_one_lubinTatePoly (π u : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (lubinTatePoly π u q n).coeff 1 = π := by
  rw [coeff_lubinTatePoly π u hq hn 1]
  simp only [↓reduceIte]

/-- For $q \ge 2$ and $n \ge 1$, the degree-$q^n$ coefficient of `lubinTatePoly π u q n` is $u$. -/
theorem coeff_pow_lubinTatePoly (π u : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (lubinTatePoly π u q n).coeff (q ^ n) = u := by
  have hne : q ^ n ≠ 1 := ne_of_gt (one_lt_pow_of_two_le hq hn)
  rw [coeff_lubinTatePoly π u hq hn (q ^ n)]
  simp only [hne, ↓reduceIte]

/-- Every coefficient of `lubinTatePoly π u q n` outside indices $1$ and $q^n$ vanishes. -/
theorem coeff_lubinTatePoly_eq_zero_of_ne (π u : R) (q n : ℕ) {k : ℕ}
    (hk1 : k ≠ 1) (hkq : k ≠ q ^ n) : (lubinTatePoly π u q n).coeff k = 0 := by
  have h1k : ¬ ((1 : ℕ) = k) := fun h ↦ hk1 h.symm
  rw [lubinTatePoly_def, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
  simp only [h1k, hkq, ↓reduceIte, mul_zero, add_zero]

/-- If $\pi \in I$, every coefficient of `lubinTatePoly π u q n` below degree $q^n$ lies in $I$. -/
theorem coeff_lubinTatePoly_mem_of_lt {I : Ideal R} {π : R} (hπ : π ∈ I) (u : R) (q n : ℕ)
    {k : ℕ} (hk : k < q ^ n) : (lubinTatePoly π u q n).coeff k ∈ I := by
  have hkq : k ≠ q ^ n := ne_of_lt hk
  by_cases hk1 : k = 1
  · subst hk1
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have hle1 : q ≤ 1 := by omega
      rcases eq_or_lt_of_le hle1 with rfl | hq0
      · simp at hk
      · have hq0' : q = 0 := by omega
        subst hq0'
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp at hk
        · simp [zero_pow hn0.ne'] at hk
    have hn1 : 1 ≤ n := by
      by_contra hlt
      have hn0 : n = 0 := by omega
      subst hn0
      simp at hk
    rw [coeff_one_lubinTatePoly π u hq2 hn1]
    exact hπ
  · rw [coeff_lubinTatePoly_eq_zero_of_ne π u q n hk1 hkq]
    exact I.zero_mem

/-- Pointwise evaluation of `lubinTatePoly π u q n` at $x \in R$. -/
theorem eval_lubinTatePoly (π u : R) (q n : ℕ) (x : R) :
    (lubinTatePoly π u q n).eval x = π * x + u * x ^ (q ^ n) := by
  simp [lubinTatePoly_def]

/-- Algebra evaluation of `lubinTatePoly π u q n` in any $R$-algebra $A$. -/
theorem aeval_lubinTatePoly (π u : R) (q n : ℕ) (a : A) :
    aeval a (lubinTatePoly π u q n) = algebraMap R A π * a + algebraMap R A u * a ^ (q ^ n) := by
  simp [lubinTatePoly_def]

/-- Formal derivative of `lubinTatePoly π u q n`. -/
theorem derivative_lubinTatePoly (π u : R) (q n : ℕ) :
    derivative (lubinTatePoly π u q n) = C π + C (u * (q ^ n : R)) * X ^ (q ^ n - 1) := by
  rw [lubinTatePoly_def, derivative_add, derivative_C_mul_X, derivative_mul, derivative_C,
    zero_mul, zero_add, derivative_X_pow, ← mul_assoc, ← C_mul]
  simp only [Nat.cast_pow]

/-- Formal derivative of `lubinTatePoly π u q n` at $0$ equals $\pi$ when $q \ge 2$, $n \ge 1$. -/
theorem eval_zero_derivative_lubinTatePoly (π u : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (derivative (lubinTatePoly π u q n)).eval 0 = π := by
  have h1lt : 1 < q ^ n := one_lt_pow_of_two_le hq hn
  have hsub : q ^ n - 1 ≠ 0 := by omega
  rw [derivative_lubinTatePoly π u q n]
  simp [zero_pow hsub]

/-- Ring homomorphisms commute with `lubinTatePoly`. -/
theorem map_lubinTatePoly (φ : R →+* S) (π u : R) (q n : ℕ) :
    (lubinTatePoly π u q n).map φ = lubinTatePoly (φ π) (φ u) q n := by
  simp [lubinTatePoly_def]

/-- Modulo an ideal $I$ containing $\pi$, `lubinTatePoly π u q n` reduces to
$\overline{u} X^{q^n}$. -/
theorem map_mk_lubinTatePoly {I : Ideal R} {π : R} (hπ : π ∈ I) (u : R) (q n : ℕ) :
    (lubinTatePoly π u q n).map (Ideal.Quotient.mk I) =
      C (Ideal.Quotient.mk I u) * X ^ (q ^ n) := by
  rw [map_lubinTatePoly, lubinTatePoly_def, Ideal.Quotient.eq_zero_iff_mem.mpr hπ]
  simp

/-- Degree upper bound $\deg(\pi X + u X^{q^n}) \le q^n$ for $q \ge 1$. -/
theorem natDegree_lubinTatePoly_le (π u : R) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (lubinTatePoly π u q n).natDegree ≤ q ^ n := by
  have h1le : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  rw [lubinTatePoly_def]
  refine natDegree_add_le_of_degree_le ?_ (natDegree_C_mul_X_pow_le u (q ^ n))
  exact (natDegree_C_mul_le π X).trans (natDegree_X_le.trans h1le)

/-- When $u \ne 0$, $q \ge 2$, and $n \ge 1$, `lubinTatePoly π u q n` has exact degree $q^n$. -/
theorem natDegree_lubinTatePoly_of_ne_zero (π : R) {u : R} (hu : u ≠ 0)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : (lubinTatePoly π u q n).natDegree = q ^ n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_lubinTatePoly_le π u (by omega) n) ?_
  rw [coeff_pow_lubinTatePoly π u hq hn]
  exact hu

/-- When $u \ne 0$, $q \ge 2$, and $n \ge 1$, `lubinTatePoly π u q n` has leading coefficient
$u$. -/
theorem leadingCoeff_lubinTatePoly_of_ne_zero (π : R) {u : R} (hu : u ≠ 0)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : (lubinTatePoly π u q n).leadingCoeff = u := by
  rw [leadingCoeff, natDegree_lubinTatePoly_of_ne_zero π hu hq hn]
  exact coeff_pow_lubinTatePoly π u hq hn

/-- Over a nontrivial ring, if $u$ is a unit, $q \ge 2$, and $n \ge 1$, `lubinTatePoly π u q n`
has exact degree $q^n$. -/
theorem natDegree_lubinTatePoly_of_isUnit [Nontrivial R] (π : R) {u : R} (hu : IsUnit u)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : (lubinTatePoly π u q n).natDegree = q ^ n :=
  natDegree_lubinTatePoly_of_ne_zero π hu.ne_zero hq hn

/-- Over a nontrivial ring, if $u$ is regular, $q \ge 2$, and $n \ge 1$, `lubinTatePoly π u q n`
has exact degree $q^n$. -/
theorem natDegree_lubinTatePoly_of_isRegular [Nontrivial R] (π : R) {u : R} (hu : IsRegular u)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : (lubinTatePoly π u q n).natDegree = q ^ n :=
  natDegree_lubinTatePoly_of_ne_zero π hu.ne_zero hq hn

/-- For $q \ge 2$ and $n \ge 1$, `lubinTatePoly π 1 q n` ($\pi X + X^{q^n}$) is monic. -/
theorem monic_lubinTatePoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (lubinTatePoly π 1 q n).Monic := by
  nontriviality R
  rw [Monic]
  exact leadingCoeff_lubinTatePoly_of_ne_zero π one_ne_zero hq hn

/-- Over a nontrivial ring, for $q \ge 2$ and $n \ge 1$, `lubinTatePoly π 1 q n` has degree
$q^n$. -/
theorem natDegree_lubinTatePoly_one [Nontrivial R] (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (lubinTatePoly π 1 q n).natDegree = q ^ n :=
  natDegree_lubinTatePoly_of_isUnit π isUnit_one hq hn

/-- When $\pi \in I$, $q \ge 2$, and $n \ge 1$, `lubinTatePoly π 1 q n` is Weierstrass
distinguished at $I$. -/
theorem isDistinguishedAt_lubinTatePoly_one {I : Ideal R} {π : R} (hπ : π ∈ I)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : (lubinTatePoly π 1 q n).IsDistinguishedAt I := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_of_subsingleton _⟩
    simp [natDegree_of_subsingleton] at hk
  · refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_lubinTatePoly π hq hn⟩
    rw [natDegree_lubinTatePoly_one π hq hn] at hk
    exact coeff_lubinTatePoly_mem_of_lt hπ 1 q n hk

end LubinTatePoly

/-! ### 2. Height-$n$ endomorphism polynomials and Weierstrass reduction modulo $I$ -/

section HeightEndoPoly

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A polynomial $f \in R[X]$ is a *height-$n$ formal endomorphism polynomial* modulo $I$ at base
$q$ if $f(0) = 0$, $f_k \in I$ for $1 \le k < q^n$, $\overline{f_{q^n}} \in (R / I)^\times$, and
$f_k \in I$ for $k > q^n$. -/
def IsHeightEndoPoly (I : Ideal R) (q n : ℕ) (f : Polynomial R) : Prop :=
  f.coeff 0 = 0 ∧ (∀ k, 1 ≤ k → k < q ^ n → f.coeff k ∈ I) ∧
    IsUnit (Ideal.Quotient.mk I (f.coeff (q ^ n))) ∧ ∀ k, q ^ n < k → f.coeff k ∈ I

/-- Definitional unfolding of `IsHeightEndoPoly`. -/
@[simp] theorem isHeightEndoPoly_def (I : Ideal R) (q n : ℕ) (f : Polynomial R) :
    IsHeightEndoPoly I q n f ↔
      f.coeff 0 = 0 ∧ (∀ k, 1 ≤ k → k < q ^ n → f.coeff k ∈ I) ∧
        IsUnit (Ideal.Quotient.mk I (f.coeff (q ^ n))) ∧ ∀ k, q ^ n < k → f.coeff k ∈ I := Iff.rfl

/-- Constant-term vanishing for a height-$n$ endomorphism polynomial. -/
theorem IsHeightEndoPoly.coeff_zero {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) : f.coeff 0 = 0 := hf.1

/-- Coefficients in degrees $1 \le k < q^n$ lie in $I$. -/
theorem IsHeightEndoPoly.coeff_mem_of_lt {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < q ^ n) : f.coeff k ∈ I :=
  hf.2.1 k hk1 hk

/-- Every coefficient strictly below degree $q^n$ (including $k = 0$) lies in $I$. -/
theorem IsHeightEndoPoly.coeff_mem_of_lt_pow {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) {k : ℕ} (hk : k < q ^ n) : f.coeff k ∈ I := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [hf.coeff_zero]
    exact I.zero_mem
  · exact hf.coeff_mem_of_lt hk0 hk

/-- For $q \ge 2$ and $n \ge 1$, the linear tangent coefficient $f'(0)$ lies in $I$. -/
theorem IsHeightEndoPoly.coeff_one_mem {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) (hq : 2 ≤ q) (hn : 1 ≤ n) : f.coeff 1 ∈ I :=
  hf.coeff_mem_of_lt le_rfl (one_lt_pow_of_two_le hq hn)

/-- The degree-$q^n$ coefficient maps to a unit in $R / I$. -/
theorem IsHeightEndoPoly.isUnit_mk_coeff_pow {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) : IsUnit (Ideal.Quotient.mk I (f.coeff (q ^ n))) := hf.2.2.1

/-- Coefficients strictly above degree $q^n$ lie in $I$. -/
theorem IsHeightEndoPoly.coeff_mem_of_gt {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) {k : ℕ} (hk : q ^ n < k) : f.coeff k ∈ I := hf.2.2.2 k hk

/-- Every coefficient at an index $k \ne q^n$ lies in $I$. -/
theorem IsHeightEndoPoly.coeff_mem_of_ne {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) {k : ℕ} (hk : k ≠ q ^ n) : f.coeff k ∈ I := by
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact hf.coeff_mem_of_lt_pow hlt
  · exact hf.coeff_mem_of_gt hgt

/-- When $I \ne \top$, the degree-$q^n$ coefficient does not lie in $I$. -/
theorem IsHeightEndoPoly.coeff_pow_notMem {I : Ideal R} (hI : I ≠ ⊤) {q n : ℕ}
    {f : Polynomial R} (hf : IsHeightEndoPoly I q n f) : f.coeff (q ^ n) ∉ I := by
  have hnt : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  intro hmem
  have h0 : Ideal.Quotient.mk I (f.coeff (q ^ n)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact not_isUnit_zero (h0 ▸ hf.isUnit_mk_coeff_pow)

/-- When $I \ne \top$, the degree of a height-$n$ endomorphism polynomial is at least $q^n$. -/
theorem IsHeightEndoPoly.le_natDegree {I : Ideal R} (hI : I ≠ ⊤) {q n : ℕ}
    {f : Polynomial R} (hf : IsHeightEndoPoly I q n f) : q ^ n ≤ f.natDegree := by
  refine le_natDegree_of_ne_zero fun h0 ↦ hf.coeff_pow_notMem hI ?_
  rw [h0]
  exact I.zero_mem

/-- **Weierstrass reduction modulo $I$.** Every height-$n$ endomorphism polynomial $f$ reduces
modulo $I$ to the pure monomial $\overline{f_{q^n}} X^{q^n}$. -/
theorem IsHeightEndoPoly.map_mk_eq {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) :
    f.map (Ideal.Quotient.mk I) = C (Ideal.Quotient.mk I (f.coeff (q ^ n))) * X ^ (q ^ n) := by
  ext k
  rw [coeff_map, coeff_C_mul, coeff_X_pow]
  by_cases hk : k = q ^ n
  · subst hk
    simp only [↓reduceIte, mul_one]
  · simp only [hk, ↓reduceIte, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hf.coeff_mem_of_ne hk

/-- Characterization of `IsHeightEndoPoly` via constant-term vanishing and pure monomial reduction
modulo $I$ with unit leading residue. -/
theorem isHeightEndoPoly_iff_map_mk_eq (I : Ideal R) (q n : ℕ) (f : Polynomial R) :
    IsHeightEndoPoly I q n f ↔
      f.coeff 0 = 0 ∧
        f.map (Ideal.Quotient.mk I) = C (Ideal.Quotient.mk I (f.coeff (q ^ n))) * X ^ (q ^ n) ∧
        IsUnit (Ideal.Quotient.mk I (f.coeff (q ^ n))) := by
  refine ⟨fun hf ↦ ⟨hf.coeff_zero, hf.map_mk_eq, hf.isUnit_mk_coeff_pow⟩, ?_⟩
  rintro ⟨h0, hmap, hu⟩
  have hmem : ∀ k, k ≠ q ^ n → f.coeff k ∈ I := by
    intro k hk
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hmap, coeff_C_mul, coeff_X_pow]
    simp only [hk, ↓reduceIte, mul_zero]
  exact ⟨h0, fun k _ hk ↦ hmem k (ne_of_lt hk), hu, fun k hk ↦ hmem k (ne_of_gt hk)⟩

/-- Base-change functoriality along a ring homomorphism $\varphi : R \to S$ with
$\varphi(I) \subseteq J$. -/
theorem IsHeightEndoPoly.map {I : Ideal R} {J : Ideal S} {φ : R →+* S} (hIJ : I.map φ ≤ J)
    {q n : ℕ} {f : Polynomial R} (hf : IsHeightEndoPoly I q n f) :
    IsHeightEndoPoly J q n (f.map φ) := by
  have hmem : ∀ x ∈ I, φ x ∈ J := fun x hx ↦ hIJ (Ideal.mem_map_of_mem φ hx)
  let ψ : R ⧸ I →+* S ⧸ J :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp φ) fun x hx ↦ by
      simp [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hmem x hx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_map, hf.coeff_zero, map_zero]
  · intro k hk1 hk
    rw [coeff_map]
    exact hmem _ (hf.coeff_mem_of_lt hk1 hk)
  · rw [coeff_map]
    have hψ : ψ (Ideal.Quotient.mk I (f.coeff (q ^ n))) =
        Ideal.Quotient.mk J (φ (f.coeff (q ^ n))) := rfl
    rw [← hψ]
    exact hf.isUnit_mk_coeff_pow.map ψ
  · intro k hk
    rw [coeff_map]
    exact hmem _ (hf.coeff_mem_of_gt hk)

/-- **Uniqueness of formal height.** Over a proper ideal $I \ne \top$ with base $q \ge 2$, a
polynomial $f$ has at most one formal height $n$. -/
theorem IsHeightEndoPoly.height_unique {I : Ideal R} (hI : I ≠ ⊤) {q : ℕ} (hq : 2 ≤ q)
    {n₁ n₂ : ℕ} {f : Polynomial R} (hf₁ : IsHeightEndoPoly I q n₁ f)
    (hf₂ : IsHeightEndoPoly I q n₂ f) : n₁ = n₂ := by
  by_contra hne
  have hpow_ne : q ^ n₁ ≠ q ^ n₂ := fun heq ↦ hne (Nat.pow_right_injective hq heq)
  exact hf₂.coeff_pow_notMem hI (hf₁.coeff_mem_of_ne hpow_ne.symm)

/-- A *distinguished height-$n$ endomorphism polynomial* at $I$ is a monic polynomial of exact
degree $q^n$ satisfying `IsHeightEndoPoly I q n f`. -/
def IsDistinguishedHeightPoly (I : Ideal R) (q n : ℕ) (f : Polynomial R) : Prop :=
  f.Monic ∧ f.natDegree = q ^ n ∧ IsHeightEndoPoly I q n f

/-- Definitional unfolding of `IsDistinguishedHeightPoly`. -/
@[simp] theorem isDistinguishedHeightPoly_def (I : Ideal R) (q n : ℕ) (f : Polynomial R) :
    IsDistinguishedHeightPoly I q n f ↔
      f.Monic ∧ f.natDegree = q ^ n ∧ IsHeightEndoPoly I q n f := Iff.rfl

/-- Monicity projection from `IsDistinguishedHeightPoly`. -/
theorem IsDistinguishedHeightPoly.monic {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsDistinguishedHeightPoly I q n f) : f.Monic := hf.1

/-- Exact degree $q^n$ from `IsDistinguishedHeightPoly`. -/
theorem IsDistinguishedHeightPoly.natDegree_eq {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsDistinguishedHeightPoly I q n f) : f.natDegree = q ^ n := hf.2.1

/-- Underlying `IsHeightEndoPoly` from `IsDistinguishedHeightPoly`. -/
theorem IsDistinguishedHeightPoly.isHeightEndoPoly {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsDistinguishedHeightPoly I q n f) : IsHeightEndoPoly I q n f := hf.2.2

/-- Every `IsDistinguishedHeightPoly` is Weierstrass distinguished at $I$. -/
theorem IsDistinguishedHeightPoly.isDistinguishedAt {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsDistinguishedHeightPoly I q n f) : f.IsDistinguishedAt I := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, hf.monic⟩
  rw [hf.natDegree_eq] at hk
  exact hf.isHeightEndoPoly.coeff_mem_of_lt_pow hk

/-- Equivalence between `IsDistinguishedHeightPoly` and `Polynomial.IsDistinguishedAt` of exact
degree $q^n$ with vanishing constant term. -/
theorem isDistinguishedHeightPoly_iff_isDistinguishedAt (I : Ideal R) (q n : ℕ)
    (f : Polynomial R) :
    IsDistinguishedHeightPoly I q n f ↔
      f.coeff 0 = 0 ∧ f.natDegree = q ^ n ∧ f.IsDistinguishedAt I := by
  refine ⟨fun hf ↦ ⟨hf.isHeightEndoPoly.coeff_zero, hf.natDegree_eq, hf.isDistinguishedAt⟩, ?_⟩
  rintro ⟨h0, hdeg, hdist⟩
  refine ⟨hdist.monic, hdeg, h0, ?_, ?_, ?_⟩
  · intro k _ hk
    rw [← hdeg] at hk
    exact hdist.mem hk
  · have hlead : f.coeff (q ^ n) = 1 := by
      rw [← hdeg, ← leadingCoeff, hdist.monic.leadingCoeff]
    rw [hlead, map_one]
    exact isUnit_one
  · intro k hk
    rw [← hdeg] at hk
    rw [coeff_eq_zero_of_natDegree_lt hk]
    exact I.zero_mem

/-- Every distinguished height-$n$ polynomial reduces modulo $I$ to $X^{q^n}$. -/
theorem IsDistinguishedHeightPoly.map_mk_eq_X_pow {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsDistinguishedHeightPoly I q n f) :
    f.map (Ideal.Quotient.mk I) = X ^ (q ^ n) := by
  rw [hf.isDistinguishedAt.map_eq_X_pow, hf.natDegree_eq]

/-- Identity producer: $X$ is a height-$0$ endomorphism polynomial for every $I$ and $q$. -/
theorem isHeightEndoPoly_X (I : Ideal R) (q : ℕ) : IsHeightEndoPoly I q 0 (X : Polynomial R) := by
  refine ⟨coeff_X_zero, ?_, ?_, ?_⟩
  · intro k hk1 hk
    rw [pow_zero] at hk
    omega
  · rw [pow_zero, coeff_X_one, map_one]
    exact isUnit_one
  · intro k hk
    rw [pow_zero] at hk
    have hk1 : ¬ ((1 : ℕ) = k) := by omega
    rw [coeff_X]
    simp only [hk1, ↓reduceIte, I.zero_mem]

/-- Over a nontrivial ring, $X$ is a distinguished height-$0$ polynomial for every $I$ and $q$. -/
theorem isDistinguishedHeightPoly_X [Nontrivial R] (I : Ideal R) (q : ℕ) :
    IsDistinguishedHeightPoly I q 0 (X : Polynomial R) :=
  ⟨monic_X, by rw [natDegree_X, pow_zero], isHeightEndoPoly_X I q⟩

/-- Linear unit-scaling producer: $u X$ with $\overline{u} \in (R / I)^\times$ has height $0$. -/
theorem isHeightEndoPoly_C_mul_X (I : Ideal R) (q : ℕ) {u : R}
    (hu : IsUnit (Ideal.Quotient.mk I u)) : IsHeightEndoPoly I q 0 (C u * X) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro k hk1 hk
    rw [pow_zero] at hk
    omega
  · rw [pow_zero, coeff_C_mul, coeff_X_one, mul_one]
    exact hu
  · intro k hk
    rw [pow_zero] at hk
    have hk1 : ¬ ((1 : ℕ) = k) := by omega
    rw [coeff_C_mul, coeff_X]
    simp only [hk1, ↓reduceIte, mul_zero, I.zero_mem]

/-- General Lubin-Tate producer for `IsHeightEndoPoly` when $\pi \in I$, $\overline{u}$ is a unit
in $R / I$, $q \ge 2$, and $n \ge 1$. -/
theorem isHeightEndoPoly_lubinTatePoly {I : Ideal R} {π u : R} (hπ : π ∈ I)
    (hu : IsUnit (Ideal.Quotient.mk I u)) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    IsHeightEndoPoly I q n (lubinTatePoly π u q n) := by
  refine ⟨coeff_zero_lubinTatePoly π u (by omega) n, ?_, ?_, ?_⟩
  · intro k _ hk
    exact coeff_lubinTatePoly_mem_of_lt hπ u q n hk
  · rw [coeff_pow_lubinTatePoly π u hq hn]
    exact hu
  · intro k hk
    have h1lt : 1 < q ^ n := one_lt_pow_of_two_le hq hn
    rw [coeff_lubinTatePoly_eq_zero_of_ne π u q n (by omega) (by omega)]
    exact I.zero_mem

/-- Specialization of `isHeightEndoPoly_lubinTatePoly` when $u$ is a unit in $R$. -/
theorem isHeightEndoPoly_lubinTatePoly_of_isUnit {I : Ideal R} {π u : R} (hπ : π ∈ I)
    (hu : IsUnit u) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    IsHeightEndoPoly I q n (lubinTatePoly π u q n) :=
  isHeightEndoPoly_lubinTatePoly hπ (hu.map (Ideal.Quotient.mk I)) hq hn

/-- Over a nontrivial ring, when $\pi \in I$, $q \ge 2$, and $n \ge 1$, `lubinTatePoly π 1 q n`
satisfies `IsDistinguishedHeightPoly I q n`. -/
theorem isDistinguishedHeightPoly_lubinTatePoly_one [Nontrivial R] {I : Ideal R} {π : R}
    (hπ : π ∈ I) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    IsDistinguishedHeightPoly I q n (lubinTatePoly π 1 q n) :=
  ⟨monic_lubinTatePoly π hq hn, natDegree_lubinTatePoly_one π hq hn,
    isHeightEndoPoly_lubinTatePoly_of_isUnit hπ isUnit_one hq hn⟩

end HeightEndoPoly

/-! ### 3. Height additivity under polynomial composition -/

section Composition

variable {R : Type*} [CommRing R]

private lemma eval_zero_eq_coeff_zero (p : Polynomial R) : p.eval 0 = p.coeff 0 :=
  (coeff_zero_eq_eval_zero p).symm

private lemma eval_zero_derivative_eq_coeff_one (p : Polynomial R) :
    (derivative p).eval 0 = p.coeff 1 := by
  rw [eval_zero_eq_coeff_zero, coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]

private lemma coeff_zero_comp_of_coeff_zero {f g : Polynomial R} (hf : f.coeff 0 = 0) :
    (g.comp f).coeff 0 = g.coeff 0 := by
  rw [← eval_zero_eq_coeff_zero, eval_comp, eval_zero_eq_coeff_zero, hf, eval_zero_eq_coeff_zero]

/-- **Tangent-space linear chain rule at the origin.** If $f(0) = 0$, the linear coefficient of
$g \circ f$ is $(g \circ f)'(0) = g'(0) f'(0)$. -/
theorem coeff_one_comp_of_coeff_zero {f g : Polynomial R} (hf : f.coeff 0 = 0) :
    (g.comp f).coeff 1 = g.coeff 1 * f.coeff 1 := by
  have hf0 : f.eval 0 = 0 := by
    rw [eval_zero_eq_coeff_zero, hf]
  rw [← eval_zero_derivative_eq_coeff_one (g.comp f), derivative_comp, eval_mul, eval_comp, hf0,
    eval_zero_derivative_eq_coeff_one f, eval_zero_derivative_eq_coeff_one g, mul_comm]

private lemma comp_C_mul_X_pow {S : Type*} [CommRing S] (ug uf : S) (a b : ℕ) :
    (C ug * X ^ a).comp (C uf * X ^ b) = C (ug * uf ^ a) * X ^ (b * a) := by
  rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul]

/-- **Weierstrass reduction of a composition.** If $f$ has height $n_1$ and $g$ has height $n_2$
modulo $I$, then $g \circ f$ reduces modulo $I$ to
$\overline{g_{q^{n_2}}} \cdot \overline{f_{q^{n_1}}}^{\,q^{n_2}} X^{q^{n_1 + n_2}}$. -/
theorem IsHeightEndoPoly.map_mk_comp {I : Ideal R} {q n₁ n₂ : ℕ} {f g : Polynomial R}
    (hf : IsHeightEndoPoly I q n₁ f) (hg : IsHeightEndoPoly I q n₂ g) :
    (g.comp f).map (Ideal.Quotient.mk I) =
      C (Ideal.Quotient.mk I (g.coeff (q ^ n₂)) *
          (Ideal.Quotient.mk I (f.coeff (q ^ n₁))) ^ (q ^ n₂)) * X ^ (q ^ (n₁ + n₂)) := by
  rw [Polynomial.map_comp, hg.map_mk_eq, hf.map_mk_eq, comp_C_mul_X_pow, ← pow_add]

/-- Formula for the degree-$q^{n_1 + n_2}$ residue coefficient of $g \circ f$ modulo $I$. -/
theorem IsHeightEndoPoly.mk_coeff_pow_comp {I : Ideal R} {q n₁ n₂ : ℕ} {f g : Polynomial R}
    (hf : IsHeightEndoPoly I q n₁ f) (hg : IsHeightEndoPoly I q n₂ g) :
    Ideal.Quotient.mk I ((g.comp f).coeff (q ^ (n₁ + n₂))) =
      Ideal.Quotient.mk I (g.coeff (q ^ n₂)) *
        (Ideal.Quotient.mk I (f.coeff (q ^ n₁))) ^ (q ^ n₂) := by
  have h := congrArg (fun p ↦ p.coeff (q ^ (n₁ + n₂))) (hf.map_mk_comp hg)
  simpa only [coeff_map, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] using h

/-- **Height additivity under polynomial composition.** If $f$ has height $n_1$ and $g$ has height
$n_2$ with respect to $(I, q)$, then $g \circ f$ has height $n_1 + n_2$. -/
theorem IsHeightEndoPoly.comp {I : Ideal R} {q n₁ n₂ : ℕ} {f g : Polynomial R}
    (hf : IsHeightEndoPoly I q n₁ f) (hg : IsHeightEndoPoly I q n₂ g) :
    IsHeightEndoPoly I q (n₁ + n₂) (g.comp f) := by
  have h0 : (g.comp f).coeff 0 = 0 := by
    rw [coeff_zero_comp_of_coeff_zero hf.coeff_zero, hg.coeff_zero]
  have hmap := hf.map_mk_comp hg
  have hmk := hf.mk_coeff_pow_comp hg
  have hunit : IsUnit (Ideal.Quotient.mk I ((g.comp f).coeff (q ^ (n₁ + n₂)))) := by
    rw [hmk]
    exact hg.isUnit_mk_coeff_pow.mul (hf.isUnit_mk_coeff_pow.pow (q ^ n₂))
  rw [isHeightEndoPoly_iff_map_mk_eq, hmk]
  exact ⟨h0, hmap, hmk ▸ hunit⟩

/-- Over a nontrivial ring, composing two monic polynomials multiplies their `natDegree`s. -/
theorem natDegree_comp_of_monic [Nontrivial R] {f g : Polynomial R} (hf : f.Monic) (hg : g.Monic) :
    (g.comp f).natDegree = g.natDegree * f.natDegree := by
  refine natDegree_comp_eq_of_mul_ne_zero ?_
  rw [hg.leadingCoeff, hf.leadingCoeff, one_pow, mul_one]
  exact one_ne_zero

/-- Composing two monic polynomials produces a monic polynomial when $\deg g = 0$ or
$\deg f \ne 0$. -/
theorem monic_comp_of_monic {f g : Polynomial R} (hf : f.Monic) (hg : g.Monic)
    (hdeg : g.natDegree = 0 ∨ f.natDegree ≠ 0) : (g.comp f).Monic := by
  nontriviality R
  rcases hdeg with hg0 | hf0
  · rw [eq_one_of_monic_natDegree_zero hg hg0, one_comp]
    exact monic_one
  · rw [Monic, leadingCoeff, natDegree_comp_of_monic hf hg, coeff_comp_degree_mul_degree hf0,
      hg.leadingCoeff, hf.leadingCoeff, one_pow, mul_one]

/-- Exact degree $q^{n_1 + n_2}$ for the composition of monic polynomials of degrees $q^{n_1}$ and
$q^{n_2}$ over a nontrivial ring. -/
theorem natDegree_comp_of_monic_height [Nontrivial R] {q n₁ n₂ : ℕ} {f g : Polynomial R}
    (hf : f.Monic) (hfd : f.natDegree = q ^ n₁) (hg : g.Monic) (hgd : g.natDegree = q ^ n₂) :
    (g.comp f).natDegree = q ^ (n₁ + n₂) := by
  rw [natDegree_comp_of_monic hf hg, hgd, hfd, mul_comm, ← pow_add]

/-- Monicity of the composition of a monic polynomial `g` with a monic polynomial `f` of degree
$q^{n_1}$ for $q \ge 1$. -/
theorem monic_comp_of_monic_height {q : ℕ} (hq : 1 ≤ q) {n₁ : ℕ} {f g : Polynomial R}
    (hf : f.Monic) (hfd : f.natDegree = q ^ n₁) (hg : g.Monic) :
    (g.comp f).Monic := by
  nontriviality R
  refine monic_comp_of_monic hf hg (Or.inr ?_)
  rw [hfd]
  exact (pos_pow_of_one_le hq n₁).ne'

/-- **Height additivity for distinguished height polynomials.** For $q \ge 1$, composing
distinguished polynomials of heights $n_1$ and $n_2$ gives height $n_1 + n_2$. -/
theorem IsDistinguishedHeightPoly.comp {I : Ideal R} {q : ℕ} (hq : 1 ≤ q) {n₁ n₂ : ℕ}
    {f g : Polynomial R} (hf : IsDistinguishedHeightPoly I q n₁ f)
    (hg : IsDistinguishedHeightPoly I q n₂ g) :
    IsDistinguishedHeightPoly I q (n₁ + n₂) (g.comp f) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exfalso
    have hdeg0 : f.natDegree = 0 := natDegree_of_subsingleton
    have hpos : 0 < q ^ n₁ := pos_pow_of_one_le hq n₁
    have h1 := hf.natDegree_eq
    omega
  · exact ⟨monic_comp_of_monic_height hq hf.monic hf.natDegree_eq hg.monic,
      natDegree_comp_of_monic_height hf.monic hf.natDegree_eq hg.monic hg.natDegree_eq,
      hf.isHeightEndoPoly.comp hg.isHeightEndoPoly⟩

end Composition

/-! ### 4. Formal power series height predicates and substitution bridge -/

section PowerSeriesBridge

variable {R : Type*} [CommRing R]

/-- A formal power series $\varphi \in R\llbracket X \rrbracket$ has *formal height $n$* modulo
$I$ at base $q$ if $\varphi(0) = 0$, $\varphi_k \in I$ for $1 \le k < q^n$, and
$\overline{\varphi_{q^n}} \in (R / I)^\times$. -/
def IsHeightEndoSeries (I : Ideal R) (q n : ℕ) (φ : PowerSeries R) : Prop :=
  PowerSeries.constantCoeff φ = 0 ∧ (∀ k, 1 ≤ k → k < q ^ n → PowerSeries.coeff k φ ∈ I) ∧
    IsUnit (Ideal.Quotient.mk I (PowerSeries.coeff (q ^ n) φ))

/-- Definitional unfolding of `IsHeightEndoSeries`. -/
@[simp] theorem isHeightEndoSeries_def (I : Ideal R) (q n : ℕ) (φ : PowerSeries R) :
    IsHeightEndoSeries I q n φ ↔
      PowerSeries.constantCoeff φ = 0 ∧ (∀ k, 1 ≤ k → k < q ^ n → PowerSeries.coeff k φ ∈ I) ∧
        IsUnit (Ideal.Quotient.mk I (PowerSeries.coeff (q ^ n) φ)) := Iff.rfl

/-- Vanishing constant coefficient of a height-$n$ formal power series. -/
theorem IsHeightEndoSeries.constantCoeff_eq_zero {I : Ideal R} {q n : ℕ} {φ : PowerSeries R}
    (hφ : IsHeightEndoSeries I q n φ) : PowerSeries.constantCoeff φ = 0 := hφ.1

/-- Substitutability (`PowerSeries.HasSubst`) of any height-$n$ formal power series. -/
theorem IsHeightEndoSeries.hasSubst {I : Ideal R} {q n : ℕ} {φ : PowerSeries R}
    (hφ : IsHeightEndoSeries I q n φ) : PowerSeries.HasSubst φ :=
  PowerSeries.HasSubst.of_constantCoeff_zero' hφ.constantCoeff_eq_zero

/-- Every coefficient strictly below $q^n$ of a height-$n$ formal power series lies in $I$. -/
theorem IsHeightEndoSeries.coeff_mem_of_lt_pow {I : Ideal R} {q n : ℕ} {φ : PowerSeries R}
    (hφ : IsHeightEndoSeries I q n φ) {k : ℕ} (hk : k < q ^ n) :
    PowerSeries.coeff k φ ∈ I := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, hφ.constantCoeff_eq_zero]
    exact I.zero_mem
  · exact hφ.2.1 k hk0 hk

/-- Unit mod-$I$ residue of the degree-$q^n$ coefficient of a height-$n$ formal power series. -/
theorem IsHeightEndoSeries.isUnit_mk_coeff_pow {I : Ideal R} {q n : ℕ} {φ : PowerSeries R}
    (hφ : IsHeightEndoSeries I q n φ) :
    IsUnit (Ideal.Quotient.mk I (PowerSeries.coeff (q ^ n) φ)) := hφ.2.2

/-- **Weierstrass formal order modulo $I$.** When $I \ne \top$, the reduction modulo $I$ of a
height-$n$ formal power series has exact order $q^n$ in $(R / I)\llbracket X \rrbracket$. -/
theorem IsHeightEndoSeries.order_map_mk_eq {I : Ideal R} (hI : I ≠ ⊤) {q n : ℕ}
    {φ : PowerSeries R} (hφ : IsHeightEndoSeries I q n φ) :
    (φ.map (Ideal.Quotient.mk I)).order = (q ^ n : ℕ) := by
  have hnt : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.coeff_map]
    exact hφ.isUnit_mk_coeff_pow.ne_zero
  · intro k hk
    rw [PowerSeries.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    exact hφ.coeff_mem_of_lt_pow hk

/-- Coercion of `lubinTatePoly π u q n` into `PowerSeries R`. -/
theorem coe_lubinTatePoly (π u : R) (q n : ℕ) :
    ((lubinTatePoly π u q n : Polynomial R) : PowerSeries R) =
      PowerSeries.C π * PowerSeries.X + PowerSeries.C u * PowerSeries.X ^ (q ^ n) := by
  rw [lubinTatePoly_def, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X]

/-- Any polynomial with vanishing constant term defines a substitutable formal power series. -/
theorem hasSubst_coe_of_coeff_zero {f : Polynomial R} (hf : f.coeff 0 = 0) :
    PowerSeries.HasSubst (f : PowerSeries R) := by
  refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
  rw [Polynomial.constantCoeff_coe, hf]

/-- **Compatibility of `Polynomial.comp` and `PowerSeries.subst`.** For $f \in R[X]$ with
$f(0) = 0$, coercing $g \circ f$ agrees with substituting $(f : R\llbracket X \rrbracket)$ into
$(g : R\llbracket X \rrbracket)$. -/
theorem coe_comp_eq_subst {f g : Polynomial R} (hf : f.coeff 0 = 0) :
    ((g.comp f : Polynomial R) : PowerSeries R) =
      (g : PowerSeries R).subst (f : PowerSeries R) := by
  have hsub := hasSubst_coe_of_coeff_zero hf
  induction g using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_comp, Polynomial.coe_add, Polynomial.coe_add, PowerSeries.subst_add hsub, ih₁, ih₂]
  | monomial k a =>
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.subst_mul hsub, PowerSeries.subst_C, PowerSeries.subst_pow hsub,
      PowerSeries.subst_X hsub]
    rfl

/-- Every height-$n$ endomorphism polynomial coerces to a height-$n$ formal power series. -/
theorem IsHeightEndoPoly.isHeightEndoSeries {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) : IsHeightEndoSeries I q n (f : PowerSeries R) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.constantCoeff_coe, hf.coeff_zero]
  · intro k hk1 hk
    rw [Polynomial.coeff_coe]
    exact hf.coeff_mem_of_lt hk1 hk
  · rw [Polynomial.coeff_coe]
    exact hf.isUnit_mk_coeff_pow

/-- Coordinate power series producer: $X \in R\llbracket X \rrbracket$ has height $0$. -/
theorem isHeightEndoSeries_X (I : Ideal R) (q : ℕ) :
    IsHeightEndoSeries I q 0 (PowerSeries.X : PowerSeries R) := by
  rw [← Polynomial.coe_X]
  exact (isHeightEndoPoly_X I q).isHeightEndoSeries

/-- Lubin-Tate formal power series producer for `IsHeightEndoSeries`. -/
theorem isHeightEndoSeries_coe_lubinTatePoly {I : Ideal R} {π u : R} (hπ : π ∈ I)
    (hu : IsUnit (Ideal.Quotient.mk I u)) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    IsHeightEndoSeries I q n ((lubinTatePoly π u q n : Polynomial R) : PowerSeries R) :=
  (isHeightEndoPoly_lubinTatePoly hπ hu hq hn).isHeightEndoSeries

private lemma coeff_pow_eq_zero_of_lt_mul {S : Type*} [CommRing S] {φ : PowerSeries S} {d : ℕ}
    (hφ : ∀ k < d, PowerSeries.coeff k φ = 0) (m : ℕ) :
    ∀ k < m * d, PowerSeries.coeff k (φ ^ m) = 0 := by
  induction m with
  | zero =>
    intro k hk
    simp at hk
  | succ m ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [Nat.succ_mul] at hk
    by_cases hp1 : p.1 < m * d
    · rw [ih p.1 hp1, zero_mul]
    · rw [hφ p.2 (by omega), mul_zero]

private lemma coeff_mul_pow_of_forall_lt_eq_zero {S : Type*} [CommRing S] {φ : PowerSeries S}
    {d : ℕ} (hφ : ∀ k < d, PowerSeries.coeff k φ = 0) (m : ℕ) :
    PowerSeries.coeff (m * d) (φ ^ m) = (PowerSeries.coeff d φ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Nat.succ_mul]
    rw [Finset.sum_eq_single (m * d, d)]
    · rw [ih]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : p.1 < m * d
      · rw [coeff_pow_eq_zero_of_lt_mul hφ m p.1 hp1, zero_mul]
      · by_cases hp2 : p.2 < d
        · rw [hφ p.2 hp2, mul_zero]
        · exfalso
          apply hne
          ext
          · omega
          · omega
    · intro hnotMem
      simp at hnotMem

/-- **Height additivity under formal power series substitution.** For $q \ge 1$, if
$\varphi \in R\llbracket X \rrbracket$ has height $n_1$ and $\psi$ has height $n_2$ modulo $I$,
then $\psi(\varphi)$ has height $n_1 + n_2$. -/
theorem IsHeightEndoSeries.subst {I : Ideal R} {q : ℕ} (hq : 1 ≤ q) {n₁ n₂ : ℕ}
    {φ ψ : PowerSeries R} (hφ : IsHeightEndoSeries I q n₁ φ)
    (hψ : IsHeightEndoSeries I q n₂ ψ) : IsHeightEndoSeries I q (n₁ + n₂) (ψ.subst φ) := by
  let φ' : PowerSeries (R ⧸ I) := PowerSeries.map (Ideal.Quotient.mk I) φ
  let ψ' : PowerSeries (R ⧸ I) := PowerSeries.map (Ideal.Quotient.mk I) ψ
  have hφ'0 : PowerSeries.constantCoeff φ' = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hφ.constantCoeff_eq_zero, map_zero]
  have hφ'lt : ∀ k < q ^ n₁, PowerSeries.coeff k φ' = 0 := by
    intro k hk
    rw [PowerSeries.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    exact hφ.coeff_mem_of_lt_pow hk
  have hψ'lt : ∀ k < q ^ n₂, PowerSeries.coeff k ψ' = 0 := by
    intro k hk
    rw [PowerSeries.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    exact hψ.coeff_mem_of_lt_pow hk
  have hmap_subst : PowerSeries.map (Ideal.Quotient.mk I) (ψ.subst φ) = ψ'.subst φ' :=
    PowerSeries.map_subst hφ.hasSubst ψ
  refine ⟨?_, ?_, ?_⟩
  · exact PowerSeries.constantCoeff_subst_eq_zero hφ.constantCoeff_eq_zero ψ
      hψ.constantCoeff_eq_zero
  · intro k _ hk
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map, hmap_subst,
      PowerSeries.coeff_subst_eq_sum_range ψ' hφ'0 k]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_eq_mul]
    by_cases hj : j < q ^ n₂
    · rw [hψ'lt j hj, zero_mul]
    · have hklt : k < j * q ^ n₁ := by
        have hle : q ^ n₂ * q ^ n₁ ≤ j * q ^ n₁ := Nat.mul_le_mul_right (q ^ n₁) (by omega)
        have hpow : q ^ (n₁ + n₂) = q ^ n₂ * q ^ n₁ := by rw [pow_add, mul_comm]
        omega
      rw [coeff_pow_eq_zero_of_lt_mul hφ'lt j k hklt, mul_zero]
  · have hcoeff : PowerSeries.coeff (q ^ (n₁ + n₂)) (ψ'.subst φ') =
        PowerSeries.coeff (q ^ n₂) ψ' * (PowerSeries.coeff (q ^ n₁) φ') ^ (q ^ n₂) := by
      rw [PowerSeries.coeff_subst_eq_sum_range ψ' hφ'0 (q ^ (n₁ + n₂)),
        Finset.sum_eq_single (q ^ n₂)]
      · rw [smul_eq_mul]
        have hmul : q ^ (n₁ + n₂) = q ^ n₂ * q ^ n₁ := by rw [pow_add, mul_comm]
        rw [hmul, coeff_mul_pow_of_forall_lt_eq_zero hφ'lt (q ^ n₂)]
      · intro j _ hjne
        rw [smul_eq_mul]
        rcases lt_or_gt_of_ne hjne with hjlt | hjgt
        · rw [hψ'lt j hjlt, zero_mul]
        · have hpos : 0 < q ^ n₁ := pos_pow_of_one_le hq n₁
          have hklt : q ^ (n₁ + n₂) < j * q ^ n₁ := by
            have hpow : q ^ (n₁ + n₂) = q ^ n₂ * q ^ n₁ := by rw [pow_add, mul_comm]
            rw [hpow]
            exact Nat.mul_lt_mul_of_pos_right hjgt hpos
          rw [coeff_pow_eq_zero_of_lt_mul hφ'lt j (q ^ (n₁ + n₂)) hklt, mul_zero]
      · intro hnotMem
        exfalso
        apply hnotMem
        rw [Finset.mem_range]
        have hle : q ^ n₂ ≤ q ^ n₁ * q ^ n₂ :=
          Nat.le_mul_of_pos_left (q ^ n₂) (pos_pow_of_one_le hq n₁)
        rw [pow_add]
        omega
    rw [← PowerSeries.coeff_map, hmap_subst, hcoeff, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact hψ.isUnit_mk_coeff_pow.mul (hφ.isUnit_mk_coeff_pow.pow (q ^ n₂))

end PowerSeriesBridge

/-! ### 5. $m$-fold uniformizer multiplication iterates $[\pi^m](X)$ -/

section IterEndoPoly

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The $m$-fold compositional iterate of $f \in R[X]$, modeling $[\pi^m](X) = f^{\circ m}(X)$. -/
noncomputable def iterEndoPoly (f : Polynomial R) : ℕ → Polynomial R
  | 0 => X
  | m + 1 => f.comp (iterEndoPoly f m)

/-- The $0$-fold iterate of $f$ is the identity polynomial $X$. -/
@[simp] theorem iterEndoPoly_zero (f : Polynomial R) : iterEndoPoly f 0 = X := rfl

/-- Successor recursion for `iterEndoPoly`: $(m + 1)$ steps compose $f$ with the $m$-th iterate. -/
@[simp] theorem iterEndoPoly_succ (f : Polynomial R) (m : ℕ) :
    iterEndoPoly f (m + 1) = f.comp (iterEndoPoly f m) := rfl

/-- The $1$-fold iterate of $f$ equals $f$. -/
theorem iterEndoPoly_one (f : Polynomial R) : iterEndoPoly f 1 = f := by
  change f.comp X = f
  exact comp_X

/-- Ring homomorphisms commute with `iterEndoPoly`. -/
theorem map_iterEndoPoly (φ : R →+* S) (f : Polynomial R) (m : ℕ) :
    (iterEndoPoly f m).map φ = iterEndoPoly (f.map φ) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterEndoPoly_succ, iterEndoPoly_succ, Polynomial.map_comp, ih]

/-- Pointwise evaluation of `iterEndoPoly f m` agrees with `(fun y ↦ f.eval y)^[m]`. -/
theorem eval_iterEndoPoly (f : Polynomial R) (m : ℕ) (x : R) :
    (iterEndoPoly f m).eval x = (fun y ↦ f.eval y)^[m] x := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterEndoPoly_succ, eval_comp, ih, Function.iterate_succ_apply']

/-- **Tower composition law.** `iterEndoPoly f (m₁ + m₂)` splits as the composition of iterates. -/
theorem iterEndoPoly_add (f : Polynomial R) (m₁ m₂ : ℕ) :
    iterEndoPoly f (m₁ + m₂) = (iterEndoPoly f m₁).comp (iterEndoPoly f m₂) := by
  induction m₁ with
  | zero => rw [zero_add, iterEndoPoly_zero, X_comp]
  | succ m₁ ih => rw [Nat.succ_add, iterEndoPoly_succ, iterEndoPoly_succ, ih, comp_assoc]

/-- Any two iterates of the same polynomial commute under composition. -/
theorem iterEndoPoly_comm (f : Polynomial R) (m₁ m₂ : ℕ) :
    (iterEndoPoly f m₁).comp (iterEndoPoly f m₂) =
      (iterEndoPoly f m₂).comp (iterEndoPoly f m₁) := by
  rw [← iterEndoPoly_add, add_comm, iterEndoPoly_add]

private lemma iterEndoPoly_succ_right (f : Polynomial R) (m : ℕ) :
    iterEndoPoly f (m + 1) = (iterEndoPoly f m).comp f := by
  have h := iterEndoPoly_add f m 1
  rwa [iterEndoPoly_one] at h

/-- If $f(0) = 0$, every iterate `iterEndoPoly f m` has vanishing constant term. -/
theorem coeff_zero_iterEndoPoly {f : Polynomial R} (hf : f.coeff 0 = 0) (m : ℕ) :
    (iterEndoPoly f m).coeff 0 = 0 := by
  induction m with
  | zero => exact coeff_X_zero
  | succ m ih => rw [iterEndoPoly_succ, coeff_zero_comp_of_coeff_zero ih, hf]

/-- **Tangent action of $[\pi^m]$.** If $f(0) = 0$,
`(iterEndoPoly f m).coeff 1 = (f.coeff 1) ^ m`. -/
theorem coeff_one_iterEndoPoly {f : Polynomial R} (hf : f.coeff 0 = 0) (m : ℕ) :
    (iterEndoPoly f m).coeff 1 = (f.coeff 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterEndoPoly_succ, coeff_one_comp_of_coeff_zero (coeff_zero_iterEndoPoly hf m), ih,
      pow_succ']

/-- Power series substitution recursion for `iterEndoPoly` when $f(0) = 0$. -/
theorem coe_iterEndoPoly_succ {f : Polynomial R} (hf : f.coeff 0 = 0) (m : ℕ) :
    ((iterEndoPoly f (m + 1) : Polynomial R) : PowerSeries R) =
      (f : PowerSeries R).subst ((iterEndoPoly f m : Polynomial R) : PowerSeries R) := by
  rw [iterEndoPoly_succ]
  exact coe_comp_eq_subst (coeff_zero_iterEndoPoly hf m)

/-- If $f$ is monic of nonzero degree, then `iterEndoPoly f m` is monic for every $m \ge 0$. -/
theorem monic_iterEndoPoly {f : Polynomial R} (hf : f.Monic) (hfd : f.natDegree ≠ 0) (m : ℕ) :
    (iterEndoPoly f m).Monic := by
  induction m with
  | zero => exact monic_X
  | succ m ih =>
    rw [iterEndoPoly_succ_right]
    exact monic_comp_of_monic hf ih (Or.inr hfd)

/-- Over a nontrivial ring, iterating a monic polynomial raises its degree to the $m$-th power. -/
theorem natDegree_iterEndoPoly_of_monic [Nontrivial R] {f : Polynomial R} (hf : f.Monic) (m : ℕ) :
    (iterEndoPoly f m).natDegree = f.natDegree ^ m := by
  by_cases hfd : f.natDegree = 0
  · rcases m with _ | m
    · simp
    · rw [iterEndoPoly_succ, hfd, eq_one_of_monic_natDegree_zero hf hfd, one_comp, natDegree_one,
        zero_pow (Nat.succ_ne_zero m)]
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [iterEndoPoly_succ, natDegree_comp_of_monic (monic_iterEndoPoly hf hfd m) hf, ih,
        pow_succ']

/-- **Height scaling under $m$-fold iteration.** Iterating a height-$n$ polynomial $m$ times gives
height $m \cdot n$. -/
theorem IsHeightEndoPoly.iterEndoPoly {I : Ideal R} {q n : ℕ} {f : Polynomial R}
    (hf : IsHeightEndoPoly I q n f) (m : ℕ) :
    IsHeightEndoPoly I q (m * n) (iterEndoPoly f m) := by
  induction m with
  | zero =>
    rw [zero_mul, iterEndoPoly_zero]
    exact isHeightEndoPoly_X I q
  | succ m ih =>
    rw [Nat.succ_mul, iterEndoPoly_succ]
    exact ih.comp hf

/-- Over a nontrivial ring with $q \ge 1$, iterating a distinguished height-$n$ polynomial $m$
times yields a distinguished height-$(m \cdot n)$ polynomial. -/
theorem IsDistinguishedHeightPoly.iterEndoPoly [Nontrivial R] {I : Ideal R} {q : ℕ} (hq : 1 ≤ q)
    {n : ℕ} {f : Polynomial R} (hf : IsDistinguishedHeightPoly I q n f) (m : ℕ) :
    IsDistinguishedHeightPoly I q (m * n) (iterEndoPoly f m) := by
  induction m with
  | zero =>
    rw [zero_mul, iterEndoPoly_zero]
    exact isDistinguishedHeightPoly_X I q
  | succ m ih =>
    rw [Nat.succ_mul, iterEndoPoly_succ]
    exact ih.comp hq hf

/-- Monicity of the $m$-fold Lubin-Tate iterate $[\pi^m](X)$ for $q \ge 2$ and $n \ge 1$. -/
theorem monic_iterEndoPoly_lubinTatePoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (iterEndoPoly (lubinTatePoly π 1 q n) m).Monic := by
  nontriviality R
  refine monic_iterEndoPoly (monic_lubinTatePoly π hq hn) ?_ m
  rw [natDegree_lubinTatePoly_one π hq hn]
  exact (pos_pow_of_one_le (by omega) n).ne'

/-- Exact degree $q^{m n}$ of the $m$-fold Lubin-Tate iterate $[\pi^m](X)$ over a nontrivial
ring. -/
theorem natDegree_iterEndoPoly_lubinTatePoly [Nontrivial R] (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (iterEndoPoly (lubinTatePoly π 1 q n) m).natDegree = q ^ (m * n) := by
  rw [natDegree_iterEndoPoly_of_monic (monic_lubinTatePoly π hq hn) m,
    natDegree_lubinTatePoly_one π hq hn, ← pow_mul, mul_comm]

/-- Vanishing constant term of the $m$-fold Lubin-Tate iterate $[\pi^m](X)$ for $q \ge 1$. -/
theorem coeff_zero_iterEndoPoly_lubinTatePoly (π : R) {q : ℕ} (hq : 1 ≤ q) (n m : ℕ) :
    (iterEndoPoly (lubinTatePoly π 1 q n) m).coeff 0 = 0 :=
  coeff_zero_iterEndoPoly (coeff_zero_lubinTatePoly π 1 hq n) m

/-- Exact linear coefficient $\pi^m$ of the $m$-fold Lubin-Tate iterate $[\pi^m](X)$ for $q \ge 2$
and $n \ge 1$. -/
theorem coeff_one_iterEndoPoly_lubinTatePoly (π : R) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (iterEndoPoly (lubinTatePoly π 1 q n) m).coeff 1 = π ^ m := by
  rw [coeff_one_iterEndoPoly (coeff_zero_lubinTatePoly π 1 (by omega) n) m,
    coeff_one_lubinTatePoly π 1 hq hn]

/-- Formal derivative at $0$ of the $m$-fold Lubin-Tate iterate $[\pi^m](X)$ equals $\pi^m$. -/
theorem eval_zero_derivative_iterEndoPoly_lubinTatePoly (π : R) {q n : ℕ}
    (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (derivative (iterEndoPoly (lubinTatePoly π 1 q n) m)).eval 0 = π ^ m := by
  rw [eval_zero_derivative_eq_coeff_one]
  exact coeff_one_iterEndoPoly_lubinTatePoly π hq hn m

/-- Modulo $I \ni \pi$, the $m$-fold Lubin-Tate iterate reduces to $X^{q^{m n}}$. -/
theorem map_mk_iterEndoPoly_lubinTatePoly {I : Ideal R} {π : R} (hπ : π ∈ I) (q n m : ℕ) :
    (iterEndoPoly (lubinTatePoly π 1 q n) m).map (Ideal.Quotient.mk I) = X ^ (q ^ (m * n)) := by
  rw [map_iterEndoPoly, map_mk_lubinTatePoly hπ 1 q n, map_one, C_1, one_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterEndoPoly_succ, ih, pow_comp, X_comp, ← pow_mul, mul_comm (q ^ (m * n)), ← pow_add,
      Nat.succ_mul, add_comm]

/-- Height $(m \cdot n)$ of the $m$-fold Lubin-Tate iterate $[\pi^m](X)$. -/
theorem isHeightEndoPoly_iterEndoPoly_lubinTatePoly {I : Ideal R} {π : R} (hπ : π ∈ I)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    IsHeightEndoPoly I q (m * n) (iterEndoPoly (lubinTatePoly π 1 q n) m) :=
  (isHeightEndoPoly_lubinTatePoly_of_isUnit hπ isUnit_one hq hn).iterEndoPoly m

/-- Distinguished height $(m \cdot n)$ of the $m$-fold Lubin-Tate iterate $[\pi^m](X)$. -/
theorem isDistinguishedHeightPoly_iterEndoPoly_lubinTatePoly [Nontrivial R] {I : Ideal R} {π : R}
    (hπ : π ∈ I) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    IsDistinguishedHeightPoly I q (m * n) (iterEndoPoly (lubinTatePoly π 1 q n) m) :=
  (isDistinguishedHeightPoly_lubinTatePoly_one hπ hq hn).iterEndoPoly (by omega) m

/-- **Summary theorem for $m$-fold Lubin-Tate iterates $[\pi^m](X)$** over a nontrivial ring $R$
with $\pi \in I$, $q \ge 2$, and $n \ge 1$. -/
theorem iterEndoPoly_lubinTatePoly_summary [Nontrivial R] {I : Ideal R} {π : R} (hπ : π ∈ I)
    {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (m : ℕ) :
    (iterEndoPoly (lubinTatePoly π 1 q n) m).Monic ∧
      (iterEndoPoly (lubinTatePoly π 1 q n) m).natDegree = q ^ (m * n) ∧
      (iterEndoPoly (lubinTatePoly π 1 q n) m).coeff 0 = 0 ∧
      (iterEndoPoly (lubinTatePoly π 1 q n) m).coeff 1 = π ^ m ∧
      (iterEndoPoly (lubinTatePoly π 1 q n) m).map (Ideal.Quotient.mk I) = X ^ (q ^ (m * n)) ∧
      IsDistinguishedHeightPoly I q (m * n) (iterEndoPoly (lubinTatePoly π 1 q n) m) :=
  ⟨monic_iterEndoPoly_lubinTatePoly π hq hn m,
    natDegree_iterEndoPoly_lubinTatePoly π hq hn m,
    coeff_zero_iterEndoPoly_lubinTatePoly π (by omega) n m,
    coeff_one_iterEndoPoly_lubinTatePoly π hq hn m,
    map_mk_iterEndoPoly_lubinTatePoly hπ q n m,
    isDistinguishedHeightPoly_iterEndoPoly_lubinTatePoly hπ hq hn m⟩

end IterEndoPoly

/-! ### 6. Arithmetic producers and witnesses over $\mathbb{Z}$ and $\mathbb{Z}/p^2\mathbb{Z}$ -/

section ArithmeticWitnesses

/-- General integer prime producer for `IsDistinguishedHeightPoly` over $\mathbb{Z}$ at $(p)$. -/
theorem isDistinguishedHeightPoly_int_prime_iter {p : ℕ} (hp : Nat.Prime p) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) :
    IsDistinguishedHeightPoly (Ideal.span {(p : ℤ)}) p (m * n)
      (iterEndoPoly (lubinTatePoly (p : ℤ) 1 p n) m) :=
  isDistinguishedHeightPoly_iterEndoPoly_lubinTatePoly
    (Ideal.mem_span_singleton_self (p : ℤ)) hp.two_le hn m

/-- Underlying `IsHeightEndoPoly` producer over $\mathbb{Z}$ at $(p)$ for any prime $p$. -/
theorem isHeightEndoPoly_int_prime_iter {p : ℕ} (hp : Nat.Prime p) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    IsHeightEndoPoly (Ideal.span {(p : ℤ)}) p (m * n)
      (iterEndoPoly (lubinTatePoly (p : ℤ) 1 p n) m) :=
  (isDistinguishedHeightPoly_int_prime_iter hp hn m).isHeightEndoPoly

/-- Formal power series producer over $\mathbb{Z}$ at $(p)$ for any prime $p$ and $n \ge 1$. -/
theorem isHeightEndoSeries_int_prime_iter {p : ℕ} (hp : Nat.Prime p) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    IsHeightEndoSeries (Ideal.span {(p : ℤ)}) p (m * n)
      ((iterEndoPoly (lubinTatePoly (p : ℤ) 1 p n) m : Polynomial ℤ) : PowerSeries ℤ) :=
  (isHeightEndoPoly_int_prime_iter hp hn m).isHeightEndoSeries

/-- Properness of the prime ideal $(p) \subsetneq \mathbb{Z}$ for any prime $p$. -/
theorem span_int_prime_ne_top {p : ℕ} (hp : Nat.Prime p) : Ideal.span {(p : ℤ)} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  intro hu
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · have hp1 : p = 1 := by exact_mod_cast h1
    exact hp.ne_one hp1
  · omega

/-- Concrete witness over $\mathbb{Z}$ at $p = 2$, $n = 2$, $m = 2$ (degree $2^4 = 16$). -/
theorem isDistinguishedHeightPoly_int_two_iter_two :
    IsDistinguishedHeightPoly (Ideal.span {(2 : ℤ)}) 2 4
      (iterEndoPoly (lubinTatePoly (2 : ℤ) 1 2 2) 2) ∧
      (iterEndoPoly (lubinTatePoly (2 : ℤ) 1 2 2) 2).natDegree = 16 ∧
      (iterEndoPoly (lubinTatePoly (2 : ℤ) 1 2 2) 2).coeff 1 = 4 := by
  have hd := isDistinguishedHeightPoly_int_prime_iter Nat.prime_two (by decide : 1 ≤ 2) 2
  have h24 : 2 * 2 = 4 := rfl
  refine ⟨h24 ▸ hd, ?_, ?_⟩
  · rw [natDegree_iterEndoPoly_lubinTatePoly (2 : ℤ) (by decide) (by decide) 2]
    rfl
  · rw [coeff_one_iterEndoPoly_lubinTatePoly (2 : ℤ) (by decide) (by decide) 2]
    rfl

/-- Concrete witness over $\mathbb{Z}$ at $p = 3$, $n = 2$, $m = 2$ (degree $3^4 = 81$). -/
theorem isDistinguishedHeightPoly_int_three_iter_two :
    IsDistinguishedHeightPoly (Ideal.span {(3 : ℤ)}) 3 4
      (iterEndoPoly (lubinTatePoly (3 : ℤ) 1 3 2) 2) ∧
      (iterEndoPoly (lubinTatePoly (3 : ℤ) 1 3 2) 2).natDegree = 81 ∧
      (iterEndoPoly (lubinTatePoly (3 : ℤ) 1 3 2) 2).coeff 1 = 9 := by
  have hp3 : Nat.Prime 3 := by decide
  have hd := isDistinguishedHeightPoly_int_prime_iter hp3 (by decide : 1 ≤ 2) 2
  have h24 : 2 * 2 = 4 := rfl
  refine ⟨h24 ▸ hd, ?_, ?_⟩
  · rw [natDegree_iterEndoPoly_lubinTatePoly (3 : ℤ) (by decide) (by decide) 2]
    rfl
  · rw [coeff_one_iterEndoPoly_lubinTatePoly (3 : ℤ) (by decide) (by decide) 2]
    rfl

/-- Concrete Artinian witness over $\mathbb{Z}/4\mathbb{Z}$ ($p = 2$, $n = 2$, $m = 2$,
degree $16$). -/
theorem isDistinguishedHeightPoly_zmod_four_iter_two :
    IsDistinguishedHeightPoly (Ideal.span {(2 : ZMod 4)}) 2 4
      (iterEndoPoly (lubinTatePoly (2 : ZMod 4) 1 2 2) 2) ∧
      (iterEndoPoly (lubinTatePoly (2 : ZMod 4) 1 2 2) 2).natDegree = 16 ∧
      (iterEndoPoly (lubinTatePoly (2 : ZMod 4) 1 2 2) 2).coeff 1 = 0 ∧
      Ideal.span {(2 : ZMod 4)} ≠ ⊤ := by
  have hnt : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hd := isDistinguishedHeightPoly_iterEndoPoly_lubinTatePoly
    (Ideal.mem_span_singleton_self (2 : ZMod 4)) (by decide : 2 ≤ 2) (by decide : 1 ≤ 2) 2
  have h24 : 2 * 2 = 4 := rfl
  refine ⟨h24 ▸ hd, ?_, ?_, ?_⟩
  · rw [natDegree_iterEndoPoly_lubinTatePoly (2 : ZMod 4) (by decide) (by decide) 2]
    rfl
  · rw [coeff_one_iterEndoPoly_lubinTatePoly (2 : ZMod 4) (by decide) (by decide) 2]
    decide
  · rw [Ne, Ideal.span_singleton_eq_top]
    decide

/-- Ground `IsHeightEndoPoly` witness over $\mathbb{Z}$ at $(2)$, $n = 2$, $m = 2$. -/
theorem isHeightEndoPoly_int_two_iter_two :
    IsHeightEndoPoly (Ideal.span {(2 : ℤ)}) 2 4
      (iterEndoPoly (lubinTatePoly (2 : ℤ) 1 2 2) 2) :=
  isDistinguishedHeightPoly_int_two_iter_two.1.isHeightEndoPoly

/-- Ground `IsHeightEndoPoly` witness over $\mathbb{Z}/4\mathbb{Z}$ at $(2)$, $n = 2$, $m = 2$. -/
theorem isHeightEndoPoly_zmod_four_iter_two :
    IsHeightEndoPoly (Ideal.span {(2 : ZMod 4)}) 2 4
      (iterEndoPoly (lubinTatePoly (2 : ZMod 4) 1 2 2) 2) :=
  isDistinguishedHeightPoly_zmod_four_iter_two.1.isHeightEndoPoly

/-- Ground `IsHeightEndoSeries` witness over $\mathbb{Z}$ at $(2)$, $n = 2$, $m = 2$. -/
theorem isHeightEndoSeries_int_two_iter_two :
    IsHeightEndoSeries (Ideal.span {(2 : ℤ)}) 2 4
      (iterEndoPoly (lubinTatePoly (2 : ℤ) 1 2 2) 2 : PowerSeries ℤ) :=
  isHeightEndoPoly_int_two_iter_two.isHeightEndoSeries

/-- Ground `IsHeightEndoSeries` witness over $\mathbb{Z}/4\mathbb{Z}$ at $(2)$, $n = 2$, $m = 2$. -/
theorem isHeightEndoSeries_zmod_four_iter_two :
    IsHeightEndoSeries (Ideal.span {(2 : ZMod 4)}) 2 4
      (iterEndoPoly (lubinTatePoly (2 : ZMod 4) 1 2 2) 2 : PowerSeries (ZMod 4)) :=
  isHeightEndoPoly_zmod_four_iter_two.isHeightEndoSeries

/-- Concrete Artinian witness over $\mathbb{Z}/9\mathbb{Z}$ ($p = 3$, $n = 2$, $m = 2$,
degree $81$). -/
theorem isDistinguishedHeightPoly_zmod_nine_iter_two :
    IsDistinguishedHeightPoly (Ideal.span {(3 : ZMod 9)}) 3 4
      (iterEndoPoly (lubinTatePoly (3 : ZMod 9) 1 3 2) 2) ∧
      (iterEndoPoly (lubinTatePoly (3 : ZMod 9) 1 3 2) 2).natDegree = 81 ∧
      (iterEndoPoly (lubinTatePoly (3 : ZMod 9) 1 3 2) 2).coeff 1 = 0 ∧
      Ideal.span {(3 : ZMod 9)} ≠ ⊤ := by
  have hnt : Nontrivial (ZMod 9) := ⟨⟨0, 1, by decide⟩⟩
  have hd := isDistinguishedHeightPoly_iterEndoPoly_lubinTatePoly
    (Ideal.mem_span_singleton_self (3 : ZMod 9)) (by decide : 2 ≤ 3) (by decide : 1 ≤ 2) 2
  have h24 : 2 * 2 = 4 := rfl
  refine ⟨h24 ▸ hd, ?_, ?_, ?_⟩
  · rw [natDegree_iterEndoPoly_lubinTatePoly (3 : ZMod 9) (by decide) (by decide) 2]
    rfl
  · rw [coeff_one_iterEndoPoly_lubinTatePoly (3 : ZMod 9) (by decide) (by decide) 2]
    decide
  · rw [Ne, Ideal.span_singleton_eq_top]
    decide

end ArithmeticWitnesses

/-! ### 7. Sharpness of the unit leading-coefficient hypothesis over $\mathbb{Z}/4\mathbb{Z}$ -/

section Sharpness

/-- The quadratic polynomial $2 X^2 \in (\mathbb{Z}/4\mathbb{Z})[X]$ with nilpotent non-unit
leading coefficient $2 \in \mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def nilpotentQuadPoly : Polynomial (ZMod 4) := C (2 : ZMod 4) * X ^ 2

/-- Definitional unfolding of `nilpotentQuadPoly`. -/
@[simp] theorem nilpotentQuadPoly_def : nilpotentQuadPoly = C (2 : ZMod 4) * X ^ 2 := rfl

/-- `nilpotentQuadPoly` equals `lubinTatePoly 0 2 2 1` over $\mathbb{Z}/4\mathbb{Z}$. -/
theorem nilpotentQuadPoly_eq_lubinTatePoly :
    nilpotentQuadPoly = lubinTatePoly (0 : ZMod 4) (2 : ZMod 4) 2 1 := by
  simp [nilpotentQuadPoly_def, lubinTatePoly_def]

/-- `nilpotentQuadPoly` has exact degree $2 = 2^1$ over $\mathbb{Z}/4\mathbb{Z}$. -/
theorem natDegree_nilpotentQuadPoly : nilpotentQuadPoly.natDegree = 2 := by
  rw [nilpotentQuadPoly_eq_lubinTatePoly]
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  exact natDegree_lubinTatePoly_of_ne_zero 0 h2 (by decide) (by decide)

/-- The leading coefficient of `nilpotentQuadPoly` is $2 \notin \bot$, which is not a unit. -/
theorem leadingCoeff_nilpotentQuadPoly :
    nilpotentQuadPoly.leadingCoeff = 2 ∧
      nilpotentQuadPoly.coeff (2 ^ 1) ∉ (⊥ : Ideal (ZMod 4)) ∧
      ¬ IsUnit nilpotentQuadPoly.leadingCoeff := by
  have hlead : nilpotentQuadPoly.leadingCoeff = 2 := by
    rw [leadingCoeff, natDegree_nilpotentQuadPoly, nilpotentQuadPoly_def, coeff_C_mul,
      coeff_X_pow_self, mul_one]
  refine ⟨hlead, ?_, ?_⟩
  · rw [pow_one, nilpotentQuadPoly_def, coeff_C_mul, coeff_X_pow_self, mul_one, Ideal.mem_bot]
    decide
  · rw [hlead]
    decide

/-- **Nilpotent collapse under self-composition:** $(2 X^2) \circ (2 X^2) = 0$ in
$(\mathbb{Z}/4\mathbb{Z})[X]$. -/
theorem comp_nilpotentQuadPoly_self : nilpotentQuadPoly.comp nilpotentQuadPoly = 0 := by
  rw [nilpotentQuadPoly_def, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc,
    ← C_mul]
  have h0 : (2 : ZMod 4) * (2 : ZMod 4) ^ 2 = 0 := by decide
  rw [h0, C_0, zero_mul]

/-- Equivalent $2$-fold iterate form `iterEndoPoly nilpotentQuadPoly 2 = 0`. -/
theorem iterEndoPoly_two_nilpotentQuadPoly : iterEndoPoly nilpotentQuadPoly 2 = 0 := by
  change nilpotentQuadPoly.comp (nilpotentQuadPoly.comp X) = 0
  rw [comp_X]
  exact comp_nilpotentQuadPoly_self

/-- **Failure of degree multiplicativity:** $\deg(f \circ f) = 0 \ne 4 = \deg f \cdot \deg f$. -/
theorem natDegree_comp_nilpotentQuadPoly_ne_mul :
    (nilpotentQuadPoly.comp nilpotentQuadPoly).natDegree ≠
      nilpotentQuadPoly.natDegree * nilpotentQuadPoly.natDegree := by
  rw [comp_nilpotentQuadPoly_self, natDegree_zero, natDegree_nilpotentQuadPoly]
  decide

/-- **Sharpness of the unit residue hypothesis:** $f \circ f = 0$ fails `IsHeightEndoPoly ⊥ 2 2`. -/
theorem not_isHeightEndoPoly_comp_nilpotentQuadPoly :
    (nilpotentQuadPoly.comp nilpotentQuadPoly).coeff (2 ^ (1 + 1)) ∈ (⊥ : Ideal (ZMod 4)) ∧
      ¬ IsHeightEndoPoly (⊥ : Ideal (ZMod 4)) 2 (1 + 1)
          (nilpotentQuadPoly.comp nilpotentQuadPoly) := by
  have hnt : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨?_, ?_⟩
  · rw [comp_nilpotentQuadPoly_self, coeff_zero]
    exact Submodule.zero_mem _
  · intro hf
    exact hf.coeff_pow_notMem bot_ne_top (by
      rw [comp_nilpotentQuadPoly_self, coeff_zero]
      exact Submodule.zero_mem _)

end Sharpness

end ShimuraVarieties.FormalModuleHeight
