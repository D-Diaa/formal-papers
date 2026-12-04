/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Tactic.NormNum.Prime

/-!
# Rédei–Amano Triple Quadratic Residue Symbols and Reciprocity

This module formalizes the arithmetic of admissible Rédei prime pairs and triples, integer
solutions of the Rédei–Amano ternary quadratic Diophantine equation
$x^2 - p_1 y^2 - p_2 w^2 = 0$, the Rédei resultant and half-resultant, compatible triple solution
pairs, the reduction of the Rédei element $\theta_{p_1, p_2} = x_2 + y_2 \sqrt{p_1}$ modulo a
prime ideal above $p_3$, and Rédei's $(2\ 3)$-reciprocity law
$[(p_1), (p_2), (p_3)]_2 = [(p_1), (p_3), (p_2)]_2$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.NumberTheory.IsRedeiPrimePair`: admissible pairs $(p_1, p_2)$ of distinct primes
  congruent to $1$ modulo $4$ with mutual Jacobi symbols equal to $1$, bridged to
  `TauCeti.kroneckerSym`.
- `PaperLib.NumberTheory.IsRedeiSolution`: primitive normalized integer solutions $(x, y, w)$ of
  $x^2 - p_1 y^2 - p_2 w^2 = 0$ with $2 \mid y$ and $(x - y) \bmod 4 = 1$.
- `PaperLib.NumberTheory.IsRedeiPrimeTriple`: pairwise admissible Rédei prime triples
  $(p_1, p_2, p_3)$.
- `PaperLib.NumberTheory.redeiResultant`, `PaperLib.NumberTheory.redeiHalfResultant`: the
  resultant $x_2 y_3 - x_3 y_2$ and half-resultant
  $x_2 \lfloor y_3 / 2 \rfloor - x_3 \lfloor y_2 / 2 \rfloor$.
- `PaperLib.NumberTheory.IsCompatibleRedeiTripleSolutions`: odd-divisor coprimality compatibility
  for pairs of Rédei solutions over $(p_1, p_2)$ and $(p_1, p_3)$.
- `PaperLib.NumberTheory.redeiModSqrt`, `PaperLib.NumberTheory.redeiThetaMod`,
  `PaperLib.NumberTheory.tripleQuadraticSymbol`: modular square-root representative, mod-$p_3$
  Rédei element, and the triple quadratic residue symbol.

## Main results

- `PaperLib.NumberTheory.IsRedeiPrimePair.of_jacobiSym_left`,
  `PaperLib.NumberTheory.IsRedeiPrimePair.symm`,
  `PaperLib.NumberTheory.IsRedeiPrimePair.kroneckerSym_left`,
  `PaperLib.NumberTheory.IsRedeiPrimePair.kroneckerSym_right`: symmetry, quadratic reciprocity
  reduction, and Kronecker symbol evaluation for admissible pairs.
- `PaperLib.NumberTheory.IsRedeiSolution.odd_fst`,
  `PaperLib.NumberTheory.IsRedeiSolution.odd_third`,
  `PaperLib.NumberTheory.IsRedeiSolution.coprime_snd_third`,
  `PaperLib.NumberTheory.IsRedeiSolution.snd_ne_zero`,
  `PaperLib.NumberTheory.IsRedeiSolution.snd_prime_mod_eight`,
  `PaperLib.NumberTheory.IsRedeiSolution.coprime_fst_snd`,
  `PaperLib.NumberTheory.IsRedeiSolution.gcd_snd_right`,
  `PaperLib.NumberTheory.IsRedeiSolution.jacobiSym_snd_eq_jacobiSym_two`,
  `PaperLib.NumberTheory.IsRedeiSolution.jacobiSym_half_snd_eq_one`: parity, coprimality,
  mod-$8$, and quadratic-residue invariants ($J(y / 2 \mid p_2) = 1$) of Rédei solutions.
- `PaperLib.NumberTheory.redeiResultant_eq_two_mul_half`,
  `PaperLib.NumberTheory.redeiResultant_mul_conj`,
  `PaperLib.NumberTheory.redeiHalfResultant_mul_conj`,
  `PaperLib.NumberTheory.jacobiSym_redeiResultant_eq_half`,
  `PaperLib.NumberTheory.jacobiSym_two_eq_of_even_halfResultant`,
  `PaperLib.NumberTheory.redeiHalfResultant_ne_zero`: norm-elimination identities,
  non-vanishing, and $2$-adic parity reciprocity for the resultant and half-resultant.
- `PaperLib.NumberTheory.redeiModSqrt_sq`, `PaperLib.NumberTheory.sq_mul_redeiThetaMod`,
  `PaperLib.NumberTheory.tripleQuadraticSymbol_eq_jacobiSym_redeiResultant`,
  `PaperLib.NumberTheory.tripleQuadraticSymbol_eq_kroneckerSym_halfResultant`,
  `PaperLib.NumberTheory.tripleQuadraticSymbol_mem_pair`,
  `PaperLib.NumberTheory.tripleQuadraticSymbol_sq`: bridges between `tripleQuadraticSymbol`,
  `redeiResultant`, and `TauCeti.kroneckerSym`, together with $\pm 1$-valuedness.
- `PaperLib.NumberTheory.jacobiSym_redeiResultant_symm`,
  `PaperLib.NumberTheory.tripleQuadraticSymbol_symm_23`: Rédei's $(2\ 3)$-reciprocity theorem.

## References

* L. Rédei, *Ein neues zahlentheoretisches Symbol mit Anwendungen auf die Theorie der
  quadratischen Zahlkörper. I*, *J. Reine Angew. Math.* **180** (1939), 1--43.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Chapter 5, Sections 1--3, doi:10.1007/978-1-4757-2103-4,
  ISBN 0-387-97329-X.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate Texts
  in Mathematics 138, Section 1.4.2, doi:10.1007/978-3-662-02945-9.

## Tags

Redei symbol, quadratic reciprocity, Jacobi symbol, Kronecker symbol, ternary quadratic form
-/

public section

namespace PaperLib.NumberTheory

section RedeiPrimePair

/-- Two natural numbers $p_1, p_2 \in \mathbb{N}$ form an admissible Rédei prime pair if they are
distinct primes congruent to $1$ modulo $4$ with mutual Jacobi symbols equal to $1$:
$J(p_1 \mid p_2) = 1$ and $J(p_2 \mid p_1) = 1$. -/
@[expose]
def IsRedeiPrimePair (p₁ p₂ : ℕ) : Prop :=
  Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧
    jacobiSym (p₁ : ℤ) p₂ = 1 ∧ jacobiSym (p₂ : ℤ) p₁ = 1

/-- Defining characterization of `PaperLib.NumberTheory.IsRedeiPrimePair`. -/
theorem isRedeiPrimePair_iff {p₁ p₂ : ℕ} : IsRedeiPrimePair p₁ p₂ ↔
    Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ p₂ ∧ p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧
      jacobiSym (p₁ : ℤ) p₂ = 1 ∧ jacobiSym (p₂ : ℤ) p₁ = 1 := Iff.rfl

namespace IsRedeiPrimePair

variable {p₁ p₂ : ℕ}

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $p_1$ is prime. -/
theorem prime_left (h : IsRedeiPrimePair p₁ p₂) : Nat.Prime p₁ := h.1

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $p_2$ is prime. -/
theorem prime_right (h : IsRedeiPrimePair p₁ p₂) : Nat.Prime p₂ := h.2.1

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $p_1 \ne p_2$. -/
theorem ne (h : IsRedeiPrimePair p₁ p₂) : p₁ ≠ p₂ := h.2.2.1

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $p_1 \equiv 1 \pmod 4$. -/
theorem mod_four_left (h : IsRedeiPrimePair p₁ p₂) : p₁ % 4 = 1 := h.2.2.2.1

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $p_2 \equiv 1 \pmod 4$. -/
theorem mod_four_right (h : IsRedeiPrimePair p₁ p₂) : p₂ % 4 = 1 := h.2.2.2.2.1

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $J(p_1 \mid p_2) = 1$. -/
theorem jacobiSym_left (h : IsRedeiPrimePair p₁ p₂) : jacobiSym (p₁ : ℤ) p₂ = 1 :=
  h.2.2.2.2.2.1

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $J(p_2 \mid p_1) = 1$. -/
theorem jacobiSym_right (h : IsRedeiPrimePair p₁ p₂) : jacobiSym (p₂ : ℤ) p₁ = 1 :=
  h.2.2.2.2.2.2

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $p_1$ is odd. -/
theorem odd_left (h : IsRedeiPrimePair p₁ p₂) : Odd p₁ :=
  Nat.odd_iff.mpr (by have := h.mod_four_left; omega)

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $p_2$ is odd. -/
theorem odd_right (h : IsRedeiPrimePair p₁ p₂) : Odd p₂ :=
  Nat.odd_iff.mpr (by have := h.mod_four_right; omega)

/-- For an admissible Rédei prime pair $(p_1, p_2)$, the Kronecker symbol
`TauCeti.kroneckerSym p₁ p₂` equals $1$. -/
theorem kroneckerSym_left (h : IsRedeiPrimePair p₁ p₂) :
    TauCeti.kroneckerSym (p₁ : ℤ) p₂ = 1 := by
  rw [TauCeti.kroneckerSym_eq_jacobiSym _ h.odd_right, h.jacobiSym_left]

/-- For an admissible Rédei prime pair $(p_1, p_2)$, the Kronecker symbol
`TauCeti.kroneckerSym p₂ p₁` equals $1$. -/
theorem kroneckerSym_right (h : IsRedeiPrimePair p₁ p₂) :
    TauCeti.kroneckerSym (p₂ : ℤ) p₁ = 1 := by
  rw [TauCeti.kroneckerSym_eq_jacobiSym _ h.odd_left, h.jacobiSym_right]

/-- For an admissible Rédei prime pair $(p_1, p_2)$, $\gcd(2, p_2) = 1$. -/
theorem gcd_two_right (h : IsRedeiPrimePair p₁ p₂) : (2 : ℤ).gcd p₂ = 1 := by
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact Nat.prime_two.coprime_iff_not_dvd.mpr (by have := h.mod_four_right; omega)

/-- The admissible Rédei prime pair condition is symmetric in $p_1$ and $p_2$. -/
theorem symm (h : IsRedeiPrimePair p₁ p₂) : IsRedeiPrimePair p₂ p₁ :=
  ⟨h.prime_right, h.prime_left, h.ne.symm, h.mod_four_right, h.mod_four_left,
    h.jacobiSym_right, h.jacobiSym_left⟩

/-- By quadratic reciprocity for primes congruent to $1$ modulo $4$, the single Jacobi condition
$J(p_1 \mid p_2) = 1$ suffices to establish `IsRedeiPrimePair p₁ p₂`. -/
theorem of_jacobiSym_left (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂)
    (hm₁ : p₁ % 4 = 1) (hm₂ : p₂ % 4 = 1) (hj : jacobiSym (p₁ : ℤ) p₂ = 1) :
    IsRedeiPrimePair p₁ p₂ := by
  refine ⟨hp₁, hp₂, hne, hm₁, hm₂, hj, ?_⟩
  have hodd₂ : Odd p₂ := Nat.odd_iff.mpr (by omega)
  rwa [← jacobiSym.quadratic_reciprocity_one_mod_four hm₁ hodd₂]

end IsRedeiPrimePair

/-- Concrete satisfiability witness for `IsRedeiPrimePair`: $(5, 29)$ satisfies
$5 \equiv 29 \equiv 1 \pmod 4$ and $J(5 \mid 29) = J(29 \mid 5) = 1$. -/
theorem isRedeiPrimePair_five_twentyNine : IsRedeiPrimePair 5 29 := by
  have hj29_5 : jacobiSym ((29 : ℕ) : ℤ) 5 = 1 := by
    rw [jacobiSym.mod_left ((29 : ℕ) : ℤ) 5]
    exact jacobiSym.sq_one' (a := 2) (b := 5) (by decide)
  exact (IsRedeiPrimePair.of_jacobiSym_left (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) hj29_5).symm

/-- Existential non-vacuity witness for `IsRedeiPrimePair`. -/
theorem exists_isRedeiPrimePair : ∃ p₁ p₂ : ℕ, IsRedeiPrimePair p₁ p₂ :=
  ⟨5, 29, isRedeiPrimePair_five_twentyNine⟩

/-- Concrete non-tautology witness for `IsRedeiPrimePair`: $(5, 13)$ is not an admissible Rédei
prime pair since $J(13 \mid 5) = -1$. -/
theorem not_isRedeiPrimePair_five_thirteen : ¬ IsRedeiPrimePair 5 13 := by
  intro h
  have hj := h.jacobiSym_right
  rw [jacobiSym.mod_left ((13 : ℕ) : ℤ) 5, show ((13 : ℕ) : ℤ) % (5 : ℕ) = (3 : ℕ) by decide,
    ← jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) (by decide : Odd 3),
    jacobiSym.mod_left ((5 : ℕ) : ℤ) 3, show ((5 : ℕ) : ℤ) % (3 : ℕ) = 2 by decide,
    jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight] at hj
  revert hj
  decide

/-- Existential non-tautology witness for `IsRedeiPrimePair`. -/
theorem exists_not_isRedeiPrimePair : ∃ p₁ p₂ : ℕ, ¬ IsRedeiPrimePair p₁ p₂ :=
  ⟨5, 13, not_isRedeiPrimePair_five_thirteen⟩

end RedeiPrimePair

section RedeiSolutions

/-- Given $p_1, p_2 \in \mathbb{N}$, a triple of integers $(x, y, w) \in \mathbb{Z}^3$ is a Rédei
solution if $x^2 - p_1 y^2 - p_2 w^2 = 0$, $\gcd(|x|, \gcd(|y|, |w|)) = 1$, $2 \mid y$, and
$(x - y) \bmod 4 = 1$. -/
@[expose]
def IsRedeiSolution (p₁ p₂ : ℕ) (x y w : ℤ) : Prop :=
  x ^ 2 - (p₁ : ℤ) * y ^ 2 - (p₂ : ℤ) * w ^ 2 = 0 ∧
    Nat.gcd x.natAbs (Nat.gcd y.natAbs w.natAbs) = 1 ∧ 2 ∣ y ∧ (x - y) % 4 = 1

/-- Defining characterization of `PaperLib.NumberTheory.IsRedeiSolution`. -/
theorem isRedeiSolution_iff {p₁ p₂ : ℕ} {x y w : ℤ} : IsRedeiSolution p₁ p₂ x y w ↔
    x ^ 2 - (p₁ : ℤ) * y ^ 2 - (p₂ : ℤ) * w ^ 2 = 0 ∧
      Nat.gcd x.natAbs (Nat.gcd y.natAbs w.natAbs) = 1 ∧ 2 ∣ y ∧ (x - y) % 4 = 1 := Iff.rfl

/-- Concrete satisfiability witness for `IsRedeiSolution`: $(7, 2, 1)$ is a Rédei solution for
$(5, 29)$. -/
theorem isRedeiSolution_five_twentyNine : IsRedeiSolution 5 29 7 2 1 := by
  simp [isRedeiSolution_iff]

/-- Existential non-vacuity witness for `IsRedeiSolution` at $(5, 29)$. -/
theorem exists_isRedeiSolution_five_twentyNine : ∃ x y w : ℤ, IsRedeiSolution 5 29 x y w :=
  ⟨7, 2, 1, isRedeiSolution_five_twentyNine⟩

/-- Concrete non-tautology witness for `IsRedeiSolution`: $(0, 0, 0)$ is not a Rédei solution. -/
theorem not_isRedeiSolution_zero (p₁ p₂ : ℕ) : ¬ IsRedeiSolution p₁ p₂ 0 0 0 := by
  simp [isRedeiSolution_iff]

/-- Existential non-tautology witness for `IsRedeiSolution`. -/
theorem exists_not_isRedeiSolution (p₁ p₂ : ℕ) : ∃ x y w : ℤ, ¬ IsRedeiSolution p₁ p₂ x y w :=
  ⟨0, 0, 0, not_isRedeiSolution_zero p₁ p₂⟩

private lemma jacobiSym_natAbs_of_emod_four_eq_one {p : ℕ} (hp : p % 4 = 1) (z : ℤ) :
    jacobiSym (z.natAbs : ℤ) p = jacobiSym z p := by
  have hneg : jacobiSym (-1) p = 1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four hp]
  rcases Int.natAbs_eq z with h | h
  · exact congrArg (jacobiSym · p) h.symm
  · rw [show (z.natAbs : ℤ) = -1 * z by omega, jacobiSym.mul_left, hneg, one_mul]

namespace IsRedeiSolution

/-- Any Rédei solution $(x, y, w)$ satisfies $x^2 - p_1 y^2 - p_2 w^2 = 0$. -/
theorem diophantine {p₁ p₂ : ℕ} {x y w : ℤ} (h : IsRedeiSolution p₁ p₂ x y w) :
    x ^ 2 - (p₁ : ℤ) * y ^ 2 - (p₂ : ℤ) * w ^ 2 = 0 :=
  h.1

/-- Any Rédei solution $(x, y, w)$ is primitive: $\gcd(|x|, \gcd(|y|, |w|)) = 1$. -/
theorem primitive {p₁ p₂ : ℕ} {x y w : ℤ} (h : IsRedeiSolution p₁ p₂ x y w) :
    Nat.gcd x.natAbs (Nat.gcd y.natAbs w.natAbs) = 1 :=
  h.2.1

/-- Any Rédei solution $(x, y, w)$ satisfies $2 \mid y$. -/
theorem two_dvd_snd {p₁ p₂ : ℕ} {x y w : ℤ} (h : IsRedeiSolution p₁ p₂ x y w) : 2 ∣ y :=
  h.2.2.1

/-- Any Rédei solution $(x, y, w)$ satisfies $(x - y) \bmod 4 = 1$. -/
theorem sub_mod_four {p₁ p₂ : ℕ} {x y w : ℤ} (h : IsRedeiSolution p₁ p₂ x y w) :
    (x - y) % 4 = 1 :=
  h.2.2.2

/-- In any Rédei solution $(x, y, w)$, $y = 2 \cdot (y / 2)$ since $2 \mid y$. -/
theorem eq_two_mul_ediv_two {p₁ p₂ : ℕ} {x y w : ℤ} (h : IsRedeiSolution p₁ p₂ x y w) :
    y = 2 * (y / 2) :=
  (Int.mul_ediv_cancel' h.two_dvd_snd).symm

/-- In any Rédei solution $(x, y, w)$, the first coordinate $x$ is odd ($x \bmod 2 = 1$). -/
theorem odd_fst {p₁ p₂ : ℕ} {x y w : ℤ} (h : IsRedeiSolution p₁ p₂ x y w) : x % 2 = 1 := by
  obtain ⟨k, hy⟩ := h.two_dvd_snd
  have hm := h.sub_mod_four
  omega

/-- In any Rédei solution $(x, y, w)$, the third coordinate $w$ is odd ($w \bmod 2 = 1$). -/
theorem odd_third {p₁ p₂ : ℕ} {x y w : ℤ} (h : IsRedeiSolution p₁ p₂ x y w) : w % 2 = 1 := by
  obtain ⟨r, hx⟩ : ∃ r, x = 2 * r + 1 := ⟨x / 2, by have := h.odd_fst; omega⟩
  obtain ⟨k, hy⟩ := h.two_dvd_snd
  by_contra hw
  obtain ⟨m, rfl⟩ : ∃ m, w = 2 * m := ⟨w / 2, by omega⟩
  have h0 := h.diophantine
  rw [hx, hy, show (2 * r + 1) ^ 2 - (p₁ : ℤ) * (2 * k) ^ 2 - p₂ * (2 * m) ^ 2 =
      2 * (2 * r ^ 2 + 2 * r - 2 * p₁ * k ^ 2 - 2 * p₂ * m ^ 2) + 1 by ring] at h0
  omega

/-- In any Rédei solution $(x, y, w)$, the second and third coordinates $y$ and $w$ have coprime
absolute values. -/
theorem coprime_snd_third {p₁ p₂ : ℕ} {x y w : ℤ}
    (h : IsRedeiSolution p₁ p₂ x y w) : Nat.Coprime y.natAbs w.natAbs := by
  rw [Nat.Coprime]
  by_contra hne
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hq_y : (q : ℤ) ∣ y :=
    Int.natCast_dvd.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_left y.natAbs w.natAbs))
  have hq_w : (q : ℤ) ∣ w :=
    Int.natCast_dvd.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right y.natAbs w.natAbs))
  have hq_x2 : (q : ℤ) ∣ x ^ 2 := by
    rw [show x ^ 2 = p₁ * y ^ 2 + p₂ * w ^ 2 by linarith [h.diophantine]]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_trans hq_y (dvd_pow_self y (by decide))) p₁)
      (dvd_mul_of_dvd_right (dvd_trans hq_w (dvd_pow_self w (by decide))) p₂)
  have hq_x : q ∣ x.natAbs :=
    hq_prime.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hq_x2)
  exact hq_prime.not_dvd_one (h.primitive ▸ Nat.dvd_gcd hq_x hq_dvd)

/-- In any Rédei solution $(x, y, w)$ for an admissible pair $(p_1, p_2)$, the second coordinate
$y$ is nonzero. -/
theorem snd_ne_zero {p₁ p₂ : ℕ} {x y w : ℤ} (hp : IsRedeiPrimePair p₁ p₂)
    (h : IsRedeiSolution p₁ p₂ x y w) : y ≠ 0 := by
  intro hy
  have hw_abs : w.natAbs = 1 := by simpa [hy] using h.coprime_snd_third
  have hw2 : w ^ 2 = 1 := by
    simpa [sq_abs] using (show (w.natAbs : ℤ) ^ 2 = 1 by rw [hw_abs]; rfl)
  have hc := h.diophantine
  rw [hy, hw2] at hc
  have hnat : x.natAbs ^ 2 = p₂ := by zify; rw [sq_abs]; linarith
  obtain ⟨k, hk⟩ := hp.prime_right.dvd_of_dvd_pow (⟨1, by omega⟩ : p₂ ∣ x.natAbs ^ 2)
  have h2 : p₂ * (p₂ * k ^ 2) = p₂ * 1 := by
    rw [show p₂ * (p₂ * k ^ 2) = (p₂ * k) ^ 2 by ring, ← hk, hnat, mul_one]
  exact hp.prime_right.ne_one
    (Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left hp.prime_right.pos h2))

/-- Modulo $8$, any Rédei solution $(x, y, w)$ for an admissible pair $(p_1, p_2)$ satisfies
$p_2 \equiv 1 + 2 y \pmod 8$. -/
theorem snd_prime_mod_eight {p₁ p₂ : ℕ} {x y w : ℤ} (hp : IsRedeiPrimePair p₁ p₂)
    (h : IsRedeiSolution p₁ p₂ x y w) : (p₂ : ℤ) % 8 = (1 + 2 * y) % 8 := by
  obtain ⟨k, hy⟩ := h.two_dvd_snd
  have hm4 := h.sub_mod_four
  obtain ⟨m, hx⟩ : ∃ m : ℤ, x = 1 + 2 * k + 4 * m := ⟨(x - 2 * k - 1) / 4, by omega⟩
  obtain ⟨r, hw⟩ : ∃ r : ℤ, w = 2 * r + 1 := ⟨w / 2, by have := h.odd_third; omega⟩
  obtain ⟨v, hv⟩ : Even (r * (r + 1)) := Int.even_mul_succ_self r
  have hw2 : w ^ 2 = 8 * v + 1 := by
    rw [show w ^ 2 = 4 * (r * (r + 1)) + 1 by rw [hw]; ring, hv]; ring
  obtain ⟨s, hp1⟩ : ∃ s : ℤ, (p₁ : ℤ) = 4 * s + 1 := ⟨p₁ / 4, by have := hp.mod_four_left; omega⟩
  obtain ⟨t, hp2⟩ : ∃ t : ℤ, (p₂ : ℤ) = 4 * t + 1 := ⟨p₂ / 4, by have := hp.mod_four_right; omega⟩
  have h8 : 8 ∣ ((p₂ : ℤ) - (1 + 2 * y)) := by
    refine ⟨t - m - 2 * k * m - 2 * m ^ 2 + 2 * s * k ^ 2 + (4 * t + 1) * v - k, ?_⟩
    calc (p₂ : ℤ) - (1 + 2 * y) =
          (p₂ - (1 + 2 * y)) - (x ^ 2 - p₁ * y ^ 2 - p₂ * w ^ 2) := by
          rw [h.diophantine, sub_zero]
      _ = 8 * (t - m - 2 * k * m - 2 * m ^ 2 + 2 * s * k ^ 2 + (4 * t + 1) * v - k) := by
          rw [hy, hx, hw2, hp1, hp2]; ring
  omega

/-- In any Rédei solution $(x, y, w)$ for an admissible pair $(p_1, p_2)$, the first and second
coordinates $x$ and $y$ have coprime absolute values. -/
theorem coprime_fst_snd {p₁ p₂ : ℕ} {x y w : ℤ} (hp : IsRedeiPrimePair p₁ p₂)
    (h : IsRedeiSolution p₁ p₂ x y w) : Nat.Coprime x.natAbs y.natAbs := by
  refine Nat.coprime_of_dvd' fun q hq hqx hqy ↦ ?_
  have hq_vw : (q : ℤ) ∣ p₂ * w ^ 2 := by
    rw [show (p₂ : ℤ) * w ^ 2 = x ^ 2 - p₁ * y ^ 2 by linarith [h.diophantine]]
    exact dvd_sub (dvd_trans (Int.natCast_dvd.mpr hqx) (dvd_pow_self x (by decide)))
      (dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd.mpr hqy) (dvd_pow_self y (by decide))) p₁)
  rcases hq.dvd_mul.mp (by simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp hq_vw)
    with hqp2 | hqw2
  · have hq_eq : q = p₂ := (Nat.dvd_prime hp.prime_right).mp hqp2 |>.resolve_left hq.ne_one
    obtain ⟨cx, hcx⟩ := Int.natCast_dvd.mpr (hq_eq ▸ hqx)
    obtain ⟨cy, hcy⟩ := Int.natCast_dvd.mpr (hq_eq ▸ hqy)
    have h_w2 : (p₂ : ℤ) ∣ w ^ 2 := by
      refine ⟨cx ^ 2 - p₁ * cy ^ 2, ?_⟩
      have heq := h.diophantine
      rw [hcx, hcy] at heq
      have hprod : (p₂ : ℤ) * (w ^ 2 - p₂ * (cx ^ 2 - p₁ * cy ^ 2)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hprod).resolve_left (Nat.cast_ne_zero.mpr hp.prime_right.ne_zero)]
    have hp2_w : p₂ ∣ w.natAbs :=
      hp.prime_right.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp h_w2)
    exact h.coprime_snd_third.gcd_eq_one ▸ Nat.dvd_gcd hqy (hq_eq.symm ▸ hp2_w)
  · exact h.coprime_snd_third.gcd_eq_one ▸ Nat.dvd_gcd hqy (hq.dvd_of_dvd_pow hqw2)

/-- In any Rédei solution $(x, y, w)$ for an admissible pair $(p_1, p_2)$, the second coordinate
$y$ is coprime to $p_2$ (`y.gcd p₂ = 1`). -/
theorem gcd_snd_right {p₁ p₂ : ℕ} {x y w : ℤ} (hp : IsRedeiPrimePair p₁ p₂)
    (h : IsRedeiSolution p₁ p₂ x y w) : y.gcd p₂ = 1 := by
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  refine (hp.prime_right.coprime_iff_not_dvd.mpr fun hy_nat ↦ ?_).symm
  have hx2 : (p₂ : ℤ) ∣ x ^ 2 := by
    rw [show x ^ 2 = p₁ * y ^ 2 + p₂ * w ^ 2 by linarith [h.diophantine]]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd.mpr hy_nat)
      (dvd_pow_self y (by decide))) p₁) ⟨w ^ 2, rfl⟩
  have hx_nat : p₂ ∣ x.natAbs :=
    hp.prime_right.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hx2)
  exact hp.prime_right.not_dvd_one ((h.coprime_fst_snd hp).gcd_eq_one ▸ Nat.dvd_gcd hx_nat hy_nat)

/-- For any Rédei solution $(x, y, w)$ of an admissible pair $(p_1, p_2)$,
$J(y \mid p_2) = J(2 \mid p_2)$. -/
theorem jacobiSym_snd_eq_jacobiSym_two {p₁ p₂ : ℕ} {x y w : ℤ}
    (hp : IsRedeiPrimePair p₁ p₂) (h : IsRedeiSolution p₁ p₂ x y w) :
    jacobiSym y p₂ = jacobiSym 2 p₂ := by
  -- Step 1: Factor $|y| = 2^a u$ with $a \ge 1$ and $u$ odd.
  obtain ⟨a, u, hu_odd, hy_abs⟩ :=
    Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr (h.snd_ne_zero hp))
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have ha_zero : a = 0 := by omega
    rw [ha_zero, pow_zero, one_mul] at hy_abs
    obtain ⟨k, hy_even⟩ := h.two_dvd_snd
    exact Nat.not_even_iff_odd.mpr hu_odd (even_iff_two_dvd.mpr ⟨k.natAbs, by
      simpa [hy_abs, Int.natAbs_mul] using congrArg Int.natAbs hy_even⟩)
  have hu_dvd_nat : u ∣ y.natAbs := ⟨2 ^ a, by rw [hy_abs, mul_comm]⟩
  -- Step 2: Show $J(u \mid p_2) = 1$ via $p_2 w^2 \equiv x^2 \pmod u$ and quadratic reciprocity.
  have hjac_p2_u : jacobiSym (p₂ : ℤ) u = 1 := by
    have hmod_u : (p₂ : ℤ) * w ^ 2 ≡ x ^ 2 [ZMOD (u : ℤ)] := by
      obtain ⟨c, hc⟩ := Int.natCast_dvd.mpr hu_dvd_nat
      refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨-p₁ * u * c ^ 2, ?_⟩)
      linear_combination -h.diophantine - p₁ * (y + u * c) * hc
    have hj_prod : jacobiSym ((p₂ : ℤ) * w ^ 2) u = jacobiSym (x ^ 2) u := by
      rw [jacobiSym.mod_left ((p₂ : ℤ) * w ^ 2) u, jacobiSym.mod_left (x ^ 2) u, hmod_u]
    have hcop_xu : x.gcd u = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (h.coprime_fst_snd hp).coprime_dvd_right hu_dvd_nat
    have hcop_wu : w.gcd u = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (Nat.Coprime.coprime_dvd_left hu_dvd_nat h.coprime_snd_third).symm
    rwa [jacobiSym.mul_left, jacobiSym.sq_one' hcop_wu, mul_one,
      jacobiSym.sq_one' hcop_xu] at hj_prod
  have hjac_u_p2 : jacobiSym (u : ℤ) p₂ = 1 := by
    rwa [← jacobiSym.quadratic_reciprocity_one_mod_four hp.mod_four_right hu_odd]
  -- Step 3: Reduce $J(y \mid p_2) = J(2 \mid p_2)^a$, noting $p_2 \equiv 1 \pmod 8$ when $a \ge 2$.
  rw [← jacobiSym_natAbs_of_emod_four_eq_one hp.mod_four_right y, hy_abs, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, hjac_u_p2, mul_one, jacobiSym.pow_left]
  rcases eq_or_lt_of_le ha_pos with rfl | ha_gt
  · exact pow_one (jacobiSym 2 p₂)
  · have h4_y : 4 ∣ y := Int.natCast_dvd.mpr ⟨2 ^ (a - 2) * u, by
      rw [hy_abs, ← mul_assoc, show 4 * 2 ^ (a - 2) = 2 ^ 2 * 2 ^ (a - 2) by ring, ← pow_add]
      congr 2; omega⟩
    have hp2_mod8 : p₂ % 8 = 1 := by
      have hm8 := h.snd_prime_mod_eight hp
      obtain ⟨d, hd⟩ := h4_y
      zify
      omega
    have hjac2 : jacobiSym 2 p₂ = 1 := by
      rw [jacobiSym.at_two hp.odd_right, ZMod.χ₈_nat_eq_if_mod_eight]
      have hp2_mod2 : p₂ % 2 = 1 := by omega
      simp [hp2_mod2, hp2_mod8]
    rw [hjac2, one_pow]

/-- For any Rédei solution $(x, y, w)$ of an admissible pair $(p_1, p_2)$, the half-coordinate
$y / 2$ (where $2 \mid y$) is a quadratic residue modulo $p_2$: $J(y / 2 \mid p_2) = 1$. -/
theorem jacobiSym_half_snd_eq_one {p₁ p₂ : ℕ} {x y w : ℤ}
    (hp : IsRedeiPrimePair p₁ p₂) (h : IsRedeiSolution p₁ p₂ x y w) :
    jacobiSym (y / 2) p₂ = 1 := by
  have hj := h.jacobiSym_snd_eq_jacobiSym_two hp
  rw [h.eq_two_mul_ediv_two, jacobiSym.mul_left] at hj
  have h2_sq : jacobiSym 2 p₂ ^ 2 = 1 := jacobiSym.sq_one hp.gcd_two_right
  linear_combination jacobiSym 2 p₂ * hj - (jacobiSym (y / 2) p₂ - 1) * h2_sq

end IsRedeiSolution

end RedeiSolutions

section RedeiTriplesAndResultant

/-- Three natural numbers $p_1, p_2, p_3$ form an admissible Rédei prime triple if each pair
$(p_1, p_2)$, $(p_1, p_3)$, and $(p_2, p_3)$ is an admissible Rédei prime pair. -/
@[expose]
def IsRedeiPrimeTriple (p₁ p₂ p₃ : ℕ) : Prop :=
  IsRedeiPrimePair p₁ p₂ ∧ IsRedeiPrimePair p₁ p₃ ∧ IsRedeiPrimePair p₂ p₃

/-- Defining characterization of `PaperLib.NumberTheory.IsRedeiPrimeTriple`. -/
theorem isRedeiPrimeTriple_iff {p₁ p₂ p₃ : ℕ} : IsRedeiPrimeTriple p₁ p₂ p₃ ↔
    IsRedeiPrimePair p₁ p₂ ∧ IsRedeiPrimePair p₁ p₃ ∧ IsRedeiPrimePair p₂ p₃ := Iff.rfl

namespace IsRedeiPrimeTriple

variable {p₁ p₂ p₃ : ℕ}

/-- In an admissible Rédei prime triple $(p_1, p_2, p_3)$, $(p_1, p_2)$ is an admissible pair. -/
theorem pair_one_two (hp : IsRedeiPrimeTriple p₁ p₂ p₃) : IsRedeiPrimePair p₁ p₂ :=
  hp.1

/-- In an admissible Rédei prime triple $(p_1, p_2, p_3)$, $(p_1, p_3)$ is an admissible pair. -/
theorem pair_one_three (hp : IsRedeiPrimeTriple p₁ p₂ p₃) : IsRedeiPrimePair p₁ p₃ :=
  hp.2.1

/-- In an admissible Rédei prime triple $(p_1, p_2, p_3)$, $(p_2, p_3)$ is an admissible pair. -/
theorem pair_two_three (hp : IsRedeiPrimeTriple p₁ p₂ p₃) : IsRedeiPrimePair p₂ p₃ :=
  hp.2.2

/-- Admissibility of Rédei prime triples is symmetric under swapping $p_2$ and $p_3$. -/
theorem symm_23 (hp : IsRedeiPrimeTriple p₁ p₂ p₃) : IsRedeiPrimeTriple p₁ p₃ p₂ :=
  ⟨hp.pair_one_three, hp.pair_one_two, hp.pair_two_three.symm⟩

end IsRedeiPrimeTriple

/-- Concrete satisfiability witness for `IsRedeiPrimeTriple`: $(5, 29, 109)$ is an admissible
Rédei prime triple. -/
theorem isRedeiPrimeTriple_five_twentyNine_109 : IsRedeiPrimeTriple 5 29 109 := by
  have h5_109 : IsRedeiPrimePair 5 109 := by
    have hj : jacobiSym ((109 : ℕ) : ℤ) 5 = 1 := by
      rw [jacobiSym.mod_left ((109 : ℕ) : ℤ) 5]
      exact jacobiSym.sq_one' (a := 2) (b := 5) (by decide)
    exact (IsRedeiPrimePair.of_jacobiSym_left (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) hj).symm
  have h29_109 : IsRedeiPrimePair 29 109 := by
    have hj : jacobiSym ((109 : ℕ) : ℤ) 29 = 1 := by
      rw [jacobiSym.mod_left ((109 : ℕ) : ℤ) 29,
        show ((109 : ℕ) : ℤ) % (29 : ℕ) = (14 : ℤ) ^ 2 % (29 : ℕ) by decide,
        ← jacobiSym.mod_left ((14 : ℤ) ^ 2) 29]
      exact jacobiSym.sq_one' (by decide)
    exact (IsRedeiPrimePair.of_jacobiSym_left (by norm_num) (by norm_num) (by decide)
      (by decide) (by decide) hj).symm
  exact ⟨isRedeiPrimePair_five_twentyNine, h5_109, h29_109⟩

/-- Existential non-vacuity witness for `IsRedeiPrimeTriple`. -/
theorem exists_isRedeiPrimeTriple : ∃ p₁ p₂ p₃ : ℕ, IsRedeiPrimeTriple p₁ p₂ p₃ :=
  ⟨5, 29, 109, isRedeiPrimeTriple_five_twentyNine_109⟩

/-- Concrete non-tautology witness for `IsRedeiPrimeTriple`: $(5, 13, 29)$ is not an admissible
Rédei prime triple. -/
theorem not_isRedeiPrimeTriple_five_thirteen_twentyNine : ¬ IsRedeiPrimeTriple 5 13 29 :=
  fun h ↦ not_isRedeiPrimePair_five_thirteen h.pair_one_two

/-- Existential non-tautology witness for `IsRedeiPrimeTriple`. -/
theorem exists_not_isRedeiPrimeTriple : ∃ p₁ p₂ p₃ : ℕ, ¬ IsRedeiPrimeTriple p₁ p₂ p₃ :=
  ⟨5, 13, 29, not_isRedeiPrimeTriple_five_thirteen_twentyNine⟩

/-- The Rédei resultant $\Delta = x_2 y_3 - x_3 y_2$ of two integer coordinate pairs
$(x_2, y_2)$ and $(x_3, y_3)$. -/
@[expose]
def redeiResultant (x₂ y₂ x₃ y₃ : ℤ) : ℤ := x₂ * y₃ - x₃ * y₂

/-- Explicit formula for `PaperLib.NumberTheory.redeiResultant`. -/
theorem redeiResultant_def (x₂ y₂ x₃ y₃ : ℤ) :
    redeiResultant x₂ y₂ x₃ y₃ = x₂ * y₃ - x₃ * y₂ := rfl

/-- The Rédei resultant of identical coordinate pairs `(x, y)` and `(x, y)` vanishes. -/
@[simp, grind =]
theorem redeiResultant_self (x y : ℤ) : redeiResultant x y x y = 0 := sub_self _

/-- The Rédei resultant vanishes when the first coordinate pair is `(0, 0)`. -/
@[simp, grind =]
theorem redeiResultant_zero_left (x₃ y₃ : ℤ) : redeiResultant 0 0 x₃ y₃ = 0 := by
  simp [redeiResultant_def]

/-- The Rédei resultant vanishes when the second coordinate pair is `(0, 0)`. -/
@[simp, grind =]
theorem redeiResultant_zero_right (x₂ y₂ : ℤ) : redeiResultant x₂ y₂ 0 0 = 0 := by
  simp [redeiResultant_def]

/-- Skew-symmetry of `redeiResultant` under swapping $(x_2, y_2)$ and $(x_3, y_3)$. -/
theorem redeiResultant_swap (x₂ y₂ x₃ y₃ : ℤ) :
    redeiResultant x₃ y₃ x₂ y₂ = -redeiResultant x₂ y₂ x₃ y₃ := by
  rw [redeiResultant_def, redeiResultant_def]
  ring

/-- The Rédei half-resultant $\Delta_0 = x_2 (y_3 / 2) - x_3 (y_2 / 2)$ defined via Euclidean
division by $2$, equal to half of `redeiResultant` when $2 \mid y_2$ and $2 \mid y_3$. -/
@[expose]
def redeiHalfResultant (x₂ y₂ x₃ y₃ : ℤ) : ℤ := x₂ * (y₃ / 2) - x₃ * (y₂ / 2)

/-- Explicit formula for `PaperLib.NumberTheory.redeiHalfResultant`. -/
theorem redeiHalfResultant_def (x₂ y₂ x₃ y₃ : ℤ) :
    redeiHalfResultant x₂ y₂ x₃ y₃ = x₂ * (y₃ / 2) - x₃ * (y₂ / 2) := rfl

/-- The Rédei half-resultant of identical coordinate pairs `(x, y)` and `(x, y)` vanishes. -/
@[simp, grind =]
theorem redeiHalfResultant_self (x y : ℤ) : redeiHalfResultant x y x y = 0 := sub_self _

/-- The Rédei half-resultant vanishes when the first coordinate pair is `(0, 0)`. -/
@[simp, grind =]
theorem redeiHalfResultant_zero_left (x₃ y₃ : ℤ) : redeiHalfResultant 0 0 x₃ y₃ = 0 := by
  simp [redeiHalfResultant_def]

/-- The Rédei half-resultant vanishes when the second coordinate pair is `(0, 0)`. -/
@[simp, grind =]
theorem redeiHalfResultant_zero_right (x₂ y₂ : ℤ) : redeiHalfResultant x₂ y₂ 0 0 = 0 := by
  simp [redeiHalfResultant_def]

/-- Skew-symmetry of `redeiHalfResultant` under swapping $(x_2, y_2)$ and $(x_3, y_3)$. -/
theorem redeiHalfResultant_swap (x₂ y₂ x₃ y₃ : ℤ) :
    redeiHalfResultant x₃ y₃ x₂ y₂ = -redeiHalfResultant x₂ y₂ x₃ y₃ := by
  rw [redeiHalfResultant_def, redeiHalfResultant_def]
  ring

/-- When $2 \mid y_2$ and $2 \mid y_3$,
`redeiResultant x₂ y₂ x₃ y₃ = 2 * redeiHalfResultant x₂ y₂ x₃ y₃`. -/
theorem redeiResultant_eq_two_mul_half {x₂ y₂ x₃ y₃ : ℤ} (hy₂ : 2 ∣ y₂) (hy₃ : 2 ∣ y₃) :
    redeiResultant x₂ y₂ x₃ y₃ = 2 * redeiHalfResultant x₂ y₂ x₃ y₃ := by
  rw [redeiResultant_def, redeiHalfResultant_def]
  obtain ⟨u₂, rfl⟩ := hy₂
  obtain ⟨u₃, rfl⟩ := hy₃
  rw [Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  ring

/-- Elimination identity for two Rédei solutions $(x_2, y_2, w_2)$ of $(p_1, p_2)$ and
$(x_3, y_3, w_3)$ of $(p_1, p_3)$:
$(x_2 y_3 - x_3 y_2)(x_2 y_3 + x_3 y_2) = p_2 (w_2 y_3)^2 - p_3 (w_3 y_2)^2$. -/
theorem redeiResultant_mul_conj {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (h₂ : IsRedeiSolution p₁ p₂ x₂ y₂ w₂) (h₃ : IsRedeiSolution p₁ p₃ x₃ y₃ w₃) :
    redeiResultant x₂ y₂ x₃ y₃ * (x₂ * y₃ + x₃ * y₂) =
      p₂ * (w₂ * y₃) ^ 2 - p₃ * (w₃ * y₂) ^ 2 := by
  rw [redeiResultant_def]
  linear_combination y₃ ^ 2 * h₂.diophantine - y₂ ^ 2 * h₃.diophantine

/-- Half-coordinate elimination identity for two Rédei solutions $(x_2, y_2, w_2)$ of $(p_1, p_2)$
and $(x_3, y_3, w_3)$ of $(p_1, p_3)$. -/
theorem redeiHalfResultant_mul_conj {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (h₂ : IsRedeiSolution p₁ p₂ x₂ y₂ w₂) (h₃ : IsRedeiSolution p₁ p₃ x₃ y₃ w₃) :
    redeiHalfResultant x₂ y₂ x₃ y₃ * (x₂ * (y₃ / 2) + x₃ * (y₂ / 2)) =
      p₂ * (w₂ * (y₃ / 2)) ^ 2 - p₃ * (w₃ * (y₂ / 2)) ^ 2 := by
  have hmul := redeiResultant_mul_conj h₂ h₃
  rw [redeiResultant_eq_two_mul_half h₂.two_dvd_snd h₃.two_dvd_snd] at hmul
  have hy₂ := h₂.eq_two_mul_ediv_two
  have hy₃ := h₃.eq_two_mul_ediv_two
  have hsum : x₂ * y₃ + x₃ * y₂ = 2 * (x₂ * (y₃ / 2) + x₃ * (y₂ / 2)) := by
    linear_combination x₂ * hy₃ + x₃ * hy₂
  have hrhs : (p₂ : ℤ) * (w₂ * y₃) ^ 2 - p₃ * (w₃ * y₂) ^ 2 =
      4 * (p₂ * (w₂ * (y₃ / 2)) ^ 2 - p₃ * (w₃ * (y₂ / 2)) ^ 2) := by
    conv_lhs => rw [hy₂, hy₃]
    ring
  rw [hsum, hrhs] at hmul
  linarith

/-- For Rédei solutions $(x_2, y_2, w_2)$ of $(p_1, p_2)$ and $(x_3, y_3, w_3)$ of an admissible
pair $(p_1, p_3)$, $J(y_3 (x_2 y_3 - x_3 y_2) \mid p_3) =
J(x_2 (y_3 / 2) - x_3 (y_2 / 2) \mid p_3)$. -/
theorem jacobiSym_redeiResultant_eq_half {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (hp₃ : IsRedeiPrimePair p₁ p₃)
    (h₂ : IsRedeiSolution p₁ p₂ x₂ y₂ w₂) (h₃ : IsRedeiSolution p₁ p₃ x₃ y₃ w₃) :
    jacobiSym (y₃ * redeiResultant x₂ y₂ x₃ y₃) p₃ =
      jacobiSym (redeiHalfResultant x₂ y₂ x₃ y₃) p₃ := by
  have hprod : y₃ * redeiResultant x₂ y₂ x₃ y₃ =
      (2 : ℤ) ^ 2 * (y₃ / 2) * redeiHalfResultant x₂ y₂ x₃ y₃ := by
    rw [redeiResultant_eq_two_mul_half h₂.two_dvd_snd h₃.two_dvd_snd]
    linear_combination 2 * redeiHalfResultant x₂ y₂ x₃ y₃ * h₃.eq_two_mul_ediv_two
  rw [hprod, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.sq_one' hp₃.gcd_two_right,
    h₃.jacobiSym_half_snd_eq_one hp₃, one_mul, one_mul]

/-- $2$-adic parity reciprocity for the half-resultant: if $2$ divides
`redeiHalfResultant x₂ y₂ x₃ y₃`, then $J(2 \mid p_2) = J(2 \mid p_3)$. -/
theorem jacobiSym_two_eq_of_even_halfResultant {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (hp₂ : IsRedeiPrimePair p₁ p₂) (hp₃ : IsRedeiPrimePair p₁ p₃)
    (h₂ : IsRedeiSolution p₁ p₂ x₂ y₂ w₂) (h₃ : IsRedeiSolution p₁ p₃ x₃ y₃ w₃)
    (heven : 2 ∣ redeiHalfResultant x₂ y₂ x₃ y₃) :
    jacobiSym 2 p₂ = jacobiSym 2 p₃ := by
  rw [redeiHalfResultant_def] at heven
  have hx₂ : x₂ = 2 * (x₂ / 2) + 1 := by have := h₂.odd_fst; omega
  have hx₃ : x₃ = 2 * (x₃ / 2) + 1 := by have := h₃.odd_fst; omega
  obtain ⟨m, hm⟩ := heven
  have hu_diff : y₃ / 2 - y₂ / 2 = 2 * (m - (x₂ / 2) * (y₃ / 2) + (x₃ / 2) * (y₂ / 2)) := by
    linear_combination hm - (y₃ / 2) * hx₂ + (y₂ / 2) * hx₃
  have hy₂ := h₂.eq_two_mul_ediv_two
  have hy₃ := h₃.eq_two_mul_ediv_two
  have hm2 := h₂.snd_prime_mod_eight hp₂
  have hm3 := h₃.snd_prime_mod_eight hp₃
  have hpmod8 : p₂ % 8 = p₃ % 8 := by zify; omega
  rw [jacobiSym.at_two hp₂.odd_right, jacobiSym.at_two hp₃.odd_right,
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight]
  have hp2_mod2 : p₂ % 2 = 1 := by have := hp₂.mod_four_right; omega
  have hp3_mod2 : p₃ % 2 = 1 := by have := hp₃.mod_four_right; omega
  simp [hp2_mod2, hp3_mod2, hpmod8]

/-- For any admissible Rédei prime triple $(p_1, p_2, p_3)$ and any Rédei solutions
$(x_2, y_2, w_2)$ for $(p_1, p_2)$ and $(x_3, y_3, w_3)$ for $(p_1, p_3)$, the half-resultant
`redeiHalfResultant x₂ y₂ x₃ y₃` is nonzero. -/
theorem redeiHalfResultant_ne_zero {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (hp : IsRedeiPrimeTriple p₁ p₂ p₃)
    (h₂ : IsRedeiSolution p₁ p₂ x₂ y₂ w₂) (h₃ : IsRedeiSolution p₁ p₃ x₃ y₃ w₃) :
    redeiHalfResultant x₂ y₂ x₃ y₃ ≠ 0 := by
  intro h0
  -- Step 1: $\Delta_0 = 0$ yields $p_2 |w_2 y_3|^2 = p_3 |w_3 y_2|^2$ with $w_2 y_3 \ne 0$.
  have hmul := redeiResultant_mul_conj h₂ h₃
  rw [redeiResultant_eq_two_mul_half h₂.two_dvd_snd h₃.two_dvd_snd, h0, mul_zero, zero_mul] at hmul
  have ha : w₂ * y₃ ≠ 0 :=
    mul_ne_zero (by have := h₂.odd_third; omega) (h₃.snd_ne_zero hp.pair_one_three)
  have hnat : p₂ * (w₂ * y₃).natAbs ^ 2 = p₃ * (w₃ * y₂).natAbs ^ 2 := by
    zify; rw [sq_abs, sq_abs]; linarith
  -- Step 2: Divide by $g = \gcd(|w_2 y_3|, |w_3 y_2|)$ for coprime $u, v$ with $p_2 u^2 = p_3 v^2$.
  let g := Nat.gcd (w₂ * y₃).natAbs (w₃ * y₂).natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left (w₂ * y₃).natAbs (w₃ * y₂).natAbs
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right (w₂ * y₃).natAbs (w₃ * y₂).natAbs
  have hcop : Nat.Coprime u v := Nat.eq_of_mul_eq_mul_left hg_pos (by
    rw [← Nat.gcd_mul_left, ← hu, ← hv, mul_one])
  have huv : p₂ * u ^ 2 = p₃ * v ^ 2 := Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) (by
    calc g ^ 2 * (p₂ * u ^ 2) = p₂ * (g * u) ^ 2 := by ring
      _ = p₃ * (g * v) ^ 2 := by rw [← hu, ← hv, hnat]
      _ = g ^ 2 * (p₃ * v ^ 2) := by ring)
  -- Step 3: Since $p_2 \ne p_3$ are prime, $p_2 \mid v$ and $p_2 \mid u$, contradicting `hcop`.
  have hp₂ := hp.pair_two_three.prime_left
  have hp₃ := hp.pair_two_three.prime_right
  have hp2_v2 : p₂ ∣ v ^ 2 := (hp₂.dvd_mul.mp ⟨u ^ 2, huv.symm⟩).resolve_left fun h ↦
    hp.pair_two_three.ne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₃).mp h)
  obtain ⟨k, rfl⟩ := hp₂.dvd_of_dvd_pow hp2_v2
  have hp2_u2 : p₂ ∣ u ^ 2 := ⟨p₃ * k ^ 2, Nat.eq_of_mul_eq_mul_left hp₂.pos (by
    linear_combination huv)⟩
  exact hp₂.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hp₂.dvd_of_dvd_pow hp2_u2) ⟨k, rfl⟩)

end RedeiTriplesAndResultant

section CompatibleSolutionsAndTripleSymbol

/-- Two Rédei solutions $(x_2, y_2, w_2)$ for $(p_1, p_2)$ and $(x_3, y_3, w_3)$ for $(p_1, p_3)$
form a compatible pair if every odd natural divisor $b$ of `redeiHalfResultant x₂ y₂ x₃ y₃` is
coprime to $p_2 |w_2| |y_3 / 2|$ and to $p_3 |w_3| |y_2 / 2|$. -/
@[expose]
def IsCompatibleRedeiTripleSolutions (p₁ p₂ p₃ : ℕ) (x₂ y₂ w₂ x₃ y₃ w₃ : ℤ) : Prop :=
  IsRedeiSolution p₁ p₂ x₂ y₂ w₂ ∧
    IsRedeiSolution p₁ p₃ x₃ y₃ w₃ ∧
    ∀ b : ℕ, Odd b → (b : ℤ) ∣ redeiHalfResultant x₂ y₂ x₃ y₃ →
      Nat.Coprime b (p₂ * w₂.natAbs * (y₃ / 2).natAbs) ∧
      Nat.Coprime b (p₃ * w₃.natAbs * (y₂ / 2).natAbs)

/-- Defining characterization of `PaperLib.NumberTheory.IsCompatibleRedeiTripleSolutions`. -/
theorem isCompatibleRedeiTripleSolutions_iff {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ} :
    IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃ ↔
      IsRedeiSolution p₁ p₂ x₂ y₂ w₂ ∧ IsRedeiSolution p₁ p₃ x₃ y₃ w₃ ∧
        ∀ b : ℕ, Odd b → (b : ℤ) ∣ redeiHalfResultant x₂ y₂ x₃ y₃ →
          Nat.Coprime b (p₂ * w₂.natAbs * (y₃ / 2).natAbs) ∧
          Nat.Coprime b (p₃ * w₃.natAbs * (y₂ / 2).natAbs) := Iff.rfl

namespace IsCompatibleRedeiTripleSolutions

variable {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}

/-- The left coordinate triple $(x_2, y_2, w_2)$ is a Rédei solution for $(p_1, p_2)$. -/
theorem sol_left (h : IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃) :
    IsRedeiSolution p₁ p₂ x₂ y₂ w₂ :=
  h.1

/-- The right coordinate triple $(x_3, y_3, w_3)$ is a Rédei solution for $(p_1, p_3)$. -/
theorem sol_right (h : IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃) :
    IsRedeiSolution p₁ p₃ x₃ y₃ w₃ :=
  h.2.1

/-- Any odd natural divisor $b$ of the half-resultant is coprime to both
$p_2 |w_2| |y_3 / 2|$ and $p_3 |w_3| |y_2 / 2|$. -/
theorem coprime_odd_dvd (h : IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃)
    {b : ℕ} (hb : Odd b) (hdvd : (b : ℤ) ∣ redeiHalfResultant x₂ y₂ x₃ y₃) :
    Nat.Coprime b (p₂ * w₂.natAbs * (y₃ / 2).natAbs) ∧
      Nat.Coprime b (p₃ * w₃.natAbs * (y₂ / 2).natAbs) :=
  h.2.2 b hb hdvd

/-- Compatibility of Rédei solutions is symmetric under swapping the $(p_2, x_2, y_2, w_2)$ and
$(p_3, x_3, y_3, w_3)$ components. -/
theorem symm (h : IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃) :
    IsCompatibleRedeiTripleSolutions p₁ p₃ p₂ x₃ y₃ w₃ x₂ y₂ w₂ := by
  refine ⟨h.sol_right, h.sol_left, fun b hb hdvd ↦ ?_⟩
  rw [redeiHalfResultant_swap, dvd_neg] at hdvd
  exact (h.coprime_odd_dvd hb hdvd).symm

end IsCompatibleRedeiTripleSolutions

/-- Concrete satisfiability witness for `IsCompatibleRedeiTripleSolutions`:
$((23, -10, 1), (-17, 6, 1))$ for $(5, 29, 109)$. -/
theorem isCompatibleRedeiTripleSolutions_five_twentyNine_109 :
    IsCompatibleRedeiTripleSolutions 5 29 109 23 (-10) 1 (-17) 6 1 := by
  refine ⟨⟨by decide, by decide, ⟨-5, by decide⟩, by decide⟩,
    ⟨by decide, by decide, ⟨3, by decide⟩, by decide⟩, fun b hb hdvd ↦ ?_⟩
  have hdvd2 : b ∣ 2 ^ 4 := Int.natCast_dvd.mp hdvd
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2 with ⟨_ | i, _, rfl⟩
  · exact ⟨Nat.coprime_one_left _, Nat.coprime_one_left _⟩
  · exfalso
    rw [Nat.odd_iff, pow_succ', Nat.mul_mod_right] at hb
    omega

/-- Existential non-vacuity witness for `IsCompatibleRedeiTripleSolutions`. -/
theorem exists_isCompatibleRedeiTripleSolutions :
    ∃ p₁ p₂ p₃ : ℕ, ∃ x₂ y₂ w₂ x₃ y₃ w₃ : ℤ,
      IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃ :=
  ⟨5, 29, 109, 23, -10, 1, -17, 6, 1, isCompatibleRedeiTripleSolutions_five_twentyNine_109⟩

/-- Concrete non-tautology witness for `IsCompatibleRedeiTripleSolutions`: all-zero coordinates
do not form compatible Rédei solutions. -/
theorem not_isCompatibleRedeiTripleSolutions_zero (p₁ p₂ p₃ : ℕ) :
    ¬ IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ 0 0 0 0 0 0 :=
  fun h ↦ not_isRedeiSolution_zero p₁ p₂ h.sol_left

/-- Existential non-tautology witness for `IsCompatibleRedeiTripleSolutions`. -/
theorem exists_not_isCompatibleRedeiTripleSolutions (p₁ p₂ p₃ : ℕ) :
    ∃ x₂ y₂ w₂ x₃ y₃ w₃ : ℤ, ¬ IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃ :=
  ⟨0, 0, 0, 0, 0, 0, not_isCompatibleRedeiTripleSolutions_zero p₁ p₂ p₃⟩

/-- Quadratic reciprocity symmetry for the Rédei resultant: for any admissible Rédei prime triple
$(p_1, p_2, p_3)$ and compatible Rédei solutions $(x_2, y_2, w_2)$ for $(p_1, p_2)$ and
$(x_3, y_3, w_3)$ for $(p_1, p_3)$,
$J(y_3 (x_2 y_3 - x_3 y_2) \mid p_3) = J(y_2 (x_3 y_2 - x_2 y_3) \mid p_2)$. -/
theorem jacobiSym_redeiResultant_symm {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (hp : IsRedeiPrimeTriple p₁ p₂ p₃)
    (h : IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃) :
    jacobiSym (y₃ * redeiResultant x₂ y₂ x₃ y₃) p₃ =
      jacobiSym (y₂ * redeiResultant x₃ y₃ x₂ y₂) p₂ := by
  rcases h with ⟨h₂, h₃, hcop⟩
  -- Step 1: Reduce both sides to Jacobi symbols of $\pm \Delta_0$ and factor $|\Delta_0| = 2^k b$.
  have hne : redeiHalfResultant x₂ y₂ x₃ y₃ ≠ 0 := redeiHalfResultant_ne_zero hp h₂ h₃
  rw [jacobiSym_redeiResultant_eq_half hp.pair_one_three h₂ h₃,
    jacobiSym_redeiResultant_eq_half hp.pair_one_two h₃ h₂,
    redeiHalfResultant_swap x₂ y₂ x₃ y₃]
  set Δ₀ := redeiHalfResultant x₂ y₂ x₃ y₃
  obtain ⟨k, b, hb_odd, hΔ_abs⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hne)
  have hb_dvd : (b : ℤ) ∣ Δ₀ := Int.natCast_dvd.mpr ⟨2 ^ k, by rw [hΔ_abs, mul_comm]⟩
  obtain ⟨hcop2, hcop3⟩ := hcop b hb_odd hb_dvd
  -- Step 2: Match odd parts $J(b \mid p_3) = J(b \mid p_2)$ via the elimination identity mod $b$.
  have hmod_b : (p₂ : ℤ) * (w₂ * (y₃ / 2)) ^ 2 ≡
      (p₃ : ℤ) * (w₃ * (y₂ / 2)) ^ 2 [ZMOD (b : ℤ)] := by
    obtain ⟨c, hc⟩ := hb_dvd
    refine Int.modEq_iff_dvd.mpr ⟨-c * (x₂ * (y₃ / 2) + x₃ * (y₂ / 2)), ?_⟩
    linear_combination redeiHalfResultant_mul_conj h₂ h₃ - (x₂ * (y₃ / 2) + x₃ * (y₂ / 2)) * hc
  have hj_prod : jacobiSym ((p₂ : ℤ) * (w₂ * (y₃ / 2)) ^ 2) b =
      jacobiSym ((p₃ : ℤ) * (w₃ * (y₂ / 2)) ^ 2) b := by
    rw [jacobiSym.mod_left ((p₂ : ℤ) * (w₂ * (y₃ / 2)) ^ 2) b,
      jacobiSym.mod_left ((p₃ : ℤ) * (w₃ * (y₂ / 2)) ^ 2) b, hmod_b]
  have hgcd2 : (w₂ * (y₃ / 2)).gcd b = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_mul]
    rw [mul_assoc] at hcop2
    exact (Nat.Coprime.coprime_mul_left_right hcop2).symm
  have hgcd3 : (w₃ * (y₂ / 2)).gcd b = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_mul]
    rw [mul_assoc] at hcop3
    exact (Nat.Coprime.coprime_mul_left_right hcop3).symm
  rw [jacobiSym.mul_left, jacobiSym.sq_one' hgcd2, mul_one,
    jacobiSym.mul_left, jacobiSym.sq_one' hgcd3, mul_one] at hj_prod
  have hjac_b : jacobiSym (b : ℤ) p₃ = jacobiSym (b : ℤ) p₂ := by
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp.pair_one_three.mod_four_right hb_odd,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp.pair_one_two.mod_four_right hb_odd, hj_prod]
  -- Step 3: Match dyadic parts $J(2^k \mid p_3) = J(2^k \mid p_2)$ and combine.
  have hjac_2k : jacobiSym ((2 : ℤ) ^ k) p₃ = jacobiSym ((2 : ℤ) ^ k) p₂ := by
    rcases k with _ | k
    · simp
    · rw [jacobiSym.pow_left, jacobiSym.pow_left,
        jacobiSym_two_eq_of_even_halfResultant hp.pair_one_two hp.pair_one_three h₂ h₃
          (Int.natCast_dvd.mpr ⟨2 ^ k * b, by rw [hΔ_abs, pow_succ', mul_assoc]⟩)]
  rw [← jacobiSym_natAbs_of_emod_four_eq_one hp.pair_one_three.mod_four_right Δ₀,
    ← jacobiSym_natAbs_of_emod_four_eq_one hp.pair_one_two.mod_four_right (-Δ₀), Int.natAbs_neg,
    hΔ_abs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.mul_left,
    hjac_2k, hjac_b]

private lemma isUnit_intCast_zmod {n : ℕ} {y : ℤ} (h : y.gcd n = 1) :
    IsUnit (Int.cast (R := ZMod n) y) :=
  isCoprime_zero_right.mp (by
    simpa using (Int.isCoprime_iff_gcd_eq_one.mpr h).map (Int.castRingHom (ZMod n)))

/-- The modular ratio $-(x_3 : \mathrm{ZMod}\,p_3) \cdot (y_3 : \mathrm{ZMod}\,p_3)^{-1}$ in
`ZMod p₃`, which represents $\sqrt{p_1} \bmod \mathfrak{p}_3$ at the prime ideal
$\mathfrak{p}_3 = (p_3, x_3 + y_3 \sqrt{p_1})$ when $(x_3, y_3, w_3)$ is a Rédei solution for an
admissible pair $(p_1, p_3)$. -/
@[expose]
def redeiModSqrt (p₃ : ℕ) (x₃ y₃ : ℤ) : ZMod p₃ := -(x₃ : ZMod p₃) * (y₃ : ZMod p₃)⁻¹

/-- Explicit formula for `PaperLib.NumberTheory.redeiModSqrt`. -/
theorem redeiModSqrt_def (p₃ : ℕ) (x₃ y₃ : ℤ) :
    redeiModSqrt p₃ x₃ y₃ = -(x₃ : ZMod p₃) * (y₃ : ZMod p₃)⁻¹ := rfl

/-- When `x₃ = 0`, `redeiModSqrt p₃ 0 y₃` vanishes in `ZMod p₃`. -/
@[simp, grind =]
theorem redeiModSqrt_zero_left (p₃ : ℕ) (y₃ : ℤ) : redeiModSqrt p₃ 0 y₃ = 0 := by
  simp [redeiModSqrt_def]

/-- Negating `x₃` negates `redeiModSqrt p₃ x₃ y₃` in `ZMod p₃`. -/
@[simp, grind =]
theorem redeiModSqrt_neg_left (p₃ : ℕ) (x₃ y₃ : ℤ) :
    redeiModSqrt p₃ (-x₃) y₃ = -redeiModSqrt p₃ x₃ y₃ := by
  simp [redeiModSqrt_def]

/-- For any Rédei solution $(x_3, y_3, w_3)$ of an admissible pair $(p_1, p_3)$,
`redeiModSqrt p₃ x₃ y₃` in `ZMod p₃` squares to `(p₁ : ZMod p₃)`. -/
theorem redeiModSqrt_sq {p₁ p₃ : ℕ} {x₃ y₃ w₃ : ℤ}
    (hp₃ : IsRedeiPrimePair p₁ p₃) (h₃ : IsRedeiSolution p₁ p₃ x₃ y₃ w₃) :
    (redeiModSqrt p₃ x₃ y₃) ^ 2 = (p₁ : ZMod p₃) := by
  have hu := ZMod.mul_inv_of_unit (y₃ : ZMod p₃) (isUnit_intCast_zmod (h₃.gcd_snd_right hp₃))
  have hc : (x₃ : ZMod p₃) ^ 2 - (p₁ : ZMod p₃) * (y₃ : ZMod p₃) ^ 2 = 0 := by
    have h0 := congrArg (Int.cast : ℤ → ZMod p₃) h₃.diophantine
    push_cast at h0
    simpa [ZMod.natCast_self] using h0
  rw [redeiModSqrt_def]
  linear_combination ((y₃ : ZMod p₃)⁻¹) ^ 2 * hc +
    (p₁ : ZMod p₃) * ((y₃ : ZMod p₃) * (y₃ : ZMod p₃)⁻¹ + 1) * hu

/-- The modular linear combination $(x_2 : \mathrm{ZMod}\,p_3) +
(y_2 : \mathrm{ZMod}\,p_3) \cdot \mathrm{redeiModSqrt}\,p_3\,x_3\,y_3$ in `ZMod p₃`, representing
the reduction of the Rédei element $x_2 + y_2 \sqrt{p_1}$ modulo $\mathfrak{p}_3$ when
$(x_3, y_3, w_3)$ is a Rédei solution for an admissible pair $(p_1, p_3)$. -/
@[expose]
def redeiThetaMod (p₃ : ℕ) (x₂ y₂ x₃ y₃ : ℤ) : ZMod p₃ :=
  (x₂ : ZMod p₃) + (y₂ : ZMod p₃) * redeiModSqrt p₃ x₃ y₃

/-- Explicit formula for `PaperLib.NumberTheory.redeiThetaMod`. -/
theorem redeiThetaMod_def (p₃ : ℕ) (x₂ y₂ x₃ y₃ : ℤ) :
    redeiThetaMod p₃ x₂ y₂ x₃ y₃ =
      (x₂ : ZMod p₃) + (y₂ : ZMod p₃) * redeiModSqrt p₃ x₃ y₃ := rfl

/-- When `y₂ = 0`, `redeiThetaMod p₃ x₂ 0 x₃ y₃` reduces to `(x₂ : ZMod p₃)`. -/
@[simp, grind =]
theorem redeiThetaMod_zero_snd (p₃ : ℕ) (x₂ x₃ y₃ : ℤ) :
    redeiThetaMod p₃ x₂ 0 x₃ y₃ = x₂ := by
  simp [redeiThetaMod_def]

/-- When `x₃ = 0`, `redeiThetaMod p₃ x₂ y₂ 0 y₃` reduces to `(x₂ : ZMod p₃)`. -/
@[simp, grind =]
theorem redeiThetaMod_zero_third (p₃ : ℕ) (x₂ y₂ y₃ : ℤ) :
    redeiThetaMod p₃ x₂ y₂ 0 y₃ = x₂ := by
  simp [redeiThetaMod_def]

/-- When $\gcd(y_3, p_3) = 1$, multiplying `redeiThetaMod p₃ x₂ y₂ x₃ y₃` by `(y₃ : ZMod p₃) ^ 2`
clears the denominator to yield `y₃ * (x₂ * y₃ - x₃ * y₂)` in `ZMod p₃`. -/
theorem sq_mul_redeiThetaMod {p₃ : ℕ} (x₂ y₂ : ℤ) {x₃ y₃ : ℤ} (hy₃ : y₃.gcd p₃ = 1) :
    (y₃ : ZMod p₃) ^ 2 * redeiThetaMod p₃ x₂ y₂ x₃ y₃ =
      ((y₃ * (x₂ * y₃ - x₃ * y₂) : ℤ) : ZMod p₃) := by
  have hu := ZMod.mul_inv_of_unit (y₃ : ZMod p₃) (isUnit_intCast_zmod hy₃)
  rw [redeiThetaMod_def, redeiModSqrt_def]
  push_cast
  linear_combination -(y₃ : ZMod p₃) * (x₃ : ZMod p₃) * (y₂ : ZMod p₃) * hu

/-- The Rédei–Amano triple quadratic residue symbol expression
`jacobiSym (redeiThetaMod p₃ x₂ y₂ x₃ y₃).val p₃`, which evaluates
$[(p_1), (p_2), (p_3)]_2$ when $(p_1, p_2, p_3)$ is an admissible Rédei prime triple with
compatible solutions $(x_2, y_2, w_2)$ and $(x_3, y_3, w_3)$. -/
@[expose]
def tripleQuadraticSymbol (p₃ : ℕ) (x₂ y₂ x₃ y₃ : ℤ) : ℤ :=
  jacobiSym (redeiThetaMod p₃ x₂ y₂ x₃ y₃).val p₃

/-- Explicit formula for `PaperLib.NumberTheory.tripleQuadraticSymbol`. -/
theorem tripleQuadraticSymbol_def (p₃ : ℕ) (x₂ y₂ x₃ y₃ : ℤ) :
    tripleQuadraticSymbol p₃ x₂ y₂ x₃ y₃ =
      jacobiSym (redeiThetaMod p₃ x₂ y₂ x₃ y₃).val p₃ := rfl

/-- At modulus `1`, `tripleQuadraticSymbol 1 x₂ y₂ x₃ y₃` equals `1`. -/
@[simp, grind =]
theorem tripleQuadraticSymbol_one (x₂ y₂ x₃ y₃ : ℤ) :
    tripleQuadraticSymbol 1 x₂ y₂ x₃ y₃ = 1 := by
  simp [tripleQuadraticSymbol_def]

/-- Expression of `tripleQuadraticSymbol` in terms of `redeiResultant` for any Rédei solution
$(x_3, y_3, w_3)$ of an admissible prime pair $(p_1, p_3)$. -/
theorem tripleQuadraticSymbol_eq_jacobiSym_redeiResultant {p₁ p₃ : ℕ} (x₂ y₂ : ℤ)
    {x₃ y₃ w₃ : ℤ} (hp₃ : IsRedeiPrimePair p₁ p₃) (h₃ : IsRedeiSolution p₁ p₃ x₃ y₃ w₃) :
    tripleQuadraticSymbol p₃ x₂ y₂ x₃ y₃ = jacobiSym (y₃ * redeiResultant x₂ y₂ x₃ y₃) p₃ := by
  have hy₃ : y₃.gcd p₃ = 1 := h₃.gcd_snd_right hp₃
  have : NeZero p₃ := ⟨hp₃.prime_right.ne_zero⟩
  rw [tripleQuadraticSymbol_def, redeiResultant_def]
  set θ := redeiThetaMod p₃ x₂ y₂ x₃ y₃
  have hmod : (y₃ ^ 2 * (θ.val : ℤ)) % (p₃ : ℤ) = (y₃ * (x₂ * y₃ - x₃ * y₂)) % (p₃ : ℤ) := by
    rw [← Int.ModEq, ← ZMod.intCast_eq_intCast_iff]
    simpa [ZMod.natCast_zmod_val] using sq_mul_redeiThetaMod x₂ y₂ hy₃
  rw [← one_mul (jacobiSym (θ.val : ℤ) p₃), ← jacobiSym.sq_one' hy₃, ← jacobiSym.mul_left,
    jacobiSym.mod_left, jacobiSym.mod_left (y₃ * (x₂ * y₃ - x₃ * y₂)), hmod]

/-- Expression of `tripleQuadraticSymbol` as the Kronecker symbol `TauCeti.kroneckerSym` of
`redeiHalfResultant` modulo $p_3$ for Rédei solutions over $(p_1, p_2)$ and an admissible pair
$(p_1, p_3)$. -/
theorem tripleQuadraticSymbol_eq_kroneckerSym_halfResultant {p₁ p₂ p₃ : ℕ}
    {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ} (hp₃ : IsRedeiPrimePair p₁ p₃)
    (h₂ : IsRedeiSolution p₁ p₂ x₂ y₂ w₂) (h₃ : IsRedeiSolution p₁ p₃ x₃ y₃ w₃) :
    tripleQuadraticSymbol p₃ x₂ y₂ x₃ y₃ =
      TauCeti.kroneckerSym (redeiHalfResultant x₂ y₂ x₃ y₃) p₃ := by
  rw [tripleQuadraticSymbol_eq_jacobiSym_redeiResultant x₂ y₂ hp₃ h₃,
    jacobiSym_redeiResultant_eq_half hp₃ h₂ h₃, TauCeti.kroneckerSym_eq_jacobiSym _ hp₃.odd_right]

/-- For an admissible Rédei prime triple $(p_1, p_2, p_3)$ and compatible Rédei solutions
$(x_2, y_2, w_2)$ of $(p_1, p_2)$ and $(x_3, y_3, w_3)$ of $(p_1, p_3)$,
`tripleQuadraticSymbol p₃ x₂ y₂ x₃ y₃` takes values in $\{1, -1\}$. -/
theorem tripleQuadraticSymbol_mem_pair {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (hp : IsRedeiPrimeTriple p₁ p₂ p₃)
    (h : IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃) :
    tripleQuadraticSymbol p₃ x₂ y₂ x₃ y₃ = 1 ∨ tripleQuadraticSymbol p₃ x₂ y₂ x₃ y₃ = -1 := by
  rcases h with ⟨h₂, h₃, hcop⟩
  have hne : redeiHalfResultant x₂ y₂ x₃ y₃ ≠ 0 := redeiHalfResultant_ne_zero hp h₂ h₃
  rw [tripleQuadraticSymbol_eq_jacobiSym_redeiResultant x₂ y₂ hp.pair_one_three h₃,
    jacobiSym_redeiResultant_eq_half hp.pair_one_three h₂ h₃]
  set Δ₀ := redeiHalfResultant x₂ y₂ x₃ y₃
  obtain ⟨k, b, hb_odd, hΔ_abs⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hne)
  have hb_dvd : (b : ℤ) ∣ Δ₀ := Int.natCast_dvd.mpr ⟨2 ^ k, by rw [hΔ_abs, mul_comm]⟩
  have hcop_bp3 : Nat.Coprime b p₃ := Nat.Coprime.coprime_mul_right_right
    (Nat.Coprime.coprime_mul_right_right (hcop b hb_odd hb_dvd).2)
  have hcop2 : Nat.Coprime (2 ^ k) p₃ := Nat.Coprime.pow_left k
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := hp.pair_one_three.mod_four_right; omega))
  have hgcd : Δ₀.gcd p₃ = 1 := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, hΔ_abs]
    exact hcop2.mul_left hcop_bp3
  rcases jacobiSym.trichotomy Δ₀ p₃ with h0 | h1 | hm1
  · exact False.elim ((jacobiSym.eq_zero_iff.mp h0).2 hgcd)
  · exact Or.inl h1
  · exact Or.inr hm1

/-- For an admissible Rédei prime triple and compatible Rédei solutions, the square of
`tripleQuadraticSymbol` equals $1$. -/
theorem tripleQuadraticSymbol_sq {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (hp : IsRedeiPrimeTriple p₁ p₂ p₃)
    (h : IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃) :
    tripleQuadraticSymbol p₃ x₂ y₂ x₃ y₃ ^ 2 = 1 :=
  sq_eq_one_iff.mpr (tripleQuadraticSymbol_mem_pair hp h)

/-- **Rédei's Reciprocity Theorem**: for any admissible Rédei prime triple $(p_1, p_2, p_3)$ and
any compatible pair of Rédei solutions $(x_2, y_2, w_2)$ for $(p_1, p_2)$ and $(x_3, y_3, w_3)$ for
$(p_1, p_3)$, $[(p_1), (p_2), (p_3)]_2 = [(p_1), (p_3), (p_2)]_2$. -/
theorem tripleQuadraticSymbol_symm_23 {p₁ p₂ p₃ : ℕ} {x₂ y₂ w₂ x₃ y₃ w₃ : ℤ}
    (hp : IsRedeiPrimeTriple p₁ p₂ p₃)
    (h : IsCompatibleRedeiTripleSolutions p₁ p₂ p₃ x₂ y₂ w₂ x₃ y₃ w₃) :
    tripleQuadraticSymbol p₃ x₂ y₂ x₃ y₃ = tripleQuadraticSymbol p₂ x₃ y₃ x₂ y₂ := by
  rw [tripleQuadraticSymbol_eq_jacobiSym_redeiResultant x₂ y₂ hp.pair_one_three h.sol_right,
    tripleQuadraticSymbol_eq_jacobiSym_redeiResultant x₃ y₃ hp.pair_one_two h.sol_left]
  exact jacobiSym_redeiResultant_symm hp h

end CompatibleSolutionsAndTripleSymbol

end PaperLib.NumberTheory
