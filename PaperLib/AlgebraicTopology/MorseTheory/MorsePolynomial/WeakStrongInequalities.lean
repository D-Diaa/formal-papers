/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints

import TauCeti.Algebra.Polynomial.AlternatingSum
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import TauCeti.Geometry.Manifold.Morse.Inequalities
import TauCeti.Geometry.Manifold.Morse.Sphere.Basic

/-!
# Morse Polynomials, Strong and Weak Morse Inequalities, and the Lacunary Principle

This module develops a unified algebraic and geometric theory of Morse polynomials and Poincaré
polynomials over `ℕ[X]` and `ℤ[X]`, extending the canonical `TauCeti` singular homology and
Morse-theoretic infrastructure under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicTopology.MorsePoly.morsePolynomial`: the degree-`n` Morse polynomial
  `∑ i ≤ n, c i · X ^ i` in `ℕ[X]` associated with a sequence of critical counts `c : ℕ → ℕ`.
* `PaperLib.AlgebraicTopology.MorsePoly.poincarePolynomial`: the degree-`n` Poincaré polynomial
  `∑ i ≤ n, b i · X ^ i` in `ℕ[X]` associated with a sequence of Betti numbers `b : ℕ → ℕ`.
* `PaperLib.AlgebraicTopology.MorsePoly.eulerCharacteristic`: the alternating sum
  `∑ i ≤ n, (-1) ^ i * b i` in `ℤ`.
* `PaperLib.AlgebraicTopology.MorsePoly.manifoldMorsePolynomial`: the Morse polynomial of a
  function `f` on a smooth manifold `M`, encoding critical point counts by Morse index up to
  `dim M`.
* `PaperLib.AlgebraicTopology.MorsePoly.manifoldPoincarePolynomial`: the Poincaré polynomial of a
  topological space `M` with coefficients in a division ring `k`.

## Main results

* `PaperLib.AlgebraicTopology.MorsePoly.triple_poincare_subadditive_polynomial`,
  `PaperLib.AlgebraicTopology.MorsePoly.filtration_poincare_subadditive_polynomial`, and
  `PaperLib.AlgebraicTopology.MorsePoly.filtration_handle_morse_polynomial`: subadditivity of
  Poincaré polynomials across exact singular-homology triangles of topological triples and filtered
  pairs `(A_{j+1}, A_j)`, with quotient polynomial coefficients given explicitly by ranks of
  connecting homomorphisms `δ`.
* `PaperLib.AlgebraicTopology.MorsePoly.strong_morse_polynomial_factorization` and
  `PaperLib.AlgebraicTopology.MorsePoly.strong_morse_polynomial_factorization_int`: the **Strong
  Morse Polynomial Identity** `M_f(t) = P_M(t) + (1 + t) Q(t)` with `Q ∈ ℕ[X]` for any Morse
  function on a compact boundaryless smooth manifold `M`.
* `PaperLib.AlgebraicTopology.MorsePoly.strong_morse_alternating_le`: all **Strong Alternating
  Morse Inequalities** `∑_{j ≤ m} (-1)^{m - j} b_j ≤ ∑_{j ≤ m} (-1)^{m - j} c_j`.
* `PaperLib.AlgebraicTopology.MorsePoly.weak_morse_betti_le` and
  `PaperLib.AlgebraicTopology.MorsePoly.weak_morse_total_betti_le`: the **Weak Morse
  Inequalities** `b_j ≤ c_j` and `∑_{j ≤ n} b_j ≤ totalCriticalCount`.
* `PaperLib.AlgebraicTopology.MorsePoly.morse_alternating_euler_eq`: the exact **Morse–Euler
  Identity** `∑ (-1)^j c_j = χ(M)` obtained by evaluating at `t = -1`.
* `PaperLib.AlgebraicTopology.MorsePoly.morse_lacunary_even_collapse`: **Morse's Lacunary
  Principle** (`Q = 0` and `b_j = c_j` identically whenever no two critical indices differ by `1`,
  in particular when all critical indices are even).
* `PaperLib.AlgebraicTopology.MorsePoly.reeb_two_criticalPts_betti`: **Reeb's two-critical-point
  Betti corollary** showing that a compact boundaryless manifold of positive dimension carrying a
  Morse function with exactly two critical points has the Betti numbers and Poincaré polynomial of
  `S^d`.

## References

* J. Milnor, *Morse Theory* (1963), Princeton University Press, Section 5 (Annals of Mathematics
  Studies 51), ISBN 0-691-08008-9.
* R. Bott, *Lectures on Morse theory, old and new* (1982), Bulletin of the American Mathematical
  Society 7, 331--358, Section 1.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Sections 2.1--2.2, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

morse theory, morse polynomial, poincare polynomial, morse inequalities, lacunary principle
-/

open CategoryTheory Module Polynomial
open scoped ContDiff Manifold Polynomial

universe u v

public section

noncomputable section

namespace PaperLib.AlgebraicTopology.MorsePoly

/-! ### 1. Morse Polynomials, Poincaré Polynomials, and Euler Characteristic -/

section PolynomialDefs

/-- The degree-`n` Morse polynomial `∑_{i=0}^n c_i X^i` in `ℕ[X]` attached to critical counts
`c : ℕ → ℕ`. -/
def morsePolynomial (c : ℕ → ℕ) (n : ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (c i)

/-- The degree-`n` Poincaré polynomial `∑_{i=0}^n b_i X^i` in `ℕ[X]` attached to Betti numbers
`b : ℕ → ℕ`. -/
def poincarePolynomial (b : ℕ → ℕ) (n : ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (b i)

/-- The truncated alternating Euler characteristic `∑_{i=0}^n (-1)^i b_i` in `ℤ`. -/
def eulerCharacteristic (b : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (b i : ℤ)

/-- Definitional unfolding of `morsePolynomial`. -/
theorem morsePolynomial_def (c : ℕ → ℕ) (n : ℕ) :
    morsePolynomial c n = ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (c i) := by
  rfl

/-- Definitional unfolding of `poincarePolynomial`. -/
theorem poincarePolynomial_def (b : ℕ → ℕ) (n : ℕ) :
    poincarePolynomial b n = ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (b i) := by
  rfl

/-- Definitional unfolding of `eulerCharacteristic`. -/
theorem eulerCharacteristic_def (b : ℕ → ℕ) (n : ℕ) :
    eulerCharacteristic b n = ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (b i : ℤ) := by
  rfl

/-- As polynomials attached to a sequence of natural numbers, `morsePolynomial` and
`poincarePolynomial` coincide. -/
theorem morsePolynomial_eq_poincarePolynomial (a : ℕ → ℕ) (n : ℕ) :
    morsePolynomial a n = poincarePolynomial a n := by
  rfl

/-- Coefficient extraction for `morsePolynomial`. -/
@[simp]
theorem morsePolynomial_coeff (c : ℕ → ℕ) (n i : ℕ) :
    (morsePolynomial c n).coeff i = if i ≤ n then c i else 0 := by
  simp only [morsePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp

/-- Coefficient extraction for `poincarePolynomial`. -/
@[simp]
theorem poincarePolynomial_coeff (b : ℕ → ℕ) (n i : ℕ) :
    (poincarePolynomial b n).coeff i = if i ≤ n then b i else 0 :=
  morsePolynomial_coeff b n i

/-- Evaluating `morsePolynomial c n` at `1` yields the total sum `∑_{i=0}^n c_i`. -/
@[simp]
theorem morsePolynomial_eval_one (c : ℕ → ℕ) (n : ℕ) :
    (morsePolynomial c n).eval 1 = ∑ i ∈ Finset.range (n + 1), c i := by
  rw [morsePolynomial, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]

/-- Evaluating `poincarePolynomial b n` at `1` yields the total Betti sum `∑_{i=0}^n b_i`. -/
@[simp]
theorem poincarePolynomial_eval_one (b : ℕ → ℕ) (n : ℕ) :
    (poincarePolynomial b n).eval 1 = ∑ i ∈ Finset.range (n + 1), b i :=
  morsePolynomial_eval_one b n

/-- Evaluating the integer image of `morsePolynomial c n` at `-1` recovers the alternating sum
`eulerCharacteristic c n`. -/
@[simp]
theorem morsePolynomial_map_eval_neg_one (c : ℕ → ℕ) (n : ℕ) :
    ((morsePolynomial c n).map (Nat.castRingHom ℤ)).eval (-1) = eulerCharacteristic c n := by
  rw [morsePolynomial, eulerCharacteristic, Polynomial.map_sum, ← Polynomial.coe_evalRingHom,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.map_monomial, Polynomial.eval_monomial,
    eq_natCast]
  ring

/-- Evaluating the integer image of `poincarePolynomial b n` at `-1` recovers
`eulerCharacteristic b n`. -/
@[simp]
theorem poincarePolynomial_map_eval_neg_one (b : ℕ → ℕ) (n : ℕ) :
    ((poincarePolynomial b n).map (Nat.castRingHom ℤ)).eval (-1) = eulerCharacteristic b n :=
  morsePolynomial_map_eval_neg_one b n

/-- `morsePolynomial` is additive in the count sequence. -/
theorem morsePolynomial_add (c₁ c₂ : ℕ → ℕ) (n : ℕ) :
    morsePolynomial (fun i ↦ c₁ i + c₂ i) n = morsePolynomial c₁ n + morsePolynomial c₂ n := by
  simp only [morsePolynomial, map_add, Finset.sum_add_distrib]

/-- `poincarePolynomial` is additive in the Betti sequence. -/
theorem poincarePolynomial_add (b₁ b₂ : ℕ → ℕ) (n : ℕ) :
    poincarePolynomial (fun i ↦ b₁ i + b₂ i) n =
      poincarePolynomial b₁ n + poincarePolynomial b₂ n :=
  morsePolynomial_add b₁ b₂ n

/-- `morsePolynomial` of the zero sequence vanishes. -/
@[simp]
theorem morsePolynomial_zero (n : ℕ) : morsePolynomial (fun _ ↦ 0) n = 0 := by
  simp [morsePolynomial]

/-- `poincarePolynomial` of the zero sequence vanishes. -/
@[simp]
theorem poincarePolynomial_zero (n : ℕ) : poincarePolynomial (fun _ ↦ 0) n = 0 := by
  simp [poincarePolynomial]

/-- A single handle of index `lam ≤ n` contributes the monomial `X ^ lam`. -/
theorem morsePolynomial_single {lam n : ℕ} (hlam : lam ≤ n) :
    morsePolynomial (fun i ↦ if i = lam then 1 else 0) n = Polynomial.X ^ lam := by
  ext i
  rw [morsePolynomial_coeff, Polynomial.coeff_X_pow]
  by_cases hi : i = lam
  · subst hi
    simp [hlam]
  · simp [hi]

/-- The Morse polynomial of a function `f : M → ℝ` on a manifold modeled on `I`, summing
`(TauCeti.criticalCount I f i).toNat * X^i` through degree `Module.finrank ℝ E`. -/
def manifoldMorsePolynomial {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) : ℕ[X] :=
  morsePolynomial (fun i ↦ (TauCeti.criticalCount I f i).toNat) (Module.finrank ℝ E)

/-- The degree-`n` Poincaré polynomial of a topological space `M` with coefficients in a division
ring `k`. -/
def manifoldPoincarePolynomial (k : Type u) [DivisionRing k] (M : Type u) [TopologicalSpace M]
    (n : ℕ) : ℕ[X] :=
  poincarePolynomial (TauCeti.bettiNumber k M) n

/-- Definitional unfolding of `manifoldMorsePolynomial`. -/
theorem manifoldMorsePolynomial_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) :
    manifoldMorsePolynomial I f =
      morsePolynomial (fun i ↦ (TauCeti.criticalCount I f i).toNat) (Module.finrank ℝ E) := by
  rfl

/-- Definitional unfolding of `manifoldPoincarePolynomial`. -/
theorem manifoldPoincarePolynomial_def (k : Type u) [DivisionRing k] (M : Type u)
    [TopologicalSpace M] (n : ℕ) :
    manifoldPoincarePolynomial k M n = poincarePolynomial (TauCeti.bettiNumber k M) n := by
  rfl

/-- Coefficient extraction for `manifoldMorsePolynomial`. -/
@[simp]
theorem manifoldMorsePolynomial_coeff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (i : ℕ) :
    (manifoldMorsePolynomial I f).coeff i =
      if i ≤ Module.finrank ℝ E then (TauCeti.criticalCount I f i).toNat else 0 :=
  morsePolynomial_coeff _ _ i

/-- Coefficient extraction for `manifoldPoincarePolynomial`. -/
@[simp]
theorem manifoldPoincarePolynomial_coeff (k : Type u) [DivisionRing k] (M : Type u)
    [TopologicalSpace M] (n i : ℕ) :
    (manifoldPoincarePolynomial k M n).coeff i = if i ≤ n then TauCeti.bettiNumber k M i else 0 :=
  poincarePolynomial_coeff _ _ i

/-- For a Morse function on a compact manifold, evaluating `manifoldMorsePolynomial I f` at `1`
recovers the total number of critical points. -/
theorem manifoldMorsePolynomial_eval_one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [CompactSpace M] {f : M → ℝ} (hf : TauCeti.IsMorse I f) :
    (manifoldMorsePolynomial I f).eval 1 = (TauCeti.totalCriticalCount I f).toNat := by
  rw [manifoldMorsePolynomial_def, morsePolynomial_eval_one]
  have hcast :
      ((∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
          (TauCeti.criticalCount I f i).toNat : ℕ) : ℕ∞) =
        ((TauCeti.totalCriticalCount I f).toNat : ℕ∞) := by
    rw [Nat.cast_sum, ENat.natCast_toNat hf.totalCriticalCount_ne_top,
      ← TauCeti.sum_criticalCount_eq_totalCriticalCount (I := I) (f := f)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ENat.natCast_toNat (hf.criticalCount_ne_top i)
  exact Nat.cast_injective hcast

end PolynomialDefs

/-! ### 2. Algebraic Consequences of the Morse Polynomial Factorization -/

section AlgebraicConsequences

/-- Equivalence between the Morse polynomial factorization in `ℕ[X]` and the system of strong
alternating Morse inequalities together with the Euler–Poincaré equality. -/
theorem strong_morse_polynomial_factorization_iff {b c : ℕ → ℕ} {n : ℕ} :
    (∃ Q : ℕ[X], morsePolynomial c n = poincarePolynomial b n + (1 + Polynomial.X) * Q) ↔
      (∀ m < n,
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (b i : ℤ) ≤
          ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (c i : ℤ)) ∧
        eulerCharacteristic b n = eulerCharacteristic c n := by
  have h := Polynomial.exists_sum_range_monomial_eq_add_one_add_X_mul_iff (b := b) (c := c) (N := n)
  rw [morsePolynomial_def, poincarePolynomial_def, eulerCharacteristic_def, eulerCharacteristic_def]
  refine h.trans (and_congr_right fun _ ↦ ?_)
  rw [TauCeti.sum_range_neg_one_pow_sub_mul, TauCeti.sum_range_neg_one_pow_sub_mul]
  have hsign : (-1 : ℤ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  exact ⟨fun heq ↦ mul_left_cancel₀ hsign heq, fun heq ↦ congrArg ((-1 : ℤ) ^ n * ·) heq⟩

/-- From a Morse polynomial factorization `M(t) = P(t) + (1 + t) Q(t)` with `Q ∈ ℕ[X]`, every
strong alternating Morse inequality holds through degree `n`. -/
theorem strong_morse_alternating_le_of_polynomial {b c : ℕ → ℕ} {n : ℕ} {Q : ℕ[X]}
    (hQ : morsePolynomial c n = poincarePolynomial b n + (1 + Polynomial.X) * Q)
    {m : ℕ} (hm : m ≤ n) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (b i : ℤ) ≤
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (c i : ℤ) := by
  obtain ⟨hstrong, heuler⟩ := strong_morse_polynomial_factorization_iff.mp ⟨Q, hQ⟩
  rcases hm.lt_or_eq with hlt | rfl
  · exact hstrong m hlt
  · rw [TauCeti.sum_range_neg_one_pow_sub_mul, TauCeti.sum_range_neg_one_pow_sub_mul]
    exact le_of_eq (congrArg (fun z : ℤ ↦ (-1 : ℤ) ^ m * z) heuler)

/-- From a Morse polynomial factorization `M(t) = P(t) + (1 + t) Q(t)` with `Q ∈ ℕ[X]`, every weak
Morse inequality `b_i ≤ c_i` (`i ≤ n`) and the total Betti bound `∑ b_i ≤ ∑ c_i` hold. -/
theorem weak_morse_betti_le_of_polynomial {b c : ℕ → ℕ} {n : ℕ} {Q : ℕ[X]}
    (hQ : morsePolynomial c n = poincarePolynomial b n + (1 + Polynomial.X) * Q) :
    (∀ i ≤ n, b i ≤ c i) ∧
      ∑ i ∈ Finset.range (n + 1), b i ≤ ∑ i ∈ Finset.range (n + 1), c i := by
  constructor
  · intro i hi
    have hcoeff := congrArg (fun P : ℕ[X] ↦ P.coeff i) hQ
    simp only [morsePolynomial_coeff, poincarePolynomial_coeff, Polynomial.coeff_add, hi,
      ↓reduceIte] at hcoeff
    omega
  · have hev := congrArg (Polynomial.eval (1 : ℕ)) hQ
    simp only [morsePolynomial_eval_one, poincarePolynomial_eval_one, Polynomial.eval_add] at hev
    omega

/-- Evaluating a Morse polynomial factorization `M(t) = P(t) + (1 + t) Q(t)` at `t = -1` in `ℤ`
yields the exact Morse–Euler identity `eulerCharacteristic c n = eulerCharacteristic b n`. -/
theorem morse_alternating_euler_eq_of_polynomial {b c : ℕ → ℕ} {n : ℕ} {Q : ℕ[X]}
    (hQ : morsePolynomial c n = poincarePolynomial b n + (1 + Polynomial.X) * Q) :
    eulerCharacteristic c n = eulerCharacteristic b n := by
  have hmap := congrArg (fun P : ℕ[X] ↦ (P.map (Nat.castRingHom ℤ)).eval (-1)) hQ
  simp only [morsePolynomial_map_eval_neg_one, poincarePolynomial_map_eval_neg_one,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
    add_neg_cancel, zero_mul, add_zero] at hmap
  exact hmap

/-- **Algebraic Morse Lacunary Principle.** If `M(t) = P(t) + (1 + t) Q(t)` in `ℕ[X]` and no two
consecutive indices `i, i + 1 ≤ n` have both `c i ≠ 0` and `c (i + 1) ≠ 0`, then `Q = 0`,
`b i = c i` for all `i ≤ n`, and `morsePolynomial c n = poincarePolynomial b n`. -/
theorem morse_lacunary_collapse_of_polynomial {b c : ℕ → ℕ} {n : ℕ} {Q : ℕ[X]}
    (hQ : morsePolynomial c n = poincarePolynomial b n + (1 + Polynomial.X) * Q)
    (hlac : ∀ i < n, c i = 0 ∨ c (i + 1) = 0) :
    Q = 0 ∧ (∀ i ≤ n, b i = c i) ∧ morsePolynomial c n = poincarePolynomial b n := by
  have hcoeff : ∀ i, (morsePolynomial c n).coeff i =
      (poincarePolynomial b n).coeff i + ((1 + Polynomial.X) * Q).coeff i := fun i ↦ by
    rw [hQ, Polynomial.coeff_add]
  have hmul_coeff : ∀ i, ((1 + Polynomial.X) * Q).coeff i =
      Q.coeff i + if i = 0 then 0 else Q.coeff (i - 1) := by
    intro i
    rw [add_mul, one_mul, Polynomial.coeff_add]
    cases i with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  have hQ0 : ∀ i, Q.coeff i = 0 := by
    intro i
    by_cases hi : n ≤ i
    · have hhi := hcoeff (i + 1)
      have hgt : ¬(i + 1 ≤ n) := by omega
      simp only [morsePolynomial_coeff, poincarePolynomial_coeff, hgt, ↓reduceIte,
        hmul_coeff, Nat.succ_ne_zero, Nat.add_sub_cancel] at hhi
      omega
    · push Not at hi
      have hci := hcoeff i
      have hci1 := hcoeff (i + 1)
      have hi_le : i ≤ n := hi.le
      have hi1_le : i + 1 ≤ n := hi
      simp only [morsePolynomial_coeff, poincarePolynomial_coeff, hi_le, hi1_le, ↓reduceIte,
        hmul_coeff, Nat.succ_ne_zero, Nat.add_sub_cancel] at hci hci1
      rcases hlac i hi with hc0 | hc1 <;> omega
  have hQzero : Q = 0 := by
    ext i
    simp [hQ0 i]
  have hpoly : morsePolynomial c n = poincarePolynomial b n := by
    simpa [hQzero] using hQ
  refine ⟨hQzero, fun i hi ↦ ?_, hpoly⟩
  have hci := congrArg (fun P : ℕ[X] ↦ P.coeff i) hpoly
  simpa [morsePolynomial_coeff, poincarePolynomial_coeff, hi] using hci.symm

/-- **Morse polynomial identity for chain complexes of vector spaces.** If `K` is a chain complex of
`k`-vector spaces whose terms through degree `n` are finite-dimensional and `K.d (n + 1) n = 0`,
then the polynomial of chain dimensions exceeds the Poincaré polynomial of homology dimensions by
`(1 + X) * Q`, where `Q` records the ranks of the differentials `K_{i+1} → K_i`. -/
theorem chainComplex_morse_polynomial_factorization {k : Type u} [DivisionRing k]
    (K : ChainComplex (ModuleCat.{v} k) ℕ) {n : ℕ}
    (hfinite : ∀ i ≤ n, Module.Finite k (K.X i)) (hn : K.d (n + 1) n = 0) :
    morsePolynomial (fun i ↦ finrank k (K.X i)) n =
      poincarePolynomial (fun i ↦ finrank k (K.homology i)) n +
        (1 + Polynomial.X) *
          ∑ i ∈ Finset.range n,
            Polynomial.monomial i (finrank k (LinearMap.range (K.d (i + 1) i).hom)) :=
  K.sum_range_monomial_finrank_X_eq hfinite hn

end AlgebraicConsequences

/-! ### 3. Subadditivity of Poincaré Polynomials Across Exact Homology Triangles -/

section ExactTriangleSubadditivity

/-- **Subadditivity of Poincaré polynomials across the exact homology triangle of a triple.**
Let `T = (X, A, B)` be a topological triple whose inner pair `(A, B)` and outer pair `(X, A)` have
finite-dimensional relative singular homology in degrees `≤ n`, and assume `H_{n+1}(X, A; V) = 0`.
Then `P_{(A,B)}(t) + P_{(X,A)}(t) = P_{(X,B)}(t) + (1 + t) Q(t)` in `ℕ[X]`, where the `i`-th
coefficient of `Q` (`i < n`) is the rank of the connecting map
`δ : H_{i+1}(X, A; V) → H_i(A, B; V)`. -/
theorem triple_poincare_subadditive_polynomial {k : Type*} [DivisionRing k]
    (T : TauCeti.TopTriple.{u}) (V : ModuleCat.{u} k) {n : ℕ}
    (hinner : ∀ i ≤ n, Module.Finite k
      ((TauCeti.TopTriple.innerPair.obj T).singularHomology V i : ModuleCat k))
    (houter : ∀ i ≤ n, Module.Finite k
      ((TauCeti.TopTriple.outerPair.obj T).singularHomology V i : ModuleCat k))
    (hn : Limits.IsZero ((TauCeti.TopTriple.outerPair.obj T).singularHomology V (n + 1))) :
    let Q : ℕ[X] := ∑ i ∈ Finset.range n, Polynomial.monomial i
      (finrank k (LinearMap.range (T.singularHomologyδ V (i + 1) i rfl).hom))
    poincarePolynomial
        (fun i ↦ finrank k ((TauCeti.TopTriple.innerPair.obj T).singularHomology V i : ModuleCat k))
        n +
      poincarePolynomial
        (fun i ↦ finrank k ((TauCeti.TopTriple.outerPair.obj T).singularHomology V i : ModuleCat k))
        n =
      poincarePolynomial
        (fun i ↦ finrank k ((TauCeti.TopTriple.totalPair.obj T).singularHomology V i : ModuleCat k))
        n + (1 + Polynomial.X) * Q := by
  let b : ℕ → ℕ :=
    fun i ↦ finrank k ((TauCeti.TopTriple.totalPair.obj T).singularHomology V i : ModuleCat k)
  let c : ℕ → ℕ := fun i ↦
    finrank k ((TauCeti.TopTriple.innerPair.obj T).singularHomology V i : ModuleCat k) +
      finrank k ((TauCeti.TopTriple.outerPair.obj T).singularHomology V i : ModuleCat k)
  let q : ℕ → ℕ := fun i ↦ finrank k (LinearMap.range (T.singularHomologyδ V (i + 1) i rfl).hom)
  -- Step 1: Verify the strong alternating inequalities and Euler additivity on the triple.
  have hstrong : ∀ m < n,
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (b i : ℤ) ≤
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (c i : ℤ) := by
    intro m hm
    have h := T.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_le V m
      (fun i hi ↦ hinner i (hi.trans hm.le)) (fun i hi ↦ houter i (hi.trans hm.le))
    simpa only [b, c, Nat.cast_add, mul_add, Finset.sum_add_distrib] using h
  have heuler :
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (b i : ℤ) =
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (c i : ℤ) := by
    have h := T.sum_range_neg_one_pow_mul_finrank_singularHomology_totalPair_eq V n hinner houter hn
    simpa only [b, c, Nat.cast_add, mul_add, Finset.sum_add_distrib] using h
  -- Step 2: Obtain the quotient polynomial and identify its coefficients with `rank δ`.
  obtain ⟨Q', hQ', hQ'_coeff, hQ'_zero⟩ :=
    TauCeti.exists_sum_range_monomial_eq_add_mul hstrong heuler
  have hQ'_eq : Q' = ∑ i ∈ Finset.range n, Polynomial.monomial i (q i) := by
    ext i
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
    by_cases hi : i < n
    · simp only [hi, ↓reduceIte]
      have hc := hQ'_coeff i hi
      have hgap := T.sum_range_neg_one_pow_mul_finrank_singularHomology_eq V i
        (fun j hj ↦ hinner j (hj.trans hi.le)) (fun j hj ↦ houter j (hj.trans hi.le))
      have hgap' :
          (q i : ℤ) =
            ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (c j : ℤ) -
              ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (b j : ℤ) := by
        simp only [b, c, q] at hgap ⊢
        simp only [Nat.cast_add, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib] at hgap ⊢
        linarith
      exact_mod_cast hc.trans hgap'.symm
    · simp only [hi, ↓reduceIte]
      exact hQ'_zero i (Nat.not_lt.mp hi)
  dsimp only
  rw [← poincarePolynomial_add, poincarePolynomial_def, poincarePolynomial_def, ← hQ'_eq]
  exact hQ'

/-- **Subadditivity of Poincaré polynomials along a finite filtration.**
Given a monotone filtration `A 0 ⊆ A 1 ⊆ ⋯ ⊆ A (N + 1)` of a space `Y` whose step pairs
`(A (j + 1), A j)` have finite-dimensional relative singular homology in every degree and vanish in
degree `n + 1`, the sum of step Poincaré polynomials exceeds the total Poincaré polynomial
`P_{(A (N+1), A 0)}(t)` by `(1 + t) Q(t)`, where `Q.coeff i` (`i < n`) is the sum over `j < N` of
the ranks of the connecting maps `H_{i+1}(A_{j+2}, A_{j+1}) → H_i(A_{j+1}, A_0)`. -/
theorem filtration_poincare_subadditive_polynomial {Y : TopCat.{u}} {A : ℕ → Set Y}
    (hA : Monotone A) {k : Type*} [DivisionRing k] (V : ModuleCat.{u} k) {N n : ℕ}
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k))
    (hvanish : ∀ j ≤ N,
      Limits.IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (n + 1))) :
    let Q : ℕ[X] := ∑ i ∈ Finset.range n, Polynomial.monomial i
      (∑ j ∈ Finset.range N, finrank k (LinearMap.range
        ((TauCeti.TopTriple.ofInclusions (hA (Nat.zero_le (j + 1)))
          (hA (j + 1).le_succ)).singularHomologyδ V (i + 1) i rfl).hom))
    ∑ j ∈ Finset.range (N + 1),
        poincarePolynomial
          (fun i ↦ finrank k
            ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k)) n =
      poincarePolynomial
        (fun i ↦ finrank k
          ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
            ModuleCat k)) n + (1 + Polynomial.X) * Q := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hfin' : ∀ j ≤ N, ∀ i, Module.Finite k
        ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) :=
      fun j hj i ↦ hfin j (hj.trans N.le_succ) i
    have hvanish' : ∀ j ≤ N,
        Limits.IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (n + 1)) :=
      fun j hj ↦ hvanish j (hj.trans N.le_succ)
    have hih := ih hfin' hvanish'
    let T := TauCeti.TopTriple.ofInclusions (hA (Nat.zero_le (N + 1))) (hA (N + 1).le_succ)
    have hinner : ∀ i ≤ n, Module.Finite k
        ((TauCeti.TopTriple.innerPair.obj T).singularHomology V i : ModuleCat k) :=
      fun i _ ↦ TauCeti.finite_singularHomology_ofInclusion_of_monotone hA V i fun j hj ↦
        hfin' j hj i
    have houter : ∀ i ≤ n, Module.Finite k
        ((TauCeti.TopTriple.outerPair.obj T).singularHomology V i : ModuleCat k) :=
      fun i _ ↦ hfin (N + 1) le_rfl i
    have hstep := triple_poincare_subadditive_polynomial T V hinner houter (hvanish (N + 1) le_rfl)
    dsimp only at hih hstep ⊢
    rw [Finset.sum_range_succ, hih, add_right_comm]
    change poincarePolynomial
          (fun i ↦ finrank k
            ((TauCeti.TopTriple.innerPair.obj T).singularHomology V i : ModuleCat k)) n +
        poincarePolynomial
          (fun i ↦ finrank k
            ((TauCeti.TopTriple.outerPair.obj T).singularHomology V i : ModuleCat k)) n + _ = _
    rw [hstep, add_assoc, ← mul_add]
    congr 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_add, Finset.sum_range_succ, add_comm]

/-- **Handle-filtration Morse polynomial identity.** If each filtration step `(A (j + 1), A j)`
(`j ≤ N`) has the relative homology of a single handle of index `lam j ≤ n` (dimension `1` in
degree `lam j` and `0` in all other degrees), then the critical-index Morse polynomial
`morsePolynomial c n` satisfies `morsePolynomial c n = P_{(A (N+1), A 0)}(t) + (1 + t) Q(t)` with
`Q ∈ ℕ[X]` recording the connecting-map ranks. -/
theorem filtration_handle_morse_polynomial {Y : TopCat.{u}} {A : ℕ → Set Y}
    (hA : Monotone A) {k : Type*} [DivisionRing k] (V : ModuleCat.{u} k) {N n : ℕ}
    (lam : ℕ → ℕ) (hlam : ∀ j ≤ N, lam j ≤ n)
    (hfin : ∀ j ≤ N, ∀ i, Module.Finite k
      ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k))
    (hhandle : ∀ j ≤ N, ∀ i,
      finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i : ModuleCat k) =
        if i = lam j then 1 else 0) :
    ∃ Q : ℕ[X],
      morsePolynomial (fun i ↦ ((Finset.range (N + 1)).filter fun j ↦ lam j = i).card) n =
        poincarePolynomial
          (fun i ↦ finrank k
            ((TopPair.ofInclusion (hA (Nat.zero_le (N + 1)))).singularHomology V i :
              ModuleCat k)) n + (1 + Polynomial.X) * Q := by
  have hvanish : ∀ j ≤ N,
      Limits.IsZero ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (n + 1)) := by
    intro j hj
    have h0 : finrank k
        ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V (n + 1) :
          ModuleCat k) = 0 := by
      rw [hhandle j hj (n + 1)]
      have hne : n + 1 ≠ lam j := by have := hlam j hj; omega
      simp [hne]
    have hfin_succ := hfin j hj (n + 1)
    rw [finrank_eq_zero_iff_of_free] at h0
    exact @ModuleCat.isZero_of_subsingleton _ _ _ h0
  have hfilt := filtration_poincare_subadditive_polynomial hA V hfin hvanish
  dsimp only at hfilt
  have hlhs :
      morsePolynomial (fun i ↦ ((Finset.range (N + 1)).filter fun j ↦ lam j = i).card) n =
        ∑ j ∈ Finset.range (N + 1),
          poincarePolynomial
            (fun i ↦ finrank k
              ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i :
                ModuleCat k)) n := by
    ext i
    rw [morsePolynomial_coeff, Polynomial.finsetSum_coeff]
    by_cases hi : i ≤ n
    · simp only [hi, ↓reduceIte, poincarePolynomial_coeff]
      calc ((Finset.range (N + 1)).filter fun j ↦ lam j = i).card
          = ∑ j ∈ Finset.range (N + 1), if lam j = i then 1 else 0 := by
              rw [Finset.card_filter]
        _ = ∑ j ∈ Finset.range (N + 1),
              finrank k ((TopPair.ofInclusion (hA j.le_succ)).singularHomology V i :
                ModuleCat k) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [hhandle j hj' i]
              by_cases hEq : i = lam j
              · simp [hEq]
              · simp [hEq, Ne.symm hEq]
    · simp only [hi, ↓reduceIte, poincarePolynomial_coeff, Finset.sum_const_zero]
  exact ⟨_, hlhs.trans hfilt⟩

end ExactTriangleSubadditivity

/-! ### 4. Strong & Weak Morse Inequalities, Morse–Euler Identity, and Lacunary Principle -/

section CompactManifoldMorse

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {k : Type u} [DivisionRing k] {f : M → ℝ}

/-- **Strong Morse Polynomial Identity (over `ℕ[X]`).** For any Morse function `f` on a compact
boundaryless smooth manifold `M` of dimension `d = Module.finrank ℝ E` and any division ring `k`,
there exists a polynomial `Q ∈ ℕ[X]` with nonnegative integer coefficients such that
`M_f(t) = P_M(t) + (1 + t) Q(t)`, where `Q.coeff i` (`i < d`) equals the gap in the `i`-th strong
Morse inequality and `Q.coeff i = 0` for `i ≥ d`. -/
theorem strong_morse_polynomial_factorization (hf : TauCeti.IsMorse I f) :
    ∃ Q : ℕ[X],
      manifoldMorsePolynomial I f =
          manifoldPoincarePolynomial k M (Module.finrank ℝ E) + (1 + Polynomial.X) * Q ∧
        (∀ i < Module.finrank ℝ E,
          (Q.coeff i : ℤ) =
            ∑ j ∈ Finset.range (i + 1),
                (-1 : ℤ) ^ (i - j) * ((TauCeti.criticalCount I f j).toNat : ℤ) -
              ∑ j ∈ Finset.range (i + 1),
                (-1 : ℤ) ^ (i - j) * (TauCeti.bettiNumber k M j : ℤ)) ∧
        ∀ i, Module.finrank ℝ E ≤ i → Q.coeff i = 0 := by
  have h := hf.exists_sum_range_monomial_eq_add_mul (ModuleCat.of k k) le_rfl
  obtain ⟨Q, hQ, hcoeff, hzero⟩ := h
  refine ⟨Q, ?_, ?_, hzero⟩
  · have hfin : finrank k (ModuleCat.of k k) = 1 := Module.finrank_self k
    simp only [hfin, mul_one] at hQ
    rw [manifoldMorsePolynomial_def, manifoldPoincarePolynomial_def, morsePolynomial_def,
      poincarePolynomial_def]
    simpa only [TauCeti.bettiNumber_def] using hQ
  · intro i hi
    have hc := hcoeff i hi
    have hfin : finrank k (ModuleCat.of k k) = 1 := Module.finrank_self k
    simp only [hfin, Nat.cast_one, one_mul, TauCeti.bettiNumber_def] at hc ⊢
    exact hc

/-- **Strong Morse Polynomial Identity (difference form in `ℤ[X]`).**
`M_f(t) - P_M(t) = (1 + t) Q(t)` in `ℤ[X]` for a polynomial `Q ∈ ℕ[X]`. -/
theorem strong_morse_polynomial_factorization_int (hf : TauCeti.IsMorse I f) :
    ∃ Q : ℕ[X],
      (manifoldMorsePolynomial I f).map (Nat.castRingHom ℤ) -
          (manifoldPoincarePolynomial k M (Module.finrank ℝ E)).map (Nat.castRingHom ℤ) =
        (1 + Polynomial.X) * Q.map (Nat.castRingHom ℤ) := by
  obtain ⟨Q, hQ, -, -⟩ := strong_morse_polynomial_factorization (k := k) hf
  refine ⟨Q, ?_⟩
  have hmap := congrArg (Polynomial.map (Nat.castRingHom ℤ)) hQ
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X] at hmap
  exact sub_eq_of_eq_add' hmap

/-- **Strong Alternating Morse Inequalities.** For any Morse function `f` on a compact boundaryless
smooth manifold `M`, every division ring `k`, and every degree `m : ℕ`,
`∑_{j=0}^m (-1)^{m-j} b_j(M; k) ≤ ∑_{j=0}^m (-1)^{m-j} c_j(f)`. -/
theorem strong_morse_alternating_le (hf : TauCeti.IsMorse I f) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - j) * (TauCeti.bettiNumber k M j : ℤ) ≤
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - j) * ((TauCeti.criticalCount I f j).toNat : ℤ) := by
  have h := hf.sum_range_neg_one_pow_mul_finrank_singularHomology_le (ModuleCat.of k k) m
  have hfin : finrank k (ModuleCat.of k k) = 1 := Module.finrank_self k
  simp only [hfin, Nat.cast_one, one_mul, TauCeti.bettiNumber_def] at h ⊢
  exact h

/-- **Weak Morse Inequality.** For any Morse function `f` on a compact boundaryless smooth manifold
`M`, every division ring `k`, and every `j : ℕ`, the `j`-th Betti number of `M` is bounded above by
the number of critical points of `f` of Morse index `j`. -/
theorem weak_morse_betti_le (hf : TauCeti.IsMorse I f) (j : ℕ) :
    TauCeti.bettiNumber k M j ≤ (TauCeti.criticalCount I f j).toNat := by
  have h := hf.finrank_singularHomology_le (ModuleCat.of k k) j
  have hfin : finrank k (ModuleCat.of k k) = 1 := Module.finrank_self k
  simp only [hfin, mul_one, TauCeti.bettiNumber_def] at h ⊢
  exact h

/-- **Total Weak Morse Inequality.** For any Morse function `f` on a compact boundaryless smooth
manifold `M`, the sum of Betti numbers through any degree `n` is bounded above by the total number
of critical points of `f`. -/
theorem weak_morse_total_betti_le (hf : TauCeti.IsMorse I f) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), TauCeti.bettiNumber k M j ≤
      (TauCeti.totalCriticalCount I f).toNat := by
  have h := hf.sum_range_finrank_singularHomology_le (ModuleCat.of k k) n
  have hfin : finrank k (ModuleCat.of k k) = 1 := Module.finrank_self k
  simp only [hfin, mul_one, TauCeti.bettiNumber_def] at h ⊢
  exact h

/-- **Exact Morse–Euler Identity.** For any Morse function `f` on a compact boundaryless smooth
manifold `M` of dimension `d = Module.finrank ℝ E`, evaluating the Strong Morse Polynomial Identity
at `t = -1` gives `∑_{j=0}^d (-1)^j c_j(f) = χ(M; k)`. -/
theorem morse_alternating_euler_eq (hf : TauCeti.IsMorse I f) :
    eulerCharacteristic (fun j ↦ (TauCeti.criticalCount I f j).toNat) (Module.finrank ℝ E) =
      eulerCharacteristic (TauCeti.bettiNumber k M) (Module.finrank ℝ E) := by
  obtain ⟨Q, hQ, -, -⟩ := strong_morse_polynomial_factorization (k := k) hf
  exact morse_alternating_euler_eq_of_polynomial hQ

/-- **Morse's Lacunary Principle.** If a Morse function `f` on a compact boundaryless smooth
manifold `M` has no two critical points whose Morse indices differ by `1`, then the quotient
polynomial `Q` vanishes identically, `M_f(t) = P_M(t)`, and `b_j(M; k) = c_j(f)` for every `j`. -/
theorem morse_lacunary_even_collapse (hf : TauCeti.IsMorse I f)
    (hlac : ∀ x ∈ TauCeti.criticalPoints I f, ∀ y ∈ TauCeti.criticalPoints I f,
      TauCeti.manifoldMorseIndex I f x ≠ TauCeti.manifoldMorseIndex I f y + 1) :
    (∀ j, TauCeti.bettiNumber k M j = (TauCeti.criticalCount I f j).toNat) ∧
      manifoldMorsePolynomial I f = manifoldPoincarePolynomial k M (Module.finrank ℝ E) ∧
      ∀ Q : ℕ[X],
        manifoldMorsePolynomial I f =
            manifoldPoincarePolynomial k M (Module.finrank ℝ E) + (1 + Polynomial.X) * Q →
          Q = 0 := by
  have hbetti : ∀ j, TauCeti.bettiNumber k M j = (TauCeti.criticalCount I f j).toNat := by
    intro j
    have h := hf.finrank_singularHomology_eq_of_forall_ne_add_one (ModuleCat.of k k) hlac j
    have hfin : finrank k (ModuleCat.of k k) = 1 := Module.finrank_self k
    simp only [hfin, mul_one, TauCeti.bettiNumber_def] at h ⊢
    exact h
  have hpoly : manifoldMorsePolynomial I f =
      manifoldPoincarePolynomial k M (Module.finrank ℝ E) := by
    ext i
    simp [hbetti]
  refine ⟨hbetti, hpoly, fun Q hQ ↦ ?_⟩
  rw [hpoly] at hQ
  have hzero : (1 + Polynomial.X) * Q = 0 := by
    ext i
    have hci := congrArg (fun P : ℕ[X] ↦ P.coeff i) hQ
    rw [Polynomial.coeff_add] at hci
    simp only [Polynomial.coeff_zero]
    omega
  have h1X : (1 + Polynomial.X : ℕ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun P : ℕ[X] ↦ P.coeff 0) h0
    simp at this
  exact (mul_eq_zero.mp hzero).resolve_left h1X

/-- **Even-Index Lacunary Corollary.** If every critical point of a Morse function `f` on a compact
boundaryless smooth manifold `M` has even Morse index, then `b_j(M; k) = c_j(f)` for every `j` and
`M_f(t) = P_M(t)`. -/
theorem morse_lacunary_of_even_indices (hf : TauCeti.IsMorse I f)
    (heven : ∀ x ∈ TauCeti.criticalPoints I f, Even (TauCeti.manifoldMorseIndex I f x)) :
    (∀ j, TauCeti.bettiNumber k M j = (TauCeti.criticalCount I f j).toNat) ∧
      manifoldMorsePolynomial I f = manifoldPoincarePolynomial k M (Module.finrank ℝ E) := by
  have hlac : ∀ x ∈ TauCeti.criticalPoints I f, ∀ y ∈ TauCeti.criticalPoints I f,
      TauCeti.manifoldMorseIndex I f x ≠ TauCeti.manifoldMorseIndex I f y + 1 := by
    intro x hx y hy hEq
    obtain ⟨a, ha⟩ := heven x hx
    obtain ⟨b, hb⟩ := heven y hy
    omega
  exact ⟨(morse_lacunary_even_collapse (k := k) hf hlac).1,
    (morse_lacunary_even_collapse (k := k) hf hlac).2.1⟩

end CompactManifoldMorse

/-! ### 5. Reeb's Two-Critical-Point Betti Corollary -/

section ReebCorollary

/-- Any nonempty topological space with finite-dimensional zeroth singular homology over a division
ring `k` has `1 ≤ bettiNumber k M 0`. -/
private theorem one_le_bettiNumber_zero {k : Type u} [DivisionRing k] {M : Type u}
    [TopologicalSpace M] [Nonempty M]
    [Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj
      (ModuleCat.of k k)).obj (TopCat.of M))] :
    1 ≤ TauCeti.bettiNumber k M 0 := by
  rw [TauCeti.bettiNumber_def]
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let e : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) 0).obj
      (ModuleCat.of k k)).obj (TopCat.of M)) ≃ₗ[k]
      (((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj (TopCat.of M) ⊞
        ModuleCat.of k k : ModuleCat.{u} k)) :=
    (TauCeti.singularHomology₀SplitIso (ModuleCat.of k k) (X := TopCat.of M) x₀).toLinearEquiv
  let eProd : (((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj (TopCat.of M) ⊞
      ModuleCat.of k k : ModuleCat.{u} k)) ≃ₗ[k]
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj (TopCat.of M) × k) :=
    (ModuleCat.biprodIsoProd _ _).toLinearEquiv
  let totalEquiv := e.trans eProd
  have : Module.Finite k
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj (TopCat.of M) × k) :=
    Module.Finite.equiv totalEquiv
  have : Module.Finite k
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj (TopCat.of M)) :=
    Module.Finite.of_surjective (LinearMap.fst k _ k) LinearMap.fst_surjective
  rw [totalEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  omega

/-- Evaluating `eulerCharacteristic a d` when `a` is supported in `{0, d}` (`0 < d`). -/
private lemma eulerCharacteristic_eq_of_eq_zero_ne {a : ℕ → ℕ} {d : ℕ} (hd : 0 < d)
    (ha : ∀ j, j ≠ 0 → j ≠ d → a j = 0) :
    eulerCharacteristic a d = (a 0 : ℤ) + (-1 : ℤ) ^ d * (a d : ℤ) := by
  rw [eulerCharacteristic_def, ← Finset.sum_subset (s₁ := {0, d})
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
    (fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [ha j hj.1 hj.2]),
    Finset.sum_pair hd.ne]
  simp

/-- **Reeb's two-critical-point Betti corollary.** Let `M` be a compact boundaryless smooth manifold
of positive dimension `d = Module.finrank ℝ E ≥ 1` carrying a Morse function `f` with exactly two
critical points (`TauCeti.totalCriticalCount I f = 2`). Then for every division ring `k`:
1. `TauCeti.bettiNumber k M j = if j = 0 ∨ j = d then 1 else 0` for all `j : ℕ`;
2. `manifoldPoincarePolynomial k M d = 1 + X ^ d`;
3. `eulerCharacteristic (TauCeti.bettiNumber k M) d = 1 + (-1)^d`. -/
theorem reeb_two_criticalPts_betti {E H : Type*} {M : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {k : Type u} [DivisionRing k]
    {f : M → ℝ} (hdim : 0 < Module.finrank ℝ E) (hf : TauCeti.IsMorse I f)
    (h2 : TauCeti.totalCriticalCount I f = 2) :
    (∀ j, TauCeti.bettiNumber k M j = if j = 0 ∨ j = Module.finrank ℝ E then 1 else 0) ∧
      manifoldPoincarePolynomial k M (Module.finrank ℝ E) =
        1 + Polynomial.X ^ (Module.finrank ℝ E) ∧
      eulerCharacteristic (TauCeti.bettiNumber k M) (Module.finrank ℝ E) =
        1 + (-1 : ℤ) ^ (Module.finrank ℝ E) := by
  -- Step 1: Deduce `Nonempty M` and pin the critical counts `c₀ = c_d = 1` and `c_j = 0` elsewhere.
  have hne : Nonempty M := by
    by_contra h
    have : IsEmpty M := not_nonempty_iff.mp h
    have hempty : TauCeti.criticalPoints I f = ∅ := Set.eq_empty_of_isEmpty _
    rw [TauCeti.totalCriticalCount_def, hempty, Set.encard_empty] at h2
    exact absurd h2 (by decide)
  have hc0_pos : 1 ≤ (TauCeti.criticalCount I f 0).toNat := by
    have h0 := TauCeti.criticalCount_zero_ne_zero (I := I) (hf.contMDiff.of_le (by simp))
    have htop := hf.criticalCount_ne_top 0
    exact Nat.pos_of_ne_zero (fun hz ↦ h0 ((ENat.toNat_eq_zero.mp hz).resolve_right htop))
  have hcd_pos : 1 ≤ (TauCeti.criticalCount I f (Module.finrank ℝ E)).toNat := by
    have hd := hf.criticalCount_finrank_ne_zero
    have htop := hf.criticalCount_ne_top (Module.finrank ℝ E)
    exact Nat.pos_of_ne_zero (fun hz ↦ hd ((ENat.toNat_eq_zero.mp hz).resolve_right htop))
  have hsum_nat :
      ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), (TauCeti.criticalCount I f j).toNat = 2 := by
    have hev := manifoldMorsePolynomial_eval_one hf
    rw [manifoldMorsePolynomial_def, morsePolynomial_eval_one, h2] at hev
    simpa using hev
  have hpair_mem : 0 ∈ Finset.range (Module.finrank ℝ E + 1) ∧
      Module.finrank ℝ E ∈ Finset.range (Module.finrank ℝ E + 1) :=
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have h0_ne_d : (0 : ℕ) ≠ Module.finrank ℝ E := hdim.ne
  have hpair_le :
      (TauCeti.criticalCount I f 0).toNat +
          (TauCeti.criticalCount I f (Module.finrank ℝ E)).toNat ≤
        ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), (TauCeti.criticalCount I f j).toNat := by
    have hsub : ({0, Module.finrank ℝ E} : Finset ℕ) ⊆ Finset.range (Module.finrank ℝ E + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpair_mem.1
      · exact hpair_mem.2
    calc (TauCeti.criticalCount I f 0).toNat +
            (TauCeti.criticalCount I f (Module.finrank ℝ E)).toNat
        = ∑ j ∈ ({0, Module.finrank ℝ E} : Finset ℕ), (TauCeti.criticalCount I f j).toNat := by
            rw [Finset.sum_pair h0_ne_d]
      _ ≤ ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), (TauCeti.criticalCount I f j).toNat :=
            Finset.sum_le_sum_of_subset hsub
  have hc0 : (TauCeti.criticalCount I f 0).toNat = 1 := by omega
  have hcd : (TauCeti.criticalCount I f (Module.finrank ℝ E)).toNat = 1 := by omega
  have hc_other :
      ∀ j, j ≠ 0 → j ≠ Module.finrank ℝ E → (TauCeti.criticalCount I f j).toNat = 0 := by
    intro j hj0 hjd
    by_cases hjle : j ≤ Module.finrank ℝ E
    · have htriple : ({0, Module.finrank ℝ E, j} : Finset ℕ) ⊆
          Finset.range (Module.finrank ℝ E + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hpair_mem.1
        · exact hpair_mem.2
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hjle)
      have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ (TauCeti.criticalCount I f i).toNat)
        htriple
      rw [Finset.sum_insert (by simp [h0_ne_d, hj0.symm]),
        Finset.sum_insert (by simp [hjd.symm]), Finset.sum_singleton] at hle
      omega
    · have hz := TauCeti.criticalCount_eq_zero_of_finrank_lt (I := I) (f := f) (Nat.not_le.mp hjle)
      simp [hz]
  -- Step 2: Apply weak Morse inequalities and `H₀` splitting to determine `b_j` (`j ≠ d`) and `b₀`.
  have hbetti_other : ∀ j, j ≠ 0 → j ≠ Module.finrank ℝ E → TauCeti.bettiNumber k M j = 0 := by
    intro j hj0 hjd
    have hw := weak_morse_betti_le (k := k) hf j
    rw [hc_other j hj0 hjd] at hw
    exact Nat.le_zero.mp hw
  have := hf.finite_singularHomology (ModuleCat.of k k) 0
  have hb0_ge : 1 ≤ TauCeti.bettiNumber k M 0 := one_le_bettiNumber_zero
  have hb0_le : TauCeti.bettiNumber k M 0 ≤ 1 := by
    simpa [hc0] using weak_morse_betti_le (k := k) hf 0
  have hb0 : TauCeti.bettiNumber k M 0 = 1 := le_antisymm hb0_le hb0_ge
  -- Step 3: Recover `b_d = 1` from the exact Morse–Euler identity.
  have heuler := morse_alternating_euler_eq (k := k) hf
  have heuler_c := eulerCharacteristic_eq_of_eq_zero_ne hdim hc_other
  rw [hc0, hcd, Nat.cast_one, mul_one] at heuler_c
  have heuler_b := eulerCharacteristic_eq_of_eq_zero_ne hdim hbetti_other
  rw [hb0, Nat.cast_one] at heuler_b
  have hbd : TauCeti.bettiNumber k M (Module.finrank ℝ E) = 1 := by
    rw [heuler_c, heuler_b] at heuler
    have hmul : (-1 : ℤ) ^ (Module.finrank ℝ E) *
        (TauCeti.bettiNumber k M (Module.finrank ℝ E) : ℤ) =
        (-1 : ℤ) ^ (Module.finrank ℝ E) * 1 := by
      linarith
    have hsign_ne : (-1 : ℤ) ^ (Module.finrank ℝ E) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact_mod_cast mul_left_cancel₀ hsign_ne hmul
  -- Step 4: Assemble the Betti sequence, Poincaré polynomial, and Euler characteristic.
  have hbetti : ∀ j, TauCeti.bettiNumber k M j =
      if j = 0 ∨ j = Module.finrank ℝ E then 1 else 0 := by
    intro j
    by_cases hj0 : j = 0
    · simp [hj0, hb0]
    · by_cases hjd : j = Module.finrank ℝ E
      · simp [hjd, hbd]
      · simp [hj0, hjd, hbetti_other j hj0 hjd]
  refine ⟨hbetti, ?_, ?_⟩
  · ext i
    rw [manifoldPoincarePolynomial_coeff, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, hbetti i]
    by_cases hi0 : i = 0
    · subst hi0
      simp [h0_ne_d]
    · by_cases hid : i = Module.finrank ℝ E
      · subst hid
        simp [hi0]
      · by_cases hile : i ≤ Module.finrank ℝ E <;> simp [hi0, hid, hile]
  · rw [heuler_b, hbd, Nat.cast_one, mul_one]

end ReebCorollary

/-! ### 6. Concrete Non-Vacuity Witnesses (`S^n`, `ℂℙ^n`, and Strict `Q ≠ 0`) -/

section Witnesses

/-- **Sphere `S^n` witness.** For any `n ≥ 1`, any `(n + 1)`-dimensional real inner product space
`E`, any unit direction `v ∈ S^n`, and any division ring `k`, the height function
`TauCeti.sphereHeight v` is a Morse function with `M_f(t) = P_{S^n}(t) = 1 + t^n` and
`χ(S^n) = 1 + (-1)^n`. -/
private theorem sphere_morse_polynomial_witness {n : ℕ} (hn : 0 < n) {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)]
    (v : Metric.sphere (0 : E) 1) (k : Type u) [DivisionRing k] :
    TauCeti.IsMorse (𝓡 n) (TauCeti.sphereHeight v) ∧
      manifoldMorsePolynomial (𝓡 n) (TauCeti.sphereHeight v) = 1 + Polynomial.X ^ n ∧
      manifoldPoincarePolynomial k (Metric.sphere (0 : E) 1) n = 1 + Polynomial.X ^ n ∧
      eulerCharacteristic (TauCeti.bettiNumber k (Metric.sphere (0 : E) 1)) n =
        1 + (-1 : ℤ) ^ n := by
  have hfinE : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := Module.finrank ℝ E = n + 1)]; omega)
  have hcompS : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hf : TauCeti.IsMorse (𝓡 n) (TauCeti.sphereHeight v) := TauCeti.isMorse_sphereHeight v
  have hv_ne : v ≠ -v := by
    intro heq
    have hnorm : ‖(v : E)‖ = 1 := by simp
    have hv0 : (v : E) = 0 := by
      have h1 : (v : E) = -(v : E) := congrArg Subtype.val heq
      have h2 : (2 : ℝ) • (v : E) = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp h1
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hv0, norm_zero] at hnorm
    norm_num at hnorm
  have h2 : TauCeti.totalCriticalCount (𝓡 n) (TauCeti.sphereHeight v) = 2 := by
    rw [TauCeti.totalCriticalCount_def, TauCeti.criticalPoints_sphereHeight v,
      Set.encard_pair hv_ne]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hreeb := reeb_two_criticalPts_betti (I := 𝓡 n) (k := k) (by rwa [hdim]) hf h2
  rw [hdim] at hreeb
  have hM : manifoldMorsePolynomial (𝓡 n) (TauCeti.sphereHeight v) = 1 + Polynomial.X ^ n := by
    have hc_set : ∀ j : ℕ, (TauCeti.criticalCount (𝓡 n) (TauCeti.sphereHeight v) j).toNat =
        if j = 0 ∨ j = n then 1 else 0 := by
      intro j
      rw [TauCeti.criticalCount_def, TauCeti.criticalPoints_sphereHeight v]
      have hnv : TauCeti.manifoldMorseIndex (𝓡 n) (TauCeti.sphereHeight v) (-v) = 0 :=
        TauCeti.manifoldMorseIndex_sphereHeight_neg v
      have hpv : TauCeti.manifoldMorseIndex (𝓡 n) (TauCeti.sphereHeight v) v = n :=
        TauCeti.manifoldMorseIndex_sphereHeight_self v
      by_cases hj0 : j = 0
      · subst hj0
        have hset : {x ∈ ({v, -v} : Set (Metric.sphere (0 : E) 1)) |
            TauCeti.manifoldMorseIndex (𝓡 n) (TauCeti.sphereHeight v) x = 0} = {-v} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · exfalso; rw [hpv] at hx; exact hn.ne' hx
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hnv⟩
        rw [hset, Set.encard_singleton]
        simp
      · by_cases hjn : j = n
        · rw [hjn]
          have hset : {x ∈ ({v, -v} : Set (Metric.sphere (0 : E) 1)) |
              TauCeti.manifoldMorseIndex (𝓡 n) (TauCeti.sphereHeight v) x = n} = {v} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · exfalso; rw [hnv] at hx; exact hn.ne hx
            · rintro rfl
              exact ⟨Or.inl rfl, hpv⟩
          rw [hset, Set.encard_singleton]
          simp
        · have hset : {x ∈ ({v, -v} : Set (Metric.sphere (0 : E) 1)) |
              TauCeti.manifoldMorseIndex (𝓡 n) (TauCeti.sphereHeight v) x = j} = ∅ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro (rfl | rfl)
            · rw [hpv]; exact Ne.symm hjn
            · rw [hnv]; exact Ne.symm hj0
          rw [hset, Set.encard_empty]
          simp [hj0, hjn]
    ext i
    rw [manifoldMorsePolynomial_coeff, hdim, hc_set i, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]
    by_cases hi0 : i = 0
    · subst hi0; simp [hn.ne]
    · by_cases hin : i = n
      · subst hin; simp [hi0]
      · by_cases hile : i ≤ n <;> simp [hi0, hin, hile]
  exact ⟨hf, hM, hreeb.2.1, hreeb.2.2⟩

/-- **Complex projective space `ℂℙ^n` lacunary witness.** For any `n : ℕ` and any division ring
`k : Type`, the Betti numbers of `TauCeti.ComplexProjectiveSpace n` are `1` in even degrees
`≤ 2n` and `0` otherwise, its Poincaré polynomial is `∑_{i=0}^n X^{2i}`, its Euler characteristic is
`n + 1`, and the even-index Morse count sequence `c_j = 1_{Even j ∧ j ≤ 2n}` satisfies the lacunary
condition so that every strong Morse factorization collapses with `Q = 0` and recovers
`TauCeti.bettiNumber k (TauCeti.ComplexProjectiveSpace n)` identically. -/
private theorem complexProjectiveSpace_lacunary_witness (n : ℕ) (k : Type) [DivisionRing k] :
    (∀ j, TauCeti.bettiNumber k (TauCeti.ComplexProjectiveSpace n) j =
        if Even j ∧ j ≤ 2 * n then 1 else 0) ∧
      manifoldPoincarePolynomial k (TauCeti.ComplexProjectiveSpace n) (2 * n) =
        ∑ i ∈ Finset.range (n + 1), Polynomial.monomial (2 * i) 1 ∧
      eulerCharacteristic (TauCeti.bettiNumber k (TauCeti.ComplexProjectiveSpace n)) (2 * n) =
        (n : ℤ) + 1 ∧
      ∀ (b : ℕ → ℕ) (Q : ℕ[X]),
        morsePolynomial (fun j ↦ if Even j ∧ j ≤ 2 * n then 1 else 0) (2 * n) =
            poincarePolynomial b (2 * n) + (1 + Polynomial.X) * Q →
          Q = 0 ∧
            ∀ j ≤ 2 * n, b j = TauCeti.bettiNumber k (TauCeti.ComplexProjectiveSpace n) j := by
  have hbetti : ∀ j, TauCeti.bettiNumber k (TauCeti.ComplexProjectiveSpace n) j =
      if Even j ∧ j ≤ 2 * n then 1 else 0 := by
    intro j
    rw [TauCeti.bettiNumber_def]
    by_cases hodd : Odd j
    · have hz := TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd
        (n := n) (ModuleCat.of k k) hodd
      have := ModuleCat.isZero_iff_subsingleton.mp hz
      rw [finrank_zero_of_subsingleton, ite_eq_right]
      rintro ⟨heven, -⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr hodd)
    · have heven : Even j := Nat.even_or_odd j |>.resolve_right hodd
      by_cases hle : j ≤ 2 * n
      · obtain ⟨i, rfl⟩ := even_iff_exists_two_mul.mp heven
        have hi : i ≤ n := by omega
        have e := (TauCeti.ComplexProjectiveSpace.singularHomologyIso
          (n := n) (ModuleCat.of k k) hi).toLinearEquiv
        rw [e.finrank_eq, Module.finrank_self, ite_eq_left ⟨heven, hle⟩]
      · have hz := TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt
          (n := n) (ModuleCat.of k k) (Nat.not_le.mp hle)
        have := ModuleCat.isZero_iff_subsingleton.mp hz
        rw [finrank_zero_of_subsingleton, ite_eq_right]
        rintro ⟨-, hle'⟩
        exact hle hle'
  have hpoly : manifoldPoincarePolynomial k (TauCeti.ComplexProjectiveSpace n) (2 * n) =
      ∑ i ∈ Finset.range (n + 1), Polynomial.monomial (2 * i) 1 := by
    ext j
    rw [manifoldPoincarePolynomial_coeff, hbetti j, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    by_cases hj : Even j ∧ j ≤ 2 * n
    · obtain ⟨i, rfl⟩ := even_iff_exists_two_mul.mp hj.1
      have hi : i < n + 1 := by omega
      simp only [hj.2, ↓reduceIte, hj]
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha
        rw [ite_eq_right (by omega)]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hi) hnot
    · have hzero : (if j ≤ 2 * n then if Even j ∧ j ≤ 2 * n then (1 : ℕ) else 0 else 0) = 0 := by
        rw [ite_eq_right hj]
        simp
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : 2 * i ≠ j := by
        intro heq
        apply hj
        exact ⟨⟨i, by omega⟩, by have := Finset.mem_range.mp hi; omega⟩
      simp [hne]
  have heuler :
      eulerCharacteristic (TauCeti.bettiNumber k (TauCeti.ComplexProjectiveSpace n)) (2 * n) =
        (n : ℤ) + 1 := by
    rw [← poincarePolynomial_map_eval_neg_one, ← manifoldPoincarePolynomial_def, hpoly,
      Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (Polynomial.evalRingHom (-1 : ℤ))
          ((Polynomial.monomial (2 * i) (1 : ℕ)).map (Nat.castRingHom ℤ)) = 1 := fun i _ ↦ by
      simp only [Polynomial.coe_evalRingHom, Polynomial.map_monomial, Polynomial.eval_monomial,
        map_one, one_mul]
      rw [pow_mul]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring
  refine ⟨hbetti, hpoly, heuler, fun b Q hQ ↦ ?_⟩
  have hlac : ∀ i < 2 * n,
      (if Even i ∧ i ≤ 2 * n then 1 else 0) = 0 ∨
        (if Even (i + 1) ∧ i + 1 ≤ 2 * n then 1 else 0) = 0 := by
    intro i _
    rcases Nat.even_or_odd i with hev | hodd
    · right
      refine ite_eq_right fun ⟨hev1, _⟩ ↦ ?_
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hev1
      omega
    · left
      refine ite_eq_right fun ⟨hev, _⟩ ↦ ?_
      exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
  obtain ⟨hQ0, hbc, -⟩ := morse_lacunary_collapse_of_polynomial hQ hlac
  refine ⟨hQ0, fun j hj ↦ ?_⟩
  rw [hbc j hj, hbetti j]

/-- **Non-lacunary witness with strict `Q ≠ 0`.** For critical counts `c = (1, 1, 1, 0, ...)` and
Betti numbers `b = (1, 0, 0, 0, ...)` (modeling a contractible disk with a canceling index-`1`/
index-`2` critical pair), `M(t) = P(t) + (1 + t) · t` with `Q = X ≠ 0`, `χ = 1`, and all strong
Morse inequalities hold with a strict gap of `1` in degree `1`. -/
private theorem nonlacunary_morse_polynomial_witness :
    let c : ℕ → ℕ := fun i ↦ if i ≤ 2 then 1 else 0
    let b : ℕ → ℕ := fun i ↦ if i = 0 then 1 else 0
    morsePolynomial c 2 = poincarePolynomial b 2 + (1 + Polynomial.X) * Polynomial.X ∧
      (Polynomial.X : ℕ[X]) ≠ 0 ∧
      eulerCharacteristic c 2 = 1 ∧
      eulerCharacteristic b 2 = 1 ∧
      ∀ m ≤ 2,
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (b i : ℤ) ≤
          ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (c i : ℤ) := by
  dsimp only
  have hpoly : morsePolynomial (fun i ↦ if i ≤ 2 then 1 else 0) 2 =
      poincarePolynomial (fun i ↦ if i = 0 then 1 else 0) 2 +
        (1 + Polynomial.X) * Polynomial.X := by
    ext i
    rw [morsePolynomial_coeff, Polynomial.coeff_add, poincarePolynomial_coeff, add_mul, one_mul,
      ← sq, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases i with _ | _ | _ | i <;> simp
  refine ⟨hpoly, Polynomial.X_ne_zero, ?_, ?_, fun m hm ↦
    strong_morse_alternating_le_of_polynomial hpoly hm⟩
  · simp [eulerCharacteristic, Finset.sum_range_succ]
  · simp [eulerCharacteristic]

end Witnesses

end PaperLib.AlgebraicTopology.MorsePoly

end

end
