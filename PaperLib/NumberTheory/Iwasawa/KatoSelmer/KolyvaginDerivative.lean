/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.QuotSMulTop

/-!
# Kolyvagin Derivative Operators and Finite-Level Selmer Annihilation

This module develops the group-ring algebra of Kolyvagin's norm and derivative operators
(V. A. Kolyvagin, 1990; K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, 2000,
Chapter IV §4.4) together with Galois-equivariant cocycle descent modulo `M` (Rubin 2000,
Lemma 4.4.2) and Rubin's finite-level Euler system annihilation theorem over a discrete valuation
ring (Rubin 2000, Chapter II, Theorem 2.2.2).

## Main declarations

* `cyclicNormElem`, `kolyvaginDerivElem`, `multiPrimeKolyvaginDeriv`, `finsetKolyvaginDeriv`:
  norm and Kolyvagin derivative operators in `MonoidAlgebra R G` (`def:kolyvagin-deriv-operators`).
* `kolyvaginDeriv_telescoping`, `multiPrimeKolyvaginDeriv_telescoping`,
  `finsetKolyvaginDeriv_telescoping`: single- and multi-prime telescoping identities
  (`thm:kolyvagin-deriv-telescoping`, `prop:kolyvagin-multi-prime-telescoping`).
* `kolyvaginDeriv_quotient_eq_neg_eval_one`, `kolyvaginDeriv_quotient_eq_zero_of_eval_one_mem`,
  `kolyvaginDeriv_finset_inductive_invariance`: Rubin's Lemma 4.4.2 cocycle descent modulo `M`
  (`lem:kolyvagin-poly-eval-diff`, `thm:kolyvagin-cocycle-descent`,
  `thm:kolyvagin-inductive-invariance`).
* `KolyvaginLocalReciprocity`, `KolyvaginPrimeSupply`, `KolyvaginSelmerPairing`:
  Poitou–Tate reciprocity and Chebotarev prime supply over a discrete valuation ring
  (`def:kolyvagin-reciprocity-datum`, `def:kolyvagin-selmer-pairing-datum`).
* `rubinFiniteLevelSelmer_annihilated`, `rubinFiniteLevelSelmer_subsingleton_of_zero_index`:
  Rubin's finite-level Selmer annihilation theorem (`thm:rubin-finite-level-selmer-annihilated`,
  `cor:rubin-finite-level-selmer-zero-index`).
* `padicCyclicSelmerPairing`, `powerSeriesBicyclicSelmerPairing`,
  `kolyvaginBrokenReciprocity_not_subsingleton`: concrete `ℤ_[p]` and `ℚ⟦X⟧` realizations and
  sharpness counterexamples (`ex:kolyvagin-padic-cyclic-producer`,
  `ex:kolyvagin-powerseries-bicyclic-producer`, `prop:kolyvagin-sharpness-counterexample`).

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press (2000),
  Chapter II (§2.2, Theorem 2.2.2) and Chapter IV (§4.4, Lemma 4.4.1 and Lemma 4.4.2).
* V. A. Kolyvagin, *Euler systems*, The Grothendieck Festschrift, Vol. II, Progress in Mathematics
  87, Birkhäuser (1990), pp. 435–483.
-/

public section

open Polynomial Submodule
open scoped Pointwise PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.KatoSelmer

universe u v w z

/-! ### 1. Kolyvagin Derivative and Norm Operators in Group Rings -/

section GroupRingOperators

/-- The cyclic norm element `N_{γ, d} = ∑_{i < d} [γ ^ i]` in `MonoidAlgebra R G`
(`def:kolyvagin-deriv-operators`). -/
@[expose] noncomputable def cyclicNormElem (R : Type*) [CommRing R] {G : Type*} [Monoid G]
    (γ : G) (d : ℕ) : MonoidAlgebra R G :=
  ∑ i ∈ Finset.range d, MonoidAlgebra.single (γ ^ i) (1 : R)

/-- The single-prime Kolyvagin derivative element `D_{γ, d} = ∑_{i < d} i [γ ^ i]` in
`MonoidAlgebra R G` (Rubin 2000, §4.4; `def:kolyvagin-deriv-operators`). -/
@[expose] noncomputable def kolyvaginDerivElem (R : Type*) [CommRing R] {G : Type*} [Monoid G]
    (γ : G) (d : ℕ) : MonoidAlgebra R G :=
  ∑ i ∈ Finset.range d, MonoidAlgebra.single (γ ^ i) (i : R)

/-- Definitional expansion of `cyclicNormElem` (`def:kolyvagin-deriv-operators`). -/
theorem cyclicNormElem_def (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) (d : ℕ) :
    cyclicNormElem R γ d = ∑ i ∈ Finset.range d, MonoidAlgebra.single (γ ^ i) (1 : R) := rfl

/-- Definitional expansion of `kolyvaginDerivElem` (`def:kolyvagin-deriv-operators`). -/
theorem kolyvaginDerivElem_def (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) (d : ℕ) :
    kolyvaginDerivElem R γ d = ∑ i ∈ Finset.range d, MonoidAlgebra.single (γ ^ i) (i : R) := rfl

/-- At order bound `0`, `cyclicNormElem` vanishes (`def:kolyvagin-deriv-operators`). -/
@[simp]
theorem cyclicNormElem_zero (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) :
    cyclicNormElem R γ 0 = 0 := by simp [cyclicNormElem]

/-- At order bound `1`, `cyclicNormElem` equals `1` (`def:kolyvagin-deriv-operators`). -/
@[simp]
theorem cyclicNormElem_one (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) :
    cyclicNormElem R γ 1 = 1 := by simp [cyclicNormElem, ← MonoidAlgebra.one_def]

/-- Step recursion for `cyclicNormElem` (`def:kolyvagin-deriv-operators`). -/
theorem cyclicNormElem_succ (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) (d : ℕ) :
    cyclicNormElem R γ (d + 1) =
      cyclicNormElem R γ d + MonoidAlgebra.single (γ ^ d) (1 : R) := by
  rw [cyclicNormElem_def, Finset.sum_range_succ, ← cyclicNormElem_def]

/-- At order bound `0`, `kolyvaginDerivElem` vanishes (`def:kolyvagin-deriv-operators`). -/
@[simp]
theorem kolyvaginDerivElem_zero (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) :
    kolyvaginDerivElem R γ 0 = 0 := by simp [kolyvaginDerivElem]

/-- At order bound `1`, `kolyvaginDerivElem` vanishes (`def:kolyvagin-deriv-operators`). -/
@[simp]
theorem kolyvaginDerivElem_one (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) :
    kolyvaginDerivElem R γ 1 = 0 := by simp [kolyvaginDerivElem]

/-- At order bound `2`, `kolyvaginDerivElem` equals `[γ]` (`def:kolyvagin-deriv-operators`). -/
theorem kolyvaginDerivElem_two (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) :
    kolyvaginDerivElem R γ 2 = MonoidAlgebra.single γ (1 : R) := by
  rw [kolyvaginDerivElem_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Step recursion for `kolyvaginDerivElem` (`def:kolyvagin-deriv-operators`). -/
theorem kolyvaginDerivElem_succ (R : Type*) [CommRing R] {G : Type*} [Monoid G] (γ : G) (d : ℕ) :
    kolyvaginDerivElem R γ (d + 1) =
      kolyvaginDerivElem R γ d + MonoidAlgebra.single (γ ^ d) (d : R) := by
  rw [kolyvaginDerivElem_def, Finset.sum_range_succ, ← kolyvaginDerivElem_def]

/-- Geometric telescoping `([γ] - 1) * N_{γ, d} = [γ ^ d] - 1`
(`thm:kolyvagin-deriv-telescoping`). -/
theorem single_sub_one_mul_cyclicNormElem (R : Type*) [CommRing R] {G : Type*} [Monoid G]
    (γ : G) (d : ℕ) :
    (MonoidAlgebra.single γ (1 : R) - 1) * cyclicNormElem R γ d =
      MonoidAlgebra.single (γ ^ d) (1 : R) - 1 := by
  induction d with
  | zero =>
    simp [← MonoidAlgebra.one_def]
  | succ d ih =>
    rw [cyclicNormElem_succ, mul_add, ih, sub_mul, one_mul, MonoidAlgebra.single_mul_single]
    rw [← pow_succ', mul_one]
    abel

/-- Right geometric telescoping `N_{γ, d} * ([γ] - 1) = [γ ^ d] - 1`
(`thm:kolyvagin-deriv-telescoping`). -/
theorem cyclicNormElem_mul_single_sub_one (R : Type*) [CommRing R] {G : Type*} [Monoid G]
    (γ : G) (d : ℕ) :
    cyclicNormElem R γ d * (MonoidAlgebra.single γ (1 : R) - 1) =
      MonoidAlgebra.single (γ ^ d) (1 : R) - 1 := by
  induction d with
  | zero =>
    simp [← MonoidAlgebra.one_def]
  | succ d ih =>
    rw [cyclicNormElem_succ, add_mul, ih, mul_sub, mul_one, MonoidAlgebra.single_mul_single]
    rw [← pow_succ, mul_one]
    abel

/-- When `γ ^ d = 1`, `([γ] - 1) * N_{γ, d} = 0` (`thm:kolyvagin-deriv-telescoping`). -/
theorem single_sub_one_mul_cyclicNormElem_of_pow_eq_one (R : Type*) [CommRing R]
    {G : Type*} [Monoid G] {γ : G} {d : ℕ} (hγ : γ ^ d = 1) :
    (MonoidAlgebra.single γ (1 : R) - 1) * cyclicNormElem R γ d = 0 := by
  rw [single_sub_one_mul_cyclicNormElem, hγ, ← MonoidAlgebra.one_def, sub_self]

/-- When `γ ^ d = 1`, `N_{γ, d} * ([γ] - 1) = 0` (`thm:kolyvagin-deriv-telescoping`). -/
theorem cyclicNormElem_mul_single_sub_one_of_pow_eq_one (R : Type*) [CommRing R]
    {G : Type*} [Monoid G] {γ : G} {d : ℕ} (hγ : γ ^ d = 1) :
    cyclicNormElem R γ d * (MonoidAlgebra.single γ (1 : R) - 1) = 0 := by
  rw [cyclicNormElem_mul_single_sub_one, hγ, ← MonoidAlgebra.one_def, sub_self]

/-- On an element fixed by `[γ]`, `cyclicNormElem R γ d` acts as multiplication by `(d : R)`
(`def:kolyvagin-deriv-operators`). -/
theorem cyclicNormElem_smul_of_fixed {R : Type*} [CommRing R] {G : Type*} [Monoid G]
    {H : Type*} [AddCommGroup H] [Module R H] [Module (MonoidAlgebra R G) H]
    {γ : G} (d : ℕ) {m : H}
    (hfix : MonoidAlgebra.single γ (1 : R) • m = m) :
    cyclicNormElem R γ d • m = (d : R) • m := by
  have hpow : ∀ i : ℕ, MonoidAlgebra.single (γ ^ i) (1 : R) • m = m := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero, ← MonoidAlgebra.one_def, one_smul]
    | succ i ih =>
      have hmul :
          MonoidAlgebra.single (γ ^ (i + 1)) (1 : R) =
            MonoidAlgebra.single γ (1 : R) * MonoidAlgebra.single (γ ^ i) (1 : R) := by
        rw [MonoidAlgebra.single_mul_single, ← pow_succ', mul_one]
      rw [hmul, mul_smul, ih, hfix]
  rw [cyclicNormElem_def, Finset.sum_smul]
  simp only [hpow, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul R]

/-- Unconditional telescoping identity for `kolyvaginDerivElem` before imposing `γ ^ d = 1`
(`thm:kolyvagin-deriv-telescoping`). -/
theorem kolyvaginDeriv_telescoping_general (R : Type*) [CommRing R] {G : Type*} [Monoid G]
    (γ : G) (d : ℕ) :
    (MonoidAlgebra.single γ (1 : R) - 1) * kolyvaginDerivElem R γ d +
        cyclicNormElem R γ d =
      MonoidAlgebra.single (γ ^ d) (d : R) +
        (1 - MonoidAlgebra.single (γ ^ d) (1 : R)) := by
  induction d with
  | zero =>
    simp [← MonoidAlgebra.one_def]
  | succ d ih =>
    calc
      (MonoidAlgebra.single γ (1 : R) - 1) * kolyvaginDerivElem R γ (d + 1) +
          cyclicNormElem R γ (d + 1)
        = ((MonoidAlgebra.single γ (1 : R) - 1) * kolyvaginDerivElem R γ d +
            cyclicNormElem R γ d) +
            (MonoidAlgebra.single γ (1 : R) * MonoidAlgebra.single (γ ^ d) (d : R) -
              MonoidAlgebra.single (γ ^ d) (d : R) +
              MonoidAlgebra.single (γ ^ d) (1 : R)) := by
          rw [kolyvaginDerivElem_succ, cyclicNormElem_succ, mul_add]
          rw [sub_mul (MonoidAlgebra.single γ (1 : R)) 1 (MonoidAlgebra.single (γ ^ d) (d : R))]
          rw [one_mul]
          abel
      _ = MonoidAlgebra.single (γ ^ (d + 1)) ((d + 1 : ℕ) : R) +
            (1 - MonoidAlgebra.single (γ ^ (d + 1)) (1 : R)) := by
          rw [ih, MonoidAlgebra.single_mul_single, ← pow_succ', one_mul]
          rw [Nat.cast_add, Nat.cast_one, MonoidAlgebra.single_add]
          abel

/-- **Kolyvagin's Fundamental Telescoping Identity** (Rubin 2000, Lemma 4.4.1;
`thm:kolyvagin-deriv-telescoping`): when `γ ^ d = 1`,
`([γ] - 1) * D_{γ, d} = d • 1 - N_{γ, d}` in `MonoidAlgebra R G`. -/
theorem kolyvaginDeriv_telescoping (R : Type*) [CommRing R] {G : Type*} [Monoid G]
    {γ : G} {d : ℕ} (hγ : γ ^ d = 1) :
    (MonoidAlgebra.single γ (1 : R) - 1) * kolyvaginDerivElem R γ d =
      (d : R) • (1 : MonoidAlgebra R G) - cyclicNormElem R γ d := by
  have hgen := kolyvaginDeriv_telescoping_general R γ d
  rw [hγ, ← MonoidAlgebra.one_def, sub_self, add_zero] at hgen
  have h1 : MonoidAlgebra.single (1 : G) (d : R) = (d : R) • (1 : MonoidAlgebra R G) := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]
  rw [h1] at hgen
  exact eq_sub_of_add_eq hgen

/-- Right-hand version of Kolyvagin's telescoping identity in any monoid `G` when `γ ^ d = 1`
(`thm:kolyvagin-deriv-telescoping`). -/
theorem kolyvaginDeriv_telescoping_right (R : Type*) [CommRing R] {G : Type*} [Monoid G]
    {γ : G} {d : ℕ} (hγ : γ ^ d = 1) :
    kolyvaginDerivElem R γ d * (MonoidAlgebra.single γ (1 : R) - 1) =
      (d : R) • (1 : MonoidAlgebra R G) - cyclicNormElem R γ d := by
  have hcomm :
      kolyvaginDerivElem R γ d * (MonoidAlgebra.single γ (1 : R) - 1) =
        (MonoidAlgebra.single γ (1 : R) - 1) * kolyvaginDerivElem R γ d := by
    rw [mul_sub, sub_mul, mul_one, one_mul, kolyvaginDerivElem_def]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ Sub.sub (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    rw [← pow_succ, ← pow_succ', mul_one, one_mul]
  rw [hcomm, kolyvaginDeriv_telescoping R hγ]

/-- Multi-prime Kolyvagin derivative operator `D_𝔯 = ∏_{(γ_ℓ, d_ℓ) ∈ 𝔯} D_{γ_ℓ, d_ℓ}` over a list
of commuting cyclic factors in `MonoidAlgebra R G` (`def:kolyvagin-deriv-operators`). -/
@[expose] noncomputable def multiPrimeKolyvaginDeriv (R : Type*) [CommRing R]
    {G : Type*} [CommMonoid G] (𝔯 : List (G × ℕ)) : MonoidAlgebra R G :=
  (𝔯.map fun p ↦ kolyvaginDerivElem R p.1 p.2).prod

/-- Empty list gives `multiPrimeKolyvaginDeriv R [] = 1` (`def:kolyvagin-deriv-operators`). -/
@[simp]
theorem multiPrimeKolyvaginDeriv_nil (R : Type*) [CommRing R] {G : Type*} [CommMonoid G] :
    multiPrimeKolyvaginDeriv R ([] : List (G × ℕ)) = 1 :=
  rfl

/-- Cons recursion for `multiPrimeKolyvaginDeriv` (`def:kolyvagin-deriv-operators`). -/
@[simp]
theorem multiPrimeKolyvaginDeriv_cons (R : Type*) [CommRing R] {G : Type*} [CommMonoid G]
    (p : G × ℕ) (𝔯 : List (G × ℕ)) :
    multiPrimeKolyvaginDeriv R (p :: 𝔯) =
      kolyvaginDerivElem R p.1 p.2 * multiPrimeKolyvaginDeriv R 𝔯 :=
  rfl

/-- Multiplicativity of `multiPrimeKolyvaginDeriv` under list concatenation
(`prop:kolyvagin-multi-prime-telescoping`). -/
theorem multiPrimeKolyvaginDeriv_append (R : Type*) [CommRing R] {G : Type*} [CommMonoid G]
    (𝔯₁ 𝔯₂ : List (G × ℕ)) :
    multiPrimeKolyvaginDeriv R (𝔯₁ ++ 𝔯₂) =
      multiPrimeKolyvaginDeriv R 𝔯₁ * multiPrimeKolyvaginDeriv R 𝔯₂ := by
  simp [multiPrimeKolyvaginDeriv, List.map_append, List.prod_append]

/-- Appending a single cyclic factor `(γ, d)` multiplies `multiPrimeKolyvaginDeriv` by `D_{γ, d}`
(`prop:kolyvagin-multi-prime-telescoping`). -/
theorem multiPrimeKolyvaginDeriv_concat (R : Type*) [CommRing R] {G : Type*} [CommMonoid G]
    (𝔯 : List (G × ℕ)) (γ : G) (d : ℕ) :
    multiPrimeKolyvaginDeriv R (𝔯 ++ [(γ, d)]) =
      multiPrimeKolyvaginDeriv R 𝔯 * kolyvaginDerivElem R γ d := by
  rw [multiPrimeKolyvaginDeriv_append]
  simp

/-- Permutation invariance of `multiPrimeKolyvaginDeriv` (`prop:kolyvagin-multi-prime-telescoping`).
-/
theorem multiPrimeKolyvaginDeriv_perm (R : Type*) [CommRing R] {G : Type*} [CommMonoid G]
    {𝔯₁ 𝔯₂ : List (G × ℕ)} (h : 𝔯₁.Perm 𝔯₂) :
    multiPrimeKolyvaginDeriv R 𝔯₁ = multiPrimeKolyvaginDeriv R 𝔯₂ :=
  (h.map _).prod_eq

/-- Multi-prime telescoping relation `([γ_ℓ] - 1) * D_{𝔯 ℓ} = d_ℓ • D_𝔯 - N_ℓ * D_𝔯`
(`prop:kolyvagin-multi-prime-telescoping`). -/
theorem multiPrimeKolyvaginDeriv_telescoping (R : Type*) [CommRing R]
    {G : Type*} [CommMonoid G] (𝔯 : List (G × ℕ)) {γ : G} {d : ℕ} (hγ : γ ^ d = 1) :
    (MonoidAlgebra.single γ (1 : R) - 1) * multiPrimeKolyvaginDeriv R (𝔯 ++ [(γ, d)]) =
      (d : R) • multiPrimeKolyvaginDeriv R 𝔯 -
        cyclicNormElem R γ d * multiPrimeKolyvaginDeriv R 𝔯 := by
  rw [multiPrimeKolyvaginDeriv_concat, mul_comm (multiPrimeKolyvaginDeriv R 𝔯)]
  rw [← mul_assoc, kolyvaginDeriv_telescoping R hγ, sub_mul, smul_mul_assoc, one_mul]

/-- Finite-set multi-prime Kolyvagin derivative operator `D_s = ∏_{q ∈ s} D_{γ q, d q}`
(`def:kolyvagin-deriv-operators`). -/
@[expose] noncomputable def finsetKolyvaginDeriv (R : Type*) [CommRing R]
    {G : Type*} [CommMonoid G] {ι : Type*} (γ : ι → G) (d : ι → ℕ) (s : Finset ι) :
    MonoidAlgebra R G :=
  ∏ q ∈ s, kolyvaginDerivElem R (γ q) (d q)

/-- Empty conductor gives `finsetKolyvaginDeriv R γ d ∅ = 1` (`def:kolyvagin-deriv-operators`). -/
@[simp]
theorem finsetKolyvaginDeriv_empty (R : Type*) [CommRing R] {G : Type*} [CommMonoid G]
    {ι : Type*} (γ : ι → G) (d : ι → ℕ) :
    finsetKolyvaginDeriv R γ d ∅ = 1 :=
  rfl

/-- Inserting a fresh prime `q ∉ s` multiplies `finsetKolyvaginDeriv` by `D_{γ q, d q}`
(`prop:kolyvagin-multi-prime-telescoping`). -/
theorem finsetKolyvaginDeriv_insert (R : Type*) [CommRing R] {G : Type*} [CommMonoid G]
    {ι : Type*} [DecidableEq ι] (γ : ι → G) (d : ι → ℕ) {q : ι} {s : Finset ι} (hq : q ∉ s) :
    finsetKolyvaginDeriv R γ d (insert q s) =
      kolyvaginDerivElem R (γ q) (d q) * finsetKolyvaginDeriv R γ d s :=
  Finset.prod_insert hq

/-- Telescoping relation for `finsetKolyvaginDeriv` upon inserting `q ∉ s` with `γ q ^ d q = 1`
(`prop:kolyvagin-multi-prime-telescoping`). -/
theorem finsetKolyvaginDeriv_telescoping (R : Type*) [CommRing R] {G : Type*} [CommMonoid G]
    {ι : Type*} [DecidableEq ι] (γ : ι → G) (d : ι → ℕ) {q : ι} {s : Finset ι}
    (hq : q ∉ s) (hγ : γ q ^ d q = 1) :
    (MonoidAlgebra.single (γ q) (1 : R) - 1) * finsetKolyvaginDeriv R γ d (insert q s) =
      (d q : R) • finsetKolyvaginDeriv R γ d s -
        cyclicNormElem R (γ q) (d q) * finsetKolyvaginDeriv R γ d s := by
  rw [finsetKolyvaginDeriv_insert R γ d hq, ← mul_assoc, kolyvaginDeriv_telescoping R hγ]
  rw [sub_mul, smul_mul_assoc, one_mul]

end GroupRingOperators

/-! ### 2. Galois-Equivariant Kolyvagin Cocycle Descent Modulo `M` (Rubin 2000, Lemma 4.4.2) -/

section CocycleDescent

/-- In any commutative `R`-algebra `A`, evaluating `P : R[X]` at `x : A` differs from `P.eval 1`
by a multiple of `x - 1` (`lem:kolyvagin-poly-eval-diff`). -/
theorem kolyvaginPoly_exists_sub_eval_one {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P : R[X]) (x : A) :
    ∃ Q : R[X],
      Polynomial.aeval x P =
        (x - 1) * Polynomial.aeval x Q + algebraMap R A (P.eval 1) := by
  obtain ⟨Q, hQ⟩ : Polynomial.X - Polynomial.C (1 : R) ∣ P - Polynomial.C (P.eval 1) :=
    Polynomial.X_sub_C_dvd_sub_C_eval
  refine ⟨Q, ?_⟩
  have hP : P = (Polynomial.X - Polynomial.C (1 : R)) * Q + Polynomial.C (P.eval 1) :=
    eq_add_of_sub_eq hQ
  calc
    Polynomial.aeval x P =
        Polynomial.aeval x
          ((Polynomial.X - Polynomial.C (1 : R)) * Q + Polynomial.C (P.eval 1)) := by
      rw [← hP]
    _ = (x - 1) * Polynomial.aeval x Q + algebraMap R A (P.eval 1) := by
      simp [map_add, map_mul, map_sub]

/-- Quadratic Hecke Euler polynomial `P_ℓ(X) = 1 - a_ℓ X + ℓ X ^ 2` attached to a prime `ℓ` and
Hecke eigenvalue `a_ℓ : R` (`lem:kolyvagin-poly-eval-diff`). -/
@[expose] noncomputable def kolyvaginQuadraticEulerPoly (R : Type*) [CommRing R] (a_ℓ : R) (ℓ : ℕ) :
    R[X] :=
  1 - Polynomial.C a_ℓ * Polynomial.X + Polynomial.C (ℓ : R) * Polynomial.X ^ 2

/-- Kolyvagin prime congruence: when `a_ℓ - (ℓ + 1) ∈ Ideal.span {M}`, the quadratic Euler
polynomial satisfies `P_ℓ(1) ∈ Ideal.span {M}` (`lem:kolyvagin-poly-eval-diff`). -/
theorem kolyvaginQuadraticEulerPoly_eval_one_mem_span {R : Type*} [CommRing R]
    {M a_ℓ : R} {ℓ : ℕ} (ha : a_ℓ - ((ℓ : R) + 1) ∈ Ideal.span {M}) :
    (kolyvaginQuadraticEulerPoly R a_ℓ ℓ).eval 1 ∈ Ideal.span {M} := by
  have heval :
      (kolyvaginQuadraticEulerPoly R a_ℓ ℓ).eval 1 = -(a_ℓ - ((ℓ : R) + 1)) := by
    simp [kolyvaginQuadraticEulerPoly]
    ring
  rw [heval]
  exact neg_mem ha

section ModuleActions

variable {R G H : Type*} [CommRing R] [CommMonoid G] [AddCommGroup H]
  [Module R H] [Module (MonoidAlgebra R G) H] [IsScalarTower R (MonoidAlgebra R G) H]

private theorem span_singleton_smul_mem_smul_top {M r : R}
    (hr : r ∈ Ideal.span {M}) (y : H) :
    r • y ∈ (M • ⊤ : Submodule R H) := by
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [mul_smul]
  exact Submodule.smul_mem_pointwise_smul (k • y) M (⊤ : Submodule R H) trivial

private theorem monoidAlgebra_smul_mem_smul_top (M : R) (α : MonoidAlgebra R G) {y : H}
    (hy : y ∈ (M • ⊤ : Submodule R H)) :
    α • y ∈ (M • ⊤ : Submodule R H) := by
  rw [Submodule.mem_smul_pointwise_iff_exists] at hy ⊢
  obtain ⟨z, _, rfl⟩ := hy
  refine ⟨α • z, trivial, ?_⟩
  have hcomm : α • (M • z) = M • (α • z) := by
    rw [← algebraMap_smul (MonoidAlgebra R G) M z, ← algebraMap_smul (MonoidAlgebra R G) M (α • z)]
    rw [← mul_smul, ← mul_smul, Commute.all]
  exact hcomm.symm

/-- When `(x - 1) • y ∈ M • ⊤`, `aeval x P` acts on `[y] ∈ H ⧸ (M • ⊤)` as scalar multiplication
by `P.eval 1` (`lem:kolyvagin-poly-eval-diff`). -/
theorem kolyvaginDeriv_aeval_quotient_eq_eval_one (M : R) (P : R[X]) (x : MonoidAlgebra R G)
    {y : H} (hfix : (x - 1) • y ∈ (M • ⊤ : Submodule R H)) :
    Submodule.Quotient.mk (p := (M • ⊤ : Submodule R H)) ((Polynomial.aeval x P) • y) =
      (P.eval 1) • Submodule.Quotient.mk (p := (M • ⊤ : Submodule R H)) y := by
  obtain ⟨Q, hQ⟩ := kolyvaginPoly_exists_sub_eval_one P x
  rw [hQ, add_smul, mul_comm (x - 1), mul_smul, algebraMap_smul, Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_smul (M • ⊤ : Submodule R H) (P.eval 1) y]
  have hz :
      Submodule.Quotient.mk (p := (M • ⊤ : Submodule R H))
          (Polynomial.aeval x Q • ((x - 1) • y)) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact monoidAlgebra_smul_mem_smul_top M (Polynomial.aeval x Q) hfix
  rw [hz, zero_add]

/-- Exact Euler-system difference formula for `(γ_ℓ - 1) • (D_{𝔯 ℓ} • c_{𝔯 ℓ})` prior to
quotienting modulo `M` (`thm:kolyvagin-cocycle-descent`). -/
theorem kolyvaginDeriv_eulerSystem_diff (𝔯 : List (G × ℕ)) {γ_ℓ frobInv : G} {d_ℓ : ℕ}
    (hγ : γ_ℓ ^ d_ℓ = 1) (P_ℓ : R[X]) {c_𝔯 c_𝔯ℓ : H}
    (hES : cyclicNormElem R γ_ℓ d_ℓ • c_𝔯ℓ =
      (Polynomial.aeval (MonoidAlgebra.single frobInv (1 : R)) P_ℓ) • c_𝔯) :
    (MonoidAlgebra.single γ_ℓ (1 : R) - 1) •
        (multiPrimeKolyvaginDeriv R (𝔯 ++ [(γ_ℓ, d_ℓ)]) • c_𝔯ℓ) =
      (d_ℓ : R) • (multiPrimeKolyvaginDeriv R 𝔯 • c_𝔯ℓ) -
        (Polynomial.aeval (MonoidAlgebra.single frobInv (1 : R)) P_ℓ) •
          (multiPrimeKolyvaginDeriv R 𝔯 • c_𝔯) := by
  rw [← mul_smul, multiPrimeKolyvaginDeriv_telescoping R 𝔯 hγ, sub_smul, smul_assoc]
  rw [mul_comm (cyclicNormElem R γ_ℓ d_ℓ), mul_smul, hES, ← mul_smul]
  rw [mul_comm (multiPrimeKolyvaginDeriv R 𝔯), mul_smul]

/-- **Kolyvagin Cocycle Descent Congruence** (Rubin 2000, Lemma 4.4.2;
`thm:kolyvagin-cocycle-descent`): when `(d_ℓ : R) ∈ Ideal.span {M}` and `Frob_ℓ⁻¹` acts trivially on
`[D_𝔯 • c_𝔯]` modulo `M`, the coboundary `([γ_ℓ] - 1) • (D_{𝔯 ℓ} • c_{𝔯 ℓ})` reduces in
`H ⧸ (M • ⊤)` to `- P_ℓ(1) • [D_𝔯 • c_𝔯]`. -/
theorem kolyvaginDeriv_quotient_eq_neg_eval_one (M : R) (𝔯 : List (G × ℕ)) {γ_ℓ frobInv : G}
    {d_ℓ : ℕ} (hγ : γ_ℓ ^ d_ℓ = 1) (hd : (d_ℓ : R) ∈ Ideal.span {M}) (P_ℓ : R[X]) {c_𝔯 c_𝔯ℓ : H}
    (hES : cyclicNormElem R γ_ℓ d_ℓ • c_𝔯ℓ =
      (Polynomial.aeval (MonoidAlgebra.single frobInv (1 : R)) P_ℓ) • c_𝔯)
    (hFrob : (MonoidAlgebra.single frobInv (1 : R) - 1) •
      (multiPrimeKolyvaginDeriv R 𝔯 • c_𝔯) ∈ (M • ⊤ : Submodule R H)) :
    Submodule.Quotient.mk (p := (M • ⊤ : Submodule R H))
        ((MonoidAlgebra.single γ_ℓ (1 : R) - 1) •
          (multiPrimeKolyvaginDeriv R (𝔯 ++ [(γ_ℓ, d_ℓ)]) • c_𝔯ℓ)) =
      -(P_ℓ.eval 1) •
        Submodule.Quotient.mk (p := (M • ⊤ : Submodule R H))
          (multiPrimeKolyvaginDeriv R 𝔯 • c_𝔯) := by
  rw [kolyvaginDeriv_eulerSystem_diff 𝔯 hγ P_ℓ hES, Submodule.Quotient.mk_sub]
  have hd_zero :
      Submodule.Quotient.mk (p := (M • ⊤ : Submodule R H))
          ((d_ℓ : R) • (multiPrimeKolyvaginDeriv R 𝔯 • c_𝔯ℓ)) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact span_singleton_smul_mem_smul_top hd _
  rw [hd_zero, zero_sub, kolyvaginDeriv_aeval_quotient_eq_eval_one M P_ℓ _ hFrob, neg_smul]

/-- **Galois Invariance of Kolyvagin Derivative Classes Modulo `M`** (Rubin 2000, Lemma 4.4.2;
`thm:kolyvagin-cocycle-descent`): under the Kolyvagin prime condition `(d_ℓ : R) ∈ Ideal.span {M}`
and `P_ℓ(1) ∈ Ideal.span {M}`, `([γ_ℓ] - 1) • (D_{𝔯 ℓ} • c_{𝔯 ℓ})` vanishes in `H ⧸ (M • ⊤)`. -/
theorem kolyvaginDeriv_quotient_eq_zero_of_eval_one_mem (M : R) (𝔯 : List (G × ℕ))
    {γ_ℓ frobInv : G} {d_ℓ : ℕ} (hγ : γ_ℓ ^ d_ℓ = 1) (hd : (d_ℓ : R) ∈ Ideal.span {M})
    (P_ℓ : R[X]) (hP : P_ℓ.eval 1 ∈ Ideal.span {M}) {c_𝔯 c_𝔯ℓ : H}
    (hES : cyclicNormElem R γ_ℓ d_ℓ • c_𝔯ℓ =
      (Polynomial.aeval (MonoidAlgebra.single frobInv (1 : R)) P_ℓ) • c_𝔯)
    (hFrob : (MonoidAlgebra.single frobInv (1 : R) - 1) •
      (multiPrimeKolyvaginDeriv R 𝔯 • c_𝔯) ∈ (M • ⊤ : Submodule R H)) :
    Submodule.Quotient.mk (p := (M • ⊤ : Submodule R H))
        ((MonoidAlgebra.single γ_ℓ (1 : R) - 1) •
          (multiPrimeKolyvaginDeriv R (𝔯 ++ [(γ_ℓ, d_ℓ)]) • c_𝔯ℓ)) = 0 := by
  rw [kolyvaginDeriv_quotient_eq_neg_eval_one M 𝔯 hγ hd P_ℓ hES hFrob]
  rw [neg_smul, ← Submodule.Quotient.mk_smul (M • ⊤ : Submodule R H), neg_eq_zero]
  rw [Submodule.Quotient.mk_eq_zero]
  exact span_singleton_smul_mem_smul_top hP _

/-- If every generator in `S ⊆ G` fixes `y : H` modulo `M • ⊤`, then every `g ∈ Submonoid.closure S`
fixes `y` modulo `M • ⊤` (`thm:kolyvagin-inductive-invariance`). -/
theorem kolyvaginDeriv_submonoid_closure_mem_smul_top (M : R) {S : Set G} {y : H}
    (hgen : ∀ g ∈ S, (MonoidAlgebra.single g (1 : R) - 1) • y ∈ (M • ⊤ : Submodule R H))
    {g : G} (hg : g ∈ Submonoid.closure S) :
    (MonoidAlgebra.single g (1 : R) - 1) • y ∈ (M • ⊤ : Submodule R H) := by
  refine Submonoid.closure_induction ?_ ?_ ?_ hg
  · intro x hx
    exact hgen x hx
  · simp [← MonoidAlgebra.one_def]
  · intro x₁ x₂ _ _ ih₁ ih₂
    have hsplit :
        MonoidAlgebra.single (x₁ * x₂) (1 : R) - 1 =
          MonoidAlgebra.single x₁ (1 : R) * (MonoidAlgebra.single x₂ (1 : R) - 1) +
            (MonoidAlgebra.single x₁ (1 : R) - 1) := by
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]
      abel
    rw [hsplit, add_smul, mul_smul]
    exact add_mem (monoidAlgebra_smul_mem_smul_top M _ ih₂) ih₁

/-- **Multi-Prime Inductive Galois Invariance** (Rubin 2000, Lemma 4.4.2;
`thm:kolyvagin-inductive-invariance`): for an Euler system `c : Finset ι → H` over Kolyvagin
conductors `s` where `frobInv t q ∈ Submonoid.closure (γ '' ↑t)`, every element
`g ∈ Submonoid.closure (γ '' ↑s)` fixes `[D_s • c s]` in `H ⧸ (M • ⊤)`. -/
theorem kolyvaginDeriv_finset_inductive_invariance {ι : Type*} [DecidableEq ι]
    (M : R) (γ : ι → G) (d : ι → ℕ) (P : ι → R[X]) (frobInv : Finset ι → ι → G)
    (c : Finset ι → H) (hγ : ∀ q, γ q ^ d q = 1) (hd : ∀ q, (d q : R) ∈ Ideal.span {M})
    (hP : ∀ q, (P q).eval 1 ∈ Ideal.span {M})
    (hfrob : ∀ (t : Finset ι) (q : ι), q ∉ t → frobInv t q ∈ Submonoid.closure (γ '' (t : Set ι)))
    (hES : ∀ (t : Finset ι) (q : ι), q ∉ t →
      cyclicNormElem R (γ q) (d q) • c (insert q t) =
        (Polynomial.aeval (MonoidAlgebra.single (frobInv t q) (1 : R)) (P q)) • c t) :
    ∀ (s : Finset ι) {g : G}, g ∈ Submonoid.closure (γ '' (s : Set ι)) →
      (MonoidAlgebra.single g (1 : R) - 1) • (finsetKolyvaginDeriv R γ d s • c s) ∈
        (M • ⊤ : Submodule R H) := by
  intro s
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro g hg
    refine kolyvaginDeriv_submonoid_closure_mem_smul_top M ?_ hg
    rintro _ ⟨q, hqs, rfl⟩
    have hq_mem : q ∈ s := Finset.mem_coe.mp hqs
    set t := s.erase q
    have hqt : q ∉ t := Finset.notMem_erase q s
    have hins : insert q t = s := Finset.insert_erase hq_mem
    have hcard : t.card < n := by
      rw [← hn]
      exact Finset.card_erase_lt_of_mem hq_mem
    have ih_t :
        (MonoidAlgebra.single (frobInv t q) (1 : R) - 1) •
            (finsetKolyvaginDeriv R γ d t • c t) ∈ (M • ⊤ : Submodule R H) :=
      ih t.card hcard t rfl (hfrob t q hqt)
    rw [← hins, ← mul_smul, finsetKolyvaginDeriv_telescoping R γ d hqt (hγ q)]
    rw [sub_smul, smul_assoc, mul_comm (cyclicNormElem R (γ q) (d q)), mul_smul, hES t q hqt]
    rw [← mul_smul, mul_comm (finsetKolyvaginDeriv R γ d t), mul_smul]
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have hd_zero :
        Submodule.Quotient.mk (p := (M • ⊤ : Submodule R H))
            ((d q : R) • (finsetKolyvaginDeriv R γ d t • c (insert q t))) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact span_singleton_smul_mem_smul_top (hd q) _
    rw [hd_zero, zero_sub, kolyvaginDeriv_aeval_quotient_eq_eval_one M (P q) _ ih_t]
    rw [← Submodule.Quotient.mk_smul (M • ⊤ : Submodule R H), neg_eq_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    exact span_singleton_smul_mem_smul_top (hP q) _

end ModuleActions

end CocycleDescent

/-! ### 3. Rubin's Finite-Level Euler System Annihilation Theorem (Rubin 2000, Theorem 2.2.2) -/

section FiniteLevelSelmerAnnihilation

private theorem dvr_pow_le_of_pow_dvd {O : Type*} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : Irreducible ϖ) {k M : ℕ} (hdvd : ϖ ^ k ∣ ϖ ^ M) :
    k ≤ M := by
  by_contra hlt
  have hlt' : M < k := Nat.lt_of_not_ge hlt
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt')
  rw [hr] at hdvd
  have hpow : ϖ ^ (M + 1 + r) = ϖ ^ M * (ϖ * ϖ ^ r) := by
    ring
  rw [hpow] at hdvd
  have hdvd1 : ϖ * ϖ ^ r ∣ 1 := by
    refine (mul_dvd_mul_iff_left (pow_ne_zero M hϖ.ne_zero)).mp ?_
    simpa using hdvd
  obtain ⟨c, hc⟩ := hdvd1
  have hu : IsUnit ϖ := isUnit_of_dvd_one ⟨ϖ ^ r * c, by linear_combination hc⟩
  exact hϖ.not_isUnit hu

/-- Classification of nonzero `O`-submodules of `O ⧸ Ideal.span {ϖ ^ M}` over a discrete valuation
ring `(O, ϖ)` together with annihilator and orthogonal-complement valuation bounds
(`lem:kolyvagin-dvr-quotient-submodule`). -/
theorem kolyvaginDvr_quotient_submodule_structure {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (M : ℕ)
    (N : Submodule O (O ⧸ Ideal.span {ϖ ^ M})) (hN : N ≠ ⊥) :
    ∃ d : ℕ,
      1 ≤ d ∧
      d ≤ M ∧
      (∀ b ∈ N, (ϖ ^ d) • b = 0) ∧
      (∀ a : O ⧸ Ideal.span {ϖ ^ M},
        (∀ b ∈ N, a * b = 0) →
          a ∈ (ϖ ^ d) • (⊤ : Submodule O (O ⧸ Ideal.span {ϖ ^ M}))) := by
  let π : O →ₗ[O] O ⧸ Ideal.span {ϖ ^ M} :=
    (Ideal.Quotient.mkₐ O (Ideal.span {ϖ ^ M})).toLinearMap
  let I : Ideal O := N.comap π
  have hϖM_mem : ϖ ^ M ∈ I := by
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ M) ∈ N
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact N.zero_mem
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hϖM_mem
    exact pow_ne_zero M hϖ.ne_zero hϖM_mem
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI_ne hϖ
  have hkM : k ≤ M := by
    apply dvr_pow_le_of_pow_dvd hϖ
    rw [← Ideal.mem_span_singleton, ← hk]
    exact hϖM_mem
  refine ⟨M - k, ?_, Nat.sub_le M k, ?_, ?_⟩
  · by_contra hd0
    have hk_eq : k = M := by
      omega
    obtain ⟨b, hbN, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hyI : y ∈ I := hbN
    rw [hk, hk_eq] at hyI
    exact hb0 (Ideal.Quotient.eq_zero_iff_mem.mpr hyI)
  · intro b hbN
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hyI : y ∈ I := hbN
    rw [hk, Ideal.mem_span_singleton] at hyI
    obtain ⟨c, rfl⟩ := hyI
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ (M - k) * (ϖ ^ k * c)) = 0
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hkM]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self _))
  · intro a ha
    have hgen_mem : Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ k) ∈ N := by
      change ϖ ^ k ∈ I
      rw [hk]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hprod := ha _ hgen_mem
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hprod
    have hsplit : ϖ ^ M = ϖ ^ (M - k) * ϖ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkM]
    rw [hsplit] at hprod
    have hdvd : ϖ ^ (M - k) ∣ x :=
      (mul_dvd_mul_iff_right (pow_ne_zero k hϖ.ne_zero)).mp hprod
    obtain ⟨z, rfl⟩ := hdvd
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) z, trivial, ?_⟩
    rfl

/-- Every nonzero element `x₀` of an `O`-submodule `S` killed by `ϖ ^ M` generates a nonzero
`ϖ`-torsion element inside `S` (`lem:kolyvagin-dvr-quotient-submodule`). -/
theorem kolyvaginDvr_exists_torsion_of_ne_zero {O M_mod : Type*} [CommRing O]
    [AddCommGroup M_mod] [Module O M_mod] (ϖ : O) (S : Submodule O M_mod) :
    ∀ (M : ℕ) {x₀ : M_mod}, x₀ ∈ S → x₀ ≠ 0 → (ϖ ^ M) • x₀ = 0 →
      ∃ s ∈ S, s ≠ 0 ∧ ϖ • s = 0 := by
  intro M
  induction M with
  | zero =>
    intro x₀ _ hx₀ h0
    rw [pow_zero, one_smul] at h0
    exact False.elim (hx₀ h0)
  | succ M ih =>
    intro x₀ hx₀S hx₀ hpow
    by_cases h1 : ϖ • x₀ = 0
    · exact ⟨x₀, hx₀S, hx₀, h1⟩
    · have hpow' : (ϖ ^ M) • (ϖ • x₀) = 0 := by
        rw [← mul_smul, ← pow_succ]
        exact hpow
      exact ih (S.smul_mem ϖ hx₀S) h1 hpow'

/-- **Poitou–Tate Local Reciprocity Datum for Kolyvagin Derivative Classes** over a discrete
valuation ring `(O, ϖ)` (`def:kolyvagin-reciprocity-datum`): packages a `ϖ ^ M`-torsion dual strict
Selmer module `S_dual`, global relaxed cohomology modules `H_global 𝔯` carrying Kolyvagin classes
`κ_𝔯`, finite/singular local maps into `O ⧸ (ϖ ^ M)`, and the global reciprocity sum law
`∑_{q ∈ 𝔯} ∂_q(x) · loc_q(s) = 0`. -/
structure KolyvaginLocalReciprocity
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (PrimeIdx : Type v) [DecidableEq PrimeIdx]
    (S_dual : Type w) [AddCommGroup S_dual] [Module O S_dual]
    (H_global : Finset PrimeIdx → Type z)
    [∀ 𝔯, AddCommGroup (H_global 𝔯)] [∀ 𝔯, Module O (H_global 𝔯)] where
  /-- Fixed uniformizer `ϖ` of `O`. -/
  ϖ : O
  /-- Irreducibility (uniformizer property) of `ϖ`. -/
  irreducible_ϖ : Irreducible ϖ
  /-- Finite-level torsion precision `M` for local cohomology `O ⧸ Ideal.span {ϖ ^ M}`. -/
  truncExp : ℕ
  /-- Finite-level `ϖ ^ M`-torsion bound on `S_dual`. -/
  torsion_bound : ∀ s : S_dual, (ϖ ^ truncExp) • s = 0
  /-- Kolyvagin derivative cohomology classes `κ_𝔯 ∈ H_global 𝔯`. -/
  kolyvaginClass : (𝔯 : Finset PrimeIdx) → H_global 𝔯
  /-- Finite local restriction map `loc_ℓ : S_dual →ₗ[O] O ⧸ (ϖ ^ M)` at Kolyvagin prime `ℓ`. -/
  locFin : PrimeIdx → (S_dual →ₗ[O] O ⧸ Ideal.span {ϖ ^ truncExp})
  /-- Singular local residue map `∂_ℓ : H_global 𝔯 →ₗ[O] O ⧸ (ϖ ^ M)` at Kolyvagin prime `ℓ`. -/
  locSing : (𝔯 : Finset PrimeIdx) → PrimeIdx →
    (H_global 𝔯 →ₗ[O] O ⧸ Ideal.span {ϖ ^ truncExp})
  /-- Global Poitou–Tate reciprocity sum law `∑_{q ∈ 𝔯} ∂_q(x) · loc_q(s) = 0`. -/
  global_reciprocity : ∀ (𝔯 : Finset PrimeIdx) (x : H_global 𝔯) (s : S_dual),
    ∑ q ∈ 𝔯, locSing 𝔯 q x * locFin q s = 0

section ReciprocityAPI

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {PrimeIdx : Type v} [DecidableEq PrimeIdx]
  {S_dual : Type w} [AddCommGroup S_dual] [Module O S_dual]
  {H_global : Finset PrimeIdx → Type z}
  [∀ 𝔯, AddCommGroup (H_global 𝔯)] [∀ 𝔯, Module O (H_global 𝔯)]

/-- The restricted dual Selmer submodule `S_𝔯 = ⋂_{q ∈ 𝔯} ker(loc_q)` of classes vanishing locally
at all primes of `𝔯` (`def:kolyvagin-reciprocity-datum`). -/
@[expose] def KolyvaginLocalReciprocity.restrictedDualSelmer
    (D : KolyvaginLocalReciprocity O PrimeIdx S_dual H_global)
    (𝔯 : Finset PrimeIdx) : Submodule O S_dual where
  carrier := {s : S_dual | ∀ q ∈ 𝔯, D.locFin q s = 0}
  add_mem' ha hb q hq := by
    rw [map_add, ha q hq, hb q hq, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c _ hs q hq := by
    rw [map_smul, hs q hq, smul_zero]

/-- Membership in `D.restrictedDualSelmer 𝔯` (`def:kolyvagin-reciprocity-datum`). -/
@[simp]
theorem KolyvaginLocalReciprocity.mem_restrictedDualSelmer
    (D : KolyvaginLocalReciprocity O PrimeIdx S_dual H_global)
    (𝔯 : Finset PrimeIdx) (s : S_dual) :
    s ∈ D.restrictedDualSelmer 𝔯 ↔ ∀ q ∈ 𝔯, D.locFin q s = 0 :=
  Iff.rfl

/-- At the empty conductor `∅`, `D.restrictedDualSelmer ∅ = ⊤` (`def:kolyvagin-reciprocity-datum`).
-/
@[simp]
theorem KolyvaginLocalReciprocity.restrictedDualSelmer_empty
    (D : KolyvaginLocalReciprocity O PrimeIdx S_dual H_global) :
    D.restrictedDualSelmer ∅ = ⊤ := by
  ext s
  simp

/-- Membership in `D.restrictedDualSelmer (insert ℓ 𝔯)` splits as vanishing at `ℓ` and membership
in `D.restrictedDualSelmer 𝔯` (`def:kolyvagin-reciprocity-datum`). -/
theorem KolyvaginLocalReciprocity.mem_restrictedDualSelmer_insert
    (D : KolyvaginLocalReciprocity O PrimeIdx S_dual H_global)
    (ℓ : PrimeIdx) (𝔯 : Finset PrimeIdx) (s : S_dual) :
    s ∈ D.restrictedDualSelmer (insert ℓ 𝔯) ↔
      D.locFin ℓ s = 0 ∧ s ∈ D.restrictedDualSelmer 𝔯 := by
  simp

/-- Single-prime collapse of Poitou–Tate global reciprocity: when `s ∈ D.restrictedDualSelmer 𝔯` and
`ℓ ∉ 𝔯`, every term `q ∈ 𝔯` in `∑_{q ∈ insert ℓ 𝔯} ∂_q(x) · loc_q(s) = 0` vanishes, leaving
`∂_ℓ(x) · loc_ℓ(s) = 0` (`def:kolyvagin-reciprocity-datum`). -/
theorem KolyvaginLocalReciprocity.reciprocity_single_new_prime
    (D : KolyvaginLocalReciprocity O PrimeIdx S_dual H_global)
    {𝔯 : Finset PrimeIdx} {ℓ : PrimeIdx} (hℓ : ℓ ∉ 𝔯)
    (x : H_global (insert ℓ 𝔯)) {s : S_dual} (hs : s ∈ D.restrictedDualSelmer 𝔯) :
    D.locSing (insert ℓ 𝔯) ℓ x * D.locFin ℓ s = 0 := by
  have hrec := D.global_reciprocity (insert ℓ 𝔯) x s
  rw [Finset.sum_insert hℓ] at hrec
  have htail : ∑ q ∈ 𝔯, D.locSing (insert ℓ 𝔯) q x * D.locFin q s = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [hs q hq, mul_zero]
  rw [htail, add_zero] at hrec
  exact hrec

/-- **Chebotarev Kolyvagin Prime Supply** (Rubin 2000, Lemma 5.2.3 & Theorem 2.2.2;
`def:kolyvagin-selmer-pairing-datum`): for any conductor `𝔯`, divisibility bound `e < truncExp` with
`κ_𝔯 ∉ ϖ ^ (e + 1) • ⊤`, and primitive `ϖ`-torsion dual class `s ∈ S_𝔯 \ {0}`, there exists a fresh
Kolyvagin prime `ℓ ∉ 𝔯` locally detecting `s` (`locFin ℓ s ≠ 0`) while preserving the `ϖ`-valuation
bound on `∂_ℓ(κ_{𝔯 ℓ})` via the finite-singular comparison isomorphism. -/
@[expose] def KolyvaginPrimeSupply
    (D : KolyvaginLocalReciprocity O PrimeIdx S_dual H_global) : Prop :=
  ∀ (𝔯 : Finset PrimeIdx) (e : ℕ),
    e < D.truncExp →
    D.kolyvaginClass 𝔯 ∉ (D.ϖ ^ (e + 1)) • (⊤ : Submodule O (H_global 𝔯)) →
    ∀ s ∈ D.restrictedDualSelmer 𝔯,
      s ≠ 0 →
      D.ϖ • s = 0 →
      ∃ ℓ : PrimeIdx,
        ℓ ∉ 𝔯 ∧
        D.locFin ℓ s ≠ 0 ∧
        D.locSing (insert ℓ 𝔯) ℓ (D.kolyvaginClass (insert ℓ 𝔯)) ∉
          (D.ϖ ^ (e + 1)) • (⊤ : Submodule O (O ⧸ Ideal.span {D.ϖ ^ D.truncExp}))

end ReciprocityAPI

/-- **Finite-Level Kolyvagin–Selmer Pairing Datum** (Rubin 2000, Definition 2.2.1 & Theorem 2.2.2;
`def:kolyvagin-selmer-pairing-datum`): couples a `KolyvaginLocalReciprocity` satisfying
`KolyvaginPrimeSupply` with an explicit divisibility decomposition `κ_∅ = ϖ ^ baseIndex • u` at the
base level `𝔯 = ∅`, where `u` has unit evaluation under an `O`-linear functional `baseEval`. -/
structure KolyvaginSelmerPairing
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (PrimeIdx : Type v) [DecidableEq PrimeIdx]
    (S_dual : Type w) [AddCommGroup S_dual] [Module O S_dual]
    (H_global : Finset PrimeIdx → Type z)
    [∀ 𝔯, AddCommGroup (H_global 𝔯)] [∀ 𝔯, Module O (H_global 𝔯)] where
  /-- Underlying Poitou–Tate global reciprocity datum. -/
  reciprocity : KolyvaginLocalReciprocity O PrimeIdx S_dual H_global
  /-- Chebotarev local-detection prime supply. -/
  prime_supply : KolyvaginPrimeSupply reciprocity
  /-- Divisibility index `ind_O(κ_1)` of the base Euler system class `κ_∅`. -/
  baseIndex : ℕ
  /-- Precision bound `baseIndex < truncExp`. -/
  baseIndex_lt_truncExp : baseIndex < reciprocity.truncExp
  /-- Primitive base element `u ∈ H_global ∅`. -/
  primitiveBase : H_global ∅
  /-- Base factorization `κ_∅ = (ϖ ^ baseIndex) • u`. -/
  base_decomposition :
    reciprocity.kolyvaginClass ∅ = (reciprocity.ϖ ^ baseIndex) • primitiveBase
  /-- `O`-linear evaluation functional `H_global ∅ →ₗ[O] O` witnessing primitivity of `u`. -/
  baseEval : H_global ∅ →ₗ[O] O
  /-- Unit image of `primitiveBase` under `baseEval`. -/
  isUnit_baseEval : IsUnit (baseEval primitiveBase)

section MainAnnihilationTheorems

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {PrimeIdx : Type v} [DecidableEq PrimeIdx]
  {S_dual : Type w} [AddCommGroup S_dual] [Module O S_dual]
  {H_global : Finset PrimeIdx → Type z}
  [∀ 𝔯, AddCommGroup (H_global 𝔯)] [∀ 𝔯, Module O (H_global 𝔯)]

/-- The element `primitiveBase` in a `KolyvaginSelmerPairing` is genuinely `ϖ`-primitive
(`def:kolyvagin-selmer-pairing-datum`). -/
theorem kolyvaginSelmer_primitiveBase_notMem_smul_top
    (P : KolyvaginSelmerPairing O PrimeIdx S_dual H_global) :
    P.primitiveBase ∉ P.reciprocity.ϖ • (⊤ : Submodule O (H_global ∅)) := by
  intro hmem
  rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  have hev := congrArg P.baseEval hy
  rw [map_smul, smul_eq_mul] at hev
  obtain ⟨u, hu⟩ := P.isUnit_baseEval
  rw [← hu] at hev
  have hu_ϖ : IsUnit P.reciprocity.ϖ :=
    isUnit_of_dvd_one ⟨P.baseEval y * ↑u⁻¹, by rw [← mul_assoc, hev, Units.mul_inv]⟩
  exact P.reciprocity.irreducible_ϖ.not_isUnit hu_ϖ

/-- The normalized additive DVR valuation of `P.baseEval (κ_∅)` equals `P.baseIndex`
(`def:kolyvagin-selmer-pairing-datum`). -/
theorem kolyvaginSelmer_addVal_base_eq
    (P : KolyvaginSelmerPairing O PrimeIdx S_dual H_global) :
    IsDiscreteValuationRing.addVal O (P.baseEval (P.reciprocity.kolyvaginClass ∅)) =
      P.baseIndex := by
  obtain ⟨u, hu⟩ := P.isUnit_baseEval
  rw [P.base_decomposition, map_smul, smul_eq_mul, ← hu]
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow]
  rw [IsDiscreteValuationRing.addVal_uniformizer P.reciprocity.irreducible_ϖ]
  rw [IsDiscreteValuationRing.addVal_eq_zero_of_unit u, add_zero, nsmul_one]

/-- The base Kolyvagin class `κ_∅` is not divisible by `ϖ ^ (baseIndex + 1)` in `H_global ∅`
(`thm:rubin-finite-level-selmer-annihilated`). -/
theorem kolyvaginSelmer_base_notMem_pow_succ
    (P : KolyvaginSelmerPairing O PrimeIdx S_dual H_global) :
    P.reciprocity.kolyvaginClass ∅ ∉
      (P.reciprocity.ϖ ^ (P.baseIndex + 1)) • (⊤ : Submodule O (H_global ∅)) := by
  intro hmem
  rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  have hev := congrArg P.baseEval (hy.trans P.base_decomposition)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, pow_succ, mul_assoc] at hev
  have hcancel : P.reciprocity.ϖ * P.baseEval y = P.baseEval P.primitiveBase :=
    mul_left_cancel₀ (pow_ne_zero P.baseIndex P.reciprocity.irreducible_ϖ.ne_zero) hev
  obtain ⟨u, hu⟩ := P.isUnit_baseEval
  rw [← hu] at hcancel
  have hu_ϖ : IsUnit P.reciprocity.ϖ :=
    isUnit_of_dvd_one ⟨P.baseEval y * ↑u⁻¹, by rw [← mul_assoc, hcancel, Units.mul_inv]⟩
  exact P.reciprocity.irreducible_ϖ.not_isUnit hu_ϖ

/-- **Core Inductive Annihilation Theorem** (Rubin 2000, Theorem 2.2.2;
`thm:rubin-finite-level-selmer-annihilated`): proved by strong induction on the divisibility bound
`e : ℕ` across all Kolyvagin conductors `𝔯`. Whenever `e < D.truncExp` and
`κ_𝔯 ∉ (ϖ ^ (e + 1)) • ⊤`, `ϖ ^ e` annihilates `D.restrictedDualSelmer 𝔯`. -/
theorem kolyvaginSelmer_restricted_annihilated
    (D : KolyvaginLocalReciprocity O PrimeIdx S_dual H_global)
    (hSupply : KolyvaginPrimeSupply D) :
    ∀ (e : ℕ) (𝔯 : Finset PrimeIdx),
      e < D.truncExp →
      D.kolyvaginClass 𝔯 ∉ (D.ϖ ^ (e + 1)) • (⊤ : Submodule O (H_global 𝔯)) →
      ∀ x ∈ D.restrictedDualSelmer 𝔯, (D.ϖ ^ e) • x = 0 := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro 𝔯 heM hκ x hx
    by_cases hne : ∃ x₀ ∈ D.restrictedDualSelmer 𝔯, x₀ ≠ 0
    · obtain ⟨x₀, hx₀S, hx₀_ne⟩ := hne
      obtain ⟨s, hsS, hs_ne, hs_tors⟩ :=
        kolyvaginDvr_exists_torsion_of_ne_zero D.ϖ (D.restrictedDualSelmer 𝔯)
          D.truncExp hx₀S hx₀_ne (D.torsion_bound x₀)
      obtain ⟨ℓ, hℓ_notin, hℓ_det, hℓ_sing⟩ := hSupply 𝔯 e heM hκ s hsS hs_ne hs_tors
      set N : Submodule O (O ⧸ Ideal.span {D.ϖ ^ D.truncExp}) :=
        (D.restrictedDualSelmer 𝔯).map (D.locFin ℓ)
      have hN_ne : N ≠ ⊥ := by
        intro hbot
        have hmemN : D.locFin ℓ s ∈ N := Submodule.mem_map_of_mem hsS
        rw [hbot, Submodule.mem_bot] at hmemN
        exact hℓ_det hmemN
      obtain ⟨d, hd_pos, _, hd_ann, hd_orth⟩ :=
        kolyvaginDvr_quotient_submodule_structure D.irreducible_ϖ D.truncExp N hN_ne
      have h_sing_div :
          ∀ z : H_global (insert ℓ 𝔯),
            D.locSing (insert ℓ 𝔯) ℓ z ∈
              (D.ϖ ^ d) • (⊤ : Submodule O (O ⧸ Ideal.span {D.ϖ ^ D.truncExp})) := by
        intro z
        apply hd_orth
        rintro _ ⟨y, hyS, rfl⟩
        exact D.reciprocity_single_new_prime hℓ_notin z hyS
      have hd_le_e : d ≤ e := by
        by_contra hlt
        obtain ⟨r, hr⟩ :=
          Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
        have hmem_d := h_sing_div (D.kolyvaginClass (insert ℓ 𝔯))
        rw [Submodule.mem_smul_pointwise_iff_exists] at hmem_d
        obtain ⟨w, _, hw⟩ := hmem_d
        apply hℓ_sing
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨(D.ϖ ^ r) • w, trivial, ?_⟩
        rw [← mul_smul, ← pow_add, ← hr]
        exact hw
      have he'_lt : e - d < e := by
        omega
      have he'_M : e - d < D.truncExp := Nat.lt_trans he'_lt heM
      have hκ' :
          D.kolyvaginClass (insert ℓ 𝔯) ∉
            (D.ϖ ^ (e - d + 1)) • (⊤ : Submodule O (H_global (insert ℓ 𝔯))) := by
        intro hmem'
        rw [Submodule.mem_smul_pointwise_iff_exists] at hmem'
        obtain ⟨z, _, hz⟩ := hmem'
        have hz_sing := h_sing_div z
        rw [Submodule.mem_smul_pointwise_iff_exists] at hz_sing
        obtain ⟨w, _, hw⟩ := hz_sing
        apply hℓ_sing
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨w, trivial, ?_⟩
        have hmap := congrArg (D.locSing (insert ℓ 𝔯) ℓ) hz
        rw [map_smul, ← hw, ← mul_smul, ← pow_add] at hmap
        have hexp : e - d + 1 + d = e + 1 := by
          omega
        rw [hexp] at hmap
        exact hmap
      have hy_mem : (D.ϖ ^ d) • x ∈ D.restrictedDualSelmer (insert ℓ 𝔯) := by
        rw [D.mem_restrictedDualSelmer_insert]
        refine ⟨?_, (D.restrictedDualSelmer 𝔯).smul_mem (D.ϖ ^ d) hx⟩
        rw [map_smul]
        exact hd_ann (D.locFin ℓ x) (Submodule.mem_map_of_mem hx)
      have h_ih := ih (e - d) he'_lt (insert ℓ 𝔯) he'_M hκ' ((D.ϖ ^ d) • x) hy_mem
      rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hd_le_e] at h_ih
      exact h_ih
    · have hx0 : x = 0 := by
        by_contra h0
        exact hne ⟨x, hx, h0⟩
      rw [hx0, smul_zero]

/-- **Rubin's Finite-Level Euler System Annihilation Theorem** (Rubin 2000, Theorem 2.2.2;
`thm:rubin-finite-level-selmer-annihilated`): `ϖ ^ ind_O(κ_1)` annihilates the dual strict Selmer
module `S_dual`. -/
theorem rubinFiniteLevelSelmer_annihilated
    (P : KolyvaginSelmerPairing O PrimeIdx S_dual H_global) (x : S_dual) :
    (P.reciprocity.ϖ ^ P.baseIndex) • x = 0 := by
  have hx_top : x ∈ P.reciprocity.restrictedDualSelmer ∅ := by
    simp
  exact kolyvaginSelmer_restricted_annihilated P.reciprocity P.prime_supply
    P.baseIndex ∅ P.baseIndex_lt_truncExp (kolyvaginSelmer_base_notMem_pow_succ P) x hx_top

/-- Ideal-inclusion form of Rubin's Theorem 2.2.2: `Ideal.span {ϖ ^ ind_O(κ_1)}` is contained in
`Module.annihilator O S_dual` (`thm:rubin-finite-level-selmer-annihilated`). -/
theorem rubinFiniteLevelSelmer_mem_annihilator
    (P : KolyvaginSelmerPairing O PrimeIdx S_dual H_global) :
    Ideal.span {P.reciprocity.ϖ ^ P.baseIndex} ≤ Module.annihilator O S_dual := by
  rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
  exact rubinFiniteLevelSelmer_annihilated P

/-- **Finite-Level Selmer Vanishing at Index Zero** (Rubin 2000, Theorem 2.2.2;
`cor:rubin-finite-level-selmer-zero-index`): when `ind_O(κ_1) = 0`, the dual strict Selmer module
`S_dual` is trivial (`Subsingleton S_dual`). -/
theorem rubinFiniteLevelSelmer_subsingleton_of_zero_index
    (P : KolyvaginSelmerPairing O PrimeIdx S_dual H_global)
    (h0 : P.baseIndex = 0) :
    Subsingleton S_dual := by
  refine Subsingleton.intro fun x y ↦ ?_
  have hx := rubinFiniteLevelSelmer_annihilated P x
  have hy := rubinFiniteLevelSelmer_annihilated P y
  rw [h0, pow_zero, one_smul] at hx hy
  rw [hx, hy]

/-- When `P.baseEval (κ_∅)` is a unit in `O`, `P.baseIndex = 0` and `S_dual` is `Subsingleton`
(`cor:rubin-finite-level-selmer-zero-index`). -/
theorem rubinFiniteLevelSelmer_subsingleton_of_isUnit_eval
    (P : KolyvaginSelmerPairing O PrimeIdx S_dual H_global)
    (hunit : IsUnit (P.baseEval (P.reciprocity.kolyvaginClass ∅))) :
    Subsingleton S_dual := by
  obtain ⟨u, hu⟩ := hunit
  have hval := kolyvaginSelmer_addVal_base_eq P
  rw [← hu, IsDiscreteValuationRing.addVal_eq_zero_of_unit u] at hval
  have h0 : P.baseIndex = 0 := Nat.cast_eq_zero.mp hval.symm
  exact rubinFiniteLevelSelmer_subsingleton_of_zero_index P h0

end MainAnnihilationTheorems

end FiniteLevelSelmerAnnihilation

/-! ### 4. Unconditional Producers over `ℤ_[p]` and `ℚ⟦X⟧` & Sharpness Counterexamples -/

section ConcreteProducersAndSharpness

/-- Canonical injective `O`-linear embedding `(O ⧸ (ϖ ^ a)) →ₗ[O] (O ⧸ (ϖ ^ M))` induced by
multiplication by `ϖ ^ (M - a)` for `a ≤ M` (`ex:kolyvagin-padic-cyclic-producer`). -/
@[expose] noncomputable def kolyvaginScaleQuotMap {O : Type u} [CommRing O] (ϖ : O) {a M : ℕ}
    (haM : a ≤ M) :
    (O ⧸ Ideal.span {ϖ ^ a}) →ₗ[O] (O ⧸ Ideal.span {ϖ ^ M}) :=
  Submodule.liftQ (Ideal.span {ϖ ^ a})
    ((Ideal.Quotient.mkₐ O (Ideal.span {ϖ ^ M})).toLinearMap ∘ₗ LinearMap.mulLeft O (ϖ ^ (M - a)))
    (by
      intro x hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply]
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ (M - a) * (ϖ ^ a * c)) = 0
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel haM]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self _)))

/-- Evaluation of `kolyvaginScaleQuotMap` on quotient classes
(`ex:kolyvagin-padic-cyclic-producer`). -/
@[simp]
theorem kolyvaginScaleQuotMap_mk {O : Type u} [CommRing O] (ϖ : O) {a M : ℕ}
    (haM : a ≤ M) (x : O) :
    kolyvaginScaleQuotMap ϖ haM (Ideal.Quotient.mk (Ideal.span {ϖ ^ a}) x) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ (M - a) * x) :=
  rfl

/-- Over an integral domain `O`, `kolyvaginScaleQuotMap` is injective whenever `ϖ ≠ 0`
(`ex:kolyvagin-padic-cyclic-producer`). -/
theorem kolyvaginScaleQuotMap_injective {O : Type u} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : ϖ ≠ 0) {a M : ℕ} (haM : a ≤ M) :
    Function.Injective (kolyvaginScaleQuotMap ϖ haM) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [LinearMap.mem_ker, kolyvaginScaleQuotMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hq
  rw [Ideal.mem_span_singleton] at hq
  have hsplit : ϖ ^ M = ϖ ^ (M - a) * ϖ ^ a := by
    rw [← pow_add, Nat.sub_add_cancel haM]
  rw [hsplit] at hq
  have hdvd : ϖ ^ a ∣ x := (mul_dvd_mul_iff_left (pow_ne_zero (M - a) hϖ)).mp hq
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)

private theorem dvr_le_of_pow_notMem_smul_top {O : Type*} [CommRing O] {ϖ : O} {k m : ℕ}
    (h : ϖ ^ k ∉ (ϖ ^ (m + 1)) • (⊤ : Submodule O O)) :
    k ≤ m := by
  by_contra hlt
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
  rw [Nat.succ_eq_add_one] at hr
  apply h
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨ϖ ^ r, trivial, by rw [smul_eq_mul, ← pow_add, ← hr]⟩

private theorem dvr_quotient_pow_notMem_pow_smul_top {O : Type*} [CommRing O] [IsDomain O]
    {ϖ : O} (hϖ : Irreducible ϖ) {k m M : ℕ} (hkm : k < m) (hkM : k < M) :
    Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ k) ∉
      (ϖ ^ m) • (⊤ : Submodule O (O ⧸ Ideal.span {ϖ ^ M})) := by
  intro hmem
  rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨qbar, _, hqbar⟩ := hmem
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective qbar
  change Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ m * q) =
    Ideal.Quotient.mk (Ideal.span {ϖ ^ M}) (ϖ ^ k) at hqbar
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hqbar
  obtain ⟨r, hr⟩ := hqbar
  have hsum : ϖ ^ k = ϖ ^ m * q - ϖ ^ M * r := by
    linear_combination -hr
  obtain ⟨u₁, hu₁⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkm)
  obtain ⟨u₂, hu₂⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkM)
  rw [Nat.succ_eq_add_one] at hu₁ hu₂
  have hdvd : ϖ ^ (k + 1) ∣ ϖ ^ k := by
    refine ⟨ϖ ^ u₁ * q - ϖ ^ u₂ * r, ?_⟩
    rw [hsum, hu₁, hu₂]
    ring
  have hle := dvr_pow_le_of_pow_dvd hϖ hdvd
  omega

/-- The rational prime `p` is an irreducible uniformizer in `ℤ_[p]`
(`ex:kolyvagin-padic-cyclic-producer`). -/
theorem padicIrreducibleUniformizer (p : ℕ) [Fact p.Prime] :
    Irreducible (p : ℤ_[p]) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : ℤ_[p])).mpr
    PadicInt.maximalIdeal_eq_span_p

/-- **Producer 1a (`ℤ_[p]` Rank-1 Cyclic Reciprocity Datum)**: concrete realization of
`KolyvaginLocalReciprocity` over `ℤ_[p]` on `S_dual = ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ e}`
(`ex:kolyvagin-padic-cyclic-producer`). -/
@[expose] noncomputable def padicCyclicReciprocity (p : ℕ) [Fact p.Prime] (e : ℕ) :
    KolyvaginLocalReciprocity ℤ_[p] Unit
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ e}) (fun _ ↦ ℤ_[p]) where
  ϖ := (p : ℤ_[p])
  irreducible_ϖ := padicIrreducibleUniformizer p
  truncExp := e + 1
  torsion_bound s := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective s
    change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ e}) ((p : ℤ_[p]) ^ (e + 1) * x) = 0
    rw [pow_succ, mul_assoc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  kolyvaginClass 𝔯 := if 𝔯 = ∅ then (p : ℤ_[p]) ^ e else 1
  locFin _ := kolyvaginScaleQuotMap (p : ℤ_[p]) (Nat.le_succ e)
  locSing _ _ :=
    (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {(p : ℤ_[p]) ^ (e + 1)})).toLinearMap ∘ₗ
      LinearMap.mulRight ℤ_[p] ((p : ℤ_[p]) ^ e)
  global_reciprocity 𝔯 x s := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective s
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, kolyvaginScaleQuotMap_mk]
    change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (e + 1)})
        ((x * (p : ℤ_[p]) ^ e) * ((p : ℤ_[p]) ^ (e + 1 - e) * y)) = 0
    rw [Nat.add_sub_cancel_left e 1, pow_one]
    have hmul : (x * (p : ℤ_[p]) ^ e) * ((p : ℤ_[p]) * y) =
        (p : ℤ_[p]) ^ (e + 1) * (x * y) := by
      rw [pow_succ]
      ring
    rw [hmul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- **Producer 1b (`ℤ_[p]` Rank-1 Cyclic Prime Supply)**: unconditional proof of
`KolyvaginPrimeSupply` for `padicCyclicReciprocity p e`
(`ex:kolyvagin-padic-cyclic-producer`). -/
theorem padicCyclicPrimeSupply (p : ℕ) [Fact p.Prime] (e : ℕ) :
    KolyvaginPrimeSupply (padicCyclicReciprocity p e) := by
  intro 𝔯 k hk hκ s hsS hs_ne _
  have h𝔯_empty : 𝔯 = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨⟨⟩, hu⟩
    have hloc0 : (padicCyclicReciprocity p e).locFin () s = 0 := hsS () hu
    have hinj := kolyvaginScaleQuotMap_injective (padicIrreducibleUniformizer p).ne_zero
      (Nat.le_succ e)
    exact hs_ne (hinj (hloc0.trans (map_zero _).symm))
  subst h𝔯_empty
  change k < e + 1 at hk
  change (p : ℤ_[p]) ^ e ∉ ((p : ℤ_[p]) ^ (k + 1)) • (⊤ : Submodule ℤ_[p] ℤ_[p]) at hκ
  have he_le_k : e ≤ k := dvr_le_of_pow_notMem_smul_top hκ
  refine ⟨(), Finset.notMem_empty (), ?_, ?_⟩
  · intro h0
    have hinj := kolyvaginScaleQuotMap_injective (padicIrreducibleUniformizer p).ne_zero
      (Nat.le_succ e)
    exact hs_ne (hinj (h0.trans (map_zero _).symm))
  · have hval :
        (padicCyclicReciprocity p e).locSing (insert () ∅) ()
            ((padicCyclicReciprocity p e).kolyvaginClass (insert () ∅)) =
          Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (e + 1)}) ((p : ℤ_[p]) ^ e) := by
      change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (e + 1)})
          ((if (insert () ∅ : Finset Unit) = ∅ then (p : ℤ_[p]) ^ e else 1) * (p : ℤ_[p]) ^ e) =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (e + 1)}) ((p : ℤ_[p]) ^ e)
      rw [ite_eq_right (Finset.insert_ne_empty () ∅), one_mul]
    rw [hval]
    exact dvr_quotient_pow_notMem_pow_smul_top (padicIrreducibleUniformizer p)
      (by omega : e < k + 1) (Nat.lt_succ_self e)

/-- **Producer 1c (`ℤ_[p]` Rank-1 Cyclic Pairing Datum)**: concrete `KolyvaginSelmerPairing`
over `ℤ_[p]` with `baseIndex = e` (`ex:kolyvagin-padic-cyclic-producer`). -/
@[expose] noncomputable def padicCyclicSelmerPairing (p : ℕ) [Fact p.Prime] (e : ℕ) :
    KolyvaginSelmerPairing ℤ_[p] Unit
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ e}) (fun _ ↦ ℤ_[p]) where
  reciprocity := padicCyclicReciprocity p e
  prime_supply := padicCyclicPrimeSupply p e
  baseIndex := e
  baseIndex_lt_truncExp := Nat.lt_succ_self e
  primitiveBase := 1
  base_decomposition := by
    simp [padicCyclicReciprocity]
  baseEval := LinearMap.id
  isUnit_baseEval := isUnit_one

/-- Exact minimal annihilator of the `ℤ_[p]` cyclic realization: Rubin's bound `(p : ℤ_[p]) ^ e`
equals the exact `ℤ_[p]`-annihilator ideal, and for `1 ≤ e` no smaller power `p ^ (e - 1)` kills
`S_dual` (`ex:kolyvagin-padic-cyclic-producer`). -/
theorem padicCyclicSelmer_exact_minimal_annihilator (p : ℕ) [Fact p.Prime] (e : ℕ) :
    Module.annihilator ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ e}) =
        Ideal.span {(p : ℤ_[p]) ^ e} ∧
      (1 ≤ e →
        ∃ x : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ e},
          ((p : ℤ_[p]) ^ (e - 1)) • x ≠ 0) := by
  refine ⟨le_antisymm ?_
    (rubinFiniteLevelSelmer_mem_annihilator (padicCyclicSelmerPairing p e)), ?_⟩
  · intro r hr
    rw [Module.mem_annihilator] at hr
    have h1 := hr (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ e}) 1)
    change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ e}) (r * 1) = 0 at h1
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  · intro he
    refine ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ e}) 1, ?_⟩
    intro h0
    change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ e}) ((p : ℤ_[p]) ^ (e - 1) * 1) = 0 at h0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have hle := dvr_pow_le_of_pow_dvd (padicIrreducibleUniformizer p) h0
    omega

private theorem quot_mk_pow_mul_eq_zero {O : Type*} [CommRing O] (ϖ x : O) {m n : ℕ}
    (hmn : m ≤ n) :
    Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) (ϖ ^ n * x) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, mul_assoc]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

/-- **Producer 2a (Polymorphic DVR Rank-2 Bicyclic Reciprocity Datum)**: concrete two-summand
realization on `(O ⧸ (ϖ ^ a)) × (O ⧸ (ϖ ^ b))` over any discrete valuation ring `(O, ϖ)` with
`PrimeIdx = Bool` and base index `a + b` (`ex:kolyvagin-powerseries-bicyclic-producer`). -/
@[expose] noncomputable def dvrBicyclicReciprocity
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (a b : ℕ) :
    KolyvaginLocalReciprocity O Bool
      ((O ⧸ Ideal.span {ϖ ^ a}) × (O ⧸ Ideal.span {ϖ ^ b})) (fun _ ↦ O) where
  ϖ := ϖ
  irreducible_ϖ := hϖ
  truncExp := a + b + 1
  torsion_bound s := by
    rcases s with ⟨xbar, ybar⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
    exact Prod.ext (quot_mk_pow_mul_eq_zero ϖ x (by omega))
      (quot_mk_pow_mul_eq_zero ϖ y (by omega))
  kolyvaginClass 𝔯 :=
    if false ∈ 𝔯 then (if true ∈ 𝔯 then 1 else ϖ ^ b)
    else (if true ∈ 𝔯 then ϖ ^ a else ϖ ^ (a + b))
  locFin q :=
    match q with
    | false =>
      kolyvaginScaleQuotMap ϖ (by omega : a ≤ a + b + 1) ∘ₗ
        LinearMap.fst O (O ⧸ Ideal.span {ϖ ^ a}) (O ⧸ Ideal.span {ϖ ^ b})
    | true =>
      kolyvaginScaleQuotMap ϖ (by omega : b ≤ a + b + 1) ∘ₗ
        LinearMap.snd O (O ⧸ Ideal.span {ϖ ^ a}) (O ⧸ Ideal.span {ϖ ^ b})
  locSing _ q :=
    match q with
    | false =>
      (Ideal.Quotient.mkₐ O (Ideal.span {ϖ ^ (a + b + 1)})).toLinearMap ∘ₗ
        LinearMap.mulRight O (ϖ ^ a)
    | true =>
      (Ideal.Quotient.mkₐ O (Ideal.span {ϖ ^ (a + b + 1)})).toLinearMap ∘ₗ
        LinearMap.mulRight O (ϖ ^ b)
  global_reciprocity 𝔯 z s := by
    rcases s with ⟨xbar, ybar⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    cases q
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.fst_apply,
        kolyvaginScaleQuotMap_mk]
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)})
          ((z * ϖ ^ a) * (ϖ ^ (a + b + 1 - a) * x)) = 0
      have hsub : a + b + 1 - a = b + 1 := by omega
      have hmul : (z * ϖ ^ a) * (ϖ ^ (b + 1) * x) = ϖ ^ (a + b + 1) * (z * x) := by ring
      rw [hsub, hmul]
      exact quot_mk_pow_mul_eq_zero ϖ (z * x) le_rfl
    · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.snd_apply,
        kolyvaginScaleQuotMap_mk]
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)})
          ((z * ϖ ^ b) * (ϖ ^ (a + b + 1 - b) * y)) = 0
      have hsub : a + b + 1 - b = a + 1 := by omega
      have hmul : (z * ϖ ^ b) * (ϖ ^ (a + 1) * y) = ϖ ^ (a + b + 1) * (z * y) := by ring
      rw [hsub, hmul]
      exact quot_mk_pow_mul_eq_zero ϖ (z * y) le_rfl

/-- **Producer 2b (Polymorphic DVR Rank-2 Bicyclic Prime Supply)**: unconditional proof of
`KolyvaginPrimeSupply` for `dvrBicyclicReciprocity O hϖ a b`
(`ex:kolyvagin-powerseries-bicyclic-producer`). -/
theorem dvrBicyclicPrimeSupply
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (a b : ℕ) :
    KolyvaginPrimeSupply (dvrBicyclicReciprocity O hϖ a b) := by
  intro 𝔯 e heM hκ s hsS hs_ne _
  rcases s with ⟨x, y⟩
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy0 ↦ hs_ne (Prod.ext hx hy0)
    have htrue_notin : true ∉ 𝔯 := fun hmem ↦
      hy (kolyvaginScaleQuotMap_injective hϖ.ne_zero (by omega : b ≤ a + b + 1)
        ((hsS true hmem).trans (map_zero _).symm))
    refine ⟨true, htrue_notin, fun h0 ↦
      hy (kolyvaginScaleQuotMap_injective hϖ.ne_zero (by omega : b ≤ a + b + 1)
        (h0.trans (map_zero _).symm)), ?_⟩
    by_cases hfalse : false ∈ 𝔯
    · have hb_le_e : b ≤ e := dvr_le_of_pow_notMem_smul_top (ϖ := ϖ)
        (by simpa [dvrBicyclicReciprocity, hfalse, htrue_notin] using hκ)
      have hval :
          (dvrBicyclicReciprocity O hϖ a b).locSing (insert true 𝔯) true
              ((dvrBicyclicReciprocity O hϖ a b).kolyvaginClass (insert true 𝔯)) =
            Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)}) (ϖ ^ b) :=
        congrArg (Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)}))
          (by simp [dvrBicyclicReciprocity, hfalse])
      rw [hval]
      exact dvr_quotient_pow_notMem_pow_smul_top hϖ (by omega) (by omega)
    · have hab_le_e : a + b ≤ e := dvr_le_of_pow_notMem_smul_top (ϖ := ϖ)
        (by simpa [dvrBicyclicReciprocity, hfalse, htrue_notin] using hκ)
      have hval :
          (dvrBicyclicReciprocity O hϖ a b).locSing (insert true 𝔯) true
              ((dvrBicyclicReciprocity O hϖ a b).kolyvaginClass (insert true 𝔯)) =
            Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)}) (ϖ ^ (a + b)) :=
        congrArg (Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)}))
          (by simp [dvrBicyclicReciprocity, hfalse, pow_add])
      rw [hval]
      exact dvr_quotient_pow_notMem_pow_smul_top hϖ (by omega) (by omega)
  · have hfalse_notin : false ∉ 𝔯 := fun hmem ↦
      hx (kolyvaginScaleQuotMap_injective hϖ.ne_zero (by omega : a ≤ a + b + 1)
        ((hsS false hmem).trans (map_zero _).symm))
    refine ⟨false, hfalse_notin, fun h0 ↦
      hx (kolyvaginScaleQuotMap_injective hϖ.ne_zero (by omega : a ≤ a + b + 1)
        (h0.trans (map_zero _).symm)), ?_⟩
    by_cases htrue : true ∈ 𝔯
    · have ha_le_e : a ≤ e := dvr_le_of_pow_notMem_smul_top (ϖ := ϖ)
        (by simpa [dvrBicyclicReciprocity, hfalse_notin, htrue] using hκ)
      have hval :
          (dvrBicyclicReciprocity O hϖ a b).locSing (insert false 𝔯) false
              ((dvrBicyclicReciprocity O hϖ a b).kolyvaginClass (insert false 𝔯)) =
            Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)}) (ϖ ^ a) :=
        congrArg (Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)}))
          (by simp [dvrBicyclicReciprocity, htrue])
      rw [hval]
      exact dvr_quotient_pow_notMem_pow_smul_top hϖ (by omega) (by omega)
    · have hab_le_e : a + b ≤ e := dvr_le_of_pow_notMem_smul_top (ϖ := ϖ)
        (by simpa [dvrBicyclicReciprocity, hfalse_notin, htrue] using hκ)
      have hval :
          (dvrBicyclicReciprocity O hϖ a b).locSing (insert false 𝔯) false
              ((dvrBicyclicReciprocity O hϖ a b).kolyvaginClass (insert false 𝔯)) =
            Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)}) (ϖ ^ (a + b)) :=
        congrArg (Ideal.Quotient.mk (Ideal.span {ϖ ^ (a + b + 1)}))
          (by simp [dvrBicyclicReciprocity, htrue, pow_add, mul_comm])
      rw [hval]
      exact dvr_quotient_pow_notMem_pow_smul_top hϖ (by omega) (by omega)

/-- **Producer 2c (Polymorphic DVR Rank-2 Bicyclic Pairing Datum)**: concrete
`KolyvaginSelmerPairing` on `(O ⧸ (ϖ ^ a)) × (O ⧸ (ϖ ^ b))` with `baseIndex = a + b`
(`ex:kolyvagin-powerseries-bicyclic-producer`). -/
@[expose] noncomputable def dvrBicyclicSelmerPairing
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) (a b : ℕ) :
    KolyvaginSelmerPairing O Bool
      ((O ⧸ Ideal.span {ϖ ^ a}) × (O ⧸ Ideal.span {ϖ ^ b})) (fun _ ↦ O) where
  reciprocity := dvrBicyclicReciprocity O hϖ a b
  prime_supply := dvrBicyclicPrimeSupply O hϖ a b
  baseIndex := a + b
  baseIndex_lt_truncExp := Nat.lt_succ_self (a + b)
  primitiveBase := 1
  base_decomposition := by
    simp [dvrBicyclicReciprocity]
  baseEval := LinearMap.id
  isUnit_baseEval := isUnit_one

/-- **Producer 2d (`ℚ⟦X⟧` Formal Power-Series Bicyclic Pairing Datum)**: unconditional concrete
realization over `ℚ⟦X⟧` (`PowerSeries ℚ`) with uniformizer `PowerSeries.X` and `baseIndex = a + b`
(`ex:kolyvagin-powerseries-bicyclic-producer`). -/
@[expose] noncomputable def powerSeriesBicyclicSelmerPairing (a b : ℕ) :
    KolyvaginSelmerPairing (PowerSeries ℚ) Bool
      ((PowerSeries ℚ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℚ) ^ a}) ×
        (PowerSeries ℚ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℚ) ^ b}))
      (fun _ ↦ PowerSeries ℚ) :=
  dvrBicyclicSelmerPairing (PowerSeries ℚ) PowerSeries.irreducible_X a b

/-- **Producer 2e (`ℚ⟦X⟧` Unit-Index Realization, `ind = 0`)**: concrete `ℚ⟦X⟧` realization whose
base Kolyvagin class is the non-constant unit power series `1 + X ∈ (ℚ⟦X⟧)ˣ`, yielding
`Subsingleton` of the dual strict Selmer module (`ex:kolyvagin-powerseries-bicyclic-producer`). -/
@[expose] noncomputable def powerSeriesUnitIndexSelmerPairing :
    KolyvaginSelmerPairing (PowerSeries ℚ) Bool
      ((PowerSeries ℚ ⧸ Ideal.span {(1 : PowerSeries ℚ)}) ×
        (PowerSeries ℚ ⧸ Ideal.span {(1 : PowerSeries ℚ)}))
      (fun _ ↦ PowerSeries ℚ) where
  reciprocity := {
    (dvrBicyclicReciprocity (PowerSeries ℚ) PowerSeries.irreducible_X 0 0) with
    kolyvaginClass := fun 𝔯 ↦ if 𝔯 = ∅ then 1 + PowerSeries.X else 1
  }
  prime_supply := by
    intro 𝔯 _ _ _ s _ hs_ne _
    exfalso
    rcases s with ⟨x, y⟩
    have hx : x = 0 := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simp)
    have hy : y = 0 := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simp)
    exact hs_ne (Prod.ext hx hy)
  baseIndex := 0
  baseIndex_lt_truncExp := Nat.zero_lt_one
  primitiveBase := 1 + PowerSeries.X
  base_decomposition := by
    simp
  baseEval := LinearMap.id
  isUnit_baseEval := by
    have hc : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) = (1 : ℚ) := by
      simp
    exact isUnit_of_dvd_one
      ⟨PowerSeries.invOfUnit (1 + PowerSeries.X) 1,
        (PowerSeries.mul_invOfUnit (1 + PowerSeries.X) 1 hc).symm⟩

/-- Applying `rubinFiniteLevelSelmer_subsingleton_of_zero_index` to
`powerSeriesUnitIndexSelmerPairing` yields `Subsingleton` of its dual Selmer carrier
(`ex:kolyvagin-powerseries-bicyclic-producer`). -/
theorem powerSeriesUnitIndex_subsingleton :
    Subsingleton
      ((PowerSeries ℚ ⧸ Ideal.span {(1 : PowerSeries ℚ)}) ×
        (PowerSeries ℚ ⧸ Ideal.span {(1 : PowerSeries ℚ)})) :=
  rubinFiniteLevelSelmer_subsingleton_of_zero_index powerSeriesUnitIndexSelmerPairing rfl

/-- **Sharpness Counterexample 1 (Failure without Global Poitou–Tate Reciprocity)**
(`prop:kolyvagin-sharpness-counterexample`): on `S_dual = ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}` with
unit base class `κ_∅ = 1` (`ind = 0`), identity local finite map `locFin () = id`, and unit local
singular map `locSing _ () = mk 1`, both `ind = 0` and Chebotarev local detection hold, yet the
global reciprocity sum `∑_{q ∈ {()}} ∂_q(1) · loc_q(1) = 1 ≠ 0` fails and `S_dual` is NOT
`Subsingleton` (`(1 : S_dual) ≠ 0`). -/
theorem kolyvaginBrokenReciprocity_not_subsingleton (p : ℕ) [Fact p.Prime] :
    let Q := ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}
    let locFin : Q →ₗ[ℤ_[p]] Q := LinearMap.id
    let locSing : ℤ_[p] →ₗ[ℤ_[p]] Q :=
      (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {(p : ℤ_[p])})).toLinearMap
    (∀ s : Q, s ≠ 0 → locFin s ≠ 0) ∧
    locSing 1 * locFin (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) 1) ≠ 0 ∧
    ¬ Subsingleton Q := by
  refine ⟨fun _ hs ↦ hs, ?_, ?_⟩
  · intro h0
    change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) 1 *
      Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) 1 = 0 at h0
    rw [← map_mul, mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    exact (padicIrreducibleUniformizer p).not_isUnit (isUnit_of_dvd_one h0)
  · intro hsub
    have h10 :
        Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) (1 : ℤ_[p]) =
          Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) 0 :=
      Subsingleton.elim _ _
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h10
    exact (padicIrreducibleUniformizer p).not_isUnit (isUnit_of_dvd_one h10)

/-- **Sharpness Counterexample 2 (Failure at Infinite Divisibility Index `κ_1 = 0`)**
(`prop:kolyvagin-sharpness-counterexample`): when `κ_∅ = 0` on
`S_dual = ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (e + 1)}`, setting `locSing = 0` satisfies the global
Poitou–Tate reciprocity law identically, yet `κ_∅ = 0` lies in `(p ^ (e + 1)) • ⊤` for every
`e : ℕ` and `(p : ℤ_[p]) ^ e` fails to annihilate `S_dual`. -/
theorem kolyvaginZeroBaseClass_not_annihilated (p : ℕ) [Fact p.Prime] (e : ℕ) :
    (0 : ℤ_[p]) ∈ ((p : ℤ_[p]) ^ (e + 1)) • (⊤ : Submodule ℤ_[p] ℤ_[p]) ∧
    ∃ x : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (e + 1)},
      ((p : ℤ_[p]) ^ e) • x ≠ 0 := by
  refine ⟨Submodule.zero_mem _, Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (e + 1)}) 1, ?_⟩
  intro h0
  change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (e + 1)}) ((p : ℤ_[p]) ^ e * 1) = 0 at h0
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  have hle := dvr_pow_le_of_pow_dvd (padicIrreducibleUniformizer p) h0
  omega

end ConcreteProducersAndSharpness

end PaperLib.NumberTheory.Iwasawa.KatoSelmer
