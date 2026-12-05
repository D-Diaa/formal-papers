module

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Schur Sign Rigidity and Prime-Flip Run Theory for Completely Multiplicative Functions

This module establishes the classical sign-rigidity and consecutive-run theory of completely
multiplicative `±1`-valued arithmetic functions over arbitrary commutative rings `R` satisfying
`NeZero (2 : R)`:

1. **Universal commutative-ring-to-`ℤ` sign lift (`intSignLift`)**:
   When `(2 : R) ≠ 0`, `1` and `-1` are distinct in `R` and the canonical integer sign lift
   `intSignLift f : ArithmeticFunction ℤ` preserves complete multiplicativity, consecutive `+1`
   runs, consecutive equal-sign runs, and agreement on primes with any `±1`-valued integer prime
   profile (including the Schur modulo-`3` profile, the dyadic `χ₄` profile, and general dyadic
   Jacobi profiles).
2. **Schur--Lehmer--Mills classification of equal-sign run bound `2`**:
   No completely multiplicative `±1`-valued arithmetic function avoids equal-sign pairs (`k = 2`),
   whereas avoiding three consecutive equal signs (`f (n + 1) = f (n + 2) = f (n + 3)`) holds if
   and only if `f` belongs to the two-element Schur modified Legendre family `schurModThree ε`
   (`ε ∈ {1, -1}`), sending `3 ↦ ε` and every prime `p ≠ 3` to `(jacobiSym p 3 : R)`.
3. **Chinese Remainder Theorem prime-flip sign modification (`primeFlip`)**:
   Twisting a completely multiplicative `±1`-valued arithmetic function `f` at a set of primes `S`
   above any cutoff `B` preserves all values on `{0, ..., B}` while allowing arbitrary finite
   runs of consecutive `+1` values (`HasPlusRun (primeFlip f S) k`).
4. **Data-only Schur profile records (`SchurCharacterSpec`)**:
   Concrete ground profile records `schurPlusSpec` and `schurMinusSpec` together with closed
   zero-binder ground inhabitants for every predicate in this module.

## References

* I. Schur, and D. H. Lehmer and E. Lehmer, *On runs of residues*, Proc. Amer. Math. Soc. **13**
  (1962), 102--106.
* D. H. Lehmer and E. Lehmer, *Heuristics, anyone?*, in *Studies in Mathematical Analysis and
  Related Topics*, Stanford University Press, Stanford, CA, 1962, pp. 202--210.
* W. H. Mills, *Bounded consecutive residues and related problems*, in *Proc. Sympos. Pure Math.*,
  Vol. VIII, Amer. Math. Soc., Providence, RI, 1965, pp. 170--174.
* R. H. Hudson, *On sequences containing at most 3 pairwise consecutive elements in the same
  class*, J. Reine Angew. Math. **268/269** (1974), 320--327.

## Source correspondence

Companion exposition (`\label{sec:ssr-main}`):
* `\label{subsec:ssr-sign-runs}`: `\label{lem:ssr-sign-separation}`,
  `\label{def:ssr-run-predicates}`, `\label{lem:ssr-run-characterizations}`,
  `\label{prop:ssr-pair-obstruction}`.
* `\label{subsec:ssr-int-sign-lift}`: `\label{def:ssr-int-sign-lift}`,
  `\label{lem:ssr-int-sign-lift-eval}`, `\label{prop:ssr-int-sign-lift-mult}`,
  `\label{prop:ssr-int-sign-lift-runs}`, `\label{thm:ssr-int-sign-lift-profiles}`.
* `\label{subsec:ssr-schur-family}`: `\label{def:ssr-schur-mod-three}`,
  `\label{prop:ssr-schur-mod-three-basic}`, `\label{prop:ssr-schur-mod-three-residue}`,
  `\label{thm:ssr-schur-mod-three-avoidance}`.
* `\label{subsec:ssr-rigidity}`: `\label{lem:ssr-small-primes-two-five}`,
  `\label{thm:ssr-converse-classification}`, `\label{thm:ssr-main-iff}`.
* `\label{subsec:ssr-prime-flip}`: `\label{def:ssr-prime-flip}`,
  `\label{prop:ssr-prime-flip-basic}`, `\label{thm:ssr-crt-prime-flip-runs}`.
* `\label{subsec:ssr-ground-profiles}`: `\label{def:ssr-ground-functions}`,
  `\label{lem:ssr-ground-functions-eval}`, `\label{def:ssr-profile-data}`,
  `\label{prop:ssr-profile-data-props}`, `\label{cor:ssr-ground-inhabitants}`.
-/

public section

open Finset Nat

namespace NumberTheory.ArithmeticFunction.SchurSignRigidity

/-! ### Sign Separation and Consecutive Run Predicates -/

section SignSeparationAndRuns

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, the elements `1` and `-1` are distinct. -/
theorem one_ne_neg_one_of_neZero_two {R : Type*} [CommRing R] [NeZero (2 : R)] :
    (1 : R) ≠ -1 := by
  intro h
  have htwo : (2 : R) = 0 := by linear_combination h
  exact NeZero.ne (2 : R) htwo

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, integer casting is injective on `{1, -1}`. -/
theorem intCast_pm_one_inj {R : Type*} [CommRing R] [NeZero (2 : R)] {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hab : (a : R) = (b : R)) :
    a = b := by
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · rfl
    · simp only [Int.cast_one, Int.cast_neg] at hab
      exact absurd hab one_ne_neg_one_of_neZero_two
  · rcases hb with rfl | rfl
    · simp only [Int.cast_neg, Int.cast_one] at hab
      exact absurd hab.symm one_ne_neg_one_of_neZero_two
    · rfl

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, an element `x ∈ {1, -1}` equals `-1` if and
only if `x ≠ 1`. -/
theorem eq_neg_one_iff_ne_one_of_pm_one {R : Type*} [CommRing R] [NeZero (2 : R)] {x : R}
    (hx : x = 1 ∨ x = -1) :
    x = -1 ↔ x ≠ 1 := by
  refine ⟨fun hxm hone ↦ one_ne_neg_one_of_neZero_two (hone ▸ hxm), fun hne ↦ ?_⟩
  rcases hx with rfl | rfl
  · exact absurd rfl hne
  · rfl

private lemma pm_one_pow {R : Type*} [CommRing R] {x : R} (hx : x = 1 ∨ x = -1) (k : ℕ) :
    x ^ k = 1 ∨ x ^ k = -1 := by
  induction k with
  | zero => exact Or.inl (_root_.pow_zero x)
  | succ k ih =>
    rw [_root_.pow_succ]
    rcases ih with h1 | h1
    · rw [h1, one_mul]
      exact hx
    · rcases hx with hx1 | hx1
      · right
        rw [h1, hx1, mul_one]
      · left
        rw [h1, hx1]
        ring

private lemma pm_one_prod {ι R : Type*} [CommRing R] (s : Finset ι) (g : ι → R)
    (hg : ∀ i ∈ s, g i = 1 ∨ g i = -1) :
    (∏ i ∈ s, g i) = 1 ∨ (∏ i ∈ s, g i) = -1 := by
  refine Finset.prod_induction g (fun y : R ↦ y = 1 ∨ y = -1) ?_ (Or.inl rfl) hg
  intro a b ha hb
  rcases ha with rfl | rfl
  · simpa using hb
  · rcases hb with rfl | rfl
    · right
      ring
    · left
      ring

/-- An arithmetic function `f : ArithmeticFunction R` is completely multiplicative and `±1`-valued
on positive integers if `f.IsCompletelyMultiplicative` and `f n = 1 ∨ f n = -1` for all `n ≥ 1`. -/
def IsPmOneMult {R : Type*} [CommRing R] (f : ArithmeticFunction R) : Prop :=
  f.IsCompletelyMultiplicative ∧ ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1

/-- Predicate asserting that `f` attains `+1` across `k` consecutive positive arguments
`n + 1, ..., n + k` for some offset `n : ℕ`. -/
def HasPlusRun {R : Type*} [CommRing R] (f : ArithmeticFunction R) (k : ℕ) : Prop :=
  ∃ n : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ k → f (n + j) = 1

/-- Predicate asserting that `f` takes a constant value across `k` consecutive positive arguments
`n + 1, ..., n + k` for some offset `n : ℕ`. -/
def HasEqualSignRun {R : Type*} [CommRing R] (f : ArithmeticFunction R) (k : ℕ) : Prop :=
  ∃ n : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ k → f (n + j) = f (n + 1)

/-- Every consecutive `+1` run of length `k` is an equal-sign run of length `k`. -/
theorem HasPlusRun.hasEqualSignRun {R : Type*} [CommRing R] {f : ArithmeticFunction R} {k : ℕ}
    (h : HasPlusRun f k) :
    HasEqualSignRun f k := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, fun j hj1 hjk ↦ ?_⟩
  rw [hn j hj1 hjk, hn 1 (le_refl 1) (le_trans hj1 hjk)]

/-- Having an equal-sign run of length `2` is equivalent to `∃ n : ℕ, f (n + 1) = f (n + 2)`. -/
theorem hasEqualSignRun_two_iff {R : Type*} [CommRing R] (f : ArithmeticFunction R) :
    HasEqualSignRun f 2 ↔ ∃ n : ℕ, f (n + 1) = f (n + 2) := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, (hn 2 (by omega) (by omega)).symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, fun j h1 h2 ↦ ?_⟩⟩
  have hj : j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl
  · rfl
  · exact hn.symm

/-- Having an equal-sign run of length `3` is equivalent to
`∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)`. -/
theorem hasEqualSignRun_three_iff {R : Type*} [CommRing R] (f : ArithmeticFunction R) :
    HasEqualSignRun f 3 ↔ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3) := by
  constructor
  · rintro ⟨n, hn⟩
    have h2 : f (n + 2) = f (n + 1) := hn 2 (by omega) (by omega)
    have h3 : f (n + 3) = f (n + 1) := hn 3 (by omega) (by omega)
    exact ⟨n, h2.symm, h2.trans h3.symm⟩
  · rintro ⟨n, h12, h23⟩
    refine ⟨n, fun j hj1 hj3 ↦ ?_⟩
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl | rfl | rfl
    · rfl
    · exact h12.symm
    · exact (h12.trans h23).symm

/-- Schur's parity obstruction at length `2`: over any commutative ring `R` with `(2 : R) ≠ 0`,
every completely multiplicative `±1`-valued arithmetic function exhibits two consecutive equal
values among `{1, 2, 3, 4}`. -/
theorem exists_equal_run_two_of_pm_one_mult {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1) :
    ∃ n : ℕ, f (n + 1) = f (n + 2) := by
  by_contra hno
  have h1 : f 1 = 1 := hf.map_one
  have h2ne : f 2 ≠ 1 := fun h2 ↦ hno ⟨0, h1.trans h2.symm⟩
  have h2 : f 2 = -1 := (eq_neg_one_iff_ne_one_of_pm_one (hpm 2 (by omega))).mpr h2ne
  have h4 : f 4 = 1 := by
    simpa [h2] using hf.map_mul 2 2
  rcases hpm 3 (by omega) with h3 | h3
  · exact hno ⟨2, h3.trans h4.symm⟩
  · exact hno ⟨1, h2.trans h3.symm⟩

end SignSeparationAndRuns

/-! ### Universal Commutative-Ring-to-`ℤ` Sign Lift -/

section UniversalIntSignLift

/-- Canonical integer sign lift of `f : ArithmeticFunction R`, mapping `0 ↦ 0` and, for `n ≥ 1`,
mapping `n ↦ 1` if `f n = 1` and `n ↦ -1` otherwise. -/
noncomputable def intSignLift {R : Type*} [CommRing R]
    (f : ArithmeticFunction R) : ArithmeticFunction ℤ where
  toFun n :=
    if n = 0 then 0
    else @ite ℤ (f n = 1) (Classical.dec (f n = 1)) 1 (-1)
  map_zero' := ite_eq_left rfl

private lemma intSignLift_of_ne_zero {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    {n : ℕ} (hn : n ≠ 0) :
    intSignLift f n = @ite ℤ (f n = 1) (Classical.dec (f n = 1)) 1 (-1) := by
  change (if n = 0 then 0 else @ite ℤ (f n = 1) (Classical.dec (f n = 1)) 1 (-1)) = _
  exact ite_eq_right hn

/-- At `0`, `intSignLift f` vanishes. -/
@[scoped simp]
theorem intSignLift_zero {R : Type*} [CommRing R] (f : ArithmeticFunction R) :
    intSignLift f 0 = 0 := (intSignLift f).map_zero

/-- For every `n ≥ 1`, `intSignLift f n` takes values in `{1, -1}`. -/
theorem intSignLift_pm_one {R : Type*} [CommRing R] (f : ArithmeticFunction R) :
    ∀ n ≥ 1, intSignLift f n = 1 ∨ intSignLift f n = -1 := by
  intro n hn
  rw [intSignLift_of_ne_zero f (by omega)]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Casting `intSignLift f n` back into `R` recovers `f n` for every `n ≥ 1` whenever `f` takes
values in `{1, -1}` on positive integers. -/
theorem intSignLift_cast_eq {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1) {n : ℕ} (hn : 1 ≤ n) :
    ((intSignLift f n : ℤ) : R) = f n := by
  rw [intSignLift_of_ne_zero f (by omega)]
  split_ifs with h1
  · rw [Int.cast_one, h1]
  · rw [Int.cast_neg, Int.cast_one]
    rcases hpm n hn with hpos | hneg
    · exact absurd hpos h1
    · exact hneg.symm

/-- At any positive integer `n ≥ 1`, `intSignLift f n = 1` holds if and only if `f n = 1`. -/
theorem intSignLift_eq_one_iff {R : Type*} [CommRing R] {f : ArithmeticFunction R} {n : ℕ}
    (hn : 1 ≤ n) :
    intSignLift f n = 1 ↔ f n = 1 := by
  rw [intSignLift_of_ne_zero f (by omega)]
  split_ifs with h1
  · simp [h1]
  · simp [h1]

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, if `f` is completely multiplicative and
`±1`-valued on `n ≥ 1`, then `intSignLift f` is completely multiplicative over `ℤ`. -/
theorem isCompletelyMultiplicative_intSignLift {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1) :
    (intSignLift f).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn ↦ ?_⟩
  · exact (intSignLift_eq_one_iff (le_refl 1)).mpr hf.map_one
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hmn1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hm hn)
    have hpm_prod :
        intSignLift f m * intSignLift f n = 1 ∨ intSignLift f m * intSignLift f n = -1 := by
      rcases intSignLift_pm_one f m hm1 with hlm | hlm
      · rcases intSignLift_pm_one f n hn1 with hln | hln
        · exact Or.inl (by rw [hlm, hln, mul_one])
        · exact Or.inr (by rw [hlm, hln, one_mul])
      · rcases intSignLift_pm_one f n hn1 with hln | hln
        · exact Or.inr (by rw [hlm, hln, mul_one])
        · exact Or.inl (by rw [hlm, hln, neg_mul_neg, one_mul])
    refine intCast_pm_one_inj (R := R) (intSignLift_pm_one f (m * n) hmn1) hpm_prod ?_
    rw [Int.cast_mul, intSignLift_cast_eq hpm hmn1, intSignLift_cast_eq hpm hm1,
      intSignLift_cast_eq hpm hn1]
    exact hf.map_mul m n

/-- `intSignLift` preserves the bundled `IsPmOneMult` predicate whenever `(2 : R) ≠ 0`. -/
theorem isPmOneMult_intSignLift {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : IsPmOneMult f) :
    IsPmOneMult (intSignLift f) :=
  ⟨isCompletelyMultiplicative_intSignLift hf.1 hf.2, intSignLift_pm_one f⟩

/-- `intSignLift f` attains `+1` on `{n + 1, ..., n + k}` if and only if `f` does. -/
theorem intSignLift_run_iff {R : Type*} [CommRing R] {f : ArithmeticFunction R} (n k : ℕ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ k → intSignLift f (n + j) = 1) ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ k → f (n + j) = 1) := by
  refine forall_congr' fun j ↦ imp_congr_right fun hj1 ↦ imp_congr_right fun _ ↦ ?_
  exact intSignLift_eq_one_iff (by omega)

/-- `intSignLift f` has a consecutive `+1` run of length `k` if and only if `f` does. -/
theorem hasPlusRun_intSignLift_iff {R : Type*} [CommRing R] (f : ArithmeticFunction R) (k : ℕ) :
    HasPlusRun (intSignLift f) k ↔ HasPlusRun f k :=
  exists_congr fun n ↦ intSignLift_run_iff n k

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, `intSignLift f` has equal signs across
`{n + 1, ..., n + k}` if and only if `f` does. -/
theorem intSignLift_equalRun_iff {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hpm : ∀ m ≥ 1, f m = 1 ∨ f m = -1) (n k : ℕ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ k → intSignLift f (n + j) = intSignLift f (n + 1)) ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ k → f (n + j) = f (n + 1)) := by
  refine forall_congr' fun j ↦ imp_congr_right fun hj1 ↦ imp_congr_right fun _ ↦ ?_
  have hnj : 1 ≤ n + j := by omega
  have hn1 : 1 ≤ n + 1 := by omega
  constructor
  · intro heq
    rw [← intSignLift_cast_eq hpm hnj, ← intSignLift_cast_eq hpm hn1, heq]
  · intro heq
    refine intCast_pm_one_inj (R := R)
      (intSignLift_pm_one f (n + j) hnj) (intSignLift_pm_one f (n + 1) hn1) ?_
    rw [intSignLift_cast_eq hpm hnj, intSignLift_cast_eq hpm hn1, heq]

/-- Over any commutative ring `R` with `(2 : R) ≠ 0`, `intSignLift f` has an equal-sign run of
length `k` if and only if `f` does. -/
theorem hasEqualSignRun_intSignLift_iff {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hpm : ∀ m ≥ 1, f m = 1 ∨ f m = -1) (k : ℕ) :
    HasEqualSignRun (intSignLift f) k ↔ HasEqualSignRun f k :=
  exists_congr fun n ↦ intSignLift_equalRun_iff hpm n k

/-- Universal prime-profile equivalence: over `[CommRing R] [NeZero (2 : R)]`, `intSignLift f`
agrees on all primes with a `±1`-valued integer profile `π : ℕ → ℤ` if and only if `f` agrees on
all primes with `p ↦ (π p : R)`. -/
theorem intSignLift_primeProfile_iff {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    {π : ℕ → ℤ} (hπ : ∀ p : ℕ, p.Prime → π p = 1 ∨ π p = -1) :
    (∀ p : ℕ, p.Prime → intSignLift f p = π p) ↔
      (∀ p : ℕ, p.Prime → f p = (π p : R)) := by
  refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
  have hp1 : 1 ≤ p := hp.one_le
  refine ⟨fun h ↦ by rw [← intSignLift_cast_eq hpm hp1, h], fun h ↦ ?_⟩
  refine intCast_pm_one_inj (R := R) (intSignLift_pm_one f p hp1) (hπ p hp) ?_
  rw [intSignLift_cast_eq hpm hp1, h]

/-- Prime-profile equivalence for the Schur modulo-`3` profile `p ↦ if p = 3 then ε else J(p | 3)`.
-/
theorem intSignLift_schurProfile_iff {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (∀ p : ℕ, p.Prime → intSignLift f p = if p = 3 then ε else jacobiSym (p : ℤ) 3) ↔
      (∀ p : ℕ, p.Prime → f p = if p = 3 then (ε : R) else (jacobiSym (p : ℤ) 3 : R)) := by
  have hπ : ∀ p : ℕ, p.Prime →
      (if p = 3 then ε else jacobiSym (p : ℤ) 3) = 1 ∨
        (if p = 3 then ε else jacobiSym (p : ℤ) 3) = -1 := by
    intro p hp
    by_cases hp3 : p = 3
    · simpa [hp3] using hε
    · rw [ite_eq_right hp3]
      apply jacobiSym.eq_one_or_neg_one
      show Int.gcd (p : ℤ) (3 : ℕ) = 1
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes hp Nat.prime_three).mpr hp3
  refine (intSignLift_primeProfile_iff hpm hπ).trans ?_
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  by_cases hp3 : p = 3
  · simp [hp3]
  · simp [hp3]

/-- Prime-profile equivalence for the dyadic `χ₄` profile `p ↦ if p = 2 then ε else ZMod.χ₄ p`. -/
theorem intSignLift_chiFourProfile_iff {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (∀ p : ℕ, p.Prime → intSignLift f p = if p = 2 then ε else ZMod.χ₄ p) ↔
      (∀ p : ℕ, p.Prime → f p = if p = 2 then (ε : R) else (ZMod.χ₄ p : R)) := by
  have hπ : ∀ p : ℕ, p.Prime →
      (if p = 2 then ε else ZMod.χ₄ p) = 1 ∨ (if p = 2 then ε else ZMod.χ₄ p) = -1 := by
    intro p hp
    by_cases hp2 : p = 2
    · simpa [hp2] using hε
    · rw [ite_eq_right hp2, ZMod.χ₄_nat_eq_if_mod_four]
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
      rw [ite_eq_right (by omega : p % 2 ≠ 0)]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  refine (intSignLift_primeProfile_iff hpm hπ).trans ?_
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  by_cases hp2 : p = 2
  · simp [hp2]
  · simp [hp2]

/-- Prime-profile equivalence for a dyadic-and-ramified Jacobi profile
`p ↦ if p = 2 then ε₂ else if p = q then εq else jacobiSym d p`. -/
theorem intSignLift_dyadicJacobiProfile_iff {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    {d : ℤ} {q : ℕ} {ε₂ εq : ℤ} (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hεq : εq = 1 ∨ εq = -1)
    (hd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q → Int.gcd d p = 1) :
    (∀ p : ℕ, p.Prime →
        intSignLift f p = if p = 2 then ε₂ else if p = q then εq else jacobiSym d p) ↔
      (∀ p : ℕ, p.Prime →
        f p = if p = 2 then (ε₂ : R) else if p = q then (εq : R) else (jacobiSym d p : R)) := by
  have hπ : ∀ p : ℕ, p.Prime →
      (if p = 2 then ε₂ else if p = q then εq else jacobiSym d p) = 1 ∨
        (if p = 2 then ε₂ else if p = q then εq else jacobiSym d p) = -1 := by
    intro p hp
    by_cases hp2 : p = 2
    · simpa [hp2] using hε₂
    · rw [ite_eq_right hp2]
      by_cases hpq : p = q
      · simpa [hpq] using hεq
      · rw [ite_eq_right hpq]
        exact jacobiSym.eq_one_or_neg_one (hd p hp hp2 hpq)
  refine (intSignLift_primeProfile_iff hpm hπ).trans ?_
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  split_ifs
  · simp
  · simp
  · simp

end UniversalIntSignLift

/-! ### The Schur Modified Legendre Family Modulo `3` -/

section SchurModThreeFamily

private lemma jacobiSym_two_three : jacobiSym 2 3 = -1 := by
  rw [jacobiSym.at_two (by decide : Odd 3)]
  decide

private noncomputable def multFromPrimeProfile {R : Type*} [CommRing R]
    (σ : ℕ → R) : ArithmeticFunction R where
  toFun n :=
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors, σ p ^ n.factorization p
  map_zero' := ite_eq_left rfl

private lemma multFromPrimeProfile_eq_finsupp_prod {R : Type*} [CommRing R]
    (σ : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    multFromPrimeProfile σ n = n.factorization.prod (fun p k ↦ σ p ^ k) := by
  change (if n = 0 then 0 else ∏ p ∈ n.primeFactors, σ p ^ n.factorization p) = _
  rw [ite_eq_right hn]
  unfold Finsupp.prod
  rw [Nat.support_factorization]

private lemma isCompletelyMultiplicative_multFromPrimeProfile {R : Type*} [CommRing R]
    (σ : ℕ → R) :
    (multFromPrimeProfile σ).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn ↦ ?_⟩
  · rw [multFromPrimeProfile_eq_finsupp_prod σ one_ne_zero, Nat.factorization_one,
      Finsupp.prod_zero_index]
  · rw [multFromPrimeProfile_eq_finsupp_prod σ (mul_ne_zero hm hn),
      multFromPrimeProfile_eq_finsupp_prod σ hm,
      multFromPrimeProfile_eq_finsupp_prod σ hn,
      Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ _root_.pow_zero _) (fun _ _ _ ↦ _root_.pow_add _ _ _)

private lemma multFromPrimeProfile_prime {R : Type*} [CommRing R]
    (σ : ℕ → R) {p : ℕ} (hp : p.Prime) :
    multFromPrimeProfile σ p = σ p := by
  rw [multFromPrimeProfile_eq_finsupp_prod σ hp.ne_zero, hp.factorization]
  simp

private lemma prod_primeFactors_of_isCompletelyMultiplicative {R : Type*} [CommRing R]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative) {m : ℕ} (hm : m ≠ 0) :
    f m = ∏ p ∈ m.primeFactors, f p ^ m.factorization p := by
  have hprod := congrArg f (Nat.prod_primeFactors_pow_factorization hm)
  rw [hprod, hf.map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ hf.map_pow p (m.factorization p)

private lemma eq_on_primeFactors_of_isCompletelyMultiplicative {R : Type*} [CommRing R]
    {f g : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hg : g.IsCompletelyMultiplicative) {m : ℕ} (hm : m ≠ 0)
    (heq : ∀ p ∈ m.primeFactors, f p = g p) :
    f m = g m := by
  rw [prod_primeFactors_of_isCompletelyMultiplicative hf hm,
    prod_primeFactors_of_isCompletelyMultiplicative hg hm]
  exact Finset.prod_congr rfl fun p hp ↦ by rw [heq p hp]

/-- Schur's modified Legendre arithmetic function modulo `3` with parameter `ε : R` at the ramified
prime `3`: vanishes at `0`, and on `n ≥ 1` evaluates to
`∏ p ∈ n.primeFactors, (if p = 3 then ε else (jacobiSym (p : ℤ) 3 : R)) ^ n.factorization p`. -/
noncomputable def schurModThree {R : Type*} [CommRing R] (ε : R) : ArithmeticFunction R where
  toFun n :=
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (if p = 3 then ε else (jacobiSym (p : ℤ) 3 : R)) ^ n.factorization p
  map_zero' := ite_eq_left rfl

/-- `schurModThree ε` evaluates to `1` at `1`. -/
@[scoped simp]
theorem schurModThree_one {R : Type*} [CommRing R] (ε : R) :
    schurModThree ε 1 = 1 :=
  (isCompletelyMultiplicative_multFromPrimeProfile _).map_one

/-- For every `ε : R`, `schurModThree ε` is completely multiplicative. -/
theorem isCompletelyMultiplicative_schurModThree {R : Type*} [CommRing R] (ε : R) :
    (schurModThree ε).IsCompletelyMultiplicative :=
  isCompletelyMultiplicative_multFromPrimeProfile _

/-- Prime evaluation of `schurModThree ε`: sends `3 ↦ ε` and `p ≠ 3` to `(jacobiSym p 3 : R)`. -/
theorem schurModThree_prime {R : Type*} [CommRing R] (ε : R) {p : ℕ} (hp : p.Prime) :
    schurModThree ε p = if p = 3 then ε else (jacobiSym (p : ℤ) 3 : R) :=
  multFromPrimeProfile_prime _ hp

/-- At the ramified prime `3`, `schurModThree ε 3 = ε`. -/
@[scoped simp]
theorem schurModThree_three {R : Type*} [CommRing R] (ε : R) :
    schurModThree ε 3 = ε := by
  rw [schurModThree_prime ε Nat.prime_three, ite_eq_left rfl]

/-- At the prime `2`, `schurModThree ε 2 = -1`. -/
@[scoped simp]
theorem schurModThree_two {R : Type*} [CommRing R] (ε : R) :
    schurModThree ε 2 = -1 := by
  rw [schurModThree_prime ε Nat.prime_two, ite_eq_right (by omega)]
  norm_num [jacobiSym_two_three]

/-- Whenever `ε = 1 ∨ ε = -1`, `schurModThree ε n` lies in `{1, -1}` for every `n ≥ 1`. -/
theorem schurModThree_pm_one {R : Type*} [CommRing R] {ε : R} (hε : ε = 1 ∨ ε = -1) :
    ∀ n ≥ 1, schurModThree ε n = 1 ∨ schurModThree ε n = -1 := by
  intro n hn
  change (if n = 0 then 0 else _) = 1 ∨ (if n = 0 then 0 else _) = -1
  rw [ite_eq_right (by omega : n ≠ 0)]
  refine pm_one_prod n.primeFactors _ fun p hp ↦ pm_one_pow ?_ (n.factorization p)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hp3 : p = 3
  · simpa [hp3] using hε
  · rw [ite_eq_right hp3]
    have hcop : Int.gcd (p : ℤ) 3 = 1 := by
      change Int.gcd (p : ℤ) (3 : ℕ) = 1
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes hpp Nat.prime_three).mpr hp3
    rcases jacobiSym.eq_one_or_neg_one hcop with hj | hj
    · exact Or.inl (by rw [hj, Int.cast_one])
    · exact Or.inr (by rw [hj, Int.cast_neg, Int.cast_one])

/-- Whenever `ε = 1 ∨ ε = -1`, `schurModThree ε` satisfies `IsPmOneMult`. -/
theorem isPmOneMult_schurModThree {R : Type*} [CommRing R] {ε : R} (hε : ε = 1 ∨ ε = -1) :
    IsPmOneMult (schurModThree ε) :=
  ⟨isCompletelyMultiplicative_schurModThree ε, schurModThree_pm_one hε⟩

/-- On every integer `m` not divisible by `3`, `schurModThree ε m = (jacobiSym m 3 : R)`. -/
theorem schurModThree_eq_jacobiSym_of_not_dvd {R : Type*} [CommRing R] (ε : R) {m : ℕ}
    (hm : ¬ 3 ∣ m) :
    schurModThree ε m = (jacobiSym (m : ℤ) 3 : R) := by
  have hm0 : m ≠ 0 := fun h0 ↦ hm ⟨0, h0⟩
  let jArith : ArithmeticFunction R :=
    { toFun := fun n ↦ if n = 0 then 0 else (jacobiSym (n : ℤ) 3 : R)
      map_zero' := ite_eq_left rfl }
  have hjMult : jArith.IsCompletelyMultiplicative := by
    refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr
      ⟨by simp [jArith], fun {a b} ha hb ↦ ?_⟩
    simp only [jArith, ArithmeticFunction.coe_mk, ite_eq_right (mul_ne_zero ha hb),
      ite_eq_right ha, ite_eq_right hb, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
  have heq : schurModThree ε m = jArith m := by
    refine eq_on_primeFactors_of_isCompletelyMultiplicative
      (isCompletelyMultiplicative_schurModThree ε) hjMult hm0 fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp3 : p ≠ 3 := fun h3 ↦ hm (h3 ▸ hp_dvd)
    rw [schurModThree_prime ε hpp, ite_eq_right hp3]
    simp [jArith, hpp.ne_zero]
  rw [heq]
  simp [jArith, hm0]

/-- If `m % 3 = 1`, then `schurModThree ε m = 1`. -/
theorem schurModThree_of_mod_three_eq_one {R : Type*} [CommRing R] (ε : R) {m : ℕ}
    (hm : m % 3 = 1) :
    schurModThree ε m = 1 := by
  have hndvd : ¬ 3 ∣ m := by omega
  have hmod : (m : ℤ) % (3 : ℕ) = 1 := by omega
  rw [schurModThree_eq_jacobiSym_of_not_dvd ε hndvd, jacobiSym.mod_left, hmod,
    jacobiSym.one_left, Int.cast_one]

/-- If `m % 3 = 2`, then `schurModThree ε m = -1`. -/
theorem schurModThree_of_mod_three_eq_two {R : Type*} [CommRing R] (ε : R) {m : ℕ}
    (hm : m % 3 = 2) :
    schurModThree ε m = -1 := by
  have hndvd : ¬ 3 ∣ m := by omega
  have hmod : (m : ℤ) % (3 : ℕ) = 2 := by omega
  rw [schurModThree_eq_jacobiSym_of_not_dvd ε hndvd, jacobiSym.mod_left, hmod,
    jacobiSym_two_three, Int.cast_neg, Int.cast_one]

/-- Casting `schurModThree ε : ArithmeticFunction ℤ` into `ArithmeticFunction R` yields
`schurModThree (ε : R)`. -/
theorem schurModThree_intCast {R : Type*} [CommRing R] (ε : ℤ) :
    ((schurModThree ε : ArithmeticFunction ℤ) : ArithmeticFunction R) =
      schurModThree (ε : R) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine eq_on_primeFactors_of_isCompletelyMultiplicative
      (isCompletelyMultiplicative_schurModThree ε).intCast
      (isCompletelyMultiplicative_schurModThree (ε : R)) hn fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [ArithmeticFunction.intCoe_apply, schurModThree_prime ε hpp,
      schurModThree_prime (ε : R) hpp]
    by_cases hp3 : p = 3
    · simp [hp3]
    · simp [hp3]

/-- Attainment of consecutive equal-sign pairs by `schurModThree ε`: `{3, 4}` has `(1, 1)` when
`ε = 1`, while `{2, 3}` has `(-1, -1)` when `ε = -1`. -/
theorem schurModThree_has_equal_pair {R : Type*} [CommRing R] {ε : R} (hε : ε = 1 ∨ ε = -1) :
    HasEqualSignRun (schurModThree ε) 2 := by
  rw [hasEqualSignRun_two_iff]
  rcases hε with rfl | rfl
  · exact ⟨2, (schurModThree_three (1 : R)).trans
      (schurModThree_of_mod_three_eq_one (1 : R) (by omega)).symm⟩
  · exact ⟨1, (schurModThree_two (-1 : R)).trans (schurModThree_three (-1 : R)).symm⟩

/-- Complete avoidance of three consecutive equal values by `schurModThree ε`: among any three
consecutive positive integers `n + 1, n + 2, n + 3`, one is `≡ 1 (mod 3)` (value `+1`) and one is
`≡ 2 (mod 3)` (value `-1`). -/
theorem not_exists_equal_run_three_schurModThree {R : Type*} [CommRing R] [NeZero (2 : R)]
    (ε : R) :
    ¬ ∃ n : ℕ, schurModThree ε (n + 1) = schurModThree ε (n + 2) ∧
      schurModThree ε (n + 2) = schurModThree ε (n + 3) := by
  rintro ⟨n, h12, h23⟩
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · rw [schurModThree_of_mod_three_eq_one ε (by omega),
      schurModThree_of_mod_three_eq_two ε (by omega)] at h12
    exact one_ne_neg_one_of_neZero_two h12
  · have hac := h12.trans h23
    rw [schurModThree_of_mod_three_eq_two ε (by omega),
      schurModThree_of_mod_three_eq_one ε (by omega)] at hac
    exact one_ne_neg_one_of_neZero_two hac.symm
  · rw [schurModThree_of_mod_three_eq_one ε (by omega),
      schurModThree_of_mod_three_eq_two ε (by omega)] at h23
    exact one_ne_neg_one_of_neZero_two h23

/-- `schurModThree 1` and `schurModThree (-1)` are distinct over any commutative ring `R` with
`(2 : R) ≠ 0`. -/
theorem schurModThree_one_ne_neg_one {R : Type*} [CommRing R] [NeZero (2 : R)] :
    schurModThree (1 : R) ≠ schurModThree (-1 : R) := by
  intro h
  have h3 := DFunLike.congr_fun h 3
  rw [schurModThree_three, schurModThree_three] at h3
  exact one_ne_neg_one_of_neZero_two h3

end SchurModThreeFamily

/-! ### Schur--Lehmer--Mills Complete Classification -/

section SchurRigidityClassification

private lemma force_left_int {f : ArithmeticFunction ℤ}
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3))
    {a : ℕ} (ha : 1 ≤ a) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h1 : f (a + 1) = s) (h2 : f (a + 2) = s) :
    f a = -s := by
  have hfa : f a = 1 ∨ f a = -1 := hpm a ha
  have hne : f a ≠ s := by
    intro heq
    refine hno ⟨a - 1, ?_, ?_⟩
    · rw [show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega, heq, h1]
    · rw [show a - 1 + 2 = a + 1 by omega, show a - 1 + 3 = a + 2 by omega, h1, h2]
  omega

private lemma force_mid_int {f : ArithmeticFunction ℤ}
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3))
    {a : ℕ} (ha : 1 ≤ a) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h0 : f a = s) (h2 : f (a + 2) = s) :
    f (a + 1) = -s := by
  have hfa : f (a + 1) = 1 ∨ f (a + 1) = -1 := hpm (a + 1) (by omega)
  have hne : f (a + 1) ≠ s := by
    intro heq
    refine hno ⟨a - 1, ?_, ?_⟩
    · rw [show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega, h0, heq]
    · rw [show a - 1 + 2 = a + 1 by omega, show a - 1 + 3 = a + 2 by omega, heq, h2]
  omega

private lemma force_right_int {f : ArithmeticFunction ℤ}
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3))
    {a : ℕ} (ha : 1 ≤ a) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h0 : f a = s) (h1 : f (a + 1) = s) :
    f (a + 2) = -s := by
  have hfa : f (a + 2) = 1 ∨ f (a + 2) = -1 := hpm (a + 2) (by omega)
  have hne : f (a + 2) ≠ s := by
    intro heq
    refine hno ⟨a - 1, ?_, ?_⟩
    · rw [show a - 1 + 1 = a by omega, show a - 1 + 2 = a + 1 by omega, h0, h1]
    · rw [show a - 1 + 2 = a + 1 by omega, show a - 1 + 3 = a + 2 by omega, h1, heq]
  omega

private lemma map_two_eq_neg_one_int {f : ArithmeticFunction ℤ}
    (hf : f.IsCompletelyMultiplicative) (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) :
    f 2 = -1 := by
  rcases hpm 2 (by omega) with h2 | h2
  · exfalso
    have h1 : f 1 = 1 := hf.map_one
    have h3 : f 3 = -1 := force_right_int hpm hno (a := 1) (by omega) (Or.inl rfl) h1 h2
    have h4 : f 4 = 1 := by simpa [h2] using hf.map_mul 2 2
    have h6 : f 6 = -1 := by simpa [h2, h3] using hf.map_mul 2 3
    have h8 : f 8 = 1 := by simpa [h2, h4] using hf.map_mul 2 4
    have h9 : f 9 = 1 := by simpa [h3] using hf.map_mul 3 3
    have h7 : f 7 = -1 := force_left_int hpm hno (a := 7) (by omega) (Or.inl rfl) h8 h9
    have h10 : f 10 = -1 := force_right_int hpm hno (a := 8) (by omega) (Or.inl rfl) h8 h9
    have h5 : f 5 = -1 := by
      have hm : f (2 * 5) = f 2 * f 5 := hf.map_mul 2 5
      change f 10 = f 2 * f 5 at hm
      rw [h10, h2, one_mul] at hm
      exact hm.symm
    exact hno ⟨4, h5.trans h6.symm, h6.trans h7.symm⟩
  · exact h2

private lemma map_five_eq_neg_one_int {f : ArithmeticFunction ℤ}
    (hf : f.IsCompletelyMultiplicative) (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) :
    f 5 = -1 := by
  have h2 : f 2 = -1 := map_two_eq_neg_one_int hf hpm hno
  have h4 : f 4 = 1 := by simpa [h2] using hf.map_mul 2 2
  rcases hpm 5 (by omega) with h5 | h5
  · exfalso
    rcases hpm 3 (by omega) with h3 | h3
    · exact hno ⟨2, h3.trans h4.symm, h4.trans h5.symm⟩
    · have h6 : f 6 = 1 := by simpa [h2, h3] using hf.map_mul 2 3
      exact hno ⟨3, h4.trans h5.symm, h5.trans h6.symm⟩
  · exact h5

private lemma schur_case_five_mod_six {f : ArithmeticFunction ℤ}
    (hf : f.IsCompletelyMultiplicative) (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3))
    (h2 : f 2 = -1) {p : ℕ} (hp7 : 7 ≤ p) (hp6 : p % 6 = 5)
    (hbelow : ∀ m : ℕ, 1 ≤ m → m < p → f m = schurModThree (f 3) m) :
    f p = schurModThree (f 3) p := by
  have hp_val : schurModThree (f 3) p = -1 := schurModThree_of_mod_three_eq_two (f 3) (by omega)
  rcases hpm p (by omega) with hfp | hfp
  · exfalso
    let k : ℕ := (p + 1) / 6
    have hk : 2 ≤ k := by omega
    have hp_eq : p + 1 = 6 * k := by omega
    let q : ℕ := 6 * k - 2
    let u : ℕ := 2 * k - 1
    let v : ℕ := 4 * k - 1
    have hq_val : f q = 1 := by
      rw [hbelow q (by omega) (by omega)]
      exact schurModThree_of_mod_three_eq_one (f 3) (by omega)
    have h3u : f (3 * u) = -1 := by
      refine force_left_int hpm hno (a := 3 * u) (by omega) (Or.inl rfl) ?_ ?_
      · rw [show 3 * u + 1 = q by omega, hq_val]
      · rw [show 3 * u + 2 = p by omega, hfp]
    have h6k : f (2 * (3 * k)) = -1 := by
      rw [← show q + 2 = 2 * (3 * k) by omega]
      refine force_right_int hpm hno (a := q) (by omega) (Or.inl rfl) hq_val ?_
      rw [show q + 1 = p by omega, hfp]
    have h3v : f (3 * v) = 1 := by
      have h2q : f (2 * q) = -1 := by rw [hf.map_mul 2 q, h2, hq_val, mul_one]
      have h2p : f (2 * p) = -1 := by rw [hf.map_mul 2 p, h2, hfp, mul_one]
      have idx2 : 2 * q + 2 = 2 * p := by omega
      have hm := force_mid_int hpm hno (a := 2 * q) (by omega) (s := -1) (Or.inr rfl) h2q
        (idx2 ▸ h2p)
      rw [show 2 * q + 1 = 3 * v by omega] at hm
      omega
    have heu : f 3 * f u = -1 := (hf.map_mul 3 u).symm.trans h3u
    have hek : f 3 * f k = 1 := by
      rw [hf.map_mul 2 (3 * k), hf.map_mul 3 k, h2] at h6k
      omega
    have hev : f 3 * f v = 1 := (hf.map_mul 3 v).symm.trans h3v
    have hk_mod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk_mod with hk0 | hk1 | hk2
    · have hfu : f u = -1 :=
        (hbelow u (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_two (f 3) (by omega))
      have hfv : f v = -1 :=
        (hbelow v (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_two (f 3) (by omega))
      rw [hfu] at heu
      rw [hfv] at hev
      omega
    · have hfk : f k = 1 :=
        (hbelow k (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_one (f 3) hk1)
      have hfu : f u = 1 :=
        (hbelow u (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_one (f 3) (by omega))
      rw [hfk] at hek
      rw [hfu] at heu
      omega
    · have hfk : f k = -1 :=
        (hbelow k (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_two (f 3) hk2)
      have hfv : f v = 1 :=
        (hbelow v (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_one (f 3) (by omega))
      rw [hfk] at hek
      rw [hfv] at hev
      omega
  · rw [hfp, hp_val]

private lemma schur_case_one_mod_six {f : ArithmeticFunction ℤ}
    (hf : f.IsCompletelyMultiplicative) (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3))
    (h2 : f 2 = -1) {p : ℕ} (hp7 : 7 ≤ p) (hp6 : p % 6 = 1)
    (hbelow : ∀ m : ℕ, 1 ≤ m → m < p → f m = schurModThree (f 3) m) :
    f p = schurModThree (f 3) p := by
  have hp_val : schurModThree (f 3) p = 1 := schurModThree_of_mod_three_eq_one (f 3) (by omega)
  rcases hpm p (by omega) with hfp | hfp
  · rw [hfp, hp_val]
  · exfalso
    let k : ℕ := p / 6
    have hk : 1 ≤ k := by omega
    have hp_eq : p = 6 * k + 1 := by omega
    let w : ℕ := 3 * k + 1
    let u : ℕ := 2 * k + 1
    let v : ℕ := 4 * k + 1
    have hw_val : f w = 1 :=
      (hbelow w (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_one (f 3) (by omega))
    have hp1_val : f (p + 1) = -1 := by
      rw [show p + 1 = 2 * w by omega, hf.map_mul 2 w, h2, hw_val]
      ring
    have h6k : f (2 * (3 * k)) = 1 := by
      have idx1 : 2 * (3 * k) + 1 = p := by omega
      have idx2 : 2 * (3 * k) + 2 = p + 1 := by omega
      have hl := force_left_int hpm hno (a := 2 * (3 * k)) (by omega) (s := -1) (Or.inr rfl)
        (idx1 ▸ hfp) (idx2 ▸ hp1_val)
      omega
    have h3u : f (3 * u) = 1 := by
      have hr := force_right_int hpm hno (a := p) (by omega) (s := -1) (Or.inr rfl) hfp hp1_val
      rw [show p + 2 = 3 * u by omega] at hr
      omega
    have h3v : f (3 * v) = -1 := by
      have h2p : f (2 * p) = 1 := by rw [hf.map_mul 2 p, h2, hfp, neg_mul_neg, one_mul]
      have h2p1 : f (2 * (p + 1)) = 1 := by
        rw [hf.map_mul 2 (p + 1), h2, hp1_val, neg_mul_neg, one_mul]
      have idx2 : 2 * p + 2 = 2 * (p + 1) := by omega
      have hm := force_mid_int hpm hno (a := 2 * p) (by omega) (Or.inl rfl) h2p (idx2 ▸ h2p1)
      rwa [show 2 * p + 1 = 3 * v by omega] at hm
    have hek : f 3 * f k = -1 := by
      rw [hf.map_mul 2 (3 * k), hf.map_mul 3 k, h2] at h6k
      omega
    have heu : f 3 * f u = 1 := (hf.map_mul 3 u).symm.trans h3u
    have hev : f 3 * f v = -1 := (hf.map_mul 3 v).symm.trans h3v
    have hk_mod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk_mod with hk0 | hk1 | hk2
    · have hfu : f u = 1 :=
        (hbelow u (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_one (f 3) (by omega))
      have hfv : f v = 1 :=
        (hbelow v (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_one (f 3) (by omega))
      rw [hfu] at heu
      rw [hfv] at hev
      omega
    · have hfk : f k = 1 :=
        (hbelow k (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_one (f 3) hk1)
      have hfv : f v = -1 :=
        (hbelow v (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_two (f 3) (by omega))
      rw [hfk] at hek
      rw [hfv] at hev
      omega
    · have hfk : f k = -1 :=
        (hbelow k (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_two (f 3) hk2)
      have hfu : f u = -1 :=
        (hbelow u (by omega) (by omega)).trans (schurModThree_of_mod_three_eq_two (f 3) (by omega))
      rw [hfk] at hek
      rw [hfu] at heu
      omega

private lemma eq_schurModThree_int_on_primes {f : ArithmeticFunction ℤ}
    (hf : f.IsCompletelyMultiplicative) (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) :
    ∀ p : ℕ, p.Prime → f p = schurModThree (f 3) p := by
  have h2 : f 2 = -1 := map_two_eq_neg_one_int hf hpm hno
  have h5 : f 5 = -1 := map_five_eq_neg_one_int hf hpm hno
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp
    have hbelow : ∀ m : ℕ, 1 ≤ m → m < p → f m = schurModThree (f 3) m := by
      intro m hm1 hmp
      refine eq_on_primeFactors_of_isCompletelyMultiplicative hf
        (isCompletelyMultiplicative_schurModThree (f 3)) (by omega) fun q hq ↦ ?_
      exact ih q (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)) hmp)
        (Nat.prime_of_mem_primeFactors hq)
    by_cases hp7 : p < 7
    · have hp_two_le : 2 ≤ p := hp.two_le
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl
      · rw [h2, schurModThree_two]
      · rw [schurModThree_three]
      · exact absurd hp (by decide)
      · rw [h5, schurModThree_of_mod_three_eq_two (f 3) (by omega)]
      · exact absurd hp (by decide)
    · have hp7' : 7 ≤ p := by omega
      have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
      have hndvd3 : ¬ 3 ∣ p := fun hd3 ↦ by
        rcases (Nat.dvd_prime hp).mp hd3 with h31 | h3p
        · omega
        · omega
      have hp6 : p % 6 = 5 ∨ p % 6 = 1 := by omega
      rcases hp6 with hp6_5 | hp6_1
      · exact schur_case_five_mod_six hf hpm hno h2 hp7' hp6_5 hbelow
      · exact schur_case_one_mod_six hf hpm hno h2 hp7' hp6_1 hbelow

private lemma intSignLift_no_equal_run_three {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) :
    ¬ ∃ n : ℕ, intSignLift f (n + 1) = intSignLift f (n + 2) ∧
      intSignLift f (n + 2) = intSignLift f (n + 3) := by
  rwa [← hasEqualSignRun_three_iff, hasEqualSignRun_intSignLift_iff hpm 3,
    hasEqualSignRun_three_iff]

/-- Step 1 of Schur rigidity over an arbitrary commutative ring `R` with `(2 : R) ≠ 0`: any
completely multiplicative `±1`-valued arithmetic function avoiding three consecutive equal signs
satisfies `f 2 = -1`. -/
theorem map_two_eq_neg_one_of_no_equal_run_three {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) :
    f 2 = -1 := by
  have hno_lift := intSignLift_no_equal_run_three hpm hno
  have h2_int : intSignLift f 2 = -1 :=
    map_two_eq_neg_one_int (isCompletelyMultiplicative_intSignLift hf hpm)
      (intSignLift_pm_one f) hno_lift
  rw [← intSignLift_cast_eq hpm (by omega : 1 ≤ 2), h2_int, Int.cast_neg, Int.cast_one]

/-- Step 2 of Schur rigidity over an arbitrary commutative ring `R` with `(2 : R) ≠ 0`: any
completely multiplicative `±1`-valued arithmetic function avoiding three consecutive equal signs
satisfies `f 5 = -1`. -/
theorem map_five_eq_neg_one_of_no_equal_run_three {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) :
    f 5 = -1 := by
  have hno_lift := intSignLift_no_equal_run_three hpm hno
  have h5_int : intSignLift f 5 = -1 :=
    map_five_eq_neg_one_int (isCompletelyMultiplicative_intSignLift hf hpm)
      (intSignLift_pm_one f) hno_lift
  rw [← intSignLift_cast_eq hpm (by omega : 1 ≤ 5), h5_int, Int.cast_neg, Int.cast_one]

/-- Converse Schur--Lehmer--Mills classification over any commutative ring `R` with `(2 : R) ≠ 0`:
if `f` is completely multiplicative, `±1`-valued on `n ≥ 1`, and avoids three consecutive equal
values, then on all primes `f` agrees with the Schur modulo-`3` profile for some `ε ∈ {1, -1}`. -/
theorem eq_schur_mod_three_of_no_equal_run_three {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      ∀ p : ℕ, p.Prime → f p = if p = 3 then ε else (jacobiSym (p : ℤ) 3 : R) := by
  have hno_lift := intSignLift_no_equal_run_three hpm hno
  let εℤ : ℤ := intSignLift f 3
  have hεℤ : εℤ = 1 ∨ εℤ = -1 := intSignLift_pm_one f 3 (by omega)
  have hprimes_int : ∀ p : ℕ, p.Prime →
      intSignLift f p = if p = 3 then εℤ else jacobiSym (p : ℤ) 3 := by
    intro p hp
    rw [eq_schurModThree_int_on_primes (isCompletelyMultiplicative_intSignLift hf hpm)
      (intSignLift_pm_one f) hno_lift p hp, schurModThree_prime εℤ hp]
    simp
  refine ⟨(εℤ : R), ?_, (intSignLift_schurProfile_iff hpm hεℤ).mp hprimes_int⟩
  rcases hεℤ with h1 | h1
  · exact Or.inl (by rw [h1, Int.cast_one])
  · exact Or.inr (by rw [h1, Int.cast_neg, Int.cast_one])

/-- Under the hypotheses of `eq_schur_mod_three_of_no_equal_run_three`, `f` is globally equal to
`schurModThree (f 3)`. -/
theorem eq_schurModThree_of_no_equal_run_three {R : Type*} [CommRing R]
    [NeZero (2 : R)] {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1)
    (hno : ¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) :
    f = schurModThree (f 3) := by
  rcases eq_schur_mod_three_of_no_equal_run_three hf hpm hno with ⟨ε, _, hprimes⟩
  have hε3 : f 3 = ε := by simpa using hprimes 3 Nat.prime_three
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine eq_on_primeFactors_of_isCompletelyMultiplicative hf
      (isCompletelyMultiplicative_schurModThree (f 3)) hn fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [hprimes p hpp, hε3, schurModThree_prime ε hpp]

/-- **Schur--Lehmer--Mills Complete Rigidity Theorem**: over any commutative ring `R` with
`(2 : R) ≠ 0`, a completely multiplicative `±1`-valued arithmetic function `f` avoids three
consecutive equal values if and only if `f = schurModThree 1` or `f = schurModThree (-1)`. -/
theorem no_equal_run_three_iff_eq_schur_mod_three {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : f.IsCompletelyMultiplicative)
    (hpm : ∀ n ≥ 1, f n = 1 ∨ f n = -1) :
    (¬ ∃ n : ℕ, f (n + 1) = f (n + 2) ∧ f (n + 2) = f (n + 3)) ↔
      (f = schurModThree 1 ∨ f = schurModThree (-1)) := by
  constructor
  · intro hno
    have heq : f = schurModThree (f 3) :=
      eq_schurModThree_of_no_equal_run_three hf hpm hno
    rcases hpm 3 (by omega) with h3 | h3
    · exact Or.inl (h3 ▸ heq)
    · exact Or.inr (h3 ▸ heq)
  · rintro (rfl | rfl)
    · exact not_exists_equal_run_three_schurModThree 1
    · exact not_exists_equal_run_three_schurModThree (-1)

/-- Predicate formulation of the Schur--Lehmer--Mills equivalence in terms of `IsPmOneMult` and
`HasEqualSignRun f 3`. -/
theorem not_hasEqualSignRun_three_iff {R : Type*} [CommRing R] [NeZero (2 : R)]
    {f : ArithmeticFunction R} (hf : IsPmOneMult f) :
    ¬ HasEqualSignRun f 3 ↔ ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ f = schurModThree ε := by
  rw [hasEqualSignRun_three_iff, no_equal_run_three_iff_eq_schur_mod_three hf.1 hf.2]
  constructor
  · rintro (h1 | h2)
    · exact ⟨1, Or.inl rfl, h1⟩
    · exact ⟨-1, Or.inr rfl, h2⟩
  · rintro ⟨ε, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

end SchurRigidityClassification

/-! ### Chinese Remainder Theorem Prime-Flip Sign Modification -/

section CRTPrimeFlip
/-- Prime-flip twist of an arithmetic function `f : ArithmeticFunction R` across a set of primes
`S : Set ℕ`, multiplying `f n` by `(-1) ^ n.factorization p` for each `p ∈ n.primeFactors ∩ S`. -/
noncomputable def primeFlip {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    (S : Set ℕ) : ArithmeticFunction R :=
  (multFromPrimeProfile (fun p ↦ @ite R (p ∈ S) (Classical.dec (p ∈ S)) (-1) 1)).pmul f

/-- At `1`, `primeFlip f S 1 = f 1`. -/
@[scoped simp]
theorem primeFlip_one {R : Type*} [CommRing R] (f : ArithmeticFunction R) (S : Set ℕ) :
    primeFlip f S 1 = f 1 := by
  change multFromPrimeProfile _ 1 * f 1 = f 1
  rw [(isCompletelyMultiplicative_multFromPrimeProfile _).map_one, one_mul]

/-- `primeFlip` preserves complete multiplicativity for every `S : Set ℕ`. -/
theorem isCompletelyMultiplicative_primeFlip {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsCompletelyMultiplicative) (S : Set ℕ) :
    (primeFlip f S).IsCompletelyMultiplicative :=
  (isCompletelyMultiplicative_multFromPrimeProfile _).pmul hf

/-- `primeFlip` preserves `IsPmOneMult` for every `S : Set ℕ`. -/
theorem isPmOneMult_primeFlip {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : IsPmOneMult f) (S : Set ℕ) :
    IsPmOneMult (primeFlip f S) := by
  refine ⟨isCompletelyMultiplicative_primeFlip hf.1 S, fun n hn ↦ ?_⟩
  have hmult : multFromPrimeProfile
      (fun p ↦ @ite R (p ∈ S) (Classical.dec (p ∈ S)) (-1) 1) n = 1 ∨
    multFromPrimeProfile
      (fun p ↦ @ite R (p ∈ S) (Classical.dec (p ∈ S)) (-1) 1) n = -1 := by
    change (if n = 0 then 0 else _) = 1 ∨ (if n = 0 then 0 else _) = -1
    rw [ite_eq_right (by omega : n ≠ 0)]
    refine pm_one_prod n.primeFactors _ fun p _ ↦ pm_one_pow ?_ (n.factorization p)
    dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  change multFromPrimeProfile _ n * f n = 1 ∨ multFromPrimeProfile _ n * f n = -1
  rcases hmult with hm1 | hm1
  · rw [hm1, one_mul]
    exact hf.2 n hn
  · rcases hf.2 n hn with hf1 | hf1
    · exact Or.inr (by rw [hm1, hf1, mul_one])
    · exact Or.inl (by rw [hm1, hf1, neg_mul_neg, one_mul])

/-- At a prime `p ∈ S`, `primeFlip f S p = - f p`. -/
theorem primeFlip_prime_of_mem {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    {S : Set ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) :
    primeFlip f S p = -f p := by
  change multFromPrimeProfile _ p * f p = -f p
  rw [multFromPrimeProfile_prime _ hp]
  simp [hpS]

/-- At a prime `p ∉ S`, `primeFlip f S p = f p`. -/
theorem primeFlip_prime_of_not_mem {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    {S : Set ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) :
    primeFlip f S p = f p := by
  change multFromPrimeProfile _ p * f p = f p
  rw [multFromPrimeProfile_prime _ hp]
  simp [hpS]

/-- `primeFlip` is involutive for every `f : ArithmeticFunction R` and `S : Set ℕ`. -/
@[scoped simp]
theorem primeFlip_primeFlip {R : Type*} [CommRing R] (f : ArithmeticFunction R) (S : Set ℕ) :
    primeFlip (primeFlip f S) S = f := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · change multFromPrimeProfile _ n * (multFromPrimeProfile _ n * f n) = f n
    rw [← mul_assoc]
    suffices hsq :
        multFromPrimeProfile (fun p ↦ @ite R (p ∈ S) (Classical.dec (p ∈ S)) (-1) 1) n *
          multFromPrimeProfile (fun p ↦ @ite R (p ∈ S) (Classical.dec (p ∈ S)) (-1) 1) n = 1 by
      rw [hsq, one_mul]
    change (if n = 0 then 0 else _) * (if n = 0 then 0 else _) = 1
    rw [ite_eq_right hn, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p _ ↦ ?_
    rw [← mul_pow]
    dsimp only
    split_ifs
    · rw [show (-1 : R) * (-1 : R) = 1 by ring, one_pow]
    · rw [one_mul, one_pow]

private lemma primeFlip_eq_of_disjoint_primeFactors {R : Type*} [CommRing R]
    (f : ArithmeticFunction R) {S : Set ℕ} {m : ℕ} (hm : m ≠ 0)
    (hdisj : ∀ p ∈ m.primeFactors, p ∉ S) :
    primeFlip f S m = f m := by
  change multFromPrimeProfile _ m * f m = f m
  suffices h1 :
      multFromPrimeProfile (fun p ↦ @ite R (p ∈ S) (Classical.dec (p ∈ S)) (-1) 1) m = 1 by
    rw [h1, one_mul]
  change (if m = 0 then 0 else _) = 1
  rw [ite_eq_right hm]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hpnot : p ∉ S := hdisj p hp
  simp [hpnot]

/-- If every prime in `S` exceeds `B`, then `primeFlip f S m = f m` for all `m ≤ B`. -/
theorem primeFlip_eq_of_lt_primes {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    {S : Set ℕ} {B : ℕ} (hS : ∀ p ∈ S, B < p) {m : ℕ} (hm : m ≤ B) :
    primeFlip f S m = f m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · refine primeFlip_eq_of_disjoint_primeFactors f hm0 fun p hp hpS ↦ ?_
    have hpm : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_primeFactors hp)
    have hBp : B < p := hS p hpS
    omega

private lemma crt_distinct_prime_run (L k : ℕ) :
    ∃ (P : ℕ → ℕ) (n : ℕ), 1 ≤ n ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → (P j).Prime ∧ L < P j) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → P i ≠ P j) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → n + j ≡ P j [MOD (P j) ^ 2]) := by
  induction k with
  | zero =>
    exact ⟨fun _ ↦ 2, 1, le_refl 1, fun _ h1 h0 ↦ by omega,
      fun _ _ h1 h0 _ _ _ ↦ by omega, fun _ h1 h0 ↦ by omega⟩
  | succ k ih =>
    rcases ih with ⟨P, n, hn1, hPprime, hPinj, hPmod⟩
    let Q : ℕ := ∏ i ∈ Finset.Icc 1 k, (P i) ^ 2
    have hQpos : 0 < Q := Finset.prod_pos fun i hi ↦
      pow_pos (hPprime i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).1.pos 2
    rcases Nat.exists_infinite_primes (max L Q + k + 2) with ⟨q, hq_ge, hq_prime⟩
    have hcop : Q.Coprime (q ^ 2) := by
      refine (Nat.Prime.coprime_iff_not_dvd hq_prime).mpr (fun hdvd ↦ ?_) |>.symm.pow_right 2
      have hle : q ≤ Q := Nat.le_of_dvd hQpos hdvd
      omega
    let target : ℕ := q ^ 2 + q - (k + 1)
    let x : ℕ := (Nat.chineseRemainder hcop n target).1
    have hxQ : x ≡ n [MOD Q] := (Nat.chineseRemainder hcop n target).2.1
    have hxq : x ≡ target [MOD q ^ 2] := (Nat.chineseRemainder hcop n target).2.2
    let n' : ℕ := x + Q * q ^ 2
    have hn'1 : 1 ≤ n' := by
      have hmul : 0 < Q * q ^ 2 := Nat.mul_pos hQpos (pow_pos hq_prime.pos 2)
      omega
    let P' : ℕ → ℕ := fun j ↦ if j = k + 1 then q else P j
    refine ⟨P', n', hn'1, ?_, ?_, ?_⟩
    · intro j hj1 hjk1
      by_cases hj : j = k + 1
      · simpa [P', hj] using And.intro hq_prime (by omega : L < q)
      · simpa [P', hj] using hPprime j hj1 (by omega)
    · intro i j hi1 hik1 hj1 hjk1 hij
      have hne_q : ∀ m : ℕ, 1 ≤ m → m ≤ k → P m ≠ q := by
        intro m hm1 hmk hmq
        have hdvdQ : (P m) ^ 2 ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, hmk⟩)
        have hp1 : 1 ≤ P m := (hPprime m hm1 hmk).1.one_le
        have hPm_le_Q : P m ≤ Q := le_trans (by nlinarith) (Nat.le_of_dvd hQpos hdvdQ)
        omega
      by_cases hi : i = k + 1
      · have hj : j ≠ k + 1 := by omega
        simpa [P', hi, hj] using (hne_q j hj1 (by omega)).symm
      · by_cases hj : j = k + 1
        · simpa [P', hi, hj] using hne_q i hi1 (by omega)
        · simpa [P', hi, hj] using hPinj i j hi1 (by omega) hj1 (by omega) hij
    · intro j hj1 hjk1
      by_cases hj : j = k + 1
      · subst hj
        simp only [P', ite_eq_left rfl]
        have hshift : x + Q * q ^ 2 ≡ x [MOD q ^ 2] := by simp [Nat.ModEq, mul_comm Q]
        have hadd : n' + (k + 1) ≡ target + (k + 1) [MOD q ^ 2] :=
          (hshift.trans hxq).add_right (k + 1)
        have htarget_eq : target + (k + 1) = q + 1 * q ^ 2 := by
          have hk1_lt_q : k + 1 < q := by omega
          omega
        have hmodq : q + 1 * q ^ 2 ≡ q [MOD q ^ 2] := by simp [Nat.ModEq]
        rw [htarget_eq] at hadd
        exact hadd.trans hmodq
      · simp only [P', ite_eq_right hj]
        have hdvdQ : (P j) ^ 2 ∣ Q :=
          Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
        have hn'Q : n' ≡ n [MOD Q] :=
          (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl x)).trans hxQ
        exact ((hn'Q.of_dvd hdvdQ).add_right j).trans (hPmod j hj1 (by omega))

/-- **Lehmer--Lehmer CRT Prime-Flip Run Theorem**: for any completely multiplicative `±1`-valued
arithmetic function `f : ArithmeticFunction R`, any cutoff `B : ℕ`, and any run length `k : ℕ`,
there exists a set `S` of primes strictly exceeding `B` such that `primeFlip f S` agrees with `f`
on `{0, ..., B}` and attains `+1` across `k` consecutive positive arguments. -/
theorem exists_primeFlip_hasPlusRun {R : Type*} [CommRing R] {f : ArithmeticFunction R}
    (hf : IsPmOneMult f) (B k : ℕ) :
    ∃ S : Set ℕ, (∀ p ∈ S, p.Prime ∧ B < p) ∧
      (∀ m : ℕ, m ≤ B → primeFlip f S m = f m) ∧
      HasPlusRun (primeFlip f S) k := by
  let L : ℕ := max B k
  rcases crt_distinct_prime_run L k with ⟨P, n, hn1, hPprime, hPinj, hPmod⟩
  let S : Set ℕ := {p : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p = P j ∧ f (n + j) ≠ 1}
  have hS_above : ∀ p ∈ S, p.Prime ∧ B < p := by
    rintro p ⟨j, hj1, hjk, rfl, _⟩
    rcases hPprime j hj1 hjk with ⟨hpj, hLj⟩
    exact ⟨hpj, lt_of_le_of_lt (le_max_left B k) hLj⟩
  refine ⟨S, hS_above, fun m hm ↦ primeFlip_eq_of_lt_primes f (fun p hp ↦ (hS_above p hp).2) hm,
    ⟨n, fun j hj1 hjk ↦ ?_⟩⟩
  rcases hPprime j hj1 hjk with ⟨hpj_prime, hLj⟩
  have hkL : k ≤ L := le_max_right B k
  have hpj_dvd_nj : P j ∣ n + j := by
    have hmod_pj : n + j ≡ P j [MOD P j] :=
      (hPmod j hj1 hjk).of_dvd (dvd_pow_self (P j) (by omega))
    exact (hmod_pj.dvd_iff (dvd_refl (P j))).mpr (dvd_refl (P j))
  let mj : ℕ := (n + j) / P j
  have hnj_eq : n + j = P j * mj := (Nat.mul_div_cancel' hpj_dvd_nj).symm
  have hmj_ne : mj ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hnj_eq
    omega
  have hpj_not_dvd_mj : ¬ P j ∣ mj := by
    intro hdvd_mj
    have hdvd_sq : (P j) ^ 2 ∣ n + j := by
      rw [hnj_eq, sq]
      exact mul_dvd_mul_left (P j) hdvd_mj
    have hdvd_pj : (P j) ^ 2 ∣ P j :=
      ((hPmod j hj1 hjk).dvd_iff (dvd_refl ((P j) ^ 2))).mp hdvd_sq
    have hle_sq : (P j) ^ 2 ≤ P j := Nat.le_of_dvd hpj_prime.pos hdvd_pj
    have hpj_two : 2 ≤ P j := hpj_prime.two_le
    nlinarith
  have hdisj_mj : ∀ q ∈ mj.primeFactors, q ∉ S := by
    rintro q hq ⟨i, hi1, hik, rfl, _⟩
    have hPi_dvd_mj : P i ∣ mj := Nat.dvd_of_mem_primeFactors hq
    by_cases hij : i = j
    · exact hpj_not_dvd_mj (hij ▸ hPi_dvd_mj)
    · have hPi_dvd_nj : P i ∣ n + j := dvd_trans hPi_dvd_mj ⟨P j, by rw [hnj_eq, mul_comm]⟩
      have hPi_dvd_ni : P i ∣ n + i :=
        (((hPmod i hi1 hik).of_dvd (dvd_pow_self (P i) (by omega))).dvd_iff
          (dvd_refl (P i))).mpr (dvd_refl (P i))
      rcases hPprime i hi1 hik with ⟨_, hLi⟩
      by_cases hlt : i < j
      · rw [show n + j = (n + i) + (j - i) by omega] at hPi_dvd_nj
        have hle_diff := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hPi_dvd_ni).mp hPi_dvd_nj)
        omega
      · rw [show n + i = (n + j) + (i - j) by omega] at hPi_dvd_ni
        have hle_diff := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hPi_dvd_nj).mp hPi_dvd_ni)
        omega
  rw [hnj_eq, (isCompletelyMultiplicative_primeFlip hf.1 S).map_mul,
    primeFlip_eq_of_disjoint_primeFactors f hmj_ne hdisj_mj]
  by_cases hfnj : f (n + j) = 1
  · have hpj_notin : P j ∉ S := by
      rintro ⟨i, hi1, hik, hPeq, hfi_ne⟩
      have hij_eq : i = j := by
        by_contra hij_ne
        exact hPinj i j hi1 hik hj1 hjk hij_ne hPeq.symm
      exact hfi_ne (hij_eq ▸ hfnj)
    rw [primeFlip_prime_of_not_mem f hpj_prime hpj_notin, ← hf.1.map_mul, ← hnj_eq, hfnj]
  · have hfnj_neg : f (n + j) = -1 := (hf.2 (n + j) (by omega)).resolve_left hfnj
    have hpj_in : P j ∈ S := ⟨j, hj1, hjk, rfl, hfnj⟩
    rw [primeFlip_prime_of_mem f hpj_prime hpj_in, neg_mul, ← hf.1.map_mul, ← hnj_eq, hfnj_neg,
      neg_neg]

/-- For every run length `k : ℕ`, there exists a completely multiplicative `±1`-valued integer
arithmetic function attaining `k` consecutive `+1` values. -/
theorem exists_pmOneMult_hasPlusRun (k : ℕ) :
    ∃ g : ArithmeticFunction ℤ, IsPmOneMult g ∧ HasPlusRun g k := by
  have hschur : IsPmOneMult (schurModThree (1 : ℤ)) :=
    isPmOneMult_schurModThree (Or.inl rfl)
  rcases exists_primeFlip_hasPlusRun hschur 0 k with ⟨S, _, _, hrun⟩
  exact ⟨primeFlip (schurModThree (1 : ℤ)) S, isPmOneMult_primeFlip hschur S, hrun⟩

end CRTPrimeFlip

/-! ### Data-Only Schur Profile Records and Closed Ground Inhabitants -/

section GroundProfilesAndProducers

/-- Closed integer Schur arithmetic function with ramified value `schurPlus 3 = 1`. -/
noncomputable def schurPlus : ArithmeticFunction ℤ := schurModThree 1

/-- Closed integer Schur arithmetic function with ramified value `schurMinus 3 = -1`. -/
noncomputable def schurMinus : ArithmeticFunction ℤ := schurModThree (-1)

/-- At `3`, `schurPlus 3 = 1`. -/
@[scoped simp]
theorem schurPlus_three : schurPlus 3 = 1 := schurModThree_three 1

/-- At `3`, `schurMinus 3 = -1`. -/
@[scoped simp]
theorem schurMinus_three : schurMinus 3 = -1 := schurModThree_three (-1)

/-- `schurPlus` and `schurMinus` are distinct integer arithmetic functions. -/
theorem schurPlus_ne_schurMinus : schurPlus ≠ schurMinus := schurModThree_one_ne_neg_one

/-- Data-only parameter record encoding a Schur modified Legendre profile: a coprime-periodicity
modulus `modulus`, the prime sign `ramifiedSign` at `3`, and a positive offset `runPairStart`
whose successor pair `{runPairStart + 1, runPairStart + 2}` exhibits equal signs. -/
structure SchurCharacterSpec where
  /-- Periodicity modulus on residue classes coprime to `modulus`. -/
  modulus : ℕ
  /-- Assigned sign in `{1, -1}` at the ramified prime `3`. -/
  ramifiedSign : ℤ
  /-- Positive offset `n` at which `schurModThree ramifiedSign` has equal values on `{n+1, n+2}`. -/
  runPairStart : ℕ

/-- Extensionality for `SchurCharacterSpec`. -/
theorem SchurCharacterSpec.ext {a b : SchurCharacterSpec}
    (hmod : a.modulus = b.modulus) (hsign : a.ramifiedSign = b.ramifiedSign)
    (hstart : a.runPairStart = b.runPairStart) :
    a = b := by
  cases a
  cases b
  congr

/-- Canonical ground `SchurCharacterSpec` producer for `ε = +1` (`modulus = 3`, `runPairStart = 2`
corresponding to `{3, 4}`). -/
def schurPlusSpec : SchurCharacterSpec where
  modulus := 3
  ramifiedSign := 1
  runPairStart := 2

/-- Canonical ground `SchurCharacterSpec` producer for `ε = -1` (`modulus = 6`, `runPairStart = 1`
corresponding to `{2, 3}`). -/
def schurMinusSpec : SchurCharacterSpec where
  modulus := 6
  ramifiedSign := -1
  runPairStart := 1

/-- The ground records `schurPlusSpec` and `schurMinusSpec` are distinct. -/
theorem schurPlusSpec_ne_schurMinusSpec : schurPlusSpec ≠ schurMinusSpec := by
  intro h
  have hm := congrArg SchurCharacterSpec.modulus h
  change 3 = 6 at hm
  omega

/-- Well-formedness predicate on `SchurCharacterSpec`: `modulus` is a positive multiple of `3`,
`ramifiedSign ∈ {1, -1}`, `1 ≤ runPairStart`, `schurModThree ramifiedSign` attains equal signs at
`runPairStart + 1` and `runPairStart + 2`, and `schurModThree ramifiedSign` is periodic modulo
`modulus` on integers coprime to `modulus`. -/
def IsAdmissibleSchurSpec (d : SchurCharacterSpec) : Prop :=
  0 < d.modulus ∧
    3 ∣ d.modulus ∧
    (d.ramifiedSign = 1 ∨ d.ramifiedSign = -1) ∧
    1 ≤ d.runPairStart ∧
    schurModThree d.ramifiedSign (d.runPairStart + 1) =
      schurModThree d.ramifiedSign (d.runPairStart + 2) ∧
    ∀ m : ℕ, m.Coprime d.modulus →
      schurModThree d.ramifiedSign (m + d.modulus) = schurModThree d.ramifiedSign m

/-- Every valid `SchurCharacterSpec` induces a completely multiplicative `±1`-valued integer
arithmetic function avoiding equal-sign runs of length `3`. -/
theorem IsAdmissibleSchurSpec.avoids_three {d : SchurCharacterSpec}
    (hd : IsAdmissibleSchurSpec d) :
    IsPmOneMult (schurModThree d.ramifiedSign) ∧
      ¬ HasEqualSignRun (schurModThree d.ramifiedSign) 3 := by
  refine ⟨isPmOneMult_schurModThree hd.2.2.1, ?_⟩
  rw [hasEqualSignRun_three_iff]
  exact not_exists_equal_run_three_schurModThree d.ramifiedSign

/-- Closed ground inhabitant 1 for `IsPmOneMult`: `schurPlus` is completely multiplicative and
`±1`-valued on positive integers. -/
theorem schurPlus_isPmOneMult : IsPmOneMult schurPlus :=
  isPmOneMult_schurModThree (Or.inl rfl)

/-- Closed ground inhabitant 2 for `IsPmOneMult`: `schurMinus` is completely multiplicative and
`±1`-valued on positive integers. -/
theorem schurMinus_isPmOneMult : IsPmOneMult schurMinus :=
  isPmOneMult_schurModThree (Or.inr rfl)

/-- Closed ground inhabitant 1 for `HasPlusRun`: `schurPlus` attains `+1` across `{3, 4}`. -/
theorem schurPlus_hasPlusRun_two : HasPlusRun schurPlus 2 := by
  refine ⟨2, fun j hj1 hj2 ↦ ?_⟩
  have hj : j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl
  · exact schurModThree_three 1
  · exact schurModThree_of_mod_three_eq_one 1 (by omega)

/-- Closed ground inhabitant 2 for `HasPlusRun`: `schurMinus` attains `+1` at `1`. -/
theorem schurMinus_hasPlusRun_one : HasPlusRun schurMinus 1 := by
  refine ⟨0, fun j hj1 hj2 ↦ ?_⟩
  have hj : j = 1 := by omega
  subst hj
  exact schurModThree_one (-1)

/-- Closed ground inhabitant 1 for `HasEqualSignRun`: `schurPlus` has an equal-sign pair. -/
theorem schurPlus_hasEqualSignRun_two : HasEqualSignRun schurPlus 2 :=
  schurModThree_has_equal_pair (Or.inl rfl)

/-- Closed ground inhabitant 2 for `HasEqualSignRun`: `schurMinus` has an equal-sign pair. -/
theorem schurMinus_hasEqualSignRun_two : HasEqualSignRun schurMinus 2 :=
  schurModThree_has_equal_pair (Or.inr rfl)

/-- Closed ground inhabitant 1 for `IsAdmissibleSchurSpec`: `schurPlusSpec` is valid. -/
theorem schurPlusSpec_isAdmissible : IsAdmissibleSchurSpec schurPlusSpec := by
  dsimp [IsAdmissibleSchurSpec, schurPlusSpec]
  refine ⟨by decide, ⟨1, rfl⟩, Or.inl rfl, by decide, ?_, ?_⟩
  · rw [schurModThree_three, schurModThree_of_mod_three_eq_one (1 : ℤ) (by omega)]
  · intro m hcop
    have hndvd : ¬ 3 ∣ m := fun hd3 ↦ by
      have h1 : 3 ∣ Nat.gcd m 3 := Nat.dvd_gcd hd3 (dvd_refl 3)
      rw [hcop.gcd_eq_one] at h1
      omega
    have hndvd_add : ¬ 3 ∣ m + 3 := by omega
    rw [schurModThree_eq_jacobiSym_of_not_dvd (1 : ℤ) hndvd_add,
      schurModThree_eq_jacobiSym_of_not_dvd (1 : ℤ) hndvd]
    have hmod : ((m + 3 : ℕ) : ℤ) % (3 : ℕ) = (m : ℤ) % (3 : ℕ) := by omega
    exact jacobiSym.mod_left' hmod

/-- Closed ground inhabitant 2 for `IsAdmissibleSchurSpec`: `schurMinusSpec` is valid. -/
theorem schurMinusSpec_isAdmissible : IsAdmissibleSchurSpec schurMinusSpec := by
  dsimp [IsAdmissibleSchurSpec, schurMinusSpec]
  refine ⟨by decide, ⟨2, rfl⟩, Or.inr rfl, by decide, ?_, ?_⟩
  · rw [schurModThree_two, schurModThree_three]
  · intro m hcop
    have hndvd : ¬ 3 ∣ m := fun hd3 ↦ by
      have h1 : 3 ∣ Nat.gcd m 6 := Nat.dvd_gcd hd3 ⟨2, rfl⟩
      rw [hcop.gcd_eq_one] at h1
      omega
    have hndvd_add : ¬ 3 ∣ m + 6 := by omega
    rw [schurModThree_eq_jacobiSym_of_not_dvd (-1 : ℤ) hndvd_add,
      schurModThree_eq_jacobiSym_of_not_dvd (-1 : ℤ) hndvd]
    have hmod : ((m + 6 : ℕ) : ℤ) % (3 : ℕ) = (m : ℤ) % (3 : ℕ) := by omega
    exact jacobiSym.mod_left' hmod

end GroundProfilesAndProducers

end NumberTheory.ArithmeticFunction.SchurSignRigidity
