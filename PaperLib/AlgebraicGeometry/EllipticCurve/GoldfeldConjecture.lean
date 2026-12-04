/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.NumberTheory.FundamentalDiscriminant

import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# Goldfeld's Quadratic-Twist Average Mordell–Weil Rank Conjecture

For an elliptic curve `E` over `ℚ`, Goldfeld (1979) conjectured that the average Mordell–Weil rank
of the quadratic twists `E_d` ordered by `|d| < X` equals `1 / 2` as `X → ∞`, in three standard
parameterizations:
1. **Fundamental discriminants** (`PaperLib.WeierstrassCurve.GoldfeldConjectureFor` /
   `PaperLib.WeierstrassCurve.GoldfeldConjecture`): averaging over `Int.IsFundamentalDiscr D`,
   `|D| < X`.
2. **Squarefree integers** (`PaperLib.WeierstrassCurve.GoldfeldSquarefreeConjectureFor` /
   `PaperLib.WeierstrassCurve.GoldfeldSquarefreeConjecture`): averaging over `Squarefree d`,
   `|d| < X`.
3. **All / nonzero integers** (`PaperLib.WeierstrassCurve.GoldfeldIntConjectureFor` /
   `PaperLib.WeierstrassCurve.GoldfeldIntConjecture`): averaging over `k : ℤ` (or `k ≠ 0`),
   `|k| < X`.

All three conjecture variants are defined purely as canonical `Prop` predicates (zero axioms or
megatheorems) accompanied by unconditional theorems proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): `Int.IsFundamentalDiscr` complements and infinitude, the
parameter twist `PaperLib.WeierstrassCurve.quadraticTwistBy` and
`PaperLib.WeierstrassCurve.VariableChange.quadraticTwistBy`, Mordell–Weil rank
`PaperLib.WeierstrassCurve.quadraticTwistRank` over `ℚ`, finite-box and `tsum`/`ncard` /
`ℕ`-limit / `k ≠ 0` equivalences, conditional infinitude of both rank-`0` and rank-`≥ 1` twists,
and the singular cuspidal sharpness counterexample `WeierstrassCurve.shortCurve (0 : ℚ) 0`.

## Main definitions

* `PaperLib.Int.instDecidablePredSquarefree`: decidability of `Squarefree` on `ℤ`.
* `PaperLib.WeierstrassCurve.quadraticTwistBy`,
  `PaperLib.WeierstrassCurve.VariableChange.quadraticTwistBy`: explicit parameter quadratic twist
  `E.quadraticTwistOf 0 (-d)` and its equivariant variable-change lift.
* `PaperLib.WeierstrassCurve.quadraticTwistRank`: Mordell–Weil rank of `E_d(ℚ)` for `d ≠ 0`
  (and `0` at `d = 0`).
* `PaperLib.WeierstrassCurve.GoldfeldConjectureFor`, `PaperLib.WeierstrassCurve.GoldfeldConjecture`,
  `PaperLib.WeierstrassCurve.GoldfeldSquarefreeConjectureFor`,
  `PaperLib.WeierstrassCurve.GoldfeldSquarefreeConjecture`,
  `PaperLib.WeierstrassCurve.GoldfeldIntConjectureFor`,
  `PaperLib.WeierstrassCurve.GoldfeldIntConjecture`: fundamental-discriminant, squarefree, and
  integer-box Goldfeld predicates.

## Main results

* `PaperLib.Int.isFundamentalDiscr_iff_exists`, `PaperLib.Int.isFundamentalDiscr_small_benchmarks`,
  `PaperLib.Int.infinite_setOf_isFundamentalDiscr`, `PaperLib.Int.infinite_setOf_squarefree`:
  squarefree characterization, concrete benchmarks, and infinitude results.
* `PaperLib.WeierstrassCurve.quadraticTwistRank_mul_sq`,
  `PaperLib.WeierstrassCurve.quadraticTwistRank_one`,
  `PaperLib.WeierstrassCurve.quadraticTwistRank_smul`,
  `PaperLib.WeierstrassCurve.quadraticTwistRank_quadraticTwistBy_intCast`: square-scaling,
  variable-change, and double-twist invariances of `quadraticTwistRank`.
* `PaperLib.WeierstrassCurve.goldfeldIntConjectureFor_iff_ne_zero`,
  `PaperLib.WeierstrassCurve.goldfeldConjectureFor_iff_tendsto_nat`,
  `PaperLib.WeierstrassCurve.goldfeldConjectureFor_iff_tsum_div_ncard`: discrete `ℕ`-limit,
  `tsum`/`ncard`, and nonzero-integer limit equivalences.
* `PaperLib.WeierstrassCurve.infinite_isFundamentalDiscr_quadraticTwistRank_eq_zero`,
  `PaperLib.WeierstrassCurve.infinite_isFundamentalDiscr_one_le_quadraticTwistRank`,
  `PaperLib.WeierstrassCurve.infinite_squarefree_quadraticTwistRank_eq_zero`,
  `PaperLib.WeierstrassCurve.infinite_squarefree_one_le_quadraticTwistRank`,
  `PaperLib.WeierstrassCurve.infinite_ne_zero_quadraticTwistRank_eq_zero`,
  `PaperLib.WeierstrassCurve.infinite_ne_zero_one_le_quadraticTwistRank`: conditional infinitude of
  rank-`0` and positive-rank twists.
* `PaperLib.WeierstrassCurve.not_isElliptic_shortCurve_zero_zero`,
  `PaperLib.WeierstrassCurve.not_goldfeldConjectureFor_shortCurve_zero_zero`,
  `PaperLib.WeierstrassCurve.not_goldfeldSquarefreeConjectureFor_shortCurve_zero_zero`,
  `PaperLib.WeierstrassCurve.not_goldfeldIntConjectureFor_shortCurve_zero_zero`: sharpness of
  `[E.IsElliptic]` via the cuspidal cubic `y² = x³`.

## References

* D. Goldfeld, *Conjectures on elliptic curves over quadratic fields*, in *Number Theory,
  Carbondale 1979*, Lecture Notes in Math. **751**, Springer, 1979, pp. 108–118,
  `doi:10.1007/BFb0062705`.
* J. Tate, *The arithmetic of elliptic curves*, Invent. Math. **23** (1974), 179–206,
  `doi:10.1007/BF01389745`.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Grad. Texts in Math. **106**,
  Springer, 2009, `doi:10.1007/978-0-387-09494-6`.
* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Grad. Texts in Math.
  **97**, Springer, 1993, `doi:10.1007/978-1-4612-0909-6`.

## Tags

elliptic curve, quadratic twist, Mordell-Weil rank, Goldfeld conjecture, fundamental discriminant
-/

public section

open Filter Finset WeierstrassCurve
open scoped Topology

namespace PaperLib

/-! ### Section 1: Fundamental Discriminant & Squarefree Integer Complements -/

namespace Int

/-- Squarefreeness on `ℤ` is decidable via `Int.natAbs`. -/
scoped instance instDecidablePredSquarefree : DecidablePred (Squarefree : ℤ → Prop) := fun d ↦
  decidable_of_iff (Squarefree d.natAbs) Int.squarefree_natAbs

/-- Existential squarefree characterization of fundamental discriminants: an integer `D` satisfies
`Int.IsFundamentalDiscr D` if and only if `D ≠ 0` and either `D ≡ 1 (mod 4)` is squarefree or
`D = 4 * m` for a squarefree integer `m` with `m ≡ 2` or `3 (mod 4)`. -/
theorem isFundamentalDiscr_iff_exists (D : ℤ) :
    Int.IsFundamentalDiscr D ↔
      D ≠ 0 ∧ ((D % 4 = 1 ∧ Squarefree D) ∨
        ∃ m : ℤ, D = 4 * m ∧ Squarefree m ∧ (m % 4 = 2 ∨ m % 4 = 3)) := by
  refine ⟨fun h ↦ ⟨h.ne_zero, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · rcases Int.isFundamentalDiscr_iff_squarefree.mp h with h1 | ⟨h4, hsf, hmod⟩
    · exact Or.inl h1
    · exact Or.inr ⟨D / 4, by omega, hsf, hmod⟩
  · rcases h with h1 | ⟨m, rfl, hsf, hm⟩
    · exact Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl h1)
    · exact Int.isFundamentalDiscr_four_mul.mpr ⟨hsf, hm⟩

/-- `1` is a fundamental discriminant (the discriminant of `ℚ`). -/
@[scoped simp]
theorem isFundamentalDiscr_one : Int.IsFundamentalDiscr 1 :=
  Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨rfl, squarefree_one⟩)

/-- `0` is not a fundamental discriminant. -/
@[scoped simp]
theorem not_isFundamentalDiscr_zero : ¬ Int.IsFundamentalDiscr 0 :=
  fun h ↦ h.ne_zero rfl

/-- Concrete positive (`1, -3, -4, 5, 8, -8`) and negative (`0, -1, 2, 4`) benchmarks for
`Int.IsFundamentalDiscr`. -/
theorem isFundamentalDiscr_small_benchmarks :
    Int.IsFundamentalDiscr 1 ∧ Int.IsFundamentalDiscr (-3) ∧ Int.IsFundamentalDiscr (-4) ∧
      Int.IsFundamentalDiscr 5 ∧ Int.IsFundamentalDiscr 8 ∧ Int.IsFundamentalDiscr (-8) ∧
      ¬ Int.IsFundamentalDiscr 0 ∧ ¬ Int.IsFundamentalDiscr (-1) ∧
      ¬ Int.IsFundamentalDiscr 2 ∧ ¬ Int.IsFundamentalDiscr 4 := by
  have h5p : Nat.Prime 5 := by decide
  refine ⟨isFundamentalDiscr_one,
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inl ⟨rfl, Int.squarefree_natAbs.mp Nat.prime_three.squarefree⟩),
    by rw [show (-4 : ℤ) = 4 * (-1) by norm_num]
       exact Int.isFundamentalDiscr_four_mul.mpr
         ⟨Int.squarefree_natAbs.mp (by simp), by omega⟩,
    Int.isFundamentalDiscr_iff_squarefree.mpr
      (Or.inl ⟨rfl, Int.squarefree_natAbs.mp h5p.squarefree⟩),
    by rw [show (8 : ℤ) = 4 * 2 by norm_num]
       exact Int.isFundamentalDiscr_four_mul.mpr
         ⟨Int.squarefree_natAbs.mp Nat.prime_two.squarefree, by omega⟩,
    by rw [show (-8 : ℤ) = 4 * (-2) by norm_num]
       exact Int.isFundamentalDiscr_four_mul.mpr
         ⟨Int.squarefree_natAbs.mp (by simpa using Nat.prime_two.squarefree), by omega⟩,
    not_isFundamentalDiscr_zero,
    fun h ↦ by rcases h.emod_four_eq_zero_or_one with h4 | h4 <;> omega,
    fun h ↦ by rcases h.emod_four_eq_zero_or_one with h4 | h4 <;> omega,
    by rw [show (4 : ℤ) = 4 * 1 from rfl, Int.isFundamentalDiscr_four_mul]; omega⟩

private def signedOddPrime (p : ℕ) : ℤ :=
  if p % 4 = 1 then (p : ℤ) else -(p : ℤ)

private lemma natAbs_signedOddPrime (p : ℕ) : (signedOddPrime p).natAbs = p := by
  rw [signedOddPrime]
  split_ifs <;> simp

private lemma signedOddPrime_injective : Function.Injective signedOddPrime := fun p q hpq ↦ by
  simpa [natAbs_signedOddPrime] using congrArg Int.natAbs hpq

private lemma isFundamentalDiscr_signedOddPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Int.IsFundamentalDiscr (signedOddPrime p) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rw [Int.isFundamentalDiscr_iff_squarefree]
  left
  refine ⟨?_, Int.squarefree_natAbs.mp (by simpa [natAbs_signedOddPrime] using hp.squarefree)⟩
  rw [signedOddPrime]
  split_ifs with h4 <;> omega

/-- There are infinitely many fundamental discriminants in `ℤ`. -/
theorem infinite_setOf_isFundamentalDiscr : {D : ℤ | Int.IsFundamentalDiscr D}.Infinite := by
  have hodd_inf : ({p : ℕ | p.Prime} \ {2}).Infinite :=
    Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
  refine (hodd_inf.image signedOddPrime_injective.injOn).mono ?_
  rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
  exact isFundamentalDiscr_signedOddPrime hp (by simpa using hp2)

/-- There are infinitely many squarefree integers in `ℤ`. -/
theorem infinite_setOf_squarefree : {d : ℤ | Squarefree d}.Infinite := by
  refine (Nat.infinite_setOfPred_prime.image (Nat.cast_injective (R := ℤ)).injOn).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact Int.squarefree_natCast.mpr hp.squarefree

end Int

/-! ### Section 2: Parameter Twist `quadraticTwistBy` and `VariableChange` Compatibility -/

open scoped PaperLib.Int

namespace WeierstrassCurve

section CommRing

variable {A : Type*} [CommRing A] (E : WeierstrassCurve A) (d : A)

/-- The parameter quadratic twist `E.quadraticTwistOf 0 (-d)` of a Weierstrass curve `E` over a
commutative ring `A` by `d : A` (corresponding to `X² - d` with discriminant `4 * d`). On a short
Weierstrass curve `y² = x³ + a₄ x + a₆`, this produces `y² = x³ + 16 d² a₄ x + 64 d³ a₆`. -/
@[expose] def quadraticTwistBy : WeierstrassCurve A :=
  E.quadraticTwistOf 0 (-d)

/-- Defining formula for `PaperLib.WeierstrassCurve.quadraticTwistBy`. -/
theorem quadraticTwistBy_def : quadraticTwistBy E d = E.quadraticTwistOf 0 (-d) := by rfl

@[simp] theorem a₁_quadraticTwistBy : (quadraticTwistBy E d).a₁ = 0 := by
  simp [quadraticTwistBy]

@[simp] theorem a₂_quadraticTwistBy :
    (quadraticTwistBy E d).a₂ = 4 * d * E.a₂ + d * E.a₁ ^ 2 := by
  simp only [quadraticTwistBy, a₂_quadraticTwistOf]; ring

@[simp] theorem a₃_quadraticTwistBy : (quadraticTwistBy E d).a₃ = 0 := by
  simp [quadraticTwistBy]

@[simp] theorem a₄_quadraticTwistBy :
    (quadraticTwistBy E d).a₄ = 16 * d ^ 2 * E.a₄ + 8 * d ^ 2 * E.a₁ * E.a₃ := by
  simp only [quadraticTwistBy, a₄_quadraticTwistOf]; ring

@[simp] theorem a₆_quadraticTwistBy :
    (quadraticTwistBy E d).a₆ = 64 * d ^ 3 * E.a₆ + 16 * d ^ 3 * E.a₃ ^ 2 := by
  simp only [quadraticTwistBy, a₆_quadraticTwistOf]; ring

@[simp] theorem b₂_quadraticTwistBy : (quadraticTwistBy E d).b₂ = 4 * d * E.b₂ := by
  simp [quadraticTwistBy]

@[simp] theorem b₄_quadraticTwistBy : (quadraticTwistBy E d).b₄ = (4 * d) ^ 2 * E.b₄ := by
  simp [quadraticTwistBy]

@[simp] theorem b₆_quadraticTwistBy : (quadraticTwistBy E d).b₆ = (4 * d) ^ 3 * E.b₆ := by
  simp [quadraticTwistBy]

@[simp] theorem b₈_quadraticTwistBy : (quadraticTwistBy E d).b₈ = (4 * d) ^ 4 * E.b₈ := by
  simp [quadraticTwistBy]

@[simp] theorem c₄_quadraticTwistBy : (quadraticTwistBy E d).c₄ = (4 * d) ^ 2 * E.c₄ := by
  simp [quadraticTwistBy]

@[simp] theorem c₆_quadraticTwistBy : (quadraticTwistBy E d).c₆ = (4 * d) ^ 3 * E.c₆ := by
  simp [quadraticTwistBy]

@[simp] theorem Δ_quadraticTwistBy : (quadraticTwistBy E d).Δ = (4 * d) ^ 6 * E.Δ := by
  simp [quadraticTwistBy]

@[simp] theorem map_quadraticTwistBy {B : Type*} [CommRing B] (f : A →+* B) :
    (quadraticTwistBy E d).map f = quadraticTwistBy (E.map f) (f d) := by
  simp [quadraticTwistBy]

@[simp] theorem baseChange_quadraticTwistBy {B : Type*} [CommRing B] [Algebra A B] :
    (quadraticTwistBy E d).baseChange B =
      quadraticTwistBy (E.baseChange B) (algebraMap A B d) := by
  simp [quadraticTwistBy]

/-- `quadraticTwistBy E d` is elliptic over `A` iff `4 * d` is a unit and `E` is elliptic. -/
@[grind =] theorem isElliptic_quadraticTwistBy_iff :
    (quadraticTwistBy E d).IsElliptic ↔ IsUnit (4 * d) ∧ E.IsElliptic := by
  rw [quadraticTwistBy, E.isElliptic_quadraticTwistOf_iff]; simp

/-- Twisting by `d` preserves the `j`-invariant whenever the twisted model is elliptic. -/
theorem j_quadraticTwistBy [E.IsElliptic] (h : (quadraticTwistBy E d).IsElliptic) :
    (quadraticTwistBy E d).j = E.j := E.j_quadraticTwistOf 0 (-d) h

/-- On a short Weierstrass curve `shortCurve a₄ a₆`, `quadraticTwistBy d` scales `a₄` by `16 * d²`
and `a₆` by `64 * d³`. -/
@[simp] theorem quadraticTwistBy_shortCurve (a₄ a₆ d : A) :
    quadraticTwistBy (shortCurve a₄ a₆) d = shortCurve (16 * d ^ 2 * a₄) (64 * d ^ 3 * a₆) := by
  ext <;> simp

/-- The cuspidal curve `shortCurve 0 0` (`y² = x³`) is fixed by `quadraticTwistBy · d` for every
`d : A`. -/
theorem quadraticTwistBy_shortCurve_zero_zero (d : A) :
    quadraticTwistBy (shortCurve (0 : A) 0) d = shortCurve 0 0 := by simp

/-- **Square-scaling identity**: scaling `d` by the square of a unit `u : Aˣ` changes
`quadraticTwistBy E d` by `E.quadraticTwistOfVariableChange 0 (-d) u 0`. -/
@[simp] theorem quadraticTwistOfVariableChange_smul_quadraticTwistBy_mul_sq (u : Aˣ) :
    E.quadraticTwistOfVariableChange 0 (-d) u 0 • quadraticTwistBy E ((u : A) ^ 2 * d) =
      quadraticTwistBy E d := by
  have h := E.quadraticTwistOfVariableChange_smul 0 (-d) u 0
  rw [quadraticTwistBy, quadraticTwistBy]; convert h using 3 <;> ring

/-- **Trivial-twist identity (`d = 1`)**: when `u₂ : Aˣ` has underlying value `2`, the explicit
change of variables `E.quadraticTwistOfVariableChange 1 0 u₂ (-1)` carries `quadraticTwistBy E 1`
onto `E`. -/
theorem quadraticTwistOfVariableChange_smul_quadraticTwistBy_one (u₂ : Aˣ) (hu₂ : (u₂ : A) = 2) :
    E.quadraticTwistOfVariableChange 1 0 u₂ (-1) • quadraticTwistBy E 1 = E := by
  have h := E.quadraticTwistOfVariableChange_smul 1 0 u₂ (-1)
  rw [quadraticTwistOf_one_zero] at h; rw [quadraticTwistBy]
  convert h using 3 <;> · rw [hu₂]; ring

/-- **Double-twist polynomial identity**: twisting `E` first by `d₁` and then by `d₂` equals
twisting `E` once by `4 * (d₁ * d₂)` over every commutative ring `A`. -/
@[simp] theorem quadraticTwistBy_quadraticTwistBy (d₁ d₂ : A) :
    quadraticTwistBy (quadraticTwistBy E d₁) d₂ = quadraticTwistBy E (4 * (d₁ * d₂)) := by
  ext <;> simp only [a₁_quadraticTwistBy, a₂_quadraticTwistBy, a₃_quadraticTwistBy,
    a₄_quadraticTwistBy, a₆_quadraticTwistBy] <;> ring

/-- **Double-twist isomorphism (`2 ∈ Aˣ`)**: when `u₂ : Aˣ` satisfies `(u₂ : A) = 2`,
`E.quadraticTwistOfVariableChange 0 (-(d₁ * d₂)) u₂ 0` carries
`quadraticTwistBy (quadraticTwistBy E d₁) d₂` onto `quadraticTwistBy E (d₁ * d₂)`. -/
theorem quadraticTwistOfVariableChange_smul_quadraticTwistBy_quadraticTwistBy (d₁ d₂ : A)
    (u₂ : Aˣ) (hu₂ : (u₂ : A) = 2) :
    E.quadraticTwistOfVariableChange 0 (-(d₁ * d₂)) u₂ 0 •
        quadraticTwistBy (quadraticTwistBy E d₁) d₂ = quadraticTwistBy E (d₁ * d₂) := by
  rw [quadraticTwistBy_quadraticTwistBy,
    show (4 : A) * (d₁ * d₂) = (u₂ : A) ^ 2 * (d₁ * d₂) by rw [hu₂]; ring]
  exact quadraticTwistOfVariableChange_smul_quadraticTwistBy_mul_sq E (d₁ * d₂) u₂

/-- Induced change of variables on `quadraticTwistBy E d` associated with `C : VariableChange A`.
-/
@[expose] def VariableChange.quadraticTwistBy (C : VariableChange A) (d : A) : VariableChange A :=
  ⟨C.u, 4 * d * C.r, 0, 0⟩

/-- Defining formula for `PaperLib.WeierstrassCurve.VariableChange.quadraticTwistBy`. -/
theorem VariableChange.quadraticTwistBy_def (C : VariableChange A) (d : A) :
    VariableChange.quadraticTwistBy C d = ⟨C.u, 4 * d * C.r, 0, 0⟩ := by rfl

@[simp] theorem VariableChange.quadraticTwistBy_u (C : VariableChange A) (d : A) :
    (VariableChange.quadraticTwistBy C d).u = C.u := by rfl

@[simp] theorem VariableChange.quadraticTwistBy_r (C : VariableChange A) (d : A) :
    (VariableChange.quadraticTwistBy C d).r = 4 * d * C.r := by rfl

@[simp] theorem VariableChange.quadraticTwistBy_s (C : VariableChange A) (d : A) :
    (VariableChange.quadraticTwistBy C d).s = 0 := by rfl

@[simp] theorem VariableChange.quadraticTwistBy_t (C : VariableChange A) (d : A) :
    (VariableChange.quadraticTwistBy C d).t = 0 := by rfl

/-- **Equivariance of `quadraticTwistBy` under arbitrary Weierstrass changes of variables**:
`VariableChange.quadraticTwistBy C d • quadraticTwistBy E d = quadraticTwistBy (C • E) d` over any
commutative ring `A`. -/
@[simp] theorem VariableChange.quadraticTwistBy_smul (C : VariableChange A)
    (E : WeierstrassCurve A) (d : A) :
    VariableChange.quadraticTwistBy C d • WeierstrassCurve.quadraticTwistBy E d =
      WeierstrassCurve.quadraticTwistBy (C • E) d := by
  ext <;> simp only [VariableChange.quadraticTwistBy, variableChange_def, a₁_quadraticTwistBy,
    a₂_quadraticTwistBy, a₃_quadraticTwistBy, a₄_quadraticTwistBy, a₆_quadraticTwistBy] <;> ring

end CommRing

section Field

variable {K : Type*} [Field K] (E : WeierstrassCurve K)

/-- Over a field `K`, `quadraticTwistBy E d` is elliptic whenever `E` is elliptic and `4 * d ≠ 0`.
-/
theorem isElliptic_quadraticTwistBy [E.IsElliptic] {d : K} (hd : 4 * d ≠ 0) :
    (quadraticTwistBy E d).IsElliptic :=
  (isElliptic_quadraticTwistBy_iff E d).mpr ⟨isUnit_iff_ne_zero.mpr hd, ‹E.IsElliptic›⟩

/-- Over any field `K` with decidable equality, an admissible change of variables preserves the
`ℤ`-rank of the group of nonsingular `K`-rational points. -/
theorem finrank_point_smul [DecidableEq K] (C : VariableChange K) :
    Module.finrank ℤ (C • E).toAffine.Point = Module.finrank ℤ E.toAffine.Point :=
  (Affine.Point.addEquivVariableChange E C).toIntLinearEquiv.finrank_eq

end Field

/-! ### Section 3: Quadratic-Twist Mordell–Weil Rank over `ℚ` -/

section RatRank

/-- The Mordell–Weil rank of the `d`-th quadratic twist of a Weierstrass curve `E` over `ℚ` for an
integer `d : ℤ`: equal to `0` at the degenerate parameter `d = 0`, and to
`Module.finrank ℤ (quadraticTwistBy E (d : ℚ)).toAffine.Point` for `d ≠ 0`. -/
@[expose] noncomputable def quadraticTwistRank (E : WeierstrassCurve ℚ) (d : ℤ) : ℕ :=
  if d = 0 then 0 else Module.finrank ℤ (quadraticTwistBy E (d : ℚ)).toAffine.Point

/-- Defining formula for `PaperLib.WeierstrassCurve.quadraticTwistRank`. -/
theorem quadraticTwistRank_def (E : WeierstrassCurve ℚ) (d : ℤ) :
    quadraticTwistRank E d =
      if d = 0 then 0 else Module.finrank ℤ (quadraticTwistBy E (d : ℚ)).toAffine.Point := by rfl

@[simp, grind =]
theorem quadraticTwistRank_zero (E : WeierstrassCurve ℚ) : quadraticTwistRank E 0 = 0 := by
  simp [quadraticTwistRank]

/-- For `d ≠ 0`, `quadraticTwistRank E d` is the `ℤ`-module `finrank` of the rational point group
of `quadraticTwistBy E (d : ℚ)`. -/
theorem quadraticTwistRank_of_ne_zero (E : WeierstrassCurve ℚ) {d : ℤ} (hd : d ≠ 0) :
    quadraticTwistRank E d = Module.finrank ℤ (quadraticTwistBy E (d : ℚ)).toAffine.Point := by
  simp [quadraticTwistRank, hd]

/-- For an elliptic curve `E` over `ℚ` and a nonzero integer `d`, `quadraticTwistBy E (d : ℚ)` is
elliptic over `ℚ`. -/
theorem isElliptic_quadraticTwistBy_intCast (E : WeierstrassCurve ℚ) [E.IsElliptic] {d : ℤ}
    (hd : d ≠ 0) : (quadraticTwistBy E (d : ℚ)).IsElliptic :=
  isElliptic_quadraticTwistBy E (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hd))

/-- **Mordell–Weil finite generation of quadratic twists**: for an elliptic curve `E` over `ℚ` and
every nonzero integer `d ≠ 0`, the Mordell–Weil group `(quadraticTwistBy E (d : ℚ))(ℚ)` is
finitely generated. -/
theorem fg_point_quadraticTwistBy_intCast (E : WeierstrassCurve ℚ) [E.IsElliptic] {d : ℤ}
    (hd : d ≠ 0) : AddGroup.FG (quadraticTwistBy E (d : ℚ)).toAffine.Point := by
  have := isElliptic_quadraticTwistBy_intCast E hd
  exact Affine.fg_point_of_numberField

/-- **Square-scaling invariance of `quadraticTwistRank`**: for every nonzero integer `m ≠ 0` and
every `d : ℤ`, `quadraticTwistRank E (m ^ 2 * d) = quadraticTwistRank E d`. -/
theorem quadraticTwistRank_mul_sq (E : WeierstrassCurve ℚ) (d : ℤ) {m : ℤ} (hm : m ≠ 0) :
    quadraticTwistRank E (m ^ 2 * d) = quadraticTwistRank E d := by
  by_cases hd : d = 0
  · simp [hd]
  · have hmd : m ^ 2 * d ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm) hd
    rw [quadraticTwistRank_of_ne_zero E hmd, quadraticTwistRank_of_ne_zero E hd]
    let u : ℚˣ := Units.mk0 (m : ℚ) (Int.cast_ne_zero.mpr hm)
    have hcast : ((m ^ 2 * d : ℤ) : ℚ) = (u : ℚ) ^ 2 * (d : ℚ) := by simp [u]
    rw [hcast, ← quadraticTwistOfVariableChange_smul_quadraticTwistBy_mul_sq E (d : ℚ) u,
      finrank_point_smul]

/-- At `d = 1`, `quadraticTwistRank E 1` recovers the Mordell–Weil rank of `E` itself. -/
@[simp]
theorem quadraticTwistRank_one (E : WeierstrassCurve ℚ) :
    quadraticTwistRank E 1 = Module.finrank ℤ E.toAffine.Point := by
  rw [quadraticTwistRank_of_ne_zero E one_ne_zero]
  let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hu₂ := quadraticTwistOfVariableChange_smul_quadraticTwistBy_one E u₂ rfl
  simpa [Int.cast_one] using
    (finrank_point_smul (quadraticTwistBy E (1 : ℚ))
      (E.quadraticTwistOfVariableChange 1 0 u₂ (-1))).symm.trans
      (congrArg (fun W : WeierstrassCurve ℚ ↦ Module.finrank ℤ W.toAffine.Point) hu₂)

/-- For every nonzero integer `m ≠ 0`, `quadraticTwistRank E (m ^ 2)` equals the Mordell–Weil rank
of `E`. -/
theorem quadraticTwistRank_sq (E : WeierstrassCurve ℚ) {m : ℤ} (hm : m ≠ 0) :
    quadraticTwistRank E (m ^ 2) = Module.finrank ℤ E.toAffine.Point := by
  simpa using quadraticTwistRank_mul_sq E 1 hm

/-- **`VariableChange ℚ` invariance of `quadraticTwistRank`**: isomorphic Weierstrass models over
`ℚ` have identical quadratic-twist ranks at every `d : ℤ`. -/
@[simp]
theorem quadraticTwistRank_smul (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) (d : ℤ) :
    quadraticTwistRank (C • E) d = quadraticTwistRank E d := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [quadraticTwistRank_of_ne_zero (C • E) hd, quadraticTwistRank_of_ne_zero E hd,
      ← VariableChange.quadraticTwistBy_smul C E (d : ℚ), finrank_point_smul]

/-- **Double-twist identity for `quadraticTwistRank`**: for `d₁ ≠ 0` and any `d₂ : ℤ`,
`quadraticTwistRank (quadraticTwistBy E (d₁ : ℚ)) d₂ = quadraticTwistRank E (d₁ * d₂)`. -/
@[simp]
theorem quadraticTwistRank_quadraticTwistBy_intCast (E : WeierstrassCurve ℚ) {d₁ : ℤ}
    (hd₁ : d₁ ≠ 0) (d₂ : ℤ) :
    quadraticTwistRank (quadraticTwistBy E (d₁ : ℚ)) d₂ = quadraticTwistRank E (d₁ * d₂) := by
  by_cases hd₂ : d₂ = 0
  · simp [hd₂]
  · have hd₁₂ : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁ hd₂
    rw [quadraticTwistRank_of_ne_zero (quadraticTwistBy E (d₁ : ℚ)) hd₂,
      quadraticTwistRank_of_ne_zero E hd₁₂]
    let u₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    have hsmul := quadraticTwistOfVariableChange_smul_quadraticTwistBy_quadraticTwistBy E
      (d₁ : ℚ) (d₂ : ℚ) u₂ rfl
    have hcast : ((d₁ * d₂ : ℤ) : ℚ) = (d₁ : ℚ) * (d₂ : ℚ) := Int.cast_mul d₁ d₂
    rw [hcast, ← hsmul, finrank_point_smul]

/-- Specialization of `quadraticTwistRank_quadraticTwistBy_intCast` at `d₁ = -1`: twisting `E` by
`-1` reflects `quadraticTwistRank` via `d ↦ -d`. -/
@[simp]
theorem quadraticTwistRank_quadraticTwistBy_neg_one (E : WeierstrassCurve ℚ) (d : ℤ) :
    quadraticTwistRank (quadraticTwistBy E (-1 : ℚ)) d = quadraticTwistRank E (-d) := by
  simpa using quadraticTwistRank_quadraticTwistBy_intCast E (d₁ := -1) (by decide) d

end RatRank

/-! ### Section 4: Finite-Box Bridges, Nonvanishing Denominators & Goldfeld's Conjecture -/

section Statement

/-- Exact finite-interval characterization of bounded real absolute value on `ℤ`: for all `X : ℝ`
and `k : ℤ`, `|(k : ℝ)| < X` holds if and only if `k ∈ Finset.Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)`. -/
theorem abs_intCast_lt_iff_mem_Ioo_ceil (X : ℝ) (k : ℤ) :
    |(k : ℝ)| < X ↔ k ∈ Finset.Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ) := by
  have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs, ← Nat.lt_ceil, Finset.mem_Ioo]
  omega

/-- For `1 < X`, `1` belongs to `Finset.Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)`. -/
theorem one_mem_Ioo_ceil_of_one_lt {X : ℝ} (hX : 1 < X) :
    (1 : ℤ) ∈ Finset.Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ) := by
  rw [← abs_intCast_lt_iff_mem_Ioo_ceil]
  simpa using hX

/-- Nonvanishing of the fundamental-discriminant counting denominator on `(1, ∞)`: for every
`1 < X`, `{D : ℤ | |D| < X ∧ Int.IsFundamentalDiscr D}` has strictly positive cardinality. -/
theorem card_filter_isFundamentalDiscr_pos {X : ℝ} (hX : 1 < X) :
    0 < ((Finset.Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Int.IsFundamentalDiscr).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨one_mem_Ioo_ceil_of_one_lt hX,
    Int.isFundamentalDiscr_one⟩⟩

/-- Nonvanishing of the squarefree counting denominator on `(1, ∞)`: for every `1 < X`,
`{d : ℤ | |d| < X ∧ Squarefree d}` has strictly positive cardinality. -/
theorem card_filter_squarefree_pos {X : ℝ} (hX : 1 < X) :
    0 < ((Finset.Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Squarefree).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨one_mem_Ioo_ceil_of_one_lt hX, squarefree_one⟩⟩

/-- Nonvanishing of the nonzero-integer counting denominator on `(1, ∞)`: for every `1 < X`,
`{k : ℤ | |k| < X ∧ k ≠ 0}` has strictly positive cardinality. -/
theorem card_filter_ne_zero_pos {X : ℝ} (hX : 1 < X) :
    0 < ((Finset.Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter (· ≠ 0)).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨one_mem_Ioo_ceil_of_one_lt hX, one_ne_zero⟩⟩

/-- Nonvanishing of the full integer-box counting denominator on `(0, ∞)`: for every `0 < X`,
`{k : ℤ | |k| < X}` has strictly positive cardinality. -/
theorem card_Ioo_ceil_pos {X : ℝ} (hX : 0 < X) :
    0 < (Finset.Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).card := by
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  rw [← abs_intCast_lt_iff_mem_Ioo_ceil]
  simpa using hX

/-- **Goldfeld's conjecture (fundamental-discriminant form)** for `E` over `ℚ` (Goldfeld 1979): as
`X → ∞`, the average Mordell–Weil rank of `E_D` over fundamental discriminants `|D| < X` tends to
`1 / 2`. -/
@[expose] def GoldfeldConjectureFor (E : WeierstrassCurve ℚ) : Prop :=
  Tendsto (fun X : ℝ ↦
    (∑ D ∈ (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Int.IsFundamentalDiscr,
        (quadraticTwistRank E D : ℝ)) /
      (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Int.IsFundamentalDiscr).card : ℝ))
    atTop (𝓝 (1 / 2 : ℝ))

/-- Defining equality for `PaperLib.WeierstrassCurve.GoldfeldConjectureFor`. -/
theorem goldfeldConjectureFor_def (E : WeierstrassCurve ℚ) :
    GoldfeldConjectureFor E = Tendsto (fun X : ℝ ↦
      (∑ D ∈ (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Int.IsFundamentalDiscr,
          (quadraticTwistRank E D : ℝ)) /
        (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Int.IsFundamentalDiscr).card : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by rfl

/-- Filter-limit characterization of `PaperLib.WeierstrassCurve.GoldfeldConjectureFor`. -/
@[grind =] theorem goldfeldConjectureFor_iff (E : WeierstrassCurve ℚ) :
    GoldfeldConjectureFor E ↔ Tendsto (fun X : ℝ ↦
      (∑ D ∈ (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Int.IsFundamentalDiscr,
          (quadraticTwistRank E D : ℝ)) /
        (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Int.IsFundamentalDiscr).card : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by rfl

/-- **Goldfeld's conjecture over `ℚ` (fundamental-discriminant form)**. -/
@[expose] def GoldfeldConjecture : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldConjectureFor E

/-- Defining equality for `PaperLib.WeierstrassCurve.GoldfeldConjecture`. -/
theorem goldfeldConjecture_def :
    GoldfeldConjecture = ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldConjectureFor E := by
  rfl

/-- Characterization of `PaperLib.WeierstrassCurve.GoldfeldConjecture`. -/
theorem goldfeldConjecture_iff :
    GoldfeldConjecture ↔ ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldConjectureFor E := by
  rfl

/-- **Goldfeld's conjecture (squarefree-integer form)** for `E` over `ℚ`: as `X → ∞`, the average
Mordell–Weil rank of `E_d` over squarefree integers `|d| < X` tends to `1 / 2`. -/
@[expose] def GoldfeldSquarefreeConjectureFor (E : WeierstrassCurve ℚ) : Prop :=
  Tendsto (fun X : ℝ ↦
    (∑ d ∈ (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Squarefree, (quadraticTwistRank E d : ℝ)) /
      (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Squarefree).card : ℝ)) atTop (𝓝 (1 / 2 : ℝ))

/-- Defining equality for `PaperLib.WeierstrassCurve.GoldfeldSquarefreeConjectureFor`. -/
theorem goldfeldSquarefreeConjectureFor_def (E : WeierstrassCurve ℚ) :
    GoldfeldSquarefreeConjectureFor E = Tendsto (fun X : ℝ ↦
      (∑ d ∈ (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Squarefree, (quadraticTwistRank E d : ℝ)) /
        (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Squarefree).card : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  rfl

/-- Filter-limit characterization of `PaperLib.WeierstrassCurve.GoldfeldSquarefreeConjectureFor`.
-/
@[grind =] theorem goldfeldSquarefreeConjectureFor_iff (E : WeierstrassCurve ℚ) :
    GoldfeldSquarefreeConjectureFor E ↔ Tendsto (fun X : ℝ ↦
      (∑ d ∈ (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Squarefree, (quadraticTwistRank E d : ℝ)) /
        (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter Squarefree).card : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  rfl

/-- **Goldfeld's conjecture over `ℚ` (squarefree-integer form)**. -/
@[expose] def GoldfeldSquarefreeConjecture : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldSquarefreeConjectureFor E

/-- Defining equality for `PaperLib.WeierstrassCurve.GoldfeldSquarefreeConjecture`. -/
theorem goldfeldSquarefreeConjecture_def : GoldfeldSquarefreeConjecture =
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldSquarefreeConjectureFor E := by rfl

/-- Characterization of `PaperLib.WeierstrassCurve.GoldfeldSquarefreeConjecture`. -/
theorem goldfeldSquarefreeConjecture_iff : GoldfeldSquarefreeConjecture ↔
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldSquarefreeConjectureFor E := by rfl

/-- **Goldfeld's conjecture (integer-box form)** for `E` over `ℚ`: as `X → ∞`,
`(∑_{|k| < X} rk(E_k)) / #{k : |k| < X}` tends to `1 / 2`. -/
@[expose] def GoldfeldIntConjectureFor (E : WeierstrassCurve ℚ) : Prop :=
  Tendsto (fun X : ℝ ↦ (∑ k ∈ Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ), (quadraticTwistRank E k : ℝ)) /
    ((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).card : ℝ)) atTop (𝓝 (1 / 2 : ℝ))

/-- Defining equality for `PaperLib.WeierstrassCurve.GoldfeldIntConjectureFor`. -/
theorem goldfeldIntConjectureFor_def (E : WeierstrassCurve ℚ) : GoldfeldIntConjectureFor E =
    Tendsto (fun X : ℝ ↦ (∑ k ∈ Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ), (quadraticTwistRank E k : ℝ)) /
      ((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).card : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by rfl

/-- Filter-limit characterization of `PaperLib.WeierstrassCurve.GoldfeldIntConjectureFor`. -/
@[grind =] theorem goldfeldIntConjectureFor_iff (E : WeierstrassCurve ℚ) :
    GoldfeldIntConjectureFor E ↔
      Tendsto (fun X : ℝ ↦ (∑ k ∈ Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ), (quadraticTwistRank E k : ℝ)) /
        ((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).card : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by rfl

/-- **Goldfeld's conjecture over `ℚ` (integer-box form)**. -/
@[expose] def GoldfeldIntConjecture : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldIntConjectureFor E

/-- Defining equality for `PaperLib.WeierstrassCurve.GoldfeldIntConjecture`. -/
theorem goldfeldIntConjecture_def : GoldfeldIntConjecture =
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldIntConjectureFor E := by rfl

/-- Characterization of `PaperLib.WeierstrassCurve.GoldfeldIntConjecture`. -/
theorem goldfeldIntConjecture_iff : GoldfeldIntConjecture ↔
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], GoldfeldIntConjectureFor E := by rfl

private lemma finset_sum_div_card_eq_tsum_div_ncard (s : Finset ℤ) {S : Set ℤ}
    (hs : (s : Set ℤ) = S) (f : ℤ → ℝ) :
    (∑ k ∈ s, f k) / (s.card : ℝ) = (∑' k : S, f k.1) / (S.ncard : ℝ) := by
  let e : ↥s ≃ S := Equiv.subtypeEquivRight fun k ↦ by simp [← hs]
  have htsum : (∑' k : S, f k.1) = ∑ k ∈ s, f k := by
    rw [← e.tsum_eq (fun k ↦ f k.1)]; exact s.tsum_subtype f
  rw [htsum, ← hs, Set.ncard_coe_finset]

private lemma filter_mem_Ioo_ceil_coe (P : ℤ → Prop) [DecidablePred P] (X : ℝ) :
    (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter P : Finset ℤ) : Set ℤ) =
      {k : ℤ | |(k : ℝ)| < X ∧ P k} := by
  ext k; simp [abs_intCast_lt_iff_mem_Ioo_ceil]

private lemma sum_filter_Ioo_ceil_div_card_eq_tsum_div_ncard (P : ℤ → Prop) [DecidablePred P]
    (f : ℤ → ℝ) (X : ℝ) :
    (∑ k ∈ (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter P, f k) /
        (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter P).card : ℝ) =
      (∑' k : {k : ℤ | |(k : ℝ)| < X ∧ P k}, f k.1) /
        ({k : ℤ | |(k : ℝ)| < X ∧ P k}.ncard : ℝ) :=
  finset_sum_div_card_eq_tsum_div_ncard _ (filter_mem_Ioo_ceil_coe P X) f

/-- Set-comprehension (`tsum` / `Set.ncard`) reformulation of `GoldfeldConjectureFor` over
`{D : ℤ | |(D : ℝ)| < X ∧ Int.IsFundamentalDiscr D}`. -/
theorem goldfeldConjectureFor_iff_tsum_div_ncard (E : WeierstrassCurve ℚ) :
    GoldfeldConjectureFor E ↔ Tendsto (fun X : ℝ ↦
      (∑' D : {D : ℤ | |(D : ℝ)| < X ∧ Int.IsFundamentalDiscr D},
          (quadraticTwistRank E D.1 : ℝ)) /
        ({D : ℤ | |(D : ℝ)| < X ∧ Int.IsFundamentalDiscr D}.ncard : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  simp_rw [goldfeldConjectureFor_iff,
    sum_filter_Ioo_ceil_div_card_eq_tsum_div_ncard Int.IsFundamentalDiscr
      (fun D ↦ (quadraticTwistRank E D : ℝ))]

/-- Set-comprehension (`tsum` / `Set.ncard`) reformulation of `GoldfeldSquarefreeConjectureFor`
over `{d : ℤ | |(d : ℝ)| < X ∧ Squarefree d}`. -/
theorem goldfeldSquarefreeConjectureFor_iff_tsum_div_ncard (E : WeierstrassCurve ℚ) :
    GoldfeldSquarefreeConjectureFor E ↔ Tendsto (fun X : ℝ ↦
      (∑' d : {d : ℤ | |(d : ℝ)| < X ∧ Squarefree d}, (quadraticTwistRank E d.1 : ℝ)) /
        ({d : ℤ | |(d : ℝ)| < X ∧ Squarefree d}.ncard : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  simp_rw [goldfeldSquarefreeConjectureFor_iff,
    sum_filter_Ioo_ceil_div_card_eq_tsum_div_ncard Squarefree
      (fun d ↦ (quadraticTwistRank E d : ℝ))]

/-- Set-comprehension (`tsum` / `Set.ncard`) reformulation of `GoldfeldIntConjectureFor` over
`{k : ℤ | |(k : ℝ)| < X}`. -/
theorem goldfeldIntConjectureFor_iff_tsum_div_ncard (E : WeierstrassCurve ℚ) :
    GoldfeldIntConjectureFor E ↔ Tendsto (fun X : ℝ ↦
      (∑' k : {k : ℤ | |(k : ℝ)| < X}, (quadraticTwistRank E k.1 : ℝ)) /
        ({k : ℤ | |(k : ℝ)| < X}.ncard : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  simp_rw [goldfeldIntConjectureFor_iff]
  refine tendsto_congr fun X ↦ finset_sum_div_card_eq_tsum_div_ncard
    (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)) ?_ (fun k ↦ (quadraticTwistRank E k : ℝ))
  ext k; simp [abs_intCast_lt_iff_mem_Ioo_ceil]

private lemma tendsto_comp_ceil_iff {α : Type*} {g : ℕ → α} {l : Filter α} :
    Tendsto (fun X : ℝ ↦ g ⌈X⌉₊) atTop l ↔ Tendsto g atTop l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp tendsto_nat_ceil_atTop⟩
  simpa only [Function.comp_def, Nat.ceil_natCast] using h.comp tendsto_natCast_atTop_atTop

/-- Discrete `ℕ`-limit characterization of `GoldfeldConjectureFor`. -/
theorem goldfeldConjectureFor_iff_tendsto_nat (E : WeierstrassCurve ℚ) :
    GoldfeldConjectureFor E ↔ Tendsto (fun N : ℕ ↦
      (∑ D ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter Int.IsFundamentalDiscr,
          (quadraticTwistRank E D : ℝ)) /
        (((Ioo (-(N : ℤ)) (N : ℤ)).filter Int.IsFundamentalDiscr).card : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [goldfeldConjectureFor_iff]
  exact tendsto_comp_ceil_iff (g := fun N : ℕ ↦
    (∑ D ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter Int.IsFundamentalDiscr, (quadraticTwistRank E D : ℝ)) /
      (((Ioo (-(N : ℤ)) (N : ℤ)).filter Int.IsFundamentalDiscr).card : ℝ))

/-- Discrete `ℕ`-limit characterization of `GoldfeldSquarefreeConjectureFor`. -/
theorem goldfeldSquarefreeConjectureFor_iff_tendsto_nat (E : WeierstrassCurve ℚ) :
    GoldfeldSquarefreeConjectureFor E ↔ Tendsto (fun N : ℕ ↦
      (∑ d ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter Squarefree, (quadraticTwistRank E d : ℝ)) /
        (((Ioo (-(N : ℤ)) (N : ℤ)).filter Squarefree).card : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [goldfeldSquarefreeConjectureFor_iff]
  exact tendsto_comp_ceil_iff (g := fun N : ℕ ↦
    (∑ d ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter Squarefree, (quadraticTwistRank E d : ℝ)) /
      (((Ioo (-(N : ℤ)) (N : ℤ)).filter Squarefree).card : ℝ))

/-- Discrete `ℕ`-limit characterization of `GoldfeldIntConjectureFor`. -/
theorem goldfeldIntConjectureFor_iff_tendsto_nat (E : WeierstrassCurve ℚ) :
    GoldfeldIntConjectureFor E ↔ Tendsto (fun N : ℕ ↦
      (∑ k ∈ Ioo (-(N : ℤ)) (N : ℤ), (quadraticTwistRank E k : ℝ)) /
        ((Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [goldfeldIntConjectureFor_iff]
  exact tendsto_comp_ceil_iff (g := fun N : ℕ ↦
    (∑ k ∈ Ioo (-(N : ℤ)) (N : ℤ), (quadraticTwistRank E k : ℝ)) /
      ((Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ))

/-- **Nonzero-integer restriction equivalence**: in the integer-box formulation
`GoldfeldIntConjectureFor E`, omitting `k = 0` from both numerator and denominator produces an
equivalent `X → ∞` limit statement. -/
theorem goldfeldIntConjectureFor_iff_ne_zero (E : WeierstrassCurve ℚ) :
    GoldfeldIntConjectureFor E ↔ Tendsto (fun X : ℝ ↦
      (∑ k ∈ (Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter (· ≠ 0), (quadraticTwistRank E k : ℝ)) /
        (((Ioo (-(⌈X⌉₊ : ℤ)) (⌈X⌉₊ : ℤ)).filter (· ≠ 0)).card : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [goldfeldIntConjectureFor_iff_tendsto_nat, Iff.comm,
    tendsto_comp_ceil_iff (g := fun N : ℕ ↦
      (∑ k ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0), (quadraticTwistRank E k : ℝ)) /
        (((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card : ℝ)), Iff.comm]
  -- Step 1: Compare cardinalities and sums on `(-N, N)` with `0` deleted.
  have hcard_full : ∀ {N : ℕ}, 1 ≤ N → (Ioo (-(N : ℤ)) (N : ℤ)).card = 2 * N - 1 := by
    intro N _; rw [Int.card_Ioo]; omega
  have herase : ∀ {N : ℕ}, 1 ≤ N →
      (Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0) = (Ioo (-(N : ℤ)) (N : ℤ)).erase 0 := by
    intro N _; ext k; simp [mem_erase, and_comm]
  have hcard_nz : ∀ {N : ℕ}, 1 ≤ N →
      ((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card = 2 * N - 2 := by
    intro N hN
    have h0 : (0 : ℤ) ∈ Ioo (-(N : ℤ)) (N : ℤ) := by simp; omega
    rw [herase hN, card_erase_of_mem h0, hcard_full hN]; omega
  have hsum_eq : ∀ {N : ℕ}, 1 ≤ N → ∑ k ∈ Ioo (-(N : ℤ)) (N : ℤ), (quadraticTwistRank E k : ℝ) =
      ∑ k ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0), (quadraticTwistRank E k : ℝ) := by
    intro N hN
    have h0 : (0 : ℤ) ∈ Ioo (-(N : ℤ)) (N : ℤ) := by simp; omega
    rw [herase hN, ← add_sum_erase _ _ h0, quadraticTwistRank_zero, Nat.cast_zero, zero_add]
  -- Step 2: Show the denominator ratio `(2N - 1) / (2N - 2)` tends to `1`.
  have htend_nz : Tendsto (fun N : ℕ ↦ (((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card : ℝ))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun N : ℕ ↦ (N : ℝ)) ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [hcard_nz (by omega)]; exact_mod_cast (by omega : N ≤ 2 * N - 2)
  have hratio₁ : Tendsto (fun N : ℕ ↦ ((Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) /
      (((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card : ℝ)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).add
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop htend_nz)
    rw [add_zero] at h; refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hpos : (0 : ℝ) < (((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card : ℝ) := by
      rw [hcard_nz (by omega)]; exact_mod_cast (by omega : 0 < 2 * N - 2)
    have hrel : ((Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) =
        (((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card : ℝ) + 1 := by
      rw [hcard_full (by omega), hcard_nz (by omega)]
      exact_mod_cast (by omega : 2 * N - 1 = (2 * N - 2) + 1)
    rw [hrel, add_div, div_self hpos.ne']
  have hratio₂ := (hratio₁.inv₀ one_ne_zero).congr fun N ↦ inv_div _ _
  rw [inv_one] at hratio₂
  -- Step 3: Multiply the averages by the asymptotic denominator ratios.
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := h.mul hratio₁; rw [mul_one] at hm; refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hne : ((Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ≠ 0 := by
      rw [hcard_full (by omega)]; exact_mod_cast (by omega : 2 * N - 1 ≠ 0)
    rw [hsum_eq (by omega), div_mul_div_cancel₀ hne]
  · have hm := h.mul hratio₂; rw [mul_one] at hm; refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hne : (((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card : ℝ) ≠ 0 := by
      rw [hcard_nz (by omega)]; exact_mod_cast (by omega : 2 * N - 2 ≠ 0)
    rw [← hsum_eq (by omega), div_mul_div_cancel₀ hne]

end Statement

/-! ### Section 5: Twist Invariances, Conditional Infinitudes & Sharpness -/

section ConsequencesAndSharpness

/-- `GoldfeldConjectureFor` is invariant under admissible changes of variables over `ℚ`. -/
theorem goldfeldConjectureFor_smul_iff (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    GoldfeldConjectureFor (C • E) ↔ GoldfeldConjectureFor E := by
  simp only [goldfeldConjectureFor_iff, quadraticTwistRank_smul]

/-- `GoldfeldSquarefreeConjectureFor` is invariant under admissible changes of variables over `ℚ`.
-/
theorem goldfeldSquarefreeConjectureFor_smul_iff (C : VariableChange ℚ)
    (E : WeierstrassCurve ℚ) :
    GoldfeldSquarefreeConjectureFor (C • E) ↔ GoldfeldSquarefreeConjectureFor E := by
  simp only [goldfeldSquarefreeConjectureFor_iff, quadraticTwistRank_smul]

/-- `GoldfeldIntConjectureFor` is invariant under admissible changes of variables over `ℚ`. -/
theorem goldfeldIntConjectureFor_smul_iff (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) :
    GoldfeldIntConjectureFor (C • E) ↔ GoldfeldIntConjectureFor E := by
  simp only [goldfeldIntConjectureFor_iff, quadraticTwistRank_smul]

/-- **Sign-twist symmetry (`d = -1`) for `GoldfeldSquarefreeConjectureFor`**. -/
theorem goldfeldSquarefreeConjectureFor_quadraticTwistBy_neg_one_iff
    (E : WeierstrassCurve ℚ) :
    GoldfeldSquarefreeConjectureFor (quadraticTwistBy E (-1 : ℚ)) ↔
      GoldfeldSquarefreeConjectureFor E := by
  simp only [goldfeldSquarefreeConjectureFor_iff, quadraticTwistRank_quadraticTwistBy_neg_one]
  refine Iff.of_eq (congrArg (fun f ↦ Tendsto f atTop _) ?_); funext X; congr 1
  refine sum_equiv (Equiv.neg ℤ) ?_ (fun _ _ ↦ rfl); intro d
  simp only [mem_filter, mem_Ioo, Equiv.neg_apply, ← Int.squarefree_natAbs, Int.natAbs_neg]
  exact and_congr_left fun _ ↦ by omega

/-- **Sign-twist symmetry (`d = -1`) for `GoldfeldIntConjectureFor`**. -/
theorem goldfeldIntConjectureFor_quadraticTwistBy_neg_one_iff (E : WeierstrassCurve ℚ) :
    GoldfeldIntConjectureFor (quadraticTwistBy E (-1 : ℚ)) ↔ GoldfeldIntConjectureFor E := by
  simp only [goldfeldIntConjectureFor_iff, quadraticTwistRank_quadraticTwistBy_neg_one]
  refine Iff.of_eq (congrArg (fun f ↦ Tendsto f atTop _) ?_); funext X; congr 1
  refine sum_equiv (Equiv.neg ℤ) ?_ (fun _ _ ↦ rfl); intro k
  simp only [mem_Ioo, Equiv.neg_apply]; omega

private lemma tendsto_card_filter_Ioo_atTop {P : ℤ → Prop} [DecidablePred P]
    (hinf : {k : ℤ | P k}.Infinite) :
    Tendsto (fun N : ℕ ↦ ((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨T, hTP, hTcard⟩ := hinf.exists_subset_card_eq M
  refine ⟨T.sup Int.natAbs + 1, fun N hN ↦ hTcard ▸ card_le_card fun k hk ↦
    mem_filter.mpr ⟨?_, hTP hk⟩⟩
  rw [mem_Ioo]; have := le_sup (f := Int.natAbs) hk; omega

private lemma infinite_eq_zero_of_tendsto_average {P : ℤ → Prop} [DecidablePred P]
    (hinf : {k : ℤ | P k}.Infinite) {r : ℤ → ℕ} {c : ℝ} (hc : c < 1)
    (htend : Tendsto (fun N : ℕ ↦ (∑ k ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter P, (r k : ℝ)) /
      (((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card : ℝ)) atTop (𝓝 c)) :
    {k : ℤ | P k ∧ r k = 0}.Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  let F₀ : Finset ℤ := hfin.toFinset
  have hcard_top : Tendsto (fun N : ℕ ↦ (((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card : ℝ))
      atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_card_filter_Ioo_atTop hinf)
  have hlow_tend : Tendsto (fun N : ℕ ↦ 1 - (F₀.card : ℝ) /
      (((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub
      (tendsto_const_nhds (x := (F₀.card : ℝ)).div_atTop hcard_top)
  have hle : (1 : ℝ) ≤ c := by
    refine le_of_tendsto_of_tendsto hlow_tend htend ?_
    filter_upwards [(tendsto_card_filter_Ioo_atTop hinf).eventually_gt_atTop 0] with N hNpos
    set A : Finset ℤ := (Ioo (-(N : ℤ)) (N : ℤ)).filter P
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hNpos
    have h1 : ((A \ F₀).card : ℝ) ≤ ∑ k ∈ A \ F₀, (r k : ℝ) := by
      rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]; refine sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset] at hk
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk.2 ⟨(mem_filter.mp hk.1).2, h0⟩
    have h2 : ∑ k ∈ A \ F₀, (r k : ℝ) ≤ ∑ k ∈ A, (r k : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    have hcard_le : A.card ≤ (A \ F₀).card + F₀.card := by
      calc A.card ≤ (A ∪ F₀).card := card_le_card subset_union_left
        _ = (A \ F₀ ∪ F₀).card := by rw [sdiff_union_self_eq_union]
        _ ≤ (A \ F₀).card + F₀.card := card_union_le _ _
    have hcast : (A.card : ℝ) ≤ ((A \ F₀).card : ℝ) + (F₀.card : ℝ) := by exact_mod_cast hcard_le
    rw [le_div_iff₀ hApos, sub_mul, one_mul, div_mul_cancel₀ _ hApos.ne']; linarith
  linarith

private lemma infinite_one_le_of_tendsto_average {P : ℤ → Prop} [DecidablePred P]
    (hinf : {k : ℤ | P k}.Infinite) {r : ℤ → ℕ} {c : ℝ} (hc : 0 < c)
    (htend : Tendsto (fun N : ℕ ↦ (∑ k ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter P, (r k : ℝ)) /
      (((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card : ℝ)) atTop (𝓝 c)) :
    {k : ℤ | P k ∧ 1 ≤ r k}.Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  let F₁ : Finset ℤ := hfin.toFinset
  have hcard_top : Tendsto (fun N : ℕ ↦ (((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card : ℝ))
      atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_card_filter_Ioo_atTop hinf)
  have hup_tend : Tendsto (fun N : ℕ ↦ (∑ k ∈ F₁, (r k : ℝ)) /
      (((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcard_top
  have hle : c ≤ 0 := by
    refine le_of_tendsto_of_tendsto htend hup_tend ?_
    filter_upwards [(tendsto_card_filter_Ioo_atTop hinf).eventually_gt_atTop 0] with N hNpos
    set A : Finset ℤ := (Ioo (-(N : ℤ)) (N : ℤ)).filter P
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_pos.mpr hNpos).le
    calc ∑ k ∈ A, (r k : ℝ) = ∑ k ∈ A ∩ F₁, (r k : ℝ) := by
          refine (sum_subset inter_subset_left fun k hk hnot ↦ ?_).symm
          rw [Finset.mem_inter, not_and] at hnot
          have hnotF₁ := (Set.Finite.mem_toFinset _).not.mp (hnot hk)
          have hr0 : r k = 0 := by
            by_contra hr0; exact hnotF₁ ⟨(mem_filter.mp hk).2, Nat.one_le_iff_ne_zero.mpr hr0⟩
          simp [hr0]
      _ ≤ ∑ k ∈ F₁, (r k : ℝ) :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ Nat.cast_nonneg _
  linarith

/-- **Conditional infinitude of rank-`0` fundamental-discriminant twists**. -/
theorem infinite_isFundamentalDiscr_quadraticTwistRank_eq_zero {E : WeierstrassCurve ℚ}
    (h : GoldfeldConjectureFor E) :
    {D : ℤ | Int.IsFundamentalDiscr D ∧ quadraticTwistRank E D = 0}.Infinite :=
  infinite_eq_zero_of_tendsto_average Int.infinite_setOf_isFundamentalDiscr (by norm_num)
    ((goldfeldConjectureFor_iff_tendsto_nat E).mp h)

/-- **Conditional infinitude of positive-rank fundamental-discriminant twists**. -/
theorem infinite_isFundamentalDiscr_one_le_quadraticTwistRank {E : WeierstrassCurve ℚ}
    (h : GoldfeldConjectureFor E) :
    {D : ℤ | Int.IsFundamentalDiscr D ∧ 1 ≤ quadraticTwistRank E D}.Infinite :=
  infinite_one_le_of_tendsto_average Int.infinite_setOf_isFundamentalDiscr (by norm_num)
    ((goldfeldConjectureFor_iff_tendsto_nat E).mp h)

/-- **Conditional infinitude of rank-`0` squarefree twists**. -/
theorem infinite_squarefree_quadraticTwistRank_eq_zero {E : WeierstrassCurve ℚ}
    (h : GoldfeldSquarefreeConjectureFor E) :
    {d : ℤ | Squarefree d ∧ quadraticTwistRank E d = 0}.Infinite :=
  infinite_eq_zero_of_tendsto_average Int.infinite_setOf_squarefree (by norm_num)
    ((goldfeldSquarefreeConjectureFor_iff_tendsto_nat E).mp h)

/-- **Conditional infinitude of positive-rank squarefree twists**. -/
theorem infinite_squarefree_one_le_quadraticTwistRank {E : WeierstrassCurve ℚ}
    (h : GoldfeldSquarefreeConjectureFor E) :
    {d : ℤ | Squarefree d ∧ 1 ≤ quadraticTwistRank E d}.Infinite :=
  infinite_one_le_of_tendsto_average Int.infinite_setOf_squarefree (by norm_num)
    ((goldfeldSquarefreeConjectureFor_iff_tendsto_nat E).mp h)

private lemma infinite_ne_zero_int : {k : ℤ | k ≠ 0}.Infinite := by
  refine (Nat.infinite_setOfPred_prime.image (Nat.cast_injective (R := ℤ)).injOn).mono ?_
  rintro _ ⟨p, hp, rfl⟩; exact Nat.cast_ne_zero.mpr hp.ne_zero

private lemma tendsto_ne_zero_nat_of_goldfeldInt {E : WeierstrassCurve ℚ}
    (h : GoldfeldIntConjectureFor E) :
    Tendsto (fun N : ℕ ↦
      (∑ k ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0), (quadraticTwistRank E k : ℝ)) /
        (((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
  (tendsto_comp_ceil_iff (g := fun N : ℕ ↦
    (∑ k ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0), (quadraticTwistRank E k : ℝ)) /
      (((Ioo (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)).card : ℝ))).mp
    ((goldfeldIntConjectureFor_iff_ne_zero E).mp h)

/-- **Conditional infinitude of rank-`0` nonzero integer twists**. -/
theorem infinite_ne_zero_quadraticTwistRank_eq_zero {E : WeierstrassCurve ℚ}
    (h : GoldfeldIntConjectureFor E) :
    {k : ℤ | k ≠ 0 ∧ quadraticTwistRank E k = 0}.Infinite :=
  infinite_eq_zero_of_tendsto_average infinite_ne_zero_int (by norm_num)
    (tendsto_ne_zero_nat_of_goldfeldInt h)

/-- **Conditional infinitude of positive-rank nonzero integer twists**. -/
theorem infinite_ne_zero_one_le_quadraticTwistRank {E : WeierstrassCurve ℚ}
    (h : GoldfeldIntConjectureFor E) :
    {k : ℤ | k ≠ 0 ∧ 1 ≤ quadraticTwistRank E k}.Infinite :=
  infinite_one_le_of_tendsto_average infinite_ne_zero_int (by norm_num)
    (tendsto_ne_zero_nat_of_goldfeldInt h)

/-- The cuspidal cubic `shortCurve (0 : R) 0` (`y² = x³`) is singular over every nontrivial
commutative ring `R`. -/
theorem not_isElliptic_shortCurve_zero_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ (shortCurve (0 : R) 0).IsElliptic := by
  rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]; simp

/-- On `shortCurve (0 : ℚ) 0`, `quadraticTwistRank` is `0` at `d = 0` and constant for `d ≠ 0`. -/
@[simp] theorem quadraticTwistRank_shortCurve_zero_zero (d : ℤ) :
    quadraticTwistRank (shortCurve (0 : ℚ) 0) d =
      if d = 0 then 0 else Module.finrank ℤ (shortCurve (0 : ℚ) 0).toAffine.Point := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [quadraticTwistRank_of_ne_zero (shortCurve (0 : ℚ) 0) hd,
      quadraticTwistBy_shortCurve_zero_zero]; simp [hd]

private lemma not_tendsto_half_of_const_nat_on_ne_zero {P : ℤ → Prop} [DecidablePred P]
    (h1 : P 1) (hne : ∀ {k : ℤ}, P k → k ≠ 0) (r₀ : ℕ)
    (htend : Tendsto (fun N : ℕ ↦ (∑ k ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter P,
      ((if k = 0 then 0 else r₀ : ℕ) : ℝ)) / (((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card : ℝ))
      atTop (𝓝 (1 / 2 : ℝ))) : False := by
  have hconst : Tendsto (fun N : ℕ ↦ (∑ k ∈ (Ioo (-(N : ℤ)) (N : ℤ)).filter P,
      ((if k = 0 then 0 else r₀ : ℕ) : ℝ)) / (((Ioo (-(N : ℤ)) (N : ℤ)).filter P).card : ℝ))
      atTop (𝓝 (r₀ : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    set A : Finset ℤ := (Ioo (-(N : ℤ)) (N : ℤ)).filter P
    have hcard_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (card_pos.mpr ⟨1, mem_filter.mpr ⟨by rw [mem_Ioo]; omega, h1⟩⟩).ne'
    have hsum : ∑ k ∈ A, ((if k = 0 then 0 else r₀ : ℕ) : ℝ) = (A.card : ℝ) * (r₀ : ℝ) := by
      calc ∑ k ∈ A, ((if k = 0 then 0 else r₀ : ℕ) : ℝ) = ∑ _k ∈ A, (r₀ : ℝ) :=
            sum_congr rfl fun k hk ↦ by simp [hne (mem_filter.mp hk).2]
        _ = (A.card : ℝ) * (r₀ : ℝ) := by rw [sum_const, nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ hcard_ne]
  have heq : (r₀ : ℝ) = 1 / 2 := tendsto_nhds_unique hconst htend
  have hnat : 2 * r₀ = 1 := Nat.cast_injective (R := ℝ) (by push_cast; linarith)
  omega

/-- **Hypothesis-sharpness counterexample for `[E.IsElliptic]` (`GoldfeldConjectureFor`)**. -/
theorem not_goldfeldConjectureFor_shortCurve_zero_zero :
    ¬ GoldfeldConjectureFor (shortCurve (0 : ℚ) 0) := fun h ↦ by
  have ht := (goldfeldConjectureFor_iff_tendsto_nat (shortCurve (0 : ℚ) 0)).mp h
  simp only [quadraticTwistRank_shortCurve_zero_zero] at ht
  exact not_tendsto_half_of_const_nat_on_ne_zero Int.isFundamentalDiscr_one (fun hD ↦ hD.ne_zero)
    (Module.finrank ℤ (shortCurve (0 : ℚ) 0).toAffine.Point) ht

/-- **Hypothesis-sharpness counterexample for `[E.IsElliptic]`
(`GoldfeldSquarefreeConjectureFor`)**. -/
theorem not_goldfeldSquarefreeConjectureFor_shortCurve_zero_zero :
    ¬ GoldfeldSquarefreeConjectureFor (shortCurve (0 : ℚ) 0) := fun h ↦ by
  have ht := (goldfeldSquarefreeConjectureFor_iff_tendsto_nat (shortCurve (0 : ℚ) 0)).mp h
  simp only [quadraticTwistRank_shortCurve_zero_zero] at ht
  exact not_tendsto_half_of_const_nat_on_ne_zero squarefree_one (fun hd ↦ hd.ne_zero)
    (Module.finrank ℤ (shortCurve (0 : ℚ) 0).toAffine.Point) ht

/-- **Hypothesis-sharpness counterexample for `[E.IsElliptic]` (`GoldfeldIntConjectureFor`)**. -/
theorem not_goldfeldIntConjectureFor_shortCurve_zero_zero :
    ¬ GoldfeldIntConjectureFor (shortCurve (0 : ℚ) 0) := fun h ↦ by
  have ht := tendsto_ne_zero_nat_of_goldfeldInt h
  simp only [quadraticTwistRank_shortCurve_zero_zero] at ht
  exact not_tendsto_half_of_const_nat_on_ne_zero (P := (· ≠ 0)) one_ne_zero id
    (Module.finrank ℤ (shortCurve (0 : ℚ) 0).toAffine.Point) ht

end ConsequencesAndSharpness

end WeierstrassCurve

end PaperLib

end
