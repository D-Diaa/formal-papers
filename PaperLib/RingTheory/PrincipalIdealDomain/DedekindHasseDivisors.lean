/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.DedekindHasse
public import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction
public import PaperLib.RingTheory.EuclideanDomain.MotzkinSet
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Bezout

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Order.WellFounded
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

/-!
# Motzkin's Obstruction and Kaplansky Elementary Divisor Rings

Building on Dedekind–Hasse norms, Motzkin's filtration, and the ring of integers
$\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$, this module develops two pillars of factorization and
matrix reduction over commutative rings under standard Lean axioms:

1. **Motzkin's universal side-divisor obstruction**: universal side divisors
   (`PaperLib.Ring.IsUniversalSideDivisor`), their identification with $M_2(R) \setminus M_1(R)$ in
   Motzkin's filtration (`PaperLib.Ring.isUniversalSideDivisor_iff_mem_motzkinSet_two`), Motzkin's
   existence theorem for arbitrary Mathlib `EuclideanDomain`s
   (`PaperLib.EuclideanDomain.exists_isUniversalSideDivisor`), the resulting obstruction to
   Euclideanity (`PaperLib.Ring.not_exists_euclideanDomain_of_no_universalSideDivisor`,
   `PaperLib.Ring.isEmpty_euclideanDomain_of_no_universalSideDivisor`), and the Motzkin–Samuel
   non-Euclidean PID witness $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$.
2. **Kaplansky elementary divisor rings and $\mathrm{GL}_2$-row reduction**: rectangular Smith
   diagonal divisibility (`PaperLib.Matrix.IsDiagonalMatrixWithDivisibility`), diagonal
   reducibility (`PaperLib.Matrix.HasDiagonalReduction`), Kaplansky elementary divisor rings
   (`PaperLib.Ring.IsElementaryDivisorRing`), the $1 \times 2$ $\mathrm{GL}_2(R)$-row reduction
   equivalence with Kaplansky's scalar coprime-factorization criterion, Bézout domain row
   reduction, Kaplansky's 1949 Smith normal form theorem for principal ideal domains
   (`PaperLib.IsPrincipalIdealRing.isElementaryDivisorRing`), and ring-isomorphism / field
   permanence.
3. **Positive and negative witnesses**: `ℤ`, `ℚ[X]`, $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$,
   `ℤ[X]` (not Bézout and not an elementary divisor ring), and an explicit $2 \times 2$ integer
   matrix Smith reduction.

## Main definitions

* `PaperLib.Ring.IsUniversalSideDivisor`: predicate that $x \in R$ is a nonzero non-unit modulo
  which every element of $R$ is congruent to $0$ or a unit.
* `PaperLib.Matrix.IsDiagonalMatrixWithDivisibility`: predicate that a rectangular matrix
  $D \in M_{m \times n}(R)$ is diagonal with $D_{k,k} \mid D_{k+1,k+1}$.
* `PaperLib.Matrix.HasDiagonalReduction`: existence of $P \in \mathrm{GL}_m(R)$ and
  $Q \in \mathrm{GL}_n(R)$ making $P A Q$ diagonal with divisibility.
* `PaperLib.Ring.IsElementaryDivisorRing`: predicate that every finite matrix over $R$ admits
  diagonal reduction.

## Main results

* `PaperLib.Ring.isUniversalSideDivisor_iff_mem_motzkinSet_two`,
  `PaperLib.Ring.isUniversalSideDivisor_unit_mul_iff`,
  `PaperLib.Ring.isUniversalSideDivisor_neg_iff`: Motzkin filtration characterization and
  unit/negation invariance of universal side divisors.
* `PaperLib.EuclideanDomain.exists_isUniversalSideDivisor`,
  `PaperLib.Ring.not_exists_euclideanDomain_of_no_universalSideDivisor`,
  `PaperLib.Ring.isEmpty_euclideanDomain_of_no_universalSideDivisor`,
  `PaperLib.Ring.exists_isUniversalSideDivisor_of_isEuclideanFunction`: Motzkin's universal
  side-divisor criterion and Euclidean obstruction.
* `PaperLib.QuadraticAlgebra.isUnit_iff_eq_one_or_neg_one_neg_nineteen`,
  `PaperLib.QuadraticAlgebra.not_exists_isUniversalSideDivisor_neg_nineteen`,
  `PaperLib.QuadraticAlgebra.ringOfIntegers_neg_nineteen_isPID_and_notEuclidean`:
  non-Euclidean PID separation on $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$.
* `PaperLib.Matrix.hasDiagonalReduction_gl_mul_left_iff`,
  `PaperLib.Matrix.hasDiagonalReduction_mul_gl_right_iff`,
  `PaperLib.Ring.gl_row_reduction_iff_mul_factor_unimodular`,
  `PaperLib.Ring.IsElementaryDivisorRing.exists_gl_row_reduction`,
  `PaperLib.Ring.IsElementaryDivisorRing.isBezout`,
  `PaperLib.Ring.exists_gl_row_reduction_of_isBezout_isDomain`: $\mathrm{GL}$-invariance,
  Kaplansky's $1 \times 2$ row-reduction characterization, and Bézout implications.
* `PaperLib.IsPrincipalIdealRing.isElementaryDivisorRing`,
  `PaperLib.RingEquiv.isElementaryDivisorRing_iff`,
  `PaperLib.Ring.IsElementaryDivisorRing.of_field`: Kaplansky's theorem for PIDs, ring-equivalence
  invariance, and fields.
* `PaperLib.Ring.isElementaryDivisorRing_int`,
  `PaperLib.Ring.isElementaryDivisorRing_ratPoly`,
  `PaperLib.Ring.not_isPrincipal_span_two_X_intPoly`,
  `PaperLib.Ring.not_isBezout_intPoly`,
  `PaperLib.Ring.not_isElementaryDivisorRing_intPoly`,
  `PaperLib.QuadraticAlgebra.isElementaryDivisorRing_neg_nineteen`,
  `PaperLib.Matrix.smithReduction_twoFourSixEighteen_int`: concrete positive and negative
  elementary divisor witnesses.

## References

* [T. Motzkin, *The Euclidean algorithm*][MR32592] (1949), Bulletin of the American Mathematical
  Society 55, 1142--1146, doi:10.1090/s0002-9904-1949-09344-8, MR32592.
* [P. Samuel, *Théorie algébrique des nombres*][samuel1967] (1967), Hermann, Paris, MR215808.
* I. Kaplansky, *Elementary divisors and modules* (1949), Transactions of the American Mathematical
  Society 66, 464--491.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. III §7 &
  Ch. XV §2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

universal side divisor, Motzkin filtration, Euclidean domain, elementary divisor ring,
Smith normal form, principal ideal domain, Bezout ring
-/

public section

namespace PaperLib

open scoped NumberField Polynomial QuadraticAlgebra

/-! ### 1. Universal Side Divisors and General Euclidean Obstruction -/

namespace Ring

section UniversalSideDivisor

variable {R : Type*} [CommRing R]

/-- An element $x \in R$ of a commutative ring is a **universal side divisor** if $x \ne 0$, $x$
is not a unit, and every $a \in R$ is congruent modulo $x$ to $0$ or a unit of $R$
($\exists z \in \{0\} \cup R^\times,\, x \mid a - z$). -/
@[expose] def IsUniversalSideDivisor (x : R) : Prop :=
  x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ a : R, ∃ z : R, (z = 0 ∨ IsUnit z) ∧ x ∣ a - z

/-- Definitional equality for `PaperLib.Ring.IsUniversalSideDivisor`. -/
theorem isUniversalSideDivisor_def (x : R) :
    IsUniversalSideDivisor x =
      (x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ a : R, ∃ z : R, (z = 0 ∨ IsUnit z) ∧ x ∣ a - z) := rfl

/-- Unfolding characterization of `PaperLib.Ring.IsUniversalSideDivisor`. -/
theorem isUniversalSideDivisor_iff {x : R} :
    IsUniversalSideDivisor x ↔
      x ≠ 0 ∧ ¬ IsUnit x ∧ ∀ a : R, ∃ z : R, (z = 0 ∨ IsUnit z) ∧ x ∣ a - z := Iff.rfl

/-- A universal side divisor is nonzero. -/
theorem IsUniversalSideDivisor.ne_zero {x : R} (hx : IsUniversalSideDivisor x) : x ≠ 0 := hx.1

/-- A universal side divisor is not a unit. -/
theorem IsUniversalSideDivisor.not_isUnit {x : R} (hx : IsUniversalSideDivisor x) : ¬ IsUnit x :=
  hx.2.1

/-- Every ring element is congruent modulo a universal side divisor to `0` or a unit. -/
theorem IsUniversalSideDivisor.exists_dvd_sub {x : R} (hx : IsUniversalSideDivisor x) (a : R) :
    ∃ z : R, (z = 0 ∨ IsUnit z) ∧ x ∣ a - z :=
  hx.2.2 a

/-- Zero is never a universal side divisor. -/
@[simp]
theorem not_isUniversalSideDivisor_zero : ¬ IsUniversalSideDivisor (0 : R) :=
  fun h ↦ h.ne_zero rfl

/-- One is never a universal side divisor. -/
@[simp]
theorem not_isUniversalSideDivisor_one : ¬ IsUniversalSideDivisor (1 : R) :=
  fun h ↦ h.not_isUnit isUnit_one

/-- Universal side divisors are precisely the elements of Motzkin's second stage that do not belong
to the first stage (`EuclideanDomain.motzkinSet R 2 \ EuclideanDomain.motzkinSet R 1`). -/
theorem isUniversalSideDivisor_iff_mem_motzkinSet_two {x : R} :
    IsUniversalSideDivisor x ↔
      x ∈ _root_.EuclideanDomain.motzkinSet R 2 ∧
        x ∉ _root_.EuclideanDomain.motzkinSet R 1 := by
  rw [isUniversalSideDivisor_iff, _root_.EuclideanDomain.mem_motzkinSet_succ_iff,
    _root_.EuclideanDomain.mem_motzkinSet_one_iff, not_or]
  constructor
  · rintro ⟨hx0, hxu, hdiv⟩
    refine ⟨Or.inr fun a ↦ ?_, hx0, hxu⟩
    obtain ⟨z, hz, q, hq⟩ := hdiv a
    refine ⟨q, z, _root_.EuclideanDomain.mem_motzkinSet_one_iff.mpr hz, ?_⟩
    rw [mul_comm q x, ← hq]; ring
  · rintro ⟨h2, hx0, hxu⟩
    refine ⟨hx0, hxu, fun a ↦ ?_⟩
    obtain ⟨q, r, hr1, ha⟩ := h2.resolve_left hx0 a
    refine ⟨r, _root_.EuclideanDomain.mem_motzkinSet_one_iff.mp hr1, q, ?_⟩
    rw [ha]; ring

/-- Universal side divisibility is invariant under left multiplication by a unit. -/
theorem isUniversalSideDivisor_unit_mul_iff {u x : R} (hu : IsUnit u) :
    IsUniversalSideDivisor (u * x) ↔ IsUniversalSideDivisor x := by
  simp only [isUniversalSideDivisor_iff_mem_motzkinSet_two,
    _root_.EuclideanDomain.unit_mul_mem_motzkinSet_iff hu]

/-- Universal side divisibility is invariant under right multiplication by a unit. -/
theorem isUniversalSideDivisor_mul_unit_iff {x u : R} (hu : IsUnit u) :
    IsUniversalSideDivisor (x * u) ↔ IsUniversalSideDivisor x := by
  rw [mul_comm, isUniversalSideDivisor_unit_mul_iff hu]

/-- Negating an element preserves universal side divisibility. -/
@[simp]
theorem isUniversalSideDivisor_neg_iff {x : R} :
    IsUniversalSideDivisor (-x) ↔ IsUniversalSideDivisor x := by
  simp only [isUniversalSideDivisor_iff_mem_motzkinSet_two,
    _root_.EuclideanDomain.neg_mem_motzkinSet_iff]

end UniversalSideDivisor

end Ring

private lemma nonempty_nonzero_nonunits {R : Type*} [CommRing R] [Nontrivial R]
    (h : ¬ IsField R) : {x : R | x ≠ 0 ∧ ¬ IsUnit x}.Nonempty := by
  by_contra hnone; rw [Set.not_nonempty_iff_eq_empty] at hnone; apply h
  refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
  by_contra hinv
  have hmem : a ∈ {x : R | x ≠ 0 ∧ ¬ IsUnit x} :=
    ⟨ha, fun hu ↦ hinv ⟨↑hu.unit⁻¹, Units.mul_inv hu.unit⟩⟩
  rw [hnone] at hmem; exact hmem

namespace EuclideanDomain

/-- **Motzkin's Theorem for Arbitrary Mathlib `EuclideanDomain`s**: if $R$ is a `EuclideanDomain`
(with an arbitrary well-founded relation `EuclideanDomain.r`) and is not a field, then $R$
possesses a universal side divisor. -/
theorem exists_isUniversalSideDivisor {R : Type*} [_root_.EuclideanDomain R] (h : ¬ IsField R) :
    ∃ x : R, Ring.IsUniversalSideDivisor x := by
  obtain ⟨x, hxmem, hxmin⟩ :=
    WellFounded.has_min _root_.EuclideanDomain.r_wellFounded _ (nonempty_nonzero_nonunits h)
  refine ⟨x, hxmem.1, hxmem.2, fun a ↦ ?_⟩
  let r : R := a % x
  have hnot : r ∉ {y : R | y ≠ 0 ∧ ¬ IsUnit y} :=
    fun hmem ↦ hxmin r hmem (_root_.EuclideanDomain.mod_lt a hxmem.1)
  have hz : r = 0 ∨ IsUnit r := by
    classical
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right; by_contra hru; exact hnot ⟨hr0, hru⟩
  exact ⟨r, hz, a / x, sub_eq_iff_eq_add.mpr (_root_.EuclideanDomain.div_add_mod a x).symm⟩

end EuclideanDomain

namespace Ring

section UniversalSideDivisorMore

variable {R : Type*} [CommRing R]

private lemma isField_cast_commRing {R : Type*} {inst₁ inst₂ : CommRing R}
    (h : inst₁ = inst₂) (hf : @IsField R inst₁.toSemiring) :
    @IsField R inst₂.toSemiring := by subst h; exact hf

private lemma isUniversalSideDivisor_cast_commRing {R : Type*} {inst₁ inst₂ : CommRing R}
    (h : inst₁ = inst₂) {x : R} (hx : @IsUniversalSideDivisor R inst₁ x) :
    @IsUniversalSideDivisor R inst₂ x := by subst h; exact hx

/-- **Motzkin Obstruction to Euclideanity**: if a commutative ring $R$ is not a field and admits
no universal side divisor, then no `EuclideanDomain` structure on $R$ agrees with its given
`CommRing R` structure. -/
theorem not_exists_euclideanDomain_of_no_universalSideDivisor (hnf : ¬ IsField R)
    (hno : ¬ ∃ x : R, IsUniversalSideDivisor x) :
    ¬ ∃ hED : _root_.EuclideanDomain R, hED.toCommRing = ‹CommRing R› := by
  rintro ⟨hED, hring⟩; apply hno
  obtain ⟨x, hx⟩ := @EuclideanDomain.exists_isUniversalSideDivisor R hED
    (fun hf ↦ hnf (isField_cast_commRing hring hf))
  exact ⟨x, isUniversalSideDivisor_cast_commRing hring hx⟩

/-- Type-emptiness formulation of Motzkin's obstruction. -/
theorem isEmpty_euclideanDomain_of_no_universalSideDivisor (hnf : ¬ IsField R)
    (hno : ¬ ∃ x : R, IsUniversalSideDivisor x) :
    IsEmpty { hED : _root_.EuclideanDomain R // hED.toCommRing = ‹CommRing R› } :=
  ⟨fun ⟨hED, hring⟩ ↦ not_exists_euclideanDomain_of_no_universalSideDivisor hnf hno ⟨hED, hring⟩⟩

/-- **Motzkin's Universal Side-Divisor Theorem for $\mathbb{N}$-Valued Euclidean Functions**:
if a nontrivial commutative ring $R$ is not a field and admits an $\mathbb{N}$-valued Euclidean
function, then $R$ possesses a universal side divisor. -/
theorem exists_isUniversalSideDivisor_of_isEuclideanFunction [Nontrivial R] (hnf : ¬ IsField R)
    (heuc : ∃ f : R → ℕ, _root_.EuclideanDomain.IsEuclideanFunction f) :
    ∃ x : R, IsUniversalSideDivisor x := by
  obtain ⟨b, hb2, hb1⟩ :=
    _root_.EuclideanDomain.exists_mem_motzkinSet_two_not_mem_one_of_not_isField hnf heuc
  exact ⟨b, isUniversalSideDivisor_iff_mem_motzkinSet_two.mpr ⟨hb2, hb1⟩⟩

end UniversalSideDivisorMore

end Ring

/-! ### 2. Motzkin--Samuel Counterexample $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ -/

namespace QuadraticAlgebra

/-- The only units of $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ are $\pm 1$. -/
theorem isUnit_iff_eq_one_or_neg_one_neg_nineteen
    (u : 𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) :
    IsUnit u ↔ u = 1 ∨ u = -1 := by
  have : NumberField.IsTotallyComplex (_root_.QuadraticAlgebra ℚ (-19) 0) :=
    _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hfin : Module.finrank ℚ (_root_.QuadraticAlgebra ℚ (-19) 0) = 2 :=
    _root_.QuadraticAlgebra.finrank_eq_two (-19 : ℚ) 0
  have h4 : NumberField.discr (_root_.QuadraticAlgebra ℚ (-19) 0) ≠ -4 := by
    rw [_root_.QuadraticAlgebra.discr_neg_nineteen]; decide
  have h3 : NumberField.discr (_root_.QuadraticAlgebra ℚ (-19) 0) ≠ -3 := by
    rw [_root_.QuadraticAlgebra.discr_neg_nineteen]; decide
  constructor
  · rintro ⟨v, rfl⟩
    rcases TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex
        hfin h4 h3 v with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

/-- $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ admits no universal side divisor. -/
theorem not_exists_isUniversalSideDivisor_neg_nineteen :
    ¬ ∃ x : 𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0), Ring.IsUniversalSideDivisor x := by
  rintro ⟨x, hx⟩
  obtain ⟨hb2, _⟩ := Ring.isUniversalSideDivisor_iff_mem_motzkinSet_two.mp hx
  have hx0 : x ≠ 0 := hx.ne_zero
  have hxu : ¬ IsUnit x := hx.not_isUnit
  have : NumberField.IsTotallyComplex (_root_.QuadraticAlgebra ℚ (-19) 0) :=
    _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hfin : Module.finrank ℚ (_root_.QuadraticAlgebra ℚ (-19) 0) = 2 :=
    _root_.QuadraticAlgebra.finrank_eq_two (-19 : ℚ) 0
  let _ : Finite (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0))ˣ :=
    Finite.of_injective
      (fun v : (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0))ˣ ↦
        ((v : 𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) = 1))
      fun u v huv ↦ by
        have h1ne : (1 : 𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) ≠ -1 := fun h ↦ by
          have hq : ((1 : 𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) :
              _root_.QuadraticAlgebra ℚ (-19) 0) = -1 := congrArg Subtype.val h
          norm_num at hq
        rcases (isUnit_iff_eq_one_or_neg_one_neg_nineteen (u : _)).mp u.isUnit with hu | hu <;>
          rcases (isUnit_iff_eq_one_or_neg_one_neg_nineteen (v : _)).mp v.isUnit with hv | hv
        · exact Units.ext (hu.trans hv.symm)
        · exact absurd (((eq_iff_iff.mp huv).mp hu).symm.trans hv) h1ne
        · exact absurd (((eq_iff_iff.mp huv).mpr hv).symm.trans hu) h1ne
        · exact Units.ext (hu.trans hv.symm)
  have hcard_u : Nat.card (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0))ˣ = 2 := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hfin,
      _root_.QuadraticAlgebra.discr_neg_nineteen]
    norm_num
  have hqle :
      Nat.card ((𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) ⧸ Ideal.span ({x} : Set _)) ≤ 3 := by
    have hle :=
      _root_.EuclideanDomain.natCard_quotient_span_le_succ_card_units_of_mem_motzkinSet_two
        hb2 hx0
    omega
  have hnorm_card : (Algebra.norm ℤ x).natAbs =
      Nat.card ((𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) ⧸ Ideal.span ({x} : Set _)) := by
    rw [← Ideal.absNorm_span_singleton x,
      Ideal.absNorm_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp hx0), Submodule.cardQuot_apply]
  have hpos : 0 < (Algebra.norm ℤ x).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hx0)
  have hne1 : (Algebra.norm ℤ x).natAbs ≠ 1 :=
    fun h1 ↦
      hxu (_root_.QuadraticAlgebra.isMulDedekindHasseNorm_norm_neg_nineteen.isUnit_iff.mpr h1)
  have h23 := _root_.QuadraticAlgebra.natAbs_norm_ne_two_and_ne_three_neg_nineteen x
  omega

/-- **Motzkin--Samuel Counterexample ($\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$)**:
$\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ is a principal ideal domain, yet admits neither a compatible
`EuclideanDomain` structure nor any $\mathbb{N}$-valued Euclidean function. -/
theorem ringOfIntegers_neg_nineteen_isPID_and_notEuclidean :
    IsPrincipalIdealRing (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) ∧
      IsEmpty { hED : _root_.EuclideanDomain (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) //
        hED.toCommRing =
          (inferInstance : CommRing (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0))) } ∧
      ¬ ∃ f : 𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0) → ℕ,
        _root_.EuclideanDomain.IsEuclideanFunction f :=
  ⟨_root_.QuadraticAlgebra.isPrincipalIdealRing_ringOfIntegers_neg_nineteen,
    Ring.isEmpty_euclideanDomain_of_no_universalSideDivisor
      (NumberField.RingOfIntegers.not_isField (_root_.QuadraticAlgebra ℚ (-19) 0))
      not_exists_isUniversalSideDivisor_neg_nineteen,
    _root_.QuadraticAlgebra.not_exists_isEuclideanFunction_neg_nineteen⟩

end QuadraticAlgebra

/-! ### 3. Kaplansky Matrix Hermite Rings and Elementary Divisor Rings -/

namespace Matrix

section SmithDefinitions

variable {R : Type*} [CommRing R]

/-- A rectangular matrix $D \in M_{m \times n}(R)$ is **diagonal with divisibility** (Smith
normal form shape) if all off-diagonal entries vanish ($i \ne j \implies D_{ij} = 0$) and each
diagonal entry divides the next ($D_{k,k} \mid D_{k+1,k+1}$ whenever $k + 1 < \min(m, n)$). -/
@[expose] def IsDiagonalMatrixWithDivisibility {m n : ℕ}
    (D : _root_.Matrix (Fin m) (Fin n) R) : Prop :=
  (∀ i j, i.val ≠ j.val → D i j = 0) ∧
    ∀ (k : ℕ) (h1 : k + 1 < m) (h2 : k + 1 < n),
      D ⟨k, Nat.lt_of_succ_lt h1⟩ ⟨k, Nat.lt_of_succ_lt h2⟩ ∣ D ⟨k + 1, h1⟩ ⟨k + 1, h2⟩

/-- Definitional equality for `PaperLib.Matrix.IsDiagonalMatrixWithDivisibility`. -/
theorem isDiagonalMatrixWithDivisibility_def {m n : ℕ}
    (D : _root_.Matrix (Fin m) (Fin n) R) :
    IsDiagonalMatrixWithDivisibility D =
      ((∀ i j, i.val ≠ j.val → D i j = 0) ∧
        ∀ (k : ℕ) (h1 : k + 1 < m) (h2 : k + 1 < n),
          D ⟨k, Nat.lt_of_succ_lt h1⟩ ⟨k, Nat.lt_of_succ_lt h2⟩ ∣
            D ⟨k + 1, h1⟩ ⟨k + 1, h2⟩) := rfl

/-- Unfolding equivalence for `PaperLib.Matrix.IsDiagonalMatrixWithDivisibility`. -/
theorem isDiagonalMatrixWithDivisibility_iff {m n : ℕ}
    {D : _root_.Matrix (Fin m) (Fin n) R} :
    IsDiagonalMatrixWithDivisibility D ↔
      (∀ i j, i.val ≠ j.val → D i j = 0) ∧
        ∀ (k : ℕ) (h1 : k + 1 < m) (h2 : k + 1 < n),
          D ⟨k, Nat.lt_of_succ_lt h1⟩ ⟨k, Nat.lt_of_succ_lt h2⟩ ∣
            D ⟨k + 1, h1⟩ ⟨k + 1, h2⟩ := Iff.rfl

/-- Off-diagonal entries of a matrix satisfying `IsDiagonalMatrixWithDivisibility` vanish. -/
theorem IsDiagonalMatrixWithDivisibility.eq_zero_of_val_ne {m n : ℕ}
    {D : _root_.Matrix (Fin m) (Fin n) R} (hD : IsDiagonalMatrixWithDivisibility D)
    {i : Fin m} {j : Fin n} (hij : i.val ≠ j.val) : D i j = 0 :=
  hD.1 i j hij

/-- Successive diagonal divisibility for `IsDiagonalMatrixWithDivisibility`. -/
theorem IsDiagonalMatrixWithDivisibility.diag_dvd_succ {m n : ℕ}
    {D : _root_.Matrix (Fin m) (Fin n) R} (hD : IsDiagonalMatrixWithDivisibility D)
    {k : ℕ} (h1 : k + 1 < m) (h2 : k + 1 < n) :
    D ⟨k, Nat.lt_of_succ_lt h1⟩ ⟨k, Nat.lt_of_succ_lt h2⟩ ∣ D ⟨k + 1, h1⟩ ⟨k + 1, h2⟩ :=
  hD.2 k h1 h2

/-- The zero matrix is diagonal with divisibility. -/
@[simp]
theorem isDiagonalMatrixWithDivisibility_zero (m n : ℕ) :
    IsDiagonalMatrixWithDivisibility (0 : _root_.Matrix (Fin m) (Fin n) R) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ dvd_refl 0⟩

/-- The identity matrix is diagonal with divisibility. -/
@[simp]
theorem isDiagonalMatrixWithDivisibility_one (n : ℕ) :
    IsDiagonalMatrixWithDivisibility (1 : _root_.Matrix (Fin n) (Fin n) R) :=
  ⟨fun i j hij ↦ _root_.Matrix.one_apply_ne (Fin.val_ne_iff.mp hij), fun k h1 h2 ↦ by
    simp [_root_.Matrix.one_apply_eq]⟩

/-- Any `0 × n` matrix is vacuously diagonal with divisibility. -/
@[simp]
theorem isDiagonalMatrixWithDivisibility_of_zero_left {n : ℕ}
    (D : _root_.Matrix (Fin 0) (Fin n) R) :
    IsDiagonalMatrixWithDivisibility D :=
  ⟨fun i _ _ ↦ Fin.elim0 i, fun _ h1 _ ↦ (Nat.not_lt_zero _ h1).elim⟩

/-- Any `m × 0` matrix is vacuously diagonal with divisibility. -/
@[simp]
theorem isDiagonalMatrixWithDivisibility_of_zero_right {m : ℕ}
    (D : _root_.Matrix (Fin m) (Fin 0) R) :
    IsDiagonalMatrixWithDivisibility D :=
  ⟨fun _ j _ ↦ Fin.elim0 j, fun _ _ h2 ↦ (Nat.not_lt_zero _ h2).elim⟩

/-- A matrix $A \in M_{m \times n}(R)$ **admits diagonal reduction** if there exist invertible
matrices $P \in \mathrm{GL}_m(R)$ and $Q \in \mathrm{GL}_n(R)$ such that $P A Q$ is diagonal with
divisibility. -/
@[expose] def HasDiagonalReduction {m n : ℕ} (A : _root_.Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ (P : GL (Fin m) R) (Q : GL (Fin n) R), IsDiagonalMatrixWithDivisibility (P.val * A * Q.val)

/-- Definitional equality for `PaperLib.Matrix.HasDiagonalReduction`. -/
theorem hasDiagonalReduction_def {m n : ℕ} (A : _root_.Matrix (Fin m) (Fin n) R) :
    HasDiagonalReduction A =
      (∃ (P : GL (Fin m) R) (Q : GL (Fin n) R),
        IsDiagonalMatrixWithDivisibility (P.val * A * Q.val)) := rfl

/-- Unfolding equivalence for `PaperLib.Matrix.HasDiagonalReduction`. -/
theorem hasDiagonalReduction_iff {m n : ℕ} {A : _root_.Matrix (Fin m) (Fin n) R} :
    HasDiagonalReduction A ↔
      ∃ (P : GL (Fin m) R) (Q : GL (Fin n) R),
        IsDiagonalMatrixWithDivisibility (P.val * A * Q.val) := Iff.rfl

/-- The zero matrix admits diagonal reduction. -/
@[simp]
theorem hasDiagonalReduction_zero (m n : ℕ) :
    HasDiagonalReduction (0 : _root_.Matrix (Fin m) (Fin n) R) :=
  ⟨1, 1, by simp⟩

/-- The identity matrix admits diagonal reduction. -/
@[simp]
theorem hasDiagonalReduction_one (n : ℕ) :
    HasDiagonalReduction (1 : _root_.Matrix (Fin n) (Fin n) R) :=
  ⟨1, 1, by simp⟩

/-- Every `0 × n` matrix admits diagonal reduction. -/
@[simp]
theorem hasDiagonalReduction_of_zero_left {n : ℕ}
    (A : _root_.Matrix (Fin 0) (Fin n) R) :
    HasDiagonalReduction A :=
  ⟨1, 1, isDiagonalMatrixWithDivisibility_of_zero_left _⟩

/-- Every `m × 0` matrix admits diagonal reduction. -/
@[simp]
theorem hasDiagonalReduction_of_zero_right {m : ℕ}
    (A : _root_.Matrix (Fin m) (Fin 0) R) :
    HasDiagonalReduction A :=
  ⟨1, 1, isDiagonalMatrixWithDivisibility_of_zero_right _⟩

/-- Diagonal reducibility is invariant under left multiplication by `GL (Fin m) R`. -/
@[simp]
theorem hasDiagonalReduction_gl_mul_left_iff {m n : ℕ} (P : GL (Fin m) R)
    (A : _root_.Matrix (Fin m) (Fin n) R) :
    HasDiagonalReduction ((P : _root_.Matrix (Fin m) (Fin m) R) * A) ↔
      HasDiagonalReduction A := by
  constructor
  · rintro ⟨P₀, Q₀, hdiag⟩
    refine ⟨P₀ * P, Q₀, ?_⟩
    simpa [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_assoc] using hdiag
  · rintro ⟨P₀, Q₀, hdiag⟩
    refine ⟨P₀ * P⁻¹, Q₀, ?_⟩
    have hmul : (P₀ * P⁻¹).val * (P.val * A) = P₀.val * A := by
      rw [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_assoc P₀.val,
        ← _root_.Matrix.mul_assoc P⁻¹.val, ← _root_.Matrix.GeneralLinearGroup.coe_mul,
        inv_mul_cancel, _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.one_mul]
    rw [hmul]
    exact hdiag

/-- Diagonal reducibility is invariant under right multiplication by `GL (Fin n) R`. -/
@[simp]
theorem hasDiagonalReduction_mul_gl_right_iff {m n : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) R) (Q : GL (Fin n) R) :
    HasDiagonalReduction (A * (Q : _root_.Matrix (Fin n) (Fin n) R)) ↔
      HasDiagonalReduction A := by
  constructor
  · rintro ⟨P₀, Q₀, hdiag⟩
    refine ⟨P₀, Q * Q₀, ?_⟩
    simpa [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_assoc] using hdiag
  · rintro ⟨P₀, Q₀, hdiag⟩
    refine ⟨P₀, Q⁻¹ * Q₀, ?_⟩
    have hmul : (A * Q.val) * (Q⁻¹ * Q₀).val = A * Q₀.val := by
      rw [_root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.mul_assoc A,
        ← _root_.Matrix.mul_assoc Q.val, ← _root_.Matrix.GeneralLinearGroup.coe_mul,
        mul_inv_cancel, _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.one_mul]
    rw [_root_.Matrix.mul_assoc P₀.val, hmul, ← _root_.Matrix.mul_assoc]
    exact hdiag

end SmithDefinitions

end Matrix

namespace Ring

section KaplanskyRingDefinitions

/-- A commutative ring $R$ is a **Kaplansky elementary divisor ring** if every finite rectangular
matrix $A \in M_{m \times n}(R)$ admits diagonal reduction. -/
@[expose] def IsElementaryDivisorRing (R : Type*) [CommRing R] : Prop :=
  ∀ (m n : ℕ) (A : _root_.Matrix (Fin m) (Fin n) R), Matrix.HasDiagonalReduction A

/-- Definitional equality for `PaperLib.Ring.IsElementaryDivisorRing`. -/
theorem isElementaryDivisorRing_def (R : Type*) [CommRing R] :
    IsElementaryDivisorRing R =
      (∀ (m n : ℕ) (A : _root_.Matrix (Fin m) (Fin n) R),
        Matrix.HasDiagonalReduction A) := rfl

/-- Unfolding equivalence for `PaperLib.Ring.IsElementaryDivisorRing`. -/
theorem isElementaryDivisorRing_iff (R : Type*) [CommRing R] :
    IsElementaryDivisorRing R ↔
      ∀ (m n : ℕ) (A : _root_.Matrix (Fin m) (Fin n) R),
        Matrix.HasDiagonalReduction A := Iff.rfl

end KaplanskyRingDefinitions

section KaplanskyTheory

variable {R : Type*} [CommRing R]

private lemma exists_gl_row_reduction_of_mul_factor_unimodular
    {a b g c₀ c₁ s₀ s₁ : R} (ha : a = c₀ * g) (hb : b = c₁ * g)
    (hs : s₀ * c₀ + s₁ * c₁ = 1) :
    ∃ (Q : GL (Fin 2) R) (d : R),
      _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then a else b) * Q.val =
        _root_.Matrix.of (fun _ j ↦ if j = 0 then d else 0) := by
  let Qmat : _root_.Matrix (Fin 2) (Fin 2) R :=
    _root_.Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then s₀ else -c₁) else (if j = 0 then s₁ else c₀)
  have h00 : Qmat 0 0 = s₀ := by simp [Qmat]
  have h01 : Qmat 0 1 = -c₁ := by simp [Qmat]
  have h10 : Qmat 1 0 = s₁ := by simp [Qmat]
  have h11 : Qmat 1 1 = c₀ := by simp [Qmat]
  have hdetQ : Qmat.det = 1 := by
    rw [_root_.Matrix.det_fin_two, h00, h01, h10, h11]
    linear_combination hs
  let Q : GL (Fin 2) R := _root_.Matrix.GeneralLinearGroup.mk'' Qmat (hdetQ.symm ▸ isUnit_one)
  refine ⟨Q, g, ?_⟩
  ext i j; fin_cases i; fin_cases j
  · rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    change a * Qmat 0 0 + b * Qmat 1 0 = g
    rw [h00, h10, ha, hb]; linear_combination g * hs
  · rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    change a * Qmat 0 1 + b * Qmat 1 1 = 0
    rw [h01, h11, ha, hb]; ring

/-- Equivalence between $1 \times 2$ $\mathrm{GL}_2(R)$-row reduction and Kaplansky's scalar
coprime-factorization criterion: every pair `(a, b)` admits `Q : GL (Fin 2) R` and `d : R` with
`(a  b) * Q = (d  0)` iff every pair `(a₀, a₁)` factors as `a₀ = c₀ * g`, `a₁ = c₁ * g` with
`s₀ * c₀ + s₁ * c₁ = 1`. -/
theorem gl_row_reduction_iff_mul_factor_unimodular :
    (∀ a b : R, ∃ (Q : GL (Fin 2) R) (d : R),
      _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then a else b) * Q.val =
        _root_.Matrix.of (fun _ j ↦ if j = 0 then d else 0)) ↔
      ∀ a₀ a₁ : R, ∃ g c₀ c₁ s₀ s₁ : R,
        a₀ = c₀ * g ∧ a₁ = c₁ * g ∧ s₀ * c₀ + s₁ * c₁ = 1 := by
  constructor
  · intro h a₀ a₁
    obtain ⟨Q, d, hQ⟩ := h a₀ a₁
    have hinv : _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then a₀ else a₁) =
        _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then d else 0) *
          (Q⁻¹ : GL (Fin 2) R).val := by
      rw [← hQ, _root_.Matrix.mul_assoc, ← _root_.Matrix.GeneralLinearGroup.coe_mul,
        mul_inv_cancel, _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.mul_one]
    have ha₀ : a₀ = (Q⁻¹ : GL (Fin 2) R).val 0 0 * d := by
      have h0 := congr_fun (congr_fun hinv 0) 0
      simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h0
    have ha₁ : a₁ = (Q⁻¹ : GL (Fin 2) R).val 0 1 * d := by
      have h1 := congr_fun (congr_fun hinv 0) 1
      simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h1
    have hmul : (Q⁻¹ : GL (Fin 2) R).val * Q.val = 1 := by
      rw [← _root_.Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        _root_.Matrix.GeneralLinearGroup.coe_one]
    have h00 : Q.val 0 0 * (Q⁻¹ : GL (Fin 2) R).val 0 0 +
        Q.val 1 0 * (Q⁻¹ : GL (Fin 2) R).val 0 1 = 1 := by
      have hdot := congr_fun (congr_fun hmul 0) 0
      simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.one_apply_eq] at hdot
      linear_combination hdot
    exact ⟨d, (Q⁻¹ : GL (Fin 2) R).val 0 0, (Q⁻¹ : GL (Fin 2) R).val 0 1, Q.val 0 0, Q.val 1 0,
      ha₀, ha₁, h00⟩
  · intro h a b
    obtain ⟨g, c₀, c₁, s₀, s₁, ha, hb, hs⟩ := h a b
    exact exists_gl_row_reduction_of_mul_factor_unimodular ha hb hs

/-- **Kaplansky's First Reduction**: every elementary divisor ring admits $1 \times 2$
$\mathrm{GL}_2(R)$-row reduction on arbitrary pairs `(a, b)`. -/
theorem IsElementaryDivisorRing.exists_gl_row_reduction (h : IsElementaryDivisorRing R)
    (a b : R) :
    ∃ (Q : GL (Fin 2) R) (d : R),
      _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then a else b) * Q.val =
        _root_.Matrix.of (fun _ j ↦ if j = 0 then d else 0) := by
  let A : _root_.Matrix (Fin 1) (Fin 2) R := _root_.Matrix.of fun _ j ↦ if j = 0 then a else b
  obtain ⟨P, Q, hdiag⟩ := h 1 2 A
  have hP : IsUnit (P.val 0 0) := by simpa [_root_.Matrix.det_fin_one] using P.det.isUnit
  let u : Rˣ := hP.unit
  refine ⟨Q, (u⁻¹ : Rˣ).1 * (P.val * A * Q.val) 0 0, ?_⟩
  have hmul : ∀ j, (P.val * A * Q.val) 0 j = (u : R) * (A * Q.val) 0 j := fun j ↦ by
    rw [_root_.Matrix.mul_assoc, _root_.Matrix.mul_apply, Fin.sum_univ_one]; rfl
  ext i j; fin_cases i; fin_cases j
  · simp only [_root_.Matrix.of_apply]
    change (A * Q.val) 0 0 = (u⁻¹ : Rˣ).1 * (P.val * A * Q.val) 0 0
    rw [hmul 0, ← mul_assoc, Units.inv_mul, one_mul]
  · simp only [_root_.Matrix.of_apply]
    change (A * Q.val) 0 1 = 0
    exact u.isUnit.mul_left_cancel
      (by rw [← hmul 1, hdiag.eq_zero_of_val_ne (by decide), mul_zero])

private lemma span_gcd_of_row_reduction {a b d : R} (Q : GL (Fin 2) R)
    (hQ : _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then a else b) * Q.val =
      _root_.Matrix.of (fun _ j ↦ if j = 0 then d else 0)) :
    Ideal.span {d} = Ideal.span {a, b} := by
  have hd_eq : a * Q.val 0 0 + b * Q.val 1 0 = d := by
    simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hQ 0) 0
  have hinv : _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then a else b) =
      _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then d else 0) *
        (Q⁻¹ : GL (Fin 2) R).val := by
    rw [← hQ, _root_.Matrix.mul_assoc, ← _root_.Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, _root_.Matrix.GeneralLinearGroup.coe_one, _root_.Matrix.mul_one]
  have ha_eq : a = d * (Q⁻¹ : GL (Fin 2) R).val 0 0 := by
    simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hinv 0) 0
  have hb_eq : b = d * (Q⁻¹ : GL (Fin 2) R).val 0 1 := by
    simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hinv 0) 1
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, ← hd_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton.mpr ⟨_, ha_eq⟩, Ideal.mem_span_singleton.mpr ⟨_, hb_eq⟩⟩

/-- Every elementary divisor ring is a Bézout ring. -/
theorem IsElementaryDivisorRing.isBezout (h : IsElementaryDivisorRing R) : IsBezout R := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  obtain ⟨Q, d, hQ⟩ := h.exists_gl_row_reduction a b
  rw [← span_gcd_of_row_reduction Q hQ]; infer_instance

/-- **Bézout Domains admit $\mathrm{GL}_2$-Row Reduction**: over any Bézout integral domain,
every pair `(a, b)` can be right-reduced by an explicit matrix in `GL (Fin 2) R`. -/
theorem exists_gl_row_reduction_of_isBezout_isDomain [IsDomain R] [IsBezout R] (a b : R) :
    ∃ (Q : GL (Fin 2) R) (d : R),
      _root_.Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then a else b) * Q.val =
        _root_.Matrix.of (fun _ j ↦ if j = 0 then d else 0) := by
  classical
  let d := IsBezout.gcd a b
  have hspan : Ideal.span {d} = Ideal.span {a, b} := IsBezout.span_gcd a b
  by_cases hd0 : d = 0
  · have ha0 : a = 0 := by
      have ha_mem : a ∈ Ideal.span {d} := by rw [hspan]; exact Ideal.subset_span (by simp)
      simpa [hd0] using Ideal.mem_span_singleton.mp ha_mem
    have hb0 : b = 0 := by
      have hb_mem : b ∈ Ideal.span {d} := by rw [hspan]; exact Ideal.subset_span (by simp)
      simpa [hd0] using Ideal.mem_span_singleton.mp hb_mem
    exact exists_gl_row_reduction_of_mul_factor_unimodular (g := 0) (c₀ := 1) (c₁ := 0)
      (s₀ := 1) (s₁ := 0) (by simp [ha0]) (by simp [hb0]) (by ring)
  · obtain ⟨c₀, hc₀⟩ := IsBezout.gcd_dvd_left a b
    obtain ⟨c₁, hc₁⟩ := IsBezout.gcd_dvd_right a b
    obtain ⟨s₀, s₁, hs⟩ := IsBezout.gcd_eq_sum a b
    have hdet1 : s₀ * c₀ + s₁ * c₁ = 1 := mul_right_cancel₀ hd0 <| by
      calc (s₀ * c₀ + s₁ * c₁) * d = s₀ * (d * c₀) + s₁ * (d * c₁) := by ring
        _ = s₀ * a + s₁ * b := by rw [← hc₀, ← hc₁]
        _ = 1 * d := by rw [hs, one_mul]
    exact exists_gl_row_reduction_of_mul_factor_unimodular
      (ha := hc₀.trans (mul_comm d c₀)) (hb := hc₁.trans (mul_comm d c₁)) hdet1

end KaplanskyTheory

end Ring

section KaplanskyPID

variable {R : Type*} [CommRing R]

private noncomputable def twoByTwoEmbedMat {n : ℕ} (Q : _root_.Matrix (Fin 2) (Fin 2) R)
    (j₀ j₁ : Fin n) : _root_.Matrix (Fin n) (Fin n) R :=
  _root_.Matrix.of fun a b ↦
    if a = j₀ then if b = j₀ then Q 0 0 else if b = j₁ then Q 0 1 else 0
    else if a = j₁ then if b = j₀ then Q 1 0 else if b = j₁ then Q 1 1 else 0
    else if a = b then 1 else 0

private lemma sum_univ_insert_two {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (j₀ j₁ : α) (h01 : j₀ ≠ j₁) (f : α → M) :
    ∑ c : α, f c =
      f j₀ + f j₁ + ∑ c ∈ Finset.univ.filter (fun t ↦ t ≠ j₀ ∧ t ≠ j₁), f c := by
  have hsplit : (Finset.univ : Finset α) = insert j₀ (insert j₁
      (Finset.univ.filter (fun t : α ↦ t ≠ j₀ ∧ t ≠ j₁))) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    tauto
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert (by simp [h01]), Finset.sum_insert (by simp), add_assoc]

private lemma twoByTwoEmbedMat_mul {n : ℕ} (Q₁ Q₂ : _root_.Matrix (Fin 2) (Fin 2) R)
    (j₀ j₁ : Fin n) (h01 : j₀ ≠ j₁) (hQ : Q₁ * Q₂ = 1) :
    twoByTwoEmbedMat Q₁ j₀ j₁ * twoByTwoEmbedMat Q₂ j₀ j₁ = 1 := by
  have hent (r s : Fin 2) : Q₁ r 0 * Q₂ 0 s + Q₁ r 1 * Q₂ 1 s = if r = s then 1 else 0 := by
    simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.one_apply] using
      congr_fun (congr_fun hQ r) s
  ext a b
  rw [_root_.Matrix.mul_apply, _root_.Matrix.one_apply, sum_univ_insert_two j₀ j₁ h01]
  by_cases ha0 : a = j₀
  · rw [Finset.sum_eq_zero fun c hc ↦ by
      obtain ⟨hc0, hc1⟩ := (Finset.mem_filter.mp hc).2; simp [twoByTwoEmbedMat, ha0, hc0, hc1],
      add_zero]
    by_cases hb0 : b = j₀
    · simpa [twoByTwoEmbedMat, ha0, hb0, h01.symm] using hent 0 0
    · by_cases hb1 : b = j₁
      · simpa [twoByTwoEmbedMat, ha0, hb1, h01, h01.symm] using hent 0 1
      · simp [twoByTwoEmbedMat, ha0, hb0, hb1, Ne.symm hb0]
  · by_cases ha1 : a = j₁
    · rw [Finset.sum_eq_zero fun c hc ↦ by
        obtain ⟨hc0, hc1⟩ := (Finset.mem_filter.mp hc).2; simp [twoByTwoEmbedMat, ha1, hc0, hc1],
        add_zero]
      by_cases hb0 : b = j₀
      · simpa [twoByTwoEmbedMat, ha1, hb0, h01.symm] using hent 1 0
      · by_cases hb1 : b = j₁
        · simpa [twoByTwoEmbedMat, ha1, hb1, h01.symm] using hent 1 1
        · simp [twoByTwoEmbedMat, ha1, hb0, hb1, Ne.symm hb1]
    · have hz0 : twoByTwoEmbedMat Q₁ j₀ j₁ a j₀ = 0 := by simp [twoByTwoEmbedMat, ha0, ha1]
      have hz1 : twoByTwoEmbedMat Q₁ j₀ j₁ a j₁ = 0 := by simp [twoByTwoEmbedMat, ha0, ha1]
      rw [hz0, hz1, zero_mul, zero_mul, zero_add, zero_add]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; rw [Finset.sum_eq_single a]
        · simp [twoByTwoEmbedMat, ha0, ha1]
        · intro c _ hca; simp [twoByTwoEmbedMat, ha0, ha1, hca.symm]
        · intro hna; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, ha1⟩) hna
      · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun c hc ↦ ?_
        obtain ⟨hc0, hc1⟩ := (Finset.mem_filter.mp hc).2
        by_cases hca : a = c
        · subst hca; simp [twoByTwoEmbedMat, hc0, hc1, hab]
        · simp [twoByTwoEmbedMat, ha0, ha1, hca]

private noncomputable def glFromTwoOne {n : ℕ} (Q : GL (Fin 2) R) (j₀ j₁ : Fin n)
    (h01 : j₀ ≠ j₁) : GL (Fin n) R :=
  _root_.Matrix.GeneralLinearGroup.mk'' (twoByTwoEmbedMat Q.val j₀ j₁)
    (_root_.Matrix.isUnit_det_of_right_inverse
      (twoByTwoEmbedMat_mul Q.val (Q⁻¹ : GL (Fin 2) R).val j₀ j₁ h01
        (by rw [← _root_.Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          _root_.Matrix.GeneralLinearGroup.coe_one])))

private lemma mul_glFromTwoOne_apply_col {m n : ℕ} (A : _root_.Matrix (Fin m) (Fin n) R)
    (Q : GL (Fin 2) R) (j₀ j₁ : Fin n) (h01 : j₀ ≠ j₁) (i : Fin m) :
    (A * (glFromTwoOne Q j₀ j₁ h01).val) i j₀ = A i j₀ * Q.val 0 0 + A i j₁ * Q.val 1 0 := by
  rw [_root_.Matrix.mul_apply, sum_univ_insert_two j₀ j₁ h01, Finset.sum_eq_zero fun c hc ↦ by
      obtain ⟨hc0, hc1⟩ := (Finset.mem_filter.mp hc).2
      simp [glFromTwoOne, twoByTwoEmbedMat, hc0, hc1], add_zero]
  simp [glFromTwoOne, twoByTwoEmbedMat, h01.symm]

private lemma glFromTwoOne_mul_apply_row {m n : ℕ} (Q : GL (Fin 2) R) (j₀ j₁ : Fin m)
    (h01 : j₀ ≠ j₁) (A : _root_.Matrix (Fin m) (Fin n) R) (j : Fin n) :
    ((glFromTwoOne Q j₀ j₁ h01).val * A) j₀ j = Q.val 0 0 * A j₀ j + Q.val 0 1 * A j₁ j := by
  rw [_root_.Matrix.mul_apply, sum_univ_insert_two j₀ j₁ h01, Finset.sum_eq_zero fun c hc ↦ by
      obtain ⟨hc0, hc1⟩ := (Finset.mem_filter.mp hc).2
      simp [glFromTwoOne, twoByTwoEmbedMat, hc0, hc1], add_zero]
  simp [glFromTwoOne, twoByTwoEmbedMat, h01.symm]

private lemma exists_gl_pivot_eq_gcd_of_col [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (A : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) R) (i : Fin (m + 1)) (hi : i ≠ 0) :
    ∃ P : GL (Fin (m + 1)) R,
      Ideal.span {(P.val * A) 0 0} = Ideal.span {A 0 0, A i 0} := by
  obtain ⟨Q, d, hQ⟩ := Ring.exists_gl_row_reduction_of_isBezout_isDomain (A 0 0) (A i 0)
  let QtGL : GL (Fin 2) R := _root_.Matrix.GeneralLinearGroup.mk'' Q.val.transpose
    (by rw [_root_.Matrix.det_transpose]; exact Q.det.isUnit)
  refine ⟨glFromTwoOne QtGL 0 i hi.symm, ?_⟩
  have h00 : ((glFromTwoOne QtGL 0 i hi.symm).val * A) 0 0 = d := by
    rw [glFromTwoOne_mul_apply_row]
    have h0 := congr_fun (congr_fun hQ 0) 0
    simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.of_apply, ↓reduceIte,
      Fin.reduceEq, QtGL, _root_.Matrix.GeneralLinearGroup.val_mk'',
      _root_.Matrix.transpose_apply] at h0 ⊢
    rw [mul_comm (Q.val 0 0), mul_comm (Q.val 1 0)]; exact h0
  rw [h00, Ring.span_gcd_of_row_reduction Q hQ]

private lemma exists_gl_pivot_eq_gcd_of_row [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (A : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) (hj : j ≠ 0) :
    ∃ Q : GL (Fin (n + 1)) R,
      Ideal.span {(A * Q.val) 0 0} = Ideal.span {A 0 0, A 0 j} := by
  obtain ⟨Q2, d, hQ⟩ := Ring.exists_gl_row_reduction_of_isBezout_isDomain (A 0 0) (A 0 j)
  refine ⟨glFromTwoOne Q2 0 j hj.symm, ?_⟩
  have h00 : (A * (glFromTwoOne Q2 0 j hj.symm).val) 0 0 = d := by
    rw [mul_glFromTwoOne_apply_col]
    simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hQ 0) 0
  rw [h00, Ring.span_gcd_of_row_reduction Q2 hQ]

private lemma exists_gl_pivot_dvd_all [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (A : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) R) :
    ∃ (P : GL (Fin (m + 1)) R) (Q : GL (Fin (n + 1)) R),
      ∀ i j, (P.val * A * Q.val) 0 0 ∣ (P.val * A * Q.val) i j := by
  -- Step 1: Handle the zero matrix and extract a Noetherian-maximal `(0, 0)` principal ideal.
  let S : Set (Ideal R) :=
    {I : Ideal R | ∃ (P : GL (Fin (m + 1)) R) (Q : GL (Fin (n + 1)) R),
      (P.val * A * Q.val) 0 0 ≠ 0 ∧ I = Ideal.span {(P.val * A * Q.val) 0 0}}
  by_cases hA0 : A = 0
  · exact ⟨1, 1, fun i j ↦ by subst hA0; simp⟩
  · obtain ⟨i₀, j₀, hij0⟩ : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hA0 (_root_.Matrix.ext hnone)
    have hS_ne : S.Nonempty := by
      let P0 := _root_.Matrix.GeneralLinearGroup.swap R 0 i₀
      let Q0 := _root_.Matrix.GeneralLinearGroup.swap R j₀ 0
      have h00 : (P0.val * A * Q0.val) 0 0 = A i₀ j₀ := by
        change (_root_.Matrix.swap R 0 i₀ * A * _root_.Matrix.swap R j₀ 0) 0 0 = A i₀ j₀
        rw [_root_.Matrix.mul_swap_apply_right, _root_.Matrix.swap_mul_apply_left]
      exact ⟨Ideal.span {(P0.val * A * Q0.val) 0 0}, P0, Q0, by rwa [h00], rfl⟩
    obtain ⟨M', ⟨P, Q, hPQ0, rfl⟩, hmax⟩ :=
      set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S hS_ne
    set B := P.val * A * Q.val
    -- Step 2: Show maximality forces `B 0 0` to divide any entry replaceable via `GL` ops.
    have hmax_dvd : ∀ (P1 : GL (Fin (m + 1)) R) (Q1 : GL (Fin (n + 1)) R) (x : R),
        Ideal.span {((P1 * P).val * A * (Q * Q1).val) 0 0} = Ideal.span {B 0 0, x} →
          B 0 0 ∣ x := fun P1 Q1 x hsp ↦ by
      have hne0 : ((P1 * P).val * A * (Q * Q1).val) 0 0 ≠ 0 := fun hz ↦ by
        rw [hz, Ideal.span_singleton_zero] at hsp
        exact hPQ0 (Ideal.mem_bot.mp (hsp ▸ Ideal.subset_span (by simp)))
      have hle : Ideal.span {B 0 0} ≤ Ideal.span {((P1 * P).val * A * (Q * Q1).val) 0 0} := by
        rw [hsp]; exact Ideal.span_mono (by simp)
      have heq : Ideal.span {B 0 0} = Ideal.span {((P1 * P).val * A * (Q * Q1).val) 0 0} := by
        by_contra hne; exact hmax _ ⟨P1 * P, Q * Q1, hne0, rfl⟩ (lt_of_le_of_ne hle hne)
      rw [hsp] at heq; exact Ideal.mem_span_singleton.mp (heq ▸ Ideal.subset_span (by simp))
    -- Step 3: Deduce divisibility in column `0` and row `0` by `2 × 2` Bézout reduction.
    have hcol : ∀ i' : Fin (m + 1), B 0 0 ∣ B i' 0 := fun i' ↦ by
      by_cases hi' : i' = 0; · subst hi'; exact dvd_rfl
      · obtain ⟨P1, hP1⟩ := exists_gl_pivot_eq_gcd_of_col B i' hi'
        exact hmax_dvd P1 1 (B i' 0) (by simpa [B, _root_.Matrix.mul_assoc] using hP1)
    have hrow : ∀ j' : Fin (n + 1), B 0 0 ∣ B 0 j' := fun j' ↦ by
      by_cases hj' : j' = 0; · subst hj'; exact dvd_rfl
      · obtain ⟨Q1, hQ1⟩ := exists_gl_pivot_eq_gcd_of_row B j' hj'
        exact hmax_dvd 1 Q1 (B 0 j') (by simpa [B, _root_.Matrix.mul_assoc] using hQ1)
    -- Step 4: Propagate divisibility to off-zero entries `(i, j)` via two transvections.
    refine ⟨P, Q, fun i j ↦ ?_⟩
    by_cases hi0 : i = 0; · subst hi0; exact hrow j
    · by_cases hj0 : j = 0; · subst hj0; exact hcol i
      · obtain ⟨c, hc⟩ := hcol i
        let E₁ : GL (Fin (m + 1)) R := _root_.Matrix.GeneralLinearGroup.transvection i 0 hi0 (-c)
        let B₁ := E₁.val * B
        have hB₁00 : B₁ 0 0 = B 0 0 :=
          _root_.Matrix.transvection_mul_apply_of_ne (i := i) (j := 0) 0 0 (Ne.symm hi0) (-c) B
        have hB₁0j : B₁ 0 j = B 0 j :=
          _root_.Matrix.transvection_mul_apply_of_ne (i := i) (j := 0) 0 j (Ne.symm hi0) (-c) B
        have hB₁i0 : B₁ i 0 = 0 := by
          change (_root_.Matrix.transvection i 0 (-c) * B) i 0 = 0
          rw [_root_.Matrix.transvection_mul_apply_same, hc]; ring
        have hB₁ij : B₁ i j = B i j + (-c) * B 0 j :=
          _root_.Matrix.transvection_mul_apply_same (i := i) (j := 0) j (-c) B
        let E₂ : GL (Fin (m + 1)) R :=
          _root_.Matrix.GeneralLinearGroup.transvection 0 i (Ne.symm hi0) 1
        let B₂ := E₂.val * B₁
        have hB₂00 : B₂ 0 0 = B 0 0 := by
          change (_root_.Matrix.transvection 0 i (1 : R) * B₁) 0 0 = B 0 0
          rw [_root_.Matrix.transvection_mul_apply_same, hB₁00, hB₁i0, mul_zero, add_zero]
        have hB₂0j : B₂ 0 j = B 0 j + B₁ i j := by
          change (_root_.Matrix.transvection 0 i (1 : R) * B₁) 0 j = B 0 j + B₁ i j
          rw [_root_.Matrix.transvection_mul_apply_same, hB₁0j, one_mul]
        obtain ⟨Q2, hQ2⟩ := exists_gl_pivot_eq_gcd_of_row B₂ j hj0
        have hdvd_0j : B 0 0 ∣ B₂ 0 j := by
          rw [hB₂00] at hQ2
          exact hmax_dvd (E₂ * E₁) Q2 (B₂ 0 j)
            (by simpa [B₂, B₁, B, _root_.Matrix.mul_assoc] using hQ2)
        have hdvd_B1ij : B 0 0 ∣ B₁ i j := by
          rw [show B₁ i j = B₂ 0 j - B 0 j by rw [hB₂0j]; ring]; exact dvd_sub hdvd_0j (hrow j)
        change B 0 0 ∣ B i j
        rw [show B i j = B₁ i j + c * B 0 j by rw [hB₁ij]; ring]
        exact dvd_add hdvd_B1ij (dvd_mul_of_dvd_right (hrow j) c)

private def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | i
    · fin_cases i; rfl
    · rfl
  right_inv x := Fin.cases rfl (fun _ ↦ rfl) x

private noncomputable def reindexBlockGL {m : ℕ}
    (M : _root_.Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R) (hM : IsUnit M.det) :
    GL (Fin (m + 1)) R :=
  _root_.Matrix.GeneralLinearGroup.reindex R (finOneSumEquiv m)
    (_root_.Matrix.GeneralLinearGroup.mk'' M hM)

private noncomputable def leftClearColGL {m : ℕ} (colQuot : Fin m → R) : GL (Fin (m + 1)) R :=
  reindexBlockGL
    (_root_.Matrix.fromBlocks (1 : _root_.Matrix (Fin 1) (Fin 1) R) 0
      (_root_.Matrix.of fun i _ ↦ -colQuot i) 1)
    (by rw [_root_.Matrix.det_fromBlocks_zero₁₂, _root_.Matrix.det_one, _root_.Matrix.det_one,
      mul_one]; exact isUnit_one)

private noncomputable def rightClearRowGL {n : ℕ} (rowQuot : Fin n → R) : GL (Fin (n + 1)) R :=
  reindexBlockGL
    (_root_.Matrix.fromBlocks (1 : _root_.Matrix (Fin 1) (Fin 1) R)
      (_root_.Matrix.of fun _ j ↦ -rowQuot j) 0 1)
    (by rw [_root_.Matrix.det_fromBlocks_zero₂₁, _root_.Matrix.det_one, _root_.Matrix.det_one,
      mul_one]; exact isUnit_one)

private lemma exists_gl_pivot_clear_row_col [IsDomain R] [IsPrincipalIdealRing R]
    {m n : ℕ} (A : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) R) :
    ∃ (P : GL (Fin (m + 1)) R) (Q : GL (Fin (n + 1)) R),
      (∀ i : Fin m, (P.val * A * Q.val) i.succ 0 = 0) ∧
      (∀ j : Fin n, (P.val * A * Q.val) 0 j.succ = 0) ∧
      (∀ (i : Fin m) (j : Fin n),
        (P.val * A * Q.val) 0 0 ∣ (P.val * A * Q.val) i.succ j.succ) := by
  -- Step 1: Obtain a global divisor pivot `B 0 0` via `exists_gl_pivot_dvd_all`.
  obtain ⟨P0, Q0, hdvd⟩ := exists_gl_pivot_dvd_all A
  set B := P0.val * A * Q0.val
  by_cases hB00 : B 0 0 = 0
  · have hB0 : B = 0 := _root_.Matrix.ext fun i j ↦ zero_dvd_iff.mp (hB00 ▸ hdvd i j)
    exact ⟨P0, Q0, fun i ↦ by simp [B, hB0], fun j ↦ by simp [B, hB0], fun i j ↦ by simp [B, hB0]⟩
  · -- Step 2: Build unitriangular elimination matrices `EL` and `ER` from quotients.
    let colQuot (i : Fin m) : R := (hdvd i.succ 0).choose
    have hcolQuot (i : Fin m) : B i.succ 0 = B 0 0 * colQuot i := (hdvd i.succ 0).choose_spec
    let rowQuot (j : Fin n) : R := (hdvd 0 j.succ).choose
    have hrowQuot (j : Fin n) : B 0 j.succ = B 0 0 * rowQuot j := (hdvd 0 j.succ).choose_spec
    let EL := leftClearColGL colQuot
    let ER := rightClearRowGL rowQuot
    have hEL00 : EL.val 0 0 = 1 := by
      simp [EL, leftClearColGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]
    have hEL0s (k : Fin m) : EL.val 0 k.succ = 0 := by
      simp [EL, leftClearColGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]
    have hELs0 (i : Fin m) : EL.val i.succ 0 = -colQuot i := by
      simp [EL, leftClearColGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]
    have hELss (i k : Fin m) : EL.val i.succ k.succ = if k = i then 1 else 0 := by
      simp [EL, leftClearColGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv,
        _root_.Matrix.one_apply, eq_comm]
    have hER00 : ER.val 0 0 = 1 := by
      simp [ER, rightClearRowGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]
    have hERs0 (k : Fin n) : ER.val k.succ 0 = 0 := by
      simp [ER, rightClearRowGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]
    have hER0s (j : Fin n) : ER.val 0 j.succ = -rowQuot j := by
      simp [ER, rightClearRowGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]
    have hERss (k j : Fin n) : ER.val k.succ j.succ = if k = j then 1 else 0 := by
      simp [ER, rightClearRowGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv,
        _root_.Matrix.one_apply]
    have hLB00 : (EL.val * B) 0 0 = B 0 0 := by
      rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ, hEL00, one_mul,
        Finset.sum_eq_zero fun x _ ↦ by simp [hEL0s], add_zero]
    have hprod : (EL * P0).val * A * (Q0 * ER).val = EL.val * B * ER.val := by
      simp [B, _root_.Matrix.mul_assoc]
    -- Step 3: Verify cleared column/row entries and preserved `B 0 0`-divisibility on minor.
    refine ⟨EL * P0, Q0 * ER, ?_, ?_, ?_⟩
    · intro i; rw [hprod, _root_.Matrix.mul_apply, Fin.sum_univ_succ]
      have hLB0 : (EL.val * B) i.succ 0 = 0 := by
        rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ]
        have hsum : ∑ x : Fin m, EL.val i.succ x.succ * B x.succ 0 = B i.succ 0 := by
          rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hELss, hxi]) (by simp)]
          simp [hELss]
        rw [hsum, hELs0 i, hcolQuot i]; ring
      rw [hLB0, zero_mul, Finset.sum_eq_zero fun x _ ↦ by simp [hERs0], add_zero]
    · intro j; rw [hprod, _root_.Matrix.mul_apply, Fin.sum_univ_succ]
      have hLBk (k : Fin n) : (EL.val * B) 0 k.succ = B 0 k.succ := by
        rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ, hEL00, one_mul,
          Finset.sum_eq_zero fun x _ ↦ by simp [hEL0s], add_zero]
      have hsum : ∑ x : Fin n, (EL.val * B) 0 x.succ * ER.val x.succ j.succ = B 0 j.succ := by
        rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hERss, hxj]) (by simp), hLBk j, hERss]
        simp
      rw [hLB00, hER0s j, hsum, hrowQuot j]; ring
    · intro i j; rw [hprod]
      have h00 : (EL.val * B * ER.val) 0 0 = B 0 0 := by
        rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ, hLB00, hER00, mul_one,
          Finset.sum_eq_zero fun x _ ↦ by simp [hERs0], add_zero]
      rw [h00, _root_.Matrix.mul_apply]
      have hLB_entry : ∀ r c, (EL.val * B) r c ∈ Ideal.span {B 0 0} := fun r c ↦ by
        rw [_root_.Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ ↦
          Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr (hdvd k c))
      exact Ideal.mem_span_singleton.mp
        (Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right _ _ (hLB_entry i.succ k))

private noncomputable def liftBlockGL {m : ℕ} (P : GL (Fin m) R) : GL (Fin (m + 1)) R :=
  reindexBlockGL
    (_root_.Matrix.fromBlocks (1 : _root_.Matrix (Fin 1) (Fin 1) R) 0 0 P.val)
    (by rw [_root_.Matrix.det_fromBlocks_zero₂₁, _root_.Matrix.det_one, one_mul]
        exact P.det.isUnit)

private lemma liftBlockGL_00 {m : ℕ} (P : GL (Fin m) R) : (liftBlockGL P).val 0 0 = 1 := by
  simp [liftBlockGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]

private lemma liftBlockGL_0s {m : ℕ} (P : GL (Fin m) R) (j : Fin m) :
    (liftBlockGL P).val 0 j.succ = 0 := by
  simp [liftBlockGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]

private lemma liftBlockGL_s0 {m : ℕ} (P : GL (Fin m) R) (i : Fin m) :
    (liftBlockGL P).val i.succ 0 = 0 := by
  simp [liftBlockGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]

private lemma liftBlockGL_ss {m : ℕ} (P : GL (Fin m) R) (i j : Fin m) :
    (liftBlockGL P).val i.succ j.succ = P.val i j := by
  simp [liftBlockGL, reindexBlockGL, _root_.Matrix.reindex_apply, finOneSumEquiv]

end KaplanskyPID

namespace IsPrincipalIdealRing

/-- **Kaplansky's Smith Normal Form Theorem for PIDs**: every principal ideal domain
(`IsDomain R`, `IsPrincipalIdealRing R`) is a Kaplansky elementary divisor ring. -/
theorem isElementaryDivisorRing {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Ring.IsElementaryDivisorRing R := by
  intro m; induction m with
  | zero => intro n A; exact Matrix.hasDiagonalReduction_of_zero_left A
  | succ m ih =>
    intro n A; cases n with
    | zero => exact Matrix.hasDiagonalReduction_of_zero_right A
    | succ n =>
      -- Step 1: Isolate pivot `C 0 0` dividing the lower-right `m × n` submatrix `Csub`.
      obtain ⟨P1, Q1, hcol, hrow, hdvd_all⟩ := exists_gl_pivot_clear_row_col A
      set C := P1.val * A * Q1.val
      let Csub : _root_.Matrix (Fin m) (Fin n) R := _root_.Matrix.of fun i j ↦ C i.succ j.succ
      -- Step 2: Reduce `Csub` inductively and lift `P2`, `Q2` into `GL (Fin (m + 1)) R`.
      obtain ⟨P2, Q2, hdiag2, hdiv2⟩ := ih n Csub
      let P2'' := liftBlockGL P2; let Q2'' := liftBlockGL Q2
      refine ⟨P2'' * P1, Q1 * Q2'', ?_⟩
      let D : _root_.Matrix (Fin (m + 1)) (Fin (n + 1)) R :=
        (P2'' * P1).val * A * (Q1 * Q2'').val
      have hD_eq : D = P2''.val * C * Q2''.val := by simp [D, C, _root_.Matrix.mul_assoc]
      have hPC00 : (P2''.val * C) 0 0 = C 0 0 := by
        rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ]; simp [P2'', liftBlockGL_00, liftBlockGL_0s]
      have hPCi0 (i : Fin m) : (P2''.val * C) i.succ 0 = 0 := by
        rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ]; simp [P2'', liftBlockGL_s0, hcol]
      have hD00 : D 0 0 = C 0 0 := by
        rw [hD_eq, _root_.Matrix.mul_apply, Fin.sum_univ_succ]
        simp [hPC00, Q2'', liftBlockGL_00, liftBlockGL_s0]
      have hD0_succ (j : Fin n) : D 0 j.succ = 0 := by
        rw [hD_eq, _root_.Matrix.mul_apply, Fin.sum_univ_succ]
        have hPC0k (k : Fin n) : (P2''.val * C) 0 k.succ = 0 := by
          rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ]
          simp [P2'', liftBlockGL_00, liftBlockGL_0s, hrow]
        simp [hPC00, hPC0k, Q2'', liftBlockGL_0s]
      have hD_succ_0 (i : Fin m) : D i.succ 0 = 0 := by
        rw [hD_eq, _root_.Matrix.mul_apply, Fin.sum_univ_succ]; simp [hPCi0 i, Q2'', liftBlockGL_s0]
      have hD_succ_succ (i : Fin m) (j : Fin n) : D i.succ j.succ =
        (P2.val * Csub * Q2.val) i j := by
        rw [hD_eq, _root_.Matrix.mul_apply, Fin.sum_univ_succ, hPCi0 i, zero_mul, zero_add,
          _root_.Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hPCik : (P2''.val * C) i.succ k.succ = (P2.val * Csub) i k := by
          rw [_root_.Matrix.mul_apply, Fin.sum_univ_succ, liftBlockGL_s0, zero_mul, zero_add,
            _root_.Matrix.mul_apply]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [liftBlockGL_ss]; rfl
        rw [hPCik, liftBlockGL_ss]
      -- Step 3: Verify diagonal shape and the divisibility chain starting at `D 0 0 ∣ D 1 1`.
      change Matrix.IsDiagonalMatrixWithDivisibility D
      rw [Matrix.isDiagonalMatrixWithDivisibility_iff]
      refine ⟨fun i j hij ↦ ?_, fun k h1 h2 ↦ ?_⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact absurd rfl hij
          · exact hD0_succ j'
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact hD_succ_0 i'
          · rw [hD_succ_succ]; exact hdiag2 i' j' (by simpa [Fin.val_succ] using hij)
      · cases k with
        | zero =>
          change D 0 0 ∣ D (⟨0, by omega⟩ : Fin m).succ (⟨0, by omega⟩ : Fin n).succ
          rw [hD00, hD_succ_succ]
          have hmem : ∀ r c, (P2.val * Csub * Q2.val) r c ∈ Ideal.span {C 0 0} := fun r c ↦ by
            rw [_root_.Matrix.mul_apply]
            refine Ideal.sum_mem _ fun y _ ↦ Ideal.mul_mem_right _ _ ?_
            rw [_root_.Matrix.mul_apply]
            exact Ideal.sum_mem _ fun x _ ↦ Ideal.mul_mem_left _ _
              (Ideal.mem_span_singleton.mpr (hdvd_all x y))
          exact Ideal.mem_span_singleton.mp (hmem _ _)
        | succ k' =>
          have hk1 : k' + 1 < m := Nat.succ_lt_succ_iff.mp h1
          have hk2 : k' + 1 < n := Nat.succ_lt_succ_iff.mp h2
          change D (⟨k', Nat.lt_of_succ_lt hk1⟩ : Fin m).succ
            (⟨k', Nat.lt_of_succ_lt hk2⟩ : Fin n).succ ∣
            D (⟨k' + 1, hk1⟩ : Fin m).succ (⟨k' + 1, hk2⟩ : Fin n).succ
          rw [hD_succ_succ, hD_succ_succ]; exact hdiv2 k' hk1 hk2

end IsPrincipalIdealRing

namespace RingEquiv

private theorem isElementaryDivisorRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : Ring.IsElementaryDivisorRing R) : Ring.IsElementaryDivisorRing S :=
  fun m n M ↦ by
  let Me : _root_.Matrix (Fin m) (Fin n) R := M.map e.symm
  obtain ⟨P, Q, hdiag, hdiv⟩ := h m n Me
  have hmap (a : Fin m) (b : Fin n) :
      ((_root_.Matrix.GeneralLinearGroup.mapEquiv (Fin m) e P).val * M *
        (_root_.Matrix.GeneralLinearGroup.mapEquiv (Fin n) e Q).val) a b =
        e ((P.val * Me * Q.val) a b) := by
    simp [_root_.Matrix.mul_apply, Me, map_sum, map_mul]
  refine ⟨_root_.Matrix.GeneralLinearGroup.mapEquiv (Fin m) e P,
    _root_.Matrix.GeneralLinearGroup.mapEquiv (Fin n) e Q,
    fun i j hij ↦ by rw [hmap, hdiag i j hij, map_zero],
    fun k h1 h2 ↦ by rw [hmap, hmap]; exact map_dvd e (hdiv k h1 h2)⟩

/-- Isomorphism invariance of `PaperLib.Ring.IsElementaryDivisorRing`. -/
theorem isElementaryDivisorRing_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.IsElementaryDivisorRing R ↔ Ring.IsElementaryDivisorRing S :=
  ⟨isElementaryDivisorRing_of_ringEquiv e, isElementaryDivisorRing_of_ringEquiv e.symm⟩

end RingEquiv

namespace Ring

/-- Every field is a Kaplansky elementary divisor ring. -/
theorem IsElementaryDivisorRing.of_field (K : Type*) [Field K] : IsElementaryDivisorRing K :=
  IsPrincipalIdealRing.isElementaryDivisorRing

end Ring

/-! ### 4. Non-Degenerate Positive and Negative Witnesses -/

namespace Ring

/-- Positive witness: `ℤ` is a Kaplansky elementary divisor ring. -/
theorem isElementaryDivisorRing_int : IsElementaryDivisorRing ℤ :=
  IsPrincipalIdealRing.isElementaryDivisorRing

/-- Positive witness: `ℚ[X]` is a Kaplansky elementary divisor ring. -/
theorem isElementaryDivisorRing_ratPoly : IsElementaryDivisorRing ℚ[X] :=
  IsPrincipalIdealRing.isElementaryDivisorRing

/-- Negative witness: in `ℤ[X]`, `Ideal.span {2, X}` is not principal, so `ℤ[X]` is not Bézout
and not an elementary divisor ring. -/
theorem not_isPrincipal_span_two_X_intPoly :
    ¬ (Ideal.span {(2 : ℤ[X]), Polynomial.X}).IsPrincipal := by
  rintro ⟨⟨p, hp⟩⟩
  have hI : Ideal.span {(2 : ℤ[X]), Polynomial.X} = Ideal.span {p} := hp
  have h2dvd : p ∣ (2 : ℤ[X]) := Ideal.mem_span_singleton.mp (hI ▸ Ideal.subset_span (by simp))
  have hXdvd : p ∣ (Polynomial.X : ℤ[X]) :=
    Ideal.mem_span_singleton.mp (hI ▸ Ideal.subset_span (by simp))
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (hI.symm ▸ Ideal.mem_span_singleton_self p)
  have hp_deg0 : p.natDegree = 0 := by
    obtain ⟨q, hq⟩ := h2dvd
    have hp0 : p ≠ 0 := fun hpz ↦ by rw [hpz, zero_mul] at hq; norm_num at hq
    have hq0 : q ≠ 0 := fun hqz ↦ by rw [hqz, mul_zero] at hq; norm_num at hq
    have h2deg : (2 : ℤ[X]).natDegree = 0 := by
      rw [← map_ofNat (Polynomial.C : ℤ →+* ℤ[X]) 2, Polynomial.natDegree_C]
    have hnd := Polynomial.natDegree_mul hp0 hq0; rw [← hq, h2deg] at hnd; omega
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hp_deg0
  have hc_dvd_1 : c ∣ 1 := by
    obtain ⟨q, hq⟩ :=
      hXdvd; exact ⟨q.coeff 1, by simpa using congrArg (fun f : ℤ[X] ↦ f.coeff 1) hq⟩
  have hunit_c : c = 1 ∨ c = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hc_dvd_1)
  have heval0 := congrArg (fun f : ℤ[X] ↦ f.eval 0) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    mul_zero, add_zero, Polynomial.eval_C] at heval0
  have h2dvd_c : (2 : ℤ) ∣ c := ⟨a.eval 0, by rw [← heval0, mul_comm]⟩
  rcases hunit_c with rfl | rfl <;> omega

/-- Negative witness: `ℤ[X]` is not a Bézout ring. -/
theorem not_isBezout_intPoly : ¬ IsBezout ℤ[X] := fun _ ↦
  not_isPrincipal_span_two_X_intPoly (IsBezout.span_pair_isPrincipal (2 : ℤ[X]) Polynomial.X)

/-- Negative witness: `ℤ[X]` is not a Kaplansky elementary divisor ring. -/
theorem not_isElementaryDivisorRing_intPoly : ¬ IsElementaryDivisorRing ℤ[X] := fun h ↦
  not_isBezout_intPoly h.isBezout

end Ring

namespace QuadraticAlgebra

/-- Positive witness: $\mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ is a non-Euclidean Kaplansky
elementary divisor ring. -/
theorem isElementaryDivisorRing_neg_nineteen :
    Ring.IsElementaryDivisorRing (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) ∧
      IsEmpty { hED : _root_.EuclideanDomain (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) //
        hED.toCommRing =
          (inferInstance : CommRing (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0))) } :=
  have : IsPrincipalIdealRing (𝓞 (_root_.QuadraticAlgebra ℚ (-19) 0)) :=
    ringOfIntegers_neg_nineteen_isPID_and_notEuclidean.1
  ⟨IsPrincipalIdealRing.isElementaryDivisorRing,
    ringOfIntegers_neg_nineteen_isPID_and_notEuclidean.2.1⟩

end QuadraticAlgebra

namespace Matrix

/-- Explicit $2 \times 2$ integer matrix Smith reduction witness reducing
$\begin{pmatrix} 2 & 4 \\ 6 & 18 \end{pmatrix}$ to $\mathrm{diag}(2, 6)$ with $2 \mid 6$. -/
theorem smithReduction_twoFourSixEighteen_int :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
      _root_.Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 else 4) else (if j = 0 then 6 else 18)
    let D : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
      _root_.Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 6)
    HasDiagonalReduction A ∧ ∃ (P Q : GL (Fin 2) ℤ), P.val * A * Q.val = D ∧
      IsDiagonalMatrixWithDivisibility D := by
  dsimp only
  let A : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
    _root_.Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else 4) else (if j = 0 then 6 else 18)
  let D : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
    _root_.Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 6)
  let Pmat : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
    _root_.Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then -3 else 1)
  let Qmat : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
    _root_.Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else -2) else (if j = 0 then 0 else 1)
  let P : GL (Fin 2) ℤ :=
    _root_.Matrix.GeneralLinearGroup.mk'' Pmat (by rw [_root_.Matrix.det_fin_two]; norm_num [Pmat])
  let Q : GL (Fin 2) ℤ :=
    _root_.Matrix.GeneralLinearGroup.mk'' Qmat (by rw [_root_.Matrix.det_fin_two]; norm_num [Qmat])
  have hprod : P.val * A * Q.val = D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, D, P, Q, Pmat, Qmat, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : IsDiagonalMatrixWithDivisibility D := by
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D], fun k h1 h2 ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    norm_num [D]
  exact ⟨⟨P, Q, hprod ▸ hdiag⟩, P, Q, hprod, hdiag⟩

end Matrix

end PaperLib
