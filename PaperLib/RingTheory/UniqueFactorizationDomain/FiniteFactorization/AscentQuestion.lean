module

public import PaperLib.Algebra.MonoidFactorization.FiniteFactorization
public import PaperLib.RingTheory.UniqueFactorizationDomain.FiniteFactorization.MonoidAlgebra

/-!
# Open Ascent Questions for Finite Factorization Monoid Algebras and Puiseux Algebras

Formalizes the open finite factorization domain (FFD) ascent questions for monoid algebras over
fields and Puiseux algebras (Kim 2001; Gotti 2022, Question 4.9), together with conditional domain
ascent reductions, unconditional affine base cases, and hypothesis-sharpness results.

## Main definitions

- `PaperLib.FiniteFactorization.MonoidAlgebraFFDOpenQuestion`: open question asking whether `K[S]`
  is an FFD for every field `K` and every reduced cancellative torsion-free finite factorization
  monoid `S`.
- `PaperLib.FiniteFactorization.PuiseuxAlgebraFFDOpenQuestion`: Puiseux specialization asking
  whether `K[S]` is an FFD for every field `K` and every finite factorization Puiseux monoid
  `S ≤ ℚ≥0`.

## Main results

- `PaperLib.FiniteFactorization.puiseuxAlgebraFFDOpenQuestion_of_monoidAlgebraFFDOpenQuestion` and
  `PaperLib.FiniteFactorization.domain_monoidAlgebra_ffd_of_monoidAlgebraFFDOpenQuestion`:
  conditional reductions to `MonoidAlgebraFFDOpenQuestion` via Kim's fraction-field ascent theorem.
- `PaperLib.FiniteFactorization.isFiniteFactorizationMonoid_puiseux_affine`,
  `PaperLib.FiniteFactorization.not_isFiniteFactorizationMonoid_field_nnrat`, and the
  hypothesis-sharpness theorems for non-FFM exponent monoids and non-FFD coefficient domains.

## References

- H. Kim, *Factorization in monoid domains*, Comm. Algebra 29 (2001), 1853–1870.
- F. Gotti, *On semigroup algebras with rational exponents*, Comm. Algebra 50 (2022), 3–18.
-/

public section

open scoped NNRat

namespace PaperLib.FiniteFactorization

universe u v

/-- Open question (Kim 2001): if `K` is an arbitrary field and `S` is a reduced cancellative
torsion-free finite factorization additive monoid, must the monoid algebra `AddMonoidAlgebra K S`
be a finite factorization domain? -/
@[expose]
def MonoidAlgebraFFDOpenQuestion : Prop :=
  ∀ (K : Type u) (S : Type v) [Field K] [AddCommMonoid S] [IsCancelAdd S] [HasUniqueDiv S]
    [Subsingleton (AddUnits S)] [IsFiniteFactorizationAddMonoid S],
    IsFiniteFactorizationMonoid (AddMonoidAlgebra K S)

/-- Unfolding equation for `MonoidAlgebraFFDOpenQuestion`. -/
theorem monoidAlgebraFFDOpenQuestion_def :
    MonoidAlgebraFFDOpenQuestion.{u, v} =
      (∀ (K : Type u) (S : Type v) [Field K] [AddCommMonoid S] [IsCancelAdd S] [HasUniqueDiv S]
        [Subsingleton (AddUnits S)] [IsFiniteFactorizationAddMonoid S],
        IsFiniteFactorizationMonoid (AddMonoidAlgebra K S)) := by
  rfl

/-- Open question for Puiseux algebras (Gotti 2022, Question 4.9): if `K` is an arbitrary field
and `S ≤ ℚ≥0` is a finite factorization Puiseux monoid, must the Puiseux algebra
`AddMonoidAlgebra K S` be a finite factorization domain? -/
@[expose]
def PuiseuxAlgebraFFDOpenQuestion : Prop :=
  ∀ (K : Type u) [Field K] (S : AddSubmonoid ℚ≥0) [IsFiniteFactorizationAddMonoid S],
    IsFiniteFactorizationMonoid (AddMonoidAlgebra K S)

/-- Unfolding equation for `PuiseuxAlgebraFFDOpenQuestion`. -/
theorem puiseuxAlgebraFFDOpenQuestion_def :
    PuiseuxAlgebraFFDOpenQuestion.{u} =
      (∀ (K : Type u) [Field K] (S : AddSubmonoid ℚ≥0) [IsFiniteFactorizationAddMonoid S],
        IsFiniteFactorizationMonoid (AddMonoidAlgebra K S)) := by
  rfl

/-- Every Puiseux monoid `S ≤ ℚ≥0` is reduced, i.e., its only additive unit is `0`. -/
instance instSubsingletonAddUnitsPuiseux (S : AddSubmonoid ℚ≥0) :
    Subsingleton (AddUnits S) :=
  (AddCommMonoid.subsingleton_addUnits_iff S).mpr fun _ _ hab ↦
    Subtype.ext (add_eq_zero.mp (congrArg Subtype.val hab)).1

/-- An affirmative answer to `MonoidAlgebraFFDOpenQuestion` implies
`PuiseuxAlgebraFFDOpenQuestion`. -/
theorem puiseuxAlgebraFFDOpenQuestion_of_monoidAlgebraFFDOpenQuestion
    (hQ : MonoidAlgebraFFDOpenQuestion.{u, 0}) :
    PuiseuxAlgebraFFDOpenQuestion.{u} :=
  fun K _ S _ ↦ hQ K S

/-- Conditionally on `MonoidAlgebraFFDOpenQuestion`, for every finite factorization domain `D`
whose fraction field lies in `Type u` and every reduced cancellative torsion-free finite
factorization monoid `S : Type v`, the monoid domain `AddMonoidAlgebra D S` is a finite
factorization domain. -/
theorem domain_monoidAlgebra_ffd_of_monoidAlgebraFFDOpenQuestion
    (hQ : MonoidAlgebraFFDOpenQuestion.{u, v})
    {D : Type*} {K : Type u} {S : Type v} [CommRing D] [IsDomain D] [IsFiniteFactorizationMonoid D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    [AddCommMonoid S] [IsCancelAdd S] [HasUniqueDiv S] [Subsingleton (AddUnits S)]
    [IsFiniteFactorizationAddMonoid S] :
    IsFiniteFactorizationMonoid (AddMonoidAlgebra D S) := by
  have _ : IsFiniteFactorizationMonoid (AddMonoidAlgebra K S) := hQ K S
  exact PaperLib.AddMonoidAlgebra.isFiniteFactorizationMonoid_of_fractionRing (K := K)

/-- Unconditional affine base case for Puiseux algebras: if `S ≤ ℚ≥0` is a finitely generated
Puiseux monoid (equivalently, an affine monoid `[IsAffineAddMonoid S]`, since every submonoid of
`ℚ≥0` is cancellative, torsion-free, and reduced) and `D` is any finite factorization domain,
then `AddMonoidAlgebra D S` is a finite factorization domain. -/
theorem isFiniteFactorizationMonoid_puiseux_affine
    {D : Type*} [CommRing D] [IsDomain D] [IsFiniteFactorizationMonoid D]
    (S : AddSubmonoid ℚ≥0) [IsAffineAddMonoid S] :
    IsFiniteFactorizationMonoid (AddMonoidAlgebra D S) :=
  PaperLib.AddMonoidAlgebra.isFiniteFactorizationMonoid_of_isAffineAddMonoid

/-- Hypothesis-sharpness: if `S` fails to be an additive finite factorization monoid, then
`AddMonoidAlgebra D S` cannot be a finite factorization domain for any integral domain `D`. -/
theorem not_isFiniteFactorizationMonoid_of_not_isFiniteFactorizationAddMonoid
    (D : Type*) {S : Type*} [CommRing D] [IsDomain D]
    [AddCommMonoid S] [IsCancelAdd S] [HasUniqueDiv S]
    (hS : ¬ IsFiniteFactorizationAddMonoid S) :
    ¬ IsFiniteFactorizationMonoid (AddMonoidAlgebra D S) := fun hFFD ↦
  hS (PaperLib.AddMonoidAlgebra.isFiniteFactorizationAddMonoid_of_monoidAlgebra hFFD)

/-- Hypothesis-sharpness: if `D` fails to be a finite factorization domain, then
`AddMonoidAlgebra D S` cannot be a finite factorization domain. -/
theorem not_isFiniteFactorizationMonoid_of_not_isFiniteFactorizationMonoid_coeff
    {D : Type*} (S : Type*) [CommRing D] [IsDomain D]
    [AddCommMonoid S] [IsCancelAdd S] [HasUniqueDiv S]
    (hD : ¬ IsFiniteFactorizationMonoid D) :
    ¬ IsFiniteFactorizationMonoid (AddMonoidAlgebra D S) := fun hFFD ↦
  hD (PaperLib.AddMonoidAlgebra.isFiniteFactorizationMonoid_coeff_of_monoidAlgebra hFFD)

/-- Sharpness witness over an arbitrary field `K`: `AddMonoidAlgebra K ℚ≥0` is never a finite
factorization domain, because `ℚ≥0` is reduced, cancellative, and torsion-free, yet not an additive
finite factorization monoid. -/
theorem not_isFiniteFactorizationMonoid_field_nnrat (K : Type*) [Field K] :
    ¬ IsFiniteFactorizationMonoid (AddMonoidAlgebra K ℚ≥0) :=
  not_isFiniteFactorizationMonoid_of_not_isFiniteFactorizationAddMonoid K
    NNRat.not_isFiniteFactorizationAddMonoid

end PaperLib.FiniteFactorization
