/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra

/-!
# Derivation Lie Algebras of Nonassociative Algebras

Realization of the Lie algebra of `R`-linear derivations of a (not necessarily unital or
associative) nonassociative algebra `A` over a commutative ring `R` as a Lie subalgebra of
`Module.End R A` under the commutator bracket. All results are proved unconditionally under
standard Lean axioms (`propext`, `Quot.sound`).

## Main declarations

- `PaperLib.NonAssocAlg.derivationLieAlgebra`: the Lie subalgebra `Der_R(A)` of `Module.End R A`
  consisting of `R`-linear endomorphisms satisfying `D (x * y) = D x * y + x * D y`.
- `PaperLib.NonAssocAlg.mem_derivationLieAlgebra`: membership characterization for
  `PaperLib.NonAssocAlg.derivationLieAlgebra`.
- `PaperLib.NonAssocAlg.derivationLieAlgebra.leibniz`,
  `PaperLib.NonAssocAlg.derivationLieAlgebra.ext`,
  `PaperLib.NonAssocAlg.derivationLieAlgebra.coe_bracket_apply`,
  `PaperLib.NonAssocAlg.derivationLieAlgebra.apply_one_eq_zero`: Leibniz rule, pointwise
  extensionality, commutator bracket evaluation, and annihilation of `1` in unital nonassociative
  algebras.

## References

- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Academic Press, 1966.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972,
  DOI `10.1007/978-1-4612-6398-2`.
-/

public section

namespace PaperLib.NonAssocAlg

universe u v

section DerivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra `Der_R(A)` of `R`-linear derivations of a (not necessarily unital or
associative) ring `A`, realized as a Lie subalgebra of `Module.End R A` under the commutator
bracket. -/
def derivationLieAlgebra (R : Type u) (A : Type v) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    LieSubalgebra R (Module.End R A) where
  carrier := {D | ∀ x y : A, D (x * y) = D x * y + x * D y}
  zero_mem' x y := by simp
  add_mem' hD hE x y := by
    simp only [LinearMap.add_apply, hD x y, hE x y, add_mul, mul_add]
    abel
  smul_mem' r _ hD x y := by
    simp only [LinearMap.smul_apply, hD x y, smul_add, smul_mul_assoc, mul_smul_comm]
  lie_mem' hD hE x y := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, hE x y, hD x y, map_add,
      hD _ y, hD x _, hE _ y, hE x _, sub_mul, mul_sub]
    abel

/-- Membership characterization for `PaperLib.NonAssocAlg.derivationLieAlgebra R A`. -/
theorem mem_derivationLieAlgebra {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {D : Module.End R A} :
    D ∈ derivationLieAlgebra R A ↔ ∀ x y : A, D (x * y) = D x * y + x * D y :=
  Iff.rfl

namespace derivationLieAlgebra

/-- Every derivation `D : derivationLieAlgebra R A` satisfies the Leibniz rule
`D (x * y) = D x * y + x * D y`. -/
theorem leibniz {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (D : derivationLieAlgebra R A) (x y : A) :
    (D : Module.End R A) (x * y) = (D : Module.End R A) x * y + x * (D : Module.End R A) y :=
  D.2 x y

/-- Pointwise extensionality for derivations in `PaperLib.NonAssocAlg.derivationLieAlgebra R A`. -/
@[ext] theorem ext {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {D E : derivationLieAlgebra R A}
    (h : ∀ x : A, (D : Module.End R A) x = (E : Module.End R A) x) : D = E :=
  Subtype.ext (LinearMap.ext h)

/-- Pointwise evaluation of the Lie bracket `⁅D, E⁆` in `derivationLieAlgebra R A`. -/
theorem coe_bracket_apply {R : Type u} {A : Type v} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (D E : derivationLieAlgebra R A) (x : A) :
    ((⁅D, E⁆ : derivationLieAlgebra R A) : Module.End R A) x =
      (D : Module.End R A) ((E : Module.End R A) x) -
        (E : Module.End R A) ((D : Module.End R A) x) :=
  rfl

/-- Every `R`-linear derivation of a unital nonassociative algebra vanishes at `1`. -/
@[simp] theorem apply_one_eq_zero {R : Type u} {A : Type v} [CommRing R] [NonAssocRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (D : derivationLieAlgebra R A) :
    (D : Module.End R A) 1 = 0 := by
  have h := leibniz D 1 1
  simp only [mul_one, one_mul] at h
  exact left_eq_add.mp h

end derivationLieAlgebra

end DerivationLieAlgebra

end PaperLib.NonAssocAlg

end
