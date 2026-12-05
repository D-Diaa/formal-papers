module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $A_3$-Associative, Anti-Flexible, and Admissible Poisson Algebras

This module defines the algebraic property mixins `PaperLib.A3Associative.IsA3Associative`,
`PaperLib.A3Associative.IsAntiFlexible`, and `PaperLib.A3Associative.IsAdmissiblePoisson` on
`NonUnitalNonAssocRing`, develops their basic inclusion and collapse theorems (associative rings
are admissible $A_3$-associative; admissible Poisson rings with injective multiplication by `3` are
$A_3$-associative; every $A_3$-associative ring is Lie-admissible via
`PaperLib.A3Associative.IsA3Associative.toLieAdmissibleRing` and
`PaperLib.A3Associative.CommutatorLie`; anti-flexible left or right pre-Lie $A_3$-associative rings
collapse to associative rings), establishes closure under non-unital subalgebras and surjective
homomorphisms, and constructs concrete two-dimensional positive and negative witnesses with explicit
bases and finite freeness.

## Main declarations

- `PaperLib.A3Associative.IsA3Associative`, `PaperLib.A3Associative.isA3Associative_iff`,
  `PaperLib.A3Associative.instIsA3AssociativeOfNonUnitalRing`: cyclic associator vanishing
  `(x, y, z) + (y, z, x) + (z, x, y) = 0`.
- `PaperLib.A3Associative.IsAntiFlexible`, `PaperLib.A3Associative.isAntiFlexible_iff`,
  `PaperLib.A3Associative.associator_add_swap_eq_zero`,
  `PaperLib.A3Associative.instIsAntiFlexibleOfNonUnitalRing`: anti-flexibility `(x, z, y) = -(y, z,
  x)`.
- `PaperLib.A3Associative.IsAdmissiblePoisson`, `PaperLib.A3Associative.isAdmissiblePoisson_iff`,
  `PaperLib.A3Associative.instIsAdmissiblePoissonOfNonUnitalCommRing`: admissible Poisson identity
  on `NonUnitalNonAssocRing`.
- `PaperLib.A3Associative.leftMul`, `PaperLib.A3Associative.rightMul`: bundled left and right
  multiplication endomorphisms `A →ₗ[R] Module.End R A`.
- `PaperLib.A3Associative.isA3Associative_of_isAdmissiblePoisson`,
  `PaperLib.A3Associative.isA3Associative_of_isAdmissiblePoisson_invertible`,
  `PaperLib.A3Associative.isA3Associative_of_isAdmissiblePoisson_torsionFree`: passage from
  admissible Poisson algebras to $A_3$-associative algebras.
- `PaperLib.A3Associative.IsA3Associative.commutator_jacobi`,
  `PaperLib.A3Associative.IsA3Associative.toLieAdmissibleRing`,
  `PaperLib.A3Associative.IsA3Associative.toLieAdmissibleAlgebra`,
  `PaperLib.A3Associative.CommutatorLie`, `PaperLib.A3Associative.toCommutatorLie`:
  Lie-admissibility of $A_3$-associative rings and algebras.
- `PaperLib.A3Associative.IsA3Associative.associator_eq_zero_of_leftPreLie`,
  `PaperLib.A3Associative.IsA3Associative.toNonUnitalRingOfLeftPreLie`,
  `PaperLib.A3Associative.IsA3Associative.associator_eq_zero_of_rightPreLie`,
  `PaperLib.A3Associative.IsA3Associative.toNonUnitalRingOfRightPreLie`: collapse of admissible
  $A_3$-associative pre-Lie rings to associative rings.
- `PaperLib.A3Associative.IsA3Associative.nonUnitalSubalgebra`,
  `PaperLib.A3Associative.IsAntiFlexible.nonUnitalSubalgebra`,
  `PaperLib.A3Associative.isA3Associative_of_surjective`,
  `PaperLib.A3Associative.isAntiFlexible_of_surjective`: closure under subalgebras and surjections.
- `PaperLib.A3Associative.AdmissibleEx213`, `PaperLib.A3Associative.NonAbelianLie2D`,
  `PaperLib.A3Associative.NonA3Witness`, `PaperLib.A3Associative.A3NotAntiFlexibleWitness`:
  two-dimensional positive and negative witnesses over `[CommRing R]` and `ℚ`.
-/

public section

namespace PaperLib.A3Associative

/-! ### Property Mixins -/

/-- A non-unital non-associative ring `A` is *$A_3$-associative* if its associator sums to zero
over the cyclic permutations of three elements: `(x, y, z) + (y, z, x) + (z, x, y) = 0`. -/
class IsA3Associative (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- Cyclic vanishing of the associator: `(x, y, z) + (y, z, x) + (z, x, y) = 0`. -/
  a3_assoc (x y z : A) : associator x y z + associator y z x + associator z x y = 0

/-- Characterization of `IsA3Associative` in expanded product form. -/
@[grind =]
theorem isA3Associative_iff {A : Type*} [NonUnitalNonAssocRing A] :
    IsA3Associative A ↔
      ∀ x y z : A,
        (x * y) * z + (y * z) * x + (z * x) * y =
          x * (y * z) + y * (z * x) + z * (x * y) where
  mp h x y z := by
    have ha := h.a3_assoc x y z
    simp only [associator_apply] at ha
    exact sub_eq_zero.mp (by rw [← ha]; abel)
  mpr h := ⟨fun x y z ↦ by
    have hx := sub_eq_zero.mpr (h x y z)
    simp only [associator_apply]
    rw [← hx]
    abel⟩

/-- Every associative non-unital ring is $A_3$-associative. -/
instance (priority := 100) instIsA3AssociativeOfNonUnitalRing {A : Type*} [NonUnitalRing A] :
    IsA3Associative A where
  a3_assoc x y z := by simp

/-- A non-unital non-associative ring `A` is *anti-flexible* if its associator changes sign when
swapping its outer arguments: `(x, z, y) = -(y, z, x)`. -/
class IsAntiFlexible (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- Outer skew-symmetry of the associator: `(x, z, y) = -(y, z, x)`. -/
  anti_flexible (x y z : A) : associator x z y = -associator y z x

/-- Characterization of `IsAntiFlexible` in expanded product form. -/
@[grind =]
theorem isAntiFlexible_iff {A : Type*} [NonUnitalNonAssocRing A] :
    IsAntiFlexible A ↔
      ∀ x y z : A, (x * z) * y - x * (z * y) = y * (z * x) - (y * z) * x where
  mp h x y z := by
    have ha := h.anti_flexible x y z
    simp only [associator_apply, neg_sub] at ha
    exact ha
  mpr h := ⟨fun x y z ↦ by
    simp only [associator_apply, neg_sub]
    exact h x y z⟩

/-- In an anti-flexible ring, swapping outer arguments of the associator sums to zero:
`(x, z, y) + (y, z, x) = 0`. -/
theorem associator_add_swap_eq_zero {A : Type*} [NonUnitalNonAssocRing A] [IsAntiFlexible A]
    (x y z : A) : associator x z y + associator y z x = 0 := by
  rw [IsAntiFlexible.anti_flexible x y z, neg_add_cancel]

/-- Every associative non-unital ring is anti-flexible. -/
instance (priority := 100) instIsAntiFlexibleOfNonUnitalRing {A : Type*} [NonUnitalRing A] :
    IsAntiFlexible A where
  anti_flexible x y z := by simp

/-- A non-unital non-associative ring `A` is *admissible Poisson* if for all `x, y, z : A`,
`3 • ((x * y) * z) = 3 • (x * (y * z)) + (x * z) * y + (y * z) * x - (y * x) * z - (z * x) * y`. -/
class IsAdmissiblePoisson (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- Defining identity for admissible Poisson rings. -/
  admissible_poisson (x y z : A) :
    3 • ((x * y) * z) =
      3 • (x * (y * z)) + (x * z) * y + (y * z) * x - (y * x) * z - (z * x) * y

/-- Characterization of `IsAdmissiblePoisson`. -/
@[grind =]
theorem isAdmissiblePoisson_iff {A : Type*} [NonUnitalNonAssocRing A] :
    IsAdmissiblePoisson A ↔
      ∀ x y z : A,
        3 • ((x * y) * z) =
          3 • (x * (y * z)) + (x * z) * y + (y * z) * x - (y * x) * z - (z * x) * y :=
  ⟨fun h ↦ h.admissible_poisson, fun h ↦ ⟨h⟩⟩

/-- Every commutative associative non-unital ring is admissible Poisson. -/
instance (priority := 100) instIsAdmissiblePoissonOfNonUnitalCommRing {A : Type*}
    [NonUnitalCommRing A] : IsAdmissiblePoisson A where
  admissible_poisson x y z := by
    have h1 : (x * y) * z = x * (y * z) := mul_assoc x y z
    have h2 : (x * z) * y = (y * x) * z := by rw [mul_comm (x * z) y, mul_assoc]
    have h3 : (y * z) * x = (z * x) * y := by
      rw [mul_comm y z, mul_assoc z y x, mul_comm y x, mul_assoc]
    rw [h1, h2, h3]
    abel

/-! ### Left and Right Multiplication Endomorphisms -/

section MulOperators
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left multiplication endomorphism `L(x)(y) = x * y` as an `R`-linear map
`A →ₗ[R] Module.End R A`. -/
@[expose] def leftMul : A →ₗ[R] Module.End R A := LinearMap.mul R A

/-- Right multiplication endomorphism `R(x)(y) = y * x` as an `R`-linear map
`A →ₗ[R] Module.End R A`. -/
@[expose] def rightMul : A →ₗ[R] Module.End R A := (LinearMap.mul R A).flip

/-- Definitional formula for `A3Associative.leftMul`. -/
theorem leftMul_def : leftMul R A = LinearMap.mul R A := rfl

/-- Definitional formula for `A3Associative.rightMul`. -/
theorem rightMul_def : rightMul R A = (LinearMap.mul R A).flip := rfl

variable {R A}

/-- Evaluation of `A3Associative.leftMul`: `leftMul R A x y = x * y`. -/
@[simp, grind =] theorem leftMul_apply (x y : A) : leftMul R A x y = x * y := rfl

/-- Evaluation of `A3Associative.rightMul`: `rightMul R A x y = y * x`. -/
@[simp, grind =] theorem rightMul_apply (x y : A) : rightMul R A x y = y * x := rfl

/-- Left multiplication by `0` vanishes. -/
@[grind =] theorem leftMul_zero : leftMul R A 0 = 0 := map_zero (leftMul R A)

/-- Left multiplication preserves addition. -/
@[grind =] theorem leftMul_add (x y : A) :
    leftMul R A (x + y) = leftMul R A x + leftMul R A y := map_add (leftMul R A) x y

/-- Left multiplication commutes with scalar multiplication. -/
@[grind =] theorem leftMul_smul (r : R) (x : A) :
    leftMul R A (r • x) = r • leftMul R A x := map_smul (leftMul R A) r x

/-- Right multiplication by `0` vanishes. -/
@[grind =] theorem rightMul_zero : rightMul R A 0 = 0 := map_zero (rightMul R A)

/-- Right multiplication preserves addition. -/
@[grind =] theorem rightMul_add (x y : A) :
    rightMul R A (x + y) = rightMul R A x + rightMul R A y := map_add (rightMul R A) x y

/-- Right multiplication commutes with scalar multiplication. -/
@[grind =] theorem rightMul_smul (r : R) (x : A) :
    rightMul R A (r • x) = r • rightMul R A x := map_smul (rightMul R A) r x

end MulOperators

/-! ### Admissible Poisson Algebras and $A_3$-Associativity -/

/-- Any admissible Poisson ring on which multiplication by `3` has trivial kernel is
$A_3$-associative. -/
theorem isA3Associative_of_isAdmissiblePoisson {A : Type*} [NonUnitalNonAssocRing A]
    [IsAdmissiblePoisson A] (h3 : ∀ a : A, 3 • a = 0 → a = 0) : IsA3Associative A where
  a3_assoc x y z := by
    apply h3
    have hxyz := IsAdmissiblePoisson.admissible_poisson x y z
    have hyzx := IsAdmissiblePoisson.admissible_poisson y z x
    have hzxy := IsAdmissiblePoisson.admissible_poisson z x y
    calc
      3 • (associator x y z + associator y z x + associator z x y)
        = (3 • ((x * y) * z) - 3 • (x * (y * z))) +
          (3 • ((y * z) * x) - 3 • (y * (z * x))) +
          (3 • ((z * x) * y) - 3 • (z * (x * y))) := by
            simp only [associator_apply, smul_add, smul_sub]
      _ = ((x * z) * y + (y * z) * x - (y * x) * z - (z * x) * y) +
          ((y * x) * z + (z * x) * y - (z * y) * x - (x * y) * z) +
          ((z * y) * x + (x * y) * z - (x * z) * y - (y * z) * x) := by
            rw [hxyz, hyzx, hzxy]
            abel
      _ = 0 := by abel

/-- An admissible Poisson `R`-algebra with `Invertible (3 : R)` is $A_3$-associative. -/
theorem isA3Associative_of_isAdmissiblePoisson_invertible (R : Type*) {A : Type*}
    [Semiring R] [NonUnitalNonAssocRing A] [Module R A] [IsAdmissiblePoisson A]
    [Invertible (3 : R)] : IsA3Associative A :=
  isA3Associative_of_isAdmissiblePoisson fun a ha ↦ by
    have h3 : (3 : R) • a = 0 := by
      rwa [← Nat.cast_ofNat (n := 3) (R := R), Nat.cast_smul_eq_nsmul]
    calc a = ⅟(3 : R) • ((3 : R) • a) := (invOf_smul_smul (3 : R) a).symm
      _ = 0 := by rw [h3, smul_zero]

/-- An additively torsion-free admissible Poisson ring is $A_3$-associative. -/
theorem isA3Associative_of_isAdmissiblePoisson_torsionFree {A : Type*}
    [NonUnitalNonAssocRing A] [IsAdmissiblePoisson A] [IsAddTorsionFree A] :
    IsA3Associative A :=
  isA3Associative_of_isAdmissiblePoisson fun _ ha ↦
    (nsmul_eq_zero_iff.mp ha).resolve_right (by decide)

/-! ### Lie-Admissibility and `CommutatorLie` -/

/-- In any $A_3$-associative ring, the commutator bracket `⁅x, y⁆ = x * y - y * x` satisfies the
Jacobi identity `⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0`. -/
theorem IsA3Associative.commutator_jacobi {A : Type*} [NonUnitalNonAssocRing A]
    [IsA3Associative A] (x y z : A) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  have h1 := IsA3Associative.a3_assoc x y z
  have h2 := IsA3Associative.a3_assoc y x z
  simp only [associator_apply] at h1 h2
  simp only [Ring.lie_def, mul_sub, sub_mul]
  calc
    ((x * y) * z - (y * x) * z - (z * (x * y) - z * (y * x))) +
        ((y * z) * x - (z * y) * x - (x * (y * z) - x * (z * y))) +
        ((z * x) * y - (x * z) * y - (y * (z * x) - y * (x * z)))
      = ((x * y) * z - x * (y * z) + ((y * z) * x - y * (z * x)) +
          ((z * x) * y - z * (x * y))) -
        ((y * x) * z - y * (x * z) + ((x * z) * y - x * (z * y)) +
          ((z * y) * x - z * (y * x))) := by abel
    _ = 0 := by rw [h1, h2, sub_self]

/-- Every $A_3$-associative ring is Lie-admissible. -/
@[instance_reducible]
def IsA3Associative.toLieAdmissibleRing {A : Type*} [NonUnitalNonAssocRing A]
    [IsA3Associative A] : LieAdmissibleRing A where
  assoc_def x y z := by
    have h1 := IsA3Associative.a3_assoc x y z
    have h2 := IsA3Associative.a3_assoc y x z
    calc
      associator x y z + associator z x y + associator y z x
        = associator x y z + associator y z x + associator z x y := by abel
      _ = 0 := h1
      _ = associator y x z + associator x z y + associator z y x := h2.symm
      _ = associator y x z + associator z y x + associator x z y := by abel

section
attribute [local instance] IsA3Associative.toLieAdmissibleRing

/-- Every $A_3$-associative `R`-algebra is a Lie-admissible `R`-algebra. -/
@[instance_reducible]
def IsA3Associative.toLieAdmissibleAlgebra {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [IsA3Associative A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : LieAdmissibleAlgebra R A where

end

/-- Type wrapper equipping a non-associative ring `A` with its commutator Lie bracket
`⁅x, y⁆ = x * y - y * x`, preventing `Ring.instBracket` and `LieRing` typeclass diamonds. -/
@[ext]
structure CommutatorLie (A : Type*) where
  /-- Underlying element in `A`. -/
  val : A

namespace CommutatorLie

section Additive
variable {A : Type*}

/-- Zero element of `CommutatorLie A`. -/
instance instZero [Zero A] : Zero (CommutatorLie A) := ⟨⟨0⟩⟩

/-- Inhabited witness `0` on `CommutatorLie A`. -/
instance instInhabited [Zero A] : Inhabited (CommutatorLie A) := ⟨0⟩

/-- Addition on `CommutatorLie A`. -/
instance instAdd [Add A] : Add (CommutatorLie A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `CommutatorLie A`. -/
instance instNeg [Neg A] : Neg (CommutatorLie A) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `CommutatorLie A`. -/
instance instSub [Sub A] : Sub (CommutatorLie A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `CommutatorLie A`. -/
instance instSMul {R : Type*} [SMul R A] : SMul R (CommutatorLie A) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp, grind =] theorem zero_val [Zero A] : (0 : CommutatorLie A).val = 0 := rfl

@[simp, grind =] theorem add_val [Add A] (x y : CommutatorLie A) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem neg_val [Neg A] (x : CommutatorLie A) : (-x).val = -x.val := rfl

@[simp, grind =] theorem sub_val [Sub A] (x y : CommutatorLie A) :
    (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem smul_val {R : Type*} [SMul R A] (r : R) (x : CommutatorLie A) :
    (r • x).val = r • x.val := rfl

/-- Additive commutative group structure on `CommutatorLie A`. -/
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (CommutatorLie A) :=
  Function.Injective.addCommGroup CommutatorLie.val (fun _ _ h ↦ CommutatorLie.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `CommutatorLie A`. -/
instance instModule {R : Type*} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (CommutatorLie A) :=
  Function.Injective.module R ⟨⟨CommutatorLie.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ CommutatorLie.ext h) (fun _ _ ↦ rfl)

end Additive

section Lie
variable {A : Type*} [NonUnitalNonAssocRing A]

/-- Commutator bracket `⁅x, y⁆ = x * y - y * x` on `CommutatorLie A`. -/
instance instBracket : Bracket (CommutatorLie A) (CommutatorLie A) :=
  ⟨fun x y ↦ ⟨x.val * y.val - y.val * x.val⟩⟩

@[simp, grind =] theorem lie_val (x y : CommutatorLie A) :
    ⁅x, y⁆.val = x.val * y.val - y.val * x.val := rfl

/-- `LieRing` structure on `CommutatorLie A` induced by `[IsA3Associative A]`. -/
instance instLieRing [IsA3Associative A] : LieRing (CommutatorLie A) where
  add_lie x y z := by ext; simp only [lie_val, add_val, add_mul, mul_add]; abel
  lie_add x y z := by ext; simp only [lie_val, add_val, add_mul, mul_add]; abel
  lie_self x := by ext; simp only [lie_val, zero_val, sub_self]
  leibniz_lie x y z := by
    ext
    have hj := IsA3Associative.commutator_jacobi x.val y.val z.val
    simp only [Ring.lie_def, mul_sub, sub_mul] at hj
    simp only [add_val, lie_val, mul_sub, sub_mul]
    exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hj]; abel)

/-- `LieAlgebra R` structure on `CommutatorLie A` induced by `[IsA3Associative A]`. -/
instance instLieAlgebra {R : Type*} [CommRing R] [IsA3Associative A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : LieAlgebra R (CommutatorLie A) where
  lie_smul r x y := by
    ext; simp only [lie_val, smul_val, mul_smul_comm, smul_mul_assoc, smul_sub]

end Lie
end CommutatorLie

/-- Canonical `R`-linear equivalence `A ≃ₗ[R] CommutatorLie A`. -/
@[expose] def toCommutatorLie {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A] :
    A ≃ₗ[R] CommutatorLie A where
  toFun x := ⟨x⟩; invFun x := x.val; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `toCommutatorLie` on `x : A`. -/
@[simp, grind =] theorem toCommutatorLie_apply {R A : Type*} [Semiring R] [AddCommGroup A]
    [Module R A] (x : A) : (toCommutatorLie (R := R) x).val = x := rfl

/-- Evaluation of `toCommutatorLie.symm` on `x : CommutatorLie A`. -/
@[simp, grind =] theorem toCommutatorLie_symm_apply {R A : Type*} [Semiring R] [AddCommGroup A]
    [Module R A] (x : CommutatorLie A) : (toCommutatorLie (R := R) (A := A)).symm x = x.val := rfl

/-- `toCommutatorLie` intertwines `Ring.instBracket` on `A` with `CommutatorLie.instBracket`. -/
@[simp, grind =] theorem toCommutatorLie_lie {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] (x y : A) :
    ⁅toCommutatorLie (R := R) x, toCommutatorLie (R := R) y⁆ =
      toCommutatorLie (R := R) ⁅x, y⁆ := rfl

/-! ### Collapse of Admissible $A_3$-Associative Pre-Lie Rings to Associativity -/

/-- Any anti-flexible $A_3$-associative left pre-Lie ring has identically zero associator. -/
theorem IsA3Associative.associator_eq_zero_of_leftPreLie {A : Type*} [LeftPreLieRing A]
    [IsA3Associative A] [IsAntiFlexible A] (x y z : A) : associator x y z = 0 := by
  have hmid : ∀ a b c : A, associator a c b = 0 := fun a b c ↦ by
    have h1 := IsA3Associative.a3_assoc b a c
    have h2 := IsAntiFlexible.anti_flexible c a b
    have h3 := LeftPreLieRing.assoc_symm b a c
    rw [h3, h2] at h1
    calc associator a c b
        = associator a b c + associator a c b + -associator a b c := by abel
      _ = 0 := h1
  exact hmid x z y

/-- An anti-flexible $A_3$-associative left pre-Lie ring is an associative `NonUnitalRing`. -/
@[instance_reducible]
def IsA3Associative.toNonUnitalRingOfLeftPreLie {A : Type*} [LeftPreLieRing A]
    [IsA3Associative A] [IsAntiFlexible A] : NonUnitalRing A where
  __ := (inferInstance : NonUnitalNonAssocRing A)
  mul_assoc x y z := sub_eq_zero.mp (IsA3Associative.associator_eq_zero_of_leftPreLie x y z)

/-- Any anti-flexible $A_3$-associative right pre-Lie ring has identically zero associator. -/
theorem IsA3Associative.associator_eq_zero_of_rightPreLie {A : Type*} [RightPreLieRing A]
    [IsA3Associative A] [IsAntiFlexible A] (x y z : A) : associator x y z = 0 := by
  have hmid : ∀ a b c : A, associator b a c = 0 := fun a b c ↦ by
    have h1 := IsA3Associative.a3_assoc b a c
    have h2 := IsAntiFlexible.anti_flexible c a b
    have h3 := RightPreLieRing.assoc_symm a b c
    rw [← h3, h2] at h1
    calc associator b a c
        = associator b a c + associator a b c + -associator a b c := by abel
      _ = 0 := h1
  exact hmid y x z

/-- An anti-flexible $A_3$-associative right pre-Lie ring is an associative `NonUnitalRing`. -/
@[instance_reducible]
def IsA3Associative.toNonUnitalRingOfRightPreLie {A : Type*} [RightPreLieRing A]
    [IsA3Associative A] [IsAntiFlexible A] : NonUnitalRing A where
  __ := (inferInstance : NonUnitalNonAssocRing A)
  mul_assoc x y z := sub_eq_zero.mp (IsA3Associative.associator_eq_zero_of_rightPreLie x y z)

/-! ### Subalgebra and Surjective Homomorphism Closure -/

/-- Every non-unital subalgebra of an $A_3$-associative algebra is $A_3$-associative. -/
instance IsA3Associative.nonUnitalSubalgebra {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [IsA3Associative A] [Module R A]
    (S : NonUnitalSubalgebra R A) : IsA3Associative S where
  a3_assoc x y z := Subtype.ext <| IsA3Associative.a3_assoc x.1 y.1 z.1

/-- Every non-unital subalgebra of an anti-flexible algebra is anti-flexible. -/
instance IsAntiFlexible.nonUnitalSubalgebra {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [IsAntiFlexible A] [Module R A]
    (S : NonUnitalSubalgebra R A) : IsAntiFlexible S where
  anti_flexible x y z := Subtype.ext <| IsAntiFlexible.anti_flexible x.1 y.1 z.1

/-- A surjective non-unital ring homomorphism pushes forward $A_3$-associativity. -/
theorem isA3Associative_of_surjective {F A B : Type*}
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [IsA3Associative A]
    [FunLike F A B] [NonUnitalRingHomClass F A B]
    {f : F} (hf : Function.Surjective f) : IsA3Associative B where
  a3_assoc := hf.forall₃.mpr fun x y z ↦ by
    have h := congrArg f (IsA3Associative.a3_assoc x y z)
    simpa [associator_apply] using h

/-- A surjective non-unital ring homomorphism pushes forward anti-flexibility. -/
theorem isAntiFlexible_of_surjective {F A B : Type*}
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [IsAntiFlexible A]
    [FunLike F A B] [NonUnitalRingHomClass F A B]
    {f : F} (hf : Function.Surjective f) : IsAntiFlexible B where
  anti_flexible := hf.forall₃.mpr fun x y z ↦ by
    have h := congrArg f (IsAntiFlexible.anti_flexible x y z)
    simpa [associator_apply] using h

/-! ### Concrete Positive and Negative Witnesses -/

/-- Two-dimensional commutative non-associative admissible $A_3$-associative `R`-algebra on
`Fin 2 → R` with basis multiplication `e₀ * e₀ = e₀ * e₁ = e₁ * e₀ = e₀ + 2 • e₁` and
`e₁ * e₁ = e₁`. -/
@[ext]
structure AdmissibleEx213 (R : Type*) where
  /-- Coordinate vector in `Fin 2 → R`. -/
  val : Fin 2 → R

namespace AdmissibleEx213

section Additive
variable {R : Type*}

/-- Zero element of `AdmissibleEx213 R`. -/
instance instZero [Zero R] : Zero (AdmissibleEx213 R) := ⟨⟨0⟩⟩

/-- Inhabited witness `0` on `AdmissibleEx213 R`. -/
instance instInhabited [Zero R] : Inhabited (AdmissibleEx213 R) := ⟨0⟩

/-- Addition on `AdmissibleEx213 R`. -/
instance instAdd [Add R] : Add (AdmissibleEx213 R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `AdmissibleEx213 R`. -/
instance instNeg [Neg R] : Neg (AdmissibleEx213 R) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `AdmissibleEx213 R`. -/
instance instSub [Sub R] : Sub (AdmissibleEx213 R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `AdmissibleEx213 R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (AdmissibleEx213 R) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩

@[simp, grind =] theorem zero_val [Zero R] (i : Fin 2) : (0 : AdmissibleEx213 R).val i = 0 := rfl

@[simp, grind =] theorem add_val [Add R] (x y : AdmissibleEx213 R) (i : Fin 2) :
    (x + y).val i = x.val i + y.val i := rfl

@[simp, grind =] theorem neg_val [Neg R] (x : AdmissibleEx213 R) (i : Fin 2) :
    (-x).val i = -x.val i := rfl

@[simp, grind =] theorem sub_val [Sub R] (x y : AdmissibleEx213 R) (i : Fin 2) :
    (x - y).val i = x.val i - y.val i := rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S R] (s : S) (x : AdmissibleEx213 R)
    (i : Fin 2) : (s • x).val i = s • x.val i := rfl

end Additive

section Algebra
variable {R : Type*} [CommRing R]

/-- Multiplication on `AdmissibleEx213 R`: `e₀ * e₀ = e₀ * e₁ = e₁ * e₀ = e₀ + 2 • e₁`,
`e₁ * e₁ = e₁`. -/
instance instMul : Mul (AdmissibleEx213 R) :=
  ⟨fun x y ↦
    ⟨![x.val 0 * y.val 0 + x.val 0 * y.val 1 + x.val 1 * y.val 0,
       2 * (x.val 0 * y.val 0 + x.val 0 * y.val 1 + x.val 1 * y.val 0) +
         x.val 1 * y.val 1]⟩⟩

@[simp, grind =] theorem mul_val_zero (x y : AdmissibleEx213 R) :
    (x * y).val 0 = x.val 0 * y.val 0 + x.val 0 * y.val 1 + x.val 1 * y.val 0 := rfl

@[simp, grind =] theorem mul_val_one (x y : AdmissibleEx213 R) :
    (x * y).val 1 =
      2 * (x.val 0 * y.val 0 + x.val 0 * y.val 1 + x.val 1 * y.val 0) + x.val 1 * y.val 1 :=
  rfl

/-- Additive commutative group structure on `AdmissibleEx213 R`. -/
instance instAddCommGroup : AddCommGroup (AdmissibleEx213 R) :=
  Function.Injective.addCommGroup AdmissibleEx213.val (fun _ _ h ↦ AdmissibleEx213.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital non-associative ring structure on `AdmissibleEx213 R`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (AdmissibleEx213 R) where
  __ := instAddCommGroup
  left_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  right_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp

/-- `R`-module structure on `AdmissibleEx213 R`. -/
instance instModule : Module R (AdmissibleEx213 R) :=
  Function.Injective.module R ⟨⟨AdmissibleEx213.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ AdmissibleEx213.ext h) (fun _ _ ↦ rfl)

/-- Left scalar associativity on `AdmissibleEx213 R`. -/
instance instIsScalarTower : IsScalarTower R (AdmissibleEx213 R) (AdmissibleEx213 R) where
  smul_assoc r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Right scalar commutativity on `AdmissibleEx213 R`. -/
instance instSMulCommClass : SMulCommClass R (AdmissibleEx213 R) (AdmissibleEx213 R) where
  smul_comm r x y := by ext i; fin_cases i <;> simp <;> ring

/-- First standard basis vector `e₀` of `AdmissibleEx213 R`. -/
@[expose] def e₀ : AdmissibleEx213 R := ⟨![1, 0]⟩

/-- Second standard basis vector `e₁` of `AdmissibleEx213 R`. -/
@[expose] def e₁ : AdmissibleEx213 R := ⟨![0, 1]⟩

@[simp, grind =] theorem e₀_val_zero : (e₀ : AdmissibleEx213 R).val 0 = 1 := rfl

@[simp, grind =] theorem e₀_val_one : (e₀ : AdmissibleEx213 R).val 1 = 0 := rfl

@[simp, grind =] theorem e₁_val_zero : (e₁ : AdmissibleEx213 R).val 0 = 0 := rfl

@[simp, grind =] theorem e₁_val_one : (e₁ : AdmissibleEx213 R).val 1 = 1 := rfl

/-- Coordinate `R`-linear equivalence `AdmissibleEx213 R ≃ₗ[R] (Fin 2 → R)`. -/
@[expose] def equivFun : AdmissibleEx213 R ≃ₗ[R] (Fin 2 → R) where
  toFun := AdmissibleEx213.val; invFun := AdmissibleEx213.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem equivFun_apply (x : AdmissibleEx213 R) : equivFun x = x.val := rfl

@[simp, grind =] theorem equivFun_symm_apply (f : Fin 2 → R) :
    (equivFun : AdmissibleEx213 R ≃ₗ[R] (Fin 2 → R)).symm f = ⟨f⟩ := rfl

/-- Canonical `Fin 2`-indexed `R`-basis `(e₀, e₁)` of `AdmissibleEx213 R`. -/
@[expose] noncomputable def basis : Module.Basis (Fin 2) R (AdmissibleEx213 R) :=
  Module.Basis.ofEquivFun equivFun

@[simp, grind =]
theorem basis_zero : (basis : Module.Basis (Fin 2) R (AdmissibleEx213 R)) 0 = e₀ := by
  ext i; fin_cases i <;> simp [basis]

@[simp, grind =]
theorem basis_one : (basis : Module.Basis (Fin 2) R (AdmissibleEx213 R)) 1 = e₁ := by
  ext i; fin_cases i <;> simp [basis]

@[simp, grind =] theorem basis_repr (x : AdmissibleEx213 R) (i : Fin 2) :
    (basis : Module.Basis (Fin 2) R (AdmissibleEx213 R)).repr x i = x.val i := rfl

/-- `AdmissibleEx213 R` is a free `R`-module. -/
instance instModuleFree : Module.Free R (AdmissibleEx213 R) := Module.Free.of_basis (basis (R := R))

/-- `AdmissibleEx213 R` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (AdmissibleEx213 R) :=
  Module.Finite.of_basis (basis (R := R))

/-- `AdmissibleEx213 R` is commutative. -/
instance instIsMulCommutative : IsMulCommutative (AdmissibleEx213 R) where
  is_comm := ⟨fun x y ↦ by ext i; fin_cases i <;> simp <;> ring⟩

/-- `AdmissibleEx213 R` is $A_3$-associative over any commutative ring `R`. -/
instance instIsA3Associative : IsA3Associative (AdmissibleEx213 R) where
  a3_assoc x y z := by ext i; fin_cases i <;> simp [associator_apply] <;> ring

/-- `AdmissibleEx213 R` is anti-flexible over any commutative ring `R`. -/
instance instIsAntiFlexible : IsAntiFlexible (AdmissibleEx213 R) where
  anti_flexible x y z := by ext i; fin_cases i <;> simp [associator_apply] <;> ring

@[simp] theorem e₀_mul_e₀ : (e₀ : AdmissibleEx213 R) * e₀ = e₀ + (2 : R) • e₁ := by
  ext i; fin_cases i <;> simp

@[simp] theorem e₀_mul_e₁ : (e₀ : AdmissibleEx213 R) * e₁ = e₀ + (2 : R) • e₁ := by
  ext i; fin_cases i <;> simp

@[simp] theorem e₁_mul_e₀ : (e₁ : AdmissibleEx213 R) * e₀ = e₀ + (2 : R) • e₁ := by
  ext i; fin_cases i <;> simp

@[simp] theorem e₁_mul_e₁ : (e₁ : AdmissibleEx213 R) * e₁ = e₁ := by
  ext i; fin_cases i <;> simp

/-- Explicit value of the associator `(e₀, e₁, e₁) = 2 • e₁` in `AdmissibleEx213 R`. -/
theorem associator_e₀_e₁_e₁ : associator (e₀ : AdmissibleEx213 R) e₁ e₁ = (2 : R) • e₁ := by
  ext i; fin_cases i <;> simp [associator_apply]

/-- Over any commutative ring `R` with `2 ≠ 0`, `associator e₀ e₁ e₁ ≠ 0` in `AdmissibleEx213 R`. -/
theorem associator_e₀_e₁_e₁_ne_zero [NeZero (2 : R)] :
    associator (e₀ : AdmissibleEx213 R) e₁ e₁ ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : AdmissibleEx213 R ↦ x.val 1) h
  exact NeZero.ne (2 : R) (by simpa [associator_e₀_e₁_e₁] using h1)

/-- Over any commutative ring `R` with `2 ≠ 0`, `AdmissibleEx213 R` is not associative. -/
theorem not_associative [NeZero (2 : R)] :
    ¬ Std.Associative (· * · : AdmissibleEx213 R → AdmissibleEx213 R → AdmissibleEx213 R) := by
  intro ⟨h⟩
  exact associator_e₀_e₁_e₁_ne_zero (R := R) (sub_eq_zero.mpr (h e₀ e₁ e₁))

/-- Over `ℚ`, `associator e₀ e₁ e₁ ≠ 0` in `AdmissibleEx213 ℚ`. -/
theorem associator_e₀_e₁_e₁_rat_ne_zero : associator (e₀ : AdmissibleEx213 ℚ) e₁ e₁ ≠ 0 :=
  associator_e₀_e₁_e₁_ne_zero (R := ℚ)

/-- Over `ℚ`, `AdmissibleEx213 ℚ` is not associative. -/
theorem not_associative_rat :
    ¬ Std.Associative (· * · : AdmissibleEx213 ℚ → AdmissibleEx213 ℚ → AdmissibleEx213 ℚ) :=
  not_associative (R := ℚ)

end Algebra
end AdmissibleEx213

/-- Two-dimensional non-abelian Lie algebra on `Fin 2 → R` viewed as an admissible
$A_3$-associative `R`-algebra with `e₀ * e₁ = e₁`, `e₁ * e₀ = -e₁`, and `e₀ * e₀ = e₁ * e₁ = 0`. -/
@[ext]
structure NonAbelianLie2D (R : Type*) where
  /-- Coordinate vector in `Fin 2 → R`. -/
  val : Fin 2 → R

namespace NonAbelianLie2D

section Additive
variable {R : Type*}

/-- Zero element of `NonAbelianLie2D R`. -/
instance instZero [Zero R] : Zero (NonAbelianLie2D R) := ⟨⟨0⟩⟩

/-- Inhabited witness `0` on `NonAbelianLie2D R`. -/
instance instInhabited [Zero R] : Inhabited (NonAbelianLie2D R) := ⟨0⟩

/-- Addition on `NonAbelianLie2D R`. -/
instance instAdd [Add R] : Add (NonAbelianLie2D R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `NonAbelianLie2D R`. -/
instance instNeg [Neg R] : Neg (NonAbelianLie2D R) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `NonAbelianLie2D R`. -/
instance instSub [Sub R] : Sub (NonAbelianLie2D R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `NonAbelianLie2D R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (NonAbelianLie2D R) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

@[simp, grind =] theorem zero_val [Zero R] (i : Fin 2) : (0 : NonAbelianLie2D R).val i = 0 := rfl

@[simp, grind =] theorem add_val [Add R] (x y : NonAbelianLie2D R) (i : Fin 2) :
    (x + y).val i = x.val i + y.val i := rfl

@[simp, grind =] theorem neg_val [Neg R] (x : NonAbelianLie2D R) (i : Fin 2) :
    (-x).val i = -x.val i := rfl

@[simp, grind =] theorem sub_val [Sub R] (x y : NonAbelianLie2D R) (i : Fin 2) :
    (x - y).val i = x.val i - y.val i := rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S R] (s : S) (x : NonAbelianLie2D R)
    (i : Fin 2) : (s • x).val i = s • x.val i := rfl

end Additive

section Algebra
variable {R : Type*} [CommRing R]

/-- Multiplication on `NonAbelianLie2D R`: `e₀ * e₁ = e₁`, `e₁ * e₀ = -e₁`, and
`e₀ * e₀ = e₁ * e₁ = 0`. -/
instance instMul : Mul (NonAbelianLie2D R) :=
  ⟨fun x y ↦ ⟨![0, x.val 0 * y.val 1 - x.val 1 * y.val 0]⟩⟩

@[simp, grind =] theorem mul_val_zero (x y : NonAbelianLie2D R) : (x * y).val 0 = 0 := rfl

@[simp, grind =] theorem mul_val_one (x y : NonAbelianLie2D R) :
    (x * y).val 1 = x.val 0 * y.val 1 - x.val 1 * y.val 0 := rfl

/-- Additive commutative group structure on `NonAbelianLie2D R`. -/
instance instAddCommGroup : AddCommGroup (NonAbelianLie2D R) :=
  Function.Injective.addCommGroup NonAbelianLie2D.val (fun _ _ h ↦ NonAbelianLie2D.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital non-associative ring structure on `NonAbelianLie2D R`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (NonAbelianLie2D R) where
  __ := instAddCommGroup
  left_distrib x y z := by ext i; fin_cases i <;> simp; ring
  right_distrib x y z := by ext i; fin_cases i <;> simp; ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp

/-- `R`-module structure on `NonAbelianLie2D R`. -/
instance instModule : Module R (NonAbelianLie2D R) :=
  Function.Injective.module R ⟨⟨NonAbelianLie2D.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ NonAbelianLie2D.ext h) (fun _ _ ↦ rfl)

/-- Left scalar associativity on `NonAbelianLie2D R`. -/
instance instIsScalarTower : IsScalarTower R (NonAbelianLie2D R) (NonAbelianLie2D R) where
  smul_assoc r x y := by ext i; fin_cases i <;> simp; ring

/-- Right scalar commutativity on `NonAbelianLie2D R`. -/
instance instSMulCommClass : SMulCommClass R (NonAbelianLie2D R) (NonAbelianLie2D R) where
  smul_comm r x y := by ext i; fin_cases i <;> simp; ring

/-- First standard basis vector `e₀` of `NonAbelianLie2D R`. -/
@[expose] def e₀ : NonAbelianLie2D R := ⟨![1, 0]⟩

/-- Second standard basis vector `e₁` of `NonAbelianLie2D R`. -/
@[expose] def e₁ : NonAbelianLie2D R := ⟨![0, 1]⟩

@[simp, grind =] theorem e₀_val_zero : (e₀ : NonAbelianLie2D R).val 0 = 1 := rfl

@[simp, grind =] theorem e₀_val_one : (e₀ : NonAbelianLie2D R).val 1 = 0 := rfl

@[simp, grind =] theorem e₁_val_zero : (e₁ : NonAbelianLie2D R).val 0 = 0 := rfl

@[simp, grind =] theorem e₁_val_one : (e₁ : NonAbelianLie2D R).val 1 = 1 := rfl

/-- Coordinate `R`-linear equivalence `NonAbelianLie2D R ≃ₗ[R] (Fin 2 → R)`. -/
@[expose] def equivFun : NonAbelianLie2D R ≃ₗ[R] (Fin 2 → R) where
  toFun := NonAbelianLie2D.val; invFun := NonAbelianLie2D.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem equivFun_apply (x : NonAbelianLie2D R) : equivFun x = x.val := rfl

@[simp, grind =] theorem equivFun_symm_apply (f : Fin 2 → R) :
    (equivFun : NonAbelianLie2D R ≃ₗ[R] (Fin 2 → R)).symm f = ⟨f⟩ := rfl

/-- Canonical `Fin 2`-indexed `R`-basis `(e₀, e₁)` of `NonAbelianLie2D R`. -/
@[expose] noncomputable def basis : Module.Basis (Fin 2) R (NonAbelianLie2D R) :=
  Module.Basis.ofEquivFun equivFun

@[simp, grind =]
theorem basis_zero : (basis : Module.Basis (Fin 2) R (NonAbelianLie2D R)) 0 = e₀ := by
  ext i; fin_cases i <;> simp [basis]

@[simp, grind =]
theorem basis_one : (basis : Module.Basis (Fin 2) R (NonAbelianLie2D R)) 1 = e₁ := by
  ext i; fin_cases i <;> simp [basis]

@[simp, grind =] theorem basis_repr (x : NonAbelianLie2D R) (i : Fin 2) :
    (basis : Module.Basis (Fin 2) R (NonAbelianLie2D R)).repr x i = x.val i := rfl

/-- `NonAbelianLie2D R` is a free `R`-module. -/
instance instModuleFree : Module.Free R (NonAbelianLie2D R) := Module.Free.of_basis (basis (R := R))

/-- `NonAbelianLie2D R` is a finitely generated `R`-module. -/
instance instModuleFinite : Module.Finite R (NonAbelianLie2D R) :=
  Module.Finite.of_basis (basis (R := R))

/-- `NonAbelianLie2D R` is $A_3$-associative over any commutative ring `R`. -/
instance instIsA3Associative : IsA3Associative (NonAbelianLie2D R) where
  a3_assoc x y z := by ext i; fin_cases i <;> simp [associator_apply]; ring

/-- `NonAbelianLie2D R` is anti-flexible over any commutative ring `R`. -/
instance instIsAntiFlexible : IsAntiFlexible (NonAbelianLie2D R) where
  anti_flexible x y z := by ext i; fin_cases i <;> simp [associator_apply]; ring

@[simp] theorem e₀_mul_e₀ : (e₀ : NonAbelianLie2D R) * e₀ = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem e₀_mul_e₁ : (e₀ : NonAbelianLie2D R) * e₁ = e₁ := by ext i; fin_cases i <;> simp

@[simp] theorem e₁_mul_e₀ : (e₁ : NonAbelianLie2D R) * e₀ = -e₁ := by ext i; fin_cases i <;> simp

@[simp] theorem e₁_mul_e₁ : (e₁ : NonAbelianLie2D R) * e₁ = 0 := by ext i; fin_cases i <;> simp

/-- Explicit value of the associator `(e₀, e₀, e₁) = -e₁` in `NonAbelianLie2D R`. -/
theorem associator_e₀_e₀_e₁ : associator (e₀ : NonAbelianLie2D R) e₀ e₁ = -e₁ := by
  ext i; fin_cases i <;> simp [associator_apply]

/-- Over any nontrivial commutative ring `R`, `associator e₀ e₀ e₁ ≠ 0` in `NonAbelianLie2D R`. -/
theorem associator_e₀_e₀_e₁_ne_zero [Nontrivial R] :
    associator (e₀ : NonAbelianLie2D R) e₀ e₁ ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : NonAbelianLie2D R ↦ x.val 1) h
  simp [associator_e₀_e₀_e₁] at h1

/-- Over any nontrivial commutative ring `R`, `NonAbelianLie2D R` is not associative. -/
theorem not_associative [Nontrivial R] :
    ¬ Std.Associative (· * · : NonAbelianLie2D R → NonAbelianLie2D R → NonAbelianLie2D R) := by
  intro ⟨h⟩
  exact associator_e₀_e₀_e₁_ne_zero (R := R) (sub_eq_zero.mpr (h e₀ e₀ e₁))

/-- Over any commutative ring `R` with `2 ≠ 0`, `e₀ * e₁ ≠ e₁ * e₀` in `NonAbelianLie2D R`. -/
theorem e₀_mul_e₁_ne_e₁_mul_e₀ [NeZero (2 : R)] : (e₀ : NonAbelianLie2D R) * e₁ ≠ e₁ * e₀ := by
  intro h
  have h1 := congrArg (fun x : NonAbelianLie2D R ↦ x.val 1) h
  simp only [e₀_mul_e₁, e₁_mul_e₀, e₁_val_one, neg_val] at h1
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = 1 - (-1) := by ring
      _ = 0 := sub_eq_zero.mpr h1
  exact NeZero.ne (2 : R) h2

/-- Over any commutative ring `R` with `2 ≠ 0`, `NonAbelianLie2D R` is non-commutative. -/
theorem not_isMulCommutative [NeZero (2 : R)] : ¬ IsMulCommutative (NonAbelianLie2D R) :=
  fun h ↦ e₀_mul_e₁_ne_e₁_mul_e₀ (R := R) (h.is_comm.comm e₀ e₁)

/-- Over `ℚ`, `NonAbelianLie2D ℚ` is neither commutative nor associative. -/
theorem not_comm_and_not_assoc_rat :
    ¬ IsMulCommutative (NonAbelianLie2D ℚ) ∧
      ¬ Std.Associative (· * · : NonAbelianLie2D ℚ → NonAbelianLie2D ℚ → NonAbelianLie2D ℚ) :=
  ⟨not_isMulCommutative (R := ℚ), not_associative (R := ℚ)⟩

end Algebra
end NonAbelianLie2D

/-- Two-dimensional left pre-Lie `ℚ`-algebra on `Fin 2 → ℚ` with `e₀ * e₁ = e₁` and all other
basis products zero, serving as a negative witness to `IsA3Associative`. -/
@[ext]
structure NonA3Witness where
  /-- Coordinate vector in `Fin 2 → ℚ`. -/
  val : Fin 2 → ℚ

namespace NonA3Witness

/-- Zero element of `NonA3Witness`. -/
instance instZero : Zero NonA3Witness := ⟨⟨0⟩⟩

/-- Inhabited witness `0` on `NonA3Witness`. -/
instance instInhabited : Inhabited NonA3Witness := ⟨0⟩

/-- Addition on `NonA3Witness`. -/
instance instAdd : Add NonA3Witness := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `NonA3Witness`. -/
instance instNeg : Neg NonA3Witness := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `NonA3Witness`. -/
instance instSub : Sub NonA3Witness := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `NonA3Witness`. -/
instance instSMul {S : Type*} [SMul S ℚ] : SMul S NonA3Witness := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Multiplication on `NonA3Witness`: `e₀ * e₁ = e₁`, all other basis products zero. -/
instance instMul : Mul NonA3Witness := ⟨fun x y ↦ ⟨![0, x.val 0 * y.val 1]⟩⟩

@[simp, grind =] theorem zero_val (i : Fin 2) : (0 : NonA3Witness).val i = 0 := rfl

@[simp, grind =] theorem add_val (x y : NonA3Witness) (i : Fin 2) :
    (x + y).val i = x.val i + y.val i := rfl

@[simp, grind =] theorem neg_val (x : NonA3Witness) (i : Fin 2) : (-x).val i = -x.val i := rfl

@[simp, grind =] theorem sub_val (x y : NonA3Witness) (i : Fin 2) :
    (x - y).val i = x.val i - y.val i := rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S ℚ] (s : S) (x : NonA3Witness) (i : Fin 2) :
    (s • x).val i = s • x.val i := rfl

@[simp, grind =] theorem mul_val_zero (x y : NonA3Witness) : (x * y).val 0 = 0 := rfl

@[simp, grind =] theorem mul_val_one (x y : NonA3Witness) : (x * y).val 1 = x.val 0 * y.val 1 := rfl

/-- Additive commutative group structure on `NonA3Witness`. -/
instance instAddCommGroup : AddCommGroup NonA3Witness :=
  Function.Injective.addCommGroup NonA3Witness.val (fun _ _ h ↦ NonA3Witness.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital non-associative ring structure on `NonA3Witness`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing NonA3Witness where
  __ := instAddCommGroup
  left_distrib x y z := by ext i; fin_cases i <;> simp; ring
  right_distrib x y z := by ext i; fin_cases i <;> simp; ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp

/-- `ℚ`-module structure on `NonA3Witness`. -/
instance instModule : Module ℚ NonA3Witness :=
  Function.Injective.module ℚ ⟨⟨NonA3Witness.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ NonA3Witness.ext h) (fun _ _ ↦ rfl)

/-- Left scalar associativity on `NonA3Witness`. -/
instance instIsScalarTower : IsScalarTower ℚ NonA3Witness NonA3Witness where
  smul_assoc r x y := by ext i; fin_cases i <;> simp; ring

/-- Right scalar commutativity on `NonA3Witness`. -/
instance instSMulCommClass : SMulCommClass ℚ NonA3Witness NonA3Witness where
  smul_comm r x y := by ext i; fin_cases i <;> simp; ring

/-- `NonA3Witness` is a left pre-Lie ring (hence Lie-admissible). -/
instance instLeftPreLieRing : LeftPreLieRing NonA3Witness where
  assoc_symm' x y z := by ext i; fin_cases i <;> simp [associator_apply]; ring

/-- `NonA3Witness` is a left pre-Lie `ℚ`-algebra. -/
instance instLeftPreLieAlgebra : LeftPreLieAlgebra ℚ NonA3Witness where

/-- First standard basis vector `e₀` of `NonA3Witness`. -/
@[expose] def e₀ : NonA3Witness := ⟨![1, 0]⟩

/-- Second standard basis vector `e₁` of `NonA3Witness`. -/
@[expose] def e₁ : NonA3Witness := ⟨![0, 1]⟩

/-- `NonA3Witness` is not $A_3$-associative. -/
theorem not_isA3Associative : ¬ IsA3Associative NonA3Witness := by
  intro h
  have ha := congrArg (fun x : NonA3Witness ↦ x.val 1) (h.a3_assoc e₀ e₀ e₁)
  simp [e₀, e₁, associator_apply] at ha

end NonA3Witness

/-- Two-dimensional $A_3$-associative `ℚ`-algebra on `Fin 2 → ℚ` with `e₀ * e₀ = 0`, `e₀ * e₁ = e₁`,
`e₁ * e₀ = e₀ - e₁`, and `e₁ * e₁ = e₁`, serving as a negative witness to `IsAntiFlexible`. -/
@[ext]
structure A3NotAntiFlexibleWitness where
  /-- Coordinate vector in `Fin 2 → ℚ`. -/
  val : Fin 2 → ℚ

namespace A3NotAntiFlexibleWitness

/-- Zero element of `A3NotAntiFlexibleWitness`. -/
instance instZero : Zero A3NotAntiFlexibleWitness := ⟨⟨0⟩⟩

/-- Inhabited witness `0` on `A3NotAntiFlexibleWitness`. -/
instance instInhabited : Inhabited A3NotAntiFlexibleWitness := ⟨0⟩

/-- Addition on `A3NotAntiFlexibleWitness`. -/
instance instAdd : Add A3NotAntiFlexibleWitness := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `A3NotAntiFlexibleWitness`. -/
instance instNeg : Neg A3NotAntiFlexibleWitness := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `A3NotAntiFlexibleWitness`. -/
instance instSub : Sub A3NotAntiFlexibleWitness := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `A3NotAntiFlexibleWitness`. -/
instance instSMul {S : Type*} [SMul S ℚ] : SMul S A3NotAntiFlexibleWitness :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Multiplication on `A3NotAntiFlexibleWitness`: `e₀ * e₀ = 0`, `e₀ * e₁ = e₁`,
`e₁ * e₀ = e₀ - e₁`, and `e₁ * e₁ = e₁`. -/
instance instMul : Mul A3NotAntiFlexibleWitness :=
  ⟨fun x y ↦
    ⟨![x.val 1 * y.val 0, x.val 0 * y.val 1 - x.val 1 * y.val 0 + x.val 1 * y.val 1]⟩⟩

@[simp, grind =] theorem zero_val (i : Fin 2) : (0 : A3NotAntiFlexibleWitness).val i = 0 := rfl

@[simp, grind =] theorem add_val (x y : A3NotAntiFlexibleWitness) (i : Fin 2) :
    (x + y).val i = x.val i + y.val i := rfl

@[simp, grind =] theorem neg_val (x : A3NotAntiFlexibleWitness) (i : Fin 2) :
    (-x).val i = -x.val i := rfl

@[simp, grind =] theorem sub_val (x y : A3NotAntiFlexibleWitness) (i : Fin 2) :
    (x - y).val i = x.val i - y.val i := rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S ℚ] (s : S)
    (x : A3NotAntiFlexibleWitness) (i : Fin 2) : (s • x).val i = s • x.val i := rfl

@[simp, grind =] theorem mul_val_zero (x y : A3NotAntiFlexibleWitness) :
    (x * y).val 0 = x.val 1 * y.val 0 := rfl

@[simp, grind =] theorem mul_val_one (x y : A3NotAntiFlexibleWitness) :
    (x * y).val 1 = x.val 0 * y.val 1 - x.val 1 * y.val 0 + x.val 1 * y.val 1 := rfl

/-- Additive commutative group structure on `A3NotAntiFlexibleWitness`. -/
instance instAddCommGroup : AddCommGroup A3NotAntiFlexibleWitness :=
  Function.Injective.addCommGroup A3NotAntiFlexibleWitness.val
    (fun _ _ h ↦ A3NotAntiFlexibleWitness.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital non-associative ring structure on `A3NotAntiFlexibleWitness`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing A3NotAntiFlexibleWitness where
  __ := instAddCommGroup
  left_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  right_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp

/-- `ℚ`-module structure on `A3NotAntiFlexibleWitness`. -/
instance instModule : Module ℚ A3NotAntiFlexibleWitness :=
  Function.Injective.module ℚ ⟨⟨A3NotAntiFlexibleWitness.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ A3NotAntiFlexibleWitness.ext h) (fun _ _ ↦ rfl)

/-- Left scalar associativity on `A3NotAntiFlexibleWitness`. -/
instance instIsScalarTower :
    IsScalarTower ℚ A3NotAntiFlexibleWitness A3NotAntiFlexibleWitness where
  smul_assoc r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Right scalar commutativity on `A3NotAntiFlexibleWitness`. -/
instance instSMulCommClass :
    SMulCommClass ℚ A3NotAntiFlexibleWitness A3NotAntiFlexibleWitness where
  smul_comm r x y := by ext i; fin_cases i <;> simp <;> ring

/-- `A3NotAntiFlexibleWitness` is $A_3$-associative. -/
instance instIsA3Associative : IsA3Associative A3NotAntiFlexibleWitness where
  a3_assoc x y z := by ext i; fin_cases i <;> simp [associator_apply] <;> ring

/-- First standard basis vector `e₀` of `A3NotAntiFlexibleWitness`. -/
@[expose] def e₀ : A3NotAntiFlexibleWitness := ⟨![1, 0]⟩

/-- Second standard basis vector `e₁` of `A3NotAntiFlexibleWitness`. -/
@[expose] def e₁ : A3NotAntiFlexibleWitness := ⟨![0, 1]⟩

/-- `A3NotAntiFlexibleWitness` is not anti-flexible. -/
theorem not_isAntiFlexible : ¬ IsAntiFlexible A3NotAntiFlexibleWitness := by
  intro h
  have ha := congrArg (fun x : A3NotAntiFlexibleWitness ↦ x.val 0) (h.anti_flexible e₀ e₁ e₀)
  simp [e₀, e₁, associator_apply] at ha

end A3NotAntiFlexibleWitness
end PaperLib.A3Associative
