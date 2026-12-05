module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped NonUnitalAlgEquiv

/-!
# Endo-Commutative, Medial, and Square-Preserving Nonassociative Algebras

General algebraic theory of square-map preservation classes, curled and straight nonassociative
algebras, and product rank over commutative rings and fields:

- **Square map, square-preservation varieties, curledness, and product rank**: `mulSelfMap`,
  `IsEndoCommutative`, `IsMedial`, `IsSquareRootable`, `IsSquareAdditive`, `IsZeropotent`,
  `IsZeroMul`, `IsTwoSidedIdentity`, `IsUnitalMul`, `IsCommutativeMul`, `IsAssociativeMul`,
  `IsCurled`, `IsStraight`, `derivedSquareSubmodule`, and `productRank`.
- **Polarization and endomorphism characterizations**: homogeneity and polarization identities
  (`mulSelfMap_zero`, `mulSelfMap_neg`, `mulSelfMap_smul`, `add_mul_self_sub`),
  `AddMonoidHom`/`MulHom` characterizations (`isSquareAdditive_iff_exists_addMonoidHom`,
  `isEndoCommutative_iff_exists_mulHom`), and Boolean-ring / `ZMod 2` `NonUnitalAlgHom`
  characterizations (`mul_self_of_booleanRing`, `mul_self_zmod_two`,
  `two_eq_zero_of_forall_mul_self`, `mulSelfMap_smul_of_forall_mul_self`,
  `exists_nonUnitalAlgHom_mulSelfMap_iff`).
- **Hierarchy, identity uniqueness, closure, and `ZMod 2`-bilinearity**: mediality and
  commutativity-plus-associativity implications, zero-multiplication and zeropotency implications
  (including mediality of `2`-generated zeropotent algebras), characteristic-dependent
  characterizations of `IsSquareAdditive`, uniqueness of two-sided identities and unital fullness
  of `derivedSquareSubmodule`, inheritance by indexed/binary products and non-unital subalgebras,
  and automatic `ZMod 2`-bilinearity (`isScalarTower_zmod_two`, `smulCommClass_zmod_two`,
  `linearMapOfAddMonoidHomZMod2`, `nonUnitalAlgEquivOfRingEquivZMod2`).
- **Isomorphism invariance**: transport of `mulSelfMap`, `derivedSquareSubmodule`, `productRank`,
  and all square-map and curledness predicates across `e : A ≃ₙₐ[R] B`
  (`nonUnitalAlgEquivLinearEquiv`, `derivedSquareSubmoduleEquiv`, `productRank_congr`, `*_congr`).
- **Separation witnesses**: concrete `2 × 2` rational matrices, two-dimensional algebras
  (`CommStraightAlg`, `LeftProjAlg`, `SwapProdAlg`), and three-dimensional cross-product algebras
  (`CrossProductAlg`) over `ℚ` and `ZMod 2` separating the square-map classes.

## Main declarations

- `PaperLib.NonAssocAlgebra.mulSelfMap`, `PaperLib.NonAssocAlgebra.IsEndoCommutative`,
  `PaperLib.NonAssocAlgebra.IsMedial`, `PaperLib.NonAssocAlgebra.IsSquareRootable`,
  `PaperLib.NonAssocAlgebra.IsSquareAdditive`, `PaperLib.NonAssocAlgebra.IsZeropotent`,
  `PaperLib.NonAssocAlgebra.IsZeroMul`, `PaperLib.NonAssocAlgebra.IsTwoSidedIdentity`,
  `PaperLib.NonAssocAlgebra.IsUnitalMul`, `PaperLib.NonAssocAlgebra.IsCommutativeMul`,
  `PaperLib.NonAssocAlgebra.IsAssociativeMul`, `PaperLib.NonAssocAlgebra.IsCurled`,
  `PaperLib.NonAssocAlgebra.IsStraight`, `PaperLib.NonAssocAlgebra.derivedSquareSubmodule`,
  `PaperLib.NonAssocAlgebra.productRank`
- `PaperLib.NonAssocAlgebra.mulSelfAddMonoidHom`, `PaperLib.NonAssocAlgebra.mulSelfMulHom`,
  `PaperLib.NonAssocAlgebra.mul_self_of_booleanRing`, `PaperLib.NonAssocAlgebra.mul_self_zmod_two`,
  `PaperLib.NonAssocAlgebra.two_eq_zero_of_forall_mul_self`,
  `PaperLib.NonAssocAlgebra.exists_nonUnitalAlgHom_mulSelfMap_iff`
- `PaperLib.NonAssocAlgebra.IsMedial.isEndoCommutative`,
  `PaperLib.NonAssocAlgebra.isMedial_of_isCommutativeMul_of_isAssociativeMul`,
  `PaperLib.NonAssocAlgebra.mul_mul_eq_zero_of_isZeropotent_of_span_pair`,
  `PaperLib.NonAssocAlgebra.isMedial_of_isZeropotent_of_span_pair`,
  `PaperLib.NonAssocAlgebra.isSquareAdditive_iff_mul_add_mul_comm_eq_zero`,
  `PaperLib.NonAssocAlgebra.isTwoSidedIdentity_unique`,
  `PaperLib.NonAssocAlgebra.isScalarTower_zmod_two`,
  `PaperLib.NonAssocAlgebra.smulCommClass_zmod_two`,
  `PaperLib.NonAssocAlgebra.linearMapOfAddMonoidHomZMod2`,
  `PaperLib.NonAssocAlgebra.nonUnitalAlgEquivOfRingEquivZMod2`
- `PaperLib.NonAssocAlgebra.nonUnitalAlgEquivLinearEquiv`,
  `PaperLib.NonAssocAlgebra.derivedSquareSubmodule_map`,
  `PaperLib.NonAssocAlgebra.derivedSquareSubmoduleEquiv`,
  `PaperLib.NonAssocAlgebra.productRank_congr`
- `PaperLib.NonAssocAlgebra.OfBilin`, `PaperLib.NonAssocAlgebra.CommStraightAlg`,
  `PaperLib.NonAssocAlgebra.LeftProjAlg`, `PaperLib.NonAssocAlgebra.SwapProdAlg`,
  `PaperLib.NonAssocAlgebra.CrossProductAlg`
-/

public section

namespace PaperLib.NonAssocAlgebra

/-! ### 1. Square-Map Properties, Curledness, and Product Rank -/

section SquareProperties

/-- The square map `x ↦ x * x` of a multiplicative magma `A`. -/
@[expose] def mulSelfMap (A : Type*) [Mul A] (x : A) : A := x * x

/-- Definitional expansion of `PaperLib.NonAssocAlgebra.mulSelfMap`. -/
theorem mulSelfMap_def (A : Type*) [Mul A] : mulSelfMap A = fun x ↦ x * x := rfl

@[simp, grind =] theorem mulSelfMap_apply (A : Type*) [Mul A] (x : A) : mulSelfMap A x = x * x :=
  rfl

/-- A magma `A` is endo-commutative if `(x * x) * (y * y) = (x * y) * (x * y)` for all `x, y`. -/
class IsEndoCommutative (A : Type*) [Mul A] : Prop where
  /-- Squares commute with multiplication: `(x * x) * (y * y) = (x * y) * (x * y)`. -/
  mulSelf_mul_mulSelf : ∀ x y : A, (x * x) * (y * y) = (x * y) * (x * y)

@[grind =] theorem isEndoCommutative_iff (A : Type*) [Mul A] :
    IsEndoCommutative A ↔ ∀ x y : A, (x * x) * (y * y) = (x * y) * (x * y) :=
  ⟨fun h ↦ h.mulSelf_mul_mulSelf, fun h ↦ ⟨h⟩⟩

/-- A magma `A` is medial (or entropic) if `(x * y) * (u * v) = (x * u) * (y * v)` for all
`x, y, u, v : A`. -/
class IsMedial (A : Type*) [Mul A] : Prop where
  /-- The medial law `(x * y) * (u * v) = (x * u) * (y * v)`. -/
  mul_mul_mul_comm' : ∀ x y u v : A, (x * y) * (u * v) = (x * u) * (y * v)

@[grind =] theorem isMedial_iff (A : Type*) [Mul A] :
    IsMedial A ↔ ∀ x y u v : A, (x * y) * (u * v) = (x * u) * (y * v) :=
  ⟨fun h ↦ h.mul_mul_mul_comm', fun h ↦ ⟨h⟩⟩

/-- A magma `A` is square-rootable if every element `a : A` is of the form `x * x`. -/
class IsSquareRootable (A : Type*) [Mul A] : Prop where
  /-- Every element of `A` admits a multiplicative square root `x * x = a`. -/
  exists_mul_self : ∀ a : A, ∃ x : A, x * x = a

@[grind =] theorem isSquareRootable_iff (A : Type*) [Mul A] :
    IsSquareRootable A ↔ ∀ a : A, ∃ x : A, x * x = a := ⟨fun h ↦ h.exists_mul_self, fun h ↦ ⟨h⟩⟩

/-- `A` is square-rootable if and only if `mulSelfMap A` is surjective. -/
theorem isSquareRootable_iff_surjective (A : Type*) [Mul A] :
    IsSquareRootable A ↔ Function.Surjective (mulSelfMap A) := isSquareRootable_iff A

/-- A type `A` with addition and multiplication is square-additive if
`(x + y) * (x + y) = x * x + y * y` for all `x, y : A`. -/
class IsSquareAdditive (A : Type*) [Add A] [Mul A] : Prop where
  /-- Additivity of the square map: `(x + y) * (x + y) = x * x + y * y`. -/
  add_mul_self : ∀ x y : A, (x + y) * (x + y) = x * x + y * y

@[grind =] theorem isSquareAdditive_iff (A : Type*) [Add A] [Mul A] :
    IsSquareAdditive A ↔ ∀ x y : A, (x + y) * (x + y) = x * x + y * y :=
  ⟨fun h ↦ h.add_mul_self, fun h ↦ ⟨h⟩⟩

/-- A magma with zero `A` is zeropotent (or alternating) if `x * x = 0` for all `x : A`. -/
class IsZeropotent (A : Type*) [Mul A] [Zero A] : Prop where
  /-- Vanishing of all squares: `x * x = 0`. -/
  mul_self_eq_zero : ∀ x : A, x * x = 0

@[grind =] theorem isZeropotent_iff (A : Type*) [Mul A] [Zero A] :
    IsZeropotent A ↔ ∀ x : A, x * x = 0 := ⟨fun h ↦ h.mul_self_eq_zero, fun h ↦ ⟨h⟩⟩

/-- A magma with zero `A` has zero multiplication if `x * y = 0` for all `x, y : A`. -/
class IsZeroMul (A : Type*) [Mul A] [Zero A] : Prop where
  /-- Identical vanishing of multiplication: `x * y = 0`. -/
  mul_eq_zero : ∀ x y : A, x * y = 0

@[grind =] theorem isZeroMul_iff (A : Type*) [Mul A] [Zero A] :
    IsZeroMul A ↔ ∀ x y : A, x * y = 0 := ⟨fun h ↦ h.mul_eq_zero, fun h ↦ ⟨h⟩⟩

/-- An element `u : A` is a two-sided multiplicative identity if `u * x = x` and `x * u = x` for
all `x : A`. -/
@[expose]
def IsTwoSidedIdentity {A : Type*} [Mul A] (u : A) : Prop := ∀ x : A, u * x = x ∧ x * u = x

/-- Definitional expansion of `PaperLib.NonAssocAlgebra.IsTwoSidedIdentity`. -/
theorem isTwoSidedIdentity_def {A : Type*} [Mul A] (u : A) :
    IsTwoSidedIdentity u = (∀ x : A, u * x = x ∧ x * u = x) := rfl

@[grind =] theorem isTwoSidedIdentity_iff {A : Type*} [Mul A] (u : A) :
    IsTwoSidedIdentity u ↔ ∀ x : A, u * x = x ∧ x * u = x := Iff.rfl

/-- A magma `A` is unital if it admits a two-sided multiplicative identity element. -/
class IsUnitalMul (A : Type*) [Mul A] : Prop where
  /-- Existence of a two-sided multiplicative identity in `A`. -/
  exists_isTwoSidedIdentity : ∃ u : A, IsTwoSidedIdentity u

@[grind =] theorem isUnitalMul_iff (A : Type*) [Mul A] :
    IsUnitalMul A ↔ ∃ u : A, IsTwoSidedIdentity u :=
  ⟨fun h ↦ h.exists_isTwoSidedIdentity, fun h ↦ ⟨h⟩⟩

/-- Any `MulOneClass` is unital via `1`. -/
theorem IsUnitalMul.of_mulOneClass {A : Type*} [MulOneClass A] : IsUnitalMul A :=
  ⟨1, fun x ↦ ⟨one_mul x, mul_one x⟩⟩

/-- A magma `A` has commutative multiplication if `x * y = y * x` for all `x, y : A`. -/
class IsCommutativeMul (A : Type*) [Mul A] : Prop where
  /-- Commutativity of multiplication: `x * y = y * x`. -/
  mul_comm' : ∀ x y : A, x * y = y * x

@[grind =] theorem isCommutativeMul_iff (A : Type*) [Mul A] :
    IsCommutativeMul A ↔ ∀ x y : A, x * y = y * x := ⟨fun h ↦ h.mul_comm', fun h ↦ ⟨h⟩⟩

/-- Any `CommMagma` satisfies `IsCommutativeMul`. -/
theorem IsCommutativeMul.of_commMagma {A : Type*} [CommMagma A] : IsCommutativeMul A := ⟨mul_comm⟩

/-- A magma `A` has associative multiplication if `(x * y) * z = x * (y * z)` for all `x, y, z`. -/
class IsAssociativeMul (A : Type*) [Mul A] : Prop where
  /-- Associativity of multiplication: `(x * y) * z = x * (y * z)`. -/
  mul_assoc' : ∀ x y z : A, (x * y) * z = x * (y * z)

@[grind =] theorem isAssociativeMul_iff (A : Type*) [Mul A] :
    IsAssociativeMul A ↔ ∀ x y z : A, (x * y) * z = x * (y * z) :=
  ⟨fun h ↦ h.mul_assoc', fun h ↦ ⟨h⟩⟩

/-- Any `Semigroup` satisfies `IsAssociativeMul`. -/
theorem IsAssociativeMul.of_semigroup {A : Type*} [Semigroup A] : IsAssociativeMul A := ⟨mul_assoc⟩

/-- A magma `A` with an `R`-action is curled over `R` if for every `x : A` there exists `c : R`
such that `x * x = c • x`. -/
class IsCurled (R A : Type*) [SMul R A] [Mul A] : Prop where
  /-- Every square `x * x` is an `R`-scalar multiple `c • x` of `x`. -/
  exists_smul_eq_mul_self : ∀ x : A, ∃ c : R, x * x = c • x

@[grind =] theorem isCurled_iff (R A : Type*) [SMul R A] [Mul A] :
    IsCurled R A ↔ ∀ x : A, ∃ c : R, x * x = c • x :=
  ⟨fun h ↦ h.exists_smul_eq_mul_self, fun h ↦ ⟨h⟩⟩

/-- A magma `A` with an `R`-action is straight over `R` if it is not curled over `R`. -/
@[expose] def IsStraight (R A : Type*) [SMul R A] [Mul A] : Prop := ¬ IsCurled R A

/-- Definitional expansion of `PaperLib.NonAssocAlgebra.IsStraight`. -/
theorem isStraight_def (R A : Type*) [SMul R A] [Mul A] : IsStraight R A = (¬ IsCurled R A) := rfl

@[simp, grind =] theorem isStraight_iff (R A : Type*) [SMul R A] [Mul A] :
    IsStraight R A ↔ ¬ IsCurled R A := Iff.rfl

/-- `A` is straight over `R` iff there exists `x : A` with `x * x ≠ c • x` for all `c : R`. -/
theorem isStraight_iff_exists (R A : Type*) [SMul R A] [Mul A] :
    IsStraight R A ↔ ∃ x : A, ∀ c : R, x * x ≠ c • x := by
  simp only [isStraight_iff, isCurled_iff]; push Not; rfl

end SquareProperties

section DerivedSquareSubmodule

/-- The derived square submodule `A² = span_R {x * y | x, y : A}` generated by all pairwise
products in `A`. -/
@[expose] def derivedSquareSubmodule (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : Submodule R A := Submodule.span R {z : A | ∃ x y : A, x * y = z}

/-- Definitional expansion of `PaperLib.NonAssocAlgebra.derivedSquareSubmodule`. -/
theorem derivedSquareSubmodule_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] :
    derivedSquareSubmodule R A = Submodule.span R {z : A | ∃ x y : A, x * y = z} := rfl

/-- Every product `x * y` belongs to `derivedSquareSubmodule R A`. -/
theorem mul_mem_derivedSquareSubmodule {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (x y : A) :
    x * y ∈ derivedSquareSubmodule R A := Submodule.subset_span ⟨x, y, rfl⟩

/-- `derivedSquareSubmodule R A ≤ M` if and only if `M` contains every product `x * y`. -/
theorem derivedSquareSubmodule_le_iff {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] {M : Submodule R A} :
    derivedSquareSubmodule R A ≤ M ↔ ∀ x y : A, x * y ∈ M := by
  rw [derivedSquareSubmodule_def, Submodule.span_le]
  exact ⟨fun h x y ↦ h ⟨x, y, rfl⟩, fun h _ ⟨x, y, hz⟩ ↦ hz ▸ h x y⟩

/-- The product rank `finrank_R (A²)` of a nonassociative `R`-algebra `A`. -/
@[expose] noncomputable def productRank (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : ℕ := Module.finrank R (derivedSquareSubmodule R A)

/-- Definitional expansion of `PaperLib.NonAssocAlgebra.productRank`. -/
theorem productRank_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : productRank R A = Module.finrank R (derivedSquareSubmodule R A) := rfl

/-- Over a field `F`, the product rank of a finite-dimensional nonassociative `F`-algebra `A` is
at most `Module.finrank F A`. -/
theorem productRank_le_finrank (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [Module.Finite F A] : productRank F A ≤ Module.finrank F A :=
  Submodule.finrank_le (derivedSquareSubmodule F A)

end DerivedSquareSubmodule

/-! ### 2. Polarization and Endomorphism Properties of the Square Map -/

section Polarization

/-- The square map sends `0` to `0` in any magma with zero multiplication. -/
theorem mulSelfMap_zero {A : Type*} [MulZeroClass A] : mulSelfMap A 0 = 0 := zero_mul (0 : A)

/-- The square map is even: `(-x)² = x²`. -/
theorem mulSelfMap_neg {A : Type*} [NonUnitalNonAssocRing A] (x : A) :
    mulSelfMap A (-x) = mulSelfMap A x := neg_mul_neg x x

/-- Quadratic homogeneity `(c • x)² = (c * c) • x²` of the square map under bilinear scalar
multiplication. -/
theorem mulSelfMap_smul {R A : Type*} [Monoid R] [Mul A] [MulAction R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (c : R) (x : A) :
    mulSelfMap A (c • x) = (c * c) • mulSelfMap A x := by
  simp only [mulSelfMap_apply, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Polarization identity `(x + y)² - x² - y² = x * y + y * x` in any non-unital nonassociative
ring. -/
theorem add_mul_self_sub {A : Type*} [NonUnitalNonAssocRing A] (x y : A) :
    (x + y) * (x + y) - x * x - y * y = x * y + y * x := by
  rw [add_mul, mul_add, mul_add]; abel

/-- Bundled additive monoid endomorphism `x ↦ x * x` when `A` is square-additive. -/
@[expose] def mulSelfAddMonoidHom (A : Type*) [NonUnitalNonAssocSemiring A] [IsSquareAdditive A] :
    A →+ A where
  toFun := mulSelfMap A
  map_zero' := mulSelfMap_zero
  map_add' := IsSquareAdditive.add_mul_self

@[simp, grind =] theorem mulSelfAddMonoidHom_apply (A : Type*) [NonUnitalNonAssocSemiring A]
    [IsSquareAdditive A] (x : A) : mulSelfAddMonoidHom A x = x * x := rfl

/-- `A` is square-additive iff `mulSelfMap A` underlies an additive monoid endomorphism `A →+ A`. -/
theorem isSquareAdditive_iff_exists_addMonoidHom (A : Type*) [NonUnitalNonAssocSemiring A] :
    IsSquareAdditive A ↔ ∃ φ : A →+ A, ∀ x : A, φ x = mulSelfMap A x :=
  ⟨fun _ ↦ ⟨mulSelfAddMonoidHom A, fun _ ↦ rfl⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨fun x y ↦ by simpa only [hφ, mulSelfMap_apply] using map_add φ x y⟩⟩

/-- Bundled multiplicative endomorphism `x ↦ x * x` when `A` is endo-commutative. -/
@[expose] def mulSelfMulHom (A : Type*) [Mul A] [IsEndoCommutative A] : A →ₙ* A where
  toFun := mulSelfMap A
  map_mul' x y := (IsEndoCommutative.mulSelf_mul_mulSelf x y).symm

@[simp, grind =] theorem mulSelfMulHom_apply (A : Type*) [Mul A] [IsEndoCommutative A] (x : A) :
    mulSelfMulHom A x = x * x := rfl

/-- `A` is endo-commutative iff `mulSelfMap A` underlies a multiplicative endomorphism `A →ₙ* A`. -/
theorem isEndoCommutative_iff_exists_mulHom (A : Type*) [Mul A] :
    IsEndoCommutative A ↔ ∃ ψ : A →ₙ* A, ∀ x : A, ψ x = mulSelfMap A x :=
  ⟨fun _ ↦ ⟨mulSelfMulHom A, fun _ ↦ rfl⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨fun x y ↦ by simpa only [hψ, mulSelfMap_apply] using (map_mul ψ x y).symm⟩⟩

/-- Every element `c` of a `BooleanRing` satisfies `c * c = c`. -/
theorem mul_self_of_booleanRing {R : Type*} [BooleanRing R] (c : R) : c * c = c :=
  BooleanRing.mul_self c

/-- Every element `c` of `ZMod 2` satisfies `c * c = c`. -/
theorem mul_self_zmod_two (c : ZMod 2) : c * c = c := by decide +revert

/-- In any ring `R` satisfying `∀ c : R, c * c = c`, one has `(2 : R) = 0`. -/
theorem two_eq_zero_of_forall_mul_self {R : Type*} [Ring R] (hbool : ∀ c : R, c * c = c) :
    (2 : R) = 0 := by
  have h : (2 : R) + 0 = 2 + 2 := by
    calc
      (2 : R) + 0 = (1 + 1) * (1 + 1) := by rw [add_zero, ← one_add_one_eq_two, hbool]
      _ = 2 + 2 := by rw [mul_add, add_mul, one_mul, one_add_one_eq_two]
  exact (add_left_cancel h).symm

/-- Over a scalar monoid satisfying `∀ c : R, c * c = c`, the square map is `R`-homogeneous:
`mulSelfMap A (c • x) = c • mulSelfMap A x`. -/
theorem mulSelfMap_smul_of_forall_mul_self {R A : Type*} [Monoid R] [Mul A] [MulAction R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (hbool : ∀ c : R, c * c = c) (c : R) (x : A) :
    mulSelfMap A (c • x) = c • mulSelfMap A x := by rw [mulSelfMap_smul, hbool]

/-- Over a ring `R` satisfying `∀ c : R, c * c = c`, `mulSelfMap A` underlies a non-unital
`R`-algebra endomorphism `A →ₙₐ[R] A` iff `A` is both commutative and endo-commutative. -/
theorem exists_nonUnitalAlgHom_mulSelfMap_iff {R A : Type*} [Ring R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (hbool : ∀ c : R, c * c = c) :
    (∃ f : A →ₙₐ[R] A, ∀ x : A, f x = mulSelfMap A x) ↔
      IsCommutativeMul A ∧ IsEndoCommutative A := by
  have h2R : (2 : R) = 0 := two_eq_zero_of_forall_mul_self hbool
  have hadd_self : ∀ a : A, a + a = 0 := fun a ↦ by
    calc
      a + a = (1 : R) • a + (1 : R) • a := by rw [one_smul]
      _ = (2 : R) • a := by rw [← add_smul, one_add_one_eq_two]
      _ = 0 := by rw [h2R, zero_smul]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x y ↦ ?_⟩⟩
    · have hadd : (x + y) * (x + y) = x * x + y * y := by
        simpa only [hf, mulSelfMap_apply] using map_add f x y
      have hpol : x * y + y * x = 0 := by rw [← add_mul_self_sub, hadd, sub_sub, sub_self]
      calc
        x * y = x * y + (y * x + y * x) := by rw [hadd_self (y * x), add_zero]
        _ = (x * y + y * x) + y * x := (add_assoc _ _ _).symm
        _ = y * x := by rw [hpol, zero_add]
    · simpa only [hf, mulSelfMap_apply] using (map_mul f x y).symm
  · rintro ⟨hcomm, hendo⟩
    refine ⟨{
      toFun := mulSelfMap A
      map_smul' := mulSelfMap_smul_of_forall_mul_self hbool
      map_zero' := mulSelfMap_zero
      map_add' := fun x y ↦ by
        have hpol := add_mul_self_sub x y
        rw [hcomm.mul_comm' y x, hadd_self (x * y), sub_sub, sub_eq_zero] at hpol
        simpa only [mulSelfMap_apply] using hpol
      map_mul' := fun x y ↦ (hendo.mulSelf_mul_mulSelf x y).symm }, fun _ ↦ rfl⟩

/-- Over a `BooleanRing`, `mulSelfMap A` is a non-unital `R`-algebra endomorphism iff `A` is
commutative and endo-commutative. -/
theorem exists_nonUnitalAlgHom_mulSelfMap_iff_of_booleanRing {R A : Type*} [BooleanRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    (∃ f : A →ₙₐ[R] A, ∀ x : A, f x = mulSelfMap A x) ↔
      IsCommutativeMul A ∧ IsEndoCommutative A :=
  exists_nonUnitalAlgHom_mulSelfMap_iff mul_self_of_booleanRing

/-- Over `ZMod 2`, `mulSelfMap A` is a non-unital `ZMod 2`-algebra endomorphism iff `A` is
commutative and endo-commutative. -/
theorem exists_nonUnitalAlgHom_mulSelfMap_zmod_two_iff {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] [IsScalarTower (ZMod 2) A A] [SMulCommClass (ZMod 2) A A] :
    (∃ f : A →ₙₐ[ZMod 2] A, ∀ x : A, f x = mulSelfMap A x) ↔
      IsCommutativeMul A ∧ IsEndoCommutative A :=
  exists_nonUnitalAlgHom_mulSelfMap_iff mul_self_zmod_two

end Polarization

/-! ### 3. Implication Hierarchy, Identity Uniqueness, Closure, and `ZMod 2`-Bilinearity -/

section Hierarchy

/-- Every medial magma is endo-commutative. -/
theorem IsMedial.isEndoCommutative {A : Type*} [Mul A] (h : IsMedial A) : IsEndoCommutative A :=
  ⟨fun x y ↦ h.mul_mul_mul_comm' x x y y⟩

/-- Every magma whose multiplication is both commutative and associative is medial. -/
theorem isMedial_of_isCommutativeMul_of_isAssociativeMul {A : Type*} [Mul A]
    (hcomm : IsCommutativeMul A) (hassoc : IsAssociativeMul A) : IsMedial A :=
  ⟨fun x y u v ↦ by
    rw [hassoc.mul_assoc' x y (u * v), ← hassoc.mul_assoc' y u v, hcomm.mul_comm' y u,
      hassoc.mul_assoc' u y v, ← hassoc.mul_assoc' x u (y * v)]⟩

/-- Every magma whose multiplication is both commutative and associative is endo-commutative. -/
theorem isEndoCommutative_of_isCommutativeMul_of_isAssociativeMul {A : Type*} [Mul A]
    (hcomm : IsCommutativeMul A) (hassoc : IsAssociativeMul A) : IsEndoCommutative A :=
  (isMedial_of_isCommutativeMul_of_isAssociativeMul hcomm hassoc).isEndoCommutative

/-- Every `CommSemigroup` is medial. -/
theorem IsMedial.of_commSemigroup {A : Type*} [CommSemigroup A] : IsMedial A :=
  isMedial_of_isCommutativeMul_of_isAssociativeMul
    IsCommutativeMul.of_commMagma IsAssociativeMul.of_semigroup

/-- Every `CommSemigroup` is endo-commutative. -/
theorem IsEndoCommutative.of_commSemigroup {A : Type*} [CommSemigroup A] : IsEndoCommutative A :=
  IsMedial.of_commSemigroup.isEndoCommutative

/-- Zero multiplication implies zeropotency. -/
theorem IsZeroMul.isZeropotent {A : Type*} [Mul A] [Zero A] (h : IsZeroMul A) : IsZeropotent A :=
  ⟨fun x ↦ h.mul_eq_zero x x⟩

/-- Zero multiplication implies mediality. -/
theorem IsZeroMul.isMedial {A : Type*} [Mul A] [Zero A] (h : IsZeroMul A) : IsMedial A :=
  ⟨fun x y u v ↦ by rw [h.mul_eq_zero (x * y), h.mul_eq_zero (x * u)]⟩

/-- Zero multiplication implies endo-commutativity. -/
theorem IsZeroMul.isEndoCommutative {A : Type*} [Mul A] [Zero A] (h : IsZeroMul A) :
    IsEndoCommutative A := h.isMedial.isEndoCommutative

/-- Zero multiplication implies square-additivity. -/
theorem IsZeroMul.isSquareAdditive {A : Type*} [AddZeroClass A] [Mul A] (h : IsZeroMul A) :
    IsSquareAdditive A :=
  ⟨fun x y ↦ by rw [h.mul_eq_zero, h.mul_eq_zero, h.mul_eq_zero, add_zero]⟩

/-- Zero multiplication implies commutativity. -/
theorem IsZeroMul.isCommutativeMul {A : Type*} [Mul A] [Zero A] (h : IsZeroMul A) :
    IsCommutativeMul A := ⟨fun x y ↦ by rw [h.mul_eq_zero, h.mul_eq_zero]⟩

/-- Zero multiplication implies associativity. -/
theorem IsZeroMul.isAssociativeMul {A : Type*} [Mul A] [Zero A] (h : IsZeroMul A) :
    IsAssociativeMul A := ⟨fun x y z ↦ by rw [h.mul_eq_zero, h.mul_eq_zero]⟩

/-- Zero multiplication implies curledness over any scalar type with `0 • x = 0`. -/
theorem IsZeroMul.isCurled (R : Type*) {A : Type*} [Zero R] [AddZeroClass A] [Mul A]
    [SMulWithZero R A] (h : IsZeroMul A) : IsCurled R A :=
  ⟨fun x ↦ ⟨0, by rw [h.mul_eq_zero, zero_smul]⟩⟩

/-- Every zeropotent magma with zero multiplication by `0` is endo-commutative. -/
theorem IsZeropotent.isEndoCommutative {A : Type*} [MulZeroClass A] (h : IsZeropotent A) :
    IsEndoCommutative A :=
  ⟨fun x y ↦ by
    rw [h.mul_self_eq_zero x, h.mul_self_eq_zero y, h.mul_self_eq_zero (x * y), zero_mul]⟩

/-- Every zeropotent additive magma with `0 + 0 = 0` is square-additive. -/
theorem IsZeropotent.isSquareAdditive {A : Type*} [AddZeroClass A] [Mul A]
    (h : IsZeropotent A) : IsSquareAdditive A :=
  ⟨fun x y ↦ by rw [h.mul_self_eq_zero, h.mul_self_eq_zero, h.mul_self_eq_zero, add_zero]⟩

/-- Every zeropotent algebra is curled (via the scalar `0`). -/
theorem IsZeropotent.isCurled (R : Type*) {A : Type*} [Zero R] [AddZeroClass A] [Mul A]
    [SMulWithZero R A] (h : IsZeropotent A) : IsCurled R A :=
  ⟨fun x ↦ ⟨0, by rw [h.mul_self_eq_zero, zero_smul]⟩⟩

private theorem exists_smul_eq_mul_of_isZeropotent_of_span_pair {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (hzero : IsZeropotent A) {e f : A} (hspan : Submodule.span R ({e, f} : Set A) = ⊤)
    (x y : A) : ∃ c : R, x * y = c • (e * f) := by
  obtain ⟨x₁, x₂, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top : x ∈ _)
  obtain ⟨y₁, y₂, rfl⟩ := Submodule.mem_span_pair.mp (hspan ▸ Submodule.mem_top : y ∈ _)
  have hfe : f * e = -(e * f) := by
    refine eq_neg_of_add_eq_zero_right ?_
    rw [← add_mul_self_sub, hzero.mul_self_eq_zero, hzero.mul_self_eq_zero,
      hzero.mul_self_eq_zero, sub_zero, sub_zero]
  refine ⟨x₁ * y₂ - x₂ * y₁, ?_⟩
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    hzero.mul_self_eq_zero e, hzero.mul_self_eq_zero f, hfe, smul_zero, smul_neg,
    zero_add, add_zero]
  rw [sub_smul, mul_comm y₁ x₂, mul_comm y₂ x₁, add_comm, ← sub_eq_add_neg]

/-- In any zeropotent nonassociative `R`-algebra generated as an `R`-module by two elements `e, f`,
every product of two products `(x * y) * (u * v)` vanishes. -/
theorem mul_mul_eq_zero_of_isZeropotent_of_span_pair {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (hzero : IsZeropotent A) {e f : A} (hspan : Submodule.span R ({e, f} : Set A) = ⊤)
    (x y u v : A) : (x * y) * (u * v) = 0 := by
  obtain ⟨c₁, hc₁⟩ := exists_smul_eq_mul_of_isZeropotent_of_span_pair hzero hspan x y
  obtain ⟨c₂, hc₂⟩ := exists_smul_eq_mul_of_isZeropotent_of_span_pair hzero hspan u v
  rw [hc₁, hc₂, smul_mul_assoc, mul_smul_comm, smul_smul, hzero.mul_self_eq_zero, smul_zero]

/-- Every zeropotent nonassociative `R`-algebra generated as an `R`-module by at most two elements
is medial. -/
theorem isMedial_of_isZeropotent_of_span_pair {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (hzero : IsZeropotent A) {e f : A} (hspan : Submodule.span R ({e, f} : Set A) = ⊤) :
    IsMedial A :=
  ⟨fun x y u v ↦ by
    rw [mul_mul_eq_zero_of_isZeropotent_of_span_pair hzero hspan x y u v,
      mul_mul_eq_zero_of_isZeropotent_of_span_pair hzero hspan x u y v]⟩

/-- A non-unital nonassociative ring `A` is square-additive iff `x * y + y * x = 0` for all
`x, y : A`. -/
theorem isSquareAdditive_iff_mul_add_mul_comm_eq_zero {A : Type*} [NonUnitalNonAssocRing A] :
    IsSquareAdditive A ↔ ∀ x y : A, x * y + y * x = 0 := by
  rw [isSquareAdditive_iff]
  exact forall₂_congr fun x y ↦ by rw [← add_mul_self_sub x y, sub_sub, sub_eq_zero]

/-- When `a + a = 0` for all `a : A`, `A` is square-additive if and only if `A` is commutative. -/
theorem isSquareAdditive_iff_isCommutativeMul_of_add_self_eq_zero {A : Type*}
    [NonUnitalNonAssocSemiring A] (h2 : ∀ a : A, a + a = 0) :
    IsSquareAdditive A ↔ IsCommutativeMul A := by
  rw [isSquareAdditive_iff, isCommutativeMul_iff]
  constructor
  · intro h x y
    have hexp : (x * x + y * y) + (x * y + y * x) = x * x + y * y := by
      calc
        (x * x + y * y) + (x * y + y * x) = (x + y) * (x + y) := by
          rw [add_mul, mul_add, mul_add]; ac_rfl
        _ = x * x + y * y := h x y
    have hsum : x * y + y * x = 0 := by
      calc
        x * y + y * x = ((x * x + y * y) + (x * x + y * y)) + (x * y + y * x) := by
          rw [h2, zero_add]
        _ = (x * x + y * y) + ((x * x + y * y) + (x * y + y * x)) := add_assoc _ _ _
        _ = (x * x + y * y) + (x * x + y * y) := by rw [hexp]
        _ = 0 := h2 _
    calc
      x * y = x * y + (y * x + y * x) := by rw [h2, add_zero]
      _ = (x * y + y * x) + y * x := (add_assoc _ _ _).symm
      _ = y * x := by rw [hsum, zero_add]
  · intro h x y
    calc
      (x + y) * (x + y) = (x * x + y * y) + (x * y + y * x) := by
        rw [add_mul, mul_add, mul_add]; ac_rfl
      _ = x * x + y * y := by rw [h y x, h2 (x * y), add_zero]

/-- Over `ZMod 2`, `A` is square-additive if and only if `A` is commutative. -/
theorem isSquareAdditive_iff_isCommutativeMul_zmod_two {A : Type*}
    [NonUnitalNonAssocSemiring A] [Module (ZMod 2) A] :
    IsSquareAdditive A ↔ IsCommutativeMul A := by
  refine isSquareAdditive_iff_isCommutativeMul_of_add_self_eq_zero fun a ↦ ?_
  calc
    a + a = (1 : ZMod 2) • a + (1 : ZMod 2) • a := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • a := (add_smul 1 1 a).symm
    _ = 0 := by
      have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
      rw [h11, zero_smul]

/-- When `2` is torsion-free on `A` (`∀ a : A, a + a = 0 → a = 0`), `A` is square-additive iff
`A` is zeropotent. -/
theorem isSquareAdditive_iff_isZeropotent_of_add_self_eq_zero_imp {A : Type*}
    [NonUnitalNonAssocRing A] (h2 : ∀ a : A, a + a = 0 → a = 0) :
    IsSquareAdditive A ↔ IsZeropotent A :=
  ⟨fun h ↦ ⟨fun x ↦ h2 (x * x) (isSquareAdditive_iff_mul_add_mul_comm_eq_zero.mp h x x)⟩,
    IsZeropotent.isSquareAdditive⟩

/-- Uniqueness of a two-sided multiplicative identity in any magma `A`. -/
theorem isTwoSidedIdentity_unique {A : Type*} [Mul A] {u u' : A}
    (hu : IsTwoSidedIdentity u) (hu' : IsTwoSidedIdentity u') : u = u' :=
  ((hu' u).2).symm.trans (hu u').1

/-- If `A` is unital, its derived square submodule `A²` is `⊤`. -/
theorem derivedSquareSubmodule_eq_top_of_isUnitalMul {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (h : IsUnitalMul A) :
    derivedSquareSubmodule R A = ⊤ := by
  obtain ⟨u, hu⟩ := h.exists_isTwoSidedIdentity
  rw [Submodule.eq_top_iff']; intro x; rw [← (hu x).1]; exact mul_mem_derivedSquareSubmodule u x

/-- If `A` is unital, its product rank equals `Module.finrank R A`. -/
theorem productRank_eq_finrank_of_isUnitalMul {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (h : IsUnitalMul A) :
    productRank R A = Module.finrank R A := by
  rw [productRank_def, derivedSquareSubmodule_eq_top_of_isUnitalMul h]
  exact LinearEquiv.finrank_eq Submodule.topEquiv

end Hierarchy

section ProductAndSubalgebraInheritance

variable {ι : Type*} {P : ι → Type*}

/-- Indexed product inheritance for `IsEndoCommutative`. -/
instance instIsEndoCommutativePi [∀ i, Mul (P i)] [∀ i, IsEndoCommutative (P i)] :
    IsEndoCommutative (∀ i, P i) :=
  ⟨fun f g ↦ funext fun i ↦ IsEndoCommutative.mulSelf_mul_mulSelf (f i) (g i)⟩

/-- Indexed product inheritance for `IsMedial`. -/
instance instIsMedialPi [∀ i, Mul (P i)] [∀ i, IsMedial (P i)] : IsMedial (∀ i, P i) :=
  ⟨fun f g u v ↦ funext fun i ↦ IsMedial.mul_mul_mul_comm' (f i) (g i) (u i) (v i)⟩

/-- Indexed product inheritance for `IsSquareRootable`. -/
instance instIsSquareRootablePi [∀ i, Mul (P i)] [∀ i, IsSquareRootable (P i)] :
    IsSquareRootable (∀ i, P i) :=
  ⟨fun a ↦ ⟨fun i ↦ (IsSquareRootable.exists_mul_self (a i)).choose,
    funext fun i ↦ (IsSquareRootable.exists_mul_self (a i)).choose_spec⟩⟩

/-- Indexed product inheritance for `IsSquareAdditive`. -/
instance instIsSquareAdditivePi [∀ i, Add (P i)] [∀ i, Mul (P i)] [∀ i, IsSquareAdditive (P i)] :
    IsSquareAdditive (∀ i, P i) :=
  ⟨fun f g ↦ funext fun i ↦ IsSquareAdditive.add_mul_self (f i) (g i)⟩

/-- Indexed product inheritance for `IsZeropotent`. -/
instance instIsZeropotentPi [∀ i, Mul (P i)] [∀ i, Zero (P i)] [∀ i, IsZeropotent (P i)] :
    IsZeropotent (∀ i, P i) := ⟨fun f ↦ funext fun i ↦ IsZeropotent.mul_self_eq_zero (f i)⟩

/-- Indexed product inheritance for `IsUnitalMul`. -/
instance instIsUnitalMulPi [∀ i, Mul (P i)] [∀ i, IsUnitalMul (P i)] : IsUnitalMul (∀ i, P i) :=
  ⟨⟨fun i ↦ (IsUnitalMul.exists_isTwoSidedIdentity (A := P i)).choose, fun x ↦
    ⟨funext fun i ↦ ((IsUnitalMul.exists_isTwoSidedIdentity (A := P i)).choose_spec (x i)).1,
     funext fun i ↦ ((IsUnitalMul.exists_isTwoSidedIdentity (A := P i)).choose_spec (x i)).2⟩⟩⟩

/-- Indexed product inheritance for `IsCommutativeMul`. -/
instance instIsCommutativeMulPi [∀ i, Mul (P i)] [∀ i, IsCommutativeMul (P i)] :
    IsCommutativeMul (∀ i, P i) := ⟨fun f g ↦ funext fun i ↦ IsCommutativeMul.mul_comm' (f i) (g i)⟩

/-- Indexed product inheritance for `IsAssociativeMul`. -/
instance instIsAssociativeMulPi [∀ i, Mul (P i)] [∀ i, IsAssociativeMul (P i)] :
    IsAssociativeMul (∀ i, P i) :=
  ⟨fun f g h ↦ funext fun i ↦ IsAssociativeMul.mul_assoc' (f i) (g i) (h i)⟩

variable {A B : Type*}

/-- Binary product inheritance for `IsEndoCommutative`. -/
instance instIsEndoCommutativeProd [Mul A] [Mul B] [IsEndoCommutative A] [IsEndoCommutative B] :
    IsEndoCommutative (A × B) :=
  ⟨fun x y ↦ Prod.ext (IsEndoCommutative.mulSelf_mul_mulSelf x.1 y.1)
    (IsEndoCommutative.mulSelf_mul_mulSelf x.2 y.2)⟩

/-- Binary product inheritance for `IsMedial`. -/
instance instIsMedialProd [Mul A] [Mul B] [IsMedial A] [IsMedial B] : IsMedial (A × B) :=
  ⟨fun x y u v ↦ Prod.ext (IsMedial.mul_mul_mul_comm' x.1 y.1 u.1 v.1)
    (IsMedial.mul_mul_mul_comm' x.2 y.2 u.2 v.2)⟩

/-- Binary product inheritance for `IsSquareRootable`. -/
instance instIsSquareRootableProd [Mul A] [Mul B] [IsSquareRootable A] [IsSquareRootable B] :
    IsSquareRootable (A × B) :=
  ⟨fun a ↦ let ⟨x₁, hx₁⟩ := IsSquareRootable.exists_mul_self a.1
    let ⟨x₂, hx₂⟩ := IsSquareRootable.exists_mul_self a.2; ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩⟩

/-- Binary product inheritance for `IsSquareAdditive`. -/
instance instIsSquareAdditiveProd [Add A] [Mul A] [Add B] [Mul B]
    [IsSquareAdditive A] [IsSquareAdditive B] : IsSquareAdditive (A × B) :=
  ⟨fun x y ↦ Prod.ext (IsSquareAdditive.add_mul_self x.1 y.1)
    (IsSquareAdditive.add_mul_self x.2 y.2)⟩

/-- Binary product inheritance for `IsZeropotent`. -/
instance instIsZeropotentProd [Mul A] [Zero A] [Mul B] [Zero B]
    [IsZeropotent A] [IsZeropotent B] : IsZeropotent (A × B) :=
  ⟨fun x ↦ Prod.ext (IsZeropotent.mul_self_eq_zero x.1) (IsZeropotent.mul_self_eq_zero x.2)⟩

/-- Binary product inheritance for `IsUnitalMul`. -/
instance instIsUnitalMulProd [Mul A] [Mul B] [IsUnitalMul A] [IsUnitalMul B] :
    IsUnitalMul (A × B) :=
  ⟨let ⟨u₁, hu₁⟩ := IsUnitalMul.exists_isTwoSidedIdentity (A := A)
    let ⟨u₂, hu₂⟩ := IsUnitalMul.exists_isTwoSidedIdentity (A := B)
    ⟨(u₁, u₂), fun x ↦ ⟨Prod.ext (hu₁ x.1).1 (hu₂ x.2).1, Prod.ext (hu₁ x.1).2 (hu₂ x.2).2⟩⟩⟩

/-- Binary product inheritance for `IsCommutativeMul`. -/
instance instIsCommutativeMulProd [Mul A] [Mul B] [IsCommutativeMul A] [IsCommutativeMul B] :
    IsCommutativeMul (A × B) :=
  ⟨fun x y ↦ Prod.ext (IsCommutativeMul.mul_comm' x.1 y.1) (IsCommutativeMul.mul_comm' x.2 y.2)⟩

/-- Binary product inheritance for `IsAssociativeMul`. -/
instance instIsAssociativeMulProd [Mul A] [Mul B] [IsAssociativeMul A] [IsAssociativeMul B] :
    IsAssociativeMul (A × B) :=
  ⟨fun x y z ↦ Prod.ext (IsAssociativeMul.mul_assoc' x.1 y.1 z.1)
    (IsAssociativeMul.mul_assoc' x.2 y.2 z.2)⟩

end ProductAndSubalgebraInheritance

section SubalgebraInheritance

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- Non-unital subalgebra inheritance for `IsEndoCommutative`. -/
instance instIsEndoCommutativeNonUnitalSubalgebra [IsEndoCommutative A]
    (S : NonUnitalSubalgebra R A) : IsEndoCommutative S :=
  ⟨fun x y ↦ Subtype.ext <| IsEndoCommutative.mulSelf_mul_mulSelf x.1 y.1⟩

/-- Non-unital subalgebra inheritance for `IsMedial`. -/
instance instIsMedialNonUnitalSubalgebra [IsMedial A] (S : NonUnitalSubalgebra R A) : IsMedial S :=
  ⟨fun x y u v ↦ Subtype.ext <| IsMedial.mul_mul_mul_comm' x.1 y.1 u.1 v.1⟩

/-- Non-unital subalgebra inheritance for `IsSquareAdditive`. -/
instance instIsSquareAdditiveNonUnitalSubalgebra [IsSquareAdditive A]
    (S : NonUnitalSubalgebra R A) : IsSquareAdditive S :=
  ⟨fun x y ↦ Subtype.ext <| IsSquareAdditive.add_mul_self x.1 y.1⟩

/-- Non-unital subalgebra inheritance for `IsZeropotent`. -/
instance instIsZeropotentNonUnitalSubalgebra [IsZeropotent A] (S : NonUnitalSubalgebra R A) :
    IsZeropotent S := ⟨fun x ↦ Subtype.ext <| IsZeropotent.mul_self_eq_zero x.1⟩

/-- Non-unital subalgebra inheritance for `IsCommutativeMul`. -/
instance instIsCommutativeMulNonUnitalSubalgebra [IsCommutativeMul A]
    (S : NonUnitalSubalgebra R A) : IsCommutativeMul S :=
  ⟨fun x y ↦ Subtype.ext <| IsCommutativeMul.mul_comm' x.1 y.1⟩

/-- Non-unital subalgebra inheritance for `IsAssociativeMul`. -/
instance instIsAssociativeMulNonUnitalSubalgebra [IsAssociativeMul A]
    (S : NonUnitalSubalgebra R A) : IsAssociativeMul S :=
  ⟨fun x y z ↦ Subtype.ext <| IsAssociativeMul.mul_assoc' x.1 y.1 z.1⟩

/-- Non-unital subalgebra inheritance for `IsCurled`. -/
instance instIsCurledNonUnitalSubalgebra [IsCurled R A] (S : NonUnitalSubalgebra R A) :
    IsCurled R S :=
  ⟨fun x ↦ let ⟨c, hc⟩ := IsCurled.exists_smul_eq_mul_self (R := R) x.1; ⟨c, Subtype.ext hc⟩⟩

end SubalgebraInheritance

section ZModTwoBilinearity

private theorem zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by decide +revert

/-- Any bi-additive multiplication on a `ZMod 2`-module satisfies left scalar associativity
`(c • x) * y = c • (x * y)`. -/
theorem isScalarTower_zmod_two (A : Type*) [NonUnitalNonAssocSemiring A] [Module (ZMod 2) A] :
    IsScalarTower (ZMod 2) A A :=
  ⟨fun c x y ↦ by rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp⟩

/-- Any bi-additive multiplication on a `ZMod 2`-module satisfies right scalar commutativity
`c • (x * y) = x * (c • y)`. -/
theorem smulCommClass_zmod_two (A : Type*) [NonUnitalNonAssocSemiring A] [Module (ZMod 2) A] :
    SMulCommClass (ZMod 2) A A :=
  ⟨fun c x y ↦ by rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp⟩

/-- Any additive monoid homomorphism between `ZMod 2`-modules is automatically `ZMod 2`-linear. -/
@[expose] def linearMapOfAddMonoidHomZMod2 {M N : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    [AddCommMonoid N] [Module (ZMod 2) N] (f : M →+ N) : M →ₗ[ZMod 2] N where
  toFun := f; map_add' := map_add f
  map_smul' c x := by rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

@[simp, grind =] theorem linearMapOfAddMonoidHomZMod2_apply {M N : Type*} [AddCommMonoid M]
    [Module (ZMod 2) M] [AddCommMonoid N] [Module (ZMod 2) N] (f : M →+ N) (x : M) :
    linearMapOfAddMonoidHomZMod2 f x = f x := rfl

/-- Any non-unital ring homomorphism between `ZMod 2`-modules with bi-additive multiplication is
automatically a non-unital `ZMod 2`-algebra homomorphism. -/
@[expose] def nonUnitalAlgHomOfNonUnitalRingHomZMod2 {A B : Type*} [NonUnitalNonAssocSemiring A]
    [Module (ZMod 2) A] [NonUnitalNonAssocSemiring B] [Module (ZMod 2) B] (f : A →ₙ+* B) :
    A →ₙₐ[ZMod 2] B where
  toFun := f; map_zero' := map_zero f; map_add' := map_add f; map_mul' := map_mul f
  map_smul' c x := by rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

@[simp, grind =] theorem nonUnitalAlgHomOfNonUnitalRingHomZMod2_apply {A B : Type*}
    [NonUnitalNonAssocSemiring A] [Module (ZMod 2) A] [NonUnitalNonAssocSemiring B]
    [Module (ZMod 2) B] (f : A →ₙ+* B) (x : A) :
    nonUnitalAlgHomOfNonUnitalRingHomZMod2 f x = f x := rfl

/-- Any bi-additive multiplicative equivalence `A ≃+* B` between `ZMod 2`-modules with
bi-additive multiplication upgrades to a non-unital `ZMod 2`-algebra equivalence
`A ≃ₙₐ[ZMod 2] B`. -/
@[expose] def nonUnitalAlgEquivOfRingEquivZMod2 {A B : Type*} [NonUnitalNonAssocSemiring A]
    [Module (ZMod 2) A] [NonUnitalNonAssocSemiring B] [Module (ZMod 2) B] (e : A ≃+* B) :
    A ≃ₙₐ[ZMod 2] B where
  toRingEquiv := e
  map_smul' c x := by rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

@[simp, grind =] theorem nonUnitalAlgEquivOfRingEquivZMod2_apply {A B : Type*}
    [NonUnitalNonAssocSemiring A] [Module (ZMod 2) A] [NonUnitalNonAssocSemiring B]
    [Module (ZMod 2) B] (e : A ≃+* B) (x : A) :
    nonUnitalAlgEquivOfRingEquivZMod2 e x = e x := rfl

@[simp, grind =] theorem nonUnitalAlgEquivOfRingEquivZMod2_symm_apply {A B : Type*}
    [NonUnitalNonAssocSemiring A] [Module (ZMod 2) A] [NonUnitalNonAssocSemiring B]
    [Module (ZMod 2) B] (e : A ≃+* B) (y : B) :
    (nonUnitalAlgEquivOfRingEquivZMod2 e).symm y = e.symm y := rfl

end ZModTwoBilinearity

/-! ### 4. Isomorphism Invariance of Square-Map Properties and Product Rank -/

section Invariance

/-- The underlying `R`-linear equivalence of `e : A ≃ₙₐ[R] B`. -/
@[expose]
def nonUnitalAlgEquivLinearEquiv {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [Module R A] [Module R B] (e : A ≃ₙₐ[R] B) : A ≃ₗ[R] B where
  toFun := e; invFun := e.symm
  left_inv := e.symm_apply_apply; right_inv := e.apply_symm_apply
  map_add' := map_add e; map_smul' := map_smul e

@[simp, grind =] theorem nonUnitalAlgEquivLinearEquiv_apply {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) (a : A) : nonUnitalAlgEquivLinearEquiv e a = e a := rfl

@[simp, grind =] theorem nonUnitalAlgEquivLinearEquiv_symm_apply {R A B : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]
    (e : A ≃ₙₐ[R] B) (b : B) : (nonUnitalAlgEquivLinearEquiv e).symm b = e.symm b := rfl

/-- Any multiplicative map intertwines `mulSelfMap`. -/
theorem map_mulSelfMap {F A B : Type*} [Mul A] [Mul B] [FunLike F A B] [MulHomClass F A B]
    (f : F) (x : A) : f (mulSelfMap A x) = mulSelfMap B (f x) := map_mul f x x

section DerivedSquareTransport
variable {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
  [NonUnitalNonAssocSemiring B] [Module R A] [Module R B]

private theorem map_derivedSquareSubmodule_le (e : A ≃ₙₐ[R] B) :
    (derivedSquareSubmodule R A).map (nonUnitalAlgEquivLinearEquiv e).toLinearMap ≤
      derivedSquareSubmodule R B := by
  rw [Submodule.map_le_iff_le_comap, derivedSquareSubmodule_le_iff]; intro x y
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, nonUnitalAlgEquivLinearEquiv_apply,
    map_mul e]
  exact mul_mem_derivedSquareSubmodule (e x) (e y)

/-- A non-unital `R`-algebra equivalence maps `derivedSquareSubmodule R A` onto
`derivedSquareSubmodule R B`. -/
theorem derivedSquareSubmodule_map (e : A ≃ₙₐ[R] B) :
    (derivedSquareSubmodule R A).map (nonUnitalAlgEquivLinearEquiv e).toLinearMap =
      derivedSquareSubmodule R B := by
  refine le_antisymm (map_derivedSquareSubmodule_le e) (derivedSquareSubmodule_le_iff.mpr ?_)
  intro u v
  exact Submodule.mem_map.mpr ⟨e.symm u * e.symm v, mul_mem_derivedSquareSubmodule _ _,
    by simp [map_mul]⟩

/-- The `R`-linear equivalence `derivedSquareSubmodule R A ≃ₗ[R] derivedSquareSubmodule R B`
induced by `e : A ≃ₙₐ[R] B`. -/
@[expose] def derivedSquareSubmoduleEquiv (e : A ≃ₙₐ[R] B) :
    derivedSquareSubmodule R A ≃ₗ[R] derivedSquareSubmodule R B where
  toFun x := ⟨e x.1, by rw [← derivedSquareSubmodule_map e]; exact Submodule.mem_map_of_mem x.2⟩
  invFun y := ⟨e.symm y.1, by
    rw [← derivedSquareSubmodule_map e.symm]; exact Submodule.mem_map_of_mem y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (map_add e x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)

@[simp, grind =] theorem derivedSquareSubmoduleEquiv_apply (e : A ≃ₙₐ[R] B)
    (x : derivedSquareSubmodule R A) : (derivedSquareSubmoduleEquiv e x : B) = e x.1 := rfl

@[simp, grind =] theorem derivedSquareSubmoduleEquiv_symm_apply (e : A ≃ₙₐ[R] B)
    (y : derivedSquareSubmodule R B) :
    ((derivedSquareSubmoduleEquiv e).symm y : A) = e.symm y.1 := rfl

/-- Product rank is invariant under non-unital `R`-algebra equivalence. -/
theorem productRank_congr (e : A ≃ₙₐ[R] B) : productRank R A = productRank R B :=
  (derivedSquareSubmoduleEquiv e).finrank_eq

end DerivedSquareTransport

section PredicateCongr
variable {R A B : Type*} [Add A] [Mul A] [SMul R A] [Add B] [Mul B] [SMul R B]

private theorem isEndoCommutative_of_equiv (e : A ≃ₙₐ[R] B) (h : IsEndoCommutative A) :
    IsEndoCommutative B :=
  ⟨fun x y ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]; simp only [← map_mul e]
    exact congrArg e (h.mulSelf_mul_mulSelf _ _)⟩

/-- Endo-commutativity is invariant under non-unital algebra equivalence. -/
theorem isEndoCommutative_congr (e : A ≃ₙₐ[R] B) : IsEndoCommutative A ↔ IsEndoCommutative B :=
  ⟨isEndoCommutative_of_equiv e, isEndoCommutative_of_equiv e.symm⟩

private theorem isMedial_of_equiv (e : A ≃ₙₐ[R] B) (h : IsMedial A) : IsMedial B :=
  ⟨fun x y u v ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y,
      ← e.apply_symm_apply u, ← e.apply_symm_apply v]
    simp only [← map_mul e]; exact congrArg e (h.mul_mul_mul_comm' _ _ _ _)⟩

/-- Mediality is invariant under non-unital algebra equivalence. -/
theorem isMedial_congr (e : A ≃ₙₐ[R] B) : IsMedial A ↔ IsMedial B :=
  ⟨isMedial_of_equiv e, isMedial_of_equiv e.symm⟩

private theorem isSquareRootable_of_equiv (e : A ≃ₙₐ[R] B) (h : IsSquareRootable A) :
    IsSquareRootable B :=
  ⟨fun b ↦ let ⟨x, hx⟩ := h.exists_mul_self (e.symm b)
    ⟨e x, by rw [← map_mul e, hx, e.apply_symm_apply]⟩⟩

/-- Square-rootability is invariant under non-unital algebra equivalence. -/
theorem isSquareRootable_congr (e : A ≃ₙₐ[R] B) : IsSquareRootable A ↔ IsSquareRootable B :=
  ⟨isSquareRootable_of_equiv e, isSquareRootable_of_equiv e.symm⟩

private theorem isSquareAdditive_of_equiv (e : A ≃ₙₐ[R] B) (h : IsSquareAdditive A) :
    IsSquareAdditive B :=
  ⟨fun x y ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]; simp only [← map_add e, ← map_mul e]
    exact congrArg e (h.add_mul_self _ _)⟩

/-- Square-additivity is invariant under non-unital algebra equivalence. -/
theorem isSquareAdditive_congr (e : A ≃ₙₐ[R] B) : IsSquareAdditive A ↔ IsSquareAdditive B :=
  ⟨isSquareAdditive_of_equiv e, isSquareAdditive_of_equiv e.symm⟩

private theorem isUnitalMul_of_equiv (e : A ≃ₙₐ[R] B) (h : IsUnitalMul A) : IsUnitalMul B :=
  let ⟨u, hu⟩ := h.exists_isTwoSidedIdentity
  ⟨e u, fun y ↦ ⟨by rw [← e.apply_symm_apply y, ← map_mul e, (hu (e.symm y)).1],
    by rw [← e.apply_symm_apply y, ← map_mul e, (hu (e.symm y)).2]⟩⟩

/-- Existence of a two-sided identity is invariant under non-unital algebra equivalence. -/
theorem isUnitalMul_congr (e : A ≃ₙₐ[R] B) : IsUnitalMul A ↔ IsUnitalMul B :=
  ⟨isUnitalMul_of_equiv e, isUnitalMul_of_equiv e.symm⟩

private theorem isCommutativeMul_of_equiv (e : A ≃ₙₐ[R] B) (h : IsCommutativeMul A) :
    IsCommutativeMul B :=
  ⟨fun x y ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]; simp only [← map_mul e]
    exact congrArg e (h.mul_comm' _ _)⟩

/-- Commutativity of multiplication is invariant under non-unital algebra equivalence. -/
theorem isCommutativeMul_congr (e : A ≃ₙₐ[R] B) : IsCommutativeMul A ↔ IsCommutativeMul B :=
  ⟨isCommutativeMul_of_equiv e, isCommutativeMul_of_equiv e.symm⟩

private theorem isAssociativeMul_of_equiv (e : A ≃ₙₐ[R] B) (h : IsAssociativeMul A) :
    IsAssociativeMul B :=
  ⟨fun x y z ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z]
    simp only [← map_mul e]; exact congrArg e (h.mul_assoc' _ _ _)⟩

/-- Associativity of multiplication is invariant under non-unital algebra equivalence. -/
theorem isAssociativeMul_congr (e : A ≃ₙₐ[R] B) : IsAssociativeMul A ↔ IsAssociativeMul B :=
  ⟨isAssociativeMul_of_equiv e, isAssociativeMul_of_equiv e.symm⟩

private theorem isCurled_of_equiv (e : A ≃ₙₐ[R] B) (h : IsCurled R A) : IsCurled R B :=
  ⟨fun y ↦ let ⟨c, hc⟩ := h.exists_smul_eq_mul_self (e.symm y)
    ⟨c, by rw [← e.apply_symm_apply y, ← map_mul e, hc, map_smul]⟩⟩

/-- Curledness over `R` is invariant under non-unital `R`-algebra equivalence. -/
theorem isCurled_congr (e : A ≃ₙₐ[R] B) : IsCurled R A ↔ IsCurled R B :=
  ⟨isCurled_of_equiv e, isCurled_of_equiv e.symm⟩

/-- Straightness over `R` is invariant under non-unital `R`-algebra equivalence. -/
theorem isStraight_congr (e : A ≃ₙₐ[R] B) : IsStraight R A ↔ IsStraight R B :=
  not_congr (isCurled_congr e)

end PredicateCongr

section ZeroPredicateCongr
variable {R A B : Type*} [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
  [SMul R A] [SMul R B]

private theorem isZeropotent_of_equiv (e : A ≃ₙₐ[R] B) (h : IsZeropotent A) : IsZeropotent B :=
  ⟨fun y ↦ by rw [← e.apply_symm_apply y, ← map_mul e, h.mul_self_eq_zero, map_zero]⟩

/-- Zeropotency is invariant under non-unital algebra equivalence. -/
theorem isZeropotent_congr (e : A ≃ₙₐ[R] B) : IsZeropotent A ↔ IsZeropotent B :=
  ⟨isZeropotent_of_equiv e, isZeropotent_of_equiv e.symm⟩

private theorem isZeroMul_of_equiv (e : A ≃ₙₐ[R] B) (h : IsZeroMul A) : IsZeroMul B :=
  ⟨fun x y ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul e, h.mul_eq_zero, map_zero]⟩

/-- Zero multiplication is invariant under non-unital algebra equivalence. -/
theorem isZeroMul_congr (e : A ≃ₙₐ[R] B) : IsZeroMul A ↔ IsZeroMul B :=
  ⟨isZeroMul_of_equiv e, isZeroMul_of_equiv e.symm⟩

end ZeroPredicateCongr
end Invariance

/-! ### 5. Bilinear Algebra Carrier and Separation Witnesses -/

section OfBilin

/-- Nonassociative `R`-algebra carrier equipping an `R`-module `M` with the multiplication
given by an `R`-bilinear map `B : M →ₗ[R] M →ₗ[R] M`. -/
@[ext] structure OfBilin {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (_B : M →ₗ[R] M →ₗ[R] M) where
  /-- Underlying vector in `M`. -/
  val : M

section SemiringBilin
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (B : M →ₗ[R] M →ₗ[R] M)

/-- Zero element of `OfBilin B`. -/
instance instZeroOfBilin : Zero (OfBilin B) := ⟨⟨0⟩⟩

/-- Addition on `OfBilin B`. -/
instance instAddOfBilin : Add (OfBilin B) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- `ℕ`-scalar multiplication on `OfBilin B`. -/
instance instSMulNatOfBilin : SMul ℕ (OfBilin B) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

/-- `R`-scalar multiplication on `OfBilin B`. -/
instance instSMulOfBilin : SMul R (OfBilin B) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

/-- Bilinear multiplication on `OfBilin B`. -/
instance instMulOfBilin : Mul (OfBilin B) := ⟨fun x y ↦ ⟨B x.val y.val⟩⟩

variable {B} in
@[simp, grind =] theorem OfBilin.zero_val : (0 : OfBilin B).val = 0 := rfl

variable {B} in
@[simp, grind =] theorem OfBilin.add_val (x y : OfBilin B) : (x + y).val = x.val + y.val := rfl

variable {B} in
@[simp] theorem OfBilin.nsmul_val (n : ℕ) (x : OfBilin B) : (n • x).val = n • x.val := rfl

variable {B} in
@[simp, grind =] theorem OfBilin.smul_val (r : R) (x : OfBilin B) : (r • x).val = r • x.val := rfl

variable {B} in
@[simp, grind =] theorem OfBilin.mul_val (x y : OfBilin B) : (x * y).val = B x.val y.val := rfl

/-- Additive commutative monoid structure on `OfBilin B`. -/
instance instAddCommMonoidOfBilin : AddCommMonoid (OfBilin B) where
  add := (· + ·); zero := 0; nsmul n x := n • x
  add_assoc x y z := OfBilin.ext (add_assoc x.val y.val z.val)
  zero_add x := OfBilin.ext (zero_add x.val); add_zero x := OfBilin.ext (add_zero x.val)
  nsmul_zero x := OfBilin.ext (zero_smul ℕ x.val)
  nsmul_succ n x := OfBilin.ext (succ_nsmul x.val n)
  add_comm x y := OfBilin.ext (add_comm x.val y.val)

/-- Non-unital nonassociative semiring structure on `OfBilin B`. -/
instance instNonUnitalNonAssocSemiringOfBilin : NonUnitalNonAssocSemiring (OfBilin B) where
  zero_mul x := OfBilin.ext (by simp); mul_zero x := OfBilin.ext (by simp)
  left_distrib x y z := OfBilin.ext (by simp); right_distrib x y z := OfBilin.ext (by simp)

/-- `R`-module structure on `OfBilin B`. -/
instance instModuleOfBilin : Module R (OfBilin B) where
  smul := (· • ·)
  one_smul x := OfBilin.ext (one_smul R x.val)
  mul_smul r s x := OfBilin.ext (mul_smul r s x.val)
  smul_zero r := OfBilin.ext (smul_zero r)
  smul_add r x y := OfBilin.ext (smul_add r x.val y.val)
  add_smul r s x := OfBilin.ext (add_smul r s x.val)
  zero_smul x := OfBilin.ext (zero_smul R x.val)

/-- Left scalar associativity `(c • x) * y = c • (x * y)` on `OfBilin B`. -/
instance instIsScalarTowerOfBilin : IsScalarTower R (OfBilin B) (OfBilin B) where
  smul_assoc c x y := OfBilin.ext (by simp)

/-- Right scalar commutativity `c • (x * y) = x * (c • y)` on `OfBilin B`. -/
instance instSMulCommClassOfBilin : SMulCommClass R (OfBilin B) (OfBilin B) where
  smul_comm c x y := OfBilin.ext (by simp)

/-- Canonical `R`-linear equivalence `OfBilin B ≃ₗ[R] M`. -/
@[expose] def ofBilinLinearEquiv : OfBilin B ≃ₗ[R] M where
  toFun := OfBilin.val; invFun := OfBilin.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem ofBilinLinearEquiv_apply (x : OfBilin B) :
    ofBilinLinearEquiv B x = x.val := rfl

@[simp, grind =] theorem ofBilinLinearEquiv_symm_apply (m : M) :
    (ofBilinLinearEquiv B).symm m = ⟨m⟩ := rfl

/-- `OfBilin B` inherits `Module.Finite` from `M`. -/
instance instModuleFiniteOfBilin [Module.Finite R M] : Module.Finite R (OfBilin B) :=
  Module.Finite.equiv (ofBilinLinearEquiv B).symm

/-- `OfBilin B` has the same `R`-module `finrank` as `M`. -/
theorem finrank_ofBilin : Module.finrank R (OfBilin B) = Module.finrank R M :=
  (ofBilinLinearEquiv B).finrank_eq

end SemiringBilin

section RingBilin
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (B : M →ₗ[R] M →ₗ[R] M)

/-- Negation on `OfBilin B`. -/
instance instNegOfBilin : Neg (OfBilin B) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `OfBilin B`. -/
instance instSubOfBilin : Sub (OfBilin B) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- `ℤ`-scalar multiplication on `OfBilin B`. -/
instance instSMulIntOfBilin : SMul ℤ (OfBilin B) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

variable {B} in
@[simp, grind =] theorem OfBilin.neg_val (x : OfBilin B) : (-x).val = -x.val := rfl

variable {B} in
@[simp, grind =] theorem OfBilin.sub_val (x y : OfBilin B) : (x - y).val = x.val - y.val := rfl

variable {B} in
@[simp] theorem OfBilin.zsmul_val (z : ℤ) (x : OfBilin B) : (z • x).val = z • x.val := rfl

/-- Additive commutative group structure on `OfBilin B`. -/
instance instAddCommGroupOfBilin : AddCommGroup (OfBilin B) where
  toAddCommMonoid := instAddCommMonoidOfBilin B
  neg := Neg.neg; sub := Sub.sub; zsmul z x := z • x
  zsmul_zero' x := OfBilin.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := OfBilin.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := OfBilin.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := OfBilin.ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := OfBilin.ext (sub_eq_add_neg x.val y.val)

/-- Non-unital nonassociative ring structure on `OfBilin B`. -/
instance instNonUnitalNonAssocRingOfBilin : NonUnitalNonAssocRing (OfBilin B) :=
  { instAddCommGroupOfBilin B, instNonUnitalNonAssocSemiringOfBilin B with }

end RingBilin
end OfBilin

section MatrixSeparation

private def matE01 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def matE10 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- The `2 × 2` rational matrix algebra `Matrix (Fin 2) (Fin 2) ℚ` is unital. -/
theorem isUnitalMul_matrix_fin2_rat : IsUnitalMul (Matrix (Fin 2) (Fin 2) ℚ) :=
  IsUnitalMul.of_mulOneClass

/-- The `2 × 2` rational matrix algebra `Matrix (Fin 2) (Fin 2) ℚ` is associative. -/
theorem isAssociativeMul_matrix_fin2_rat : IsAssociativeMul (Matrix (Fin 2) (Fin 2) ℚ) :=
  IsAssociativeMul.of_semigroup

/-- `Matrix (Fin 2) (Fin 2) ℚ` is not commutative. -/
theorem not_isCommutativeMul_matrix_fin2_rat : ¬ IsCommutativeMul (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h; have heq := congrFun₂ (h.mul_comm' matE01 matE10) 0 0
  simp [matE01, matE10, Matrix.mul_apply] at heq

/-- `Matrix (Fin 2) (Fin 2) ℚ` is not endo-commutative. -/
theorem not_isEndoCommutative_matrix_fin2_rat :
    ¬ IsEndoCommutative (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h; have heq := congrFun₂ (h.mulSelf_mul_mulSelf matE01 matE10) 0 0
  simp [matE01, matE10, Matrix.mul_apply] at heq

/-- `Matrix (Fin 2) (Fin 2) ℚ` is not medial. -/
theorem not_isMedial_matrix_fin2_rat : ¬ IsMedial (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun h ↦ not_isEndoCommutative_matrix_fin2_rat h.isEndoCommutative

end MatrixSeparation

section TwoDimSeparation

/-- Bilinear product `(x₁, x₂) * (y₁, y₂) = (x₁ y₂ + x₂ y₁, x₁ y₁)` on `R × R` realizing the
basis multiplication `e₁² = e₂`, `e₂² = 0`, `e₁ e₂ = e₂ e₁ = e₁`. -/
@[expose] def commStraightBilin (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (x.1 * y.2 + x.2 * y.1, x.1 * y.1)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp <;> ring
      map_smul' := fun c y ↦ by ext <;> simp <;> ring }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp <;> ring
  map_smul' c x := by apply LinearMap.ext; intro y; ext <;> simp <;> ring

@[simp, grind =] theorem commStraightBilin_apply {R : Type*} [CommRing R] (x y : R × R) :
    commStraightBilin R x y = (x.1 * y.2 + x.2 * y.1, x.1 * y.1) := rfl

/-- Two-dimensional algebra `A₁ = R e₁ ⊕ R e₂` with `e₁² = e₂`, `e₂² = 0`, `e₁ e₂ = e₂ e₁ = e₁`. -/
abbrev CommStraightAlg (R : Type*) [CommRing R] := OfBilin (commStraightBilin R)

/-- First standard basis vector `e₁ = (1, 0)` of `CommStraightAlg R`. -/
def CommStraightAlg.e₁ (R : Type*) [CommRing R] : CommStraightAlg R := ⟨(1, 0)⟩

/-- Second standard basis vector `e₂ = (0, 1)` of `CommStraightAlg R`. -/
def CommStraightAlg.e₂ (R : Type*) [CommRing R] : CommStraightAlg R := ⟨(0, 1)⟩

/-- Basis products `e₁² = e₂`, `e₂² = 0`, `e₁ e₂ = e₁`, `e₂ e₁ = e₁` in `CommStraightAlg R`. -/
theorem CommStraightAlg.basis_mul (R : Type*) [CommRing R] :
    e₁ R * e₁ R = e₂ R ∧ e₂ R * e₂ R = 0 ∧ e₁ R * e₂ R = e₁ R ∧ e₂ R * e₁ R = e₁ R := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [e₁, e₂])

/-- `CommStraightAlg ℚ` has `ℚ`-dimension `2`. -/
theorem finrank_commStraightAlg_rat : Module.finrank ℚ (CommStraightAlg ℚ) = 2 := by
  rw [finrank_ofBilin, Module.finrank_prod, Module.finrank_self]

/-- `CommStraightAlg ℚ` is commutative. -/
theorem isCommutativeMul_commStraightAlg_rat : IsCommutativeMul (CommStraightAlg ℚ) :=
  ⟨fun x y ↦ by ext <;> simp <;> ring⟩

/-- `CommStraightAlg ℚ` is straight over `ℚ`. -/
theorem isStraight_commStraightAlg_rat : IsStraight ℚ (CommStraightAlg ℚ) := by
  rw [isStraight_iff_exists]; refine ⟨CommStraightAlg.e₁ ℚ, fun c hc ↦ ?_⟩
  have h2 := congrArg (Prod.snd ∘ OfBilin.val) hc; simp [CommStraightAlg.e₁] at h2

/-- `CommStraightAlg ℚ` is not endo-commutative. -/
theorem not_isEndoCommutative_commStraightAlg_rat : ¬ IsEndoCommutative (CommStraightAlg ℚ) := by
  intro h
  have heq := congrArg (Prod.snd ∘ OfBilin.val)
    (h.mulSelf_mul_mulSelf (CommStraightAlg.e₁ ℚ) (CommStraightAlg.e₂ ℚ))
  simp [CommStraightAlg.e₁, CommStraightAlg.e₂] at heq

/-- `CommStraightAlg ℚ` is not medial. -/
theorem not_isMedial_commStraightAlg_rat : ¬ IsMedial (CommStraightAlg ℚ) :=
  fun h ↦ not_isEndoCommutative_commStraightAlg_rat h.isEndoCommutative

/-- `CommStraightAlg ℚ` is not associative. -/
theorem not_isAssociativeMul_commStraightAlg_rat : ¬ IsAssociativeMul (CommStraightAlg ℚ) :=
  fun h ↦ not_isEndoCommutative_commStraightAlg_rat
    (isEndoCommutative_of_isCommutativeMul_of_isAssociativeMul
      isCommutativeMul_commStraightAlg_rat h)

/-- Bilinear product `(x₁, x₂) * (y₁, y₂) = (x₁ y₁, x₁ y₂)` on `R × R` realizing the basis
multiplication `e₁² = e₁`, `e₂² = 0`, `e₁ e₂ = e₂`, `e₂ e₁ = 0`. -/
@[expose] def leftProjBilin (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (x.1 * y.1, x.1 * y.2)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun c y ↦ by ext <;> simp [mul_left_comm] }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp [add_mul]
  map_smul' c x := by apply LinearMap.ext; intro y; ext <;> simp [mul_assoc]

@[simp, grind =] theorem leftProjBilin_apply {R : Type*} [CommRing R] (x y : R × R) :
    leftProjBilin R x y = (x.1 * y.1, x.1 * y.2) := rfl

/-- Two-dimensional algebra `A₂ = R e₁ ⊕ R e₂` with `e₁² = e₁`, `e₂² = 0`, `e₁ e₂ = e₂`, and
`e₂ e₁ = 0`. -/
abbrev LeftProjAlg (R : Type*) [CommRing R] := OfBilin (leftProjBilin R)

/-- First standard basis vector `e₁ = (1, 0)` of `LeftProjAlg R`. -/
def LeftProjAlg.e₁ (R : Type*) [CommRing R] : LeftProjAlg R := ⟨(1, 0)⟩

/-- Second standard basis vector `e₂ = (0, 1)` of `LeftProjAlg R`. -/
def LeftProjAlg.e₂ (R : Type*) [CommRing R] : LeftProjAlg R := ⟨(0, 1)⟩

/-- Basis products `e₁² = e₁`, `e₂² = 0`, `e₁ e₂ = e₂`, `e₂ e₁ = 0` in `LeftProjAlg R`. -/
theorem LeftProjAlg.basis_mul (R : Type*) [CommRing R] :
    e₁ R * e₁ R = e₁ R ∧ e₂ R * e₂ R = 0 ∧ e₁ R * e₂ R = e₂ R ∧ e₂ R * e₁ R = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [e₁, e₂])

/-- `LeftProjAlg ℚ` has `ℚ`-dimension `2`. -/
theorem finrank_leftProjAlg_rat : Module.finrank ℚ (LeftProjAlg ℚ) = 2 := by
  rw [finrank_ofBilin, Module.finrank_prod, Module.finrank_self]

/-- `LeftProjAlg ℚ` is associative. -/
theorem isAssociativeMul_leftProjAlg_rat : IsAssociativeMul (LeftProjAlg ℚ) :=
  ⟨fun x y z ↦ by ext <;> simp <;> ring⟩

/-- `LeftProjAlg ℚ` is medial. -/
theorem isMedial_leftProjAlg_rat : IsMedial (LeftProjAlg ℚ) :=
  ⟨fun x y u v ↦ by ext <;> simp <;> ring⟩

/-- `LeftProjAlg ℚ` is endo-commutative. -/
theorem isEndoCommutative_leftProjAlg_rat : IsEndoCommutative (LeftProjAlg ℚ) :=
  isMedial_leftProjAlg_rat.isEndoCommutative

/-- `LeftProjAlg ℚ` is curled over `ℚ` (with `x * x = x.1 • x`). -/
theorem isCurled_leftProjAlg_rat : IsCurled ℚ (LeftProjAlg ℚ) :=
  ⟨fun x ↦ ⟨x.val.1, by ext <;> simp⟩⟩

/-- `LeftProjAlg ℚ` is not commutative. -/
theorem not_isCommutativeMul_leftProjAlg_rat : ¬ IsCommutativeMul (LeftProjAlg ℚ) := by
  intro h
  have heq := congrArg (Prod.snd ∘ OfBilin.val)
    (h.mul_comm' (LeftProjAlg.e₁ ℚ) (LeftProjAlg.e₂ ℚ))
  simp [LeftProjAlg.e₁, LeftProjAlg.e₂] at heq

/-- `LeftProjAlg ℚ` is not zeropotent. -/
theorem not_isZeropotent_leftProjAlg_rat : ¬ IsZeropotent (LeftProjAlg ℚ) := by
  intro h; have heq := congrArg (Prod.fst ∘ OfBilin.val) (h.mul_self_eq_zero (LeftProjAlg.e₁ ℚ))
  simp [LeftProjAlg.e₁] at heq

/-- `LeftProjAlg ℚ` is not unital. -/
theorem not_isUnitalMul_leftProjAlg_rat : ¬ IsUnitalMul (LeftProjAlg ℚ) := by
  rintro ⟨u, hu⟩; have heq := congrArg (Prod.snd ∘ OfBilin.val) ((hu (LeftProjAlg.e₂ ℚ)).2)
  simp [LeftProjAlg.e₂] at heq

/-- Bilinear product `(x₁, x₂) * (y₁, y₂) = (x₂ y₁, x₁ y₂)` on `R × R` realizing the basis
multiplication `e₁² = 0`, `e₂² = 0`, `e₁ e₂ = e₂`, `e₂ e₁ = e₁`. -/
@[expose] def swapProdBilin (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun x :=
    { toFun := fun y ↦ (x.2 * y.1, x.1 * y.2)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp [mul_add]
      map_smul' := fun c y ↦ by ext <;> simp [mul_left_comm] }
  map_add' x₁ x₂ := by apply LinearMap.ext; intro y; ext <;> simp [add_mul]
  map_smul' c x := by apply LinearMap.ext; intro y; ext <;> simp [mul_assoc]

@[simp, grind =] theorem swapProdBilin_apply {R : Type*} [CommRing R] (x y : R × R) :
    swapProdBilin R x y = (x.2 * y.1, x.1 * y.2) := rfl

/-- Two-dimensional algebra `A₃ = R e₁ ⊕ R e₂` with `e₁² = 0`, `e₂² = 0`, `e₁ e₂ = e₂`, and
`e₂ e₁ = e₁`. -/
abbrev SwapProdAlg (R : Type*) [CommRing R] := OfBilin (swapProdBilin R)

/-- First standard basis vector `e₁ = (1, 0)` of `SwapProdAlg R`. -/
def SwapProdAlg.e₁ (R : Type*) [CommRing R] : SwapProdAlg R := ⟨(1, 0)⟩

/-- Second standard basis vector `e₂ = (0, 1)` of `SwapProdAlg R`. -/
def SwapProdAlg.e₂ (R : Type*) [CommRing R] : SwapProdAlg R := ⟨(0, 1)⟩

/-- Basis products `e₁² = 0`, `e₂² = 0`, `e₁ e₂ = e₂`, `e₂ e₁ = e₁` in `SwapProdAlg R`. -/
theorem SwapProdAlg.basis_mul (R : Type*) [CommRing R] :
    e₁ R * e₁ R = 0 ∧ e₂ R * e₂ R = 0 ∧ e₁ R * e₂ R = e₂ R ∧ e₂ R * e₁ R = e₁ R := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [e₁, e₂])

/-- `SwapProdAlg (ZMod 2)` has `ZMod 2`-dimension `2`. -/
theorem finrank_swapProdAlg_zmod2 : Module.finrank (ZMod 2) (SwapProdAlg (ZMod 2)) = 2 := by
  rw [finrank_ofBilin, Module.finrank_prod, Module.finrank_self]

/-- `SwapProdAlg (ZMod 2)` is medial. -/
theorem isMedial_swapProdAlg_zmod2 : IsMedial (SwapProdAlg (ZMod 2)) :=
  ⟨fun x y u v ↦ by ext <;> simp <;> ring⟩

/-- `SwapProdAlg (ZMod 2)` is endo-commutative. -/
theorem isEndoCommutative_swapProdAlg_zmod2 : IsEndoCommutative (SwapProdAlg (ZMod 2)) :=
  isMedial_swapProdAlg_zmod2.isEndoCommutative

/-- `SwapProdAlg (ZMod 2)` is curled over `ZMod 2` (with `x * x = (x.1 * x.2) • x`). -/
theorem isCurled_swapProdAlg_zmod2 : IsCurled (ZMod 2) (SwapProdAlg (ZMod 2)) := by
  refine ⟨fun x ↦ ⟨x.val.1 * x.val.2, ?_⟩⟩; ext
  · simp only [OfBilin.mul_val, swapProdBilin_apply, OfBilin.smul_val, Prod.smul_fst, smul_eq_mul]
    calc
      x.val.2 * x.val.1 = (x.val.1 * x.val.1) * x.val.2 := by rw [mul_self_zmod_two, mul_comm]
      _ = x.val.1 * x.val.2 * x.val.1 := by ring
  · simp only [OfBilin.mul_val, swapProdBilin_apply, OfBilin.smul_val, Prod.smul_snd, smul_eq_mul]
    calc
      x.val.1 * x.val.2 = x.val.1 * (x.val.2 * x.val.2) := by rw [mul_self_zmod_two]
      _ = x.val.1 * x.val.2 * x.val.2 := by ring

/-- `SwapProdAlg (ZMod 2)` is not zeropotent. -/
theorem not_isZeropotent_swapProdAlg_zmod2 : ¬ IsZeropotent (SwapProdAlg (ZMod 2)) := by
  intro h
  have heq := congrArg (Prod.fst ∘ OfBilin.val)
    (h.mul_self_eq_zero (SwapProdAlg.e₁ (ZMod 2) + SwapProdAlg.e₂ (ZMod 2)))
  simp [SwapProdAlg.e₁, SwapProdAlg.e₂] at heq

/-- `SwapProdAlg (ZMod 2)` is not unital. -/
theorem not_isUnitalMul_swapProdAlg_zmod2 : ¬ IsUnitalMul (SwapProdAlg (ZMod 2)) := by
  rintro ⟨u, hu⟩; have heq := congrArg (Prod.fst ∘ OfBilin.val) ((hu (SwapProdAlg.e₁ (ZMod 2))).2)
  simp [SwapProdAlg.e₁] at heq

/-- `SwapProdAlg (ZMod 2)` is not commutative. -/
theorem not_isCommutativeMul_swapProdAlg_zmod2 : ¬ IsCommutativeMul (SwapProdAlg (ZMod 2)) := by
  intro h
  have heq := congrArg (Prod.fst ∘ OfBilin.val)
    (h.mul_comm' (SwapProdAlg.e₁ (ZMod 2)) (SwapProdAlg.e₂ (ZMod 2)))
  simp [SwapProdAlg.e₁, SwapProdAlg.e₂] at heq

/-- `SwapProdAlg (ZMod 2)` is not associative. -/
theorem not_isAssociativeMul_swapProdAlg_zmod2 : ¬ IsAssociativeMul (SwapProdAlg (ZMod 2)) := by
  intro h
  have heq := congrArg (Prod.fst ∘ OfBilin.val)
    (h.mul_assoc' (SwapProdAlg.e₁ (ZMod 2)) (SwapProdAlg.e₂ (ZMod 2)) (SwapProdAlg.e₁ (ZMod 2)))
  simp [SwapProdAlg.e₁, SwapProdAlg.e₂] at heq

end TwoDimSeparation

section CrossProductSeparation

/-- Three-dimensional cross-product bilinear map
`(x × y) = (x₂ y₃ - x₃ y₂, x₃ y₁ - x₁ y₃, x₁ y₂ - x₂ y₁)` on `Fin 3 → R`. -/
@[expose] def crossProductBilin (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => x 1 * y 2 - x 2 * y 1
        | 1 => x 2 * y 0 - x 0 * y 2
        | 2 => x 0 * y 1 - x 1 * y 0
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext y i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem crossProductBilin_apply {R : Type*} [CommRing R]
    (x y : Fin 3 → R) (i : Fin 3) :
    crossProductBilin R x y i = match i with
      | 0 => x 1 * y 2 - x 2 * y 1
      | 1 => x 2 * y 0 - x 0 * y 2
      | 2 => x 0 * y 1 - x 1 * y 0 := rfl

/-- Three-dimensional cross-product algebra `R e₁ ⊕ R e₂ ⊕ R e₃` over a commutative ring `R`
(realizing `A₄` for `R = ℚ` and its characteristic-`2` counterpart `A'₄` for `R = ZMod 2`). -/
abbrev CrossProductAlg (R : Type*) [CommRing R] := OfBilin (crossProductBilin R)

/-- Standard basis vector `e₁` of `CrossProductAlg R`. -/
def CrossProductAlg.e₁ (R : Type*) [CommRing R] : CrossProductAlg R :=
  ⟨fun i ↦ if i = 0 then 1 else 0⟩

/-- Standard basis vector `e₂` of `CrossProductAlg R`. -/
def CrossProductAlg.e₂ (R : Type*) [CommRing R] : CrossProductAlg R :=
  ⟨fun i ↦ if i = 1 then 1 else 0⟩

/-- Standard basis vector `e₃` of `CrossProductAlg R`. -/
def CrossProductAlg.e₃ (R : Type*) [CommRing R] : CrossProductAlg R :=
  ⟨fun i ↦ if i = 2 then 1 else 0⟩

/-- Basis relations `eᵢ² = 0`, `e₁ e₂ = e₃`, `e₂ e₁ = -e₃`, `e₂ e₃ = e₁`, `e₃ e₂ = -e₁`,
`e₃ e₁ = e₂`, `e₁ e₃ = -e₂` in `CrossProductAlg R`. -/
theorem CrossProductAlg.basis_mul (R : Type*) [CommRing R] :
    e₁ R * e₁ R = 0 ∧ e₂ R * e₂ R = 0 ∧ e₃ R * e₃ R = 0 ∧
      e₁ R * e₂ R = e₃ R ∧ e₂ R * e₁ R = -e₃ R ∧
      e₂ R * e₃ R = e₁ R ∧ e₃ R * e₂ R = -e₁ R ∧
      e₃ R * e₁ R = e₂ R ∧ e₁ R * e₃ R = -e₂ R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [e₁, e₂, e₃])

/-- Characteristic-`2` basis relations `eᵢ² = 0` and `eᵢ * eⱼ = eₖ` for `{i, j, k} = {1, 2, 3}`
in `CrossProductAlg (ZMod 2)`. -/
theorem CrossProductAlg.basis_mul_zmod2 :
    e₁ (ZMod 2) * e₁ (ZMod 2) = 0 ∧ e₂ (ZMod 2) * e₂ (ZMod 2) = 0 ∧
      e₃ (ZMod 2) * e₃ (ZMod 2) = 0 ∧ e₁ (ZMod 2) * e₂ (ZMod 2) = e₃ (ZMod 2) ∧
      e₂ (ZMod 2) * e₁ (ZMod 2) = e₃ (ZMod 2) ∧ e₂ (ZMod 2) * e₃ (ZMod 2) = e₁ (ZMod 2) ∧
      e₃ (ZMod 2) * e₂ (ZMod 2) = e₁ (ZMod 2) ∧ e₃ (ZMod 2) * e₁ (ZMod 2) = e₂ (ZMod 2) ∧
      e₁ (ZMod 2) * e₃ (ZMod 2) = e₂ (ZMod 2) := by
  have hneg : ∀ a : ZMod 2, -a = a := by decide +revert
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [e₁, e₂, e₃, hneg])

/-- `CrossProductAlg F` has `F`-dimension `3` over any field `F`. -/
theorem finrank_crossProductAlg (F : Type*) [Field F] :
    Module.finrank F (CrossProductAlg F) = 3 := by rw [finrank_ofBilin, Module.finrank_fin_fun]

/-- `CrossProductAlg R` is zeropotent over every commutative ring `R`. -/
theorem isZeropotent_crossProductAlg (R : Type*) [CommRing R] :
    IsZeropotent (CrossProductAlg R) := ⟨fun x ↦ by ext i; fin_cases i <;> simp <;> ring⟩

/-- `CrossProductAlg R` is square-additive over every commutative ring `R`. -/
theorem isSquareAdditive_crossProductAlg (R : Type*) [CommRing R] :
    IsSquareAdditive (CrossProductAlg R) := (isZeropotent_crossProductAlg R).isSquareAdditive

/-- `CrossProductAlg R` is curled over `R` for every commutative ring `R`. -/
theorem isCurled_crossProductAlg (R : Type*) [CommRing R] : IsCurled R (CrossProductAlg R) :=
  (isZeropotent_crossProductAlg R).isCurled R

/-- `CrossProductAlg R` is endo-commutative over every commutative ring `R`. -/
theorem isEndoCommutative_crossProductAlg (R : Type*) [CommRing R] :
    IsEndoCommutative (CrossProductAlg R) := (isZeropotent_crossProductAlg R).isEndoCommutative

/-- Over any nontrivial commutative ring `R`, `CrossProductAlg R` is not medial. -/
theorem not_isMedial_crossProductAlg (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsMedial (CrossProductAlg R) := by
  intro h
  have heq := congrFun (congrArg OfBilin.val (h.mul_mul_mul_comm'
    (CrossProductAlg.e₁ R) (CrossProductAlg.e₂ R)
    (CrossProductAlg.e₁ R) (CrossProductAlg.e₃ R))) 0
  simp [CrossProductAlg.e₁, CrossProductAlg.e₂, CrossProductAlg.e₃] at heq

/-- `CrossProductAlg ℚ` (`A₄`) is zeropotent, square-additive, curled, and endo-commutative,
yet not medial. -/
theorem separation_crossProductAlg_rat :
    IsZeropotent (CrossProductAlg ℚ) ∧ IsSquareAdditive (CrossProductAlg ℚ) ∧
      IsCurled ℚ (CrossProductAlg ℚ) ∧ IsEndoCommutative (CrossProductAlg ℚ) ∧
      ¬ IsMedial (CrossProductAlg ℚ) :=
  ⟨isZeropotent_crossProductAlg ℚ, isSquareAdditive_crossProductAlg ℚ,
    isCurled_crossProductAlg ℚ, isEndoCommutative_crossProductAlg ℚ,
    not_isMedial_crossProductAlg ℚ⟩

/-- `CrossProductAlg (ZMod 2)` (`A'₄`) is zeropotent, square-additive, curled, and
endo-commutative, yet not medial. -/
theorem separation_crossProductAlg_zmod2 :
    IsZeropotent (CrossProductAlg (ZMod 2)) ∧ IsSquareAdditive (CrossProductAlg (ZMod 2)) ∧
      IsCurled (ZMod 2) (CrossProductAlg (ZMod 2)) ∧
      IsEndoCommutative (CrossProductAlg (ZMod 2)) ∧ ¬ IsMedial (CrossProductAlg (ZMod 2)) :=
  ⟨isZeropotent_crossProductAlg (ZMod 2), isSquareAdditive_crossProductAlg (ZMod 2),
    isCurled_crossProductAlg (ZMod 2), isEndoCommutative_crossProductAlg (ZMod 2),
    not_isMedial_crossProductAlg (ZMod 2)⟩

end CrossProductSeparation

end PaperLib.NonAssocAlgebra
