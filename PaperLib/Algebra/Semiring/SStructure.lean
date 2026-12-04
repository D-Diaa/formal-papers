module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Santangelo Structures, Fibers, Scalars, S-Rings, and S-Fields

This module formalizes the foundational definitions and basic characterizations of Santangelo
structures (S-structures), their canonical zero-multiplication fibers
`PaperLib.SStructure.subSet S α = {s : S | 0 * s = α}`, scalar subset
`PaperLib.SStructure.scalars S = {s : S | 0 * s = 0}`, characteristic index
`PaperLib.SStructure.charIndex S = {α : S | (PaperLib.SStructure.subSet S α).Nonempty}`,
structural axioms (regularity, complete regularity, coordinatedness, standard bases, wheel
distributivity, S-associativity, unity, scalar inverses), composite structures
(`PaperLib.EssentialSStructure`, `PaperLib.SRing`, `PaperLib.SField`), S-extensions and proper
S-extensions, division by scalars, and reversible standard bases.

## Main definitions

* `PaperLib.SStructure`, `PaperLib.CommSStructure`: Santangelo structures and commutative
  Santangelo structures.
* `PaperLib.SStructure.IsRightDistributive`, `PaperLib.SStructure.IsLeftDistributive`,
  `PaperLib.SStructure.IsDistributive`: one-sided and two-sided distributivity predicates.
* `PaperLib.SStructure.IsAddMulClosed`, `PaperLib.SStructure.IsoOntoSubset`,
  `PaperLib.SStructure.IsSExtension`, `PaperLib.SStructure.IsProperSExtension`: closed subsets,
  additive-multiplicative subset isomorphisms, and (proper) S-extensions.
* `PaperLib.SStructure.subSet`, `PaperLib.SStructure.scalars`, `PaperLib.SStructure.charIndex`:
  zero-multiplication fibers, scalar subset, and characteristic index.
* `PaperLib.SStructure.IsRegular`, `PaperLib.SStructure.IsCompleteRegular`,
  `PaperLib.SStructure.IsBase`, `PaperLib.SStructure.IsCoordinated`: fiber regularity and
  base-coordinate predicates.
* `PaperLib.HasStandardBases`, `PaperLib.SStructure.stdBase`, `PaperLib.SStructure.baseUnit`:
  standard bases and the base unit `q₀(1) + 1`.
* `PaperLib.SStructure.IsWheelDistributive`, `PaperLib.SStructure.IsSAssociative`,
  `PaperLib.SStructure.IsUnity`, `PaperLib.SStructure.HasUnity`,
  `PaperLib.SStructure.HasScalarInverses`: algebraic laws on commutative S-structures.
* `PaperLib.SStructure.oneMulScalars`, `PaperLib.EssentialSStructure`, `PaperLib.SRing`,
  `PaperLib.SField`: composite S-structure hierarchy.
* `PaperLib.SStructure.IsScalarQuotient`, `PaperLib.SStructure.IsReversibleBase`:
  division-by-scalars relation and reversible standard bases.

## Main results

* `PaperLib.SStructure.mem_subSet_iff_mul_zero`, `PaperLib.SStructure.mem_scalars_iff_mul_zero`,
  `PaperLib.SStructure.mem_charIndex_iff_exists`: fiber, scalar, and characteristic-index
  characterizations.
* `PaperLib.SStructure.stdBase_one`, `PaperLib.SStructure.baseUnit_eq_stdBase_one_add_one`,
  `PaperLib.SStructure.stdBase_eq_mul_baseUnit_sub_one`: standard base and base-unit identities.
* `PaperLib.SStructure.exists_commSStructure`, `PaperLib.SStructure.exists_sField`: concrete
  finite non-vacuity witnesses on `Bool` and `Bool × Bool`.

## References

* B. Santangelo, *An Introduction To S-Structures And Defining Division By Zero*,
  arXiv:1611.06838 (2016).
* J. Carlström, *Wheels – on division by zero*, Math. Struct. Comput. Sci. **14** (2004), no. 1,
  143–184, doi:10.1017/s0960129503004110.
-/

public section

universe u v

namespace PaperLib

/-- A Santangelo structure (S-structure) is an abelian additive group `(S, +)` equipped with a
binary multiplication `*` for which there exists `s : S` with `0 * s ≠ 0` or `s * 0 ≠ 0`. -/
class SStructure (S : Type u) [AddCommGroup S] [Mul S] : Prop where
  /-- Multiplication by `0` is not identically zero on `S`. -/
  exists_zero_mul_or_mul_zero_ne_zero : ∃ s : S, 0 * s ≠ 0 ∨ s * 0 ≠ 0

/-- A commutative S-structure is an S-structure whose multiplication is commutative. -/
class CommSStructure (S : Type u) [AddCommGroup S] [Mul S] : Prop extends SStructure S where
  /-- Commutativity of multiplication. -/
  mul_comm : ∀ s t : S, s * t = t * s

namespace SStructure

/-- Right distributivity of multiplication over addition on a type `S`. -/
def IsRightDistributive (S : Type u) [Add S] [Mul S] : Prop :=
  ∀ a b c : S, (a + b) * c = a * c + b * c

/-- Left distributivity of multiplication over addition on a type `S`. -/
def IsLeftDistributive (S : Type u) [Add S] [Mul S] : Prop :=
  ∀ a b c : S, a * (b + c) = a * b + a * c

/-- Two-sided distributivity of multiplication over addition on a type `S`. -/
def IsDistributive (S : Type u) [Add S] [Mul S] : Prop :=
  IsLeftDistributive S ∧ IsRightDistributive S

theorem isRightDistributive_iff (S : Type u) [Add S] [Mul S] :
    IsRightDistributive S ↔ ∀ a b c : S, (a + b) * c = a * c + b * c := Iff.rfl

theorem isLeftDistributive_iff (S : Type u) [Add S] [Mul S] :
    IsLeftDistributive S ↔ ∀ a b c : S, a * (b + c) = a * b + a * c := Iff.rfl

@[simp]
theorem isDistributive_iff (S : Type u) [Add S] [Mul S] :
    IsDistributive S ↔ IsLeftDistributive S ∧ IsRightDistributive S := Iff.rfl

/-- A subset `T : Set S` is closed under addition and multiplication. -/
def IsAddMulClosed {S : Type u} [Add S] [Mul S] (T : Set S) : Prop :=
  (∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) ∧ (∀ x ∈ T, ∀ y ∈ T, x * y ∈ T)

theorem isAddMulClosed_iff {S : Type u} [Add S] [Mul S] (T : Set S) :
    IsAddMulClosed T ↔
      (∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) ∧ (∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) := Iff.rfl

/-- An additive-multiplicative isomorphism from `(F, +, *)` onto a closed subset `T ⊆ S`. -/
def IsoOntoSubset (F : Type u) {S : Type v} [Add F] [Mul F] [Add S] [Mul S] (T : Set S) : Prop :=
  IsAddMulClosed T ∧
    ∃ e : Equiv F T,
      (∀ x y : F, (e (x + y) : S) = (e x : S) + (e y : S)) ∧
      (∀ x y : F, (e (x * y) : S) = (e x : S) * (e y : S))

theorem isoOntoSubset_iff (F : Type u) {S : Type v} [Add F] [Mul F] [Add S] [Mul S]
    (T : Set S) :
    IsoOntoSubset F T ↔
      IsAddMulClosed T ∧
      ∃ e : Equiv F T,
        (∀ x y : F, (e (x + y) : S) = (e x : S) + (e y : S)) ∧
        (∀ x y : F, (e (x * y) : S) = (e x : S) * (e y : S)) := Iff.rfl

/-- `S` is an S-extension of `(F, +, *)` if `S` contains a closed subset isomorphic to
`(F, +, *)`. -/
def IsSExtension (F : Type u) (S : Type v) [Add F] [Mul F] [Add S] [Mul S] : Prop :=
  ∃ T : Set S, IsoOntoSubset F T

theorem isSExtension_iff (F : Type u) (S : Type v) [Add F] [Mul F] [Add S] [Mul S] :
    IsSExtension F S ↔ ∃ T : Set S, IsoOntoSubset F T := Iff.rfl

/-- Commutativity of multiplication in a `CommSStructure`. -/
theorem s_mul_comm {S : Type u} [AddCommGroup S] [Mul S] [CommSStructure S] (s t : S) :
    s * t = t * s :=
  CommSStructure.mul_comm s t

/-- For `S` with `0` and `*` and `α : S`, `subSet S α` is the fiber `{s : S | 0 * s = α}`. -/
def subSet (S : Type u) [Zero S] [Mul S] (α : S) : Set S :=
  {s : S | 0 * s = α}

@[simp]
theorem mem_subSet {S : Type u} [Zero S] [Mul S] {α s : S} :
    s ∈ subSet S α ↔ 0 * s = α := Iff.rfl

theorem mem_subSet_iff_mul_zero {S : Type u} [AddCommGroup S] [Mul S] [CommSStructure S]
    {α s : S} : s ∈ subSet S α ↔ s * 0 = α := by
  rw [mem_subSet, s_mul_comm]

/-- The set of scalars `{s : S | 0 * s = 0}` of `S`. -/
def scalars (S : Type u) [Zero S] [Mul S] : Set S :=
  subSet S 0

theorem scalars_eq_subSet_zero (S : Type u) [Zero S] [Mul S] :
    scalars S = subSet S 0 := by rfl

@[simp]
theorem mem_scalars {S : Type u} [Zero S] [Mul S] {s : S} :
    s ∈ scalars S ↔ 0 * s = 0 := Iff.rfl

theorem mem_scalars_iff_mul_zero {S : Type u} [AddCommGroup S] [Mul S] [CommSStructure S] {s : S} :
    s ∈ scalars S ↔ s * 0 = 0 :=
  mem_subSet_iff_mul_zero

/-- The characteristic index `{α : S | (subSet S α).Nonempty}` of `S`. -/
def charIndex (S : Type u) [Zero S] [Mul S] : Set S :=
  {α : S | (subSet S α).Nonempty}

@[simp]
theorem mem_charIndex {S : Type u} [Zero S] [Mul S] {α : S} :
    α ∈ charIndex S ↔ (subSet S α).Nonempty := Iff.rfl

theorem mem_charIndex_iff_exists {S : Type u} [Zero S] [Mul S] {α : S} :
    α ∈ charIndex S ↔ ∃ s : S, 0 * s = α := Iff.rfl

/-- `S` is regular if `0 * s ∈ scalars S` for every `s : S`. -/
def IsRegular (S : Type u) [Zero S] [Mul S] : Prop :=
  ∀ s : S, 0 * s ∈ scalars S

theorem isRegular_iff (S : Type u) [Zero S] [Mul S] :
    IsRegular S ↔ ∀ s : S, 0 * s ∈ scalars S := Iff.rfl

/-- `S` is complete regular if it is regular and every `α ∈ scalars S` has a preimage `s : S`
with `0 * s = α`. -/
def IsCompleteRegular (S : Type u) [Zero S] [Mul S] : Prop :=
  IsRegular S ∧ ∀ α ∈ scalars S, ∃ s : S, 0 * s = α

theorem isCompleteRegular_iff (S : Type u) [Zero S] [Mul S] :
    IsCompleteRegular S ↔ IsRegular S ∧ ∀ α ∈ scalars S, ∃ s : S, 0 * s = α := Iff.rfl

/-- Given `α : S`, an element `q : S` is a base for `subSet S α` if `q ∈ subSet S α`,
translating `q` by any scalar stays in `subSet S α`, and every element of `subSet S α` is
`q + β` for some scalar `β`. -/
def IsBase {S : Type u} [Zero S] [Add S] [Mul S] (α q : S) : Prop :=
  q ∈ subSet S α ∧
    (∀ β ∈ scalars S, q + β ∈ subSet S α) ∧
    (∀ s ∈ subSet S α, ∃ β ∈ scalars S, s = q + β)

theorem isBase_iff {S : Type u} [Zero S] [Add S] [Mul S] {α q : S} :
    IsBase α q ↔
      q ∈ subSet S α ∧
      (∀ β ∈ scalars S, q + β ∈ subSet S α) ∧
      (∀ s ∈ subSet S α, ∃ β ∈ scalars S, s = q + β) := Iff.rfl

/-- `S` is coordinated if `scalars S` is nonempty and every `α ∈ charIndex S` admits a base for
`subSet S α`. -/
def IsCoordinated (S : Type u) [Zero S] [Add S] [Mul S] : Prop :=
  (scalars S).Nonempty ∧ ∀ α ∈ charIndex S, ∃ q : S, IsBase α q

theorem isCoordinated_iff (S : Type u) [Zero S] [Add S] [Mul S] :
    IsCoordinated S ↔ (scalars S).Nonempty ∧ ∀ α ∈ charIndex S, ∃ q : S, IsBase α q :=
  Iff.rfl

end SStructure

/-- Standard bases on a commutative S-structure with a distinguished element `1 : S` consist of a
designated base `q0One ∈ SStructure.subSet S 1` satisfying `q0One = 1 * (q0One + 1) - 1` such that
for every `α ∈ SStructure.charIndex S`, `α * (q0One + 1) - 1` is a base for
`SStructure.subSet S α`. -/
class HasStandardBases (S : Type u) [AddCommGroup S] [Mul S] [CommSStructure S] [One S] where
  /-- The designated standard base `q₀(1)` in the `1`-fiber. -/
  q0One : S
  /-- `q0One` is a base for `SStructure.subSet S 1`. -/
  q0One_isBase : SStructure.IsBase (S := S) 1 q0One
  /-- Consistency at `α = 1`: `q0One = 1 * (q0One + 1) - 1`. -/
  q0One_eq : q0One = 1 * (q0One + 1) - 1
  /-- For every `α ∈ SStructure.charIndex S`, `α * (q0One + 1) - 1` is a base for
  `SStructure.subSet S α`. -/
  stdBase_isBase : ∀ α ∈ SStructure.charIndex S, SStructure.IsBase (S := S) α (α * (q0One + 1) - 1)

namespace SStructure

/-- The standard base `q₀(α) = α * (q0One + 1) - 1`. -/
def stdBase {S : Type u} [AddCommGroup S] [Mul S] [CommSStructure S] [One S]
    [HasStandardBases S] (α : S) : S :=
  α * (HasStandardBases.q0One + 1) - 1

theorem stdBase_def {S : Type u} [AddCommGroup S] [Mul S] [CommSStructure S] [One S]
    [HasStandardBases S] (α : S) :
    stdBase α = α * (HasStandardBases.q0One + 1) - 1 := by rfl

@[simp]
theorem stdBase_one {S : Type u} [AddCommGroup S] [Mul S] [CommSStructure S] [One S]
    [HasStandardBases S] : stdBase (1 : S) = HasStandardBases.q0One :=
  HasStandardBases.q0One_eq.symm

/-- The base unit `A = q0One + 1`. -/
def baseUnit (S : Type u) [AddCommGroup S] [Mul S] [CommSStructure S] [One S]
    [HasStandardBases S] : S :=
  HasStandardBases.q0One (S := S) + 1

theorem baseUnit_def (S : Type u) [AddCommGroup S] [Mul S] [CommSStructure S] [One S]
    [HasStandardBases S] : baseUnit S = HasStandardBases.q0One + 1 := by rfl

theorem baseUnit_eq_stdBase_one_add_one (S : Type u) [AddCommGroup S] [Mul S]
    [CommSStructure S] [One S] [HasStandardBases S] : baseUnit S = stdBase (1 : S) + 1 := by
  rw [baseUnit_def, stdBase_one]

theorem stdBase_eq_mul_baseUnit_sub_one {S : Type u} [AddCommGroup S] [Mul S]
    [CommSStructure S] [One S] [HasStandardBases S] (α : S) :
    stdBase α = α * baseUnit S - 1 := by rfl

/-- `S` is wheel distributive if `s * (t + r) + s * 0 = s * t + s * r` for all `s, t, r : S`. -/
def IsWheelDistributive (S : Type u) [Zero S] [Add S] [Mul S] : Prop :=
  ∀ s t r : S, s * (t + r) + s * 0 = s * t + s * r

theorem isWheelDistributive_iff (S : Type u) [Zero S] [Add S] [Mul S] :
    IsWheelDistributive S ↔ ∀ s t r : S, s * (t + r) + s * 0 = s * t + s * r := Iff.rfl

/-- `S` is S-associative if for all `m, n ∈ scalars S` and `s : S`,
`m * (n * s) = (m * n) * s - ((m - 1) * (n - 1)) * (0 * s)`. -/
def IsSAssociative (S : Type u) [Zero S] [Sub S] [Mul S] [One S] : Prop :=
  ∀ m ∈ scalars S, ∀ n ∈ scalars S, ∀ s : S,
    m * (n * s) = (m * n) * s - ((m - 1) * (n - 1)) * (0 * s)

theorem isSAssociative_iff (S : Type u) [Zero S] [Sub S] [Mul S] [One S] :
    IsSAssociative S ↔
      ∀ m ∈ scalars S, ∀ n ∈ scalars S, ∀ s : S,
        m * (n * s) = (m * n) * s - ((m - 1) * (n - 1)) * (0 * s) := Iff.rfl

/-- An element `e : S` is a unity (multiplicative identity) of `S` if `e ∈ charIndex S` and
`e * s = s ∧ s * e = s` for all `s : S`. -/
def IsUnity {S : Type u} [Zero S] [Mul S] (e : S) : Prop :=
  e ∈ charIndex S ∧ ∀ s : S, e * s = s ∧ s * e = s

theorem isUnity_iff {S : Type u} [Zero S] [Mul S] {e : S} :
    IsUnity e ↔ e ∈ charIndex S ∧ ∀ s : S, e * s = s ∧ s * e = s := Iff.rfl

/-- `S` has unity if there exists `e : S` satisfying `IsUnity e`. -/
def HasUnity (S : Type u) [Zero S] [Mul S] : Prop :=
  ∃ e : S, IsUnity e

theorem hasUnity_iff (S : Type u) [Zero S] [Mul S] :
    HasUnity S ↔ ∃ e : S, IsUnity e := Iff.rfl

/-- `S` has scalar inverses if it has a unity `e` and every nonzero scalar `x ∈ scalars S` has an
inverse `y ∈ scalars S` with `x * y = e ∧ y * x = e`. -/
def HasScalarInverses (S : Type u) [Zero S] [Mul S] : Prop :=
  ∃ e : S, IsUnity e ∧
    ∀ x ∈ scalars S, x ≠ 0 → ∃ y ∈ scalars S, x * y = e ∧ y * x = e

theorem hasScalarInverses_iff (S : Type u) [Zero S] [Mul S] :
    HasScalarInverses S ↔
      ∃ e : S, IsUnity e ∧
        ∀ x ∈ scalars S, x ≠ 0 → ∃ y ∈ scalars S, x * y = e ∧ y * x = e := Iff.rfl

/-- The subset `{s : S | ∃ x ∈ scalars S, s = 1 * x}` of scalar multiples by `1`. -/
def oneMulScalars (S : Type u) [Zero S] [Mul S] [One S] : Set S :=
  {s : S | ∃ x ∈ scalars S, s = 1 * x}

@[simp]
theorem mem_oneMulScalars {S : Type u} [Zero S] [Mul S] [One S] {s : S} :
    s ∈ oneMulScalars S ↔ ∃ x ∈ scalars S, s = 1 * x := Iff.rfl

end SStructure

/-- An essential S-structure is a commutative S-structure with `1 : S` that is wheel
distributive, S-associative, has standard bases, satisfies `0, 1 ∈ SStructure.scalars S`, and
satisfies `SStructure.scalars S = SStructure.oneMulScalars S`. -/
class EssentialSStructure (S : Type u) [AddCommGroup S] [Mul S] [One S]
    extends CommSStructure S, HasStandardBases S where
  /-- Wheel distributivity of multiplication over addition. -/
  wheel_distrib : SStructure.IsWheelDistributive S
  /-- S-associativity of scalar multiplication. -/
  s_assoc : SStructure.IsSAssociative S
  /-- `0` is a scalar (`0 * 0 = 0`). -/
  zero_mem_scalars : (0 : S) ∈ SStructure.scalars S
  /-- `1` is a scalar (`0 * 1 = 0`). -/
  one_mem_scalars : (1 : S) ∈ SStructure.scalars S
  /-- Every scalar is of the form `1 * x` for some scalar `x`. -/
  scalars_eq_one_mul : SStructure.scalars S = SStructure.oneMulScalars S

/-- A Santangelo ring (S-ring) is an essential S-structure with unity. -/
class SRing (S : Type u) [AddCommGroup S] [Mul S] [One S] extends EssentialSStructure S where
  /-- Existence of a multiplicative unity in `SStructure.charIndex S`. -/
  has_unity : SStructure.HasUnity S

/-- A Santangelo field (S-field) is an S-ring with scalar inverses. -/
class SField (S : Type u) [AddCommGroup S] [Mul S] [One S] extends SRing S where
  /-- Existence of multiplicative inverses for all nonzero scalars. -/
  has_scalar_inverses : SStructure.HasScalarInverses S

namespace SStructure

/-- `S` is a proper S-extension of `(F, +, *)` if it is an S-extension of `F` and
`(scalars S, +, *)` is isomorphic to `(F, +, *)`. -/
def IsProperSExtension (F : Type u) (S : Type v) [Add F] [Mul F]
    [Zero S] [Add S] [Mul S] : Prop :=
  IsSExtension F S ∧ IsoOntoSubset F (scalars S)

@[simp]
theorem isProperSExtension_iff (F : Type u) (S : Type v) [Add F] [Mul F]
    [Zero S] [Add S] [Mul S] :
    IsProperSExtension F S ↔ IsSExtension F S ∧ IsoOntoSubset F (scalars S) := Iff.rfl

/-- Division by scalars relation: `q` is a quotient of `s : S` by a scalar `m ∈ scalars S`
if `s = m * q` and `s = q * m`. -/
def IsScalarQuotient {S : Type u} [Zero S] [Mul S] (s m q : S) : Prop :=
  m ∈ scalars S ∧ s = m * q ∧ s = q * m

theorem isScalarQuotient_iff {S : Type u} [Zero S] [Mul S] {s m q : S} :
    IsScalarQuotient s m q ↔ m ∈ scalars S ∧ s = m * q ∧ s = q * m := Iff.rfl

/-- In an essential S-structure, for `α ∈ charIndex S`, the standard base `stdBase α` is
reversible if there exists `αStar ∈ charIndex S` such that
`stdBase 1 = αStar * (stdBase α + α) - α`. -/
def IsReversibleBase {S : Type u} [AddCommGroup S] [Mul S] [CommSStructure S] [One S]
    [HasStandardBases S] (α : S) : Prop :=
  α ∈ charIndex S ∧
    ∃ αStar ∈ charIndex S, stdBase (1 : S) = αStar * (stdBase α + α) - α

theorem isReversibleBase_iff {S : Type u} [AddCommGroup S] [Mul S] [CommSStructure S] [One S]
    [HasStandardBases S] {α : S} :
    IsReversibleBase α ↔
      α ∈ charIndex S ∧
        ∃ αStar ∈ charIndex S, stdBase (1 : S) = αStar * (stdBase α + α) - α := Iff.rfl

/-- Non-vacuity witness: there exists a commutative S-structure on a nonempty type. -/
theorem exists_commSStructure :
    ∃ (S : Type) (_ : AddCommGroup S) (_ : Mul S) (_ : CommSStructure S), Nonempty S := by
  let _ : Zero Bool := ⟨false⟩
  let _ : Add Bool := ⟨Bool.xor⟩
  let _ : Neg Bool := ⟨id⟩
  let instAdd : AddCommGroup Bool :=
    { add := Bool.xor
      add_assoc := Bool.xor_assoc
      zero := false
      zero_add := Bool.false_xor
      add_zero := Bool.xor_false
      nsmul := nsmulRec
      neg := id
      sub := Bool.xor
      sub_eq_add_neg := fun _ _ => rfl
      zsmul := zsmulRec
      neg_add_cancel := Bool.xor_self
      add_comm := Bool.xor_comm }
  let instMul : Mul Bool := ⟨Bool.xor⟩
  let instComm : CommSStructure Bool :=
    { exists_zero_mul_or_mul_zero_ne_zero := ⟨true, Or.inl (by decide)⟩
      mul_comm := Bool.xor_comm }
  exact ⟨Bool, instAdd, instMul, instComm, ⟨false⟩⟩

/-- Non-vacuity witness: there exists an S-field on a nonempty type (`Bool × Bool` with
componentwise exclusive-or addition and Santangelo pair multiplication). -/
theorem exists_sField :
    ∃ (S : Type) (_ : AddCommGroup S) (_ : Mul S) (_ : One S) (_ : SField S), Nonempty S := by
  let instZero : Zero (Bool × Bool) := ⟨(false, false)⟩
  let instOne : One (Bool × Bool) := ⟨(true, false)⟩
  let addFn : Bool × Bool → Bool × Bool → Bool × Bool :=
    fun a b => (Bool.xor a.1 b.1, Bool.xor a.2 b.2)
  let instAddOp : Add (Bool × Bool) := ⟨addFn⟩
  let instNeg : Neg (Bool × Bool) := ⟨id⟩
  let instSub : Sub (Bool × Bool) := ⟨addFn⟩
  let instAdd : AddCommGroup (Bool × Bool) :=
    { add := addFn
      add_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
      zero := (false, false)
      zero_add := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
      add_zero := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
      nsmul := nsmulRec
      neg := id
      sub := addFn
      sub_eq_add_neg := fun _ _ => rfl
      zsmul := zsmulRec
      neg_add_cancel := fun ⟨a1, a2⟩ => by cases a1 <;> cases a2 <;> rfl
      add_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl }
  let mulFn : Bool × Bool → Bool × Bool → Bool × Bool := fun a b =>
    (Bool.xor (Bool.xor (a.1 && b.1) (Bool.xor a.2 b.2))
        (Bool.xor (a.1 && b.2) (a.2 && b.1)),
     Bool.xor (a.2 && b.2) (Bool.xor (a.1 && b.2) (a.2 && b.1)))
  let instMul : Mul (Bool × Bool) := ⟨mulFn⟩
  let instComm : CommSStructure (Bool × Bool) :=
    { exists_zero_mul_or_mul_zero_ne_zero := ⟨(false, true), Or.inl (by decide)⟩
      mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl }
  have hzero_mul : ∀ s : Bool × Bool, (0 : Bool × Bool) * s = (s.2, false) := by
    intro ⟨s1, s2⟩
    cases s1 <;> cases s2 <;> rfl
  have hmem_sub : ∀ α s : Bool × Bool, s ∈ subSet (Bool × Bool) α ↔ (s.2, false) = α := by
    intro α s
    rw [mem_subSet, hzero_mul]
  have hmem_sc : ∀ s : Bool × Bool, s ∈ scalars (Bool × Bool) ↔ s.2 = false := by
    intro ⟨s1, s2⟩
    rw [scalars, hmem_sub, Prod.ext_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  have hmem_ci : ∀ α : Bool × Bool, α ∈ charIndex (Bool × Bool) ↔ α.2 = false := by
    intro ⟨a1, a2⟩
    rw [mem_charIndex_iff_exists]
    constructor
    · rintro ⟨⟨s1, s2⟩, hs⟩
      rw [hzero_mul, Prod.ext_iff] at hs
      exact hs.2.symm
    · intro ha
      subst ha
      exact ⟨(false, a1), hzero_mul (false, a1)⟩
  have hbase_q01 : IsBase (1 : Bool × Bool) (false, true) := by
    rw [isBase_iff]
    refine ⟨(hmem_sub _ _).mpr rfl, fun ⟨b1, b2⟩ hb => ?_, fun ⟨s1, s2⟩ hs => ?_⟩
    · rw [hmem_sc] at hb
      subst hb
      exact (hmem_sub _ _).mpr rfl
    · rw [hmem_sub, Prod.ext_iff] at hs
      obtain ⟨hs2, _⟩ := hs
      change s2 = true at hs2
      subst hs2
      exact ⟨(s1, false), (hmem_sc _).mpr rfl, by cases s1 <;> rfl⟩
  have hstd : ∀ α ∈ charIndex (Bool × Bool),
      IsBase α (α * ((false, true) + (1 : Bool × Bool)) - 1) := by
    intro ⟨a1, a2⟩ hα
    rw [hmem_ci] at hα
    subst hα
    have hcalc : (a1, false) * ((false, true) + (1 : Bool × Bool)) - 1 = (false, a1) := by
      cases a1 <;> rfl
    rw [hcalc, isBase_iff]
    refine ⟨(hmem_sub _ _).mpr rfl, fun ⟨b1, b2⟩ hb => ?_, fun ⟨s1, s2⟩ hs => ?_⟩
    · rw [hmem_sc] at hb
      subst hb
      cases a1 <;> exact (hmem_sub _ _).mpr rfl
    · rw [hmem_sub, Prod.ext_iff] at hs
      obtain ⟨hs2, _⟩ := hs
      change s2 = a1 at hs2
      exact ⟨(s1, false), (hmem_sc _).mpr rfl, by subst hs2; cases s1 <;> cases s2 <;> rfl⟩
  let instBases : HasStandardBases (Bool × Bool) :=
    { q0One := (false, true)
      q0One_isBase := hbase_q01
      q0One_eq := by decide
      stdBase_isBase := hstd }
  let instEss : EssentialSStructure (Bool × Bool) :=
    { toCommSStructure := instComm
      toHasStandardBases := instBases
      wheel_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
      s_assoc := fun ⟨m1, m2⟩ hm ⟨n1, n2⟩ hn ⟨s1, s2⟩ => by
        rw [hmem_sc] at hm hn
        subst hm; subst hn
        cases m1 <;> cases n1 <;> cases s1 <;> cases s2 <;> rfl
      zero_mem_scalars := (hmem_sc _).mpr rfl
      one_mem_scalars := (hmem_sc _).mpr rfl
      scalars_eq_one_mul := by
        ext ⟨x1, x2⟩
        simp only [mem_oneMulScalars, hmem_sc]
        constructor
        · intro hx
          subst hx
          exact ⟨(x1, false), rfl, by cases x1 <;> rfl⟩
        · rintro ⟨⟨y1, y2⟩, hy, hxy⟩
          change y2 = false at hy
          subst hy
          cases y1 <;> exact (Prod.ext_iff.mp hxy).2 }
  let instRing : SRing (Bool × Bool) :=
    { toEssentialSStructure := instEss
      has_unity := ⟨(true, false), (hmem_ci _).mpr rfl, fun ⟨s1, s2⟩ => by
        cases s1 <;> cases s2 <;> exact ⟨rfl, rfl⟩⟩ }
  let instField : SField (Bool × Bool) :=
    { toSRing := instRing
      has_scalar_inverses := ⟨(true, false),
        ⟨(hmem_ci _).mpr rfl, fun ⟨s1, s2⟩ => by cases s1 <;> cases s2 <;> exact ⟨rfl, rfl⟩⟩,
        fun ⟨x1, x2⟩ hx hx0 => by
          rw [hmem_sc] at hx
          subst hx
          cases x1
          · exact absurd rfl hx0
          · exact ⟨(true, false), (hmem_sc _).mpr rfl, rfl, rfl⟩⟩ }
  exact ⟨Bool × Bool, instAdd, instMul, instOne, instField, ⟨(false, false)⟩⟩

end SStructure

end PaperLib
