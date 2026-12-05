module

public import PaperLib.Algebra.NonAssoc.Novikov

/-!
# Right-Commutative, Two-Sided Alia, and Bicommutative Algebras

This module develops right- and left-commutative magmas, Dzhumadil'daev's two-sided Alia rings, and
bicommutative (LR) rings and `R`-algebras over arbitrary commutative rings without characteristic or
unitality hypotheses:

1. **Right- and left-commutative magmas** (`IsRightCommutative`, `IsLeftCommutative`): magma-level
   typeclasses for `(x * y) * z = (x * z) * y` and `x * (y * z) = y * (x * z)`, permanence across
   injective multiplicative maps, `MulEquiv`, submagmas, direct products, `MulOpposite` duality,
   `CommSemigroup`, characterization on `CommMagma` via associativity, and instances from
   `LeftNovikovRing` and `RightNovikovRing`.
2. **Two-sided Alia rings** (`IsTwoSidedAlia`): nonassociative rings satisfying both cyclic
   commutator-multiplication identities `⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0` and
   `x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0`, decomposition of the Lie Jacobian as the difference
   of the right and left Alia sums, Lie-admissibility of every two-sided Alia ring, and automatic
   two-sided Alia structure on every right-commutative (respectively left-commutative)
   Lie-admissible ring — in particular on every left or right Novikov ring.
3. **Bicommutative (LR) rings and algebras** (`BicommutativeRing`, `BicommutativeAlgebra`):
   simultaneously left- and right-commutative rings and `R`-algebras, canonical instances of
   `LieAdmissibleRing`, `IsTwoSidedAlia`, and `LieAdmissibleAlgebra`, opposite-ring self-duality,
   direct products, inheritance by `NonUnitalSubring` and `NonUnitalSubalgebra`, and `abbrev`
   bridges from `NonUnitalCommRing`, `CommRing`, and commutative `Algebra`.
4. **Dzhumadil'daev–Tulenbaev–Ismailov identities and derived commutativity/associativity**:
   universal degree-four and degree-five identities `(a * b) * (c * d) = (a * d) * (c * b) =
   (c * b) * (a * d) = (c * d) * (a * b)` and `((a * b) * (c * d)) * e = (a * b) * ((c * d) * e)`,
   metabelian commutator vanishing `⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0`, and the canonical `NonUnitalCommRing`
   structure on the derived subring `BicommutativeRing.derivedSubring A`.
5. **Pre-Lie and Novikov separation** (`NonNovikovBicommutative`): over any nontrivial commutative
   ring `R`, `R × R` with `(a₁, a₂) * (b₁, b₂) = (a₁ * b₂, 0)` is a noncommutative, nonassociative
   bicommutative (and right Novikov) `R`-algebra admitting no `LeftPreLieRing` or `LeftNovikovRing`
   structure, while its product with its opposite is a bicommutative `R`-algebra that is neither
   left pre-Lie nor right pre-Lie.

## Main declarations

- `IsRightCommutative`, `IsLeftCommutative`, `isRightCommutative_iff`, `isLeftCommutative_iff`,
  `IsRightCommutative.mulEquiv_iff`, `IsLeftCommutative.mulEquiv_iff`,
  `MulOpposite.instIsRightCommutative`, `MulOpposite.instIsLeftCommutative`,
  `CommSemigroup.instIsRightCommutative`, `CommSemigroup.instIsLeftCommutative`,
  `CommMagma.isRightCommutative_iff_mul_assoc`, `LeftNovikovRing.instIsRightCommutative`,
  `RightNovikovRing.instIsLeftCommutative`.
- `IsTwoSidedAlia`, `isTwoSidedAlia_iff`, `lie_jacobi_eq_alia_sub`,
  `IsTwoSidedAlia.lieAdmissibleRing`, `IsRightCommutative.lie_mul_cyclic`,
  `IsLeftCommutative.mul_lie_cyclic`, `IsRightCommutative.instIsTwoSidedAlia`,
  `IsLeftCommutative.instIsTwoSidedAlia`, `LeftNovikovRing.instIsTwoSidedAlia`,
  `RightNovikovRing.instIsTwoSidedAlia`.
- `BicommutativeRing`, `BicommutativeAlgebra`, `BicommutativeRing.instLieAdmissibleRing`,
  `BicommutativeRing.instIsTwoSidedAlia`, `BicommutativeAlgebra.instLieAdmissibleAlgebra`,
  `NonUnitalCommRing.instBicommutativeRing`, `CommRing.instBicommutativeRing`,
  `Algebra.instBicommutativeAlgebra`.
- `bicommutative_mul_mul_swap_right`, `bicommutative_mul_mul_swap_left`,
  `bicommutative_mul_mul_comm`, `bicommutative_mul_mul_assoc_left`,
  `bicommutative_mul_mul_assoc_right`, `BicommutativeRing.associator_mul_mul_left`,
  `BicommutativeRing.associator_mul_mul_right`, `BicommutativeRing.lie_mul_mul`,
  `BicommutativeRing.lie_lie_lie`, `BicommutativeRing.derivedSubring`,
  `BicommutativeRing.instNonUnitalCommRingDerivedSubring`.
- `NonNovikovBicommutative`, `NonNovikovBicommutative.exists_mul_ne_comm`,
  `NonNovikovBicommutative.exists_mul_assoc_ne`,
  `NonNovikovBicommutative.not_exists_leftPreLieRing`,
  `NonNovikovBicommutative.not_exists_leftNovikovRing`,
  `NonNovikovBicommutative.not_exists_rightPreLieRing_mulOpposite`,
  `NonNovikovBicommutative.not_exists_leftPreLieRing_prod`,
  `NonNovikovBicommutative.not_exists_rightPreLieRing_prod`.
-/

public section

namespace PaperLib

/-! ### 1. Right-commutative and left-commutative magmas -/

/-- A magma `A` is *right-commutative* if right multiplications pairwise commute:
`(x * y) * z = (x * z) * y` for all `x, y, z : A`. -/
class IsRightCommutative (A : Type*) [Mul A] : Prop where
  /-- Right-commutativity of multiplication: `(x * y) * z = (x * z) * y`. -/
  mul_right_comm : ∀ x y z : A, (x * y) * z = (x * z) * y

/-- A magma `A` is *left-commutative* if left multiplications pairwise commute:
`x * (y * z) = y * (x * z)` for all `x, y, z : A`. -/
class IsLeftCommutative (A : Type*) [Mul A] : Prop where
  /-- Left-commutativity of multiplication: `x * (y * z) = y * (x * z)`. -/
  mul_left_comm : ∀ x y z : A, x * (y * z) = y * (x * z)

section MagmaLaws

variable {A B : Type*} [Mul A] [Mul B]

@[grind =]
theorem isRightCommutative_iff :
    IsRightCommutative A ↔ ∀ x y z : A, (x * y) * z = (x * z) * y :=
  ⟨fun h ↦ h.mul_right_comm, fun h ↦ ⟨h⟩⟩

@[grind =]
theorem isLeftCommutative_iff :
    IsLeftCommutative A ↔ ∀ x y z : A, x * (y * z) = y * (x * z) :=
  ⟨fun h ↦ h.mul_left_comm, fun h ↦ ⟨h⟩⟩

/-- Right-commutativity pulls back along injective multiplicative maps. -/
theorem Function.Injective.isRightCommutative {F : Type*} [FunLike F A B] [MulHomClass F A B]
    (f : F) (hf : Function.Injective f) [IsRightCommutative B] : IsRightCommutative A where
  mul_right_comm x y z := hf <| by simp only [map_mul, IsRightCommutative.mul_right_comm]

/-- Left-commutativity pulls back along injective multiplicative maps. -/
theorem Function.Injective.isLeftCommutative {F : Type*} [FunLike F A B] [MulHomClass F A B]
    (f : F) (hf : Function.Injective f) [IsLeftCommutative B] : IsLeftCommutative A where
  mul_left_comm x y z := hf <| by simp only [map_mul, IsLeftCommutative.mul_left_comm]

/-- Right-commutativity transfers across multiplicative equivalences. -/
theorem IsRightCommutative.mulEquiv_iff (e : A ≃* B) :
    IsRightCommutative A ↔ IsRightCommutative B :=
  ⟨fun _ ↦ Function.Injective.isRightCommutative e.symm e.symm.injective,
    fun _ ↦ Function.Injective.isRightCommutative e e.injective⟩

/-- Left-commutativity transfers across multiplicative equivalences. -/
theorem IsLeftCommutative.mulEquiv_iff (e : A ≃* B) :
    IsLeftCommutative A ↔ IsLeftCommutative B :=
  ⟨fun _ ↦ Function.Injective.isLeftCommutative e.symm e.symm.injective,
    fun _ ↦ Function.Injective.isLeftCommutative e e.injective⟩

namespace MulMemClass

/-- Every submagma (`MulMemClass`) of a right-commutative magma is right-commutative. -/
@[expose]
instance instIsRightCommutative {S : Type*} [SetLike S A] [MulMemClass S A]
    [IsRightCommutative A] (s : S) : IsRightCommutative s :=
  Function.Injective.isRightCommutative (_root_.MulMemClass.subtype s) Subtype.val_injective

/-- Every submagma (`MulMemClass`) of a left-commutative magma is left-commutative. -/
@[expose]
instance instIsLeftCommutative {S : Type*} [SetLike S A] [MulMemClass S A]
    [IsLeftCommutative A] (s : S) : IsLeftCommutative s :=
  Function.Injective.isLeftCommutative (_root_.MulMemClass.subtype s) Subtype.val_injective

end MulMemClass

namespace Prod

/-- Direct products of right-commutative magmas are right-commutative. -/
@[expose]
instance instIsRightCommutative [IsRightCommutative A] [IsRightCommutative B] :
    IsRightCommutative (A × B) where
  mul_right_comm x y z := _root_.Prod.ext (IsRightCommutative.mul_right_comm x.1 y.1 z.1)
    (IsRightCommutative.mul_right_comm x.2 y.2 z.2)

/-- Direct products of left-commutative magmas are left-commutative. -/
@[expose]
instance instIsLeftCommutative [IsLeftCommutative A] [IsLeftCommutative B] :
    IsLeftCommutative (A × B) where
  mul_left_comm x y z := _root_.Prod.ext (IsLeftCommutative.mul_left_comm x.1 y.1 z.1)
    (IsLeftCommutative.mul_left_comm x.2 y.2 z.2)

end Prod

namespace MulOpposite

/-- Opposite duality: `Aᵐᵒᵖ` is right-commutative whenever `A` is left-commutative. -/
@[expose]
instance instIsRightCommutative [IsLeftCommutative A] : IsRightCommutative Aᵐᵒᵖ where
  mul_right_comm x y z := _root_.MulOpposite.unop_injective <|
    IsLeftCommutative.mul_left_comm (_root_.MulOpposite.unop z) (_root_.MulOpposite.unop y)
      (_root_.MulOpposite.unop x)

/-- Opposite duality: `Aᵐᵒᵖ` is left-commutative whenever `A` is right-commutative. -/
@[expose]
instance instIsLeftCommutative [IsRightCommutative A] : IsLeftCommutative Aᵐᵒᵖ where
  mul_left_comm x y z := _root_.MulOpposite.unop_injective <|
    IsRightCommutative.mul_right_comm (_root_.MulOpposite.unop z) (_root_.MulOpposite.unop y)
      (_root_.MulOpposite.unop x)

/-- `Aᵐᵒᵖ` is right-commutative if and only if `A` is left-commutative. -/
theorem isRightCommutative_iff : IsRightCommutative Aᵐᵒᵖ ↔ IsLeftCommutative A :=
  ⟨fun h ↦ ⟨fun x y z ↦ congrArg _root_.MulOpposite.unop
      (h.mul_right_comm (_root_.MulOpposite.op z) (_root_.MulOpposite.op y)
        (_root_.MulOpposite.op x))⟩,
    fun _ ↦ inferInstance⟩

/-- `Aᵐᵒᵖ` is left-commutative if and only if `A` is right-commutative. -/
theorem isLeftCommutative_iff : IsLeftCommutative Aᵐᵒᵖ ↔ IsRightCommutative A :=
  ⟨fun h ↦ ⟨fun x y z ↦ congrArg _root_.MulOpposite.unop
      (h.mul_left_comm (_root_.MulOpposite.op z) (_root_.MulOpposite.op y)
        (_root_.MulOpposite.op x))⟩,
    fun _ ↦ inferInstance⟩

end MulOpposite

end MagmaLaws

namespace CommSemigroup

/-- Every commutative semigroup is right-commutative. -/
@[expose]
instance (priority := 100) instIsRightCommutative {S : Type*} [CommSemigroup S] :
    IsRightCommutative S := ⟨mul_right_comm⟩

/-- Every commutative semigroup is left-commutative. -/
@[expose]
instance (priority := 100) instIsLeftCommutative {S : Type*} [CommSemigroup S] :
    IsLeftCommutative S := ⟨mul_left_comm⟩

end CommSemigroup

namespace CommMagma

variable {C : Type*} [CommMagma C]

/-- A commutative magma is right-commutative if and only if its multiplication is associative. -/
theorem isRightCommutative_iff_mul_assoc :
    IsRightCommutative C ↔ ∀ x y z : C, (x * y) * z = x * (y * z) := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ⟨fun x y z ↦ ?_⟩⟩
  · calc
      (x * y) * z = (y * x) * z := by rw [mul_comm x y]
      _ = (y * z) * x := h.mul_right_comm y x z
      _ = x * (y * z) := mul_comm (y * z) x
  · rw [h x y z, mul_comm y z, ← h x z y]

/-- A commutative magma is left-commutative if and only if its multiplication is associative. -/
theorem isLeftCommutative_iff_mul_assoc :
    IsLeftCommutative C ↔ ∀ x y z : C, (x * y) * z = x * (y * z) := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ⟨fun x y z ↦ ?_⟩⟩
  · calc
      (x * y) * z = z * (x * y) := mul_comm (x * y) z
      _ = x * (z * y) := h.mul_left_comm z x y
      _ = x * (y * z) := by rw [mul_comm z y]
  · rw [← h x y z, mul_comm x y, h y x z]

/-- On a commutative magma, right-commutativity and left-commutativity are equivalent. -/
theorem isRightCommutative_iff_isLeftCommutative :
    IsRightCommutative C ↔ IsLeftCommutative C :=
  isRightCommutative_iff_mul_assoc.trans isLeftCommutative_iff_mul_assoc.symm

end CommMagma

namespace LeftNovikovRing

/-- Every left Novikov ring is right-commutative. -/
@[expose]
instance instIsRightCommutative {A : Type*} [LeftNovikovRing A] : IsRightCommutative A where
  mul_right_comm := _root_.LeftNovikovRing.mul_right_comm

end LeftNovikovRing

namespace RightNovikovRing

/-- Every right Novikov ring is left-commutative. -/
@[expose]
instance instIsLeftCommutative {A : Type*} [RightNovikovRing A] : IsLeftCommutative A where
  mul_left_comm := _root_.RightNovikovRing.mul_left_comm

end RightNovikovRing

/-! ### 2. Dzhumadil'daev's two-sided Alia rings -/

/-- A nonassociative ring `A` is *two-sided Alia* (in the sense of Dzhumadil'daev) if it satisfies
both the right Alia identity `⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0` and the left Alia identity
`x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0` for the commutator `⁅x, y⁆ = x * y - y * x`. -/
class IsTwoSidedAlia (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- Cyclic right Alia identity: `⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0`. -/
  lie_mul_cyclic : ∀ x y z : A, ⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0
  /-- Cyclic left Alia identity: `x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0`. -/
  mul_lie_cyclic : ∀ x y z : A, x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0

section AliaLaws

variable {A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]

@[grind =]
theorem isTwoSidedAlia_iff :
    IsTwoSidedAlia A ↔
      (∀ x y z : A, ⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0) ∧
        (∀ x y z : A, x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0) :=
  ⟨fun h ↦ ⟨h.lie_mul_cyclic, h.mul_lie_cyclic⟩,
    fun ⟨hr, hl⟩ ↦ { lie_mul_cyclic := hr, mul_lie_cyclic := hl }⟩

/-- In any nonassociative ring, the cyclic commutator Jacobian decomposes as the difference between
the right Alia cyclic sum and the left Alia cyclic sum. -/
theorem lie_jacobi_eq_alia_sub (x y z : A) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ =
      (⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y) -
        (x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆) := by
  simp only [Ring.lie_def]
  abel

/-- Every two-sided Alia ring satisfies the Jacobi identity on its commutator bracket. -/
theorem IsTwoSidedAlia.lie_jacobi [IsTwoSidedAlia A] (x y z : A) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  rw [lie_jacobi_eq_alia_sub, IsTwoSidedAlia.lie_mul_cyclic, IsTwoSidedAlia.mul_lie_cyclic,
    sub_zero]

/-- Every two-sided Alia ring is Lie-admissible.
See note [reducible non-instances]. -/
abbrev IsTwoSidedAlia.lieAdmissibleRing [IsTwoSidedAlia A] : LieAdmissibleRing A where
  assoc_def x y z := by
    have hj := IsTwoSidedAlia.lie_jacobi x y z
    simp only [Ring.lie_def, sub_mul, mul_sub] at hj
    simp only [associator_apply]
    grind

/-- Two-sided Alia structure transfers across ring equivalences. -/
theorem RingEquiv.isTwoSidedAlia_iff (e : A ≃+* B) :
    IsTwoSidedAlia A ↔ IsTwoSidedAlia B := by
  have hlieA : ∀ u v : A, e ⁅u, v⁆ = ⁅e u, e v⁆ := fun u v ↦ by
    simp only [Ring.lie_def, map_sub, map_mul]
  have hlieB : ∀ u v : B, e.symm ⁅u, v⁆ = ⁅e.symm u, e.symm v⁆ := fun u v ↦ by
    simp only [Ring.lie_def, map_sub, map_mul]
  refine ⟨fun h ↦ ⟨fun x y z ↦ e.symm.injective ?_, fun x y z ↦ e.symm.injective ?_⟩,
    fun h ↦ ⟨fun x y z ↦ e.injective ?_, fun x y z ↦ e.injective ?_⟩⟩
  · rw [map_add, map_add, map_mul, map_mul, map_mul, hlieB, hlieB, hlieB,
      h.lie_mul_cyclic, map_zero]
  · rw [map_add, map_add, map_mul, map_mul, map_mul, hlieB, hlieB, hlieB,
      h.mul_lie_cyclic, map_zero]
  · rw [map_add, map_add, map_mul, map_mul, map_mul, hlieA, hlieA, hlieA,
      h.lie_mul_cyclic, map_zero]
  · rw [map_add, map_add, map_mul, map_mul, map_mul, hlieA, hlieA, hlieA,
      h.mul_lie_cyclic, map_zero]

namespace MulOpposite

/-- Opposite duality preserves the two-sided Alia property, exchanging the right and left Alia
identities up to sign. -/
@[expose]
instance instIsTwoSidedAlia [IsTwoSidedAlia A] : IsTwoSidedAlia Aᵐᵒᵖ where
  lie_mul_cyclic x y z := _root_.MulOpposite.unop_injective <| by
    have h := IsTwoSidedAlia.mul_lie_cyclic
      (_root_.MulOpposite.unop z) (_root_.MulOpposite.unop x) (_root_.MulOpposite.unop y)
    simp only [Ring.lie_def, _root_.MulOpposite.unop_add, _root_.MulOpposite.unop_mul,
      _root_.MulOpposite.unop_sub, _root_.MulOpposite.unop_zero, mul_sub] at h ⊢
    grind
  mul_lie_cyclic x y z := _root_.MulOpposite.unop_injective <| by
    have h := IsTwoSidedAlia.lie_mul_cyclic
      (_root_.MulOpposite.unop y) (_root_.MulOpposite.unop z) (_root_.MulOpposite.unop x)
    simp only [Ring.lie_def, _root_.MulOpposite.unop_add, _root_.MulOpposite.unop_mul,
      _root_.MulOpposite.unop_sub, _root_.MulOpposite.unop_zero, sub_mul] at h ⊢
    grind

end MulOpposite

namespace Prod

/-- Direct products of two-sided Alia rings are two-sided Alia. -/
@[expose]
instance instIsTwoSidedAlia [IsTwoSidedAlia A] [IsTwoSidedAlia B] :
    IsTwoSidedAlia (A × B) where
  lie_mul_cyclic x y z := _root_.Prod.ext
    (IsTwoSidedAlia.lie_mul_cyclic x.1 y.1 z.1)
    (IsTwoSidedAlia.lie_mul_cyclic x.2 y.2 z.2)
  mul_lie_cyclic x y z := _root_.Prod.ext
    (IsTwoSidedAlia.mul_lie_cyclic x.1 y.1 z.1)
    (IsTwoSidedAlia.mul_lie_cyclic x.2 y.2 z.2)

end Prod

/-- Every non-unital subring of a two-sided Alia ring is two-sided Alia. -/
@[expose]
instance NonUnitalSubring.instIsTwoSidedAlia [IsTwoSidedAlia A] (S : NonUnitalSubring A) :
    IsTwoSidedAlia S where
  lie_mul_cyclic x y z := Subtype.ext <|
    IsTwoSidedAlia.lie_mul_cyclic (x : A) (y : A) (z : A)
  mul_lie_cyclic x y z := Subtype.ext <|
    IsTwoSidedAlia.mul_lie_cyclic (x : A) (y : A) (z : A)

/-- Every non-unital subalgebra of a two-sided Alia `R`-algebra is two-sided Alia. -/
@[expose]
instance NonUnitalSubalgebra.instIsTwoSidedAlia {R : Type*} [CommRing R] [Module R A]
    [IsTwoSidedAlia A] (S : NonUnitalSubalgebra R A) : IsTwoSidedAlia S where
  lie_mul_cyclic x y z := Subtype.ext <|
    IsTwoSidedAlia.lie_mul_cyclic (x : A) (y : A) (z : A)
  mul_lie_cyclic x y z := Subtype.ext <|
    IsTwoSidedAlia.mul_lie_cyclic (x : A) (y : A) (z : A)

end AliaLaws

namespace IsRightCommutative

/-- Every right-commutative nonassociative ring satisfies the right Alia identity
`⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0`. -/
theorem lie_mul_cyclic {A : Type*} [NonUnitalNonAssocRing A] [IsRightCommutative A]
    (x y z : A) : ⁅x, y⁆ * z + ⁅y, z⁆ * x + ⁅z, x⁆ * y = 0 := by
  have h1 := IsRightCommutative.mul_right_comm x y z
  have h2 := IsRightCommutative.mul_right_comm y z x
  have h3 := IsRightCommutative.mul_right_comm z x y
  simp only [Ring.lie_def, sub_mul]
  grind

/-- Every right-commutative Lie-admissible ring is two-sided Alia. -/
@[expose]
instance (priority := 100) instIsTwoSidedAlia {A : Type*} [LieAdmissibleRing A]
    [IsRightCommutative A] : IsTwoSidedAlia A where
  lie_mul_cyclic := lie_mul_cyclic
  mul_lie_cyclic x y z := by
    have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have hj := lie_jacobi z x y
      rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
      grind
    have hsub := lie_jacobi_eq_alia_sub x y z
    rw [hjac, lie_mul_cyclic x y z, zero_sub, eq_neg_iff_add_eq_zero, zero_add] at hsub
    exact hsub

end IsRightCommutative

namespace IsLeftCommutative

/-- Every left-commutative nonassociative ring satisfies the left Alia identity
`x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0`. -/
theorem mul_lie_cyclic {A : Type*} [NonUnitalNonAssocRing A] [IsLeftCommutative A]
    (x y z : A) : x * ⁅y, z⁆ + y * ⁅z, x⁆ + z * ⁅x, y⁆ = 0 := by
  have h1 := IsLeftCommutative.mul_left_comm x y z
  have h2 := IsLeftCommutative.mul_left_comm y z x
  have h3 := IsLeftCommutative.mul_left_comm z x y
  simp only [Ring.lie_def, mul_sub]
  grind

/-- Every left-commutative Lie-admissible ring is two-sided Alia. -/
@[expose]
instance (priority := 100) instIsTwoSidedAlia {A : Type*} [LieAdmissibleRing A]
    [IsLeftCommutative A] : IsTwoSidedAlia A where
  lie_mul_cyclic x y z := by
    have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have hj := lie_jacobi z x y
      rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
      grind
    have hsub := lie_jacobi_eq_alia_sub x y z
    rw [hjac, mul_lie_cyclic x y z, sub_zero] at hsub
    exact hsub.symm
  mul_lie_cyclic := mul_lie_cyclic

end IsLeftCommutative

namespace LeftNovikovRing
/-- Every left Novikov ring is two-sided Alia. -/
@[expose]
instance instIsTwoSidedAlia {A : Type*} [LeftNovikovRing A] : IsTwoSidedAlia A :=
  IsRightCommutative.instIsTwoSidedAlia
end LeftNovikovRing

namespace RightNovikovRing
/-- Every right Novikov ring is two-sided Alia. -/
@[expose]
instance instIsTwoSidedAlia {A : Type*} [RightNovikovRing A] : IsTwoSidedAlia A :=
  IsLeftCommutative.instIsTwoSidedAlia
end RightNovikovRing

/-! ### 3. Bicommutative (LR) rings and algebras -/

/-- A *bicommutative ring* (also called an *LR-ring*) is a not necessarily unital or associative
ring satisfying both left-commutativity `x * (y * z) = y * (x * z)` and right-commutativity
`(x * y) * z = (x * z) * y`. -/
class BicommutativeRing (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- Left-commutativity of multiplication `x * (y * z) = y * (x * z)`. -/
  mul_left_comm' (x y z : A) : x * (y * z) = y * (x * z)
  /-- Right-commutativity of multiplication `(x * y) * z = (x * z) * y`. -/
  mul_right_comm' (x y z : A) : (x * y) * z = (x * z) * y

/-- A *bicommutative `R`-algebra* over a commutative ring `R` is a bicommutative ring equipped with
an `R`-bilinear scalar action. -/
class BicommutativeAlgebra (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [BicommutativeRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop

namespace BicommutativeRing

section Basic

variable {A : Type*} [NonUnitalNonAssocRing A] [BicommutativeRing A]

/-- Left multiplication operators commute in a bicommutative ring: `x * (y * z) = y * (x * z)`. -/
theorem mul_left_comm (x y z : A) : x * (y * z) = y * (x * z) :=
  BicommutativeRing.mul_left_comm' x y z

/-- Right multiplication operators commute in a bicommutative ring: `(x * y) * z = (x * z) * y`. -/
theorem mul_right_comm (x y z : A) : (x * y) * z = (x * z) * y :=
  BicommutativeRing.mul_right_comm' x y z

/-- Every bicommutative ring is left-commutative. -/
@[expose]
instance instIsLeftCommutative : IsLeftCommutative A where
  mul_left_comm := mul_left_comm

/-- Every bicommutative ring is right-commutative. -/
@[expose]
instance instIsRightCommutative : IsRightCommutative A where
  mul_right_comm := mul_right_comm

/-- Every bicommutative ring is Lie-admissible. -/
scoped instance instLieAdmissibleRing : LieAdmissibleRing A where
  assoc_def x y z := by
    have hl1 := mul_left_comm x y z
    have hl2 := mul_left_comm z x y
    have hl3 := mul_left_comm y z x
    have hr1 := mul_right_comm x y z
    have hr2 := mul_right_comm z x y
    have hr3 := mul_right_comm y z x
    simp only [associator_apply]
    grind

/-- Every bicommutative ring is two-sided Alia. -/
@[expose]
instance instIsTwoSidedAlia : IsTwoSidedAlia A where
  lie_mul_cyclic := IsRightCommutative.lie_mul_cyclic
  mul_lie_cyclic := IsLeftCommutative.mul_lie_cyclic

/-- Every bicommutative ring is canonically a bicommutative `ℤ`-algebra. -/
instance instBicommutativeAlgebraInt [IsScalarTower ℤ A A] : BicommutativeAlgebra ℤ A where

/-- Opposite self-duality: `Aᵐᵒᵖ` of a bicommutative ring `A` is a bicommutative ring. -/
instance instMulOpposite : BicommutativeRing Aᵐᵒᵖ where
  mul_left_comm' x y z := _root_.MulOpposite.unop_injective <|
    mul_right_comm (_root_.MulOpposite.unop z) (_root_.MulOpposite.unop y)
      (_root_.MulOpposite.unop x)
  mul_right_comm' x y z := _root_.MulOpposite.unop_injective <|
    mul_left_comm (_root_.MulOpposite.unop z) (_root_.MulOpposite.unop y)
      (_root_.MulOpposite.unop x)

/-- Restriction of a bicommutative ring structure to a `NonUnitalSubring`. -/
instance instNonUnitalSubring (S : NonUnitalSubring A) : BicommutativeRing S where
  mul_left_comm' x y z := Subtype.ext <| mul_left_comm (x : A) (y : A) (z : A)
  mul_right_comm' x y z := Subtype.ext <| mul_right_comm (x : A) (y : A) (z : A)

end Basic

/-- Assemble a `BicommutativeRing` from a `NonUnitalNonAssocRing` satisfying `IsLeftCommutative`
and `IsRightCommutative`. -/
theorem ofLeftRightComm (A : Type*) [NonUnitalNonAssocRing A] [IsLeftCommutative A]
    [IsRightCommutative A] : BicommutativeRing A where
  mul_left_comm' := IsLeftCommutative.mul_left_comm
  mul_right_comm' := IsRightCommutative.mul_right_comm

section Prod
variable {A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [BicommutativeRing A] [BicommutativeRing B]

/-- Direct product of two bicommutative rings is a bicommutative ring. -/
instance instProd : BicommutativeRing (A × B) where
  mul_left_comm' x y z := _root_.Prod.ext (mul_left_comm x.1 y.1 z.1) (mul_left_comm x.2 y.2 z.2)
  mul_right_comm' x y z := _root_.Prod.ext (mul_right_comm x.1 y.1 z.1) (mul_right_comm x.2 y.2 z.2)
end Prod

section Subalgebra
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [BicommutativeRing A] [Module R A]

/-- Restriction of a bicommutative ring structure to a `NonUnitalSubalgebra`. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : BicommutativeRing S where
  mul_left_comm' x y z := Subtype.ext <| mul_left_comm (x : A) (y : A) (z : A)
  mul_right_comm' x y z := Subtype.ext <| mul_right_comm (x : A) (y : A) (z : A)
end Subalgebra

end BicommutativeRing

namespace BicommutativeAlgebra

section Basic
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [BicommutativeRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [BicommutativeAlgebra R A]

section LieAdmissible
attribute [local instance] BicommutativeRing.instLieAdmissibleRing

/-- Every bicommutative `R`-algebra is a Lie-admissible `R`-algebra. -/
scoped instance instLieAdmissibleAlgebra : LieAdmissibleAlgebra R A where
end LieAdmissible

/-- Opposite self-duality: `Aᵐᵒᵖ` of a bicommutative `R`-algebra is a bicommutative `R`-algebra. -/
instance instMulOpposite : BicommutativeAlgebra R Aᵐᵒᵖ where

/-- Restriction of a bicommutative `R`-algebra structure to a `NonUnitalSubalgebra`. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : BicommutativeAlgebra R S where
end Basic

section Prod
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [BicommutativeRing A] [BicommutativeRing B]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [BicommutativeAlgebra R A] [BicommutativeAlgebra R B]

/-- Direct product of two bicommutative `R`-algebras is a bicommutative `R`-algebra. -/
instance instProd : BicommutativeAlgebra R (A × B) where
end Prod

end BicommutativeAlgebra

namespace NonUnitalCommRing
/-- Every non-unital commutative associative ring is a bicommutative ring.
See note [reducible non-instances]. -/
abbrev instBicommutativeRing {A : Type*} [NonUnitalCommRing A] : BicommutativeRing A where
  mul_left_comm' := mul_left_comm
  mul_right_comm' := mul_right_comm
end NonUnitalCommRing

namespace CommRing
/-- Every commutative associative ring is a bicommutative ring.
See note [reducible non-instances]. -/
abbrev instBicommutativeRing {A : Type*} [CommRing A] : BicommutativeRing A :=
  NonUnitalCommRing.instBicommutativeRing
end CommRing

namespace Algebra
section Bicommutative
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
attribute [local instance] CommRing.instBicommutativeRing

/-- Every commutative associative `R`-algebra is a bicommutative `R`-algebra.
See note [reducible non-instances]. -/
abbrev instBicommutativeAlgebra : BicommutativeAlgebra R A where
end Bicommutative
end Algebra

/-! ### 4. Dzhumadil'daev–Tulenbaev–Ismailov identities and derived commutativity/associativity -/

section BicommutativeMagmaIdentities

variable {A : Type*} [Mul A] [IsLeftCommutative A] [IsRightCommutative A]

/-- In any bicommutative magma, right factors in a product of two products swap:
`(a * b) * (c * d) = (a * d) * (c * b)`. -/
theorem bicommutative_mul_mul_swap_right (a b c d : A) :
    (a * b) * (c * d) = (a * d) * (c * b) := by
  calc
    (a * b) * (c * d) = c * ((a * b) * d) := IsLeftCommutative.mul_left_comm (a * b) c d
    _ = c * ((a * d) * b) := by rw [IsRightCommutative.mul_right_comm a b d]
    _ = (a * d) * (c * b) := IsLeftCommutative.mul_left_comm c (a * d) b

/-- In any bicommutative magma, left factors in a product of two products swap:
`(a * b) * (c * d) = (c * b) * (a * d)`. -/
theorem bicommutative_mul_mul_swap_left (a b c d : A) :
    (a * b) * (c * d) = (c * b) * (a * d) := by
  calc
    (a * b) * (c * d) = (a * (c * d)) * b := IsRightCommutative.mul_right_comm a b (c * d)
    _ = (c * (a * d)) * b := by rw [IsLeftCommutative.mul_left_comm a c d]
    _ = (c * b) * (a * d) := IsRightCommutative.mul_right_comm c (a * d) b

/-- **Dzhumadil'daev–Tulenbaev derived commutativity**: any two products in a bicommutative magma
commute, `(a * b) * (c * d) = (c * d) * (a * b)`. -/
theorem bicommutative_mul_mul_comm (a b c d : A) :
    (a * b) * (c * d) = (c * d) * (a * b) := by
  rw [bicommutative_mul_mul_swap_right a b c d, bicommutative_mul_mul_swap_left a d c b]

/-- **Dzhumadil'daev–Tulenbaev left derived associativity**: in any bicommutative magma,
`((a * b) * (c * d)) * e = (a * b) * ((c * d) * e)`. -/
theorem bicommutative_mul_mul_assoc_left (a b c d e : A) :
    ((a * b) * (c * d)) * e = (a * b) * ((c * d) * e) := by
  calc
    ((a * b) * (c * d)) * e = (c * ((a * b) * d)) * e := by
      rw [IsLeftCommutative.mul_left_comm (a * b) c d]
    _ = (c * e) * ((a * b) * d) := IsRightCommutative.mul_right_comm c ((a * b) * d) e
    _ = (a * b) * ((c * e) * d) := IsLeftCommutative.mul_left_comm (c * e) (a * b) d
    _ = (a * b) * ((c * d) * e) := by rw [IsRightCommutative.mul_right_comm c e d]

/-- **Dzhumadil'daev–Tulenbaev right derived associativity**: in any bicommutative magma,
`a * ((b * c) * (d * e)) = (a * (b * c)) * (d * e)`. -/
theorem bicommutative_mul_mul_assoc_right (a b c d e : A) :
    a * ((b * c) * (d * e)) = (a * (b * c)) * (d * e) := by
  calc
    a * ((b * c) * (d * e)) = a * ((b * (d * e)) * c) := by
      rw [IsRightCommutative.mul_right_comm b c (d * e)]
    _ = (b * (d * e)) * (a * c) := IsLeftCommutative.mul_left_comm a (b * (d * e)) c
    _ = (b * (a * c)) * (d * e) := IsRightCommutative.mul_right_comm b (d * e) (a * c)
    _ = (a * (b * c)) * (d * e) := by rw [IsLeftCommutative.mul_left_comm b a c]

end BicommutativeMagmaIdentities

namespace BicommutativeRing

section Identities

variable {A : Type*} [NonUnitalNonAssocRing A] [BicommutativeRing A]

/-- In a bicommutative ring, `(a * b) * (c * d) = (a * d) * (c * b)`. -/
theorem mul_mul_swap_right (a b c d : A) : (a * b) * (c * d) = (a * d) * (c * b) :=
  bicommutative_mul_mul_swap_right a b c d

/-- In a bicommutative ring, `(a * b) * (c * d) = (c * b) * (a * d)`. -/
theorem mul_mul_swap_left (a b c d : A) : (a * b) * (c * d) = (c * b) * (a * d) :=
  bicommutative_mul_mul_swap_left a b c d

/-- In a bicommutative ring, `(a * b) * (c * d) = (c * d) * (a * b)`. -/
theorem mul_mul_comm (a b c d : A) : (a * b) * (c * d) = (c * d) * (a * b) :=
  bicommutative_mul_mul_comm a b c d

/-- In a bicommutative ring, `associator (a * b) (c * d) e = 0` for all `a, b, c, d, e : A`. -/
@[simp, grind =]
theorem associator_mul_mul_left (a b c d e : A) : associator (a * b) (c * d) e = 0 := by
  rw [associator_apply, bicommutative_mul_mul_assoc_left, sub_self]

/-- In a bicommutative ring, `associator a (b * c) (d * e) = 0` for all `a, b, c, d, e : A`. -/
@[simp, grind =]
theorem associator_mul_mul_right (a b c d e : A) : associator a (b * c) (d * e) = 0 := by
  rw [associator_apply, bicommutative_mul_mul_assoc_right, sub_self]

/-- In a bicommutative ring, the commutator of any two products vanishes: `⁅a * b, c * d⁆ = 0`. -/
@[simp, grind =]
theorem lie_mul_mul (a b c d : A) : ⁅a * b, c * d⁆ = 0 := by
  rw [Ring.lie_def, mul_mul_comm, sub_self]

/-- **Dzhumadil'daev–Tulenbaev–Ismailov metabelian identity**: every bicommutative ring is
metabelian under its commutator Lie bracket (`⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0`). -/
@[grind =]
theorem lie_lie_lie (a b c d : A) : ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0 := by
  have h1 : ⁅a, b⁆ = a * b - b * a := rfl
  have h2 : ⁅c, d⁆ = c * d - d * c := rfl
  rw [h1, h2, sub_lie, lie_sub, lie_sub, lie_mul_mul, lie_mul_mul, lie_mul_mul, lie_mul_mul,
    sub_zero, sub_zero]

end Identities

section DerivedSubring

variable (A : Type*) [NonUnitalNonAssocRing A]

/-- The *derived non-unital subring* `A²` of a bicommutative ring `A`, generated by all pairwise
products `x * y` (`x, y : A`). -/
def derivedSubring : NonUnitalSubring A :=
  NonUnitalSubring.closure {z : A | ∃ x y : A, x * y = z}

theorem derivedSubring_def :
    derivedSubring A = NonUnitalSubring.closure {z : A | ∃ x y : A, x * y = z} := by
  unfold derivedSubring
  rfl

variable {A}

/-- Every product `x * y` belongs to `BicommutativeRing.derivedSubring A`. -/
theorem mul_mem_derivedSubring (x y : A) : x * y ∈ derivedSubring A :=
  NonUnitalSubring.subset_closure ⟨x, y, rfl⟩

/-- Every commutator `⁅x, y⁆` belongs to `BicommutativeRing.derivedSubring A`. -/
theorem lie_mem_derivedSubring (x y : A) : ⁅x, y⁆ ∈ derivedSubring A :=
  (derivedSubring A).sub_mem (mul_mem_derivedSubring x y) (mul_mem_derivedSubring y x)

variable [BicommutativeRing A]

/-- Any two elements of `BicommutativeRing.derivedSubring A` commute in `A`. -/
theorem mul_comm_of_mem_derivedSubring {u v : A} (hu : u ∈ derivedSubring A)
    (hv : v ∈ derivedSubring A) : u * v = v * u := by
  have hprod : ∀ (a b : A) {w : A}, w ∈ derivedSubring A → (a * b) * w = w * (a * b) := by
    intro a b w hw
    induction hw using NonUnitalSubring.closure_induction with
    | mem z hz => rcases hz with ⟨c, d, rfl⟩; exact mul_mul_comm a b c d
    | zero => simp
    | add x y _ _ ihx ihy => rw [mul_add, add_mul, ihx, ihy]
    | neg x _ ihx => rw [mul_neg, neg_mul, ihx]
    | mul x y _ _ _ _ => exact mul_mul_comm a b x y
  induction hu using NonUnitalSubring.closure_induction with
  | mem z hz => rcases hz with ⟨a, b, rfl⟩; exact hprod a b hv
  | zero => simp
  | add x y _ _ ihx ihy => rw [add_mul, mul_add, ihx, ihy]
  | neg x _ ihx => rw [neg_mul, mul_neg, ihx]
  | mul x y _ _ _ _ => exact hprod x y hv

/-- For any two elements `u, v ∈ derivedSubring A` and any `w : A`, `associator u v w = 0`. -/
theorem associator_eq_zero_of_mem_derivedSubring {u v : A} (hu : u ∈ derivedSubring A)
    (hv : v ∈ derivedSubring A) (w : A) : associator u v w = 0 := by
  have hprod : ∀ (a b : A) {z : A}, z ∈ derivedSubring A → associator (a * b) z w = 0 := by
    intro a b z hz
    induction hz using NonUnitalSubring.closure_induction with
    | mem q hq => rcases hq with ⟨c, d, rfl⟩; exact associator_mul_mul_left a b c d w
    | zero => simp [associator_apply]
    | add x y _ _ ihx ihy => simp only [associator_apply, mul_add, add_mul] at ihx ihy ⊢; grind
    | neg x _ ihx => simp only [associator_apply, mul_neg, neg_mul] at ihx ⊢; grind
    | mul x y _ _ _ _ => exact associator_mul_mul_left a b x y w
  induction hu using NonUnitalSubring.closure_induction with
  | mem q hq => rcases hq with ⟨a, b, rfl⟩; exact hprod a b hv
  | zero => simp [associator_apply]
  | add x y _ _ ihx ihy => simp only [associator_apply, add_mul] at ihx ihy ⊢; grind
  | neg x _ ihx => simp only [associator_apply, neg_mul] at ihx ⊢; grind
  | mul x y _ _ _ _ => exact hprod x y hv

/-- **Dzhumadil'daev–Tulenbaev theorem**: the derived subring `A²` of any bicommutative ring `A` is
both commutative and associative, forming a `NonUnitalCommRing`. -/
instance instNonUnitalCommRingDerivedSubring : NonUnitalCommRing (derivedSubring A) where
  __ := (inferInstance : NonUnitalNonAssocRing (derivedSubring A))
  mul_assoc u v w := Subtype.ext <| sub_eq_zero.mp <|
    associator_eq_zero_of_mem_derivedSubring u.2 v.2 (w : A)
  mul_comm u v := Subtype.ext <| mul_comm_of_mem_derivedSubring u.2 v.2

end DerivedSubring

end BicommutativeRing

/-! ### 5. Separation of bicommutative, Novikov, and pre-Lie algebras -/

/-- Two-dimensional bicommutative `R`-algebra `R × R` equipped with the asymmetric product
`(a₁, a₂) * (b₁, b₂) = (a₁ * b₂, 0)`, separating bicommutative (and right Novikov) algebras from
left pre-Lie and left Novikov algebras over every nontrivial commutative ring `R`. -/
@[ext]
structure NonNovikovBicommutative (R : Type*) where
  /-- First coordinate in `R`. -/
  fst : R
  /-- Second coordinate in `R`. -/
  snd : R

namespace NonNovikovBicommutative

section Ring

variable {S R : Type*}

/-- Zero element `⟨0, 0⟩` of `NonNovikovBicommutative R`. -/
instance instZero [Zero R] : Zero (NonNovikovBicommutative R) := ⟨⟨0, 0⟩⟩

/-- Default inhabited witness `0` on `NonNovikovBicommutative R`. -/
instance instInhabited [Zero R] : Inhabited (NonNovikovBicommutative R) := ⟨0⟩

/-- Coordinatewise addition on `NonNovikovBicommutative R`. -/
instance instAdd [Add R] : Add (NonNovikovBicommutative R) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

/-- Coordinatewise negation on `NonNovikovBicommutative R`. -/
instance instNeg [Neg R] : Neg (NonNovikovBicommutative R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

/-- Coordinatewise subtraction on `NonNovikovBicommutative R`. -/
instance instSub [Sub R] : Sub (NonNovikovBicommutative R) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

/-- Coordinatewise scalar multiplication on `NonNovikovBicommutative R`. -/
instance instSMul [SMul S R] : SMul S (NonNovikovBicommutative R) :=
  ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩

/-- Asymmetric bilinear multiplication `⟨a₁, a₂⟩ * ⟨b₁, b₂⟩ = ⟨a₁ * b₂, 0⟩`. -/
instance instMul [Zero R] [Mul R] : Mul (NonNovikovBicommutative R) :=
  ⟨fun x y ↦ ⟨x.fst * y.snd, 0⟩⟩

@[simp, grind =] theorem zero_fst [Zero R] : (0 : NonNovikovBicommutative R).fst = 0 := rfl

@[simp, grind =] theorem zero_snd [Zero R] : (0 : NonNovikovBicommutative R).snd = 0 := rfl

@[simp, grind =] theorem add_fst [Add R] (x y : NonNovikovBicommutative R) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd [Add R] (x y : NonNovikovBicommutative R) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst [Neg R] (x : NonNovikovBicommutative R) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd [Neg R] (x : NonNovikovBicommutative R) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem sub_fst [Sub R] (x y : NonNovikovBicommutative R) :
    (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem sub_snd [Sub R] (x y : NonNovikovBicommutative R) :
    (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem smul_fst [SMul S R] (s : S) (x : NonNovikovBicommutative R) :
    (s • x).fst = s • x.fst := rfl

@[simp, grind =] theorem smul_snd [SMul S R] (s : S) (x : NonNovikovBicommutative R) :
    (s • x).snd = s • x.snd := rfl

@[simp, grind =] theorem mul_fst [Zero R] [Mul R] (x y : NonNovikovBicommutative R) :
    (x * y).fst = x.fst * y.snd := rfl

@[simp, grind =] theorem mul_snd [Zero R] [Mul R] (x y : NonNovikovBicommutative R) :
    (x * y).snd = 0 := rfl

/-- `Nontrivial` transfers from `R` to `NonNovikovBicommutative R`. -/
@[expose]
instance instNontrivial [Nontrivial R] : Nontrivial (NonNovikovBicommutative R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  exact ⟨⟨a, a⟩, ⟨b, b⟩, fun h ↦ hab (congrArg fst h)⟩

/-- Coordinatewise `AddCommGroup` structure on `NonNovikovBicommutative R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (NonNovikovBicommutative R) :=
  Function.Injective.addCommGroup (fun x : NonNovikovBicommutative R ↦ (x.fst, x.snd))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Coordinatewise `Module` structure on `NonNovikovBicommutative R`. -/
instance instModule [Semiring S] [AddCommGroup R] [Module S R] :
    Module S (NonNovikovBicommutative R) :=
  Function.Injective.module S
    ⟨⟨fun x : NonNovikovBicommutative R ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp_all) fun _ _ ↦ rfl

/-- `NonNovikovBicommutative R` is a non-unital non-associative ring over any commutative ring
`R`. -/
instance instNonUnitalNonAssocRing [CommRing R] :
    NonUnitalNonAssocRing (NonNovikovBicommutative R) where
  __ := (inferInstance : AddCommGroup (NonNovikovBicommutative R))
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by ext <;> simp; ring
  right_distrib x y z := by ext <;> simp; ring

/-- Scalar tower compatibility for `NonNovikovBicommutative R`. -/
instance instIsScalarTower [CommRing R] :
    IsScalarTower R (NonNovikovBicommutative R) (NonNovikovBicommutative R) where
  smul_assoc r x y := by ext <;> simp; ring

/-- Right scalar compatibility for `NonNovikovBicommutative R`. -/
instance instSMulCommClass [CommRing R] :
    SMulCommClass R (NonNovikovBicommutative R) (NonNovikovBicommutative R) where
  smul_comm r x y := by ext <;> simp; ring

/-- `NonNovikovBicommutative R` is a bicommutative ring over any commutative ring `R`. -/
instance instBicommutativeRing [CommRing R] : BicommutativeRing (NonNovikovBicommutative R) where
  mul_left_comm' x y z := by ext <;> simp
  mul_right_comm' x y z := by ext <;> simp; ring

/-- `NonNovikovBicommutative R` is a bicommutative `R`-algebra. -/
instance instBicommutativeAlgebra [CommRing R] :
    BicommutativeAlgebra R (NonNovikovBicommutative R) where

/-- Explicit associator formula `associator x y z = ⟨x.fst * y.snd * z.snd, 0⟩` in
`NonNovikovBicommutative R`. -/
@[simp, grind =]
theorem associator_eq [CommRing R] (x y z : NonNovikovBicommutative R) :
    associator x y z = ⟨x.fst * y.snd * z.snd, 0⟩ := by
  ext <;> simp [associator_apply]

/-- `NonNovikovBicommutative R` is also a right Novikov ring. -/
instance instRightNovikovRing [CommRing R] : RightNovikovRing (NonNovikovBicommutative R) where
  __ := (inferInstance : NonUnitalNonAssocRing (NonNovikovBicommutative R))
  assoc_symm' x y z := by ext <;> simp; ring
  mul_left_comm' x y z := BicommutativeRing.mul_left_comm x y z

/-- `NonNovikovBicommutative R` is a right Novikov `R`-algebra. -/
instance instRightNovikovAlgebra [CommRing R] :
    RightNovikovAlgebra R (NonNovikovBicommutative R) where

end Ring

section Separation

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, `NonNovikovBicommutative R` is noncommutative. -/
theorem exists_mul_ne_comm : ∃ x y : NonNovikovBicommutative R, x * y ≠ y * x := by
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, fun h ↦ ?_⟩
  have hfst := congrArg fst h; simp at hfst

/-- Over any nontrivial commutative ring `R`, `NonNovikovBicommutative R` is nonassociative. -/
theorem exists_mul_assoc_ne : ∃ x y z : NonNovikovBicommutative R, (x * y) * z ≠ x * (y * z) := by
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, fun h ↦ ?_⟩
  have hfst := congrArg fst h; simp at hfst

/-- Over any nontrivial commutative ring `R`, `NonNovikovBicommutative R` fails left pre-Lie
symmetry (`∃ x y z, associator x y z ≠ associator y x z`). -/
theorem exists_associator_ne_swap_left :
    ∃ x y z : NonNovikovBicommutative R, associator x y z ≠ associator y x z := by
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, fun h ↦ ?_⟩
  have hfst := congrArg fst h; simp at hfst

/-- Over any nontrivial commutative ring `R`, no `LeftPreLieRing` structure on
`NonNovikovBicommutative R` can extend its `NonUnitalNonAssocRing` structure. -/
theorem not_exists_leftPreLieRing :
    ¬∃ inst : LeftPreLieRing (NonNovikovBicommutative R),
      inst.toNonUnitalNonAssocRing =
        (inferInstance : NonUnitalNonAssocRing (NonNovikovBicommutative R)) := by
  rintro ⟨inst, hinst⟩
  obtain ⟨x, y, z, hne⟩ := exists_associator_ne_swap_left (R := R)
  have hassoc : @associator (NonNovikovBicommutative R) inst.toNonUnitalNonAssocRing =
      @associator (NonNovikovBicommutative R) inferInstance := by rw [hinst]
  have hsym := @LeftPreLieRing.assoc_symm (NonNovikovBicommutative R) inst x y z
  rw [hassoc] at hsym; exact hne hsym

/-- Over any nontrivial commutative ring `R`, no `LeftNovikovRing` structure on
`NonNovikovBicommutative R` can extend its `NonUnitalNonAssocRing` structure. -/
theorem not_exists_leftNovikovRing :
    ¬∃ inst : LeftNovikovRing (NonNovikovBicommutative R),
      inst.toLeftPreLieRing.toNonUnitalNonAssocRing =
        (inferInstance : NonUnitalNonAssocRing (NonNovikovBicommutative R)) := by
  rintro ⟨inst, hinst⟩
  exact not_exists_leftPreLieRing ⟨inst.toLeftPreLieRing, hinst⟩

/-- Over any nontrivial commutative ring `R`, the opposite bicommutative (and left Novikov) algebra
`(NonNovikovBicommutative R)ᵐᵒᵖ` fails right pre-Lie symmetry. -/
theorem exists_associator_ne_swap_right_mulOpposite :
    ∃ x y z : (NonNovikovBicommutative R)ᵐᵒᵖ, associator x y z ≠ associator x z y := by
  obtain ⟨a, b, c, hne⟩ := exists_associator_ne_swap_left (R := R)
  refine ⟨MulOpposite.op c, MulOpposite.op b, MulOpposite.op a, fun h ↦ hne ?_⟩
  have hunop := congrArg MulOpposite.unop h
  simp only [associator_apply, MulOpposite.unop_sub, MulOpposite.unop_mul,
    MulOpposite.unop_op] at hunop ⊢
  grind

/-- Over any nontrivial commutative ring `R`, no `RightPreLieRing` structure on
`(NonNovikovBicommutative R)ᵐᵒᵖ` can extend its `NonUnitalNonAssocRing` structure. -/
theorem not_exists_rightPreLieRing_mulOpposite :
    ¬∃ inst : RightPreLieRing (NonNovikovBicommutative R)ᵐᵒᵖ,
      inst.toNonUnitalNonAssocRing =
        (inferInstance : NonUnitalNonAssocRing (NonNovikovBicommutative R)ᵐᵒᵖ) := by
  rintro ⟨inst, hinst⟩
  obtain ⟨x, y, z, hne⟩ := exists_associator_ne_swap_right_mulOpposite (R := R)
  have hassoc : @associator (NonNovikovBicommutative R)ᵐᵒᵖ inst.toNonUnitalNonAssocRing =
      @associator (NonNovikovBicommutative R)ᵐᵒᵖ inferInstance := by rw [hinst]
  have hsym := @RightPreLieRing.assoc_symm (NonNovikovBicommutative R)ᵐᵒᵖ inst x y z
  rw [hassoc] at hsym; exact hne hsym

/-- Over any nontrivial commutative ring `R`, the bicommutative `R`-algebra
`NonNovikovBicommutative R × (NonNovikovBicommutative R)ᵐᵒᵖ` admits no `LeftPreLieRing` structure
extending its `NonUnitalNonAssocRing` structure. -/
theorem not_exists_leftPreLieRing_prod :
    ¬∃ inst : LeftPreLieRing (NonNovikovBicommutative R × (NonNovikovBicommutative R)ᵐᵒᵖ),
      inst.toNonUnitalNonAssocRing =
        (inferInstance :
          NonUnitalNonAssocRing (NonNovikovBicommutative R × (NonNovikovBicommutative R)ᵐᵒᵖ)) := by
  rintro ⟨inst, hinst⟩
  obtain ⟨x, y, z, hne⟩ := exists_associator_ne_swap_left (R := R)
  have hassoc : @associator _ inst.toNonUnitalNonAssocRing = @associator _ inferInstance := by
    rw [hinst]
  have hsym := @LeftPreLieRing.assoc_symm _ inst (x, 0) (y, 0) (z, 0)
  rw [hassoc] at hsym; exact hne (congrArg Prod.fst hsym)

/-- Over any nontrivial commutative ring `R`, the bicommutative `R`-algebra
`NonNovikovBicommutative R × (NonNovikovBicommutative R)ᵐᵒᵖ` admits no `RightPreLieRing` structure
extending its `NonUnitalNonAssocRing` structure. -/
theorem not_exists_rightPreLieRing_prod :
    ¬∃ inst : RightPreLieRing (NonNovikovBicommutative R × (NonNovikovBicommutative R)ᵐᵒᵖ),
      inst.toNonUnitalNonAssocRing =
        (inferInstance :
          NonUnitalNonAssocRing (NonNovikovBicommutative R × (NonNovikovBicommutative R)ᵐᵒᵖ)) := by
  rintro ⟨inst, hinst⟩
  obtain ⟨x, y, z, hne⟩ := exists_associator_ne_swap_right_mulOpposite (R := R)
  have hassoc : @associator _ inst.toNonUnitalNonAssocRing = @associator _ inferInstance := by
    rw [hinst]
  have hsym := @RightPreLieRing.assoc_symm _ inst (0, x) (0, y) (0, z)
  rw [hassoc] at hsym; exact hne (congrArg Prod.snd hsym)

end Separation

end NonNovikovBicommutative

end PaperLib

end
