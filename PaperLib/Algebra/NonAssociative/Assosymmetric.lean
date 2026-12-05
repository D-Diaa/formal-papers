module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

/-!
# Assosymmetric Rings, Kleinfeld's Cocycle, and Commutator-Associator Rigidity

This module develops Kleinfeld's theory of assosymmetric rings and `R`-algebras over arbitrary
commutative rings without unitality assumptions, together with concrete nilpotent, idempotent, and
characteristic-`2` witnesses:

1. **Assosymmetric rings and algebras** (`PaperLib.AssosymmetricRing`,
   `PaperLib.AssosymmetricAlgebra`): non-unital nonassociative rings that are simultaneously left
   and right pre-Lie (`associator x y z = associator y x z` and
   `associator x y z = associator x z y`), diamond-free inheritance of `LieAdmissibleRing`,
   `LieRing`, `LieAdmissibleAlgebra`, and `LieAlgebra`, canonical `ℤ`-algebra structure,
   self-duality under `MulOpposite`, direct products on `A × B`, inheritance by `NonUnitalSubring`
   and `NonUnitalSubalgebra`, and reducible bridges from `NonUnitalRing`, `Ring`, and `Algebra`.
2. **Total $S_3$-symmetry and characteristic-free commutator identities**: Teichmüller's
   four-variable associator identity `PaperLib.associator_mul_left_sub`, invariance of
   `associator x y z` under all six permutations of `(x, y, z)`, the commutator decomposition
   `associator x y z = -⁅x, y⁆ * z + x * ⁅y, z⁆ + ⁅x * z, y⁆`, and the cyclic commutator sum
   `3 • associator x y z = ⁅x * y, z⁆ + ⁅y * z, x⁆ + ⁅z * x, y⁆`.
3. **Kleinfeld's cocycle and commutator-associator theorem**
   (`PaperLib.AssosymmetricRing.kleinfeldCocycle`): dihedral symmetry and `2`-torsion
   `2 • kleinfeldCocycle w x y z = 0` of Kleinfeld's four-variable cocycle, the universal
   characteristic-free commutator-associator identity
   `associator ⁅w, x⁆ y z = ⁅x, associator w y z⁆ - ⁅w, associator x y z⁆`, universal `4`-torsion
   `4 • associator ⁅w, x⁆ y z = 0`, Kleinfeld's vanishing theorem `associator ⁅w, x⁆ y z = 0` (and
   its middle and right counterparts) over `[Invertible (2 : R)]` and over fields of characteristic
   `≠ 2`, and the characteristic-`2` and characteristic-`3` specializations.
4. **Concrete witnesses and sharpness of `[Invertible (2 : R)]`**: the `3`-dimensional `4`-nilpotent
   assosymmetric `R`-algebra `PaperLib.CubicAssosymmetric R` (`(0, a₁ * b₁, a₂ * b₁)`), the
   `2`-dimensional assosymmetric `R`-algebra `PaperLib.IdempotentAssosymmetric R`
   (`(a₁ * b₁, a₁ * b₁ + a₁ * b₂)`) violating right-commutativity `(x * y) * z = (x * z) * y` over
   every nontrivial commutative ring `R`, and the `6`-dimensional characteristic-`2` assosymmetric
   algebra `PaperLib.CharTwoAssosymmetric` over `ZMod 2` satisfying
   `∃ w x y z, associator ⁅w, x⁆ y z ≠ 0`, proving sharpness of `[Invertible (2 : R)]`.

## Main declarations

- `PaperLib.AssosymmetricRing`, `PaperLib.AssosymmetricAlgebra`,
  `PaperLib.AssosymmetricRing.instLeftPreLieRing`,
  `PaperLib.AssosymmetricRing.instRightPreLieRing`,
  `PaperLib.AssosymmetricAlgebra.instLeftPreLieAlgebra`,
  `PaperLib.AssosymmetricAlgebra.instRightPreLieAlgebra`,
  `PaperLib.AssosymmetricRing.instAssosymmetricAlgebraInt`,
  `PaperLib.AssosymmetricRing.instMulOpposite`, `PaperLib.AssosymmetricAlgebra.instMulOpposite`,
  `PaperLib.AssosymmetricRing.instProd`, `PaperLib.AssosymmetricAlgebra.instProd`,
  `PaperLib.AssosymmetricRing.instNonUnitalSubring`,
  `PaperLib.AssosymmetricRing.instNonUnitalSubalgebra`,
  `PaperLib.AssosymmetricAlgebra.instNonUnitalSubalgebra`,
  `PaperLib.NonUnitalRing.instAssosymmetricRing`, `PaperLib.Ring.instAssosymmetricRing`,
  `PaperLib.Algebra.instAssosymmetricAlgebra`.
- `PaperLib.associator_mul_left_sub`, `PaperLib.AssosymmetricRing.associator_swap_left`,
  `PaperLib.AssosymmetricRing.associator_swap_right`,
  `PaperLib.AssosymmetricRing.associator_cycle_left`,
  `PaperLib.AssosymmetricRing.associator_cycle_right`,
  `PaperLib.AssosymmetricRing.associator_swap_outer`,
  `PaperLib.AssosymmetricRing.associator_eq_neg_lie_mul_add`,
  `PaperLib.AssosymmetricRing.three_nsmul_associator_eq_lie_cyclic_sum`.
- `PaperLib.AssosymmetricRing.kleinfeldCocycle`,
  `PaperLib.AssosymmetricRing.kleinfeldCocycle_eq_sub_add_sub`,
  `PaperLib.AssosymmetricRing.kleinfeldCocycle_swap_right`,
  `PaperLib.AssosymmetricRing.kleinfeldCocycle_add_rotate`,
  `PaperLib.AssosymmetricRing.kleinfeldCocycle_eq_neg_rotate`,
  `PaperLib.AssosymmetricRing.kleinfeldCocycle_swap_pairs`,
  `PaperLib.AssosymmetricRing.kleinfeldCocycle_swap_left`,
  `PaperLib.AssosymmetricRing.kleinfeldCocycle_eq_neg_cycle_right`,
  `PaperLib.AssosymmetricRing.two_nsmul_kleinfeldCocycle_eq_zero`,
  `PaperLib.AssosymmetricRing.associator_lie_left_eq_sub`,
  `PaperLib.AssosymmetricRing.two_nsmul_associator_lie_left_add`,
  `PaperLib.AssosymmetricRing.four_nsmul_associator_lie_left_eq_zero`.
- `PaperLib.AssosymmetricAlgebra.associator_lie_left_eq_zero`,
  `PaperLib.AssosymmetricAlgebra.associator_lie_middle_eq_zero`,
  `PaperLib.AssosymmetricAlgebra.associator_lie_right_eq_zero`,
  `PaperLib.AssosymmetricAlgebra.associator_lie_left_eq_zero_of_ringChar_ne_two`,
  `PaperLib.AssosymmetricAlgebra.associator_lie_middle_eq_zero_of_ringChar_ne_two`,
  `PaperLib.AssosymmetricAlgebra.associator_lie_right_eq_zero_of_ringChar_ne_two`,
  `PaperLib.AssosymmetricAlgebra.associator_lie_left_char_two`,
  `PaperLib.AssosymmetricAlgebra.lie_mul_left_char_three`.
- `PaperLib.CubicAssosymmetric`, `PaperLib.CubicAssosymmetric.associator_eq`,
  `PaperLib.CubicAssosymmetric.exists_associator_ne_zero`,
  `PaperLib.CubicAssosymmetric.exists_mul_ne_comm`, `PaperLib.IdempotentAssosymmetric`,
  `PaperLib.IdempotentAssosymmetric.exists_mul_right_comm_ne`, `PaperLib.CharTwoAssosymmetric`,
  `PaperLib.CharTwoAssosymmetric.associator_eq`,
  `PaperLib.CharTwoAssosymmetric.exists_associator_lie_left_ne_zero`.
-/

public section

namespace PaperLib

/-! ### 1. Assosymmetric rings, algebras, canonical instances, and associative bridges -/

/-- An *assosymmetric ring* is a non-unital nonassociative ring whose associator is symmetric in
both the first two and the last two variables (`associator x y z = associator y x z` and
`associator x y z = associator x z y`), equivalently both a left and a right pre-Lie ring. -/
class AssosymmetricRing (A : Type*) [NonUnitalNonAssocRing A] : Prop where
  /-- Left symmetry of the associator `associator x y z = associator y x z` in an assosymmetric
  ring. -/
  assoc_symm_left' (x y z : A) : associator x y z = associator y x z
  /-- Right symmetry of the associator `associator x y z = associator x z y` in an assosymmetric
  ring. -/
  assoc_symm_right' (x y z : A) : associator x y z = associator x z y

/-- An *assosymmetric `R`-algebra* over a commutative ring `R` is an assosymmetric ring equipped
with a compatible `R`-bilinear scalar action. -/
class AssosymmetricAlgebra (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [AssosymmetricRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop

namespace AssosymmetricRing

section Basic
variable {A : Type*} [NonUnitalNonAssocRing A] [AssosymmetricRing A]

/-- Every assosymmetric ring is a left pre-Lie ring sharing the same underlying
`NonUnitalNonAssocRing` (and hence the same `LieAdmissibleRing` and `LieRing` structures). -/
scoped instance instLeftPreLieRing : LeftPreLieRing A where
  assoc_symm' := AssosymmetricRing.assoc_symm_left'

/-- Every assosymmetric ring is a right pre-Lie ring sharing the same underlying
`NonUnitalNonAssocRing` (and hence the same `LieAdmissibleRing` and `LieRing` structures). -/
scoped instance instRightPreLieRing : RightPreLieRing A where
  assoc_symm' := AssosymmetricRing.assoc_symm_right'

/-- Every assosymmetric ring is canonically an assosymmetric `ℤ`-algebra. -/
instance instAssosymmetricAlgebraInt [IsScalarTower ℤ A A] : AssosymmetricAlgebra ℤ A where

/-- Self-duality of assosymmetric rings: the opposite `Aᵐᵒᵖ` of an assosymmetric ring `A` is again
an assosymmetric ring. -/
instance instMulOpposite : AssosymmetricRing Aᵐᵒᵖ where
  assoc_symm_left' x y z := by
    simp [associator_op, AssosymmetricRing.assoc_symm_right']
  assoc_symm_right' x y z := by
    simp [associator_op, AssosymmetricRing.assoc_symm_left']

/-- Restriction of an assosymmetric ring structure to a `NonUnitalSubring`. -/
instance instNonUnitalSubring (S : NonUnitalSubring A) : AssosymmetricRing S where
  assoc_symm_left' x y z :=
    Subtype.ext <| AssosymmetricRing.assoc_symm_left' (x : A) (y : A) (z : A)
  assoc_symm_right' x y z :=
    Subtype.ext <| AssosymmetricRing.assoc_symm_right' (x : A) (y : A) (z : A)

end Basic

section Prod
variable {A B : Type*} [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [AssosymmetricRing A] [AssosymmetricRing B]

/-- Direct product of two assosymmetric rings is an assosymmetric ring. -/
instance instProd : AssosymmetricRing (A × B) where
  assoc_symm_left' x y z := Prod.ext (AssosymmetricRing.assoc_symm_left' x.1 y.1 z.1)
    (AssosymmetricRing.assoc_symm_left' x.2 y.2 z.2)
  assoc_symm_right' x y z := Prod.ext (AssosymmetricRing.assoc_symm_right' x.1 y.1 z.1)
    (AssosymmetricRing.assoc_symm_right' x.2 y.2 z.2)

end Prod

section Subalgebra
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [AssosymmetricRing A] [Module R A]

/-- Restriction of an assosymmetric ring structure to a `NonUnitalSubalgebra`. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : AssosymmetricRing S where
  assoc_symm_left' x y z :=
    Subtype.ext <| AssosymmetricRing.assoc_symm_left' (x : A) (y : A) (z : A)
  assoc_symm_right' x y z :=
    Subtype.ext <| AssosymmetricRing.assoc_symm_right' (x : A) (y : A) (z : A)

end Subalgebra

end AssosymmetricRing

namespace AssosymmetricAlgebra

section Basic
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [AssosymmetricRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

section PreLie
attribute [local instance] AssosymmetricRing.instLeftPreLieRing
  AssosymmetricRing.instRightPreLieRing

/-- Every assosymmetric `R`-algebra is a left pre-Lie `R`-algebra (and hence a
`LieAdmissibleAlgebra R A` and `LieAlgebra R A`). -/
scoped instance instLeftPreLieAlgebra : LeftPreLieAlgebra R A where

/-- Every assosymmetric `R`-algebra is a right pre-Lie `R`-algebra sharing the same
`LieAdmissibleAlgebra R A` and `LieAlgebra R A` instances. -/
scoped instance instRightPreLieAlgebra : RightPreLieAlgebra R A where

end PreLie

/-- Self-duality of assosymmetric algebras: the opposite `Aᵐᵒᵖ` of an assosymmetric `R`-algebra is
again an assosymmetric `R`-algebra. -/
instance instMulOpposite : AssosymmetricAlgebra R Aᵐᵒᵖ where

/-- Restriction of an assosymmetric `R`-algebra structure to a `NonUnitalSubalgebra`. -/
instance instNonUnitalSubalgebra (S : NonUnitalSubalgebra R A) : AssosymmetricAlgebra R S where

end Basic

section Prod
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [AssosymmetricRing A] [AssosymmetricRing B] [Module R A] [Module R B]
  [IsScalarTower R A A] [IsScalarTower R B B] [SMulCommClass R A A] [SMulCommClass R B B]

/-- Direct product of two assosymmetric `R`-algebras is an assosymmetric `R`-algebra. -/
instance instProd : AssosymmetricAlgebra R (A × B) where

end Prod

end AssosymmetricAlgebra

namespace NonUnitalRing
variable {A : Type*} [NonUnitalRing A]

/-- Every associative non-unital ring is assosymmetric.
See note [reducible non-instances]. -/
abbrev instAssosymmetricRing : AssosymmetricRing A where
  assoc_symm_left' x y z := by simp
  assoc_symm_right' x y z := by simp

end NonUnitalRing

namespace Ring
variable {A : Type*} [Ring A]

/-- Every associative ring is assosymmetric.
See note [reducible non-instances]. -/
abbrev instAssosymmetricRing : AssosymmetricRing A := NonUnitalRing.instAssosymmetricRing

end Ring

namespace Algebra
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
attribute [local instance] Ring.instAssosymmetricRing

/-- Every associative `R`-algebra is an assosymmetric `R`-algebra.
See note [reducible non-instances]. -/
abbrev instAssosymmetricAlgebra : AssosymmetricAlgebra R A where

end Algebra

/-! ### 2. Teichmüller's 4-variable identity, total $S_3$-symmetry, and commutator identities -/

/-- **Teichmüller's four-variable associator identity** in any non-unital nonassociative ring:
`[w * x, y, z] - [w, x * y, z] + [w, x, y * z] = w * [x, y, z] + [w, x, y] * z`. -/
theorem associator_mul_left_sub {B : Type*} [NonUnitalNonAssocRing B] (w x y z : B) :
    associator (w * x) y z - associator w (x * y) z + associator w x (y * z) =
      w * associator x y z + associator w x y * z := by
  simp only [associator_apply, sub_mul, mul_sub]; abel

namespace AssosymmetricRing

section Symmetry
variable {A : Type*} [NonUnitalNonAssocRing A] [AssosymmetricRing A]

/-- Left transposition symmetry `[x, y, z] = [y, x, z]` in an assosymmetric ring. -/
theorem associator_swap_left (x y z : A) : associator x y z = associator y x z :=
  AssosymmetricRing.assoc_symm_left' x y z

/-- Right transposition symmetry `[x, y, z] = [x, z, y]` in an assosymmetric ring. -/
theorem associator_swap_right (x y z : A) : associator x y z = associator x z y :=
  AssosymmetricRing.assoc_symm_right' x y z

/-- Left cyclic permutation symmetry `[x, y, z] = [y, z, x]` in an assosymmetric ring. -/
theorem associator_cycle_left (x y z : A) : associator x y z = associator y z x :=
  (associator_swap_left x y z).trans (associator_swap_right y x z)

/-- Right cyclic permutation symmetry `[x, y, z] = [z, x, y]` in an assosymmetric ring. -/
theorem associator_cycle_right (x y z : A) : associator x y z = associator z x y :=
  (associator_swap_right x y z).trans (associator_swap_left x z y)

/-- Outer transposition symmetry `[x, y, z] = [z, y, x]` in an assosymmetric ring. -/
theorem associator_swap_outer (x y z : A) : associator x y z = associator z y x :=
  (associator_cycle_right x y z).trans (associator_swap_right z x y)

/-- Characteristic-free commutator decomposition of the associator in an assosymmetric ring:
`[x, y, z] = -⁅x, y⁆ * z + x * ⁅y, z⁆ + ⁅x * z, y⁆`. -/
theorem associator_eq_neg_lie_mul_add (x y z : A) :
    associator x y z = -⁅x, y⁆ * z + x * ⁅y, z⁆ + ⁅x * z, y⁆ := by
  have hl := associator_swap_left x y z
  have hr := associator_swap_right x y z
  calc
    associator x y z = -associator x y z + associator y x z + associator x z y := by
      rw [← hl, ← hr]; abel
    _ = -⁅x, y⁆ * z + x * ⁅y, z⁆ + ⁅x * z, y⁆ := by
      simp only [associator_apply, Ring.lie_def, neg_sub, sub_mul, mul_sub]; abel

/-- Characteristic-free cyclic commutator sum in an assosymmetric ring:
`3 • [x, y, z] = ⁅x * y, z⁆ + ⁅y * z, x⁆ + ⁅z * x, y⁆`. -/
theorem three_nsmul_associator_eq_lie_cyclic_sum (x y z : A) :
    3 • associator x y z = ⁅x * y, z⁆ + ⁅y * z, x⁆ + ⁅z * x, y⁆ := by
  have hsum :
      ⁅x * y, z⁆ + ⁅y * z, x⁆ + ⁅z * x, y⁆ =
        associator x y z + associator y z x + associator z x y := by
    simp only [associator_apply, Ring.lie_def]; abel
  rw [hsum, ← associator_cycle_left x y z, ← associator_cycle_right x y z,
    show (3 : ℕ) = 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, one_nsmul]

end Symmetry

/-! ### 3. Kleinfeld's cocycle and the commutator-associator theorem -/

section Kleinfeld
variable {A : Type*} [NonUnitalNonAssocRing A] [AssosymmetricRing A]

/-- **Kleinfeld's four-variable cocycle**
`f(w, x, y, z) = [w * x, y, z] - x * [w, y, z] - [x, y, z] * w` in an assosymmetric ring. -/
def kleinfeldCocycle (w x y z : A) : A :=
  associator (w * x) y z - x * associator w y z - associator x y z * w

/-- Point-free definition of `AssosymmetricRing.kleinfeldCocycle`. -/
theorem kleinfeldCocycle_def :
    kleinfeldCocycle (A := A) =
      fun w x y z ↦ associator (w * x) y z - x * associator w y z - associator x y z * w := by
  unfold kleinfeldCocycle; rfl

@[simp, grind =]
theorem kleinfeldCocycle_apply (w x y z : A) :
    kleinfeldCocycle w x y z =
      associator (w * x) y z - x * associator w y z - associator x y z * w := by
  unfold kleinfeldCocycle; rfl

/-- Teichmüller alternating-sum form of `kleinfeldCocycle`:
`f(w, x, y, z) = [w * x, y, z] - [x * y, z, w] + [y * z, w, x] - [z * w, x, y]`. -/
theorem kleinfeldCocycle_eq_sub_add_sub (w x y z : A) :
    kleinfeldCocycle w x y z =
      associator (w * x) y z - associator (x * y) z w +
        associator (y * z) w x - associator (z * w) x y := by
  have ht := associator_mul_left_sub x y z w
  rw [← associator_cycle_right (y * z) w x, associator_cycle_right x y (z * w),
    ← associator_cycle_left w y z] at ht
  rw [kleinfeldCocycle_apply, sub_sub, ← ht]
  abel

/-- Right symmetry of Kleinfeld's cocycle in its last two arguments. -/
theorem kleinfeldCocycle_swap_right (w x y z : A) :
    kleinfeldCocycle w x y z = kleinfeldCocycle w x z y := by
  rw [kleinfeldCocycle_apply, kleinfeldCocycle_apply, associator_swap_right (w * x) y z,
    associator_swap_right w y z, associator_swap_right x y z]

/-- Cyclic skew-symmetry `f(w, x, y, z) + f(z, w, x, y) = 0` of Kleinfeld's cocycle. -/
theorem kleinfeldCocycle_add_rotate (w x y z : A) :
    kleinfeldCocycle w x y z + kleinfeldCocycle z w x y = 0 := by
  rw [kleinfeldCocycle_eq_sub_add_sub w x y z, kleinfeldCocycle_eq_sub_add_sub z w x y]
  abel

/-- Cyclic rotation negates Kleinfeld's cocycle: `f(w, x, y, z) = -f(z, w, x, y)`. -/
theorem kleinfeldCocycle_eq_neg_rotate (w x y z : A) :
    kleinfeldCocycle w x y z = -kleinfeldCocycle z w x y :=
  eq_neg_of_add_eq_zero_left (kleinfeldCocycle_add_rotate w x y z)

/-- Pair-swapping invariance `f(w, x, y, z) = f(y, z, w, x)` of Kleinfeld's cocycle. -/
theorem kleinfeldCocycle_swap_pairs (w x y z : A) :
    kleinfeldCocycle w x y z = kleinfeldCocycle y z w x := by
  rw [kleinfeldCocycle_eq_neg_rotate w x y z, kleinfeldCocycle_eq_neg_rotate z w x y, neg_neg]

/-- Left symmetry `f(w, x, y, z) = f(x, w, y, z)` of Kleinfeld's cocycle in its first two
arguments. -/
theorem kleinfeldCocycle_swap_left (w x y z : A) :
    kleinfeldCocycle w x y z = kleinfeldCocycle x w y z := by
  rw [kleinfeldCocycle_swap_pairs w x y z, kleinfeldCocycle_swap_right y z w x,
    kleinfeldCocycle_swap_pairs y z x w]

/-- Cycling the last three arguments of Kleinfeld's cocycle negates it:
`f(w, x, y, z) = -f(w, z, x, y)`. -/
theorem kleinfeldCocycle_eq_neg_cycle_right (w x y z : A) :
    kleinfeldCocycle w x y z = -kleinfeldCocycle w z x y := by
  rw [kleinfeldCocycle_eq_neg_rotate w x y z, kleinfeldCocycle_swap_left z w x y]

/-- Universal `2`-torsion of Kleinfeld's cocycle in any assosymmetric ring:
`2 • f(w, x, y, z) = 0`. -/
theorem two_nsmul_kleinfeldCocycle_eq_zero (w x y z : A) :
    2 • kleinfeldCocycle w x y z = 0 := by
  have hneg : kleinfeldCocycle w x y z = -kleinfeldCocycle w x y z := by
    calc
      kleinfeldCocycle w x y z = -kleinfeldCocycle w z x y :=
        kleinfeldCocycle_eq_neg_cycle_right w x y z
      _ = -(-kleinfeldCocycle w y z x) :=
        congrArg Neg.neg (kleinfeldCocycle_eq_neg_cycle_right w z x y)
      _ = kleinfeldCocycle w y z x := neg_neg _
      _ = -kleinfeldCocycle w x y z := kleinfeldCocycle_eq_neg_cycle_right w y z x
  rw [two_nsmul]; nth_rw 2 [hneg]; exact add_neg_cancel _

private lemma associator_sub_left {B : Type*} [NonUnitalNonAssocRing B] (a b y z : B) :
    associator (a - b) y z = associator a y z - associator b y z := by
  simp only [associator_apply, sub_mul]; abel

private lemma associator_neg_left {B : Type*} [NonUnitalNonAssocRing B] (a y z : B) :
    associator (-a) y z = -associator a y z := by
  simp only [associator_apply, neg_mul]; abel

/-- **Universal characteristic-free commutator-associator identity**: in every assosymmetric ring,
`[⁅w, x⁆, y, z] = ⁅x, [w, y, z]⁆ - ⁅w, [x, y, z]⁆`. -/
theorem associator_lie_left_eq_sub (w x y z : A) :
    associator ⁅w, x⁆ y z = ⁅x, associator w y z⁆ - ⁅w, associator x y z⁆ := by
  have hswap := sub_eq_zero.mpr (kleinfeldCocycle_swap_left w x y z)
  rw [kleinfeldCocycle_apply, kleinfeldCocycle_apply] at hswap
  have hlie : associator ⁅w, x⁆ y z = associator (w * x) y z - associator (x * w) y z := by
    rw [Ring.lie_def, associator_sub_left]
  calc
    associator ⁅w, x⁆ y z =
        (associator ⁅w, x⁆ y z - (associator (w * x) y z - associator (x * w) y z)) +
          ((associator (w * x) y z - x * associator w y z - associator x y z * w) -
            (associator (x * w) y z - w * associator x y z - associator w y z * x)) +
          (⁅x, associator w y z⁆ - ⁅w, associator x y z⁆) := by
      simp only [Ring.lie_def]; abel
    _ = ⁅x, associator w y z⁆ - ⁅w, associator x y z⁆ := by
      rw [hlie, sub_self, hswap, zero_add, zero_add]

/-- Middle-slot characteristic-free commutator-associator identity in an assosymmetric ring:
`[x, ⁅w, y⁆, z] = ⁅y, [w, x, z]⁆ - ⁅w, [y, x, z]⁆`. -/
theorem associator_lie_middle_eq_sub (x w y z : A) :
    associator x ⁅w, y⁆ z = ⁅y, associator w x z⁆ - ⁅w, associator y x z⁆ := by
  rw [associator_swap_left x ⁅w, y⁆ z, associator_lie_left_eq_sub w y x z]

/-- Right-slot characteristic-free commutator-associator identity in an assosymmetric ring:
`[x, y, ⁅w, z⁆] = ⁅z, [w, x, y]⁆ - ⁅w, [z, x, y]⁆`. -/
theorem associator_lie_right_eq_sub (x y w z : A) :
    associator x y ⁅w, z⁆ = ⁅z, associator w x y⁆ - ⁅w, associator z x y⁆ := by
  rw [associator_cycle_right x y ⁅w, z⁆, associator_lie_left_eq_sub w z x y]

/-- Complementary pair skew-symmetry at order `2` in any assosymmetric ring:
`2 • [⁅w, x⁆, y, z] + 2 • [⁅y, z⁆, w, x] = 0`. -/
theorem two_nsmul_associator_lie_left_add (w x y z : A) :
    2 • associator ⁅w, x⁆ y z + 2 • associator ⁅y, z⁆ w x = 0 := by
  have hk1 := two_nsmul_kleinfeldCocycle_eq_zero w x y z
  have hk2 := two_nsmul_kleinfeldCocycle_eq_zero x y z w
  have hk3 := two_nsmul_kleinfeldCocycle_eq_zero y z w x
  have ht := congrArg ((2 : ℕ) • ·) (associator_mul_left_sub w x y z)
  rw [← associator_cycle_right (x * y) z w, associator_cycle_right w x (y * z)] at ht
  rw [kleinfeldCocycle_apply] at hk1 hk2 hk3
  rw [← associator_cycle_left w x z, ← associator_cycle_left w y z] at hk2
  rw [← associator_cycle_right w x y, ← associator_cycle_right w x z] at hk3
  rw [associator_lie_left_eq_sub w x y z, associator_lie_left_eq_sub y z w x,
    ← associator_cycle_right w x y, ← associator_cycle_right w x z]
  simp only [Ring.lie_def, nsmul_sub, nsmul_add] at hk1 hk2 hk3 ht ⊢
  calc
    (2 • (x * associator w y z) - 2 • (associator w y z * x) -
        (2 • (w * associator x y z) - 2 • (associator x y z * w))) +
      (2 • (z * associator w x y) - 2 • (associator w x y * z) -
        (2 • (y * associator w x z) - 2 • (associator w x z * y))) =
      (2 • associator (w * x) y z - 2 • associator (x * y) z w + 2 • associator (y * z) w x -
        (2 • (w * associator x y z) + 2 • (associator w x y * z))) -
      (2 • associator (w * x) y z - 2 • (x * associator w y z) - 2 • (associator x y z * w)) +
      (2 • associator (x * y) z w - 2 • (y * associator w x z) - 2 • (associator w y z * x)) -
      (2 • associator (y * z) w x - 2 • (z * associator w x y) - 2 • (associator w x z * y)) := by
      abel
    _ = 0 := by rw [ht, sub_self, hk1, hk2, hk3]; abel

/-- **Universal `4`-torsion of commutator associators**: in every assosymmetric ring without
characteristic hypotheses, `4 • [⁅w, x⁆, y, z] = 0`. -/
theorem four_nsmul_associator_lie_left_eq_zero (w x y z : A) :
    4 • associator ⁅w, x⁆ y z = 0 := by
  have h1 := two_nsmul_associator_lie_left_add w x y z
  have h2 := two_nsmul_associator_lie_left_add w x z y
  have hskew : ⁅z, y⁆ = -⁅y, z⁆ := by simp only [Ring.lie_def]; abel
  rw [associator_swap_right ⁅w, x⁆ z y, hskew, associator_neg_left, smul_neg] at h2
  have hsum : (2 : ℕ) • associator ⁅w, x⁆ y z + (2 : ℕ) • associator ⁅w, x⁆ y z = 0 := by
    calc
      (2 : ℕ) • associator ⁅w, x⁆ y z + (2 : ℕ) • associator ⁅w, x⁆ y z =
          ((2 : ℕ) • associator ⁅w, x⁆ y z + (2 : ℕ) • associator ⁅y, z⁆ w x) +
            ((2 : ℕ) • associator ⁅w, x⁆ y z + -((2 : ℕ) • associator ⁅y, z⁆ w x)) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  simpa only [← add_nsmul] using hsum

/-- Universal `4`-torsion in the middle slot: `4 • [x, ⁅w, y⁆, z] = 0`. -/
theorem four_nsmul_associator_lie_middle_eq_zero (x w y z : A) :
    4 • associator x ⁅w, y⁆ z = 0 := by
  rw [associator_swap_left x ⁅w, y⁆ z]
  exact four_nsmul_associator_lie_left_eq_zero w y x z

/-- Universal `4`-torsion in the right slot: `4 • [x, y, ⁅w, z⁆] = 0`. -/
theorem four_nsmul_associator_lie_right_eq_zero (x y w z : A) :
    4 • associator x y ⁅w, z⁆ = 0 := by
  rw [associator_cycle_right x y ⁅w, z⁆]
  exact four_nsmul_associator_lie_left_eq_zero w z x y

end Kleinfeld

end AssosymmetricRing

namespace AssosymmetricAlgebra

section InvertibleTwo

/-- **Kleinfeld's commutator-associator vanishing theorem (left slot)**: in any assosymmetric
`R`-algebra in which `2` is invertible in `R`, every commutator lies in the left nucleus:
`associator ⁅w, x⁆ y z = 0`. -/
theorem associator_lie_left_eq_zero (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [AssosymmetricRing A] [Module R A] [Invertible (2 : R)] (w x y z : A) :
    associator ⁅w, x⁆ y z = 0 := by
  have h4 : ((4 : ℕ) : R) • associator ⁅w, x⁆ y z = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact AssosymmetricRing.four_nsmul_associator_lie_left_eq_zero w x y z
  have h42 : ((4 : ℕ) : R) = (2 : R) * (2 : R) := by push_cast; ring
  have hinv : (⅟(2 : R) * ⅟(2 : R)) * ((4 : ℕ) : R) = 1 := by
    rw [h42]
    calc
      (⅟(2 : R) * ⅟(2 : R)) * ((2 : R) * (2 : R)) =
          ⅟(2 : R) * (⅟(2 : R) * (2 : R)) * (2 : R) := by ring
      _ = 1 := by rw [invOf_mul_self, mul_one, invOf_mul_self]
  calc
    associator ⁅w, x⁆ y z = (1 : R) • associator ⁅w, x⁆ y z := (one_smul R _).symm
    _ = ((⅟(2 : R) * ⅟(2 : R)) * ((4 : ℕ) : R)) • associator ⁅w, x⁆ y z := by rw [hinv]
    _ = (⅟(2 : R) * ⅟(2 : R)) • (((4 : ℕ) : R) • associator ⁅w, x⁆ y z) := mul_smul _ _ _
    _ = 0 := by rw [h4, smul_zero]

/-- **Kleinfeld's commutator-associator vanishing theorem (middle slot)**: when `2` is invertible
in `R`, `associator x ⁅w, y⁆ z = 0`. -/
theorem associator_lie_middle_eq_zero (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [AssosymmetricRing A] [Module R A] [Invertible (2 : R)]
    (x w y z : A) :
    associator x ⁅w, y⁆ z = 0 := by
  rw [AssosymmetricRing.associator_swap_left x ⁅w, y⁆ z]
  exact associator_lie_left_eq_zero R w y x z

/-- **Kleinfeld's commutator-associator vanishing theorem (right slot)**: when `2` is invertible
in `R`, `associator x y ⁅w, z⁆ = 0`. -/
theorem associator_lie_right_eq_zero (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [AssosymmetricRing A] [Module R A] [Invertible (2 : R)]
    (x y w z : A) :
    associator x y ⁅w, z⁆ = 0 := by
  rw [AssosymmetricRing.associator_cycle_right x y ⁅w, z⁆]
  exact associator_lie_left_eq_zero R w z x y

end InvertibleTwo

section Field
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [AssosymmetricRing A] [Module F A]

private lemma two_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  rcases Nat.dvd_prime Nat.prime_two |>.mp ((ringChar.spec F 2).mp h2) with h1 | h2'
  · exact CharP.char_ne_one F (ringChar F) h1
  · exact hchar h2'

/-- **Kleinfeld's commutator-associator vanishing theorem over a field** (`ringChar F ≠ 2`, left
slot): `associator ⁅w, x⁆ y z = 0`. -/
theorem associator_lie_left_eq_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) (w x y z : A) :
    associator ⁅w, x⁆ y z = 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  exact associator_lie_left_eq_zero F w x y z

/-- **Kleinfeld's commutator-associator vanishing theorem over a field** (`ringChar F ≠ 2`, middle
slot): `associator x ⁅w, y⁆ z = 0`. -/
theorem associator_lie_middle_eq_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) (x w y z : A) :
    associator x ⁅w, y⁆ z = 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  exact associator_lie_middle_eq_zero F x w y z

/-- **Kleinfeld's commutator-associator vanishing theorem over a field** (`ringChar F ≠ 2`, right
slot): `associator x y ⁅w, z⁆ = 0`. -/
theorem associator_lie_right_eq_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) (x y w z : A) :
    associator x y ⁅w, z⁆ = 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  exact associator_lie_right_eq_zero F x y w z

end Field

section CharP

/-- In an assosymmetric `R`-algebra of characteristic `2`, the commutator-associator law becomes
symmetric: `associator ⁅w, x⁆ y z = ⁅w, associator x y z⁆ + ⁅x, associator w y z⁆`. -/
theorem associator_lie_left_char_two (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [AssosymmetricRing A] [Module R A] [CharP R 2] (w x y z : A) :
    associator ⁅w, x⁆ y z = ⁅w, associator x y z⁆ + ⁅x, associator w y z⁆ := by
  have hneg : -⁅w, associator x y z⁆ = ⁅w, associator x y z⁆ := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul R 2, CharP.cast_eq_zero R 2, zero_smul]
  rw [AssosymmetricRing.associator_lie_left_eq_sub w x y z, sub_eq_add_neg, hneg, add_comm]

/-- In an assosymmetric `R`-algebra of characteristic `3`, the cyclic sum of product commutators
vanishes: `⁅x * y, z⁆ = -⁅y * z, x⁆ - ⁅z * x, y⁆`. -/
theorem lie_mul_left_char_three (R : Type*) {A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [AssosymmetricRing A] [Module R A] [CharP R 3] (x y z : A) :
    ⁅x * y, z⁆ = -⁅y * z, x⁆ - ⁅z * x, y⁆ := by
  have h3 : (3 : ℕ) • associator x y z = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R 3, CharP.cast_eq_zero R 3, zero_smul]
  have hsum := (AssosymmetricRing.three_nsmul_associator_eq_lie_cyclic_sum x y z).symm.trans h3
  calc
    ⁅x * y, z⁆ = (⁅x * y, z⁆ + ⁅y * z, x⁆ + ⁅z * x, y⁆) - ⁅y * z, x⁆ - ⁅z * x, y⁆ := by abel
    _ = -⁅y * z, x⁆ - ⁅z * x, y⁆ := by rw [hsum, zero_sub]

end CharP

end AssosymmetricAlgebra

/-! ### 4. Concrete witnesses and sharpness of `[Invertible (2 : R)]` -/

/-- Three-dimensional `4`-nilpotent assosymmetric `R`-algebra on `R³` with multiplication
`(a₁, a₂, a₃) * (b₁, b₂, b₃) = (0, a₁ * b₁, a₂ * b₁)` (`e₁ * e₁ = e₂`, `e₂ * e₁ = e₃`). -/
@[ext]
structure CubicAssosymmetric (R : Type*) where
  /-- Degree-`1` coordinate along `e₁`. -/
  c₁ : R
  /-- Degree-`2` coordinate along `e₂ = e₁ * e₁`. -/
  c₂ : R
  /-- Degree-`3` coordinate along `e₃ = e₂ * e₁`. -/
  c₃ : R

namespace CubicAssosymmetric

section SMul
variable {R S : Type*} [SMul S R]

/-- Coordinatewise scalar action on `CubicAssosymmetric R`. -/
instance instSMul : SMul S (CubicAssosymmetric R) := ⟨fun s x ↦ ⟨s • x.c₁, s • x.c₂, s • x.c₃⟩⟩

@[simp, grind =] theorem smul_c₁ (s : S) (x : CubicAssosymmetric R) : (s • x).c₁ = s • x.c₁ := rfl

@[simp, grind =] theorem smul_c₂ (s : S) (x : CubicAssosymmetric R) : (s • x).c₂ = s • x.c₂ := rfl

@[simp, grind =] theorem smul_c₃ (s : S) (x : CubicAssosymmetric R) : (s • x).c₃ = s • x.c₃ := rfl
end SMul

section RingStructure
variable {R : Type*} [CommRing R]

/-- Zero element of `CubicAssosymmetric R`. -/
instance instZero : Zero (CubicAssosymmetric R) := ⟨⟨0, 0, 0⟩⟩

/-- Inhabited instance on `CubicAssosymmetric R` given by zero. -/
instance instInhabited : Inhabited (CubicAssosymmetric R) := ⟨0⟩

/-- Coordinatewise addition on `CubicAssosymmetric R`. -/
instance instAdd : Add (CubicAssosymmetric R) := ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂, x.c₃ + y.c₃⟩⟩

/-- Coordinatewise negation on `CubicAssosymmetric R`. -/
instance instNeg : Neg (CubicAssosymmetric R) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂, -x.c₃⟩⟩

/-- Coordinatewise subtraction on `CubicAssosymmetric R`. -/
instance instSub : Sub (CubicAssosymmetric R) := ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂, x.c₃ - y.c₃⟩⟩

/-- Multiplication `(a₁, a₂, a₃) * (b₁, b₂, b₃) = (0, a₁ * b₁, a₂ * b₁)` on
`CubicAssosymmetric R`. -/
instance instMul : Mul (CubicAssosymmetric R) := ⟨fun x y ↦ ⟨0, x.c₁ * y.c₁, x.c₂ * y.c₁⟩⟩

@[simp, grind =] theorem zero_c₁ : (0 : CubicAssosymmetric R).c₁ = 0 := rfl

@[simp, grind =] theorem zero_c₂ : (0 : CubicAssosymmetric R).c₂ = 0 := rfl

@[simp, grind =] theorem zero_c₃ : (0 : CubicAssosymmetric R).c₃ = 0 := rfl

@[simp, grind =] theorem add_c₁ (x y : CubicAssosymmetric R) : (x + y).c₁ = x.c₁ + y.c₁ := rfl

@[simp, grind =] theorem add_c₂ (x y : CubicAssosymmetric R) : (x + y).c₂ = x.c₂ + y.c₂ := rfl

@[simp, grind =] theorem add_c₃ (x y : CubicAssosymmetric R) : (x + y).c₃ = x.c₃ + y.c₃ := rfl

@[simp, grind =] theorem neg_c₁ (x : CubicAssosymmetric R) : (-x).c₁ = -x.c₁ := rfl

@[simp, grind =] theorem neg_c₂ (x : CubicAssosymmetric R) : (-x).c₂ = -x.c₂ := rfl

@[simp, grind =] theorem neg_c₃ (x : CubicAssosymmetric R) : (-x).c₃ = -x.c₃ := rfl

@[simp, grind =] theorem sub_c₁ (x y : CubicAssosymmetric R) : (x - y).c₁ = x.c₁ - y.c₁ := rfl

@[simp, grind =] theorem sub_c₂ (x y : CubicAssosymmetric R) : (x - y).c₂ = x.c₂ - y.c₂ := rfl

@[simp, grind =] theorem sub_c₃ (x y : CubicAssosymmetric R) : (x - y).c₃ = x.c₃ - y.c₃ := rfl

@[simp, grind =] theorem mul_c₁ (x y : CubicAssosymmetric R) : (x * y).c₁ = 0 := rfl

@[simp, grind =] theorem mul_c₂ (x y : CubicAssosymmetric R) : (x * y).c₂ = x.c₁ * y.c₁ := rfl

@[simp, grind =] theorem mul_c₃ (x y : CubicAssosymmetric R) : (x * y).c₃ = x.c₂ * y.c₁ := rfl

/-- Additive commutative group structure on `CubicAssosymmetric R`. -/
instance instAddCommGroup : AddCommGroup (CubicAssosymmetric R) :=
  Function.Injective.addCommGroup (fun x : CubicAssosymmetric R ↦ (x.c₁, x.c₂, x.c₃))
    (fun _ _ h ↦ CubicAssosymmetric.ext (congrArg Prod.fst h)
      (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `CubicAssosymmetric R`. -/
instance instModule : Module R (CubicAssosymmetric R) :=
  Function.Injective.module R
    ⟨⟨fun x : CubicAssosymmetric R ↦ (x.c₁, x.c₂, x.c₃), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ CubicAssosymmetric.ext (congrArg Prod.fst h)
      (congrArg (Prod.fst ∘ Prod.snd) h) (congrArg (Prod.snd ∘ Prod.snd) h))
    (fun _ _ ↦ rfl)

/-- Distributive non-unital nonassociative ring structure on `CubicAssosymmetric R`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (CubicAssosymmetric R) where
  __ := (inferInstance : AddCommGroup (CubicAssosymmetric R))
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp

/-- Explicit cubic associator formula `associator x y z = ⟨0, 0, x.c₁ * y.c₁ * z.c₁⟩` on
`CubicAssosymmetric R`. -/
theorem associator_eq (x y z : CubicAssosymmetric R) :
    associator x y z = ⟨0, 0, x.c₁ * y.c₁ * z.c₁⟩ := by
  ext <;> simp [associator_apply]

/-- Left scalar-multiplication compatibility on `CubicAssosymmetric R`. -/
instance instIsScalarTower : IsScalarTower R (CubicAssosymmetric R) (CubicAssosymmetric R) where
  smul_assoc r x y := by ext <;> simp [smul_eq_mul] <;> ring

/-- Right scalar-multiplication compatibility on `CubicAssosymmetric R`. -/
instance instSMulCommClass : SMulCommClass R (CubicAssosymmetric R) (CubicAssosymmetric R) where
  smul_comm r x y := by ext <;> simp [smul_eq_mul] <;> ring

/-- `CubicAssosymmetric R` is an assosymmetric ring over every commutative ring `R`. -/
instance instAssosymmetricRing : AssosymmetricRing (CubicAssosymmetric R) where
  assoc_symm_left' x y z := by rw [associator_eq, associator_eq]; ext <;> simp; ring
  assoc_symm_right' x y z := by rw [associator_eq, associator_eq]; ext <;> simp; ring

/-- `CubicAssosymmetric R` is an assosymmetric `R`-algebra over every commutative ring `R`. -/
instance instAssosymmetricAlgebra : AssosymmetricAlgebra R (CubicAssosymmetric R) where

end RingStructure

section Nontrivial
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- `CubicAssosymmetric R` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial : Nontrivial (CubicAssosymmetric R) :=
  ⟨⟨0, ⟨1, 0, 0⟩, fun h ↦ zero_ne_one (congrArg c₁ h)⟩⟩

/-- Over every nontrivial commutative ring `R`, `CubicAssosymmetric R` is nonassociative. -/
theorem exists_associator_ne_zero :
    ∃ x y z : CubicAssosymmetric R, associator x y z ≠ 0 := by
  refine ⟨⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, fun h ↦ ?_⟩
  have hc := congrArg c₃ h
  rw [associator_eq] at hc
  simp only [mul_one, zero_c₃] at hc
  exact one_ne_zero hc

/-- Over every nontrivial commutative ring `R`, `CubicAssosymmetric R` is noncommutative. -/
theorem exists_mul_ne_comm : ∃ x y : CubicAssosymmetric R, x * y ≠ y * x := by
  refine ⟨⟨0, 1, 0⟩, ⟨1, 0, 0⟩, fun h ↦ ?_⟩
  have hc := congrArg c₃ h
  simp only [mul_c₃, mul_one, mul_zero] at hc
  exact one_ne_zero hc

end Nontrivial

end CubicAssosymmetric

/-- Two-dimensional assosymmetric `R`-algebra on `R²` with multiplication
`(a₁, a₂) * (b₁, b₂) = (a₁ * b₁, a₁ * b₁ + a₁ * b₂)` (modeled on the opposite of `S₁₄`), separating
assosymmetric algebras from right-commutative (left Novikov and bicommutative) algebras over every
nontrivial commutative ring `R`. -/
@[ext]
structure IdempotentAssosymmetric (R : Type*) where
  /-- Idempotent-projected first coordinate. -/
  c₁ : R
  /-- Asymmetric second coordinate. -/
  c₂ : R

namespace IdempotentAssosymmetric

section SMul
variable {R S : Type*} [SMul S R]

/-- Coordinatewise scalar action on `IdempotentAssosymmetric R`. -/
instance instSMul : SMul S (IdempotentAssosymmetric R) := ⟨fun s x ↦ ⟨s • x.c₁, s • x.c₂⟩⟩

@[simp, grind =] theorem smul_c₁ (s : S) (x : IdempotentAssosymmetric R) :
    (s • x).c₁ = s • x.c₁ := rfl

@[simp, grind =] theorem smul_c₂ (s : S) (x : IdempotentAssosymmetric R) :
    (s • x).c₂ = s • x.c₂ := rfl
end SMul

section RingStructure
variable {R : Type*} [CommRing R]

/-- Zero element of `IdempotentAssosymmetric R`. -/
instance instZero : Zero (IdempotentAssosymmetric R) := ⟨⟨0, 0⟩⟩

/-- Inhabited instance on `IdempotentAssosymmetric R` given by zero. -/
instance instInhabited : Inhabited (IdempotentAssosymmetric R) := ⟨0⟩

/-- Coordinatewise addition on `IdempotentAssosymmetric R`. -/
instance instAdd : Add (IdempotentAssosymmetric R) := ⟨fun x y ↦ ⟨x.c₁ + y.c₁, x.c₂ + y.c₂⟩⟩

/-- Coordinatewise negation on `IdempotentAssosymmetric R`. -/
instance instNeg : Neg (IdempotentAssosymmetric R) := ⟨fun x ↦ ⟨-x.c₁, -x.c₂⟩⟩

/-- Coordinatewise subtraction on `IdempotentAssosymmetric R`. -/
instance instSub : Sub (IdempotentAssosymmetric R) := ⟨fun x y ↦ ⟨x.c₁ - y.c₁, x.c₂ - y.c₂⟩⟩

/-- Multiplication `(a₁, a₂) * (b₁, b₂) = (a₁ * b₁, a₁ * b₁ + a₁ * b₂)` on
`IdempotentAssosymmetric R`. -/
instance instMul : Mul (IdempotentAssosymmetric R) :=
  ⟨fun x y ↦ ⟨x.c₁ * y.c₁, x.c₁ * y.c₁ + x.c₁ * y.c₂⟩⟩

@[simp, grind =] theorem zero_c₁ : (0 : IdempotentAssosymmetric R).c₁ = 0 := rfl

@[simp, grind =] theorem zero_c₂ : (0 : IdempotentAssosymmetric R).c₂ = 0 := rfl

@[simp, grind =] theorem add_c₁ (x y : IdempotentAssosymmetric R) : (x + y).c₁ = x.c₁ + y.c₁ := rfl

@[simp, grind =] theorem add_c₂ (x y : IdempotentAssosymmetric R) : (x + y).c₂ = x.c₂ + y.c₂ := rfl

@[simp, grind =] theorem neg_c₁ (x : IdempotentAssosymmetric R) : (-x).c₁ = -x.c₁ := rfl

@[simp, grind =] theorem neg_c₂ (x : IdempotentAssosymmetric R) : (-x).c₂ = -x.c₂ := rfl

@[simp, grind =] theorem sub_c₁ (x y : IdempotentAssosymmetric R) : (x - y).c₁ = x.c₁ - y.c₁ := rfl

@[simp, grind =] theorem sub_c₂ (x y : IdempotentAssosymmetric R) : (x - y).c₂ = x.c₂ - y.c₂ := rfl

@[simp, grind =] theorem mul_c₁ (x y : IdempotentAssosymmetric R) :
    (x * y).c₁ = x.c₁ * y.c₁ := rfl

@[simp, grind =] theorem mul_c₂ (x y : IdempotentAssosymmetric R) :
    (x * y).c₂ = x.c₁ * y.c₁ + x.c₁ * y.c₂ := rfl

/-- Additive commutative group structure on `IdempotentAssosymmetric R`. -/
instance instAddCommGroup : AddCommGroup (IdempotentAssosymmetric R) :=
  Function.Injective.addCommGroup (fun x : IdempotentAssosymmetric R ↦ (x.c₁, x.c₂))
    (fun _ _ h ↦ IdempotentAssosymmetric.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `IdempotentAssosymmetric R`. -/
instance instModule : Module R (IdempotentAssosymmetric R) :=
  Function.Injective.module R
    ⟨⟨fun x : IdempotentAssosymmetric R ↦ (x.c₁, x.c₂), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ IdempotentAssosymmetric.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun _ _ ↦ rfl)

/-- Distributive non-unital nonassociative ring structure on `IdempotentAssosymmetric R`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (IdempotentAssosymmetric R) where
  __ := (inferInstance : AddCommGroup (IdempotentAssosymmetric R))
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp

/-- Explicit associator formula `associator x y z = ⟨0, -(x.c₁ * y.c₁ * z.c₁)⟩` on
`IdempotentAssosymmetric R`. -/
theorem associator_eq (x y z : IdempotentAssosymmetric R) :
    associator x y z = ⟨0, -(x.c₁ * y.c₁ * z.c₁)⟩ := by
  ext <;> simp [associator_apply] <;> ring

/-- Left scalar-multiplication compatibility on `IdempotentAssosymmetric R`. -/
instance instIsScalarTower :
    IsScalarTower R (IdempotentAssosymmetric R) (IdempotentAssosymmetric R) where
  smul_assoc r x y := by ext <;> simp [smul_eq_mul] <;> ring

/-- Right scalar-multiplication compatibility on `IdempotentAssosymmetric R`. -/
instance instSMulCommClass :
    SMulCommClass R (IdempotentAssosymmetric R) (IdempotentAssosymmetric R) where
  smul_comm r x y := by ext <;> simp [smul_eq_mul] <;> ring

/-- `IdempotentAssosymmetric R` is an assosymmetric ring over every commutative ring `R`. -/
instance instAssosymmetricRing : AssosymmetricRing (IdempotentAssosymmetric R) where
  assoc_symm_left' x y z := by rw [associator_eq, associator_eq]; ext <;> simp; ring
  assoc_symm_right' x y z := by rw [associator_eq, associator_eq]; ext <;> simp; ring

/-- `IdempotentAssosymmetric R` is an assosymmetric `R`-algebra over every commutative ring `R`. -/
instance instAssosymmetricAlgebra : AssosymmetricAlgebra R (IdempotentAssosymmetric R) where

end RingStructure

section Nontrivial
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over every nontrivial commutative ring `R`, `IdempotentAssosymmetric R` is nonassociative. -/
theorem exists_associator_ne_zero :
    ∃ x y z : IdempotentAssosymmetric R, associator x y z ≠ 0 := by
  refine ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, fun h ↦ ?_⟩
  have hc := congrArg c₂ h
  rw [associator_eq] at hc
  simp only [mul_one, neg_eq_zero, zero_c₂] at hc
  exact one_ne_zero hc

/-- Over every nontrivial commutative ring `R`, `IdempotentAssosymmetric R` is noncommutative. -/
theorem exists_mul_ne_comm : ∃ x y : IdempotentAssosymmetric R, x * y ≠ y * x := by
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, fun h ↦ ?_⟩
  have hc := congrArg c₂ h
  simp only [mul_c₂, mul_zero, mul_one, zero_add] at hc
  exact one_ne_zero hc

/-- Over every nontrivial commutative ring `R`, `IdempotentAssosymmetric R` fails
right-commutativity `(x * y) * z = (x * z) * y`, hence is neither left Novikov nor
bicommutative. -/
theorem exists_mul_right_comm_ne :
    ∃ x y z : IdempotentAssosymmetric R, (x * y) * z ≠ (x * z) * y := by
  refine ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, fun h ↦ ?_⟩
  have hc := congrArg c₂ h
  simp only [mul_c₂, mul_c₁, mul_one, mul_zero, zero_add] at hc
  exact one_ne_zero hc

end Nontrivial

end IdempotentAssosymmetric

/-- Six-dimensional characteristic-`2` assosymmetric algebra over `ZMod 2` demonstrating that the
hypothesis `[Invertible (2 : R)]` in Kleinfeld's commutator-associator vanishing theorem cannot be
dropped. -/
@[ext]
structure CharTwoAssosymmetric where
  /-- Coordinate along generator `e₀`. -/
  a₀ : ZMod 2
  /-- Coordinate along generator `e₁`. -/
  a₁ : ZMod 2
  /-- Coordinate along `e₂ = e₁ * e₀`. -/
  a₂ : ZMod 2
  /-- Coordinate along `e₃ = e₁ * e₁`. -/
  a₃ : ZMod 2
  /-- Coordinate along degree-`3` element `e₄`. -/
  a₄ : ZMod 2
  /-- Coordinate along degree-`4` element `e₅`. -/
  a₅ : ZMod 2

namespace CharTwoAssosymmetric

/-- Zero element of `CharTwoAssosymmetric`. -/
instance instZero : Zero CharTwoAssosymmetric := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- Inhabited instance on `CharTwoAssosymmetric` given by zero. -/
instance instInhabited : Inhabited CharTwoAssosymmetric := ⟨0⟩

/-- Coordinatewise addition on `CharTwoAssosymmetric`. -/
instance instAdd : Add CharTwoAssosymmetric :=
  ⟨fun x y ↦ ⟨x.a₀ + y.a₀, x.a₁ + y.a₁, x.a₂ + y.a₂, x.a₃ + y.a₃, x.a₄ + y.a₄, x.a₅ + y.a₅⟩⟩

/-- Coordinatewise negation on `CharTwoAssosymmetric`. -/
instance instNeg : Neg CharTwoAssosymmetric :=
  ⟨fun x ↦ ⟨-x.a₀, -x.a₁, -x.a₂, -x.a₃, -x.a₄, -x.a₅⟩⟩

/-- Coordinatewise subtraction on `CharTwoAssosymmetric`. -/
instance instSub : Sub CharTwoAssosymmetric :=
  ⟨fun x y ↦ ⟨x.a₀ - y.a₀, x.a₁ - y.a₁, x.a₂ - y.a₂, x.a₃ - y.a₃, x.a₄ - y.a₄, x.a₅ - y.a₅⟩⟩

/-- Coordinatewise scalar action on `CharTwoAssosymmetric`. -/
instance instSMul {S : Type*} [SMul S (ZMod 2)] : SMul S CharTwoAssosymmetric :=
  ⟨fun s x ↦ ⟨s • x.a₀, s • x.a₁, s • x.a₂, s • x.a₃, s • x.a₄, s • x.a₅⟩⟩

/-- Graded nilpotent multiplication on `CharTwoAssosymmetric` over `ZMod 2`. -/
instance instMul : Mul CharTwoAssosymmetric :=
  ⟨fun x y ↦
    ⟨0, 0, x.a₁ * y.a₀, x.a₁ * y.a₁,
      x.a₀ * y.a₃ + x.a₁ * y.a₂ + x.a₂ * y.a₁,
      x.a₁ * y.a₄ + x.a₂ * y.a₃⟩⟩

@[simp, grind =] theorem zero_a₀ : (0 : CharTwoAssosymmetric).a₀ = 0 := rfl

@[simp, grind =] theorem zero_a₁ : (0 : CharTwoAssosymmetric).a₁ = 0 := rfl

@[simp, grind =] theorem zero_a₂ : (0 : CharTwoAssosymmetric).a₂ = 0 := rfl

@[simp, grind =] theorem zero_a₃ : (0 : CharTwoAssosymmetric).a₃ = 0 := rfl

@[simp, grind =] theorem zero_a₄ : (0 : CharTwoAssosymmetric).a₄ = 0 := rfl

@[simp, grind =] theorem zero_a₅ : (0 : CharTwoAssosymmetric).a₅ = 0 := rfl

@[simp, grind =] theorem add_a₀ (x y : CharTwoAssosymmetric) : (x + y).a₀ = x.a₀ + y.a₀ := rfl

@[simp, grind =] theorem add_a₁ (x y : CharTwoAssosymmetric) : (x + y).a₁ = x.a₁ + y.a₁ := rfl

@[simp, grind =] theorem add_a₂ (x y : CharTwoAssosymmetric) : (x + y).a₂ = x.a₂ + y.a₂ := rfl

@[simp, grind =] theorem add_a₃ (x y : CharTwoAssosymmetric) : (x + y).a₃ = x.a₃ + y.a₃ := rfl

@[simp, grind =] theorem add_a₄ (x y : CharTwoAssosymmetric) : (x + y).a₄ = x.a₄ + y.a₄ := rfl

@[simp, grind =] theorem add_a₅ (x y : CharTwoAssosymmetric) : (x + y).a₅ = x.a₅ + y.a₅ := rfl

@[simp, grind =] theorem neg_a₀ (x : CharTwoAssosymmetric) : (-x).a₀ = -x.a₀ := rfl

@[simp, grind =] theorem neg_a₁ (x : CharTwoAssosymmetric) : (-x).a₁ = -x.a₁ := rfl

@[simp, grind =] theorem neg_a₂ (x : CharTwoAssosymmetric) : (-x).a₂ = -x.a₂ := rfl

@[simp, grind =] theorem neg_a₃ (x : CharTwoAssosymmetric) : (-x).a₃ = -x.a₃ := rfl

@[simp, grind =] theorem neg_a₄ (x : CharTwoAssosymmetric) : (-x).a₄ = -x.a₄ := rfl

@[simp, grind =] theorem neg_a₅ (x : CharTwoAssosymmetric) : (-x).a₅ = -x.a₅ := rfl

@[simp, grind =] theorem sub_a₀ (x y : CharTwoAssosymmetric) : (x - y).a₀ = x.a₀ - y.a₀ := rfl

@[simp, grind =] theorem sub_a₁ (x y : CharTwoAssosymmetric) : (x - y).a₁ = x.a₁ - y.a₁ := rfl

@[simp, grind =] theorem sub_a₂ (x y : CharTwoAssosymmetric) : (x - y).a₂ = x.a₂ - y.a₂ := rfl

@[simp, grind =] theorem sub_a₃ (x y : CharTwoAssosymmetric) : (x - y).a₃ = x.a₃ - y.a₃ := rfl

@[simp, grind =] theorem sub_a₄ (x y : CharTwoAssosymmetric) : (x - y).a₄ = x.a₄ - y.a₄ := rfl

@[simp, grind =] theorem sub_a₅ (x y : CharTwoAssosymmetric) : (x - y).a₅ = x.a₅ - y.a₅ := rfl

@[simp, grind =] theorem smul_a₀ {S : Type*} [SMul S (ZMod 2)] (s : S) (x : CharTwoAssosymmetric) :
    (s • x).a₀ = s • x.a₀ := rfl

@[simp, grind =] theorem smul_a₁ {S : Type*} [SMul S (ZMod 2)] (s : S) (x : CharTwoAssosymmetric) :
    (s • x).a₁ = s • x.a₁ := rfl

@[simp, grind =] theorem smul_a₂ {S : Type*} [SMul S (ZMod 2)] (s : S) (x : CharTwoAssosymmetric) :
    (s • x).a₂ = s • x.a₂ := rfl

@[simp, grind =] theorem smul_a₃ {S : Type*} [SMul S (ZMod 2)] (s : S) (x : CharTwoAssosymmetric) :
    (s • x).a₃ = s • x.a₃ := rfl

@[simp, grind =] theorem smul_a₄ {S : Type*} [SMul S (ZMod 2)] (s : S) (x : CharTwoAssosymmetric) :
    (s • x).a₄ = s • x.a₄ := rfl

@[simp, grind =] theorem smul_a₅ {S : Type*} [SMul S (ZMod 2)] (s : S) (x : CharTwoAssosymmetric) :
    (s • x).a₅ = s • x.a₅ := rfl

@[simp, grind =] theorem mul_a₀ (x y : CharTwoAssosymmetric) : (x * y).a₀ = 0 := rfl

@[simp, grind =] theorem mul_a₁ (x y : CharTwoAssosymmetric) : (x * y).a₁ = 0 := rfl

@[simp, grind =] theorem mul_a₂ (x y : CharTwoAssosymmetric) : (x * y).a₂ = x.a₁ * y.a₀ := rfl

@[simp, grind =] theorem mul_a₃ (x y : CharTwoAssosymmetric) : (x * y).a₃ = x.a₁ * y.a₁ := rfl

@[simp, grind =] theorem mul_a₄ (x y : CharTwoAssosymmetric) :
    (x * y).a₄ = x.a₀ * y.a₃ + x.a₁ * y.a₂ + x.a₂ * y.a₁ := rfl

@[simp, grind =] theorem mul_a₅ (x y : CharTwoAssosymmetric) :
    (x * y).a₅ = x.a₁ * y.a₄ + x.a₂ * y.a₃ := rfl

/-- Additive commutative group structure on `CharTwoAssosymmetric`. -/
instance instAddCommGroup : AddCommGroup CharTwoAssosymmetric :=
  Function.Injective.addCommGroup
    (fun x : CharTwoAssosymmetric ↦ (x.a₀, x.a₁, x.a₂, x.a₃, x.a₄, x.a₅))
    (fun _ _ h ↦ CharTwoAssosymmetric.ext (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h)
      (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `ZMod 2`-module structure on `CharTwoAssosymmetric`. -/
instance instModule : Module (ZMod 2) CharTwoAssosymmetric :=
  Function.Injective.module (ZMod 2)
    ⟨⟨fun x : CharTwoAssosymmetric ↦ (x.a₀, x.a₁, x.a₂, x.a₃, x.a₄, x.a₅), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ CharTwoAssosymmetric.ext (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h)
      (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h)
      (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h))
    (fun _ _ ↦ rfl)

/-- Distributive non-unital nonassociative ring structure on `CharTwoAssosymmetric`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing CharTwoAssosymmetric where
  __ := (inferInstance : AddCommGroup CharTwoAssosymmetric)
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp

private lemma zmod_two_neg (t : ZMod 2) : -t = t := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc
    -t = -t + 0 * t := by ring
    _ = -t + 2 * t := by rw [h2]
    _ = t := by ring

/-- Explicit associator formula on `CharTwoAssosymmetric`, manifestly $S_3$-symmetric in
`(x, y, z)` over `ZMod 2`. -/
theorem associator_eq (x y z : CharTwoAssosymmetric) :
    associator x y z =
      ⟨0, 0, 0, 0,
        x.a₁ * y.a₀ * z.a₁ + x.a₀ * y.a₁ * z.a₁ + x.a₁ * y.a₁ * z.a₀,
        x.a₁ * y.a₁ * z.a₂ + x.a₁ * y.a₂ * z.a₁ + x.a₂ * y.a₁ * z.a₁⟩ := by
  ext
  · simp [associator_apply]
  · simp [associator_apply]
  · simp [associator_apply]
  · simp [associator_apply]
  · simp only [associator_apply, sub_a₄, mul_a₄, mul_a₀, mul_a₁, mul_a₂, mul_a₃, zero_mul,
      mul_zero, zero_add, add_zero]
    rw [sub_eq_add_neg, zmod_two_neg (x.a₀ * (y.a₁ * z.a₁) + x.a₁ * (y.a₁ * z.a₀))]; ring
  · simp only [associator_apply, sub_a₅, mul_a₅, mul_a₁, mul_a₂, mul_a₃, mul_a₄, zero_mul,
      zero_add]
    have hsimp :
        x.a₁ * y.a₀ * z.a₃ -
            (x.a₁ * (y.a₀ * z.a₃ + y.a₁ * z.a₂ + y.a₂ * z.a₁) + x.a₂ * (y.a₁ * z.a₁)) =
          -(x.a₁ * y.a₁ * z.a₂ + x.a₁ * y.a₂ * z.a₁ + x.a₂ * y.a₁ * z.a₁) := by ring
    rw [hsimp, zmod_two_neg]

/-- Left scalar-multiplication compatibility on `CharTwoAssosymmetric`. -/
instance instIsScalarTower :
    IsScalarTower (ZMod 2) CharTwoAssosymmetric CharTwoAssosymmetric where
  smul_assoc r x y := by ext <;> simp [smul_eq_mul] <;> ring

/-- Right scalar-multiplication compatibility on `CharTwoAssosymmetric`. -/
instance instSMulCommClass :
    SMulCommClass (ZMod 2) CharTwoAssosymmetric CharTwoAssosymmetric where
  smul_comm r x y := by ext <;> simp [smul_eq_mul] <;> ring

/-- `CharTwoAssosymmetric` is an assosymmetric ring. -/
instance instAssosymmetricRing : AssosymmetricRing CharTwoAssosymmetric where
  assoc_symm_left' x y z := by rw [associator_eq, associator_eq]; ext <;> simp <;> ring
  assoc_symm_right' x y z := by rw [associator_eq, associator_eq]; ext <;> simp <;> ring

/-- `CharTwoAssosymmetric` is an assosymmetric `ZMod 2`-algebra. -/
instance instAssosymmetricAlgebra : AssosymmetricAlgebra (ZMod 2) CharTwoAssosymmetric where

/-- **Sharpness of `[Invertible (2 : R)]` in Kleinfeld's theorem**: in the characteristic-`2`
assosymmetric algebra `CharTwoAssosymmetric`, taking `w = e₁`, `x = e₀`, `y = e₁`, `z = e₁` gives
`⁅e₁, e₀⁆ = e₂` and `associator ⁅e₁, e₀⁆ e₁ e₁ = e₅ ≠ 0`. -/
theorem exists_associator_lie_left_ne_zero :
    ∃ w x y z : CharTwoAssosymmetric, associator ⁅w, x⁆ y z ≠ 0 := by
  let e₀ : CharTwoAssosymmetric := ⟨1, 0, 0, 0, 0, 0⟩
  let e₁ : CharTwoAssosymmetric := ⟨0, 1, 0, 0, 0, 0⟩
  refine ⟨e₁, e₀, e₁, e₁, fun h ↦ ?_⟩
  have h5 := congrArg a₅ h
  simp [associator_eq, Ring.lie_def, e₀, e₁] at h5

end CharTwoAssosymmetric

end PaperLib
