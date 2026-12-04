module

public import Mathlib.Algebra.Ring.PUnit
public import Mathlib.Basic.NNReal.Defs

/-!
# Ordered Rigs, Monotone Rig Homomorphisms, and Discrete-Order Rigs

An *ordered rig* (or *monotone partially ordered semiring*) is a semiring `R` equipped with a
partial order `≤` such that both addition and multiplication are monotone in each argument on *all*
elements of `R`: whenever `r ≤ t` and `s ≤ u`, both `r + s ≤ t + u` and `r * s ≤ t * u` hold.

Unlike `IsOrderedRing`, an ordered rig neither restricts multiplicative monotonicity to nonnegative
multipliers nor requires `0 ≤ 1`. Consequently:
- Every nonnegatively ordered semiring (`[IsOrderedRing R]` with `∀ r : R, 0 ≤ r`, such as `ℕ` and
  `ℝ≥0`) is an ordered rig.
- Every semiring `R` becomes an ordered rig `DiscreteRig R` under the discrete equality order
  `r ≤ s ↔ r = s`, even when `(0 : R) ≠ 1` so `(0 : DiscreteRig R) ≤ 1` fails.
- By contrast, `(ℤ, ≤)` and `(ℝ, ≤)` are *not* ordered rigs because `-2 ≤ -1` while
  `(-2) * (-1) = 2 > 1 = (-1) * (-1)`.

This module also defines bundled monotone rig homomorphisms `Algebra.OrderedRigHom`, proves their
closure under identity and composition, establishes terminality of `PUnit`, and provides the
discrete-order functoriality bridge used in graded and filtered categorical algebra.

## Main declarations

- `Algebra.OrderedRig`, `Algebra.orderedRig_iff`, `Algebra.OrderedRig.add_mono`,
  `Algebra.OrderedRig.mul_mono`, `Algebra.OrderedRig.pow_mono_left`,
  `Algebra.OrderedRig.of_isOrderedRing_nonneg`: the ordered rig typeclass, characterization,
  bimonotonicity lemmas, and constructor from globally nonnegative ordered semirings.
- `Algebra.instOrderedRigNat`, `Algebra.instOrderedRigNNReal`, `Algebra.instOrderedRigPUnit`,
  `Algebra.not_orderedRig_int`, `Algebra.not_orderedRig_real`: positive instances on `ℕ`, `ℝ≥0`,
  and `PUnit`, alongside negative separation theorems on `ℤ` and `ℝ`.
- `Algebra.OrderedRigHom`, `Algebra.OrderedRigHom.id`, `Algebra.OrderedRigHom.comp`,
  `Algebra.OrderedRigHom.toPUnit`, `Algebra.OrderedRigHom.instUniqueToPUnit`: bundled monotone
  semiring homomorphisms and terminality of the trivial ordered rig `PUnit`.
- `Algebra.DiscreteRig`, `Algebra.DiscreteRig.of`, `Algebra.DiscreteRig.val`,
  `Algebra.DiscreteRig.ringEquiv`, `Algebra.DiscreteRig.instOrderedRig`,
  `Algebra.DiscreteRig.mapHom`, `Algebra.DiscreteRig.not_zero_le_one_of_nontrivial`: discrete
  partial order wrapper equipping an arbitrary semiring with an `OrderedRig` structure.
-/

@[expose] public section

open scoped NNReal

namespace Algebra

/-! ### 1. Ordered rigs -/

/-- An *ordered rig* is a semiring `R` equipped with a partial order `≤` whose addition and
multiplication are monotone in both arguments across all elements of `R`. -/
class OrderedRig (R : Type*) [Semiring R] [PartialOrder R] : Prop where
  /-- Addition is monotone in both arguments. -/
  add_le_add_of_le : ∀ {a b c d : R}, a ≤ c → b ≤ d → a + b ≤ c + d
  /-- Multiplication is monotone in both arguments across all elements. -/
  mul_le_mul_of_le : ∀ {a b c d : R}, a ≤ c → b ≤ d → a * b ≤ c * d

/-- Explicit characterization of `Algebra.OrderedRig` by two-sided monotonicity of `+` and `*`. -/
@[simp, grind =]
theorem orderedRig_iff (R : Type*) [Semiring R] [PartialOrder R] :
    OrderedRig R ↔
      (∀ a b c d : R, a ≤ c → b ≤ d → a + b ≤ c + d) ∧
        (∀ a b c d : R, a ≤ c → b ≤ d → a * b ≤ c * d) :=
  ⟨fun h ↦ ⟨fun _ _ _ _ ↦ h.add_le_add_of_le, fun _ _ _ _ ↦ h.mul_le_mul_of_le⟩,
    fun ⟨ha, hm⟩ ↦ ⟨fun h₁ h₂ ↦ ha _ _ _ _ h₁ h₂, fun h₁ h₂ ↦ hm _ _ _ _ h₁ h₂⟩⟩

namespace OrderedRig

section Mono

variable {R : Type*} [Semiring R] [PartialOrder R] [OrderedRig R]

/-- Left addition is monotone in an ordered rig. -/
instance instAddLeftMono : AddLeftMono R :=
  ⟨fun _ _ _ hbc ↦ add_le_add_of_le le_rfl hbc⟩

/-- Right addition is monotone in an ordered rig. -/
instance instAddRightMono : AddRightMono R :=
  ⟨fun _ _ _ hbc ↦ add_le_add_of_le hbc le_rfl⟩

/-- Left multiplication is monotone on all elements in an ordered rig. -/
instance instMulLeftMono : MulLeftMono R :=
  ⟨fun _ _ _ hbc ↦ mul_le_mul_of_le le_rfl hbc⟩

/-- Right multiplication is monotone on all elements in an ordered rig. -/
instance instMulRightMono : MulRightMono R :=
  ⟨fun _ _ _ hbc ↦ mul_le_mul_of_le hbc le_rfl⟩

/-- Addition in an ordered rig is monotone in both arguments. -/
theorem add_mono {r s t u : R} (hrt : r ≤ t) (hsu : s ≤ u) : r + s ≤ t + u :=
  add_le_add_of_le hrt hsu

/-- Multiplication in an ordered rig is monotone in both arguments. -/
theorem mul_mono {r s t u : R} (hrt : r ≤ t) (hsu : s ≤ u) : r * s ≤ t * u :=
  mul_le_mul_of_le hrt hsu

/-- Natural-number scalar multiplication in an ordered rig is monotone in the right argument. -/
theorem nsmul_mono_right (n : ℕ) {r s : R} (hrs : r ≤ s) : n • r ≤ n • s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact add_mono ih hrs

/-- Natural-number powers in an ordered rig are monotone in the base. -/
theorem pow_mono_left {r s : R} (hrs : r ≤ s) : ∀ n : ℕ, r ^ n ≤ s ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_mono (pow_mono_left hrs n) hrs

end Mono

/-- Every `IsOrderedRing` in which `0 ≤ r` holds for all elements `r` is an `OrderedRig`. -/
theorem of_isOrderedRing_nonneg (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (hnonneg : ∀ r : R, 0 ≤ r) : OrderedRig R :=
  { add_le_add_of_le := fun hac hbd ↦ add_le_add hac hbd
    mul_le_mul_of_le := fun hac hbd ↦ mul_le_mul hac hbd (hnonneg _) (hnonneg _) }

end OrderedRig

/-- The semiring `(ℕ, ≤)` of natural numbers is an ordered rig. -/
instance instOrderedRigNat : OrderedRig ℕ :=
  OrderedRig.of_isOrderedRing_nonneg ℕ Nat.zero_le

/-- The semiring `(ℝ≥0, ≤)` of nonnegative real numbers is an ordered rig. -/
instance instOrderedRigNNReal : OrderedRig ℝ≥0 :=
  OrderedRig.of_isOrderedRing_nonneg ℝ≥0 fun _ ↦ zero_le

/-- The trivial one-element semiring `PUnit` is an ordered rig. -/
instance instOrderedRigPUnit : OrderedRig PUnit where
  add_le_add_of_le _ _ := (Subsingleton.elim _ _).le
  mul_le_mul_of_le _ _ := (Subsingleton.elim _ _).le

/-- The ring `(ℤ, ≤)` of integers is not an ordered rig because `-2 ≤ -1` while
`(-2) * (-1) = 2 > 1 = (-1) * (-1)`. -/
theorem not_orderedRig_int : ¬ OrderedRig ℤ := by
  rw [orderedRig_iff]
  rintro ⟨_, hmul⟩
  have hbad : ((-2 : ℤ) * (-1 : ℤ)) ≤ (-1 : ℤ) * (-1 : ℤ) :=
    hmul (-2) (-1) (-1) (-1) (by omega) le_rfl
  omega

/-- The field `(ℝ, ≤)` of real numbers is not an ordered rig because `-2 ≤ -1` while
`(-2) * (-1) = 2 > 1 = (-1) * (-1)`. -/
theorem not_orderedRig_real : ¬ OrderedRig ℝ := by
  rw [orderedRig_iff]
  rintro ⟨_, hmul⟩
  have hle : (-2 : ℝ) ≤ (-1 : ℝ) := by norm_num
  have hbad : ((-2 : ℝ) * (-1 : ℝ)) ≤ (-1 : ℝ) * (-1 : ℝ) :=
    hmul (-2) (-1) (-1) (-1) hle le_rfl
  norm_num at hbad

/-! ### 2. Ordered rig homomorphisms -/

/-- A bundled monotone rig homomorphism `R → S` between partially ordered semirings. -/
structure OrderedRigHom (R S : Type*) [Semiring R] [PartialOrder R]
    [Semiring S] [PartialOrder S] extends R →+* S where
  /-- Monotonicity with respect to the partial orders on `R` and `S`. -/
  monotone' : Monotone toRingHom

namespace OrderedRigHom

section Basic

variable {R S T U : Type*} [Semiring R] [PartialOrder R] [Semiring S] [PartialOrder S]
  [Semiring T] [PartialOrder T] [Semiring U] [PartialOrder U]

/-- Underlying function coercion for `OrderedRigHom`. -/
instance instFunLike : FunLike (OrderedRigHom R S) R S where
  coe f := f.toRingHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Semiring homomorphism class instance for `OrderedRigHom`. -/
instance instRingHomClass : RingHomClass (OrderedRigHom R S) R S where
  map_mul f := f.toRingHom.map_mul'
  map_one f := f.toRingHom.map_one'
  map_add f := f.toRingHom.map_add'
  map_zero f := f.toRingHom.map_zero'

/-- Order-preserving homomorphism class instance for `OrderedRigHom`. -/
instance instOrderHomClass : OrderHomClass (OrderedRigHom R S) R S where
  map_rel f _ _ h := f.monotone' h

@[simp]
theorem coe_mk (f : R →+* S) (hf : Monotone f) : ((⟨f, hf⟩ : OrderedRigHom R S) : R → S) = f :=
  rfl

@[simp]
theorem coe_toRingHom (f : OrderedRigHom R S) : (f.toRingHom : R → S) = f :=
  rfl

/-- Extensionality for `OrderedRigHom`. -/
@[ext]
theorem ext {f g : OrderedRigHom R S} (h : ∀ r : R, f r = g r) : f = g :=
  DFunLike.ext f g h

/-- Every `OrderedRigHom` is monotone. -/
theorem monotone (f : OrderedRigHom R S) : Monotone f :=
  f.monotone'

variable (R) in
/-- The identity ordered rig homomorphism on `R`. -/
protected def id : OrderedRigHom R R where
  toRingHom := RingHom.id R
  monotone' := monotone_id

@[simp]
theorem id_apply (r : R) : OrderedRigHom.id R r = r :=
  rfl

/-- Composition of ordered rig homomorphisms. -/
def comp (g : OrderedRigHom S T) (f : OrderedRigHom R S) : OrderedRigHom R T where
  toRingHom := g.toRingHom.comp f.toRingHom
  monotone' := g.monotone.comp f.monotone

@[simp]
theorem comp_apply (g : OrderedRigHom S T) (f : OrderedRigHom R S) (r : R) :
    g.comp f r = g (f r) :=
  rfl

/-- Associativity of composition for ordered rig homomorphisms. -/
theorem comp_assoc (h : OrderedRigHom T U) (g : OrderedRigHom S T) (f : OrderedRigHom R S) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

@[simp]
theorem id_comp (f : OrderedRigHom R S) : (OrderedRigHom.id S).comp f = f := by
  ext
  rfl

@[simp]
theorem comp_id (f : OrderedRigHom R S) : f.comp (OrderedRigHom.id R) = f := by
  ext
  rfl

variable (R) in
/-- The canonical ordered rig homomorphism `R → PUnit` into the trivial one-element rig. -/
def toPUnit : OrderedRigHom R PUnit where
  toRingHom :=
    { toFun := fun _ ↦ PUnit.unit
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  monotone' _ _ _ := le_rfl

variable (R) in
/-- `PUnit` is terminal among partially ordered semirings with `OrderedRigHom` morphisms. -/
instance instUniqueToPUnit : Unique (OrderedRigHom R PUnit) where
  default := toPUnit R
  uniq _ := ext fun _ ↦ Subsingleton.elim _ _

end Basic

end OrderedRigHom

/-! ### 3. Discrete-order rigs -/

/-- Type wrapper equipping a semiring `R` with the discrete partial order `r ≤ s ↔ r = s`, making
every semiring into an `OrderedRig`. -/
structure DiscreteRig (R : Type*) where
  /-- Wrap an element of `R` into `DiscreteRig R`. -/
  of ::
  /-- Extract the underlying element of `R`. -/
  val : R

namespace DiscreteRig

/-- Extensionality for `DiscreteRig R`. -/
@[ext]
theorem ext {R : Type*} {x y : DiscreteRig R} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

@[simp]
theorem val_of {R : Type*} (r : R) : (of r).val = r :=
  rfl

@[simp]
theorem of_val {R : Type*} (x : DiscreteRig R) : of x.val = x :=
  rfl

/-- Semiring structure on `DiscreteRig R` inherited from `R`. -/
instance instSemiring {R : Type*} [Semiring R] : Semiring (DiscreteRig R) where
  zero := of 0
  one := of 1
  add x y := of (x.val + y.val)
  mul x y := of (x.val * y.val)
  nsmul n x := of (n • x.val)
  npow n x := of (x.val ^ n)
  natCast n := of n
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  left_distrib _ _ _ := ext (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  npow_zero _ := ext (pow_zero _)
  npow_succ n x := ext (pow_succ x.val n)
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)

/-- Commutative semiring structure on `DiscreteRig R` when `R` is commutative. -/
instance instCommSemiring {R : Type*} [CommSemiring R] : CommSemiring (DiscreteRig R) where
  mul_comm _ _ := ext (mul_comm _ _)

/-- Discrete partial order `x ≤ y ↔ x = y` on `DiscreteRig R`. -/
instance instPartialOrder {R : Type*} : PartialOrder (DiscreteRig R) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Characterization of the discrete order on `DiscreteRig R` as equality. -/
@[simp, grind =]
theorem le_iff {R : Type*} {x y : DiscreteRig R} : x ≤ y ↔ x = y :=
  Iff.rfl

/-- Every semiring equipped with the discrete partial order is an `OrderedRig`. -/
instance instOrderedRig {R : Type*} [Semiring R] : OrderedRig (DiscreteRig R) := by
  rw [orderedRig_iff]
  exact ⟨by rintro a b _ _ rfl rfl; rfl, by rintro a b _ _ rfl rfl; rfl⟩

/-- Semiring isomorphism between `DiscreteRig R` and `R`. -/
def ringEquiv (R : Type*) [Semiring R] : DiscreteRig R ≃+* R where
  toFun := val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem ringEquiv_apply {R : Type*} [Semiring R] (x : DiscreteRig R) : ringEquiv R x = x.val :=
  rfl

@[simp]
theorem ringEquiv_symm_apply {R : Type*} [Semiring R] (r : R) : (ringEquiv R).symm r = of r :=
  rfl

/-- Every semiring homomorphism `f : R →+* S` lifts to an `OrderedRigHom` between discrete-order
rigs `DiscreteRig R → DiscreteRig S`. -/
def mapHom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    OrderedRigHom (DiscreteRig R) (DiscreteRig S) where
  toRingHom :=
    { toFun := fun x ↦ of (f x.val)
      map_one' := ext f.map_one
      map_mul' := fun x y ↦ ext (f.map_mul x.val y.val)
      map_zero' := ext f.map_zero
      map_add' := fun x y ↦ ext (f.map_add x.val y.val) }
  monotone' := by rintro x _ rfl; rfl

@[simp]
theorem mapHom_apply {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x : DiscreteRig R) :
    (mapHom f x).val = f x.val :=
  rfl

/-- In `DiscreteRig R` for any nontrivial semiring `R`, `0 ≤ 1` does not hold, separating
`OrderedRig` from `ZeroLEOneClass` and `IsOrderedRing`. -/
theorem not_zero_le_one_of_nontrivial (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ ((0 : DiscreteRig R) ≤ (1 : DiscreteRig R)) := by
  rw [le_iff]
  intro h
  exact zero_ne_one (congrArg val h)

end DiscreteRig

end Algebra
