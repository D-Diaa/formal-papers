module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Closure
public import Mathlib.Order.Closure

/-!
# Operator actions, distributivity mixins, and stable subset closures

This module introduces operator-group action classes without assuming any algebraic structure on the
operator set `A`, together with set-level operator invariance and iterated stable closures.

## Main declarations

* `OperatorGroup.SMulOneClass`: scalar multiplication preserving `1`.
* `OperatorGroup.MulDistribSMul`: scalar multiplication preserving `1` and distributing over `*`
  (generalizing `MulDistribMulAction` to non-monoid operator sets `A`).
* `OperatorGroup.RightDistribSMul`: pure `Prop` mixin asserting `(a₁ + a₂) • b = a₁ • b + a₂ • b`.
* `OperatorGroup.LeftDistribClass.toDistribSMul`: named conversion avoiding typeclass diamonds with
  `Semiring`.
* `OperatorGroup.ZeroSMulClass`: pure `Prop` mixin asserting `(0 : A) • b = 0`.
* `Set.IsStable`, `Set.iterSmul`, `Set.stableClosure`: operator-invariant subsets, iterated
  operator images $A^n S$, and the stable subset closure $\overline{S}$, with
  `Set.stableClosureOperator` and `Set.stableClosureGI`.
* Separating `[Nontrivial]` witnesses `OperatorGroup.exists_smulOneClass_not_mulDistribSMul`,
  `OperatorGroup.exists_mulDistribSMul_not_mulAction`,
  `OperatorGroup.exists_rightDistribSMul_not_distribSMul`, and
  `OperatorGroup.exists_zeroSMulClass_not_smulWithZero`.
-/

@[expose] public section

open Function

/-! ### `SMulOneClass` and `MulDistribSMul` -/

namespace OperatorGroup

section SMulOneClass

/-- Typeclass for scalar multiplication that preserves `1` on the right. -/
class SMulOneClass (A B : Type*) [One B] extends SMul A B where
  /-- Acting on `1` by any operator gives `1`. -/
  smul_one : ∀ a : A, a • (1 : B) = 1

scoped[OperatorGroup] attribute [simp] SMulOneClass.smul_one

variable {A B C : Type*}

section

variable [One B] [SMulOneClass A B]

lemma smul_ite_one (p : Prop) [Decidable p] (a : A) (b : B) :
    (a • if p then b else 1) = if p then a • b else 1 := by
  split_ifs <;> simp

lemma smul_eq_one_of_right (a : A) {b : B} (h : b = 1) : a • b = 1 :=
  h.symm ▸ SMulOneClass.smul_one a

variable (B) in
/-- Compose an `SMulOneClass` on the left with a map `f : C → A`. -/
abbrev SMulOneClass.compFun (f : C → A) : SMulOneClass C B where
  smul := SMul.comp.smul f
  smul_one c := SMulOneClass.smul_one (f c)

variable (B) in
/-- Each operator induces a `OneHom B B`. -/
@[simps]
def SMulOneClass.toOneHom (a : A) : OneHom B B where
  toFun := (a • ·)
  map_one' := SMulOneClass.smul_one a

end

instance Prod.smulOneClass [One B] [One C] [SMulOneClass A B] [SMulOneClass A C] :
    SMulOneClass A (B × C) where
  smul_one _ := by ext <;> exact SMulOneClass.smul_one _

instance Pi.smulOneClass {ι : Type*} {f : ι → Type*} [∀ i, One (f i)]
    [∀ i, SMulOneClass A (f i)] : SMulOneClass A (∀ i, f i) where
  smul_one _ := funext fun _ ↦ SMulOneClass.smul_one _

instance Pi.smulOneClass' {ι : Type*} {g f : ι → Type*} [∀ i, One (f i)]
    [∀ i, SMulOneClass (g i) (f i)] : SMulOneClass (∀ i, g i) (∀ i, f i) where
  smul_one _ := funext fun _ ↦ SMulOneClass.smul_one _

end SMulOneClass

end OperatorGroup

section SMulOneClassHom

open OperatorGroup
open scoped OperatorGroup

variable {A B C : Type*} [One B] [SMulOneClass A B]

/-- Pullback a `1`-preserving scalar multiplication along an injective `OneHom`. -/
protected abbrev Function.Injective.smulOneClass [One C] [SMul A C] (f : OneHom C B)
    (hf : Injective f) (smul : ∀ (a : A) (x : C), f (a • x) = a • f x) : SMulOneClass A C where
  smul_one a := hf <| by simp only [smul, map_one, SMulOneClass.smul_one]

/-- Pushforward a `1`-preserving scalar multiplication along a `OneHom`. -/
protected abbrev OneHom.smulOneClass [One C] [SMul A C] (f : OneHom B C)
    (smul : ∀ (a : A) (x : B), f (a • x) = a • f x) : SMulOneClass A C where
  smul_one a := by rw [← map_one f, ← smul, SMulOneClass.smul_one]

/-- Push forward a `1`-preserving scalar multiplication along a compatible surjection. -/
abbrev Function.Surjective.smulOneClassLeft [SMul C B] (f : A → C) (hf : Surjective f)
    (hsmul : ∀ (a : A) (x : B), f a • x = a • x) : SMulOneClass C B where
  smul_one := hf.forall.mpr fun a ↦ by rw [hsmul, SMulOneClass.smul_one]

end SMulOneClassHom

namespace OperatorGroup

section MulDistribSMul

/-- Typeclass for scalar multiplication that preserves `1` and distributes over `*` on the right.
This is `MulDistribMulAction` without the `[Monoid A]` and `MulAction` requirements. -/
@[ext]
class MulDistribSMul (A B : Type*) [MulOneClass B] extends SMulOneClass A B where
  /-- Scalar multiplication distributes across multiplication. -/
  smul_mul : ∀ (a : A) (x y : B), a • (x * y) = a • x * a • y

-- see note [lower instance priority]
instance (priority := 100) MulDistribMulAction.toMulDistribSMul
    {M N : Type*} [Monoid M] [Monoid N] [MulDistribMulAction M N] : MulDistribSMul M N where
  smul_one := MulDistribMulAction.smul_one
  smul_mul := MulDistribMulAction.smul_mul

/-- On a left-cancellative `MulOneClass` (in particular, any `Group`), `smul_mul` automatically
implies `smul_one`. -/
abbrev MulDistribSMul.ofSMulMul {A B : Type*} [MulOneClass B] [IsLeftCancelMul B] [SMul A B]
    (h : ∀ (a : A) (x y : B), a • (x * y) = a • x * a • y) : MulDistribSMul A B where
  smul_one a := by apply mul_left_cancel (a := a • (1 : B)); rw [← h, mul_one, mul_one]
  smul_mul := h

/-- On a left-cancellative `AddZeroClass` (in particular, any `AddGroup`), `smul_add` automatically
implies `smul_zero`. -/
abbrev DistribSMul.ofSMulAdd {A B : Type*} [AddZeroClass B] [IsLeftCancelAdd B] [SMul A B]
    (h : ∀ (a : A) (x y : B), a • (x + y) = a • x + a • y) : DistribSMul A B where
  smul_zero a := by apply add_left_cancel (a := a • (0 : B)); rw [← h, add_zero, add_zero]
  smul_add := h

namespace MulDistribSMul

variable {A B C : Type*}

section MulOneClass

variable [MulOneClass B] [MulDistribSMul A B]

/-- Scalar multiplication by `a : A` distributes across `*`. -/
lemma smul_mul' (a : A) (b₁ b₂ : B) : a • (b₁ * b₂) = a • b₁ * a • b₂ :=
  MulDistribSMul.smul_mul a b₁ b₂

variable (B) in
/-- Each operator `a : A` defines a monoid endomorphism `B →* B`. -/
@[simps]
def toMonoidHom (a : A) : B →* B where
  toFun := (a • ·)
  map_one' := SMulOneClass.smul_one a
  map_mul' := MulDistribSMul.smul_mul a

variable (B) in
/-- Compose a `MulDistribSMul` with a function `f : C → A` on the left. -/
abbrev compFun (f : C → A) : MulDistribSMul C B :=
  { SMulOneClass.compFun B f with smul_mul := fun c ↦ smul_mul' (f c) }

end MulOneClass

section Monoid

variable [Monoid B] [MulDistribSMul A B]

/-- Scalar multiplication commutes with natural powers. -/
lemma smul_pow' (a : A) (x : B) (n : ℕ) : a • x ^ n = (a • x) ^ n :=
  map_pow (toMonoidHom B a) x n

scoped[OperatorGroup] attribute [simp] smul_pow'

/-- Scalar multiplication distributes over `List.prod`. -/
lemma list_smul_prod' (a : A) (l : List B) : a • l.prod = (l.map (a • ·)).prod :=
  map_list_prod (toMonoidHom B a) l

end Monoid

section CommMonoid

variable [CommMonoid B] [MulDistribSMul A B]

/-- Scalar multiplication distributes over `Multiset.prod`. -/
lemma multiset_smul_prod' (a : A) (s : Multiset B) : a • s.prod = (s.map (a • ·)).prod :=
  (toMonoidHom B a).map_multiset_prod s

/-- Scalar multiplication distributes over `Finset.prod`. -/
lemma finset_smul_prod' {γ : Type*} (a : A) (f : γ → B) (s : Finset γ) :
    a • ∏ x ∈ s, f x = ∏ x ∈ s, a • f x :=
  map_prod (toMonoidHom B a) f s

/-- Scalar multiplication distributes over finite `finprod`. -/
lemma smul_finprod' {ι : Sort*} [Finite ι] (a : A) (f : ι → B) :
    a • ∏ᶠ x : ι, f x = ∏ᶠ x : ι, a • f x := by
  cases nonempty_fintype (PLift ι)
  simp only [finprod_eq_prod_plift_of_mulSupport_subset (s := Finset.univ) (by simp),
    finset_smul_prod']

end CommMonoid

section Group

variable [Group B] [MulDistribSMul A B]

/-- Scalar multiplication commutes with inversion. -/
lemma smul_inv' (a : A) (x : B) : a • x⁻¹ = (a • x)⁻¹ := map_inv (toMonoidHom B a) x

/-- Scalar multiplication commutes with division. -/
lemma smul_div' (a : A) (x y : B) : a • (x / y) = a • x / a • y := map_div (toMonoidHom B a) x y

/-- Scalar multiplication commutes with integer powers. -/
lemma smul_zpow' (a : A) (x : B) (z : ℤ) : a • x ^ z = (a • x) ^ z := map_zpow (toMonoidHom B a) x z

scoped[OperatorGroup] attribute [simp] smul_inv' smul_zpow'

end Group

end MulDistribSMul

instance Prod.mulDistribSMul {A B C : Type*} [MulOneClass B] [MulOneClass C]
    [MulDistribSMul A B] [MulDistribSMul A C] : MulDistribSMul A (B × C) where
  smul_mul _ _ _ := by ext <;> exact MulDistribSMul.smul_mul' ..

instance Pi.mulDistribSMul {A ι : Type*} {f : ι → Type*} [∀ i, MulOneClass (f i)]
    [∀ i, MulDistribSMul A (f i)] : MulDistribSMul A (∀ i, f i) where
  smul_mul _ _ _ := funext fun _ ↦ MulDistribSMul.smul_mul' ..

instance Pi.mulDistribSMul' {ι : Type*} {g f : ι → Type*} [∀ i, MulOneClass (f i)]
    [∀ i, MulDistribSMul (g i) (f i)] : MulDistribSMul (∀ i, g i) (∀ i, f i) where
  smul_mul _ _ _ := funext fun _ ↦ MulDistribSMul.smul_mul' ..

end MulDistribSMul

end OperatorGroup

section MulDistribSMulHom

open OperatorGroup
open scoped OperatorGroup

variable {A B C : Type*} [MulOneClass B] [MulDistribSMul A B]

/-- Pullback a `MulDistribSMul` along an injective monoid homomorphism. -/
protected abbrev Function.Injective.mulDistribSMul [MulOneClass C] [SMul A C] (f : C →* B)
    (hf : Injective f) (smul : ∀ (a : A) (x : C), f (a • x) = a • f x) : MulDistribSMul A C :=
  { hf.smulOneClass f.toOneHom smul with
    smul_mul := fun a x y ↦ hf <| by simp only [smul, map_mul, MulDistribSMul.smul_mul'] }

/-- Pushforward a `MulDistribSMul` along a surjective monoid homomorphism. -/
protected abbrev Function.Surjective.mulDistribSMul [MulOneClass C] [SMul A C] (f : B →* C)
    (hf : Surjective f) (smul : ∀ (a : A) (x : B), f (a • x) = a • f x) : MulDistribSMul A C :=
  { f.toOneHom.smulOneClass smul with
    smul_mul := fun a x y ↦ by
      rcases hf x with ⟨x, rfl⟩; rcases hf y with ⟨y, rfl⟩
      simp only [← smul, ← map_mul, MulDistribSMul.smul_mul'] }

/-- Push forward a `MulDistribSMul` along a compatible surjection on the scalars. -/
abbrev Function.Surjective.mulDistribSMulLeft {A' : Type*} [SMul A' B]
    (f : A → A') (hf : Surjective f) (hsmul : ∀ (a : A) (x : B), f a • x = a • x) :
    MulDistribSMul A' B :=
  { hf.smulOneClassLeft f hsmul with
    smul_mul := hf.forall.mpr fun a x y ↦ by simp only [hsmul, MulDistribSMul.smul_mul'] }

end MulDistribSMulHom

namespace OperatorGroup

/-! ### `RightDistribSMul`, `LeftDistribClass`, and `ZeroSMulClass` -/

section RightDistribSMul

/-- Pure `Prop` mixin asserting that scalar multiplication distributes over addition in the
scalar argument: `(a₁ + a₂) • b = a₁ • b + a₂ • b`. -/
@[ext]
class RightDistribSMul (A B : Type*) [Add A] [Add B] [SMul A B] : Prop where
  /-- Scalar multiplication distributes over addition of scalars. -/
  add_smul : ∀ (a₁ a₂ : A) (b : B), (a₁ + a₂) • b = a₁ • b + a₂ • b

-- see note [lower instance priority]
instance (priority := 100) Module.toRightDistribSMul
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] : RightDistribSMul R M where
  add_smul := Module.add_smul

-- see note [lower instance priority]
instance (priority := 100) RightDistribClass.toRightDistribSMul
    (R : Type*) [Mul R] [Add R] [RightDistribClass R] : RightDistribSMul R R where
  add_smul := right_distrib

/-- Construct `DistribSMul R R` from `LeftDistribClass R` and left additive cancellation
without registering a global instance diamond alongside `Semiring`/`NonUnitalNonAssocSemiring`. -/
@[instance_reducible]
def LeftDistribClass.toDistribSMul (R : Type*) [Mul R] [AddZeroClass R] [IsLeftCancelAdd R]
    [LeftDistribClass R] : DistribSMul R R :=
  DistribSMul.ofSMulAdd left_distrib

-- see note [lower instance priority]
instance (priority := 100) AddMonoid.nat_rightDistribSMul {B : Type*} [AddMonoid B] :
    RightDistribSMul ℕ B where
  add_smul a₁ a₂ b := add_nsmul b a₁ a₂

-- see note [lower instance priority]
instance (priority := 100) AddGroup.int_rightDistribSMul {B : Type*} [AddGroup B] :
    RightDistribSMul ℤ B where
  add_smul a₁ a₂ b := add_zsmul b a₁ a₂

namespace RightDistribSMul

variable {A B : Type*}

/-- Scalar multiplication distributes over addition of scalars. -/
lemma add_smul' [Add A] [Add B] [SMul A B] [RightDistribSMul A B] (a₁ a₂ : A) (b : B) :
    (a₁ + a₂) • b = a₁ • b + a₂ • b :=
  RightDistribSMul.add_smul a₁ a₂ b

/-- Under right cancellation in `B`, `0 • x = 0` follows from `RightDistribSMul`. -/
lemma zero_smul [AddZeroClass A] [AddZeroClass B] [IsRightCancelAdd B] [SMul A B]
    [RightDistribSMul A B] (x : B) : (0 : A) • x = 0 := by
  apply add_right_cancel (b := (0 : A) • x); rw [← add_smul', add_zero, zero_add]

/-- Negation on scalars pulls out of `RightDistribSMul`. -/
lemma neg_smul [AddGroup A] [AddGroup B] [SMul A B] [RightDistribSMul A B] (a : A) (x : B) :
    (-a) • x = -(a • x) :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_smul', neg_add_cancel, zero_smul]

scoped[OperatorGroup] attribute [simp] zero_smul neg_smul

/-- Subtraction on scalars distributes under `RightDistribSMul`. -/
lemma sub_smul [AddGroup A] [AddGroup B] [SMul A B] [RightDistribSMul A B]
    (a₁ a₂ : A) (x : B) : (a₁ - a₂) • x = a₁ • x - a₂ • x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_smul', neg_smul]

section AddMonoid

variable [AddMonoid A] [AddMonoid B] [SMul A B] [RightDistribSMul A B]

lemma list_sum_smul_of_zero_smul {x : B} (h0 : (0 : A) • x = 0) (l : List A) :
    l.sum • x = (l.map (· • x)).sum := by
  induction l with | nil => simpa using h0 | cons a l ih => simp [add_smul', ih]

lemma list_sum_smul [IsRightCancelAdd B] (l : List A) (x : B) :
    l.sum • x = (l.map (· • x)).sum :=
  list_sum_smul_of_zero_smul (zero_smul x) l

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid A] [AddCommMonoid B] [SMul A B] [RightDistribSMul A B]

lemma multiset_sum_smul [IsRightCancelAdd B] (s : Multiset A) (x : B) :
    s.sum • x = (s.map (· • x)).sum :=
  Quot.induction_on s fun l ↦ by simpa using list_sum_smul l x

lemma sum_smul_of_zero_smul {ι : Type*} (f : ι → A) (s : Finset ι) {x : B}
    (h0 : (0 : A) • x = 0) : (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert i s hi ih => simp [Finset.sum_insert hi, add_smul', ih]

lemma sum_smul_of_nonempty {ι : Type*} (f : ι → A) {s : Finset ι} (hs : s.Nonempty) (x : B) :
    (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih => rw [Finset.sum_cons, Finset.sum_cons, add_smul', ih]

lemma sum_smul [IsRightCancelAdd B] {ι : Type*} (f : ι → A) (s : Finset ι) (x : B) :
    (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x :=
  sum_smul_of_zero_smul f s (zero_smul x)

end AddCommMonoid

end RightDistribSMul

instance Prod.rightDistribSMul {A B C : Type*} [Add A] [Add B] [Add C]
    [SMul A B] [SMul A C] [RightDistribSMul A B] [RightDistribSMul A C] :
    RightDistribSMul A (B × C) where
  add_smul _ _ _ := by ext <;> exact RightDistribSMul.add_smul' ..

instance Pi.rightDistribSMul {A ι : Type*} {f : ι → Type*} [Add A] [∀ i, Add (f i)]
    [∀ i, SMul A (f i)] [∀ i, RightDistribSMul A (f i)] : RightDistribSMul A (∀ i, f i) where
  add_smul _ _ _ := funext fun _ ↦ RightDistribSMul.add_smul' ..

end RightDistribSMul

section ZeroSMulClass

/-- Pure `Prop` mixin asserting that scalar multiplication by `0 : A` gives `0 : B`. -/
class ZeroSMulClass (A B : Type*) [Zero A] [Zero B] [SMul A B] : Prop where
  /-- Scalar multiplication by `0` on the left produces `0`. -/
  zero_smul : ∀ b : B, (0 : A) • b = 0

scoped[OperatorGroup] attribute [simp] ZeroSMulClass.zero_smul

-- see note [lower instance priority]
instance (priority := 100) SMulWithZero.toZeroSMulClass
    {A B : Type*} [Zero A] [Zero B] [SMulWithZero A B] : ZeroSMulClass A B where
  zero_smul := _root_.zero_smul A

-- see note [lower instance priority]
instance (priority := 50) RightDistribSMul.toZeroSMulClass
    {A B : Type*} [AddZeroClass A] [AddZeroClass B] [IsRightCancelAdd B] [SMul A B]
    [RightDistribSMul A B] : ZeroSMulClass A B where
  zero_smul := RightDistribSMul.zero_smul

instance Prod.zeroSMulClass {A B C : Type*} [Zero A] [Zero B] [Zero C]
    [SMul A B] [SMul A C] [ZeroSMulClass A B] [ZeroSMulClass A C] :
    ZeroSMulClass A (B × C) where
  zero_smul _ := by ext <;> exact ZeroSMulClass.zero_smul _

instance Pi.zeroSMulClass {A ι : Type*} {f : ι → Type*} [Zero A] [∀ i, Zero (f i)]
    [∀ i, SMul A (f i)] [∀ i, ZeroSMulClass A (f i)] : ZeroSMulClass A (∀ i, f i) where
  zero_smul _ := funext fun _ ↦ ZeroSMulClass.zero_smul _

end ZeroSMulClass

end OperatorGroup

section ZeroSMulHom

open OperatorGroup
open scoped OperatorGroup

lemma Function.Injective.zeroSMulClass {A B C : Type*} [Zero A] [Zero B] [Zero C]
    [SMul A B] [SMul A C] [ZeroSMulClass A B] (f : ZeroHom C B) (hf : Injective f)
    (smul : ∀ (a : A) (x : C), f (a • x) = a • f x) : ZeroSMulClass A C where
  zero_smul x := hf <| by simp only [smul, map_zero, ZeroSMulClass.zero_smul]

lemma Function.Surjective.zeroSMulClass {A B C : Type*} [Zero A] [Zero B] [Zero C]
    [SMul A B] [SMul A C] [ZeroSMulClass A B] (f : ZeroHom B C) (hf : Surjective f)
    (smul : ∀ (a : A) (x : B), f (a • x) = a • f x) : ZeroSMulClass A C where
  zero_smul x := by rcases hf x with ⟨y, rfl⟩; rw [← smul, ZeroSMulClass.zero_smul, map_zero]

end ZeroSMulHom

/-! ### Set-level stability, iterated action, and stable closure -/

namespace Set

open OperatorGroup
open scoped OperatorGroup

/-- A subset `s : Set B` is `A`-stable if `a • b ∈ s` for all `a : A` and `b ∈ s`. -/
def IsStable (A : Type*) {B : Type*} [SMul A B] (s : Set B) : Prop :=
  ∀ ⦃a : A⦄ ⦃b : B⦄, b ∈ s → a • b ∈ s

section

variable {A B : Type*} [SMul A B]

lemma isStable_def {s : Set B} : IsStable A s ↔ ∀ a : A, ∀ b ∈ s, a • b ∈ s := Iff.rfl

lemma IsStable.smul_mem {s : Set B} (hs : IsStable A s) (a : A) {b : B} (hb : b ∈ s) :
    a • b ∈ s := hs hb

@[simp] lemma isStable_empty : IsStable A (∅ : Set B) := fun _ _ hb ↦ False.elim hb

@[simp] lemma isStable_univ : IsStable A (Set.univ : Set B) := fun _ _ _ ↦ Set.mem_univ _

lemma isStable_singleton_iff {b : B} : IsStable A ({b} : Set B) ↔ ∀ a : A, a • b = b := by
  simp [isStable_def]

lemma IsStable.inter {s t : Set B} (hs : IsStable A s) (ht : IsStable A t) :
    IsStable A (s ∩ t) := fun _ _ ⟨hbs, hbt⟩ ↦ ⟨hs hbs, ht hbt⟩

lemma IsStable.union {s t : Set B} (hs : IsStable A s) (ht : IsStable A t) :
    IsStable A (s ∪ t) := fun _ _ hb ↦ hb.elim (fun h ↦ Or.inl (hs h)) (fun h ↦ Or.inr (ht h))

lemma IsStable.sInter {S : Set (Set B)} (hS : ∀ s ∈ S, IsStable A s) : IsStable A (⋂₀ S) :=
  fun _ _ hb s hs ↦ hS s hs (hb s hs)

lemma IsStable.sUnion {S : Set (Set B)} (hS : ∀ s ∈ S, IsStable A s) : IsStable A (⋃₀ S) := by
  rintro a b ⟨s, hs, hbs⟩; exact ⟨s, hs, hS s hs hbs⟩

lemma IsStable.iInter {ι : Sort*} {s : ι → Set B} (hs : ∀ i, IsStable A (s i)) :
    IsStable A (⋂ i, s i) := fun _ _ hb ↦ Set.mem_iInter.2 fun i ↦ hs i (Set.mem_iInter.1 hb i)

lemma IsStable.iUnion {ι : Sort*} {s : ι → Set B} (hs : ∀ i, IsStable A (s i)) :
    IsStable A (⋃ i, s i) := by
  rintro a b hb; rcases Set.mem_iUnion.1 hb with ⟨i, hi⟩; exact Set.mem_iUnion.2 ⟨i, hs i hi⟩

lemma isStable_iff_image_subset {s : Set B} : IsStable A s ↔ ∀ a : A, (a • ·) '' s ⊆ s := by
  simp [isStable_def, Set.subset_def]

lemma IsStable.image_subset {s : Set B} (hs : IsStable A s) (a : A) : (a • ·) '' s ⊆ s :=
  isStable_iff_image_subset.1 hs a

/-- Interpret an `A`-stable subset of `B` as a `SubMulAction A B`. -/
def IsStable.toSubMulAction {s : Set B} (hs : IsStable A s) : SubMulAction A B where
  carrier := s
  smul_mem' a _ hx := hs (a := a) hx

@[simp] lemma IsStable.coe_toSubMulAction {s : Set B} (hs : IsStable A s) :
    (hs.toSubMulAction : Set B) = s := rfl

end

end Set

lemma SubMulAction.isStable {A B : Type*} [SMul A B] (p : SubMulAction A B) :
    Set.IsStable A (p : Set B) := fun a _ hx ↦ p.smul_mem a hx

namespace Set

open OperatorGroup
open scoped OperatorGroup

/-- Iterated operator images $A^n s$, defined recursively by $A^0 s = s$ and
$A^{n+1} s = \{a \cdot x \mid a \in A,\; x \in A^n s\}$. -/
def iterSmul (A : Type*) {B : Type*} [SMul A B] : ℕ → Set B → Set B
  | 0, s => s
  | n + 1, s => ⋃ a : A, (a • ·) '' iterSmul A n s

section

variable {A B : Type*} [SMul A B]

@[simp] lemma iterSmul_zero (s : Set B) : iterSmul A 0 s = s := rfl

@[simp] lemma iterSmul_succ (n : ℕ) (s : Set B) :
    iterSmul A (n + 1) s = ⋃ a : A, (a • ·) '' iterSmul A n s := rfl

lemma iterSmul_def (n : ℕ) (s : Set B) :
    iterSmul A (n + 1) s = { x : B | ∃ a : A, ∃ y ∈ iterSmul A n s, a • y = x } := by ext; simp

@[simp, grind =] lemma mem_iterSmul_zero {s : Set B} {x : B} :
    x ∈ iterSmul A 0 s ↔ x ∈ s := Iff.rfl

@[grind =] lemma mem_iterSmul_succ {n : ℕ} {s : Set B} {x : B} :
    x ∈ iterSmul A (n + 1) s ↔ ∃ a : A, ∃ y ∈ iterSmul A n s, a • y = x := by simp

lemma smul_mem_iterSmul_succ {n : ℕ} {s : Set B} (a : A) {x : B} (hx : x ∈ iterSmul A n s) :
    a • x ∈ iterSmul A (n + 1) s := mem_iterSmul_succ.2 ⟨a, x, hx, rfl⟩

@[gcongr] lemma iterSmul_mono (n : ℕ) {s t : Set B} (h : s ⊆ t) :
    iterSmul A n s ⊆ iterSmul A n t := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x hx; rcases mem_iterSmul_succ.1 hx with ⟨a, y, hy, rfl⟩
    exact smul_mem_iterSmul_succ a (ih hy)

lemma iterSmul_add (m n : ℕ) (s : Set B) :
    iterSmul A (m + n) s = iterSmul A m (iterSmul A n s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterSmul_succ, iterSmul_succ, ih]

@[simp] lemma iterSmul_empty (n : ℕ) : iterSmul A n (∅ : Set B) = ∅ := by
  induction n with | zero => rfl | succ n ih => simp [ih]

lemma iterSmul_union (n : ℕ) (s t : Set B) :
    iterSmul A n (s ∪ t) = iterSmul A n s ∪ iterSmul A n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x; simp only [mem_iterSmul_succ, ih, Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, y, hy | hy, rfl⟩
      exacts [Or.inl ⟨a, y, hy, rfl⟩, Or.inr ⟨a, y, hy, rfl⟩]
    · rintro (⟨a, y, hy, rfl⟩ | ⟨a, y, hy, rfl⟩)
      exacts [⟨a, y, Or.inl hy, rfl⟩, ⟨a, y, Or.inr hy, rfl⟩]

lemma iterSmul_iUnion {ι : Sort*} (n : ℕ) (s : ι → Set B) :
    iterSmul A n (⋃ i, s i) = ⋃ i, iterSmul A n (s i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x; simp only [mem_iterSmul_succ, ih, Set.mem_iUnion]
    exact ⟨by rintro ⟨a, y, ⟨i, hy⟩, rfl⟩; exact ⟨i, a, y, hy, rfl⟩,
      by rintro ⟨i, a, y, hy, rfl⟩; exact ⟨a, y, ⟨i, hy⟩, rfl⟩⟩

lemma iterSmul_subset_of_isStable {s t : Set B} (hst : s ⊆ t) (ht : IsStable A t) (n : ℕ) :
    iterSmul A n s ⊆ t := by
  induction n with
  | zero => exact hst
  | succ n ih =>
    intro x hx; rcases mem_iterSmul_succ.1 hx with ⟨a, y, hy, rfl⟩
    exact ht.smul_mem a (ih hy)

lemma IsStable.iterSmul_subset {s : Set B} (hs : IsStable A s) (n : ℕ) : iterSmul A n s ⊆ s :=
  iterSmul_subset_of_isStable Subset.rfl hs n

end

section

open scoped Pointwise

lemma iterSmul_inv {A G : Type*} [Group G] [MulDistribSMul A G] (n : ℕ) (s : Set G) :
    iterSmul A n s⁻¹ = (iterSmul A n s)⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x; simp only [mem_iterSmul_succ, Set.mem_inv, ih]
    exact ⟨by rintro ⟨a, y, hy, rfl⟩; exact ⟨a, y⁻¹, hy, MulDistribSMul.smul_inv' a y⟩,
      by rintro ⟨a, y, hy, hyx⟩
         exact ⟨a, y⁻¹, by simpa using hy, by rw [MulDistribSMul.smul_inv', hyx, inv_inv]⟩⟩

lemma iterSmul_neg {A G : Type*} [AddGroup G] [DistribSMul A G] (n : ℕ) (s : Set G) :
    iterSmul A n (-s) = -iterSmul A n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x; simp only [mem_iterSmul_succ, Set.mem_neg, ih]
    exact ⟨by rintro ⟨a, y, hy, rfl⟩; exact ⟨a, -y, hy, smul_neg a y⟩,
      by rintro ⟨a, y, hy, hyx⟩
         exact ⟨a, -y, by simpa using hy, by rw [smul_neg, hyx, neg_neg]⟩⟩

end

/-- The smallest `A`-stable subset of `B` containing `s`. -/
def stableClosure (A : Type*) {B : Type*} [SMul A B] (s : Set B) : Set B :=
  sInf { t : Set B | s ⊆ t ∧ IsStable A t }

section

variable {A B : Type*} [SMul A B]

lemma stableClosure_def (s : Set B) :
    stableClosure A s = sInf { t : Set B | s ⊆ t ∧ IsStable A t } := rfl

lemma mem_stableClosure {s : Set B} {x : B} :
    x ∈ stableClosure A s ↔ ∀ t : Set B, s ⊆ t → IsStable A t → x ∈ t := by
  simp [stableClosure_def]

@[simp] lemma subset_stableClosure (s : Set B) : s ⊆ stableClosure A s :=
  fun _ hx ↦ mem_stableClosure.2 fun _ hst _ ↦ hst hx

lemma mem_stableClosure_of_mem {s : Set B} {x : B} (hx : x ∈ s) : x ∈ stableClosure A s :=
  subset_stableClosure s hx

lemma isStable_stableClosure (s : Set B) : IsStable A (stableClosure A s) := by
  intro a x hx; rw [mem_stableClosure] at hx ⊢; exact fun t hst ht ↦ ht.smul_mem a (hx t hst ht)

lemma smul_mem_stableClosure {s : Set B} (a : A) {x : B} (hx : x ∈ stableClosure A s) :
    a • x ∈ stableClosure A s := (isStable_stableClosure s).smul_mem a hx

@[simp] lemma stableClosure_subset_iff {s t : Set B} (ht : IsStable A t) :
    stableClosure A s ⊆ t ↔ s ⊆ t :=
  ⟨fun h ↦ (subset_stableClosure s).trans h, fun hst _ hx ↦ mem_stableClosure.1 hx t hst ht⟩

lemma stableClosure_minimal {s t : Set B} (hst : s ⊆ t) (ht : IsStable A t) :
    stableClosure A s ⊆ t := (stableClosure_subset_iff ht).2 hst

@[gcongr] lemma stableClosure_mono {s t : Set B} (h : s ⊆ t) :
    stableClosure A s ⊆ stableClosure A t :=
  stableClosure_minimal (h.trans (subset_stableClosure t)) (isStable_stableClosure t)

@[simp] lemma IsStable.stableClosure_eq {s : Set B} (hs : IsStable A s) :
    stableClosure A s = s :=
  Subset.antisymm (stableClosure_minimal Subset.rfl hs) (subset_stableClosure s)

@[simp] lemma stableClosure_idem (s : Set B) :
    stableClosure A (stableClosure A s) = stableClosure A s :=
  (isStable_stableClosure s).stableClosure_eq

lemma stableClosure_empty : stableClosure A (∅ : Set B) = ∅ := isStable_empty.stableClosure_eq

lemma stableClosure_univ : stableClosure A (Set.univ : Set B) = Set.univ :=
  isStable_univ.stableClosure_eq

lemma stableClosure_union (s t : Set B) :
    stableClosure A (s ∪ t) = stableClosure A s ∪ stableClosure A t :=
  Subset.antisymm
    (stableClosure_minimal
      (Set.union_subset ((subset_stableClosure s).trans Set.subset_union_left)
        ((subset_stableClosure t).trans Set.subset_union_right))
      ((isStable_stableClosure s).union (isStable_stableClosure t)))
    (Set.union_subset (stableClosure_mono Set.subset_union_left)
      (stableClosure_mono Set.subset_union_right))

lemma stableClosure_iUnion {ι : Sort*} (s : ι → Set B) :
    stableClosure A (⋃ i, s i) = ⋃ i, stableClosure A (s i) :=
  Subset.antisymm
    (stableClosure_minimal
      (Set.iUnion_subset fun i ↦
        (subset_stableClosure (s i)).trans (Set.subset_iUnion (fun j ↦ stableClosure A (s j)) i))
      (IsStable.iUnion fun i ↦ isStable_stableClosure (s i)))
    (Set.iUnion_subset fun i ↦ stableClosure_mono (Set.subset_iUnion s i))

/-- Iterated operator description of the stable subset closure:
$\overline{S} = \bigcup_{n \in \mathbb{N}} A^n S$. -/
lemma stableClosure_eq_iUnion_iterSmul (s : Set B) :
    stableClosure A s = ⋃ n : ℕ, iterSmul A n s := by
  refine Subset.antisymm (stableClosure_minimal (fun x hx ↦ Set.mem_iUnion.2 ⟨0, hx⟩) ?_)
    (Set.iUnion_subset fun n ↦
      iterSmul_subset_of_isStable (subset_stableClosure s) (isStable_stableClosure s) n)
  intro a x hx; rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
  exact Set.mem_iUnion.2 ⟨n + 1, smul_mem_iterSmul_succ a hn⟩

@[grind =] lemma mem_stableClosure_iff_exists_iterSmul {s : Set B} {x : B} :
    x ∈ stableClosure A s ↔ ∃ n : ℕ, x ∈ iterSmul A n s := by
  rw [stableClosure_eq_iUnion_iterSmul, Set.mem_iUnion]

lemma stableClosure_nonempty_iff {s : Set B} : (stableClosure A s).Nonempty ↔ s.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨x, mem_stableClosure_of_mem hx⟩⟩
  by_contra hs; rw [Set.not_nonempty_iff_eq_empty] at hs; simp [hs] at hx

@[elab_as_elim]
lemma stableClosure_induction {s : Set B} {p : B → Prop}
    (mem : ∀ x ∈ s, p x) (smul : ∀ (a : A) {x : B}, p x → p (a • x))
    {x : B} (hx : x ∈ stableClosure A s) : p x := by
  rcases mem_stableClosure_iff_exists_iterSmul.1 hx with ⟨n, hn⟩; clear hx
  induction n generalizing x with
  | zero => exact mem x hn
  | succ n ih => rcases mem_iterSmul_succ.1 hn with ⟨a, y, hy, rfl⟩; exact smul a (ih hy)

lemma stableClosure_eq_coe_subMulActionClosure (s : Set B) :
    stableClosure A s = (SubMulAction.closure A s : Set B) :=
  Subset.antisymm (stableClosure_minimal SubMulAction.subset_closure (SubMulAction.isStable _))
    fun _ hx ↦ SubMulAction.mem_closure.1 hx (isStable_stableClosure s).toSubMulAction
      (subset_stableClosure s)

variable (A B) in
/-- `Set.stableClosure A` bundled as a `ClosureOperator` on `Set B`. -/
@[simps]
noncomputable def stableClosureOperator : ClosureOperator (Set B) where
  toFun := stableClosure A
  monotone' _ _ h := stableClosure_mono h
  le_closure' := subset_stableClosure
  idempotent' := stableClosure_idem
  IsClosed := IsStable A
  isClosed_iff := ⟨fun h ↦ h.stableClosure_eq, fun h ↦ h ▸ isStable_stableClosure _⟩

variable (A B) in
/-- Galois insertion between `Set.stableClosure A` and `{ t : Set B // IsStable A t }`. -/
noncomputable def stableClosureGI :
    GaloisInsertion (stableClosureOperator A B).toCloseds Subtype.val :=
  (stableClosureOperator A B).gi

end

end Set

/-! ### Positive and negative `[Nontrivial]` witnesses -/

namespace OperatorGroup

section Witnesses

/-- A `[Nontrivial]` `SMulOneClass` on `Multiplicative ℤ` that fails `MulDistribSMul`:
sending `1 ↦ 1` and non-identity elements to `ofAdd 1` preserves `1` but not multiplication. -/
lemma exists_smulOneClass_not_mulDistribSMul :
    ∃ inst : SMulOneClass Unit (Multiplicative ℤ),
      ¬ ∃ md : MulDistribSMul Unit (Multiplicative ℤ), md.toSMulOneClass = inst := by
  let inst : SMulOneClass Unit (Multiplicative ℤ) :=
    { smul := fun _ x ↦ if x = 1 then 1 else Multiplicative.ofAdd 1
      smul_one := fun _ ↦ ite_eq_left rfl }
  refine ⟨inst, fun ⟨md, hmd⟩ ↦ ?_⟩
  have hsmul : ∀ (a : Unit) (x : Multiplicative ℤ),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ md.toSMul) a x =
        if x = 1 then 1 else Multiplicative.ofAdd 1 := fun a x ↦ by rw [hmd]; rfl
  have heq := @MulDistribSMul.smul_mul Unit (Multiplicative ℤ) _ md ()
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (-1))
  simp only [hsmul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, ↓reduceIte] at heq
  have h1 : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ 1 :=
    fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)
  have hneg1 : (Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) ≠ 1 :=
    fun h ↦ (by decide : (-1 : ℤ) ≠ 0) (Multiplicative.ofAdd.injective h)
  simp only [h1, hneg1, ↓reduceIte, ← ofAdd_add] at heq
  exact (by decide : (0 : ℤ) ≠ 1 + 1) (Multiplicative.ofAdd.injective heq)

/-- A `[Nontrivial]` `MulDistribSMul` on `Multiplicative ℤ` by `ℕ` (`n • x = x ^ 2`) that is
not a `MulAction` (hence not a `MulDistribMulAction`), because `1 • x = x ^ 2 ≠ x`. -/
lemma exists_mulDistribSMul_not_mulAction :
    ∃ inst : MulDistribSMul ℕ (Multiplicative ℤ),
      ¬ ∃ ma : MulAction ℕ (Multiplicative ℤ), ma.toSMul = inst.toSMul := by
  let inst : MulDistribSMul ℕ (Multiplicative ℤ) :=
    { smul := fun _ x ↦ x ^ (2 : ℕ), smul_one := fun _ ↦ one_pow 2,
      smul_mul := fun _ x y ↦ mul_pow x y 2 }
  refine ⟨inst, fun ⟨ma, hma⟩ ↦ ?_⟩
  have h1 : @HSMul.hSMul _ _ _ (@instHSMul _ _ ma.toSMul) (1 : ℕ) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd 1 := @one_smul ℕ (Multiplicative ℤ) _ ma (Multiplicative.ofAdd 1)
  have h2 : @HSMul.hSMul _ _ _ (@instHSMul _ _ ma.toSMul) (1 : ℕ) (Multiplicative.ofAdd 1) =
      (Multiplicative.ofAdd 1) ^ (2 : ℕ) := by rw [hma]; rfl
  rw [h2, ← ofAdd_nsmul] at h1
  exact (by decide : (2 • (1 : ℤ)) ≠ 1) (Multiplicative.ofAdd.injective h1)

/-- A `[Nontrivial]` `RightDistribSMul` on `ℤ` (`a • x = a`) that fails `DistribSMul` (and hence
`Module`). -/
lemma exists_rightDistribSMul_not_distribSMul :
    ∃ s : SMul ℤ ℤ, @RightDistribSMul ℤ ℤ _ _ s ∧
      ¬ ∃ ds : DistribSMul ℤ ℤ, ds.toSMul = s := by
  let s : SMul ℤ ℤ := ⟨fun a _ ↦ a⟩
  refine ⟨s, ⟨fun _ _ _ ↦ rfl⟩, fun ⟨ds, hds⟩ ↦ ?_⟩
  have h0 : @HSMul.hSMul _ _ _ (@instHSMul _ _ ds.toSMul) (1 : ℤ) (0 : ℤ) = 0 :=
    @smul_zero ℤ ℤ _ ds.toSMulZeroClass 1
  have h1 : @HSMul.hSMul _ _ _ (@instHSMul _ _ ds.toSMul) (1 : ℤ) (0 : ℤ) = 1 := by rw [hds]; rfl
  exact one_ne_zero (h1.symm.trans h0)

/-- A `[Nontrivial]` `ZeroSMulClass` on `ℤ` (`a • x = if a = 0 then 0 else 1`) that fails
`SMulWithZero` (because `1 • 0 = 1 ≠ 0`). -/
lemma exists_zeroSMulClass_not_smulWithZero :
    ∃ s : SMul ℤ ℤ, @ZeroSMulClass ℤ ℤ _ _ s ∧
      ¬ ∃ sw : SMulWithZero ℤ ℤ, sw.toSMul = s := by
  let s : SMul ℤ ℤ := ⟨fun a _ ↦ if a = 0 then 0 else 1⟩
  refine ⟨s, ⟨fun _ ↦ ite_eq_left rfl⟩, fun ⟨sw, hsw⟩ ↦ ?_⟩
  have h0 : @HSMul.hSMul _ _ _ (@instHSMul _ _ sw.toSMul) (1 : ℤ) (0 : ℤ) = 0 :=
    @smul_zero ℤ ℤ _ sw.toSMulZeroClass 1
  have h1 : @HSMul.hSMul _ _ _ (@instHSMul _ _ sw.toSMul) (1 : ℤ) (0 : ℤ) = 1 := by
    rw [hsw]; exact ite_eq_right one_ne_zero
  exact one_ne_zero (h1.symm.trans h0)

end Witnesses

end OperatorGroup
