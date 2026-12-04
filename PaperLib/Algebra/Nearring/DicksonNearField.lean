module

public import PaperLib.Algebra.Nearring.DicksonPair
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Dickson Left Near-Fields

Algebraic theory of Dickson's finite coupled left near-fields `Nearring.DicksonNearField`:

1. The coupled structure `Nearring.DicksonNearField F hqn hcard χ`, equipped with `AddCommGroup`,
   `GroupWithZero` (hence `MonoidWithZero`, `MulZeroClass`, `Nontrivial`, and two-sided
   multiplicative inverses `mul_inv_cancel₀` and `inv_mul_cancel₀`), `LeftDistribClass`,
   `Fintype` / `Finite`, left Noetherianity (`WellFoundedGT` and chain stabilization on
   left-closed additive subgroups), and left $s$-unitality (`∀ x, ∃ a, a * x = x`).
2. Specialization to `n = 1` recovering the field `F` (`RightDistribClass`), alongside concrete
   separating witnesses: `(q, n) = (3, 2)` on `GaloisField 3 2` with the quadratic character
   (`Nearring.not_rightDistribClass_dicksonNearField_three_two`), and `(q, n) = (2, 1)` on `ZMod 2`
   (`Nearring.rightDistribClass_dicksonNearField_two_one`).

## Main declarations
- `Nearring.DicksonNearField`, `Nearring.DicksonNearField.equiv`,
  `Nearring.DicksonNearField.addEquiv`, `Nearring.DicksonNearField.couplingExp`: coupled carrier,
  equivalences with `F`, and coupling exponent.
- `Nearring.DicksonNearField.instAddCommGroup`, `Nearring.DicksonNearField.instLeftDistribClass`,
  `Nearring.DicksonNearField.instMonoidWithZero`, `Nearring.DicksonNearField.instGroupWithZero`,
  `Nearring.DicksonNearField.wellFoundedGT_leftClosedAddSubgroup`,
  `Nearring.DicksonNearField.leftClosedAddSubgroup_chain_stabilizes`,
  `Nearring.DicksonNearField.exists_mul_eq_self`,
  `Nearring.DicksonNearField.rightDistribClass_of_eq_one`: algebraic structure, two-sided inverses,
  left Noetherianity, left $s$-unitality, and field specialization.
- `Nearring.galoisField_three_two_card`, `Nearring.galoisFieldThreeTwoChar`,
  `Nearring.not_rightDistribClass_dicksonNearField_three_two`,
  `Nearring.rightDistribClass_dicksonNearField_two_one`: concrete non-right-distributive and
  right-distributive witnesses.
-/

@[expose] public section

namespace Nearring

section DicksonNearField

/-- The Dickson left near-field `DicksonNearField F hqn hcard χ` associated to a finite field `F`
of cardinality `q ^ n` for a Dickson pair `(q, n)` and a character
`χ : Fˣ →* Multiplicative (ZMod n)`. Addition agrees with `F`, while multiplication satisfies
`0 * b = 0` and `a * b = a * b ^ (q ^ r(a))` for `a ≠ 0`, where `r(a) : Fin n` is uniquely
determined by `dicksonExp q r(a).val ≡ Multiplicative.toAdd (χ a) [MOD n]`. -/
@[ext]
structure DicksonNearField (F : Type*) [Field F] [Fintype F] {q n : ℕ}
    (hqn : IsDicksonPair q n) (hcard : Fintype.card F = q ^ n)
    (χ : Fˣ →* Multiplicative (ZMod n)) where
  /-- Wraps a field element `x : F` into `DicksonNearField F hqn hcard χ`. -/
  ofField ::
  /-- The underlying element of the finite field `F`. -/
  toField : F

namespace DicksonNearField

/-- Canonical bijection between `DicksonNearField F hqn hcard χ` and the underlying field `F`. -/
def equiv (F : Type*) [Field F] [Fintype F] {q n : ℕ} (hqn : IsDicksonPair q n)
    (hcard : Fintype.card F = q ^ n) (χ : Fˣ →* Multiplicative (ZMod n)) :
    DicksonNearField F hqn hcard χ ≃ F where
  toFun := toField
  invFun := ofField
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `Nearring.DicksonNearField.equiv`. -/
theorem equiv_def (F : Type*) [Field F] [Fintype F] {q n : ℕ} (hqn : IsDicksonPair q n)
    (hcard : Fintype.card F = q ^ n) (χ : Fˣ →* Multiplicative (ZMod n)) :
    equiv F hqn hcard χ =
      { toFun := toField, invFun := ofField, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :=
  rfl

section CarrierAndAdditive

variable {F : Type*} [Field F] [Fintype F] {q n : ℕ}
  {hqn : IsDicksonPair q n} {hcard : Fintype.card F = q ^ n}
  {χ : Fˣ →* Multiplicative (ZMod n)}

@[simp, grind =]
theorem ofField_toField (a : DicksonNearField F hqn hcard χ) :
    ofField a.toField = a := rfl

@[simp]
theorem toField_ofField (x : F) :
    (ofField (hqn := hqn) (hcard := hcard) (χ := χ) x).toField = x := rfl

/-- `ofField` is injective. -/
theorem ofField_injective :
    Function.Injective (ofField (F := F) (hqn := hqn) (hcard := hcard) (χ := χ)) :=
  Function.LeftInverse.injective toField_ofField

/-- `toField` is injective. -/
theorem toField_injective :
    Function.Injective (toField (F := F) (hqn := hqn) (hcard := hcard) (χ := χ)) :=
  Function.LeftInverse.injective ofField_toField

@[simp, grind =]
theorem equiv_apply (a : DicksonNearField F hqn hcard χ) :
    equiv F hqn hcard χ a = a.toField := rfl

@[simp, grind =]
theorem equiv_symm_apply (x : F) :
    (equiv F hqn hcard χ).symm x = ofField x := rfl

/-- `DicksonNearField F hqn hcard χ` inherits nontriviality from the field `F`. -/
instance instNontrivial : Nontrivial (DicksonNearField F hqn hcard χ) :=
  (equiv F hqn hcard χ).nontrivial

/-- `DicksonNearField F hqn hcard χ` inherits `Fintype` from the finite field `F`. -/
noncomputable instance instFintype : Fintype (DicksonNearField F hqn hcard χ) :=
  Fintype.ofEquiv F (equiv F hqn hcard χ).symm

/-- `DicksonNearField F hqn hcard χ` has cardinality `q ^ n`. -/
@[simp]
theorem card_eq : Fintype.card (DicksonNearField F hqn hcard χ) = q ^ n := by
  rw [Fintype.card_congr (equiv F hqn hcard χ), hcard]

/-- `DicksonNearField F hqn hcard χ` inherits `0` from `F`. -/
instance instZero : Zero (DicksonNearField F hqn hcard χ) := ⟨⟨0⟩⟩

/-- `DicksonNearField F hqn hcard χ` inherits addition from `F`. -/
instance instAdd : Add (DicksonNearField F hqn hcard χ) := ⟨fun a b ↦ ⟨a.toField + b.toField⟩⟩

/-- `DicksonNearField F hqn hcard χ` inherits negation from `F`. -/
instance instNeg : Neg (DicksonNearField F hqn hcard χ) := ⟨fun a ↦ ⟨-a.toField⟩⟩

/-- `DicksonNearField F hqn hcard χ` inherits subtraction from `F`. -/
instance instSub : Sub (DicksonNearField F hqn hcard χ) := ⟨fun a b ↦ ⟨a.toField - b.toField⟩⟩

/-- `DicksonNearField F hqn hcard χ` inherits `AddMonoid` from `F`. -/
instance instAddMonoid : AddMonoid (DicksonNearField F hqn hcard χ) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul m a := ⟨m • a.toField⟩
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ m a := by ext; exact succ_nsmul _ _

/-- `DicksonNearField F hqn hcard χ` inherits `AddCommMonoid` from `F`. -/
instance instAddCommMonoid : AddCommMonoid (DicksonNearField F hqn hcard χ) where
  toAddMonoid := instAddMonoid
  add_comm a b := by ext; exact add_comm _ _

/-- `DicksonNearField F hqn hcard χ` inherits `AddGroup` from `F`. -/
instance instAddGroup : AddGroup (DicksonNearField F hqn hcard χ) where
  toAddMonoid := instAddMonoid
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul k a := ⟨k • a.toField⟩
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' m a := by ext; exact SubNegMonoid.zsmul_succ' m a.toField
  zsmul_neg' m a := by ext; exact SubNegMonoid.zsmul_neg' m a.toField

/-- `DicksonNearField F hqn hcard χ` inherits `AddCommGroup` from `F`. -/
instance instAddCommGroup : AddCommGroup (DicksonNearField F hqn hcard χ) where
  toAddGroup := instAddGroup
  add_comm a b := by ext; exact add_comm _ _

@[simp, grind =]
theorem toField_zero : (0 : DicksonNearField F hqn hcard χ).toField = 0 := rfl

@[simp, grind =]
theorem ofField_zero :
    ofField (hqn := hqn) (hcard := hcard) (χ := χ) (0 : F) = 0 := rfl

@[simp, grind =]
theorem toField_add (a b : DicksonNearField F hqn hcard χ) :
    (a + b).toField = a.toField + b.toField := rfl

@[simp, grind =]
theorem ofField_add (x y : F) :
    ofField (hqn := hqn) (hcard := hcard) (χ := χ) (x + y) = ofField x + ofField y := rfl

@[simp, grind =]
theorem toField_neg (a : DicksonNearField F hqn hcard χ) : (-a).toField = -a.toField := rfl

@[simp, grind =]
theorem ofField_neg (x : F) :
    ofField (hqn := hqn) (hcard := hcard) (χ := χ) (-x) = -ofField x := rfl

@[simp, grind =]
theorem toField_sub (a b : DicksonNearField F hqn hcard χ) :
    (a - b).toField = a.toField - b.toField := rfl

@[simp, grind =]
theorem ofField_sub (x y : F) :
    ofField (hqn := hqn) (hcard := hcard) (χ := χ) (x - y) = ofField x - ofField y := rfl

@[simp, grind =]
theorem toField_nsmul (m : ℕ) (a : DicksonNearField F hqn hcard χ) :
    (m • a).toField = m • a.toField := rfl

@[simp, grind =]
theorem toField_zsmul (k : ℤ) (a : DicksonNearField F hqn hcard χ) :
    (k • a).toField = k • a.toField := rfl

@[simp]
theorem toField_eq_zero_iff {a : DicksonNearField F hqn hcard χ} :
    a.toField = 0 ↔ a = 0 :=
  ⟨fun h ↦ by ext; exact h, fun h ↦ h ▸ rfl⟩

@[simp]
theorem ofField_eq_zero_iff {x : F} :
    ofField (hqn := hqn) (hcard := hcard) (χ := χ) x = 0 ↔ x = 0 :=
  ⟨fun h ↦ congrArg toField h, fun h ↦ h ▸ rfl⟩

end CarrierAndAdditive

/-- Canonical additive group isomorphism `DicksonNearField F hqn hcard χ ≃+ F`. -/
def addEquiv (F : Type*) [Field F] [Fintype F] {q n : ℕ} (hqn : IsDicksonPair q n)
    (hcard : Fintype.card F = q ^ n) (χ : Fˣ →* Multiplicative (ZMod n)) :
    DicksonNearField F hqn hcard χ ≃+ F where
  toEquiv := equiv F hqn hcard χ
  map_add' _ _ := rfl

/-- Definitional formula for `Nearring.DicksonNearField.addEquiv`. -/
theorem addEquiv_def (F : Type*) [Field F] [Fintype F] {q n : ℕ} (hqn : IsDicksonPair q n)
    (hcard : Fintype.card F = q ^ n) (χ : Fˣ →* Multiplicative (ZMod n)) :
    addEquiv F hqn hcard χ = { toEquiv := equiv F hqn hcard χ, map_add' := fun _ _ ↦ rfl } :=
  rfl

@[simp, grind =]
theorem addEquiv_apply {F : Type*} [Field F] [Fintype F] {q n : ℕ}
    {hqn : IsDicksonPair q n} {hcard : Fintype.card F = q ^ n}
    {χ : Fˣ →* Multiplicative (ZMod n)} (a : DicksonNearField F hqn hcard χ) :
    addEquiv F hqn hcard χ a = a.toField := rfl

@[simp, grind =]
theorem addEquiv_symm_apply {F : Type*} [Field F] [Fintype F] {q n : ℕ}
    {hqn : IsDicksonPair q n} {hcard : Fintype.card F = q ^ n}
    {χ : Fˣ →* Multiplicative (ZMod n)} (x : F) :
    (addEquiv F hqn hcard χ).symm x = ofField x := rfl

section CouplingExponent

variable {F : Type*} [Monoid F] {q n : ℕ}

/-- The Dickson coupling exponent `r(u) : Fin n` associated to a unit `u : Fˣ`, uniquely
characterized by
`(dicksonExp q (couplingExp hqn χ u).val : ZMod n) = Multiplicative.toAdd (χ u)`. -/
noncomputable def couplingExp (hqn : IsDicksonPair q n) (χ : Fˣ →* Multiplicative (ZMod n))
    (u : Fˣ) : Fin n :=
  dicksonLog q n hqn (Multiplicative.toAdd (χ u))

/-- Definitional formula for `Nearring.DicksonNearField.couplingExp`. -/
theorem couplingExp_def (hqn : IsDicksonPair q n) (χ : Fˣ →* Multiplicative (ZMod n)) (u : Fˣ) :
    couplingExp hqn χ u = dicksonLog q n hqn (Multiplicative.toAdd (χ u)) :=
  rfl

/-- Evaluating `dicksonExp q` at `couplingExp hqn χ u` recovers `Multiplicative.toAdd (χ u)`. -/
@[simp, grind =]
theorem dicksonExp_couplingExp (hqn : IsDicksonPair q n) (χ : Fˣ →* Multiplicative (ZMod n))
    (u : Fˣ) : (dicksonExp q (couplingExp hqn χ u).val : ZMod n) = Multiplicative.toAdd (χ u) :=
  dicksonExp_dicksonLog q n hqn _

/-- The coupling exponent of `1 : Fˣ` has value `0`. -/
theorem couplingExp_one_val (hqn : IsDicksonPair q n) (χ : Fˣ →* Multiplicative (ZMod n)) :
    (couplingExp hqn χ 1).val = 0 := by
  rw [couplingExp_def, map_one, toAdd_one, dicksonLog_zero_val hqn]

/-- The coupling exponent of `1 : Fˣ` is `0 : Fin n`. -/
@[simp, grind =]
theorem couplingExp_one (hqn : IsDicksonPair q n) [NeZero n]
    (χ : Fˣ →* Multiplicative (ZMod n)) :
    couplingExp hqn χ 1 = 0 :=
  Fin.ext (couplingExp_one_val hqn χ)

/-- Under a character `χ : Fˣ →* Multiplicative (ZMod n)`, `χ (u ^ k)` acts as multiplication
by `(k : ZMod n)` in `ZMod n`. -/
private lemma toAdd_chi_pow (χ : Fˣ →* Multiplicative (ZMod n)) (u : Fˣ) (k : ℕ) :
    Multiplicative.toAdd (χ (u ^ k)) = (k : ZMod n) * Multiplicative.toAdd (χ u) := by
  rw [map_pow, toAdd_pow, nsmul_eq_mul]

/-- The coupling exponent of `u * v ^ (q ^ r(u))` equals `r(u) + r(v)` in `Fin n`. -/
theorem couplingExp_mul_pow (hqn : IsDicksonPair q n)
    (χ : Fˣ →* Multiplicative (ZMod n)) (u v : Fˣ) :
    couplingExp hqn χ (u * v ^ (q ^ (couplingExp hqn χ u).val)) =
      couplingExp hqn χ u + couplingExp hqn χ v := by
  rw [couplingExp_def, map_mul, toAdd_mul, toAdd_chi_pow, Nat.cast_pow]
  exact dicksonLog_add_mul_pow hqn _ _

/-- The coupling exponent of `(u⁻¹) ^ (q ^ (n - r(u)))` equals `-r(u)` in `Fin n`. -/
theorem couplingExp_inv_pow (hqn : IsDicksonPair q n) [NeZero n]
    (χ : Fˣ →* Multiplicative (ZMod n)) (u : Fˣ) :
    couplingExp hqn χ ((u⁻¹) ^ (q ^ (n - (couplingExp hqn χ u).val))) =
      -(couplingExp hqn χ u) := by
  rw [couplingExp_def, toAdd_chi_pow, map_inv, toAdd_inv, Nat.cast_pow, mul_neg]
  exact dicksonLog_neg_mul_pow hqn _

end CouplingExponent

section MultiplicationAndInverses

variable {F : Type*} [Field F] [Fintype F] {q n : ℕ}
  {hqn : IsDicksonPair q n} {hcard : Fintype.card F = q ^ n}
  {χ : Fˣ →* Multiplicative (ZMod n)}

/-- Multiplicative identity element `1 : DicksonNearField F hqn hcard χ`. -/
instance instOne : One (DicksonNearField F hqn hcard χ) := ⟨⟨1⟩⟩

@[simp, grind =]
theorem toField_one : (1 : DicksonNearField F hqn hcard χ).toField = 1 := rfl

@[simp, grind =]
theorem ofField_one :
    ofField (hqn := hqn) (hcard := hcard) (χ := χ) (1 : F) = 1 := rfl

/-- Dickson coupled multiplication on `DicksonNearField F hqn hcard χ`. -/
noncomputable instance instMul : Mul (DicksonNearField F hqn hcard χ) where
  mul a b := by
    classical
    exact ⟨if ha : a.toField = 0 then 0
      else a.toField * b.toField ^ (q ^ (couplingExp hqn χ (Units.mk0 a.toField ha)).val)⟩

/-- Dickson coupled inverse on `DicksonNearField F hqn hcard χ`, sending `0` to `0` and
`u : Fˣ` to `(u⁻¹) ^ (q ^ (n - couplingExp hqn χ u))`. -/
noncomputable instance instInv : Inv (DicksonNearField F hqn hcard χ) where
  inv a := by
    classical
    exact ⟨if ha : a.toField = 0 then 0
      else (a.toField⁻¹) ^ (q ^ (n - (couplingExp hqn χ (Units.mk0 a.toField ha)).val))⟩

/-- Division on `DicksonNearField F hqn hcard χ`, defined as `a * b⁻¹`. -/
noncomputable instance instDiv : Div (DicksonNearField F hqn hcard χ) where
  div a b := a * b⁻¹

/-- Underlying field formula for multiplication by a nonzero unit `u : Fˣ`. -/
@[simp, grind =]
theorem toField_mul_units (u : Fˣ) (b : DicksonNearField F hqn hcard χ) :
    (ofField (hqn := hqn) (hcard := hcard) (χ := χ) (u : F) * b).toField =
      (u : F) * b.toField ^ (q ^ (couplingExp hqn χ u).val) := by
  classical
  change (if ha : (u : F) = 0 then 0 else _) = _
  simp [u.ne_zero]

/-- Underlying field formula for multiplication when the left factor is nonzero. -/
theorem toField_mul_of_ne_zero {a b : DicksonNearField F hqn hcard χ} (ha : a ≠ 0) :
    (a * b).toField =
      a.toField *
        b.toField ^ (q ^ (couplingExp hqn χ (Units.mk0 a.toField (by simp [ha]))).val) := by
  have ha' : a.toField ≠ 0 := by simp [ha]
  simpa using toField_mul_units (Units.mk0 a.toField ha') b

/-- Underlying field formula for inversion of a nonzero unit `u : Fˣ`. -/
@[simp, grind =]
theorem toField_inv_units (u : Fˣ) :
    (ofField (hqn := hqn) (hcard := hcard) (χ := χ) (u : F))⁻¹.toField =
      ((u⁻¹ : Fˣ) : F) ^ (q ^ (n - (couplingExp hqn χ u).val)) := by
  classical
  change (if ha : (u : F) = 0 then 0 else _) = _
  simp [u.ne_zero]

private lemma zero_mul_aux (b : DicksonNearField F hqn hcard χ) :
    (0 : DicksonNearField F hqn hcard χ) * b = 0 := by
  classical
  ext
  change (if ha : (0 : F) = 0 then 0 else _) = 0
  simp

private lemma mul_zero_aux (a : DicksonNearField F hqn hcard χ) :
    a * (0 : DicksonNearField F hqn hcard χ) = 0 := by
  classical
  ext
  by_cases ha : a = 0
  · subst ha
    change (if h : (0 : F) = 0 then 0 else _) = 0
    simp
  · rw [toField_mul_of_ne_zero ha, toField_zero,
      zero_pow (pow_ne_zero _ (by have := hqn.two_le; omega)), mul_zero]

/-- `DicksonNearField F hqn hcard χ` is an associative, unital `MonoidWithZero`. -/
noncomputable instance instMonoidWithZero : MonoidWithZero (DicksonNearField F hqn hcard χ) where
  zero_mul b := by exact zero_mul_aux b
  mul_zero a := by exact mul_zero_aux a
  mul_assoc a b c := by
    have hne : NeZero n := hqn.neZero
    by_cases ha : a = 0
    · subst ha; simp [zero_mul_aux]
    · by_cases hb : b = 0
      · subst hb; simp [zero_mul_aux, mul_zero_aux]
      · let u : Fˣ := Units.mk0 a.toField (by simp [ha])
        let v : Fˣ := Units.mk0 b.toField (by simp [hb])
        have hau : a = ofField (u : F) := by ext; rfl
        have hbv : b = ofField (v : F) := by ext; rfl
        rw [hau, hbv]
        ext
        have hmul_eq : ofField (hqn := hqn) (hcard := hcard) (χ := χ) (u : F) * ofField (v : F) =
            ofField ((u * v ^ (q ^ (couplingExp hqn χ u).val) : Fˣ) : F) := by
          ext
          rw [toField_mul_units, toField_ofField, toField_ofField]
          push_cast
          rfl
        rw [hmul_eq, toField_mul_units, toField_mul_units, toField_mul_units,
          couplingExp_mul_pow hqn χ u v, Fin.val_add, pow_pow_mod_eq_pow_pow hcard]
        push_cast [mul_pow, ← pow_mul, ← pow_add]
        ring
  one_mul b := by
    ext
    have h1 : (1 : DicksonNearField F hqn hcard χ) = ofField ((1 : Fˣ) : F) := rfl
    rw [h1, toField_mul_units, couplingExp_one_val hqn χ, pow_zero, pow_one, Units.val_one,
      one_mul]
  mul_one a := by
    by_cases ha : a = 0
    · subst ha; exact zero_mul_aux 1
    · let u : Fˣ := Units.mk0 a.toField (by simp [ha])
      have hau : a = ofField (u : F) := by ext; rfl
      rw [hau]
      ext
      rw [← ofField_one, toField_mul_units, toField_ofField, one_pow, mul_one]

/-- `DicksonNearField F hqn hcard χ` is left distributive: `a * (b + c) = a * b + a * c`. -/
instance instLeftDistribClass : LeftDistribClass (DicksonNearField F hqn hcard χ) where
  left_distrib a b c := by
    by_cases ha : a = 0
    · simp [ha]
    · ext
      rw [toField_add, toField_mul_of_ne_zero ha, toField_mul_of_ne_zero ha,
        toField_mul_of_ne_zero ha, toField_add,
        add_pow_pow_of_card_eq hqn.one_le hcard, mul_add]

/-- Every nonzero element `a` of `DicksonNearField F hqn hcard χ` satisfies `a * a⁻¹ = 1`. -/
protected theorem mul_inv_cancel₀ {a : DicksonNearField F hqn hcard χ} (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  let u : Fˣ := Units.mk0 a.toField (by simp [ha])
  have hau : a = ofField (u : F) := by ext; rfl
  have hinv : a⁻¹ = ofField (((u⁻¹ : Fˣ) : F) ^ (q ^ (n - (couplingExp hqn χ u).val))) := by
    ext
    rw [hau, toField_inv_units]
  rw [hinv, hau]
  ext
  rw [toField_mul_units, toField_ofField, ← pow_mul, ← pow_add,
    add_comm (n - (couplingExp hqn χ u).val),
    Nat.add_sub_of_le (couplingExp hqn χ u).isLt.le,
    pow_pow_card_eq_self hcard, Units.mul_inv, toField_one]

/-- Every nonzero element `a` of `DicksonNearField F hqn hcard χ` satisfies `a⁻¹ * a = 1`. -/
protected theorem inv_mul_cancel₀ {a : DicksonNearField F hqn hcard χ} (ha : a ≠ 0) :
    a⁻¹ * a = 1 := by
  have hne : NeZero n := hqn.neZero
  let u : Fˣ := Units.mk0 a.toField (by simp [ha])
  have hau : a = ofField (u : F) := by ext; rfl
  let w : Fˣ := (u⁻¹) ^ (q ^ (n - (couplingExp hqn χ u).val))
  have hinv : a⁻¹ = ofField (w : F) := by
    ext
    rw [hau, toField_inv_units]
    simp [w]
  rw [hinv, hau]
  ext
  rw [toField_mul_units, toField_ofField]
  have hcw : (couplingExp hqn χ w).val = (-(couplingExp hqn χ u)).val := by
    dsimp [w]
    rw [couplingExp_inv_pow hqn χ u]
  have hpow_w : ∀ y : F, y ^ (q ^ (couplingExp hqn χ w).val) =
      y ^ (q ^ (n - (couplingExp hqn χ u).val)) := by
    intro y
    rw [hcw]
    by_cases hr0 : (couplingExp hqn χ u).val = 0
    · have hr : couplingExp hqn χ u = 0 := Fin.ext hr0
      rw [hr, neg_zero, Fin.val_zero, tsub_zero, pow_pow_card_eq_self hcard, pow_zero, pow_one]
    · rw [Fin.val_neg', Nat.mod_eq_of_lt (Nat.sub_lt hqn.pos (Nat.pos_of_ne_zero hr0))]
  rw [hpow_w, show (w : F) = ((u⁻¹ : Fˣ) : F) ^ (q ^ (n - (couplingExp hqn χ u).val)) by simp [w],
    ← mul_pow, Units.inv_mul, one_pow, toField_one]

/-- `DicksonNearField F hqn hcard χ` is a `GroupWithZero` (an associative, unital monoid with
zero in which every nonzero element has a two-sided multiplicative inverse). -/
noncomputable instance instGroupWithZero : GroupWithZero (DicksonNearField F hqn hcard χ) where
  toMonoidWithZero := instMonoidWithZero
  inv := Inv.inv
  div := Div.div
  div_eq_mul_inv _ _ := rfl
  inv_zero := by
    classical
    ext
    change (if ha : (0 : F) = 0 then 0 else _) = 0
    simp
  mul_inv_cancel _ ha := DicksonNearField.mul_inv_cancel₀ ha

end MultiplicationAndInverses

section NoetherianAndSUnital

variable {F : Type*} [Field F] [Fintype F] {q n : ℕ}
  {hqn : IsDicksonPair q n} {hcard : Fintype.card F = q ^ n}
  {χ : Fˣ →* Multiplicative (ZMod n)}

/-- `AddSubgroup (DicksonNearField F hqn hcard χ)` is finite, hence the poset of left-closed
additive subgroups satisfies `WellFoundedGT` (left Noetherianity / ACC). -/
theorem wellFoundedGT_leftClosedAddSubgroup :
    WellFoundedGT {H : AddSubgroup (DicksonNearField F hqn hcard χ) //
      ∀ r x : DicksonNearField F hqn hcard χ, x ∈ H → r * x ∈ H} := by
  have : Finite (AddSubgroup (DicksonNearField F hqn hcard χ)) :=
    Finite.of_injective _ SetLike.coe_injective
  infer_instance

/-- Every ascending chain of left-closed additive subgroups of `DicksonNearField F hqn hcard χ`
stabilizes. -/
theorem leftClosedAddSubgroup_chain_stabilizes
    (H : ℕ →o {H : AddSubgroup (DicksonNearField F hqn hcard χ) //
      ∀ r x : DicksonNearField F hqn hcard χ, x ∈ H → r * x ∈ H}) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → H N = H m :=
  have := wellFoundedGT_leftClosedAddSubgroup (F := F) (hqn := hqn) (hcard := hcard) (χ := χ)
  WellFoundedGT.monotone_chain_condition H

/-- Every left-closed additive subgroup of `DicksonNearField F hqn hcard χ` is either `⊥` or
`⊤`. -/
theorem leftClosedAddSubgroup_eq_bot_or_top
    (H : AddSubgroup (DicksonNearField F hqn hcard χ))
    (hH : ∀ r x : DicksonNearField F hqn hcard χ, x ∈ H → r * x ∈ H) :
    H = ⊥ ∨ H = ⊤ := by
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
    have ⟨x, hxH, hx0⟩ : ∃ x ∈ H, x ≠ 0 := by
      by_contra! h
      exact hbot (eq_bot_iff.mpr fun x hx ↦ AddSubgroup.mem_bot.mpr (h x hx))
    have hy : (y * x⁻¹) * x = y := by
      rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    rw [← hy]
    exact hH (y * x⁻¹) x hxH

/-- `DicksonNearField F hqn hcard χ` is left $s$-unital: every element `x` satisfies `a * x = x`
for some `a` (namely `a = 1`). -/
theorem exists_mul_eq_self (x : DicksonNearField F hqn hcard χ) :
    ∃ a : DicksonNearField F hqn hcard χ, a * x = x :=
  ⟨1, one_mul x⟩

/-- Every left-closed additive subgroup `H` of `DicksonNearField F hqn hcard χ` is left
$s$-unital: for every `x ∈ H`, there exists `a ∈ H` such that `a * x = x`. -/
theorem exists_mem_mul_eq_self
    (H : AddSubgroup (DicksonNearField F hqn hcard χ))
    (hH : ∀ r x : DicksonNearField F hqn hcard χ, x ∈ H → r * x ∈ H)
    {x : DicksonNearField F hqn hcard χ} (hx : x ∈ H) :
    ∃ a ∈ H, a * x = x := by
  rcases leftClosedAddSubgroup_eq_bot_or_top H hH with rfl | rfl
  · rw [AddSubgroup.mem_bot] at hx
    subst hx
    exact ⟨0, AddSubgroup.zero_mem _, zero_mul 0⟩
  · exact ⟨1, AddSubgroup.mem_top 1, one_mul x⟩

end NoetherianAndSUnital

section FieldSpecialization

variable {F : Type*} [Field F] [Fintype F] {q : ℕ}

/-- When `n = 1`, multiplication in `DicksonNearField` reduces directly to multiplication in `F`. -/
theorem toField_mul_of_eq_one {hq1 : IsDicksonPair q 1} {hcard : Fintype.card F = q ^ 1}
    {χ : Fˣ →* Multiplicative (ZMod 1)} (a b : DicksonNearField F hq1 hcard χ) :
    (a * b).toField = a.toField * b.toField := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [toField_mul_of_ne_zero ha]
    have h0 : (couplingExp hq1 χ (Units.mk0 a.toField (by simp [ha]))).val = 0 :=
      Fin.eq_zero _ |> congrArg Fin.val
    rw [h0, pow_zero, pow_one]

/-- When `n = 1`, `DicksonNearField` satisfies `RightDistribClass` (and agrees with `F` as a
commutative field). -/
theorem rightDistribClass_of_eq_one (hq1 : IsDicksonPair q 1) (hcard : Fintype.card F = q ^ 1)
    (χ : Fˣ →* Multiplicative (ZMod 1)) :
    RightDistribClass (DicksonNearField F hq1 hcard χ) where
  right_distrib a b c := by
    ext
    simp only [toField_add, toField_mul_of_eq_one]
    exact right_distrib a.toField b.toField c.toField

end FieldSpecialization

end DicksonNearField

end DicksonNearField

section ConcreteWitnesses

/-- Local primality witness for `3`, used to form `GaloisField 3 2`. -/
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Local `Fintype` witness for `GaloisField 3 2`. -/
noncomputable local instance instFintypeGaloisFieldThreeTwo : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite _

/-- `GaloisField 3 2` has cardinality `3 ^ 2 = 9`. -/
theorem galoisField_three_two_card : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]

/-- The quadratic character `(GaloisField 3 2)ˣ →* Multiplicative (ZMod 2)` sending fourth-power
roots of unity (`u ^ 4 = 1`) to `0` and all other units to `1`. -/
noncomputable def galoisFieldThreeTwoChar :
    (GaloisField 3 2)ˣ →* Multiplicative (ZMod 2) where
  toFun u :=
    Multiplicative.ofAdd (@ite (ZMod 2) (u ^ 4 = 1) (Classical.propDecidable _) 0 1)
  map_one' := by
    classical
    simp
  map_mul' u v := by
    classical
    have h8 : ∀ w : (GaloisField 3 2)ˣ, w ^ 8 = 1 := fun w ↦ by
      have hcu : Fintype.card (GaloisField 3 2)ˣ = 8 := by
        rw [Fintype.card_units, galoisField_three_two_card]
        norm_num
      rw [← hcu]
      exact pow_card_eq_one
    have hpm : ∀ w : (GaloisField 3 2)ˣ, w ^ 4 = 1 ∨ w ^ 4 = -1 := fun w ↦ by
      have hsq : ((w ^ 4 : (GaloisField 3 2)ˣ) : GaloisField 3 2) ^ 2 = 1 := by
        calc
          ((w ^ 4 : (GaloisField 3 2)ˣ) : GaloisField 3 2) ^ 2 = ((w ^ 8 : (GaloisField 3 2)ˣ) :
              GaloisField 3 2) := by
            push_cast
            ring
          _ = 1 := by rw [h8 w]; simp
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · left; exact Units.ext h1
      · right; exact Units.ext hm1
    have hneg_ne : (-1 : (GaloisField 3 2)ˣ) ≠ 1 := by
      intro h
      have h2 : (2 : GaloisField 3 2) = 0 := by
        have h' : (-1 : GaloisField 3 2) = 1 := congrArg Units.val h
        linear_combination -h'
      have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField 3 2) 3 2).mp h2
      exact absurd hdvd (by decide)
    rcases hpm u with hu | hu <;> rcases hpm v with hv | hv
    · have huv : (u * v) ^ 4 = 1 := by rw [mul_pow, hu, hv, mul_one]
      simp [hu, hv, huv]
    · have huv : (u * v) ^ 4 = -1 := by rw [mul_pow, hu, hv, one_mul]
      simp [hu, hv, huv, hneg_ne]
    · have huv : (u * v) ^ 4 = -1 := by rw [mul_pow, hu, hv, mul_one]
      simp [hu, hv, huv, hneg_ne]
    · have huv : (u * v) ^ 4 = 1 := by rw [mul_pow, hu, hv, neg_mul_neg, mul_one]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [hu, hv, huv, hneg_ne, ↓reduceIte, ofAdd_zero]
      rw [← ofAdd_add, h11, ofAdd_zero]

/-- Evaluation formula for `Nearring.galoisFieldThreeTwoChar`. -/
@[simp, grind =]
theorem galoisFieldThreeTwoChar_apply (u : (GaloisField 3 2)ˣ) [Decidable (u ^ 4 = 1)] :
    Multiplicative.toAdd (galoisFieldThreeTwoChar u) = if u ^ 4 = 1 then 0 else 1 := by
  dsimp [galoisFieldThreeTwoChar]
  congr 1

/-- The Dickson left near-field of order `9` over `GaloisField 3 2` with the quadratic character
`galoisFieldThreeTwoChar` genuinely fails `RightDistribClass`. -/
theorem not_rightDistribClass_dicksonNearField_three_two :
    ¬ RightDistribClass
      (DicksonNearField (GaloisField 3 2) dicksonPair_three_two
        galoisField_three_two_card galoisFieldThreeTwoChar) := by
  classical
  intro hR
  obtain ⟨b, hb4⟩ : ∃ b : (GaloisField 3 2)ˣ, b ^ 4 ≠ 1 := by
    by_contra! hall
    have hdvd := (FiniteField.forall_pow_eq_one_iff (GaloisField 3 2) 4).mp hall
    rw [galoisField_three_two_card] at hdvd
    exact absurd hdvd (by decide)
  have hb2 : b ^ 2 ≠ 1 := fun h ↦ hb4 (by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h, one_pow])
  have hb_neg1 : (b : GaloisField 3 2) ≠ -1 := fun h ↦ hb2 <| Units.ext <| by
    push_cast; rw [h]; ring
  have hb3_ne : (b : GaloisField 3 2) ^ 3 ≠ (b : GaloisField 3 2) := fun h ↦ hb2 <| Units.ext <| by
    have hmul : ((b : GaloisField 3 2) ^ 2 - 1) * (b : GaloisField 3 2) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hmul with hsub | hb0
    · push_cast; exact sub_eq_zero.mp hsub
    · exact absurd hb0 b.ne_zero
  let D := DicksonNearField (GaloisField 3 2) dicksonPair_three_two
    galoisField_three_two_card galoisFieldThreeTwoChar
  let bd : D := DicksonNearField.ofField (b : GaloisField 3 2)
  have hdist : ((1 : D) + bd) * bd = (1 : D) * bd + bd * bd := right_distrib (1 : D) bd bd
  have h1c : ((1 : D) * bd).toField = (b : GaloisField 3 2) := by rw [one_mul]
  have hbc : (bd * bd).toField = (b : GaloisField 3 2) * (b : GaloisField 3 2) ^ 3 := by
    have hcb : DicksonNearField.couplingExp dicksonPair_three_two galoisFieldThreeTwoChar b =
        ⟨1, by decide⟩ := by
      rw [DicksonNearField.couplingExp_def, galoisFieldThreeTwoChar_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb4)]
      have h1 : (1 : ZMod 2) = (dicksonExp 3 (⟨1, by decide⟩ : Fin 2).val : ZMod 2) := by simp
      rw [h1]
      exact dicksonLog_dicksonExp 3 2 dicksonPair_three_two ⟨1, by decide⟩
    dsimp [bd]
    rw [DicksonNearField.toField_mul_units, hcb]
    simp
  have hrhs : ((1 : D) * bd + bd * bd).toField =
      (b : GaloisField 3 2) + (b : GaloisField 3 2) * (b : GaloisField 3 2) ^ 3 := by
    rw [DicksonNearField.toField_add, h1c, hbc]
  have hne0 : (1 : D) + bd ≠ 0 := by
    intro h0
    have h0' : (1 : GaloisField 3 2) + (b : GaloisField 3 2) = 0 := congrArg (·.toField) h0
    exact hb_neg1 (eq_neg_of_add_eq_zero_right h0')
  let u1b : (GaloisField 3 2)ˣ := Units.mk0 ((1 : D) + bd).toField (by simp [hne0])
  have hlhs_eq : (((1 : D) + bd) * bd).toField = (1 + (b : GaloisField 3 2)) *
      (b : GaloisField 3 2) ^ (3 ^ (DicksonNearField.couplingExp dicksonPair_three_two
        galoisFieldThreeTwoChar u1b).val) := by
    rw [DicksonNearField.toField_mul_of_ne_zero hne0]
    rfl
  have hlhs_val : (((1 : D) + bd) * bd).toField =
      (b : GaloisField 3 2) + (b : GaloisField 3 2) * (b : GaloisField 3 2) ^ 3 :=
    (congrArg (·.toField) hdist).trans hrhs
  have hlt : (DicksonNearField.couplingExp dicksonPair_three_two
      galoisFieldThreeTwoChar u1b).val < 2 := Fin.isLt _
  interval_cases hr : (DicksonNearField.couplingExp dicksonPair_three_two
      galoisFieldThreeTwoChar u1b).val
  · have hsimp : (1 + (b : GaloisField 3 2)) * (b : GaloisField 3 2) ^ (3 ^ 0) =
        (b : GaloisField 3 2) + (b : GaloisField 3 2) * (b : GaloisField 3 2) := by ring
    rw [hsimp] at hlhs_eq
    have heq := hlhs_eq.symm.trans hlhs_val
    exact hb3_ne (mul_left_cancel₀ b.ne_zero (add_left_cancel heq)).symm
  · have hsimp : (1 + (b : GaloisField 3 2)) * (b : GaloisField 3 2) ^ (3 ^ 1) =
        (b : GaloisField 3 2) ^ 3 + (b : GaloisField 3 2) * (b : GaloisField 3 2) ^ 3 := by ring
    rw [hsimp] at hlhs_eq
    exact hb3_ne (add_right_cancel (hlhs_eq.symm.trans hlhs_val))

/-- Existential witness on a nontrivial finite carrier (`9` elements) of a Dickson left
near-field that fails `RightDistribClass`. -/
theorem exists_nontrivial_not_rightDistribClass_dicksonNearField :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (q n : ℕ) (hqn : IsDicksonPair q n)
      (hcard : Fintype.card F = q ^ n) (χ : Fˣ →* Multiplicative (ZMod n)),
      Nontrivial (DicksonNearField F hqn hcard χ) ∧
      ¬ RightDistribClass (DicksonNearField F hqn hcard χ) :=
  ⟨GaloisField 3 2, inferInstance, inferInstance, 3, 2, dicksonPair_three_two,
    galoisField_three_two_card, galoisFieldThreeTwoChar, inferInstance,
    not_rightDistribClass_dicksonNearField_three_two⟩

/-- Over `ZMod 2` with `(q, n) = (2, 1)`, the Dickson left near-field satisfies
`RightDistribClass`. -/
theorem rightDistribClass_dicksonNearField_two_one :
    RightDistribClass
      (DicksonNearField (ZMod 2) dicksonPair_two_one (by simp [ZMod.card]) 1) :=
  DicksonNearField.rightDistribClass_of_eq_one dicksonPair_two_one (by simp [ZMod.card]) 1

/-- Existential witness on a nontrivial finite carrier (`2` elements) of a Dickson near-field
satisfying `RightDistribClass`. -/
theorem exists_nontrivial_rightDistribClass_dicksonNearField :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (q n : ℕ) (hqn : IsDicksonPair q n)
      (hcard : Fintype.card F = q ^ n) (χ : Fˣ →* Multiplicative (ZMod n)),
      Nontrivial (DicksonNearField F hqn hcard χ) ∧
      RightDistribClass (DicksonNearField F hqn hcard χ) :=
  ⟨ZMod 2, inferInstance, inferInstance, 2, 1, dicksonPair_two_one, by simp [ZMod.card], 1,
    inferInstance, rightDistribClass_dicksonNearField_two_one⟩

end ConcreteWitnesses

end Nearring
