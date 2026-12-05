module

public import PaperLib.Algebra.Hyperstructure.MulHyperring.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Int.Defs

import Mathlib.Tactic.Ring

/-!
# Canonical Constructions of Rota Multiplicative Hyperrings

This module (`PaperLib.Algebra.Hyperstructure.MulHyperring.Constructions`) develops the three
foundational constructions of Rota multiplicative hyperrings on top of
`PaperLib.Algebra.Hyperstructure.MulHyperring.Defs`:

1. **Discrete ring lifts (`PaperLib.MulHyper.RingMulHyper`)**: lifting any associative (unital,
   commutative, or domain) ring `R` via singleton hypermultiplication `x ∘ y = {x * y}`, together
   with `PaperLib.RingHom.toMulHyperringHom`, `PaperLib.RingEquiv.toMulHyperringEquiv`, and the
   hyperdomain characterization `PaperLib.MulHyper.RingMulHyper.isHyperdomain_iff`.
2. **Binary and arbitrary direct products (`PaperLib.Prod` and `PaperLib.Pi`)**: coordinatewise
   multiplicative hyperring structures on `G₁ × G₂` (`PaperLib.Prod.hmul_def`) and `∀ i : ι, G i`
   (`PaperLib.Pi.hmul_def`), inheritance of commutativity, strong distributivity, zero absorption,
   and unitality, and surjective coordinate projection good homomorphisms
   (`PaperLib.MulHyper.MulHyperringHom.fst`, `PaperLib.MulHyper.MulHyperringHom.snd`,
   `PaperLib.MulHyper.MulHyperringHom.proj`).
3. **Dasgupta's `Φ`-hyperrings (`PaperLib.MulHyper.PhiMulHyper`)**: equipping a commutative ring
   `R` with `x ∘ y = {x * a * y | a ∈ Φ}` for nonempty `Φ : Set R`, unitality when `1 ∈ Φ`
   (`PaperLib.MulHyper.HasOneMem`), hyperdomain criterion when `0 ∉ Φ`, and a genuine multivalued
   witness separating `PaperLib.MulHyper.CommMulHyperring` from
   `PaperLib.MulHyper.IsStronglyDistributive`.

## Main declarations
- `PaperLib.MulHyper.RingMulHyper`, `PaperLib.RingHom.toMulHyperringHom`,
  `PaperLib.RingEquiv.toMulHyperringEquiv`: discrete ring multiplicative hyperrings and functorial
  lifts.
- `PaperLib.Prod.instNonUnitalMulHyperring`, `PaperLib.Prod.instMulHyperring`,
  `PaperLib.Prod.instCommMulHyperring`, `PaperLib.Prod.hmul_def`,
  `PaperLib.MulHyper.MulHyperringHom.fst`, `PaperLib.MulHyper.MulHyperringHom.snd`: binary product
  hyperrings.
- `PaperLib.Pi.instNonUnitalMulHyperring`, `PaperLib.Pi.instMulHyperring`,
  `PaperLib.Pi.instCommMulHyperring`, `PaperLib.Pi.hmul_def`,
  `PaperLib.MulHyper.MulHyperringHom.proj`: arbitrary indexed product hyperrings.
- `PaperLib.MulHyper.HasOneMem`, `PaperLib.MulHyper.PhiMulHyper`,
  `PaperLib.MulHyper.PhiMulHyper.exists_commMulHyperring_not_isStronglyDistributive`: Dasgupta's
  `Φ`-hyperring construction and non-strong-distributivity witness.
-/

public section

open scoped Pointwise

namespace PaperLib

namespace MulHyper

/-! ### Section 1: Discrete Ring Multiplicative Hyperrings (`RingMulHyper`) -/

/-- Type wrapper equipping an ordinary ring `R` with the discrete singleton hypermultiplication
`hmul x y = {⟨x.val * y.val⟩}`. -/
@[ext] structure RingMulHyper (R : Type*) where
  /-- Underlying element of `R`. -/
  val : R

namespace RingMulHyper
section Basic
variable {R : Type*}

/-- Zero element on `RingMulHyper R`. -/
instance instZero [Zero R] : Zero (RingMulHyper R) := ⟨⟨0⟩⟩

/-- Multiplicative identity on `RingMulHyper R`. -/
instance instOne [One R] : One (RingMulHyper R) := ⟨⟨1⟩⟩

/-- Addition on `RingMulHyper R`. -/
instance instAdd [Add R] : Add (RingMulHyper R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `RingMulHyper R`. -/
instance instNeg [Neg R] : Neg (RingMulHyper R) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `RingMulHyper R`. -/
instance instSub [Sub R] : Sub (RingMulHyper R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp] theorem val_zero [Zero R] : (0 : RingMulHyper R).val = 0 := rfl

@[simp] theorem val_one [One R] : (1 : RingMulHyper R).val = 1 := rfl

@[simp] theorem val_add [Add R] (x y : RingMulHyper R) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg [Neg R] (x : RingMulHyper R) : (-x).val = -x.val := rfl

@[simp] theorem val_sub [Sub R] (x y : RingMulHyper R) : (x - y).val = x.val - y.val := rfl

/-- Nontriviality transfers from `R` to `RingMulHyper R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (RingMulHyper R) :=
  let ⟨a, b, hab⟩ := exists_pair_ne R; ⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩

/-- Additive abelian group structure on `RingMulHyper R` inherited from `R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (RingMulHyper R) where
  add_assoc a b c := RingMulHyper.ext (add_assoc a.val b.val c.val)
  zero_add a := RingMulHyper.ext (zero_add a.val)
  add_zero a := RingMulHyper.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := RingMulHyper.ext (zero_nsmul a.val)
  nsmul_succ n a := RingMulHyper.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := RingMulHyper.ext (zero_zsmul a.val)
  zsmul_succ' n a := RingMulHyper.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := RingMulHyper.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := RingMulHyper.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := RingMulHyper.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := RingMulHyper.ext (add_comm a.val b.val)

/-- Singleton hypermultiplication `hmul x y = {⟨x.val * y.val⟩}` on `RingMulHyper R`. -/
instance instHyperMul [Mul R] : HyperMul (RingMulHyper R) where
  hmul x y := {⟨x.val * y.val⟩}

@[simp, grind =] theorem hmul_eq_singleton [Mul R] (x y : RingMulHyper R) :
    HyperMul.hmul x y = {⟨x.val * y.val⟩} := rfl

/-- Every `NonUnitalRing R` induces a `NonUnitalMulHyperring` on `RingMulHyper R`. -/
instance instNonUnitalMulHyperring [NonUnitalRing R] : NonUnitalMulHyperring (RingMulHyper R) where
  hmul_nonempty x y := ⟨⟨x.val * y.val⟩, rfl⟩
  hmul_assoc x y z := by ext w; simp [mul_assoc]
  neg_hmul x y := by
    rw [hmul_eq_singleton, hmul_eq_singleton, Set.neg_singleton]
    exact congrArg singleton (RingMulHyper.ext (neg_mul x.val y.val))
  hmul_neg x y := by
    rw [hmul_eq_singleton, hmul_eq_singleton, Set.neg_singleton]
    exact congrArg singleton (RingMulHyper.ext (mul_neg x.val y.val))
  add_hmul_subset x y z := by
    rw [hmul_eq_singleton, hmul_eq_singleton, hmul_eq_singleton, Set.singleton_add_singleton]
    exact (congrArg singleton (RingMulHyper.ext (right_distrib y.val z.val x.val))).subset
  hmul_add_subset x y z := by
    rw [hmul_eq_singleton, hmul_eq_singleton, hmul_eq_singleton, Set.singleton_add_singleton]
    exact (congrArg singleton (RingMulHyper.ext (left_distrib x.val y.val z.val))).subset

/-- Every `NonUnitalRing R` makes `RingMulHyper R` strongly distributive. -/
instance instIsStronglyDistributive [NonUnitalRing R] :
    IsStronglyDistributive (RingMulHyper R) where
  add_hmul x y z := by
    rw [hmul_eq_singleton, hmul_eq_singleton, hmul_eq_singleton, Set.singleton_add_singleton]
    exact congrArg singleton (RingMulHyper.ext (right_distrib y.val z.val x.val))
  hmul_add x y z := by
    rw [hmul_eq_singleton, hmul_eq_singleton, hmul_eq_singleton, Set.singleton_add_singleton]
    exact congrArg singleton (RingMulHyper.ext (left_distrib x.val y.val z.val))

/-- Every `NonUnitalRing R` makes `RingMulHyper R` zero-absorbing. -/
instance instIsZeroAbsorbing [NonUnitalRing R] : IsZeroAbsorbing (RingMulHyper R) where
  zero_hmul x := congrArg singleton (RingMulHyper.ext (zero_mul x.val))
  hmul_zero x := congrArg singleton (RingMulHyper.ext (mul_zero x.val))

/-- Every unital `Ring R` induces a `MulHyperring` on `RingMulHyper R`. -/
instance instMulHyperring [Ring R] : MulHyperring (RingMulHyper R) where
  mem_one_hmul x := by simp
  mem_hmul_one x := by simp

/-- The multiplicative identity of `RingMulHyper R` is a scalar identity. -/
instance instIsScalarIdentity [Ring R] : IsScalarIdentity (RingMulHyper R) where
  one_hmul x := by rw [hmul_eq_singleton, val_one, one_mul]
  hmul_one x := by rw [hmul_eq_singleton, val_one, mul_one]

/-- Every `CommRing R` induces a `CommMulHyperring` on `RingMulHyper R`. -/
instance instCommMulHyperring [CommRing R] : CommMulHyperring (RingMulHyper R) where
  hmul_comm x y := by simp [mul_comm]

/-- Every domain `R` induces an `IsHyperdomain` on `RingMulHyper R`. -/
instance instIsHyperdomain [Ring R] [IsDomain R] : IsHyperdomain (RingMulHyper R) where
  one_ne_zero h := one_ne_zero (congrArg val h)
  eq_zero_or_eq_zero_of_zero_mem_hmul {x y} h := by
    rw [hmul_eq_singleton, Set.mem_singleton_iff, RingMulHyper.ext_iff, val_zero] at h
    exact (mul_eq_zero.mp h.symm).imp RingMulHyper.ext RingMulHyper.ext

/-- `RingMulHyper R` is a hyperdomain if and only if `R` is a domain. -/
theorem isHyperdomain_iff [Ring R] : IsHyperdomain (RingMulHyper R) ↔ IsDomain R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ instIsHyperdomain⟩
  have hnt : Nontrivial R := ⟨⟨1, 0, fun h10 ↦ h.one_ne_zero (RingMulHyper.ext h10)⟩⟩
  have hnzd : NoZeroDivisors R :=
    ⟨fun {a b} hab ↦ by
      have hmem : (0 : RingMulHyper R) ∈ HyperMul.hmul (⟨a⟩ : RingMulHyper R) ⟨b⟩ := by
        simp [RingMulHyper.ext_iff, hab]
      exact (h.eq_zero_or_eq_zero_of_zero_mem_hmul hmem).imp
        (congrArg val) (congrArg val)⟩
  exact @NoZeroDivisors.to_isDomain R _ hnt hnzd

/-- Units of `RingMulHyper R` coincide with units of `R`. -/
theorem isUnit_iff [Ring R] {u : RingMulHyper R} :
    MulHyperring.IsUnit u ↔ _root_.IsUnit u.val := by
  constructor
  · rintro ⟨v, hv₁, hv₂⟩
    rw [hmul_eq_singleton, Set.mem_singleton_iff, RingMulHyper.ext_iff, val_one] at hv₁ hv₂
    exact ⟨⟨u.val, v.val, hv₁.symm, hv₂.symm⟩, rfl⟩
  · rintro ⟨b, hb⟩
    refine ⟨⟨↑b⁻¹⟩, ?_, ?_⟩ <;> simp [← hb, RingMulHyper.ext_iff]

/-- Every nonempty finite-list hyperproduct in `RingMulHyper R` is a singleton. -/
theorem hmulList1_eq_singleton [Ring R] (a : RingMulHyper R) (l : List (RingMulHyper R)) :
    hmulList1 a l = {⟨a.val * (l.map val).prod⟩} := by
  induction l generalizing a with
  | nil => simp
  | cons b xs ih =>
    rw [hmulList1_cons, ih b, hmulLeft_singleton, hmul_eq_singleton, List.map_cons, List.prod_cons]

/-- Hyperpowers in `RingMulHyper R` coincide with singletons of ordinary powers. -/
@[simp] theorem hpow_eq_singleton [Ring R] (x : RingMulHyper R) :
    ∀ n : ℕ, hpow x n = {⟨x.val ^ n⟩}
  | 0 => by rw [hpow_zero, pow_zero]; rfl
  | 1 => by simp
  | n + 2 => by
    rw [hpow_succ_succ, hpow_eq_singleton x (n + 1), hmulLeft_singleton, hmul_eq_singleton]
    exact congrArg singleton (RingMulHyper.ext (pow_succ' x.val (n + 1)).symm)

end Basic
end RingMulHyper

end MulHyper

namespace RingHom
section MulHyperring
open MulHyper

/-- Functorial lift of a `RingHom` `R →+* S` to a good homomorphism `MulHyperringHom`. -/
@[expose] def toMulHyperringHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    MulHyperringHom (RingMulHyper R) (RingMulHyper S) where
  toFun x := ⟨f x.val⟩
  map_zero' := RingMulHyper.ext f.map_zero
  map_add' x y := RingMulHyper.ext (f.map_add x.val y.val)
  map_hmul' x y := by simp [f.map_mul]
  map_one' := RingMulHyper.ext f.map_one

@[simp, grind =] theorem toMulHyperringHom_apply {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (x : RingMulHyper R) : toMulHyperringHom f x = ⟨f x.val⟩ := rfl

end MulHyperring
end RingHom

namespace RingEquiv
section MulHyperring
open MulHyper

/-- Functorial lift of a `RingEquiv` `R ≃+* S` to a `MulHyperringEquiv`. -/
@[expose] def toMulHyperringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    MulHyperringEquiv (RingMulHyper R) (RingMulHyper S) where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := RingMulHyper.ext (e.symm_apply_apply x.val)
  right_inv y := RingMulHyper.ext (e.apply_symm_apply y.val)
  map_add' x y := RingMulHyper.ext (e.map_add x.val y.val)
  map_hmul' x y := by simp [e.map_mul]
  map_one' := RingMulHyper.ext e.map_one

@[simp, grind =] theorem toMulHyperringEquiv_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (x : RingMulHyper R) : toMulHyperringEquiv e x = ⟨e x.val⟩ := rfl

end MulHyperring
end RingEquiv

/-! ### Section 2: Binary Direct Products (`Prod`) -/

namespace Prod
section HyperMul
open MulHyper
variable {G₁ G₂ : Type*} [HyperMul G₁] [HyperMul G₂]

/-- Coordinatewise product hypermultiplication `(x₁ ∘ y₁) ×ˢ (x₂ ∘ y₂)` on `G₁ × G₂`. -/
instance instHyperMul : HyperMul (G₁ × G₂) where
  hmul x y := HyperMul.hmul x.1 y.1 ×ˢ HyperMul.hmul x.2 y.2

theorem hmul_def (x y : G₁ × G₂) :
    HyperMul.hmul x y = HyperMul.hmul x.1 y.1 ×ˢ HyperMul.hmul x.2 y.2 := rfl

@[simp, grind =] theorem hmul_mk_mk (x₁ y₁ : G₁) (x₂ y₂ : G₂) :
    HyperMul.hmul (x₁, x₂) (y₁, y₂) = HyperMul.hmul x₁ y₁ ×ˢ HyperMul.hmul x₂ y₂ := rfl

@[simp, grind =] theorem mem_hmul_iff {z x y : G₁ × G₂} :
    z ∈ HyperMul.hmul x y ↔ z.1 ∈ HyperMul.hmul x.1 y.1 ∧ z.2 ∈ HyperMul.hmul x.2 y.2 := Iff.rfl

/-- `hmulSet` commutes with Cartesian products of sets on `G₁ × G₂`. -/
theorem hmulSet_prod_prod (A₁ B₁ : Set G₁) (A₂ B₂ : Set G₂) :
    hmulSet (A₁ ×ˢ A₂) (B₁ ×ˢ B₂) = hmulSet A₁ B₁ ×ˢ hmulSet A₂ B₂ := by
  ext ⟨z₁, z₂⟩; simp only [mem_hmulSet_iff, Set.mem_prod, mem_hmul_iff, _root_.Prod.exists]
  exact ⟨fun ⟨a₁, a₂, ⟨ha₁, ha₂⟩, b₁, b₂, ⟨hb₁, hb₂⟩, hz₁, hz₂⟩ ↦
      ⟨⟨a₁, ha₁, b₁, hb₁, hz₁⟩, ⟨a₂, ha₂, b₂, hb₂, hz₂⟩⟩,
    fun ⟨⟨a₁, ha₁, b₁, hb₁, hz₁⟩, ⟨a₂, ha₂, b₂, hb₂, hz₂⟩⟩ ↦
      ⟨a₁, a₂, ⟨ha₁, ha₂⟩, b₁, b₂, ⟨hb₁, hb₂⟩, hz₁, hz₂⟩⟩

/-- `hmulLeft` commutes with Cartesian products on `G₁ × G₂`. -/
theorem hmulLeft_prod (x : G₁ × G₂) (B₁ : Set G₁) (B₂ : Set G₂) :
    hmulLeft x (B₁ ×ˢ B₂) = hmulLeft x.1 B₁ ×ˢ hmulLeft x.2 B₂ := by
  rw [← hmulSet_singleton_left, ← hmulSet_singleton_left, ← hmulSet_singleton_left,
    ← hmulSet_prod_prod, Set.singleton_prod_singleton]

/-- Nonempty finite-list hyperproducts on `G₁ × G₂` factor coordinatewise. -/
theorem hmulList1_prod (a : G₁ × G₂) (l : List (G₁ × G₂)) :
    hmulList1 a l = hmulList1 a.1 (l.map _root_.Prod.fst) ×ˢ
      hmulList1 a.2 (l.map _root_.Prod.snd) := by
  induction l generalizing a with
  | nil => exact Set.singleton_prod_singleton.symm
  | cons b xs ih =>
    rw [List.map_cons, List.map_cons, hmulList1_cons, hmulList1_cons, hmulList1_cons, ih b,
      hmulLeft_prod]

/-- Hyperpowers of a pair `(x₁, x₂)` factor as `hpow x₁ n ×ˢ hpow x₂ n`. -/
@[simp] theorem hpow_mk [One G₁] [One G₂] (x₁ : G₁) (x₂ : G₂) :
    ∀ n : ℕ, hpow (x₁, x₂) n = hpow x₁ n ×ˢ hpow x₂ n
  | 0 => Set.singleton_prod_singleton.symm
  | 1 => Set.singleton_prod_singleton.symm
  | n + 2 => by
    rw [hpow_succ_succ, hpow_mk x₁ x₂ (n + 1), hmulLeft_prod, ← hpow_succ_succ, ← hpow_succ_succ]

end HyperMul

section Rings
open MulHyper
variable {G₁ G₂ : Type*}

/-- Direct product of two `NonUnitalMulHyperring`s. -/
instance instNonUnitalMulHyperring [AddCommGroup G₁] [AddCommGroup G₂]
    [NonUnitalMulHyperring G₁] [NonUnitalMulHyperring G₂] :
    NonUnitalMulHyperring (G₁ × G₂) where
  hmul_nonempty x y := (NonUnitalMulHyperring.hmul_nonempty x.1 y.1).prod
    (NonUnitalMulHyperring.hmul_nonempty x.2 y.2)
  hmul_assoc x y z := by
    rw [← hmulSet_singleton_right, ← hmulSet_singleton_left, hmul_def, hmul_def,
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, hmulSet_prod_prod,
      hmulSet_prod_prod]
    simp only [hmulSet_singleton_right, hmulSet_singleton_left, NonUnitalMulHyperring.hmul_assoc]
  neg_hmul x y := by rw [hmul_def, hmul_def, Set.neg_prod]; simp [NonUnitalMulHyperring.neg_hmul]
  hmul_neg x y := by rw [hmul_def, hmul_def, Set.neg_prod]; simp [NonUnitalMulHyperring.hmul_neg]
  add_hmul_subset x y z := by
    rw [hmul_def, hmul_def, hmul_def, Set.prod_add_prod_comm]
    exact Set.prod_mono (NonUnitalMulHyperring.add_hmul_subset x.1 y.1 z.1)
      (NonUnitalMulHyperring.add_hmul_subset x.2 y.2 z.2)
  hmul_add_subset x y z := by
    rw [hmul_def, hmul_def, hmul_def, Set.prod_add_prod_comm]
    exact Set.prod_mono (NonUnitalMulHyperring.hmul_add_subset x.1 y.1 z.1)
      (NonUnitalMulHyperring.hmul_add_subset x.2 y.2 z.2)

/-- First projection commutes with `HyperMul.hmul` on `G₁ × G₂`. -/
@[simp] theorem fst_hmul [AddCommGroup G₁] [AddCommGroup G₂]
    [NonUnitalMulHyperring G₁] [NonUnitalMulHyperring G₂] (x y : G₁ × G₂) :
    _root_.Prod.fst '' HyperMul.hmul x y = HyperMul.hmul x.1 y.1 :=
  Set.fst_image_prod (HyperMul.hmul x.1 y.1) (NonUnitalMulHyperring.hmul_nonempty x.2 y.2)

/-- Second projection commutes with `HyperMul.hmul` on `G₁ × G₂`. -/
@[simp] theorem snd_hmul [AddCommGroup G₁] [AddCommGroup G₂]
    [NonUnitalMulHyperring G₁] [NonUnitalMulHyperring G₂] (x y : G₁ × G₂) :
    _root_.Prod.snd '' HyperMul.hmul x y = HyperMul.hmul x.2 y.2 :=
  Set.snd_image_prod (NonUnitalMulHyperring.hmul_nonempty x.1 y.1) (HyperMul.hmul x.2 y.2)

/-- Direct product of two `IsStronglyDistributive` multiplicative hyperrings. -/
instance instIsStronglyDistributive [AddCommGroup G₁] [AddCommGroup G₂]
    [NonUnitalMulHyperring G₁] [NonUnitalMulHyperring G₂]
    [IsStronglyDistributive G₁] [IsStronglyDistributive G₂] :
    IsStronglyDistributive (G₁ × G₂) where
  add_hmul x y z := by
    change HyperMul.hmul (y.1 + z.1) x.1 ×ˢ HyperMul.hmul (y.2 + z.2) x.2 =
      HyperMul.hmul y.1 x.1 ×ˢ HyperMul.hmul y.2 x.2 +
        HyperMul.hmul z.1 x.1 ×ˢ HyperMul.hmul z.2 x.2
    rw [IsStronglyDistributive.add_hmul, IsStronglyDistributive.add_hmul, Set.prod_add_prod_comm]
  hmul_add x y z := by
    change HyperMul.hmul x.1 (y.1 + z.1) ×ˢ HyperMul.hmul x.2 (y.2 + z.2) =
      HyperMul.hmul x.1 y.1 ×ˢ HyperMul.hmul x.2 y.2 +
        HyperMul.hmul x.1 z.1 ×ˢ HyperMul.hmul x.2 z.2
    rw [IsStronglyDistributive.hmul_add, IsStronglyDistributive.hmul_add, Set.prod_add_prod_comm]

/-- Direct product of two `IsZeroAbsorbing` multiplicative hyperrings. -/
instance instIsZeroAbsorbing [AddCommGroup G₁] [AddCommGroup G₂]
    [NonUnitalMulHyperring G₁] [NonUnitalMulHyperring G₂]
    [IsZeroAbsorbing G₁] [IsZeroAbsorbing G₂] : IsZeroAbsorbing (G₁ × G₂) where
  zero_hmul x := by
    change HyperMul.hmul 0 x.1 ×ˢ HyperMul.hmul 0 x.2 = {(0, 0)}
    rw [IsZeroAbsorbing.zero_hmul, IsZeroAbsorbing.zero_hmul, Set.singleton_prod_singleton]
  hmul_zero x := by
    change HyperMul.hmul x.1 0 ×ˢ HyperMul.hmul x.2 0 = {(0, 0)}
    rw [IsZeroAbsorbing.hmul_zero, IsZeroAbsorbing.hmul_zero, Set.singleton_prod_singleton]

/-- Direct product of two unital `MulHyperring`s. -/
instance instMulHyperring [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
    [AddCommGroup G₂] [One G₂] [MulHyperring G₂] : MulHyperring (G₁ × G₂) where
  mem_one_hmul x := ⟨MulHyperring.mem_one_hmul x.1, MulHyperring.mem_one_hmul x.2⟩
  mem_hmul_one x := ⟨MulHyperring.mem_hmul_one x.1, MulHyperring.mem_hmul_one x.2⟩

/-- Direct product of two `CommMulHyperring`s. -/
instance instCommMulHyperring [AddCommGroup G₁] [One G₁] [CommMulHyperring G₁]
    [AddCommGroup G₂] [One G₂] [CommMulHyperring G₂] :
    CommMulHyperring (G₁ × G₂) where
  hmul_comm x y := by
    rw [hmul_def, hmul_def, CommMulHyperring.hmul_comm x.1, CommMulHyperring.hmul_comm x.2]

end Rings
end Prod

namespace MulHyper.MulHyperringHom
variable {G₁ G₂ H₁ H₂ : Type*} [AddCommGroup G₁] [One G₁] [MulHyperring G₁]
  [AddCommGroup G₂] [One G₂] [MulHyperring G₂] [AddCommGroup H₁] [One H₁] [MulHyperring H₁]
  [AddCommGroup H₂] [One H₂] [MulHyperring H₂]

/-- First coordinate projection `G₁ × G₂ → G₁` as a good homomorphism. -/
@[expose] def fst : MulHyperringHom (G₁ × G₂) G₁ where
  toAddMonoidHom := AddMonoidHom.fst G₁ G₂
  map_hmul' x y := Prod.fst_hmul x y
  map_one' := rfl

@[simp, grind =] theorem fst_apply (x : G₁ × G₂) : fst x = x.1 := rfl

theorem fst_surjective : Function.Surjective (fst (G₁ := G₁) (G₂ := G₂)) := fun x₁ ↦ ⟨(x₁, 0), rfl⟩

/-- Second coordinate projection `G₁ × G₂ → G₂` as a good homomorphism. -/
@[expose] def snd : MulHyperringHom (G₁ × G₂) G₂ where
  toAddMonoidHom := AddMonoidHom.snd G₁ G₂
  map_hmul' x y := Prod.snd_hmul x y
  map_one' := rfl

@[simp, grind =] theorem snd_apply (x : G₁ × G₂) : snd x = x.2 := rfl

theorem snd_surjective : Function.Surjective (snd (G₁ := G₁) (G₂ := G₂)) := fun x₂ ↦ ⟨(0, x₂), rfl⟩

/-- Cartesian product map `G₁ × G₂ → H₁ × H₂` of two good homomorphisms. -/
@[expose] def prodMap (f₁ : MulHyperringHom G₁ H₁) (f₂ : MulHyperringHom G₂ H₂) :
    MulHyperringHom (G₁ × G₂) (H₁ × H₂) where
  toAddMonoidHom := f₁.toAddMonoidHom.prodMap f₂.toAddMonoidHom
  map_hmul' x y := by
    change _root_.Prod.map f₁ f₂ '' (HyperMul.hmul x.1 y.1 ×ˢ HyperMul.hmul x.2 y.2) =
      HyperMul.hmul (f₁ x.1) (f₁ y.1) ×ˢ HyperMul.hmul (f₂ x.2) (f₂ y.2)
    rw [Set.prodMap_image_prod, f₁.image_hmul, f₂.image_hmul]
  map_one' := _root_.Prod.ext f₁.map_one f₂.map_one

@[simp, grind =] theorem prodMap_apply (f₁ : MulHyperringHom G₁ H₁) (f₂ : MulHyperringHom G₂ H₂)
    (x : G₁ × G₂) : prodMap f₁ f₂ x = (f₁ x.1, f₂ x.2) := rfl

end MulHyper.MulHyperringHom

/-! ### Section 3: Arbitrary Indexed Products (`Pi`) -/

namespace Pi
section HyperMul
open MulHyper
variable {ι : Type*} {G : ι → Type*} [∀ i, HyperMul (G i)]

/-- Coordinatewise indexed product hypermultiplication `Set.univ.pi fun i ↦ f i ∘ g i` on
`∀ i : ι, G i`. -/
instance instHyperMul : HyperMul (∀ i : ι, G i) where
  hmul f g := Set.univ.pi fun i ↦ HyperMul.hmul (f i) (g i)

theorem hmul_def (f g : ∀ i : ι, G i) :
    HyperMul.hmul f g = Set.univ.pi fun i ↦ HyperMul.hmul (f i) (g i) := rfl

@[grind =] theorem mem_pi_hmul_iff {h f g : ∀ i : ι, G i} :
    h ∈ HyperMul.hmul f g ↔ ∀ i : ι, h i ∈ HyperMul.hmul (f i) (g i) := by simp [hmul_def]

/-- `hmulSet` commutes with `Set.univ.pi` on indexed families of subsets. -/
theorem hmulSet_pi (A B : ∀ i : ι, Set (G i)) :
    hmulSet (Set.univ.pi A) (Set.univ.pi B) = Set.univ.pi fun i ↦ hmulSet (A i) (B i) := by
  ext h; simp only [mem_hmulSet_iff, Set.mem_univ_pi, mem_pi_hmul_iff]
  refine ⟨fun ⟨f, hf, g, hg, hh⟩ i ↦ ⟨f i, hf i, g i, hg i, hh i⟩, fun hall ↦ ?_⟩
  choose f hf g hg hh using hall; exact ⟨f, hf, g, hg, hh⟩

/-- `hmulLeft` commutes with `Set.univ.pi` on `∀ i : ι, G i`. -/
theorem hmulLeft_pi (f : ∀ i : ι, G i) (B : ∀ i : ι, Set (G i)) :
    hmulLeft f (Set.univ.pi B) = Set.univ.pi fun i ↦ hmulLeft (f i) (B i) := by
  have hsing : ({f} : Set (∀ i, G i)) = Set.univ.pi fun i ↦ {f i} := by ext g; simp [funext_iff]
  rw [← hmulSet_singleton_left, hsing, hmulSet_pi]; simp

/-- Nonempty finite-list hyperproducts on `∀ i : ι, G i` factor coordinatewise. -/
theorem hmulList1_pi (a : ∀ i : ι, G i) (l : List (∀ i : ι, G i)) :
    hmulList1 a l = Set.univ.pi fun i ↦ hmulList1 (a i) (l.map fun f ↦ f i) := by
  induction l generalizing a with
  | nil => ext g; simp [funext_iff]
  | cons b xs ih =>
    rw [hmulList1_cons, ih b, hmulLeft_pi]; simp only [List.map_cons, hmulList1_cons]

/-- Hyperpowers on `∀ i : ι, G i` factor coordinatewise as `Set.univ.pi fun i ↦ hpow (f i) n`. -/
@[simp] theorem hpow_pi [∀ i, One (G i)] (f : ∀ i : ι, G i) :
    ∀ n : ℕ, hpow f n = Set.univ.pi fun i ↦ hpow (f i) n
  | 0 => by ext g; simp [funext_iff]
  | 1 => by ext g; simp [funext_iff]
  | n + 2 => by
    rw [hpow_succ_succ, hpow_pi f (n + 1), hmulLeft_pi]; simp only [hpow_succ_succ]

end HyperMul

section Rings
open MulHyper
variable {ι : Type*} {G : ι → Type*}

/-- Arbitrary indexed product of `NonUnitalMulHyperring`s. -/
instance instNonUnitalMulHyperring [∀ i, AddCommGroup (G i)] [∀ i, NonUnitalMulHyperring (G i)] :
    NonUnitalMulHyperring (∀ i : ι, G i) where
  hmul_nonempty f g := by
    choose h hh using fun i ↦ NonUnitalMulHyperring.hmul_nonempty (f i) (g i)
    exact ⟨h, mem_pi_hmul_iff.mpr hh⟩
  hmul_assoc f g h := by
    have hsing : ∀ u : ∀ i, G i, ({u} : Set (∀ i, G i)) = Set.univ.pi fun i ↦ {u i} :=
      fun u ↦ by ext v; simp [funext_iff]
    rw [← hmulSet_singleton_right, ← hmulSet_singleton_left, hmul_def, hmul_def, hsing h, hsing f,
      hmulSet_pi, hmulSet_pi]
    simp only [hmulSet_singleton_right, hmulSet_singleton_left, NonUnitalMulHyperring.hmul_assoc]
  neg_hmul f g := by
    ext h; simp only [mem_pi_hmul_iff, Set.mem_neg, _root_.Pi.neg_apply,
      NonUnitalMulHyperring.neg_hmul]
  hmul_neg f g := by
    ext h; simp only [mem_pi_hmul_iff, Set.mem_neg, _root_.Pi.neg_apply,
      NonUnitalMulHyperring.hmul_neg]
  add_hmul_subset f g h w hw := by
    have hall : ∀ i, ∃ u ∈ HyperMul.hmul (g i) (f i), ∃ v ∈ HyperMul.hmul (h i) (f i),
        u + v = w i :=
      fun i ↦ NonUnitalMulHyperring.add_hmul_subset (f i) (g i) (h i) (mem_pi_hmul_iff.mp hw i)
    choose u hu v hv huv using hall
    exact ⟨u, mem_pi_hmul_iff.mpr hu, v, mem_pi_hmul_iff.mpr hv, funext huv⟩
  hmul_add_subset f g h w hw := by
    have hall : ∀ i, ∃ u ∈ HyperMul.hmul (f i) (g i), ∃ v ∈ HyperMul.hmul (f i) (h i),
        u + v = w i :=
      fun i ↦ NonUnitalMulHyperring.hmul_add_subset (f i) (g i) (h i) (mem_pi_hmul_iff.mp hw i)
    choose u hu v hv huv using hall
    exact ⟨u, mem_pi_hmul_iff.mpr hu, v, mem_pi_hmul_iff.mpr hv, funext huv⟩

/-- Arbitrary indexed product of `IsStronglyDistributive` multiplicative hyperrings. -/
instance instIsStronglyDistributive [∀ i, AddCommGroup (G i)] [∀ i, NonUnitalMulHyperring (G i)]
    [∀ i, IsStronglyDistributive (G i)] : IsStronglyDistributive (∀ i : ι, G i) where
  add_hmul f g h := Set.Subset.antisymm (NonUnitalMulHyperring.add_hmul_subset f g h) <| by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact mem_pi_hmul_iff.mpr fun i ↦ by
      rw [_root_.Pi.add_apply, IsStronglyDistributive.add_hmul]
      exact Set.add_mem_add (mem_pi_hmul_iff.mp hu i) (mem_pi_hmul_iff.mp hv i)
  hmul_add f g h := Set.Subset.antisymm (NonUnitalMulHyperring.hmul_add_subset f g h) <| by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact mem_pi_hmul_iff.mpr fun i ↦ by
      rw [_root_.Pi.add_apply, IsStronglyDistributive.hmul_add]
      exact Set.add_mem_add (mem_pi_hmul_iff.mp hu i) (mem_pi_hmul_iff.mp hv i)

/-- Arbitrary indexed product of `IsZeroAbsorbing` multiplicative hyperrings. -/
instance instIsZeroAbsorbing [∀ i, AddCommGroup (G i)] [∀ i, NonUnitalMulHyperring (G i)]
    [∀ i, IsZeroAbsorbing (G i)] : IsZeroAbsorbing (∀ i : ι, G i) where
  zero_hmul f := by ext h; simp [mem_pi_hmul_iff, funext_iff]
  hmul_zero f := by ext h; simp [mem_pi_hmul_iff, funext_iff]

/-- Arbitrary indexed product of unital `MulHyperring`s. -/
instance instMulHyperring [∀ i, AddCommGroup (G i)] [∀ i, One (G i)] [∀ i, MulHyperring (G i)] :
    MulHyperring (∀ i : ι, G i) where
  mem_one_hmul f := mem_pi_hmul_iff.mpr fun i ↦ MulHyperring.mem_one_hmul (f i)
  mem_hmul_one f := mem_pi_hmul_iff.mpr fun i ↦ MulHyperring.mem_hmul_one (f i)

/-- Arbitrary indexed product of `CommMulHyperring`s. -/
instance instCommMulHyperring [∀ i, AddCommGroup (G i)] [∀ i, One (G i)]
    [∀ i, CommMulHyperring (G i)] : CommMulHyperring (∀ i : ι, G i) where
  hmul_comm f g := by ext h; simp [mem_pi_hmul_iff, CommMulHyperring.hmul_comm]

end Rings
end Pi

namespace MulHyper

namespace MulHyperringHom

/-- Coordinate evaluation `(∀ j : ι, G j) → G i` as a surjective good homomorphism. -/
@[expose] def proj {ι : Type*} {G : ι → Type*} [∀ j, AddCommGroup (G j)] [∀ j, One (G j)]
    [∀ j, MulHyperring (G j)] (i : ι) :
    MulHyperringHom (∀ j : ι, G j) (G i) where
  toFun f := f i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_hmul' f g := by
    classical
    refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨h, hh, rfl⟩; exact Pi.mem_pi_hmul_iff.mp hh i
    · refine ⟨fun j ↦ if hji : j = i then hji ▸ y else
        (NonUnitalMulHyperring.hmul_nonempty (f j) (g j)).some, Pi.mem_pi_hmul_iff.mpr fun j ↦ ?_,
        by simp⟩
      split_ifs with hji
      · subst hji; exact hy
      · exact (NonUnitalMulHyperring.hmul_nonempty (f j) (g j)).some_mem
  map_one' := rfl

@[simp, grind =] theorem proj_apply {ι : Type*} {G : ι → Type*} [∀ j, AddCommGroup (G j)]
    [∀ j, One (G j)] [∀ j, MulHyperring (G j)] (i : ι) (f : ∀ j : ι, G j) : proj i f = f i := rfl

/-- Surjectivity of `MulHyperringHom.proj i`. -/
theorem proj_surjective {ι : Type*} {G : ι → Type*} [∀ j, AddCommGroup (G j)] [∀ j, One (G j)]
    [∀ j, MulHyperring (G j)] (i : ι) :
    Function.Surjective (proj (G := G) i) := fun y ↦ by
  classical
  exact ⟨fun j ↦ if hji : j = i then hji ▸ y else 0, by simp⟩

end MulHyperringHom

/-! ### Section 4: Dasgupta's `Φ`-Hyperrings (`PhiMulHyper`) -/

/-- Mixin asserting that a subset `Φ : Set R` contains the multiplicative identity `1 : R`. -/
class HasOneMem {R : Type*} [One R] (Φ : Set R) : Prop where
  /-- Membership `(1 : R) ∈ Φ`. -/
  one_mem : (1 : R) ∈ Φ

namespace HasOneMem
variable {R : Type*} [One R]

/-- Every `Φ : Set R` satisfying `[HasOneMem Φ]` is nonempty. -/
theorem toNonempty (Φ : Set R) [HasOneMem Φ] : Nonempty Φ := ⟨⟨1, HasOneMem.one_mem⟩⟩

/-- `Set.univ` satisfies `HasOneMem`. -/
instance instUniv : HasOneMem (Set.univ : Set R) := ⟨trivial⟩

/-- Singleton `{1}` satisfies `HasOneMem`. -/
instance instSingletonOne : HasOneMem ({(1 : R)} : Set R) := ⟨rfl⟩

/-- Inserting `1` into any set satisfies `HasOneMem`. -/
instance instInsertLeft (s : Set R) : HasOneMem (insert (1 : R) s) := ⟨Set.mem_insert 1 s⟩

/-- Inserting any element into a `HasOneMem` set preserves `HasOneMem`. -/
instance instInsertRight (a : R) (s : Set R) [HasOneMem s] : HasOneMem (insert a s) :=
  ⟨Set.mem_insert_of_mem a HasOneMem.one_mem⟩

end HasOneMem

/-- Dasgupta's subset-induced multiplicative hyperring carrier on `(R, Φ)`, equipping `R` with the
hypermultiplication `hmul x y = {⟨x.val * a * y.val⟩ | a ∈ Φ}`. -/
@[ext] structure PhiMulHyper (R : Type*) (Φ : Set R) where
  /-- Underlying ring element of `R`. -/
  val : R

namespace PhiMulHyper
section Basic
variable {R : Type*} {Φ : Set R}

/-- Zero element on `PhiMulHyper R Φ`. -/
instance instZero [Zero R] : Zero (PhiMulHyper R Φ) := ⟨⟨0⟩⟩

/-- Candidate identity element `⟨1⟩` on `PhiMulHyper R Φ`. -/
instance instOne [One R] : One (PhiMulHyper R Φ) := ⟨⟨1⟩⟩

/-- Addition on `PhiMulHyper R Φ`. -/
instance instAdd [Add R] : Add (PhiMulHyper R Φ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `PhiMulHyper R Φ`. -/
instance instNeg [Neg R] : Neg (PhiMulHyper R Φ) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `PhiMulHyper R Φ`. -/
instance instSub [Sub R] : Sub (PhiMulHyper R Φ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

@[simp] theorem val_zero [Zero R] : (0 : PhiMulHyper R Φ).val = 0 := rfl

@[simp] theorem val_one [One R] : (1 : PhiMulHyper R Φ).val = 1 := rfl

@[simp] theorem val_add [Add R] (x y : PhiMulHyper R Φ) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg [Neg R] (x : PhiMulHyper R Φ) : (-x).val = -x.val := rfl

@[simp] theorem val_sub [Sub R] (x y : PhiMulHyper R Φ) : (x - y).val = x.val - y.val := rfl

/-- Nontriviality transfers from `R` to `PhiMulHyper R Φ`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (PhiMulHyper R Φ) :=
  let ⟨a, b, hab⟩ := exists_pair_ne R; ⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩

/-- Additive abelian group structure on `PhiMulHyper R Φ` inherited from `R`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (PhiMulHyper R Φ) where
  add_assoc a b c := PhiMulHyper.ext (add_assoc a.val b.val c.val)
  zero_add a := PhiMulHyper.ext (zero_add a.val)
  add_zero a := PhiMulHyper.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := PhiMulHyper.ext (zero_nsmul a.val)
  nsmul_succ n a := PhiMulHyper.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := PhiMulHyper.ext (zero_zsmul a.val)
  zsmul_succ' n a := PhiMulHyper.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := PhiMulHyper.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := PhiMulHyper.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := PhiMulHyper.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := PhiMulHyper.ext (add_comm a.val b.val)

/-- Dasgupta's `Φ`-hypermultiplication `x ∘ y = (fun a ↦ ⟨x.val * a * y.val⟩) '' Φ`. -/
instance instHyperMul [Mul R] : HyperMul (PhiMulHyper R Φ) where
  hmul x y := (fun a ↦ ⟨x.val * a * y.val⟩) '' Φ

theorem hmul_def [Mul R] (x y : PhiMulHyper R Φ) :
    HyperMul.hmul x y = (fun a ↦ ⟨x.val * a * y.val⟩) '' Φ := rfl

@[grind =] theorem mem_hmul_iff [Mul R] {z x y : PhiMulHyper R Φ} :
    z ∈ HyperMul.hmul x y ↔ ∃ a ∈ Φ, x.val * a * y.val = z.val := by
  simp [hmul_def, PhiMulHyper.ext_iff]

/-- Every `NonUnitalRing R` and nonempty `Φ : Set R` induces a `NonUnitalMulHyperring` on
`PhiMulHyper R Φ`. -/
instance instNonUnitalMulHyperring [NonUnitalRing R] [hΦ : Nonempty Φ] :
    NonUnitalMulHyperring (PhiMulHyper R Φ) where
  hmul_nonempty x y := let ⟨⟨a, ha⟩⟩ := hΦ; ⟨⟨x.val * a * y.val⟩, mem_hmul_iff.mpr ⟨a, ha, rfl⟩⟩
  hmul_assoc x y z := by
    ext w; simp only [mem_hmulRight_iff, mem_hmulLeft_iff, mem_hmul_iff]
    constructor
    · rintro ⟨u, ⟨a, ha, hu⟩, b, hb, hw⟩
      exact ⟨⟨y.val * b * z.val⟩, ⟨b, hb, rfl⟩, a, ha, by rw [← hw, ← hu]; simp only [mul_assoc]⟩
    · rintro ⟨v, ⟨b, hb, hv⟩, a, ha, hw⟩
      exact ⟨⟨x.val * a * y.val⟩, ⟨a, ha, rfl⟩, b, hb, by rw [← hw, ← hv]; simp only [mul_assoc]⟩
  neg_hmul x y := by
    ext w; simp only [mem_hmul_iff, Set.mem_neg, val_neg, neg_mul, neg_eq_iff_eq_neg]
  hmul_neg x y := by
    ext w; simp only [mem_hmul_iff, Set.mem_neg, val_neg, mul_neg, neg_eq_iff_eq_neg]
  add_hmul_subset x y z w hw := by
    rcases mem_hmul_iff.mp hw with ⟨a, ha, hwa⟩
    refine ⟨⟨y.val * a * x.val⟩, mem_hmul_iff.mpr ⟨a, ha, rfl⟩, ⟨z.val * a * x.val⟩,
      mem_hmul_iff.mpr ⟨a, ha, rfl⟩, PhiMulHyper.ext ?_⟩
    rw [val_add, ← right_distrib, ← right_distrib]; exact hwa
  hmul_add_subset x y z w hw := by
    rcases mem_hmul_iff.mp hw with ⟨a, ha, hwa⟩
    refine ⟨⟨x.val * a * y.val⟩, mem_hmul_iff.mpr ⟨a, ha, rfl⟩, ⟨x.val * a * z.val⟩,
      mem_hmul_iff.mpr ⟨a, ha, rfl⟩, PhiMulHyper.ext ?_⟩
    rw [val_add, ← left_distrib]; exact hwa

/-- `PhiMulHyper R Φ` is bilaterally zero-absorbing for every `NonUnitalRing R` and
`[Nonempty Φ]`. -/
instance instIsZeroAbsorbing [NonUnitalRing R] [hΦ : Nonempty Φ] :
    IsZeroAbsorbing (PhiMulHyper R Φ) where
  zero_hmul x := by
    let ⟨⟨a₀, ha₀⟩⟩ := hΦ
    ext z; simp only [mem_hmul_iff, val_zero, zero_mul, Set.mem_singleton_iff, PhiMulHyper.ext_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hz ↦ ⟨a₀, ha₀, hz.symm⟩⟩
  hmul_zero x := by
    let ⟨⟨a₀, ha₀⟩⟩ := hΦ
    ext z; simp only [mem_hmul_iff, val_zero, mul_zero, Set.mem_singleton_iff, PhiMulHyper.ext_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hz ↦ ⟨a₀, ha₀, hz.symm⟩⟩

/-- When `R` is a unital `Ring` and `1 ∈ Φ` (`[HasOneMem Φ]`), `PhiMulHyper R Φ` is a unital
`MulHyperring`. -/
instance instMulHyperring [Ring R] [HasOneMem Φ] : MulHyperring (PhiMulHyper R Φ) where
  toNonUnitalMulHyperring := @instNonUnitalMulHyperring R Φ _ (HasOneMem.toNonempty Φ)
  mem_one_hmul x := mem_hmul_iff.mpr ⟨1, HasOneMem.one_mem, by simp⟩
  mem_hmul_one x := mem_hmul_iff.mpr ⟨1, HasOneMem.one_mem, by simp⟩

/-- `PhiMulHyper R Φ` is bilaterally zero-absorbing whenever `[Ring R]` and `[HasOneMem Φ]`. -/
instance instIsZeroAbsorbingOfHasOneMem [Ring R] [HasOneMem Φ] :
    IsZeroAbsorbing (PhiMulHyper R Φ) :=
  @instIsZeroAbsorbing R Φ _ (HasOneMem.toNonempty Φ)

/-- When `R` is a `CommRing` and `1 ∈ Φ` (`[HasOneMem Φ]`), `PhiMulHyper R Φ` is a
`CommMulHyperring`. -/
instance instCommMulHyperring [CommRing R] [HasOneMem Φ] : CommMulHyperring (PhiMulHyper R Φ) where
  hmul_comm x y := by
    ext z; simp only [mem_hmul_iff]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [← h]; ring⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [← h]; ring⟩⟩

/-- When `R` is an integral domain with `1 ∈ Φ` and `0 ∉ Φ`, `PhiMulHyper R Φ` is a hyperdomain.
-/
theorem isHyperdomain [CommRing R] [IsDomain R] [HasOneMem Φ] (h0 : (0 : R) ∉ Φ) :
    IsHyperdomain (PhiMulHyper R Φ) where
  one_ne_zero h := one_ne_zero (congrArg val h)
  eq_zero_or_eq_zero_of_zero_mem_hmul {x y} h := by
    rcases mem_hmul_iff.mp h with ⟨a, haΦ, hxa⟩
    rw [val_zero] at hxa
    have ha0 : a ≠ 0 := fun ha ↦ h0 (ha ▸ haΦ)
    rcases mul_eq_zero.mp hxa with hxa0 | hy0
    · rcases mul_eq_zero.mp hxa0 with hx0 | ha_eq
      · exact .inl (PhiMulHyper.ext hx0)
      · exact (ha0 ha_eq).elim
    · exact .inr (PhiMulHyper.ext hy0)

end Basic

/-- Nontrivial multivalued `CommMulHyperring` witness that is not strongly distributive: on
`PhiMulHyper ℤ {1, 2}`, `(1 + 1) ∘ 1 = {2, 4}` is a strict subset of `1 ∘ 1 + 1 ∘ 1 = {2, 3, 4}`. -/
theorem exists_commMulHyperring_not_isStronglyDistributive :
    ¬ IsStronglyDistributive (PhiMulHyper ℤ ({1, 2} : Set ℤ)) := by
  intro hsd
  have hmem : (⟨3⟩ : PhiMulHyper ℤ ({1, 2} : Set ℤ)) ∈
      HyperMul.hmul (1 : PhiMulHyper ℤ ({1, 2} : Set ℤ)) 1 +
        HyperMul.hmul (1 : PhiMulHyper ℤ ({1, 2} : Set ℤ)) 1 :=
    ⟨⟨1⟩, mem_hmul_iff.mpr ⟨1, by simp, by decide⟩,
     ⟨2⟩, mem_hmul_iff.mpr ⟨2, by simp, by decide⟩, rfl⟩
  rw [← IsStronglyDistributive.add_hmul, mem_hmul_iff] at hmem
  rcases hmem with ⟨a, ha, haeq⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, val_add, val_one] at ha haeq
  rcases ha with rfl | rfl <;> omega

end PhiMulHyper

end MulHyper

end PaperLib
