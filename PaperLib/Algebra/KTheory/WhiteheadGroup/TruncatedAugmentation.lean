module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.Algebra.MonoidAlgebra.Units

import Mathlib.Algebra.Ring.Int.Units

/-!
# Truncated Augmentation Quotients `ℤ[A] / I(A)²` and Their Units

For any commutative group `A` with integral augmentation ideal
`I(A) = ker(ε_A : ℤ[A] → ℤ)`, this module studies the truncated augmentation quotient
`Q_A = ℤ[A] / I(A)²`. It constructs a canonical ring isomorphism
`Q_A ≃+* TrivSqZeroExt ℤ (Additive A)`, deduces the additive isomorphism `A ≃+ I(A) / I(A)²`,
characterizes units in `Q_A`, establishes the group isomorphism `(Q_A)ˣ ≃* ℤˣ × A`, and proves
functoriality and naturality along homomorphisms of commutative groups.

## Main declarations

* `TauCeti.TruncatedAugQuotient.instModuleIntOppositeAdditive`,
  `TauCeti.TruncatedAugQuotient.instIsCentralScalarIntAdditive`: scoped symmetric `ℤ`-module
  structure on `Additive A` for `TrivSqZeroExt ℤ (Additive A)`.
* `TauCeti.augIdealInt`, `TauCeti.TruncatedAugQuotient`: integral augmentation ideal `I(A)` and
  truncated augmentation quotient `Q_A = ℤ[A] / I(A)²`.
* `TauCeti.truncatedAugQuotientRingEquiv`, `TauCeti.augIdealModSqEquiv`: canonical ring
  isomorphism `Q_A ≃+* TrivSqZeroExt ℤ (Additive A)` and additive isomorphism `A ≃+ I(A) / I(A)²`.
* `TauCeti.isUnit_truncatedAugQuotient_iff`, `TauCeti.truncatedAugUnitsEquiv`: unit criterion
  in `Q_A` and canonical unit-group isomorphism `(Q_A)ˣ ≃* ℤˣ × A`.
* `TauCeti.truncatedAugQuotientMap`: functoriality of `Q_A` and naturality of the ring and unit
  isomorphisms.
-/

public section

noncomputable section

universe u v w

namespace TauCeti

/-! ## Truncated augmentation quotient `ℤ[A] / I(A)²` and its units -/

section TruncatedAugmentation

namespace TruncatedAugQuotient

/-- Right `ℤ`-module structure on `Additive A` agreeing with `zsmul`, enabling the commutative
ring structure on `TrivSqZeroExt ℤ (Additive A)`. -/
scoped instance instModuleIntOppositeAdditive (A : Type u) [CommGroup A] :
    Module ℤᵐᵒᵖ (Additive A) :=
  Module.compHom (Additive A) ((RingHom.id ℤ).fromOpposite fun _ _ ↦ Commute.all _ _)

/-- Symmetric `ℤ`-scalar action on `Additive A` for `TrivSqZeroExt ℤ (Additive A)`. -/
scoped instance instIsCentralScalarIntAdditive (A : Type u) [CommGroup A] :
    IsCentralScalar ℤ (Additive A) :=
  ⟨fun _ _ ↦ rfl⟩

end TruncatedAugQuotient

open scoped TruncatedAugQuotient

/-- The integral augmentation ideal `I(A) = ker(ε_A : ℤ[A] → ℤ)` of a commutative group `A`. -/
def augIdealInt (A : Type u) [CommGroup A] : Ideal (MonoidAlgebra ℤ A) :=
  RingHom.ker (MonoidAlgebra.augmentation ℤ A)

/-- `augIdealInt A` is the kernel of `TauCeti.MonoidAlgebra.augmentation ℤ A`. -/
theorem augIdealInt_def (A : Type u) [CommGroup A] :
    augIdealInt A = RingHom.ker (MonoidAlgebra.augmentation ℤ A) := by
  rfl

/-- An element of `ℤ[A]` lies in `augIdealInt A` if and only if its augmentation is `0`. -/
@[simp, grind =]
theorem mem_augIdealInt_iff {A : Type u} [CommGroup A] {x : MonoidAlgebra ℤ A} :
    x ∈ augIdealInt A ↔ MonoidAlgebra.augmentation ℤ A x = 0 :=
  RingHom.mem_ker

/-- The **truncated augmentation quotient** `Q_A = ℤ[A] / I(A)²` of a commutative group `A`. -/
abbrev TruncatedAugQuotient (A : Type u) [CommGroup A] : Type u :=
  MonoidAlgebra ℤ A ⧸ augIdealInt A ^ 2

private def toTrivSqZeroMonoidHom (A : Type u) [CommGroup A] :
    A →* TrivSqZeroExt ℤ (Additive A) where
  toFun a := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (Additive.ofMul a)
  map_one' := by simp
  map_mul' a b := by
    ext
    · simp
    · simp [ofMul_mul, add_comm]

private def toTrivSqZeroRingHom (A : Type u) [CommGroup A] :
    MonoidAlgebra ℤ A →+* TrivSqZeroExt ℤ (Additive A) :=
  MonoidAlgebra.liftNCRingHom (TrivSqZeroExt.inlHom ℤ (Additive A)) (toTrivSqZeroMonoidHom A)
    fun _ _ ↦ Commute.all _ _

private lemma toTrivSqZeroRingHom_single {A : Type u} [CommGroup A] (a : A) (m : ℤ) :
    toTrivSqZeroRingHom A (MonoidAlgebra.single a m) =
      TrivSqZeroExt.inl m + TrivSqZeroExt.inr (m • Additive.ofMul a) := by
  simp only [toTrivSqZeroRingHom, MonoidAlgebra.liftNCRingHom_single, TrivSqZeroExt.inlHom_apply,
    toTrivSqZeroMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk, mul_add, ← TrivSqZeroExt.inl_mul,
    mul_one, TrivSqZeroExt.inl_mul_inr]

private lemma fst_toTrivSqZeroRingHom {A : Type u} [CommGroup A] (x : MonoidAlgebra ℤ A) :
    (toTrivSqZeroRingHom A x).fst = MonoidAlgebra.augmentation ℤ A x := by
  have hcomp :
      (TrivSqZeroExt.fstHom ℤ ℤ (Additive A)).toRingHom.comp (toTrivSqZeroRingHom A) =
        MonoidAlgebra.augmentation ℤ A := by
    apply MonoidAlgebra.ringHom_ext
    · intro m
      change ((toTrivSqZeroRingHom A) (MonoidAlgebra.single 1 m)).fst =
        MonoidAlgebra.augmentation ℤ A (MonoidAlgebra.single 1 m)
      simp [toTrivSqZeroRingHom_single]
    · intro a
      change ((toTrivSqZeroRingHom A) (MonoidAlgebra.single a 1)).fst =
        MonoidAlgebra.augmentation ℤ A (MonoidAlgebra.single a 1)
      simp [toTrivSqZeroRingHom_single]
  exact RingHom.congr_fun hcomp x

private lemma augIdealInt_sq_le_ker_toTrivSqZeroRingHom (A : Type u) [CommGroup A] :
    augIdealInt A ^ 2 ≤ RingHom.ker (toTrivSqZeroRingHom A) := by
  rw [pow_two, Ideal.mul_le]
  intro x hx y hy
  rw [RingHom.mem_ker, map_mul]
  have hx' : toTrivSqZeroRingHom A x = TrivSqZeroExt.inr (toTrivSqZeroRingHom A x).snd := by
    ext
    · rw [fst_toTrivSqZeroRingHom, mem_augIdealInt_iff.mp hx, TrivSqZeroExt.fst_inr]
    · simp
  have hy' : toTrivSqZeroRingHom A y = TrivSqZeroExt.inr (toTrivSqZeroRingHom A y).snd := by
    ext
    · rw [fst_toTrivSqZeroRingHom, mem_augIdealInt_iff.mp hy, TrivSqZeroExt.fst_inr]
    · simp
  rw [hx', hy', TrivSqZeroExt.inr_mul_inr]

private lemma single_sub_one_mem_augIdealInt {A : Type u} [CommGroup A] (a : A) :
    MonoidAlgebra.single a (1 : ℤ) - 1 ∈ augIdealInt A := by
  rw [mem_augIdealInt_iff, map_sub, map_one, MonoidAlgebra.augmentation_single, sub_self]

private def deltaAddHom (A : Type u) [CommGroup A] : Additive A →+ TruncatedAugQuotient A where
  toFun x :=
    Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single (Additive.toMul x) 1 - 1)
  map_zero' := by
    rw [toMul_zero, ← MonoidAlgebra.one_def, sub_self, map_zero]
  map_add' x y := by
    rw [toMul_add, ← sub_eq_zero, ← map_add, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    have hid :
        (MonoidAlgebra.single (Additive.toMul x * Additive.toMul y) (1 : ℤ) - 1) -
            ((MonoidAlgebra.single (Additive.toMul x) 1 - 1) +
              (MonoidAlgebra.single (Additive.toMul y) 1 - 1)) =
          (MonoidAlgebra.single (Additive.toMul x) 1 - 1) *
            (MonoidAlgebra.single (Additive.toMul y) 1 - 1) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul]
      abel
    rw [hid]
    exact Ideal.mul_mem_mul (single_sub_one_mem_augIdealInt _) (single_sub_one_mem_augIdealInt _)

private def truncatedAugQuotientFwd (A : Type u) [CommGroup A] :
    TruncatedAugQuotient A →+* TrivSqZeroExt ℤ (Additive A) :=
  Ideal.Quotient.lift (augIdealInt A ^ 2) (toTrivSqZeroRingHom A)
    (augIdealInt_sq_le_ker_toTrivSqZeroRingHom A)

private def truncatedAugQuotientInvAddHom (A : Type u) [CommGroup A] :
    TrivSqZeroExt ℤ (Additive A) →+ TruncatedAugQuotient A where
  toFun x :=
    Ideal.Quotient.mk (augIdealInt A ^ 2)
      (MonoidAlgebra.single 1 x.fst + (MonoidAlgebra.single (Additive.toMul x.snd) 1 - 1))
  map_zero' := by
    simp [← MonoidAlgebra.one_def]
  map_add' x y := by
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, MonoidAlgebra.single_add]
    change Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single 1 x.fst) +
        Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single 1 y.fst) +
        deltaAddHom A (x.snd + y.snd) =
      (Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single 1 x.fst) +
        deltaAddHom A x.snd) +
      (Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single 1 y.fst) +
        deltaAddHom A y.snd)
    rw [map_add (deltaAddHom A)]
    abel

/-- Canonical ring isomorphism `Υ_A : ℤ[A] / I(A)² ≃+* TrivSqZeroExt ℤ (Additive A)` sending the
class of `m · a` to `(m, m • a)` and with inverse sending `(m, a)` to `m · 1̄ + (a - 1_A)`. -/
def truncatedAugQuotientRingEquiv (A : Type u) [CommGroup A] :
    TruncatedAugQuotient A ≃+* TrivSqZeroExt ℤ (Additive A) where
  toFun := truncatedAugQuotientFwd A
  invFun x :=
    Ideal.Quotient.mk (augIdealInt A ^ 2)
      (MonoidAlgebra.single 1 x.fst + (MonoidAlgebra.single (Additive.toMul x.snd) 1 - 1))
  left_inv q := by
    have hcomp :
        (truncatedAugQuotientInvAddHom A).comp (truncatedAugQuotientFwd A).toAddMonoidHom =
          AddMonoidHom.id (TruncatedAugQuotient A) := by
      refine AddMonoidHom.ext fun q' ↦ ?_
      induction q' using Quotient.inductionOn' with
      | h z =>
        change truncatedAugQuotientInvAddHom A
            (truncatedAugQuotientFwd A (Ideal.Quotient.mk (augIdealInt A ^ 2) z)) =
          Ideal.Quotient.mk (augIdealInt A ^ 2) z
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv =>
          simp only [map_add, hu, hv]
        | single a m =>
          change Ideal.Quotient.mk (augIdealInt A ^ 2)
              (MonoidAlgebra.single 1 (toTrivSqZeroRingHom A (MonoidAlgebra.single a m)).fst +
                (MonoidAlgebra.single
                  (Additive.toMul (toTrivSqZeroRingHom A (MonoidAlgebra.single a m)).snd) 1 - 1)) =
            Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single a m)
          rw [map_add]
          change Ideal.Quotient.mk (augIdealInt A ^ 2)
                (MonoidAlgebra.single 1 (toTrivSqZeroRingHom A (MonoidAlgebra.single a m)).fst) +
              deltaAddHom A (toTrivSqZeroRingHom A (MonoidAlgebra.single a m)).snd =
            Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single a m)
          rw [toTrivSqZeroRingHom_single]
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            map_zsmul]
          have hzsmul (b : A) : m • MonoidAlgebra.single b (1 : ℤ) = MonoidAlgebra.single b m := by
            induction m using Int.induction_on with
            | zero => simp
            | succ k hk => rw [add_smul, one_smul, hk, MonoidAlgebra.single_add]
            | pred k hk => rw [sub_smul, one_smul, hk, ← MonoidAlgebra.single_sub]
          have h1 : MonoidAlgebra.single (1 : A) m = m • (1 : MonoidAlgebra ℤ A) := by
            rw [MonoidAlgebra.one_def, hzsmul]
          have ha : MonoidAlgebra.single a m = m • MonoidAlgebra.single a (1 : ℤ) :=
            (hzsmul a).symm
          rw [h1, ha, map_zsmul, map_zsmul, ← smul_add]
          congr 1
          change Ideal.Quotient.mk (augIdealInt A ^ 2) 1 +
              Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single a 1 - 1) = _
          rw [← map_add, add_sub_cancel]
    exact DFunLike.congr_fun hcomp q
  right_inv x := by
    change toTrivSqZeroRingHom A
        (MonoidAlgebra.single 1 x.fst + (MonoidAlgebra.single (Additive.toMul x.snd) 1 - 1)) = x
    rw [map_add, map_sub, map_one, toTrivSqZeroRingHom_single, toTrivSqZeroRingHom_single]
    ext <;> simp
  map_mul' := map_mul (truncatedAugQuotientFwd A)
  map_add' := map_add (truncatedAugQuotientFwd A)

/-- On the quotient class of `MonoidAlgebra.single a m`, `truncatedAugQuotientRingEquiv A`
evaluates to `inl m + inr (m • ofMul a)`. -/
@[simp]
theorem truncatedAugQuotientRingEquiv_mk_single (A : Type u) [CommGroup A] (a : A) (m : ℤ) :
    truncatedAugQuotientRingEquiv A
        (Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single a m)) =
      TrivSqZeroExt.inl m + TrivSqZeroExt.inr (m • Additive.ofMul a) :=
  toTrivSqZeroRingHom_single a m

/-- Inverse formula for `truncatedAugQuotientRingEquiv A`. -/
@[simp]
theorem truncatedAugQuotientRingEquiv_symm_apply (A : Type u) [CommGroup A]
    (x : TrivSqZeroExt ℤ (Additive A)) :
    (truncatedAugQuotientRingEquiv A).symm x =
      Ideal.Quotient.mk (augIdealInt A ^ 2)
        (MonoidAlgebra.single 1 x.fst + (MonoidAlgebra.single (Additive.toMul x.snd) 1 - 1)) := by
  rfl

/-- First coordinate of `truncatedAugQuotientRingEquiv A` on a quotient class equals the
augmentation. -/
@[simp]
theorem fst_truncatedAugQuotientRingEquiv_mk (A : Type u) [CommGroup A] (z : MonoidAlgebra ℤ A) :
    (truncatedAugQuotientRingEquiv A (Ideal.Quotient.mk (augIdealInt A ^ 2) z)).fst =
      MonoidAlgebra.augmentation ℤ A z :=
  fst_toTrivSqZeroRingHom z

/-- Canonical additive group isomorphism `A ≃+ I(A) / I(A)²` (realized as the image of `I(A)` in
`ℤ[A] / I(A)²`) sending `a` to `(a - 1) mod I(A)²`. -/
def augIdealModSqEquiv (A : Type u) [CommGroup A] :
    Additive A ≃+ Ideal.map (Ideal.Quotient.mk (augIdealInt A ^ 2)) (augIdealInt A) where
  toFun x :=
    ⟨deltaAddHom A x, Ideal.mem_map_of_mem _ (single_sub_one_mem_augIdealInt (Additive.toMul x))⟩
  invFun q := (truncatedAugQuotientRingEquiv A q.1).snd
  left_inv x := by
    change (truncatedAugQuotientRingEquiv A
      (Ideal.Quotient.mk (augIdealInt A ^ 2)
        (MonoidAlgebra.single (Additive.toMul x) 1 - 1))).snd = x
    rw [map_sub, map_one, map_sub, map_one, truncatedAugQuotientRingEquiv_mk_single]
    simp
  right_inv q := by
    rcases q with ⟨q, hq⟩
    have hfst : (truncatedAugQuotientRingEquiv A q).fst = 0 := by
      have hle :
          Ideal.map (Ideal.Quotient.mk (augIdealInt A ^ 2)) (augIdealInt A) ≤
            RingHom.ker
              ((TrivSqZeroExt.fstHom ℤ ℤ (Additive A)).toRingHom.comp
                (truncatedAugQuotientRingEquiv A).toRingHom) := by
        rw [Ideal.map_le_iff_le_comap]
        intro z hz
        rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply]
        change (truncatedAugQuotientRingEquiv A (Ideal.Quotient.mk (augIdealInt A ^ 2) z)).fst = 0
        rw [fst_truncatedAugQuotientRingEquiv_mk]
        exact mem_augIdealInt_iff.mp hz
      exact RingHom.mem_ker.mp (hle hq)
    apply Subtype.ext
    dsimp only
    conv_rhs => rw [← (truncatedAugQuotientRingEquiv A).symm_apply_apply q]
    rw [truncatedAugQuotientRingEquiv_symm_apply, hfst, MonoidAlgebra.single_zero, zero_add]
    rfl
  map_add' x y := Subtype.ext (map_add (deltaAddHom A) x y)

/-- Forward formula for `augIdealModSqEquiv A`: `a` maps to `(a - 1) mod I(A)²`. -/
@[simp]
theorem coe_augIdealModSqEquiv_apply (A : Type u) [CommGroup A] (x : Additive A) :
    (augIdealModSqEquiv A x : TruncatedAugQuotient A) =
      Ideal.Quotient.mk (augIdealInt A ^ 2)
        (MonoidAlgebra.single (Additive.toMul x) 1 - 1) := by
  rfl

/-- Inverse formula for `augIdealModSqEquiv A`. -/
@[simp]
theorem augIdealModSqEquiv_symm_apply (A : Type u) [CommGroup A]
    (q : Ideal.map (Ideal.Quotient.mk (augIdealInt A ^ 2)) (augIdealInt A)) :
    (augIdealModSqEquiv A).symm q = (truncatedAugQuotientRingEquiv A q.1).snd := by
  rfl

/-- An element `q ∈ ℤ[A] / I(A)²` is a unit if and only if its `ℤ`-component under
`truncatedAugQuotientRingEquiv A` is a unit in `ℤ` (i.e. `±1`). -/
theorem isUnit_truncatedAugQuotient_iff {A : Type u} [CommGroup A] (q : TruncatedAugQuotient A) :
    IsUnit q ↔ IsUnit (truncatedAugQuotientRingEquiv A q).fst :=
  (isUnit_map_iff (truncatedAugQuotientRingEquiv A) q).symm.trans
    TrivSqZeroExt.isUnit_iff_isUnit_fst

private lemma int_unit_val_mul_self (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

private def trivSqZeroIntUnitsEquiv (A : Type u) [CommGroup A] :
    (TrivSqZeroExt ℤ (Additive A))ˣ ≃* ℤˣ × A where
  toFun u :=
    let ε : ℤˣ := Units.map (TrivSqZeroExt.fstHom ℤ ℤ (Additive A)).toRingHom.toMonoidHom u
    (ε, Additive.toMul ((ε : ℤ) • (u : TrivSqZeroExt ℤ (Additive A)).snd))
  invFun p :=
    { val := TrivSqZeroExt.inl (p.1 : ℤ) + TrivSqZeroExt.inr ((p.1 : ℤ) • Additive.ofMul p.2)
      inv := TrivSqZeroExt.inl (p.1 : ℤ) + TrivSqZeroExt.inr (-((p.1 : ℤ) • Additive.ofMul p.2))
      val_inv := by
        ext
        · simp [int_unit_val_mul_self]
        · simp [op_smul_eq_smul, smul_neg]
      inv_val := by
        ext
        · simp [int_unit_val_mul_self]
        · simp [op_smul_eq_smul, smul_neg] }
  left_inv u := by
    let ε : ℤˣ := Units.map (TrivSqZeroExt.fstHom ℤ ℤ (Additive A)).toRingHom.toMonoidHom u
    have hfst : (u : TrivSqZeroExt ℤ (Additive A)).fst = (ε : ℤ) := rfl
    apply Units.ext
    ext
    · simp [hfst]
    · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        ofMul_toMul, ← mul_smul, int_unit_val_mul_self, one_smul]
  right_inv p := by
    rcases p with ⟨ε, a⟩
    apply Prod.ext
    · ext
      simp
    · change Additive.toMul
        (((TrivSqZeroExt.inl (ε : ℤ) +
            TrivSqZeroExt.inr ((ε : ℤ) • Additive.ofMul a)).fst) •
          (TrivSqZeroExt.inl (ε : ℤ) +
            TrivSqZeroExt.inr ((ε : ℤ) • Additive.ofMul a)).snd) = a
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        ← mul_smul, int_unit_val_mul_self, one_smul, toMul_ofMul]
  map_mul' u v := by
    let ε₁ : ℤˣ := Units.map (TrivSqZeroExt.fstHom ℤ ℤ (Additive A)).toRingHom.toMonoidHom u
    let ε₂ : ℤˣ := Units.map (TrivSqZeroExt.fstHom ℤ ℤ (Additive A)).toRingHom.toMonoidHom v
    have hu : (u : TrivSqZeroExt ℤ (Additive A)).fst = (ε₁ : ℤ) := rfl
    have hv : (v : TrivSqZeroExt ℤ (Additive A)).fst = (ε₂ : ℤ) := rfl
    apply Prod.ext
    · rfl
    · dsimp only [Prod.snd_mul]
      rw [Units.val_mul, TrivSqZeroExt.snd_mul, hu, hv, op_smul_eq_smul, map_mul,
        Units.val_mul, smul_add, ← mul_smul, ← mul_smul]
      have h1 : (ε₁ : ℤ) * (ε₂ : ℤ) * (ε₁ : ℤ) = (ε₂ : ℤ) := by
        rw [mul_right_comm, int_unit_val_mul_self, one_mul]
      have h2 : (ε₁ : ℤ) * (ε₂ : ℤ) * (ε₂ : ℤ) = (ε₁ : ℤ) := by
        rw [mul_assoc, int_unit_val_mul_self, mul_one]
      rw [h1, h2, add_comm, toMul_add]

/-- Canonical group isomorphism `Θ_A : (ℤ[A] / I(A)²)ˣ ≃* ℤˣ × A` sending a unit with expansion
`(ε, a)` in `ℤ ⊕ A` to `(ε, a^ε)`. -/
def truncatedAugUnitsEquiv (A : Type u) [CommGroup A] :
    (TruncatedAugQuotient A)ˣ ≃* ℤˣ × A :=
  (Units.mapEquiv (truncatedAugQuotientRingEquiv A).toMulEquiv).trans (trivSqZeroIntUnitsEquiv A)

/-- First component of `truncatedAugUnitsEquiv A u` has underlying integer
`(truncatedAugQuotientRingEquiv A u).fst`. -/
@[simp]
theorem coe_fst_truncatedAugUnitsEquiv (A : Type u) [CommGroup A]
    (u : (TruncatedAugQuotient A)ˣ) :
    ((truncatedAugUnitsEquiv A u).1 : ℤ) =
      (truncatedAugQuotientRingEquiv A (u : TruncatedAugQuotient A)).fst := by
  rfl

/-- Second component formula for `truncatedAugUnitsEquiv A`. -/
theorem snd_truncatedAugUnitsEquiv (A : Type u) [CommGroup A] (u : (TruncatedAugQuotient A)ˣ) :
    (truncatedAugUnitsEquiv A u).2 =
      Additive.toMul
        (((truncatedAugQuotientRingEquiv A (u : TruncatedAugQuotient A)).fst) •
          (truncatedAugQuotientRingEquiv A (u : TruncatedAugQuotient A)).snd) := by
  rfl

/-- On monomial units `ε a + I(A)²` (`ε ∈ ℤˣ`, `a ∈ A`), `truncatedAugUnitsEquiv A` evaluates to
`(ε, a)`. -/
@[simp, grind =]
theorem truncatedAugUnitsEquiv_unitsSingle (A : Type u) [CommGroup A] (ε : ℤˣ) (a : A) :
    truncatedAugUnitsEquiv A
        (Units.map (↑(Ideal.Quotient.mk (augIdealInt A ^ 2)))
          (MonoidAlgebra.unitsSingle (ε, toUnits a))) =
      (ε, a) := by
  have hval :
      ((Units.map (↑(Ideal.Quotient.mk (augIdealInt A ^ 2)))
          (MonoidAlgebra.unitsSingle (ε, toUnits a)) : (TruncatedAugQuotient A)ˣ) :
        TruncatedAugQuotient A) =
      Ideal.Quotient.mk (augIdealInt A ^ 2) (MonoidAlgebra.single a (ε : ℤ)) := by
    simp
  apply Prod.ext
  · apply Units.ext
    rw [coe_fst_truncatedAugUnitsEquiv, hval, truncatedAugQuotientRingEquiv_mk_single]
    simp
  · rw [snd_truncatedAugUnitsEquiv, hval, truncatedAugQuotientRingEquiv_mk_single]
    dsimp only
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      ← mul_smul, int_unit_val_mul_self, one_smul, toMul_ofMul]

/-- Inverse formula for `truncatedAugUnitsEquiv A`: `(ε, a)` maps to the unit class of the
monomial unit `ε a` modulo `I(A)²`. -/
@[simp, grind =]
theorem truncatedAugUnitsEquiv_symm_apply (A : Type u) [CommGroup A] (p : ℤˣ × A) :
    (truncatedAugUnitsEquiv A).symm p =
      Units.map (↑(Ideal.Quotient.mk (augIdealInt A ^ 2)))
        (MonoidAlgebra.unitsSingle (p.1, toUnits p.2)) := by
  rw [MulEquiv.symm_apply_eq, truncatedAugUnitsEquiv_unitsSingle]

/-- Functorial ring homomorphism `Q_A →+* Q_B` induced by a homomorphism `f : A →* B` of
commutative groups. -/
def truncatedAugQuotientMap {A : Type u} {B : Type v} [CommGroup A] [CommGroup B] (f : A →* B) :
    TruncatedAugQuotient A →+* TruncatedAugQuotient B :=
  Ideal.Quotient.lift (augIdealInt A ^ 2)
    ((Ideal.Quotient.mk (augIdealInt B ^ 2)).comp (MonoidAlgebra.mapDomainRingHom ℤ f)) <| by
      change augIdealInt A ^ 2 ≤
        RingHom.ker
          ((Ideal.Quotient.mk (augIdealInt B ^ 2)).comp (MonoidAlgebra.mapDomainRingHom ℤ f))
      rw [pow_two, Ideal.mul_le]
      intro x hx y hy
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, pow_two, map_mul]
      have hmem (z : MonoidAlgebra ℤ A) (hz : z ∈ augIdealInt A) :
          MonoidAlgebra.mapDomainRingHom ℤ f z ∈ augIdealInt B := by
        rw [mem_augIdealInt_iff] at hz ⊢
        have hcomp :=
          RingHom.congr_fun (MonoidAlgebra.augmentation_comp_mapDomainRingHom ℤ f) z
        exact hcomp.trans hz
      exact Ideal.mul_mem_mul (hmem x hx) (hmem y hy)

/-- `truncatedAugQuotientMap f` acts via `mapDomainRingHom ℤ f` on representatives. -/
@[simp, grind =]
theorem truncatedAugQuotientMap_mk {A : Type u} {B : Type v} [CommGroup A] [CommGroup B]
    (f : A →* B) (z : MonoidAlgebra ℤ A) :
    truncatedAugQuotientMap f (Ideal.Quotient.mk (augIdealInt A ^ 2) z) =
      Ideal.Quotient.mk (augIdealInt B ^ 2) (MonoidAlgebra.mapDomainRingHom ℤ f z) := by
  rfl

/-- Composing `truncatedAugQuotientMap f` with the quotient projection agrees with
`MonoidAlgebra.mapDomainRingHom ℤ f` followed by the quotient projection. -/
theorem truncatedAugQuotientMap_comp_mk {A : Type u} {B : Type v} [CommGroup A] [CommGroup B]
    (f : A →* B) :
    (truncatedAugQuotientMap f).comp (Ideal.Quotient.mk (augIdealInt A ^ 2)) =
      (Ideal.Quotient.mk (augIdealInt B ^ 2)).comp (MonoidAlgebra.mapDomainRingHom ℤ f) := by
  rfl

/-- The identity group homomorphism induces the identity ring homomorphism on
`TruncatedAugQuotient A`. -/
@[simp]
theorem truncatedAugQuotientMap_id (A : Type u) [CommGroup A] :
    truncatedAugQuotientMap (MonoidHom.id A) = RingHom.id (TruncatedAugQuotient A) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun z ↦ ?_)
  simp

/-- `truncatedAugQuotientMap` preserves composition of group homomorphisms. -/
theorem truncatedAugQuotientMap_comp {A : Type u} {B : Type v} {C : Type w}
    [CommGroup A] [CommGroup B] [CommGroup C] (f : A →* B) (g : B →* C) :
    truncatedAugQuotientMap (g.comp f) =
      (truncatedAugQuotientMap g).comp (truncatedAugQuotientMap f) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun z ↦ ?_)
  simp [MonoidAlgebra.mapDomainRingHom_comp]

/-- Applying `truncatedAugQuotientMap f` followed by `truncatedAugQuotientMap g` agrees with
`truncatedAugQuotientMap (g.comp f)`. -/
@[simp, grind =]
theorem truncatedAugQuotientMap_apply_comp {A : Type u} {B : Type v} {C : Type w}
    [CommGroup A] [CommGroup B] [CommGroup C] (f : A →* B) (g : B →* C)
    (q : TruncatedAugQuotient A) :
    truncatedAugQuotientMap g (truncatedAugQuotientMap f q) =
      truncatedAugQuotientMap (g.comp f) q := by
  rw [truncatedAugQuotientMap_comp, RingHom.comp_apply]

/-- Naturality of `truncatedAugQuotientRingEquiv` with respect to homomorphisms `f : A →* B` of
commutative groups. -/
theorem truncatedAugQuotientRingEquiv_map {A : Type u} {B : Type v} [CommGroup A]
    [CommGroup B] (f : A →* B) (q : TruncatedAugQuotient A) :
    truncatedAugQuotientRingEquiv B (truncatedAugQuotientMap f q) =
      TrivSqZeroExt.inl (truncatedAugQuotientRingEquiv A q).fst +
        TrivSqZeroExt.inr
          (Additive.ofMul (f (Additive.toMul (truncatedAugQuotientRingEquiv A q).snd))) := by
  induction q using Quotient.inductionOn' with
  | h z =>
    change truncatedAugQuotientRingEquiv B
        (truncatedAugQuotientMap f (Ideal.Quotient.mk (augIdealInt A ^ 2) z)) =
      TrivSqZeroExt.inl
          (truncatedAugQuotientRingEquiv A (Ideal.Quotient.mk (augIdealInt A ^ 2) z)).fst +
        TrivSqZeroExt.inr
          (Additive.ofMul
            (f (Additive.toMul
              (truncatedAugQuotientRingEquiv A (Ideal.Quotient.mk (augIdealInt A ^ 2) z)).snd)))
    induction z using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, map_zero, map_zero, map_zero]
      ext <;> simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, map_add]
      ext
      · simp
      · simp [toMul_add, map_mul, ofMul_mul]
    | single a m =>
      rw [truncatedAugQuotientMap_mk]
      have hdom :
          MonoidAlgebra.mapDomainRingHom ℤ f (MonoidAlgebra.single a m) =
            MonoidAlgebra.single (f a) m := by
        simp
      rw [hdom, truncatedAugQuotientRingEquiv_mk_single, truncatedAugQuotientRingEquiv_mk_single]
      ext
      · simp
      · simp [toMul_zsmul, map_zpow, ofMul_zpow]

/-- Naturality of `truncatedAugUnitsEquiv` with respect to homomorphisms `f : A →* B` of
commutative groups. -/
theorem truncatedAugUnitsEquiv_map {A : Type u} {B : Type v} [CommGroup A] [CommGroup B]
    (f : A →* B) (u : (TruncatedAugQuotient A)ˣ) :
    truncatedAugUnitsEquiv B (Units.map (↑(truncatedAugQuotientMap f)) u) =
      ((truncatedAugUnitsEquiv A u).1, f (truncatedAugUnitsEquiv A u).2) := by
  apply Prod.ext
  · apply Units.ext
    rw [coe_fst_truncatedAugUnitsEquiv, coe_fst_truncatedAugUnitsEquiv]
    change (truncatedAugQuotientRingEquiv B (truncatedAugQuotientMap f u.1)).fst = _
    rw [truncatedAugQuotientRingEquiv_map]
    simp
  · rw [snd_truncatedAugUnitsEquiv, snd_truncatedAugUnitsEquiv]
    change Additive.toMul
        ((truncatedAugQuotientRingEquiv B (truncatedAugQuotientMap f u.1)).fst •
          (truncatedAugQuotientRingEquiv B (truncatedAugQuotientMap f u.1)).snd) = _
    rw [truncatedAugQuotientRingEquiv_map]
    simp [← ofMul_zpow, ← map_zpow, ← toMul_zsmul]

/-- Inverse naturality of `truncatedAugUnitsEquiv` with respect to homomorphisms `f : A →* B` of
commutative groups. -/
theorem map_truncatedAugUnitsEquiv_symm {A : Type u} {B : Type v} [CommGroup A] [CommGroup B]
    (f : A →* B) (p : ℤˣ × A) :
    Units.map (↑(truncatedAugQuotientMap f)) ((truncatedAugUnitsEquiv A).symm p) =
      (truncatedAugUnitsEquiv B).symm (p.1, f p.2) := by
  apply (truncatedAugUnitsEquiv B).injective
  rw [truncatedAugUnitsEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

end TruncatedAugmentation

end TauCeti

end
