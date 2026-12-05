/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Congruence.Hom

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pointed-Monoid Semiring Algebra

This module constructs the pointed-monoid semiring algebra
$\widetilde{D} \cong \mathbb{N}[D] / \langle 0 \equiv 1 \cdot 0_D \rangle$ of a pointed
monoid `D`, represented directly via finitely supported $\mathbb{N}$-valued functions on nonzero
elements `{d : D // d ≠ 0}`, together with:

1. Semiring structure (`PointedMonoidAlgebra.instSemiring` for `[MonoidWithZero D]`,
   `PointedMonoidAlgebra.instCommSemiring` for `[CommMonoidWithZero D]`).
2. Canonical embedding `PointedMonoidAlgebra.of : D →*₀ PointedMonoidAlgebra D` and coefficient
   API `PointedMonoidAlgebra.coeff`.
3. Universal equivalence `(D →*₀ S) ≃ (PointedMonoidAlgebra D →+* S)`
   (`PointedMonoidAlgebra.lift`, `PointedMonoidAlgebra.liftEquiv`).
4. Canonical isomorphism `(zeroCollapseCon D).Quotient ≃+* PointedMonoidAlgebra D`
   (`PointedMonoidAlgebra.monoidAlgebraQuotEquiv`) identifying `PointedMonoidAlgebra D` with
   $\mathbb{N}[D] / \langle 0 \equiv 1 \cdot 0_D \rangle$.

## Main declarations

- `Blueprint.PointedMonoidAlgebra`, `Blueprint.PointedMonoidAlgebra.of`,
  `Blueprint.PointedMonoidAlgebra.coeff`, `Blueprint.PointedMonoidAlgebra.lift`,
  `Blueprint.PointedMonoidAlgebra.liftEquiv`, `Blueprint.PointedMonoidAlgebra.zeroCollapseCon`,
  `Blueprint.PointedMonoidAlgebra.monoidAlgebraQuotEquiv`
-/

@[expose] public noncomputable section

namespace Blueprint

/-- The semiring-algebra $\widetilde{D} := \mathbb{N}[D]/\langle 0 \equiv 1 \cdot 0_D \rangle$
of a pointed monoid `D`, represented directly via finite formal $\mathbb{N}$-linear combinations
of nonzero elements of `D`. -/
@[ext]
structure PointedMonoidAlgebra (D : Type*) [Zero D] where
  /-- Underlying `Finsupp` supported on nonzero elements of `D`. -/
  toFinsupp : {d : D // d ≠ 0} →₀ ℕ

namespace PointedMonoidAlgebra

section Add

variable {D : Type*} [Zero D]

/-- Coefficient of `d : D` in `x : PointedMonoidAlgebra D` (`0` when `d = 0`). -/
def coeff (x : PointedMonoidAlgebra D) (d : D) : ℕ := by
  classical
  exact if h : d = 0 then 0 else x.toFinsupp ⟨d, h⟩

/-- Definitional unfolding of `PointedMonoidAlgebra.coeff`. -/
theorem coeff_def (x : PointedMonoidAlgebra D) (d : D) :
    x.coeff d = @dite ℕ (d = 0) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun h ↦ x.toFinsupp ⟨d, h⟩) := rfl

/-- Coefficient at `0 : D` vanishes identically. -/
@[simp, grind =]
theorem coeff_zero_elem (x : PointedMonoidAlgebra D) : x.coeff 0 = 0 := by
  classical
  simp [coeff]

/-- Coefficient at a nonzero element `d ≠ 0`. -/
@[simp, grind =]
theorem coeff_of_ne_zero (x : PointedMonoidAlgebra D) {d : D} (hd : d ≠ 0) :
    x.coeff d = x.toFinsupp ⟨d, hd⟩ := by
  classical
  simp [coeff, hd]

/-- Extensionality via `coeff` on all elements of `D`. -/
theorem ext_coeff {x y : PointedMonoidAlgebra D} (h : ∀ d : D, x.coeff d = y.coeff d) :
    x = y := by
  ext ⟨d, hd⟩
  simpa [coeff_of_ne_zero, hd] using h d

instance instInhabited : Inhabited (PointedMonoidAlgebra D) := ⟨⟨0⟩⟩

instance instZero : Zero (PointedMonoidAlgebra D) := ⟨⟨0⟩⟩

instance instAdd : Add (PointedMonoidAlgebra D) := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

instance instSMulNat : SMul ℕ (PointedMonoidAlgebra D) := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

/-- Definitional characterization of `0` in `PointedMonoidAlgebra D`. -/
@[simp, grind =]
theorem toFinsupp_zero : (0 : PointedMonoidAlgebra D).toFinsupp = 0 := rfl

/-- Definitional characterization of `+` in `PointedMonoidAlgebra D`. -/
@[simp, grind =]
theorem toFinsupp_add (x y : PointedMonoidAlgebra D) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

/-- Definitional characterization of `ℕ`-scalar multiplication in `PointedMonoidAlgebra D`. -/
@[simp, grind =]
theorem toFinsupp_nsmul (n : ℕ) (x : PointedMonoidAlgebra D) :
    (n • x).toFinsupp = n • x.toFinsupp := rfl

/-- Additive commutative monoid structure on `PointedMonoidAlgebra D`. -/
instance instAddCommMonoid : AddCommMonoid (PointedMonoidAlgebra D) where
  add := (· + ·)
  add_assoc a b c := by ext d; simp [add_assoc]
  zero := 0
  zero_add a := by ext d; simp
  add_zero a := by ext d; simp
  nsmul := (· • ·)
  nsmul_zero a := by ext d; simp
  nsmul_succ n a := by ext d; simp [succ_nsmul]
  add_comm a b := by ext d; simp [add_comm]

/-- `toFinsupp` as an additive monoid isomorphism. -/
def toFinsuppAddEquiv : PointedMonoidAlgebra D ≃+ ({d : D // d ≠ 0} →₀ ℕ) where
  toFun := toFinsupp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem coeff_zero (d : D) : (0 : PointedMonoidAlgebra D).coeff d = 0 := by
  classical
  by_cases hd : d = 0 <;> simp [hd]

@[simp]
theorem coeff_add (x y : PointedMonoidAlgebra D) (d : D) :
    (x + y).coeff d = x.coeff d + y.coeff d := by
  classical
  by_cases hd : d = 0 <;> simp [hd]

end Add

section Semiring

variable {D : Type*} [MulZeroOneClass D]

/-- Inclusion of `d : D` into `PointedMonoidAlgebra D` sending `0 ↦ 0` and `d ≠ 0` to `1 · d`. -/
def singleOne (d : D) : PointedMonoidAlgebra D := by
  classical
  exact if h : d = 0 then 0 else ⟨Finsupp.single ⟨d, h⟩ 1⟩

/-- Definitional unfolding of `singleOne`. -/
theorem singleOne_def (d : D) :
    singleOne d = @dite (PointedMonoidAlgebra D) (d = 0) (Classical.propDecidable _)
      (fun _ ↦ 0) (fun h ↦ ⟨Finsupp.single ⟨d, h⟩ 1⟩) := rfl

@[simp, grind =]
theorem singleOne_zero : singleOne (0 : D) = 0 := by
  classical
  simp [singleOne]

@[simp]
theorem toFinsupp_singleOne_of_ne_zero {d : D} (hd : d ≠ 0) :
    (singleOne d).toFinsupp = Finsupp.single ⟨d, hd⟩ 1 := by
  classical
  simp [singleOne, hd]

theorem coeff_singleOne_self {d : D} (hd : d ≠ 0) : (singleOne d).coeff d = 1 := by
  simp [hd]

@[simp]
theorem coeff_singleOne_ne {d e : D} (hne : d ≠ e) : (singleOne d).coeff e = 0 := by
  by_cases he : e = 0
  · subst he; exact coeff_zero_elem _
  · by_cases hd : d = 0
    · subst hd; simp [singleOne_zero]
    · simp only [coeff_of_ne_zero _ he, toFinsupp_singleOne_of_ne_zero hd]
      exact Finsupp.single_eq_of_ne (fun h ↦ hne (congrArg Subtype.val h).symm)

/-- Every element of `PointedMonoidAlgebra D` is a finite sum of `n • singleOne d`. -/
theorem eq_sum_singleOne (x : PointedMonoidAlgebra D) :
    x = x.toFinsupp.sum fun d n ↦ n • singleOne d.1 := by
  apply toFinsuppAddEquiv.injective
  change x.toFinsupp = toFinsuppAddEquiv (x.toFinsupp.sum fun d n ↦ n • singleOne d.1)
  rw [map_finsuppSum]
  ext ⟨e, he⟩
  classical
  rw [Finsupp.sum_apply, Finsupp.sum]
  rw [Finset.sum_congr rfl fun d _ ↦ by
    change ((x.toFinsupp d) • (singleOne d.1).toFinsupp) ⟨e, he⟩ = _
    rw [toFinsupp_singleOne_of_ne_zero d.2, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]]
  by_cases hm : ⟨e, he⟩ ∈ x.toFinsupp.support
  · rw [Finset.sum_eq_single ⟨e, he⟩
      (fun d _ hne ↦ by simp [hne]) (fun h ↦ absurd hm h)]
    simp
  · have hm0 : x.toFinsupp ⟨e, he⟩ = 0 := Finsupp.notMem_support_iff.mp hm
    rw [Finset.sum_eq_zero fun d hd ↦ by
      have hne : d ≠ ⟨e, he⟩ := fun h ↦ hm (h ▸ hd)
      simp [hne], hm0]

/-- Induction principle on `PointedMonoidAlgebra D` by `0` and adding `singleOne d`. -/
theorem induction {motive : PointedMonoidAlgebra D → Prop}
    (zero : motive 0)
    (add_singleOne : ∀ (d : D) (x : PointedMonoidAlgebra D),
      d ≠ 0 → motive x → motive (singleOne d + x))
    (x : PointedMonoidAlgebra D) : motive x := by
  have h : ∀ (f : {d : D // d ≠ 0} →₀ ℕ), motive ⟨f⟩ := by
    intro f
    induction f using Finsupp.induction with
    | zero => exact zero
    | single_add d n f _ hn ih =>
      clear hn
      induction n with
      | zero => simpa using ih
      | succ k ihk =>
        have hsum : (⟨Finsupp.single d (k + 1) + f⟩ : PointedMonoidAlgebra D) =
            singleOne d.1 + ⟨Finsupp.single d k + f⟩ := by
          apply PointedMonoidAlgebra.ext
          rw [toFinsupp_add, toFinsupp_singleOne_of_ne_zero d.2, Nat.add_comm k 1,
            Finsupp.single_add, add_assoc]
        rw [hsum]
        exact add_singleOne d.1 _ d.2 ihk
  exact h x.toFinsupp

instance instOne : One (PointedMonoidAlgebra D) := ⟨singleOne 1⟩

/-- Definitional characterization of `1` in `PointedMonoidAlgebra D`. -/
theorem one_def : (1 : PointedMonoidAlgebra D) = singleOne 1 := rfl

instance instMul : Mul (PointedMonoidAlgebra D) where
  mul x y :=
    x.toFinsupp.sum fun a m ↦
      y.toFinsupp.sum fun b n ↦ (m * n) • singleOne (a.1 * b.1)

theorem mul_eq_finsuppSum (x y : PointedMonoidAlgebra D) :
    x * y = x.toFinsupp.sum fun a m ↦ y.toFinsupp.sum fun b n ↦ (m * n) • singleOne (a.1 * b.1) :=
  rfl

theorem singleOne_mul_singleOne (a b : D) :
    singleOne a * singleOne b = singleOne (a * b) := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [mul_eq_finsuppSum]
  by_cases hb : b = 0
  · subst hb; simp [mul_eq_finsuppSum]
  rw [mul_eq_finsuppSum, toFinsupp_singleOne_of_ne_zero ha,
    Finsupp.sum_single_index (by simp), toFinsupp_singleOne_of_ne_zero hb,
    Finsupp.sum_single_index (by simp), mul_one, one_nsmul]

theorem singleOne_add_mul (a : D) (x y : PointedMonoidAlgebra D) :
    (singleOne a + x) * y = singleOne a * y + x * y := by
  classical
  by_cases ha : a = 0
  · subst ha
    have h0 : (0 : PointedMonoidAlgebra D) * y = 0 := by simp [mul_eq_finsuppSum]
    rw [singleOne_zero, zero_add, h0, zero_add]
  have hsum : (singleOne a + x).toFinsupp = Finsupp.single ⟨a, ha⟩ 1 + x.toFinsupp := by
    rw [toFinsupp_add, toFinsupp_singleOne_of_ne_zero ha]
  rw [mul_eq_finsuppSum, mul_eq_finsuppSum, mul_eq_finsuppSum, hsum]
  rw [Finsupp.sum_add_index' (by intro _; simp) (fun _ _ _ ↦ by
    simp only [← Finsupp.sum_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    rw [add_mul, add_nsmul])]
  rw [toFinsupp_singleOne_of_ne_zero ha]

theorem add_mul_distrib (x y z : PointedMonoidAlgebra D) :
    (x + y) * z = x * z + y * z := by
  induction x using induction with
  | zero =>
    have h0 : (0 : PointedMonoidAlgebra D) * z = 0 := by simp [mul_eq_finsuppSum]
    rw [zero_add, h0, zero_add]
  | add_singleOne a x' _ ih =>
    rw [add_assoc, singleOne_add_mul, singleOne_add_mul, ih, add_assoc]

theorem mul_singleOne_add (x : PointedMonoidAlgebra D) (b : D) (y : PointedMonoidAlgebra D) :
    x * (singleOne b + y) = x * singleOne b + x * y := by
  classical
  by_cases hb : b = 0
  · subst hb
    have h0 : x * (0 : PointedMonoidAlgebra D) = 0 := by simp [mul_eq_finsuppSum]
    rw [singleOne_zero, zero_add, h0, zero_add]
  have hsum : (singleOne b + y).toFinsupp = Finsupp.single ⟨b, hb⟩ 1 + y.toFinsupp := by
    rw [toFinsupp_add, toFinsupp_singleOne_of_ne_zero hb]
  rw [mul_eq_finsuppSum, mul_eq_finsuppSum, mul_eq_finsuppSum, hsum, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [toFinsupp_singleOne_of_ne_zero hb]
  exact Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by rw [mul_add, add_nsmul])

theorem mul_add_distrib (x y z : PointedMonoidAlgebra D) :
    x * (y + z) = x * y + x * z := by
  induction y using induction with
  | zero =>
    have h0 : x * (0 : PointedMonoidAlgebra D) = 0 := by simp [mul_eq_finsuppSum]
    rw [zero_add, h0, zero_add]
  | add_singleOne b y' _ ih =>
    rw [add_assoc, mul_singleOne_add, mul_singleOne_add, ih, add_assoc]

/-- Non-associative semiring structure on `PointedMonoidAlgebra D` for a `MulZeroOneClass D`. -/
instance instNonAssocSemiring : NonAssocSemiring (PointedMonoidAlgebra D) where
  toAddCommMonoid := instAddCommMonoid
  mul := instMul.mul
  one := instOne.one
  one_mul x := by
    induction x using induction with
    | zero => simp [mul_eq_finsuppSum]
    | add_singleOne a x' _ ih =>
      rw [mul_add_distrib, one_def, singleOne_mul_singleOne, one_mul, ← one_def, ih]
  mul_one x := by
    induction x using induction with
    | zero => simp [mul_eq_finsuppSum]
    | add_singleOne a x' _ ih =>
      rw [add_mul_distrib, one_def, singleOne_mul_singleOne, mul_one, ← one_def, ih]
  zero_mul x := by simp [mul_eq_finsuppSum]
  mul_zero x := by simp [mul_eq_finsuppSum]
  left_distrib := mul_add_distrib
  right_distrib := add_mul_distrib

/-- `singleOne` as a pointed monoid homomorphism `D →*₀ PointedMonoidAlgebra D`. -/
def of : D →*₀ PointedMonoidAlgebra D where
  toFun := singleOne
  map_zero' := singleOne_zero
  map_one' := rfl
  map_mul' a b := (singleOne_mul_singleOne a b).symm

/-- Definitional unfolding of `PointedMonoidAlgebra.of`. -/
theorem of_def (d : D) : (of d : PointedMonoidAlgebra D) = singleOne d := rfl

@[simp, grind =]
theorem toFinsupp_of_ne_zero {d : D} (hd : d ≠ 0) :
    (of d).toFinsupp = Finsupp.single ⟨d, hd⟩ 1 :=
  toFinsupp_singleOne_of_ne_zero hd

/-- Coefficient of `of d` at `d` when `d ≠ 0`. -/
@[grind =]
theorem coeff_of_self {d : D} (hd : d ≠ 0) : (of d).coeff d = 1 :=
  coeff_singleOne_self hd

/-- Coefficient of `of d` at `e ≠ d`. -/
@[simp, grind =]
theorem coeff_of_ne {d e : D} (hne : d ≠ e) : (of d).coeff e = 0 :=
  coeff_singleOne_ne hne

/-- Injectivity of `PointedMonoidAlgebra.of`. -/
theorem of_injective : Function.Injective (of (D := D)) := by
  intro d e h
  by_cases hd : d = 0
  · subst hd
    by_contra he
    have hc := congrArg (fun x : PointedMonoidAlgebra D ↦ x.coeff e) h
    rw [map_zero, coeff_zero, coeff_of_self (Ne.symm he)] at hc
    exact Nat.zero_ne_one hc
  · by_contra hne
    have hc := congrArg (fun x : PointedMonoidAlgebra D ↦ x.coeff d) h
    rw [coeff_of_self hd, coeff_of_ne (Ne.symm hne)] at hc
    exact Nat.one_ne_zero hc

@[simp, grind =]
theorem of_inj {d e : D} : (of d : PointedMonoidAlgebra D) = of e ↔ d = e :=
  of_injective.eq_iff

@[simp]
theorem of_eq_zero_iff {d : D} : (of d : PointedMonoidAlgebra D) = 0 ↔ d = 0 := by
  rw [← map_zero of, of_inj]

/-- Multiplication of `x` and `y` in terms of `PointedMonoidAlgebra.of`. -/
theorem mul_eq_sum (x y : PointedMonoidAlgebra D) :
    x * y = x.toFinsupp.sum fun a m ↦ y.toFinsupp.sum fun b n ↦ (m * n) • of (a.1 * b.1) := rfl

/-- Induction principle on `PointedMonoidAlgebra D` using `0` and adding `of d`. -/
theorem induction_of {motive : PointedMonoidAlgebra D → Prop}
    (zero : motive 0)
    (add_of : ∀ (d : D) (x : PointedMonoidAlgebra D), d ≠ 0 → motive x → motive (of d + x))
    (x : PointedMonoidAlgebra D) : motive x :=
  induction zero add_of x

/-- Explicit formula for `(x * y).coeff d` matching $\sum_{ab = d} n_a m_b$ when `d ≠ 0`. -/
theorem coeff_mul [DecidableEq D] (x y : PointedMonoidAlgebra D) {d : D} (hd : d ≠ 0) :
    (x * y).coeff d =
      x.toFinsupp.sum fun a m ↦ y.toFinsupp.sum fun b n ↦ if a.1 * b.1 = d then m * n else 0 := by
  rw [mul_eq_sum, coeff_of_ne_zero _ hd]
  change (toFinsuppAddEquiv (x.toFinsupp.sum fun a m ↦
    y.toFinsupp.sum fun b n ↦ (m * n) • of (a.1 * b.1))) ⟨d, hd⟩ = _
  rw [map_finsuppSum, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [map_finsuppSum, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change ((x.toFinsupp a * y.toFinsupp b) • (of (a.1 * b.1)).toFinsupp) ⟨d, hd⟩ = _
  by_cases hab : a.1 * b.1 = 0
  · dsimp only
    rw [hab, map_zero, toFinsupp_zero, smul_zero, Finsupp.coe_zero, Pi.zero_apply,
      eq_comm, ite_eq_right_iff]
    intro h
    exact absurd h.symm hd
  · rw [toFinsupp_of_ne_zero hab, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hbad : a.1 * b.1 = d
    · subst hbad
      simp
    · have hne : (⟨a.1 * b.1, hab⟩ : {z : D // z ≠ 0}) ≠ ⟨d, hd⟩ := fun h ↦
        hbad (congrArg Subtype.val h)
      simp [hbad, hne]

end Semiring

section MonoidWithZero

variable {D S : Type*} [MonoidWithZero D]

private lemma of_mul_assoc (a : D) (y z : PointedMonoidAlgebra D) :
    (of a * y) * z = of a * (y * z) := by
  induction y using induction_of generalizing z with
  | zero => simp [mul_zero, zero_mul]
  | add_of b y' _ ihy =>
    rw [mul_add_distrib, add_mul_distrib, add_mul_distrib, mul_add_distrib, ihy]
    congr 1
    induction z using induction_of with
    | zero => simp [mul_zero]
    | add_of c z' _ ihz =>
      rw [mul_add_distrib, mul_add_distrib, mul_add_distrib, ihz,
        ← map_mul of, ← map_mul of, ← map_mul of, ← map_mul of, mul_assoc]

/-- Associative semiring structure on `PointedMonoidAlgebra D` for a `MonoidWithZero D`. -/
instance instSemiring : Semiring (PointedMonoidAlgebra D) where
  toNonAssocSemiring := instNonAssocSemiring
  mul_assoc x y z := by
    induction x using induction_of with
    | zero => simp
    | add_of a x' _ ihx =>
      rw [add_mul, add_mul, add_mul, ihx, of_mul_assoc]

/-- Universal lift of a pointed monoid morphism `f : D →*₀ S` to a semiring homomorphism
`PointedMonoidAlgebra D →+* S`. -/
def lift [Semiring S] (f : D →*₀ S) : PointedMonoidAlgebra D →+* S where
  toFun x := x.toFinsupp.sum fun d n ↦ n • f d.1
  map_zero' := by
    rw [toFinsupp_zero, Finsupp.sum_zero_index]
  map_one' := by
    classical
    by_cases h1 : (1 : D) = 0
    · have h0 : (1 : PointedMonoidAlgebra D) = 0 := by rw [← map_one of, h1, map_zero]
      rw [h0, toFinsupp_zero, Finsupp.sum_zero_index, ← f.map_zero, ← h1, f.map_one]
    · change (of (1 : D)).toFinsupp.sum (fun d n ↦ n • f d.1) = 1
      rw [toFinsupp_of_ne_zero h1, Finsupp.sum_single_index (by simp), one_nsmul, map_one]
  map_add' x y := by
    rw [toFinsupp_add, Finsupp.sum_add_index' (by intro _; simp)
      (fun _ _ _ ↦ by simp only [add_nsmul])]
  map_mul' x y := by
    have hadd : ∀ u v : PointedMonoidAlgebra D,
        (u + v).toFinsupp.sum (fun d n ↦ n • f d.1) =
          u.toFinsupp.sum (fun d n ↦ n • f d.1) + v.toFinsupp.sum (fun d n ↦ n • f d.1) := by
      intro u v
      rw [toFinsupp_add, Finsupp.sum_add_index' (by intro _; simp)
        (fun _ _ _ ↦ by simp only [add_nsmul])]
    have hof : ∀ d : D, (of d).toFinsupp.sum (fun e n ↦ n • f e.1) = f d := by
      intro d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [toFinsupp_of_ne_zero hd, Finsupp.sum_single_index (by simp), one_nsmul]
    have hleft : ∀ (a : D) (v : PointedMonoidAlgebra D),
        (of a * v).toFinsupp.sum (fun d n ↦ n • f d.1) =
          f a * v.toFinsupp.sum (fun d n ↦ n • f d.1) := by
      intro a v
      induction v using induction_of with
      | zero =>
        rw [mul_zero, toFinsupp_zero, Finsupp.sum_zero_index, mul_zero]
      | add_of b v' _ ihv =>
        rw [mul_add_distrib, hadd, hadd, ihv, ← map_mul of, hof, hof, map_mul, mul_add]
    induction x using induction_of with
    | zero =>
      rw [zero_mul, toFinsupp_zero, Finsupp.sum_zero_index, zero_mul]
    | add_of a x' _ ihx =>
      rw [add_mul_distrib, hadd, hadd, ihx, hof, hleft, add_mul]

/-- Evaluating `PointedMonoidAlgebra.lift f` on `of d`. -/
@[simp, grind =]
theorem lift_of [Semiring S] (f : D →*₀ S) (d : D) : lift f (of d) = f d := by
  by_cases hd : d = 0
  · subst hd
    rw [of.map_zero, map_zero, f.map_zero]
  · change (of d).toFinsupp.sum (fun e n ↦ n • f e.1) = f d
    rw [toFinsupp_of_ne_zero hd, Finsupp.sum_single_index (by simp), one_nsmul]

/-- Extensionality for semiring homomorphisms out of `PointedMonoidAlgebra D`. -/
@[ext]
theorem hom_ext [Semiring S] {g₁ g₂ : PointedMonoidAlgebra D →+* S}
    (h : ∀ d : D, g₁ (of d) = g₂ (of d)) : g₁ = g₂ := by
  ext x
  induction x using induction_of with
  | zero => rw [g₁.map_zero, g₂.map_zero]
  | add_of d x' _ ih => rw [g₁.map_add, g₂.map_add, h d, ih]

/-- Universal bijection `(D →*₀ S) ≃ (PointedMonoidAlgebra D →+* S)`. -/
def liftEquiv [Semiring S] :
    (D →*₀ S) ≃ (PointedMonoidAlgebra D →+* S) where
  toFun := lift
  invFun g :=
    { toFun := fun d ↦ g (of d)
      map_zero' := by rw [of.map_zero, g.map_zero]
      map_one' := by rw [of.map_one, g.map_one]
      map_mul' := fun a b ↦ by rw [of.map_mul, g.map_mul] }
  left_inv f := MonoidWithZeroHom.ext fun d ↦ lift_of f d
  right_inv _ := hom_ext fun d ↦ lift_of _ d

/-- Evaluating `PointedMonoidAlgebra.liftEquiv` at `f`. -/
@[simp, grind =]
theorem liftEquiv_apply [Semiring S] (f : D →*₀ S) : liftEquiv f = lift f := rfl

/-- Evaluating `PointedMonoidAlgebra.liftEquiv.symm` at `g`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply [Semiring S] (g : PointedMonoidAlgebra D →+* S) (d : D) :
    liftEquiv.symm g d = g (of d) := rfl

end MonoidWithZero

section QuotEquiv

/-- Generating ring congruence on `MonoidAlgebra ℕ D` identifying `single 0 1` with `0`. -/
def zeroCollapseCon (D : Type*) [MonoidWithZero D] :
    RingCon (MonoidAlgebra ℕ D) :=
  ringConGen fun x y ↦ x = MonoidAlgebra.single (0 : D) 1 ∧ y = 0

/-- Canonical isomorphism `(zeroCollapseCon D).Quotient ≃+* PointedMonoidAlgebra D` identifying
`PointedMonoidAlgebra D` with $\mathbb{N}[D]/\langle 0 \equiv 1 \cdot 0_D \rangle$. -/
def monoidAlgebraQuotEquiv (D : Type*) [MonoidWithZero D] :
    (zeroCollapseCon D).Quotient ≃+* PointedMonoidAlgebra D := by
  let toAlg : MonoidAlgebra ℕ D →+* PointedMonoidAlgebra D :=
    MonoidAlgebra.liftNCRingHom (Nat.castRingHom (PointedMonoidAlgebra D)) of.toMonoidHom
      (fun n d ↦ Nat.cast_commute n (of d))
  have hker : zeroCollapseCon D ≤ RingCon.ker toAlg := by
    rw [zeroCollapseCon, RingCon.ringConGen_le]
    rintro x y ⟨rfl, rfl⟩
    rw [RingCon.ker_apply, map_zero]
    change MonoidAlgebra.liftNCRingHom (Nat.castRingHom (PointedMonoidAlgebra D)) of.toMonoidHom
      (fun n d ↦ Nat.cast_commute n (of d)) (MonoidAlgebra.single (0 : D) 1) = 0
    rw [MonoidAlgebra.liftNCRingHom_single, Nat.coe_castRingHom, Nat.cast_one, one_mul]
    exact of.map_zero
  let fwd : (zeroCollapseCon D).Quotient →+* PointedMonoidAlgebra D :=
    (zeroCollapseCon D).lift toAlg hker
  let invMon : D →*₀ (zeroCollapseCon D).Quotient :=
    { toFun := fun d ↦ (zeroCollapseCon D).mk' (MonoidAlgebra.single d 1)
      map_zero' := by
        change (zeroCollapseCon D).mk' (MonoidAlgebra.single (0 : D) 1) =
          (zeroCollapseCon D).mk' 0
        exact Quotient.sound (RingConGen.Rel.of _ _ (And.intro rfl rfl))
      map_one' := rfl
      map_mul' := fun a b ↦ by
        change (zeroCollapseCon D).mk' (MonoidAlgebra.single (a * b) 1) =
          (zeroCollapseCon D).mk' (MonoidAlgebra.single a 1) *
            (zeroCollapseCon D).mk' (MonoidAlgebra.single b 1)
        rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one] }
  let bwd : PointedMonoidAlgebra D →+* (zeroCollapseCon D).Quotient := lift invMon
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply hom_ext
    intro d
    change fwd (bwd (of d)) = of d
    rw [show bwd (of d) = (zeroCollapseCon D).mk' (MonoidAlgebra.single d 1) from lift_of invMon d,
      RingCon.coe_mk']
    change (zeroCollapseCon D).lift toAlg hker ↑(MonoidAlgebra.single d 1) = of d
    rw [RingCon.lift_coe]
    change MonoidAlgebra.liftNCRingHom (Nat.castRingHom (PointedMonoidAlgebra D)) of.toMonoidHom
      (fun n d ↦ Nat.cast_commute n (of d)) (MonoidAlgebra.single d 1) = of d
    rw [MonoidAlgebra.liftNCRingHom_single, Nat.coe_castRingHom, Nat.cast_one, one_mul]
    rfl
  · apply RingCon.Quotient.hom_ext
    apply RingHom.ext
    intro p
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp [fwd, bwd]
    | add x y ihx ihy =>
      simp only [RingHom.coe_comp, Function.comp_apply, RingCon.coe_mk', map_add] at ihx ihy ⊢
      rw [ihx, ihy]
    | single d n =>
      simp only [RingHom.coe_comp, Function.comp_apply, RingCon.coe_mk', fwd,
        RingCon.lift_coe, toAlg, MonoidAlgebra.liftNCRingHom_single, Nat.coe_castRingHom,
        map_mul, RingHom.id_apply]
      rw [map_natCast]
      change (n : (zeroCollapseCon D).Quotient) * bwd (of d) =
        (zeroCollapseCon D).mk' (MonoidAlgebra.single d n)
      have hbwd : bwd (of d) = (zeroCollapseCon D).mk' (MonoidAlgebra.single d 1) :=
        lift_of invMon d
      rw [hbwd, ← map_natCast ((zeroCollapseCon D).mk'), ← map_mul]
      congr 1
      calc (n : MonoidAlgebra ℕ D) * MonoidAlgebra.single d 1
          = n • MonoidAlgebra.single d 1 := (nsmul_eq_mul n _).symm
        _ = MonoidAlgebra.single d (n • 1) := MonoidAlgebra.smul_single' _ _ _
        _ = MonoidAlgebra.single d n := by rw [smul_eq_mul, mul_one]

end QuotEquiv

section CommMonoidWithZero

variable {D : Type*} [CommMonoidWithZero D]

private lemma of_mul_comm (a : D) (y : PointedMonoidAlgebra D) :
    of a * y = y * of a := by
  induction y using induction_of with
  | zero => simp
  | add_of b y' _ ihy =>
    rw [mul_add, add_mul, ihy, ← of.map_mul, ← of.map_mul, mul_comm a b]

/-- Commutative semiring structure on `PointedMonoidAlgebra D` for a `CommMonoidWithZero D`. -/
instance instCommSemiring : CommSemiring (PointedMonoidAlgebra D) where
  toSemiring := instSemiring
  mul_comm x y := by
    induction x using induction_of with
    | zero => simp
    | add_of a x' _ ihx =>
      rw [add_mul, mul_add, ihx, of_mul_comm]

end CommMonoidWithZero

end PointedMonoidAlgebra

end Blueprint
