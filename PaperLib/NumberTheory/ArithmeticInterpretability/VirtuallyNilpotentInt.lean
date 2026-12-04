/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ArithmeticInterpretability.NilpotentQuotient
public import PaperLib.NumberTheory.ArithmeticInterpretability.NumberOrderInt
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.FreeModule.PID

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Arithmetic Interpretability for Finitely Generated Virtually Nilpotent Groups

This module completes Steps 4 and 5 of Case 1 of Noskov's theorem:

1. For any finitely generated torsion-free 2-step nilpotent non-abelian group `Q`, the commutator
   pairing induces a non-degenerate alternating `ℤ`-bilinear form `commBilin Q` on the free finite-
   rank `ℤ`-module `Additive (TwoStepAb Q)` (where `TwoStepAb Q = Q ⧸ Subgroup.center Q`).
2. The center `SelfAdjCenterRing Q` of the self-adjoint `ℤ`-endomorphisms of `(TwoStepAb Q, β)` is
   a nontrivial finitely generated `ℤ`-torsion-free commutative ring that is first-order
   interpretable in `Q` (`interpretable_selfAdjCenterRing`).
3. Quotienting any such commutative ring by a maximal annihilator prime ideal `P = ringAnnIdeal a₀`
   produces a `ℤ`-finite characteristic-zero integral domain `D` embedding into `𝓞 (FractionRing D)`
   for a number field `FractionRing D`, whence `NumberOrderInt` interprets `ℤ`.
4. Composing with `NilpotentQuotient.exists_interpretable_twoStep_torsionFree_nonAbelian` yields
   `interpretable_int_of_fg_virtuallyNilpotent`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Polynomial NumberField
open scoped commutatorElement NumberField

namespace Group

universe u

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing TauCeti.Group.structureOfGroup

/-! ### Section 1: 2-Step Nilpotent Groups and the Commutator Bilinear Form -/

/-- Typeclass asserting that all commutators in `Q` lie in the center of `Q`. -/
class IsTwoStep (Q : Type*) [Group Q] : Prop where
  comm_mem_center : ∀ x y : Q, ⁅x, y⁆ ∈ Subgroup.center Q

/-- The center `Subgroup.center Q` packaged as a `CommGroup`. -/
def CenterGrp (Q : Type*) [Group Q] : Type _ := Subgroup.center Q

/-- The central quotient `Q ⧸ Subgroup.center Q` packaged with its commutative group structure. -/
def TwoStepAb (Q : Type*) [Group Q] : Type _ := Q ⧸ Subgroup.center Q

section TwoStepComm

variable {Q : Type*} [Group Q] [IsTwoStep Q]

omit [IsTwoStep Q] in
lemma comm_center_left (z : Q) (hz : z ∈ Subgroup.center Q) (y : Q) : ⁅z, y⁆ = 1 := by
  rw [commutatorElement_def, ← Subgroup.mem_center_iff.mp hz y]
  group

omit [IsTwoStep Q] in
lemma comm_center_right (x z : Q) (hz : z ∈ Subgroup.center Q) : ⁅x, z⁆ = 1 := by
  rw [commutatorElement_def, Subgroup.mem_center_iff.mp hz x]
  group

lemma comm_mul_left (x y z : Q) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  have hyz : ⁅y, z⁆ ∈ Subgroup.center Q := IsTwoStep.comm_mem_center y z
  have h1 : x * ⁅y, z⁆ = ⁅y, z⁆ * x := Subgroup.mem_center_iff.mp hyz x
  have h2 : ⁅y, z⁆ * ⁅x, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := (Subgroup.mem_center_iff.mp hyz ⁅x, z⁆).symm
  calc
    ⁅x * y, z⁆ = x * ⁅y, z⁆ * (z * x⁻¹ * z⁻¹) := by
      simp only [commutatorElement_def]; group
    _ = ⁅y, z⁆ * (x * z * x⁻¹ * z⁻¹) := by rw [h1]; group
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by simp only [commutatorElement_def]
    _ = ⁅x, z⁆ * ⁅y, z⁆ := h2

lemma comm_mul_right (x y z : Q) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  have hxz : ⁅x, z⁆ ∈ Subgroup.center Q := IsTwoStep.comm_mem_center x z
  have h1 : y * ⁅x, z⁆ = ⁅x, z⁆ * y := Subgroup.mem_center_iff.mp hxz y
  calc
    ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
      simp only [commutatorElement_def]; group
    _ = ⁅x, y⁆ * (⁅x, z⁆ * y * y⁻¹) := by rw [h1]
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by group

lemma isNilpotent_of_isTwoStep : Group.IsNilpotent Q := by
  refine ⟨2, eq_top_iff.mpr fun x _ ↦ ?_⟩
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro y
  rw [Subgroup.upperCentralSeries_one]
  exact IsTwoStep.comm_mem_center x y

omit [IsTwoStep Q] in
instance : CommGroup (CenterGrp Q) :=
  { (inferInstance : Group (Subgroup.center Q)) with
    mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }

instance : CommGroup (TwoStepAb Q) :=
  { QuotientGroup.Quotient.group (Subgroup.center Q) with
    mul_comm := fun a b ↦ by
      refine Quotient.inductionOn₂' a b fun x y ↦ ?_
      change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
      rw [QuotientGroup.eq]
      have h : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
        simp only [commutatorElement_def]; group
      rw [h]
      exact IsTwoStep.comm_mem_center y⁻¹ x⁻¹ }

/-- The canonical projection `Q →* TwoStepAb Q`. -/
def twoStepMk : Q →* TwoStepAb Q :=
  QuotientGroup.mk' (Subgroup.center Q)

lemma twoStepMk_surjective : Function.Surjective (twoStepMk (Q := Q)) :=
  QuotientGroup.mk'_surjective (Subgroup.center Q)

lemma twoStepMk_eq_one_iff (x : Q) : twoStepMk x = 1 ↔ x ∈ Subgroup.center Q :=
  QuotientGroup.eq_one_iff x

end TwoStepComm

/-- Commutator pairing descending to `TwoStepAb Q × TwoStepAb Q → CenterGrp Q`. -/
def commPairing (Q : Type*) [Group Q] [IsTwoStep Q] :
    TwoStepAb Q → TwoStepAb Q → CenterGrp Q :=
  Quotient.lift₂
    (fun x y : Q ↦ (⟨⁅x, y⁆, IsTwoStep.comm_mem_center x y⟩ : CenterGrp Q))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hx' : x₁⁻¹ * x₂ ∈ Subgroup.center Q := QuotientGroup.leftRel_apply.mp hx
      have hy' : y₁⁻¹ * y₂ ∈ Subgroup.center Q := QuotientGroup.leftRel_apply.mp hy
      apply Subtype.ext
      have hx2 : x₂ = x₁ * (x₁⁻¹ * x₂) := by group
      have hy2 : y₂ = y₁ * (y₁⁻¹ * y₂) := by group
      calc
        ⁅x₁, y₁⁆ = ⁅x₁, y₁⁆ * 1 := (mul_one _).symm
        _ = ⁅x₁, y₁⁆ * ⁅x₁, y₁⁻¹ * y₂⁆ := by rw [comm_center_right _ _ hy']
        _ = ⁅x₁, y₂⁆ := by rw [← comm_mul_right, ← hy2]
        _ = ⁅x₁, y₂⁆ * 1 := (mul_one _).symm
        _ = ⁅x₁, y₂⁆ * ⁅x₁⁻¹ * x₂, y₂⁆ := by rw [comm_center_left _ hx']
        _ = ⁅x₂, y₂⁆ := by rw [← comm_mul_left, ← hx2])

section TwoStepPairing

variable {Q : Type*} [Group Q] [IsTwoStep Q]

@[simp]
lemma commPairing_mk (x y : Q) :
    ((commPairing Q (twoStepMk x) (twoStepMk y) : Subgroup.center Q).val : Q) = ⁅x, y⁆ := rfl

lemma commPairing_mul_left (a b c : TwoStepAb Q) :
    commPairing Q (a * b) c = commPairing Q a c * commPairing Q b c := by
  obtain ⟨x, rfl⟩ := twoStepMk_surjective a
  obtain ⟨y, rfl⟩ := twoStepMk_surjective b
  obtain ⟨z, rfl⟩ := twoStepMk_surjective c
  apply Subtype.ext
  exact comm_mul_left x y z

lemma commPairing_mul_right (a b c : TwoStepAb Q) :
    commPairing Q a (b * c) = commPairing Q a b * commPairing Q a c := by
  obtain ⟨x, rfl⟩ := twoStepMk_surjective a
  obtain ⟨y, rfl⟩ := twoStepMk_surjective b
  obtain ⟨z, rfl⟩ := twoStepMk_surjective c
  apply Subtype.ext
  exact comm_mul_right x y z

lemma commPairing_eq_one_iff (a : TwoStepAb Q) :
    (∀ b : TwoStepAb Q, commPairing Q a b = 1) ↔ a = 1 := by
  obtain ⟨x, rfl⟩ := twoStepMk_surjective a
  constructor
  · intro h
    rw [twoStepMk_eq_one_iff, Subgroup.mem_center_iff]
    intro y
    have h1 : ⁅x, y⁆ = 1 := congrArg Subtype.val (h (twoStepMk y))
    rw [commutatorElement_def] at h1
    calc
      y * x = (x * y * x⁻¹ * y⁻¹)⁻¹ * (x * y) := by group
      _ = 1⁻¹ * (x * y) := by rw [h1]
      _ = x * y := by simp
  · intro h b
    obtain ⟨y, rfl⟩ := twoStepMk_surjective b
    apply Subtype.ext
    exact comm_center_left x ((twoStepMk_eq_one_iff x).mp h) y

end TwoStepPairing

/-- The commutator pairing as a `ℤ`-bilinear map on `Additive (TwoStepAb Q)`. -/
def commBilin (Q : Type*) [Group Q] [IsTwoStep Q] :
    Additive (TwoStepAb Q) →ₗ[ℤ] Additive (TwoStepAb Q) →ₗ[ℤ] Additive (CenterGrp Q) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a ↦ AddMonoidHom.toIntLinearMap
        { toFun := fun b ↦
            Additive.ofMul (commPairing Q (Additive.toMul a) (Additive.toMul b))
          map_zero' := by
            change Additive.ofMul (commPairing Q (Additive.toMul a) 1) = Additive.ofMul 1
            congr 1
            obtain ⟨x, hx⟩ := twoStepMk_surjective (Additive.toMul a)
            rw [← hx]
            apply Subtype.ext
            exact comm_center_right x 1 (Subgroup.one_mem _)
          map_add' := fun b c ↦ by
            change Additive.ofMul (commPairing Q (Additive.toMul a)
              (Additive.toMul b * Additive.toMul c)) =
              Additive.ofMul (commPairing Q (Additive.toMul a) (Additive.toMul b) *
                commPairing Q (Additive.toMul a) (Additive.toMul c))
            congr 1
            exact commPairing_mul_right _ _ _ }
      map_zero' := by
        ext b
        change Additive.ofMul (commPairing Q 1 (Additive.toMul b)) = Additive.ofMul 1
        congr 1
        obtain ⟨y, hy⟩ := twoStepMk_surjective (Additive.toMul b)
        rw [← hy]
        apply Subtype.ext
        exact comm_center_left 1 (Subgroup.one_mem _) y
      map_add' := fun a₁ a₂ ↦ by
        ext b
        change Additive.ofMul (commPairing Q (Additive.toMul a₁ * Additive.toMul a₂)
          (Additive.toMul b)) =
          Additive.ofMul (commPairing Q (Additive.toMul a₁) (Additive.toMul b) *
            commPairing Q (Additive.toMul a₂) (Additive.toMul b))
        congr 1
        exact commPairing_mul_left _ _ _ }

section TwoStepBilin

variable {Q : Type*} [Group Q] [IsTwoStep Q]

lemma commBilin_apply_mk (x y : Q) :
    Additive.toMul (commBilin Q (Additive.ofMul (twoStepMk x)) (Additive.ofMul (twoStepMk y))) =
      (⟨⁅x, y⁆, IsTwoStep.comm_mem_center x y⟩ : CenterGrp Q) := rfl

lemma commBilin_eq_zero_iff (a : Additive (TwoStepAb Q)) :
    (∀ b : Additive (TwoStepAb Q), commBilin Q a b = 0) ↔ a = 0 := by
  constructor
  · intro h
    have h1 : ∀ b : TwoStepAb Q, commPairing Q (Additive.toMul a) b = 1 := fun b ↦
      h (Additive.ofMul b)
    exact (commPairing_eq_one_iff (Additive.toMul a)).mp h1
  · intro h b
    rw [h, map_zero, LinearMap.zero_apply]

/-! ### Section 2: Commutative Ring of Central Self-Adjoint Endomorphisms -/

/-- A `ℤ`-endomorphism `φ` of `Additive (TwoStepAb Q)` is self-adjoint for `commBilin Q`. -/
abbrev IsSelfAdj (φ : Module.End ℤ (Additive (TwoStepAb Q))) : Prop :=
  ∀ x y : Additive (TwoStepAb Q), commBilin Q (φ x) y = commBilin Q x (φ y)

lemma isSelfAdj_zero : IsSelfAdj (Q := Q) 0 := fun _ _ ↦ by simp

lemma isSelfAdj_one : IsSelfAdj (Q := Q) 1 := fun _ _ ↦ rfl

lemma isSelfAdj_add {φ ψ : Module.End ℤ (Additive (TwoStepAb Q))}
    (hφ : IsSelfAdj φ) (hψ : IsSelfAdj ψ) : IsSelfAdj (φ + ψ) := fun x y ↦ by
  simp only [LinearMap.add_apply, map_add, hφ x y, hψ x y]

lemma isSelfAdj_neg {φ : Module.End ℤ (Additive (TwoStepAb Q))}
    (hφ : IsSelfAdj φ) : IsSelfAdj (-φ) := fun x y ↦ by
  simp only [LinearMap.neg_apply, map_neg, LinearMap.neg_apply, hφ x y]

lemma isSelfAdj_mul_of_comm {φ ψ : Module.End ℤ (Additive (TwoStepAb Q))}
    (hφ : IsSelfAdj φ) (hψ : IsSelfAdj ψ) (hcomm : φ * ψ = ψ * φ) :
    IsSelfAdj (φ * ψ) := fun x y ↦ by
  calc
    commBilin Q ((φ * ψ) x) y = commBilin Q (φ (ψ x)) y := rfl
    _ = commBilin Q (ψ x) (φ y) := hφ (ψ x) y
    _ = commBilin Q x (ψ (φ y)) := hψ x (φ y)
    _ = commBilin Q x ((ψ * φ) y) := rfl
    _ = commBilin Q x ((φ * ψ) y) := by rw [hcomm]

end TwoStepBilin

/-- The commutative ring of self-adjoint endomorphisms of `Additive (TwoStepAb Q)` that commute
with every self-adjoint endomorphism. -/
structure SelfAdjCenterRing (Q : Type*) [Group Q] [IsTwoStep Q] where
  /-- The underlying `ℤ`-linear endomorphism of `Additive (TwoStepAb Q)`. -/
  val : Module.End ℤ (Additive (TwoStepAb Q))
  /-- Self-adjointness of `val` with respect to `commBilin Q`. -/
  selfAdj : IsSelfAdj val
  /-- Centrality of `val` among all self-adjoint endomorphisms. -/
  comm_selfAdj : ∀ ψ : Module.End ℤ (Additive (TwoStepAb Q)), IsSelfAdj ψ → val * ψ = ψ * val

section TwoStepAlgebra

variable {Q : Type*} [Group Q] [IsTwoStep Q]

lemma SelfAdjCenterRing.val_injective :
    Function.Injective (SelfAdjCenterRing.val (Q := Q)) := by
  rintro ⟨a, _, _⟩ ⟨b, _, _⟩ h
  cases h
  rfl

@[ext]
lemma SelfAdjCenterRing.ext {a b : SelfAdjCenterRing Q} (h : a.val = b.val) : a = b :=
  SelfAdjCenterRing.val_injective h

instance : CommRing (SelfAdjCenterRing Q) where
  zero := ⟨0, isSelfAdj_zero, fun _ _ ↦ by simp⟩
  one := ⟨1, isSelfAdj_one, fun _ _ ↦ by simp⟩
  add a b := ⟨a.val + b.val, isSelfAdj_add a.selfAdj b.selfAdj, fun ψ hψ ↦ by
    rw [add_mul, mul_add, a.comm_selfAdj ψ hψ, b.comm_selfAdj ψ hψ]⟩
  neg a := ⟨-a.val, isSelfAdj_neg a.selfAdj, fun ψ hψ ↦ by
    rw [neg_mul, mul_neg, a.comm_selfAdj ψ hψ]⟩
  sub a b := ⟨a.val - b.val, by
    rw [sub_eq_add_neg]; exact isSelfAdj_add a.selfAdj (isSelfAdj_neg b.selfAdj), fun ψ hψ ↦ by
    rw [sub_mul, mul_sub, a.comm_selfAdj ψ hψ, b.comm_selfAdj ψ hψ]⟩
  mul a b := ⟨a.val * b.val,
    isSelfAdj_mul_of_comm a.selfAdj b.selfAdj (a.comm_selfAdj b.val b.selfAdj),
    fun ψ hψ ↦ by
      rw [mul_assoc, b.comm_selfAdj ψ hψ, ← mul_assoc, a.comm_selfAdj ψ hψ, mul_assoc]⟩
  nsmul n a := ⟨n • a.val, fun x y ↦ by
    simp only [LinearMap.smul_apply, map_nsmul, a.selfAdj x y], fun ψ hψ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, a.comm_selfAdj ψ hψ]⟩
  zsmul n a := ⟨n • a.val, fun x y ↦ by
    simp only [LinearMap.smul_apply, map_zsmul, a.selfAdj x y], fun ψ hψ ↦ by
    rw [smul_mul_assoc, mul_smul_comm, a.comm_selfAdj ψ hψ]⟩
  npow n a := ⟨a.val ^ n, by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      exact isSelfAdj_mul_of_comm a.selfAdj ih (a.comm_selfAdj _ ih),
    fun ψ hψ ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_assoc, ih, ← mul_assoc, a.comm_selfAdj ψ hψ, mul_assoc]⟩
  natCast n := ⟨(n : Module.End ℤ (Additive (TwoStepAb Q))), by
    rw [← nsmul_one]
    intro x y
    simp only [LinearMap.smul_apply, map_nsmul, isSelfAdj_one x y], fun ψ _ ↦ by
    rw [Nat.cast_comm]⟩
  intCast n := ⟨(n : Module.End ℤ (Additive (TwoStepAb Q))), by
    rw [← zsmul_one]
    intro x y
    simp only [LinearMap.smul_apply, map_zsmul, isSelfAdj_one x y], fun ψ _ ↦ by
    rw [Int.cast_comm]⟩
  add_assoc a b c := SelfAdjCenterRing.ext (add_assoc a.val b.val c.val)
  zero_add a := SelfAdjCenterRing.ext (zero_add a.val)
  add_zero a := SelfAdjCenterRing.ext (add_zero a.val)
  add_comm a b := SelfAdjCenterRing.ext (add_comm a.val b.val)
  nsmul_zero a := SelfAdjCenterRing.ext (zero_nsmul a.val)
  nsmul_succ n a := SelfAdjCenterRing.ext (succ_nsmul a.val n)
  zsmul_zero' a := SelfAdjCenterRing.ext (zero_zsmul a.val)
  zsmul_succ' n a := SelfAdjCenterRing.ext (by
    change ((n : ℤ) + 1) • a.val = (n : ℤ) • a.val + a.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := SelfAdjCenterRing.ext (by
    change (Int.negSucc n) • a.val = -(((n : ℤ) + 1) • a.val)
    rw [negSucc_zsmul, ← natCast_zsmul, Nat.cast_succ])
  neg_add_cancel a := SelfAdjCenterRing.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := SelfAdjCenterRing.ext (sub_eq_add_neg a.val b.val)
  left_distrib a b c := SelfAdjCenterRing.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := SelfAdjCenterRing.ext (right_distrib a.val b.val c.val)
  zero_mul a := SelfAdjCenterRing.ext (zero_mul a.val)
  mul_zero a := SelfAdjCenterRing.ext (mul_zero a.val)
  mul_assoc a b c := SelfAdjCenterRing.ext (mul_assoc a.val b.val c.val)
  one_mul a := SelfAdjCenterRing.ext (one_mul a.val)
  mul_one a := SelfAdjCenterRing.ext (mul_one a.val)
  mul_comm a b := SelfAdjCenterRing.ext (a.comm_selfAdj b.val b.selfAdj)
  npow_zero a := SelfAdjCenterRing.ext (pow_zero a.val)
  npow_succ n a := SelfAdjCenterRing.ext (pow_succ a.val n)
  natCast_zero := SelfAdjCenterRing.ext Nat.cast_zero
  natCast_succ n := SelfAdjCenterRing.ext (Nat.cast_succ n)
  intCast_ofNat n := SelfAdjCenterRing.ext (Int.cast_natCast n)
  intCast_negSucc n := SelfAdjCenterRing.ext (Int.cast_negSucc n)

/-- The canonical injective `ℤ`-linear embedding `SelfAdjCenterRing Q →ₗ[ℤ] End_ℤ(M)`. -/
def SelfAdjCenterRing.valLinearMap :
    SelfAdjCenterRing Q →ₗ[ℤ] Module.End ℤ (Additive (TwoStepAb Q)) where
  toFun := SelfAdjCenterRing.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Section 3: First-Order Interpretation of `SelfAdjCenterRing Q` in `Q` -/

/-- Finite conjunction of a list of first-order formulas. -/
def listInfFormula {L : Language} {α : Type*} : List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: φs => φ ⊓ listInfFormula φs

lemma realize_listInfFormula_iff {L : Language} {M : Type*} [L.Structure M] {α : Type*}
    (φs : List (L.Formula α)) (v : α → M) :
    (listInfFormula φs).Realize v ↔ ∀ φ ∈ φs, φ.Realize v := by
  induction φs with
  | nil => simp [listInfFormula]
  | cons φ φs ih =>
    simp only [listInfFormula, Formula.realize_inf, ih, List.mem_cons, forall_eq_or_imp]

/-- Finite conjunction over `Fin n × Fin n` of first-order formulas. -/
def finProdInfFormula {L : Language} {α : Type*} {n : ℕ}
    (f : Fin n → Fin n → L.Formula α) : L.Formula α :=
  listInfFormula ((List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ f i j)

lemma realize_finProdInfFormula_iff {L : Language} {M : Type*} [L.Structure M] {α : Type*} {n : ℕ}
    (f : Fin n → Fin n → L.Formula α) (v : α → M) :
    (finProdInfFormula f).Realize v ↔ ∀ i j : Fin n, (f i j).Realize v := by
  rw [finProdInfFormula, realize_listInfFormula_iff]
  constructor
  · intro h i j
    exact h (f i j) (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
  · intro h φ hφ
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact h i j

/-- If `Additive (TwoStepAb Q)` has a finite `ℤ`-basis, then `SelfAdjCenterRing Q` is first-order
interpretable in `Q` in `Language.ring` over `Language.group`. -/
theorem interpretable_selfAdjCenterRing {n : ℕ}
    (b : Module.Basis (Fin n) ℤ (Additive (TwoStepAb Q))) :
    Interpretable Language.ring (SelfAdjCenterRing Q) Language.group Q := by
  let M := Additive (TwoStepAb Q)
  have hlifts : ∀ i : Fin n, ∃ x : Q, Additive.ofMul (twoStepMk x) = b i := fun i ↦ by
    obtain ⟨x, hx⟩ := twoStepMk_surjective (Additive.toMul (b i))
    exact ⟨x, hx⟩
  let e : Fin n → Q := fun i ↦ Classical.choose (hlifts i)
  have he : ∀ i : Fin n, Additive.ofMul (twoStepMk (e i)) = b i := fun i ↦
    Classical.choose_spec (hlifts i)
  let A : Set Q := Set.range e
  let eTerm (i : Fin n) (α : Type) : Language.group[[A]].Term α :=
    groupConstTerm ⟨e i, Set.mem_range_self i⟩ α
  let mkEnd (u : Fin n → Q) : Module.End ℤ M :=
    b.constr ℤ (fun i ↦ Additive.ofMul (twoStepMk (u i)))
  have hmkEnd_apply (u : Fin n → Q) (i : Fin n) :
      mkEnd u (b i) = Additive.ofMul (twoStepMk (u i)) := by
    simp [mkEnd]
  have hmkEnd_surj (φ : Module.End ℤ M) : ∃ u : Fin n → Q, mkEnd u = φ := by
    have hli : ∀ i : Fin n, ∃ x : Q, Additive.ofMul (twoStepMk x) = φ (b i) := fun i ↦ by
      obtain ⟨x, hx⟩ := twoStepMk_surjective (Additive.toMul (φ (b i)))
      exact ⟨x, hx⟩
    refine ⟨fun i ↦ Classical.choose (hli i), b.ext fun i ↦ ?_⟩
    rw [hmkEnd_apply]
    exact Classical.choose_spec (hli i)
  have hbilin_ext (φ ψ : Module.End ℤ M) :
      φ = ψ ↔ ∀ i j : Fin n, commBilin Q (φ (b i)) (b j) = commBilin Q (ψ (b i)) (b j) := by
    constructor
    · intro h i j; rw [h]
    · intro h
      refine b.ext fun i ↦ ?_
      have hdiff : ∀ y : M, commBilin Q (φ (b i) - ψ (b i)) y = 0 := fun y ↦ by
        have hlin : (commBilin Q (φ (b i) - ψ (b i))) = 0 := by
          refine b.ext fun j ↦ ?_
          rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero]
          exact h i j
        rw [hlin, LinearMap.zero_apply]
      exact sub_eq_zero.mp ((commBilin_eq_zero_iff _).mp hdiff)
  have hselfAdj_iff (φ : Module.End ℤ M) :
      IsSelfAdj φ ↔ ∀ i j : Fin n, commBilin Q (φ (b i)) (b j) = commBilin Q (b i) (φ (b j)) := by
    constructor
    · intro h i j; exact h (b i) (b j)
    · intro h x y
      have h1 : ∀ i : Fin n, commBilin Q (φ (b i)) y = commBilin Q (b i) (φ y) := fun i ↦ by
        have hmap : commBilin Q (φ (b i)) = (commBilin Q (b i)).comp φ :=
          b.ext fun j ↦ h i j
        exact LinearMap.congr_fun hmap y
      have hmap2 : ((commBilin Q).flip y).comp φ = (commBilin Q).flip (φ y) :=
        b.ext fun i ↦ h1 i
      exact LinearMap.congr_fun hmap2 x
  have hbilin_mk_eq (x₁ y₁ x₂ y₂ : Q) :
      commBilin Q (Additive.ofMul (twoStepMk x₁)) (Additive.ofMul (twoStepMk y₁)) =
        commBilin Q (Additive.ofMul (twoStepMk x₂)) (Additive.ofMul (twoStepMk y₂)) ↔
        ⁅x₁, y₁⁆ = ⁅x₂, y₂⁆ := by
    constructor
    · intro h
      exact congrArg (fun z ↦ ((Additive.toMul z : Subgroup.center Q) : Q)) h
    · intro h
      change Additive.ofMul (⟨⁅x₁, y₁⁆, _⟩ : CenterGrp Q) =
        Additive.ofMul (⟨⁅x₂, y₂⁆, _⟩ : CenterGrp Q)
      congr 1
      exact Subtype.ext h
  have hselfAdj_mkEnd_iff (u : Fin n → Q) :
      IsSelfAdj (mkEnd u) ↔ ∀ i j : Fin n, ⁅u i, e j⁆ = ⁅e i, u j⁆ := by
    rw [hselfAdj_iff]
    refine forall₂_congr fun i j ↦ ?_
    rw [hmkEnd_apply, hmkEnd_apply, ← he i, ← he j, hbilin_mk_eq]
  have hcomm_mkEnd_iff (u v : Fin n → Q) (hu : IsSelfAdj (mkEnd u)) (hv : IsSelfAdj (mkEnd v)) :
      mkEnd u * mkEnd v = mkEnd v * mkEnd u ↔ ∀ i j : Fin n, ⁅v i, u j⁆ = ⁅u i, v j⁆ := by
    rw [hbilin_ext]
    refine forall₂_congr fun i j ↦ ?_
    change commBilin Q (mkEnd u (mkEnd v (b i))) (b j) =
        commBilin Q (mkEnd v (mkEnd u (b i))) (b j) ↔ ⁅v i, u j⁆ = ⁅u i, v j⁆
    rw [hu (mkEnd v (b i)) (b j), hv (mkEnd u (b i)) (b j),
      hmkEnd_apply, hmkEnd_apply, hmkEnd_apply, hmkEnd_apply, hbilin_mk_eq]
  let selfAdjF {α : Type} (t : Fin n → Language.group[[A]].Term α) :
      Language.group[[A]].Formula α :=
    finProdInfFormula fun i j ↦
      Term.equal (BaumslagSolitarOne.bs1CommTerm (t i) (eTerm j α))
        (BaumslagSolitarOne.bs1CommTerm (eTerm i α) (t j))
  let commF {α : Type} (t₁ t₂ : Fin n → Language.group[[A]].Term α) :
      Language.group[[A]].Formula α :=
    finProdInfFormula fun i j ↦
      Term.equal (BaumslagSolitarOne.bs1CommTerm (t₂ i) (t₁ j))
        (BaumslagSolitarOne.bs1CommTerm (t₁ i) (t₂ j))
  let domF : Language.group[[A]].Formula (Fin n) :=
    selfAdjF (fun i ↦ Term.var i) ⊓
      ((selfAdjF (fun i ↦ Term.var (Sum.inr i))).imp
        (commF (fun i ↦ Term.var (Sum.inl i)) (fun i ↦ Term.var (Sum.inr i)))).iAlls (Fin n)
  have hdom_iff (u : Fin n → Q) :
      domF.Realize u ↔ IsSelfAdj (mkEnd u) ∧
        ∀ ψ : Module.End ℤ M, IsSelfAdj ψ → mkEnd u * ψ = ψ * mkEnd u := by
    simp only [domF, selfAdjF, commF, Formula.realize_inf, Formula.realize_iAlls,
      Formula.realize_imp, realize_finProdInfFormula_iff, Formula.realize_equal,
      BaumslagSolitarOne.bs1CommTerm_def, TauCeti.Group.realize_coeff_mul,
      TauCeti.Group.realize_coeff_inv, Term.realize_var, realize_groupConstTerm, eTerm,
      Sum.elim_inl, Sum.elim_inr, ← commutatorElement_def]
    constructor
    · rintro ⟨hu, hall⟩
      have hu' : IsSelfAdj (mkEnd u) := (hselfAdj_mkEnd_iff u).mpr hu
      refine ⟨hu', fun ψ hψ ↦ ?_⟩
      obtain ⟨v, rfl⟩ := hmkEnd_surj ψ
      exact (hcomm_mkEnd_iff u v hu' hψ).mpr (hall v ((hselfAdj_mkEnd_iff v).mp hψ))
    · rintro ⟨hu', hall⟩
      refine ⟨(hselfAdj_mkEnd_iff u).mp hu', fun v hv ↦ ?_⟩
      have hv' : IsSelfAdj (mkEnd v) := (hselfAdj_mkEnd_iff v).mpr hv
      exact (hcomm_mkEnd_iff u v hu' hv').mp (hall (mkEnd v) hv')
  let coord : {u : Fin n → Q // domF.Realize u} → SelfAdjCenterRing Q :=
    fun x ↦ ⟨mkEnd x.1, ((hdom_iff x.1).mp x.2).1, ((hdom_iff x.1).mp x.2).2⟩
  have hsurj : Function.Surjective coord := fun r ↦ by
    obtain ⟨u, hu⟩ := hmkEnd_surj r.val
    have hdom : domF.Realize u := (hdom_iff u).mpr ⟨hu.symm ▸ r.selfAdj, hu.symm ▸ r.comm_selfAdj⟩
    exact ⟨⟨u, hdom⟩, SelfAdjCenterRing.ext hu⟩
  let eqF : Language.group[[A]].Formula (Fin n ⊕ Fin n) :=
    finProdInfFormula fun i j ↦
      Term.equal (BaumslagSolitarOne.bs1CommTerm (Term.var (Sum.inl i)) (eTerm j _))
        (BaumslagSolitarOne.bs1CommTerm (Term.var (Sum.inr i)) (eTerm j _))
  have heq : ∀ x y : {u : Fin n → Q // domF.Realize u},
      eqF.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := fun x y ↦ by
    simp only [eqF, realize_finProdInfFormula_iff, Formula.realize_equal,
      BaumslagSolitarOne.bs1CommTerm_def, TauCeti.Group.realize_coeff_mul,
      TauCeti.Group.realize_coeff_inv, Term.realize_var, realize_groupConstTerm, eTerm,
      Sum.elim_inl, Sum.elim_inr, ← commutatorElement_def, SelfAdjCenterRing.ext_iff, coord,
      hbilin_ext]
    refine forall₂_congr fun i j ↦ ?_
    rw [hmkEnd_apply, hmkEnd_apply, ← he j, hbilin_mk_eq]
  let funF : ∀ {l : ℕ}, Language.ring.Functions l →
      Language.group[[A]].Formula ((Fin l × Fin n) ⊕ Fin n)
    | _, .add =>
      finProdInfFormula fun i j ↦
        Term.equal
          (BaumslagSolitarOne.bs1CommTerm
            (Term.var (Sum.inl (0, i)) * Term.var (Sum.inl (1, i))) (eTerm j _))
          (BaumslagSolitarOne.bs1CommTerm (Term.var (Sum.inr i)) (eTerm j _))
    | _, .mul =>
      finProdInfFormula fun i j ↦
        Term.equal
          (BaumslagSolitarOne.bs1CommTerm
            (Term.var (Sum.inl (1, i))) (Term.var (Sum.inl (0, j))))
          (BaumslagSolitarOne.bs1CommTerm (Term.var (Sum.inr i)) (eTerm j _))
    | _, .neg =>
      finProdInfFormula fun i j ↦
        Term.equal
          (BaumslagSolitarOne.bs1CommTerm (Term.var (Sum.inl (0, i)))⁻¹ (eTerm j _))
          (BaumslagSolitarOne.bs1CommTerm (Term.var (Sum.inr i)) (eTerm j _))
    | _, .zero =>
      finProdInfFormula fun i j ↦
        Term.equal 1 (BaumslagSolitarOne.bs1CommTerm (Term.var (Sum.inr i)) (eTerm j _))
    | _, .one =>
      finProdInfFormula fun i j ↦
        Term.equal (BaumslagSolitarOne.bs1CommTerm (eTerm i _) (eTerm j _))
          (BaumslagSolitarOne.bs1CommTerm (Term.var (Sum.inr i)) (eTerm j _))
  have hfun : ∀ {l : ℕ} (f : Language.ring.Functions l)
      (x : Fin l → {u : Fin n → Q // domF.Realize u})
      (y : {u : Fin n → Q // domF.Realize u}),
      (funF f).Realize (Sum.elim (fun p : Fin l × Fin n ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := by
    intro l f x y
    cases f with
    | add =>
      simp only [funF, realize_finProdInfFormula_iff, Formula.realize_equal,
        BaumslagSolitarOne.bs1CommTerm_def, TauCeti.Group.realize_coeff_mul,
        TauCeti.Group.realize_coeff_inv, Term.realize_var, realize_groupConstTerm, eTerm,
        Sum.elim_inl, Sum.elim_inr, ← commutatorElement_def,
        FirstOrder.Ring.CompatibleRing.funMap_add, SelfAdjCenterRing.ext_iff, coord, hbilin_ext]
      refine forall₂_congr fun i j ↦ ?_
      change ⁅(x 0).1 i * (x 1).1 i, e j⁆ = ⁅y.1 i, e j⁆ ↔
        commBilin Q (mkEnd (x 0).1 (b i) + mkEnd (x 1).1 (b i)) (b j) =
          commBilin Q (mkEnd y.1 (b i)) (b j)
      rw [hmkEnd_apply, hmkEnd_apply, hmkEnd_apply, ← he j]
      have hadd : Additive.ofMul (twoStepMk ((x 0).1 i)) + Additive.ofMul (twoStepMk ((x 1).1 i)) =
          Additive.ofMul (twoStepMk ((x 0).1 i * (x 1).1 i)) := by
        rw [map_mul]; rfl
      rw [hadd, hbilin_mk_eq]
    | mul =>
      simp only [funF, realize_finProdInfFormula_iff, Formula.realize_equal,
        BaumslagSolitarOne.bs1CommTerm_def, TauCeti.Group.realize_coeff_mul,
        TauCeti.Group.realize_coeff_inv, Term.realize_var, realize_groupConstTerm, eTerm,
        Sum.elim_inl, Sum.elim_inr, ← commutatorElement_def,
        FirstOrder.Ring.CompatibleRing.funMap_mul, SelfAdjCenterRing.ext_iff, coord, hbilin_ext]
      refine forall₂_congr fun i j ↦ ?_
      change ⁅(x 1).1 i, (x 0).1 j⁆ = ⁅y.1 i, e j⁆ ↔
        commBilin Q (mkEnd (x 0).1 (mkEnd (x 1).1 (b i))) (b j) =
          commBilin Q (mkEnd y.1 (b i)) (b j)
      have h0sa : IsSelfAdj (mkEnd (x 0).1) := ((hdom_iff (x 0).1).mp (x 0).2).1
      rw [h0sa (mkEnd (x 1).1 (b i)) (b j), hmkEnd_apply, hmkEnd_apply, hmkEnd_apply,
        ← he j, hbilin_mk_eq]
    | neg =>
      simp only [funF, realize_finProdInfFormula_iff, Formula.realize_equal,
        BaumslagSolitarOne.bs1CommTerm_def, TauCeti.Group.realize_coeff_mul,
        TauCeti.Group.realize_coeff_inv, Term.realize_var, realize_groupConstTerm, eTerm,
        Sum.elim_inl, Sum.elim_inr, ← commutatorElement_def,
        FirstOrder.Ring.CompatibleRing.funMap_neg, SelfAdjCenterRing.ext_iff, coord, hbilin_ext]
      refine forall₂_congr fun i j ↦ ?_
      change ⁅((x 0).1 i)⁻¹, e j⁆ = ⁅y.1 i, e j⁆ ↔
        commBilin Q (-(mkEnd (x 0).1 (b i))) (b j) = commBilin Q (mkEnd y.1 (b i)) (b j)
      rw [hmkEnd_apply, hmkEnd_apply, ← he j]
      have hneg : -(Additive.ofMul (twoStepMk ((x 0).1 i))) =
          Additive.ofMul (twoStepMk (((x 0).1 i)⁻¹)) := by
        rw [map_inv]; rfl
      rw [hneg, hbilin_mk_eq]
    | zero =>
      simp only [funF, realize_finProdInfFormula_iff, Formula.realize_equal,
        BaumslagSolitarOne.bs1CommTerm_def, TauCeti.Group.realize_coeff_mul,
        TauCeti.Group.realize_coeff_inv, TauCeti.Group.realize_coeff_one, Term.realize_var,
        realize_groupConstTerm, eTerm, Sum.elim_inr, ← commutatorElement_def,
        FirstOrder.Ring.CompatibleRing.funMap_zero, SelfAdjCenterRing.ext_iff, coord, hbilin_ext]
      refine forall₂_congr fun i j ↦ ?_
      change 1 = ⁅y.1 i, e j⁆ ↔
        commBilin Q 0 (b j) = commBilin Q (mkEnd y.1 (b i)) (b j)
      rw [hmkEnd_apply, ← he j]
      have h0 : (0 : M) = Additive.ofMul (twoStepMk (1 : Q)) := by rw [map_one]; rfl
      rw [h0, hbilin_mk_eq, comm_center_left 1 (Subgroup.one_mem _)]
    | one =>
      simp only [funF, realize_finProdInfFormula_iff, Formula.realize_equal,
        BaumslagSolitarOne.bs1CommTerm_def, TauCeti.Group.realize_coeff_mul,
        TauCeti.Group.realize_coeff_inv, Term.realize_var, realize_groupConstTerm, eTerm,
        Sum.elim_inr, ← commutatorElement_def,
        FirstOrder.Ring.CompatibleRing.funMap_one, SelfAdjCenterRing.ext_iff, coord, hbilin_ext]
      refine forall₂_congr fun i j ↦ ?_
      change ⁅e i, e j⁆ = ⁅y.1 i, e j⁆ ↔
        commBilin Q (b i) (b j) = commBilin Q (mkEnd y.1 (b i)) (b j)
      rw [hmkEnd_apply, ← he i, ← he j, hbilin_mk_eq]
  exact ⟨A, ⟨Interpretation.ofAtomic n domF eqF coord hsurj heq funF hfun
    (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r)⟩⟩

end TwoStepAlgebra

/-! ### Section 4: Interpreting `ℤ` in Any `ℤ`-Finite Torsion-Free Commutative Ring -/

/-- Any nonzero element `b` of an integral domain `D` that is integral over `ℤ` divides a nonzero
integer inside `D`. -/
lemma exists_mul_eq_intCast_ne_zero {D : Type*} [CommRing D] [IsDomain D] {b : D} (hb : b ≠ 0)
    (hint : IsIntegral ℤ b) : ∃ (c : D) (m : ℤ), m ≠ 0 ∧ b * c = (m : D) := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hint
  have haux : ∀ n : ℕ, ∀ q : ℤ[X], q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval b q = 0 →
      ∃ (c : D) (m : ℤ), m ≠ 0 ∧ b * c = (m : D) := by
    intro n
    induction n with
    | zero =>
      intro q hdeg hq0 hq_eval
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [hqC, hc, map_zero])
      rw [hqC, Polynomial.aeval_C] at hq_eval
      have h1 : b * 0 = (q.coeff 0 : D) := by simpa [eq_intCast] using hq_eval.symm
      exact ⟨0, q.coeff 0, hc0, h1⟩
    | succ n ih =>
      intro q hdeg hq0 hq_eval
      by_cases hc0 : q.coeff 0 = 0
      · have hX : Polynomial.X * q.divX = q := by
          have h := Polynomial.X_mul_divX_add q
          rwa [hc0, map_zero, add_zero] at h
        have hdiv0 : q.divX ≠ 0 := fun h ↦ hq0 (by rw [← hX, h, mul_zero])
        have hdeg_div : q.divX.natDegree ≤ n := by
          have hnd : q.natDegree = q.divX.natDegree + 1 := by
            nth_rw 1 [← hX]
            exact Polynomial.natDegree_X_mul hdiv0
          omega
        have hdiv_eval : Polynomial.aeval b q.divX = 0 := by
          rw [← hX, map_mul, Polynomial.aeval_X] at hq_eval
          exact (mul_eq_zero.mp hq_eval).resolve_left hb
        exact ih q.divX hdeg_div hdiv0 hdiv_eval
      · have hX := Polynomial.X_mul_divX_add q
        rw [← hX, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hq_eval
        refine ⟨-Polynomial.aeval b q.divX, q.coeff 0, hc0, ?_⟩
        rw [mul_neg, neg_eq_iff_add_eq_zero]
        simpa [eq_intCast] using hq_eval
  exact haux p.natDegree p le_rfl hp_monic.ne_zero (by simpa [Polynomial.aeval_def] using hp_eval)

/-- Every `ℤ`-finite characteristic-zero integral domain `D` embeds into `𝓞 (FractionRing D)` for a
number field `FractionRing D`, and therefore interprets `ℤ`. -/
theorem interpretable_int_of_finite_domain_charZero
    (D : Type*) [CommRing D] [IsDomain D] [CharZero D] [Module.Finite ℤ D] :
    Interpretable Language.ring ℤ Language.ring D := by
  classical
  let K := FractionRing D
  have hK_char0 : CharZero K :=
    ⟨fun a b h ↦ Nat.cast_injective (R := D)
      (IsFractionRing.injective D K (by simpa only [map_natCast] using h))⟩
  obtain ⟨s, hs⟩ := (Module.finite_def (R := ℤ) (M := D)).mp inferInstance
  let T : Finset K := s.image (algebraMap D K)
  have hD_in_span : ∀ d : D, algebraMap D K d ∈ Submodule.span ℚ (T : Set K) := by
    intro d
    have hd : d ∈ Submodule.span ℤ (s : Set D) := by rw [hs]; trivial
    refine Submodule.span_induction (p := fun x _ ↦ algebraMap D K x ∈ Submodule.span ℚ (T : Set K))
      ?_ ?_ ?_ ?_ hd
    · intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem (algebraMap D K) hx))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have hsmul : algebraMap D K (a • x) = (a : ℚ) • algebraMap D K x := by
        rw [zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
      rw [hsmul]
      exact Submodule.smul_mem _ (a : ℚ) hx
  have hspan_top : Submodule.span ℚ (T : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨c, m, hm0, hbc⟩ := exists_mul_eq_intCast_ne_zero hb0 (IsIntegral.of_finite ℤ b)
    have hbm : algebraMap D K b * algebraMap D K c = (m : K) := by
      rw [← map_mul, hbc, map_intCast]
    have hmK : (m : K) ≠ 0 := by
      intro h0
      exact hm0 (Int.cast_injective (α := K) (by simpa using h0))
    have hbm0 : algebraMap D K b ≠ 0 := fun h0 ↦
      hb0 (IsFractionRing.injective D K (by rwa [map_zero]))
    have hdiv : algebraMap D K a / algebraMap D K b =
        ((m : ℚ)⁻¹) • algebraMap D K (a * c) := by
      rw [Algebra.smul_def, map_inv₀, map_intCast, map_mul, div_eq_iff hbm0]
      calc
        algebraMap D K a = (m : K)⁻¹ * (algebraMap D K a * (m : K)) := by
          rw [mul_left_comm, inv_mul_cancel₀ hmK, mul_one]
        _ = (m : K)⁻¹ * (algebraMap D K a * (algebraMap D K b * algebraMap D K c)) := by
          rw [hbm]
        _ = (m : K)⁻¹ * (algebraMap D K a * algebraMap D K c) * algebraMap D K b := by ring
    rw [hdiv]
    exact Submodule.smul_mem _ _ (hD_in_span (a * c))
  have hK_fd : FiniteDimensional ℚ K :=
    (Module.finite_def (R := ℚ) (M := K)).mpr ⟨T, hspan_top⟩
  have hK_nf : NumberField K := { to_charZero := hK_char0, to_finiteDimensional := hK_fd }
  let ι : D →+* 𝓞 K :=
    { toFun := fun d ↦ ⟨algebraMap D K d, by
        obtain ⟨p, hp_monic, hp_eval⟩ := IsIntegral.of_finite ℤ d
        refine ⟨p, hp_monic, ?_⟩
        have hcomp : (algebraMap D K).comp (algebraMap ℤ D) = Int.castRingHom K :=
          RingHom.ext fun z ↦ by simp
        have h1 : Polynomial.eval₂ ((algebraMap D K).comp (algebraMap ℤ D)) (algebraMap D K d) p =
            algebraMap D K (Polynomial.eval₂ (algebraMap ℤ D) d p) :=
          (Polynomial.hom_eval₂ p (algebraMap ℤ D) (algebraMap D K) d).symm
        rw [hp_eval, map_zero, hcomp] at h1
        exact h1⟩
      map_one' := Subtype.ext (map_one (algebraMap D K))
      map_mul' := fun x y ↦ Subtype.ext (map_mul (algebraMap D K) x y)
      map_zero' := Subtype.ext (map_zero (algebraMap D K))
      map_add' := fun x y ↦ Subtype.ext (map_add (algebraMap D K) x y) }
  have hι : Function.Injective ι := fun x y hxy ↦
    IsFractionRing.injective D K (congrArg Subtype.val hxy)
  exact @interpretable_int_of_injective_ringOfIntegers D K _ _ hK_nf ι hι

/-- Any nontrivial finitely generated `ℤ`-torsion-free commutative ring interprets `ℤ`. -/
theorem interpretable_int_of_finite_torsionFree_commRing
    (R : Type*) [CommRing R] [Nontrivial R] [Module.Finite ℤ R] [Module.IsTorsionFree ℤ R] :
    Interpretable Language.ring ℤ Language.ring R := by
  have hNoeth : IsNoetherianRing R := IsNoetherianRing.of_finite ℤ R
  let S : Set (Ideal R) := {I : Ideal R | ∃ a : R, a ≠ 0 ∧ I = ringAnnIdeal a}
  have hS_ne : S.Nonempty := ⟨ringAnnIdeal 1, 1, one_ne_zero, rfl⟩
  obtain ⟨P, ⟨a₀, ha₀, rfl⟩, hP_max⟩ :=
    (set_has_maximal_iff_noetherian (R := R) (M := R)).mpr hNoeth S hS_ne
  have hP_prime : (ringAnnIdeal a₀).IsPrime := by
    refine ⟨?_, fun {x y} hxy ↦ ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ ringAnnIdeal a₀ := by rw [htop]; trivial
      exact ha₀ (by simpa using h1)
    · by_cases hy : y ∈ ringAnnIdeal a₀
      · exact Or.inr hy
      · left
        have hya0 : y * a₀ ≠ 0 := hy
        have hle : ringAnnIdeal a₀ ≤ ringAnnIdeal (y * a₀) := fun z hz ↦ by
          change z * (y * a₀) = 0
          rw [mul_left_comm, hz, mul_zero]
        have heq : ringAnnIdeal a₀ = ringAnnIdeal (y * a₀) :=
          eq_of_le_of_not_lt hle (hP_max (ringAnnIdeal (y * a₀)) ⟨y * a₀, hya0, rfl⟩)
        rw [heq]
        change x * (y * a₀) = 0
        rw [← mul_assoc]
        exact hxy
  let D := R ⧸ ringAnnIdeal a₀
  have hD_dom : IsDomain D :=
    @Ideal.Quotient.isDomain R _ (ringAnnIdeal a₀) inferInstance hP_prime
  have hD_fin : Module.Finite ℤ D :=
    Module.Finite.of_surjective (Ideal.Quotient.mk (ringAnnIdeal a₀)).toIntLinearMap
      Ideal.Quotient.mk_surjective
  have hD_char0 : CharZero D := by
    refine ⟨fun m n hmn ↦ ?_⟩
    by_contra hne
    have hsub : ((m : R) - (n : R)) ∈ ringAnnIdeal a₀ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, map_natCast]
      exact sub_eq_zero.mpr hmn
    have hsmul : ((m : ℤ) - (n : ℤ)) • a₀ = 0 := by
      rw [zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact hsub
    have hne_int : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    exact ha₀ ((smul_eq_zero.mp hsmul).resolve_left hne_int)
  have hD_int : Interpretable Language.ring ℤ Language.ring D :=
    @interpretable_int_of_finite_domain_charZero D _ hD_dom hD_char0 hD_fin
  exact Interpretable.trans hD_int (interpretable_ring_quotient_of_annihilator a₀)

/-! ### Section 5: Main Theorem for Finitely Generated Virtually Nilpotent Groups -/

private lemma finite_selfAdjCenterRing_of_basis {Q : Type*} [Group Q] [IsTwoStep Q] {n : ℕ}
    [Module.Finite ℤ (Additive (TwoStepAb Q))]
    (b : Module.Basis (Fin n) ℤ (Additive (TwoStepAb Q))) :
    Module.Finite ℤ (SelfAdjCenterRing Q) := by
  let M := Additive (TwoStepAb Q)
  have : IsNoetherian ℤ M := isNoetherian_of_isNoetherianRing_of_finite ℤ M
  have : IsNoetherian ℤ (Fin n → M) := isNoetherian_pi'
  have : IsNoetherian ℤ (Module.End ℤ M) := isNoetherian_of_linearEquiv (b.constr ℤ)
  have : IsNoetherian ℤ (SelfAdjCenterRing Q) :=
    isNoetherian_of_injective SelfAdjCenterRing.valLinearMap SelfAdjCenterRing.val_injective
  exact Module.finite_def.mpr (IsNoetherian.noetherian ⊤)

/-- Every finitely generated torsion-free 2-step nilpotent non-abelian group interprets `ℤ`. -/
theorem interpretable_int_of_twoStep_torsionFree_nonAbelian
    (Q : Type u) [Group Q] [Group.FG Q] [IsTwoStep Q]
    (htf : ∀ x : Q, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    (hnonab : ∃ x y : Q, ⁅x, y⁆ ≠ 1) :
    Interpretable Language.ring ℤ Language.group Q := by
  let M := Additive (TwoStepAb Q)
  have hQ_nilp : Group.IsNilpotent Q := isNilpotent_of_isTwoStep
  have hAb_tf : ∀ a : TwoStepAb Q, ∀ n : ℕ, 0 < n → a ^ n = 1 → a = 1 :=
    @torsionFree_quotient_center Q _ hQ_nilp htf
  have hAb_fg : Group.FG (TwoStepAb Q) :=
    @Group.fg_of_surjective Q _ (TwoStepAb Q) _ inferInstance twoStepMk twoStepMk_surjective
  have hM_fin : Module.Finite ℤ M :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp hAb_fg)
  have hM_tf : Module.IsTorsionFree ℤ M := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun k m hkm ↦ ?_
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      have hpow : (Additive.toMul m) ^ k = 1 := hkm
      have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
      have hpow_nat : (Additive.toMul m) ^ k.natAbs = 1 := by
        rcases Int.natAbs_eq k with h | h
        · rwa [h, zpow_natCast] at hpow
        · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hpow
          exact hpow
      exact hAb_tf (Additive.toMul m) k.natAbs hpos hpow_nat
  obtain ⟨n, b⟩ := @Module.basisOfFiniteTypeTorsionFree' ℤ _ M _ _ _ _ hM_fin hM_tf
  have hR_fin : Module.Finite ℤ (SelfAdjCenterRing Q) :=
    @finite_selfAdjCenterRing_of_basis Q _ _ n hM_fin b
  have hR_tf : Module.IsTorsionFree ℤ (SelfAdjCenterRing Q) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun k r hkr ↦ ?_
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      ext x
      have hx : k • (r.val x) = 0 := congrArg (fun f : SelfAdjCenterRing Q ↦ f.val x) hkr
      have hiff : k • (r.val x) = 0 ↔ k = 0 ∨ r.val x = 0 := smul_eq_zero
      exact (hiff.mp hx).resolve_left hk
  have hR_nontriv : Nontrivial (SelfAdjCenterRing Q) := by
    obtain ⟨x, y, hxy⟩ := hnonab
    refine ⟨⟨1, 0, fun h10 ↦ hxy ?_⟩⟩
    have hx0 : twoStepMk x = 1 := by
      have h := congrArg (fun f : SelfAdjCenterRing Q ↦ f.val (Additive.ofMul (twoStepMk x))) h10
      exact h
    exact comm_center_left x ((twoStepMk_eq_one_iff x).mp hx0) y
  have hR_int : Interpretable Language.ring ℤ Language.ring (SelfAdjCenterRing Q) :=
    @interpretable_int_of_finite_torsionFree_commRing (SelfAdjCenterRing Q) _
      hR_nontriv hR_fin hR_tf
  exact Interpretable.trans hR_int (interpretable_selfAdjCenterRing b)

/-- **Case 1 of Noskov's Theorem**: Every finitely generated virtually nilpotent group `G` that is
not virtually abelian interprets the ring of integers `ℤ` with parameters. -/
theorem interpretable_int_of_fg_virtuallyNilpotent {G : Type u} [Group G] [Group.FG G]
    (hvn : Group.IsVirtuallyNilpotent G) (hva : ¬ Group.IsVirtuallyAbelian G) :
    Interpretable Language.ring ℤ Language.group G := by
  obtain ⟨Q, _, hQ_fg, hQ_tf, hQ_two, hQ_nonab, hQ_interp⟩ :=
    exists_interpretable_twoStep_torsionFree_nonAbelian hvn hva
  have hQ_int : Interpretable Language.ring ℤ Language.group Q :=
    @interpretable_int_of_twoStep_torsionFree_nonAbelian Q _ hQ_fg ⟨hQ_two⟩ hQ_tf hQ_nonab
  exact Interpretable.trans hQ_int hQ_interp

end Group
