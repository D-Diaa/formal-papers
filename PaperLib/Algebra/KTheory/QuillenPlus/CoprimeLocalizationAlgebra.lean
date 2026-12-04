/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coprime Four-Term Localization Algebra, `l`-Primary Torsion, and Residue Field Cardinality

This module formalizes elementary abelian-group and number-field residue algebra used across
localization exact sequences under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **`l`-primary torsion and Sylow cardinality**: `lPrimarySubgroup`, `mapLPrimary`,
   `sylowOfLPrimary`, and `natCard_lPrimarySubgroup`.
2. **Mod-`l ^ n` quotients and `ℤ_[l]`-tensor completion**: `lPowMultipleSubgroup`,
   `modLPowQuot`, `mkModLPowQuot`, `mapModLPowQuot`, `isUnit_natCast_padicInt_iff_coprime`,
   `subsingleton_padicTensor_of_coprime`, and `mapPadicTensor`.
3. **Exact four-term sequence localization invariance**: across any `FourTermSeq A B C D`
   satisfying `ExactAtBoth` with finite `l`-coprime flanking terms, `midMap` induces bijections on
   `lPrimarySubgroup`, `modLPowQuot`, and `ℤ_[l] ⊗[ℤ] -`.
4. **Number-field residue field cardinality above a prime**: `residueCard`,
   `residueCard_eq_prime_pow`, `two_le_residueCard_of_mem`, `coprime_pow_residueCard_sub_one`, and
   `isMaximal_and_residueCard_rat_span_prime`.
-/

@[expose] public section

open scoped TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenPlus.CoprimeLocalizationAlgebra

/-! ### 1. Concrete `l`-Primary Torsion Subgroup and Sylow Cardinality -/

/-- The `l`-primary torsion subgroup `A[l^∞]` of an additive commutative group `A`. -/
def lPrimarySubgroup (l : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | ∃ k : ℕ, (l ^ k) • a = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨j, hj⟩ ⟨k, hk⟩
    refine ⟨j + k, ?_⟩
    rw [nsmul_add, pow_add, mul_nsmul, hj, smul_zero, mul_comm, mul_nsmul, hk, smul_zero, add_zero]
  neg_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

/-- Membership in `lPrimarySubgroup l A` holds iff some power `l ^ k` annihilates `a`. -/
@[scoped simp]
theorem mem_lPrimarySubgroup_iff {l : ℕ} {A : Type*} [AddCommGroup A] {a : A} :
    a ∈ lPrimarySubgroup l A ↔ ∃ k : ℕ, (l ^ k) • a = 0 :=
  Iff.rfl

/-- Functorial pushforward on `l`-primary torsion subgroups induced by `f : B →+ C`. -/
def mapLPrimary (l : ℕ) {B C : Type*} [AddCommGroup B] [AddCommGroup C] (f : B →+ C) :
    lPrimarySubgroup l B →+ lPrimarySubgroup l C where
  toFun x :=
    ⟨f x.1, by
      rcases x.2 with ⟨k, hk⟩
      exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)

/-- Coercion formula for `mapLPrimary l f`. -/
@[scoped simp]
theorem coe_mapLPrimary_apply (l : ℕ) {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (f : B →+ C) (x : lPrimarySubgroup l B) :
    ((mapLPrimary l f x : lPrimarySubgroup l C) : C) = f x.1 :=
  rfl

/-- `mapLPrimary` preserves identity and composition of additive group homomorphisms. -/
@[scoped simp]
theorem mapLPrimary_id (l : ℕ) (B : Type*) [AddCommGroup B] :
    mapLPrimary l (AddMonoidHom.id B) = AddMonoidHom.id (lPrimarySubgroup l B) := by
  ext x
  rfl

/-- `mapLPrimary` is functorial under homomorphism composition. -/
theorem mapLPrimary_comp (l : ℕ) {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (g : B →+ C) (f : A →+ B) :
    mapLPrimary l (g.comp f) = (mapLPrimary l g).comp (mapLPrimary l f) := by
  ext x
  rfl

/-- Every element of a finite additive commutative group `A` is annihilated by `Nat.card A`. -/
theorem natCard_nsmul_eq_zero {A : Type*} [AddCommGroup A] [Finite A] (a : A) :
    (Nat.card A) • a = 0 := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

/-- Bézout scalar decomposition `gcdA m n • (m • a) + gcdB m n • (n • a) = a` for coprime `m, n`. -/
theorem zsmul_bezout_coprime {A : Type*} [AddCommGroup A] {m n : ℕ} (hcop : Nat.Coprime m n)
    (a : A) :
    Nat.gcdA m n • (m • a) + Nat.gcdB m n • (n • a) = a := by
  have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h.symm
  calc Nat.gcdA m n • (m • a) + Nat.gcdB m n • (n • a)
      = (Nat.gcdA m n * (m : ℤ) + Nat.gcdB m n * (n : ℤ)) • a := by
          rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
    _ = ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) • a := by
          congr 1
          ring
    _ = (1 : ℤ) • a := by rw [hbez]
    _ = a := one_zsmul a

/-- If `a : A` is annihilated by coprime natural numbers `m` and `n`, then `a = 0`. -/
theorem eq_zero_of_coprime_nsmul {A : Type*} [AddCommGroup A] {m n : ℕ} {a : A}
    (hcop : Nat.Coprime m n) (hm : m • a = 0) (hn : n • a = 0) :
    a = 0 := by
  have h := zsmul_bezout_coprime hcop a
  rw [hm, hn, smul_zero, smul_zero, add_zero] at h
  exact h.symm

/-- For any `l : ℕ`, `AddSubgroup.toSubgroup (lPrimarySubgroup l B)` is an `l`-group. -/
theorem isPGroup_toSubgroup_lPrimarySubgroup (l : ℕ) (B : Type*) [AddCommGroup B] :
    IsPGroup l ↥(AddSubgroup.toSubgroup (lPrimarySubgroup l B)) := by
  rintro ⟨x, k, hk⟩
  exact ⟨k, Subtype.ext (Multiplicative.toAdd.injective (by simpa [toAdd_pow] using hk))⟩

/-- `lPrimarySubgroup l B` forms the canonical Sylow `l`-subgroup of `Multiplicative B`. -/
noncomputable def sylowOfLPrimary (l : ℕ) (B : Type*) [AddCommGroup B] :
    Sylow l (Multiplicative B) where
  toSubgroup := AddSubgroup.toSubgroup (lPrimarySubgroup l B)
  maximal_isPGroup := by
    refine ⟨isPGroup_toSubgroup_lPrimarySubgroup l B, fun Q hQ _ x hxQ => ?_⟩
    rcases hQ ⟨x, hxQ⟩ with ⟨k, hk⟩
    exact ⟨k, by simpa [toAdd_pow] using congrArg Multiplicative.toAdd (congrArg Subtype.val hk)⟩

/-- Underlying `Subgroup` of `sylowOfLPrimary l B`. -/
@[scoped simp]
theorem coe_sylowOfLPrimary (l : ℕ) (B : Type*) [AddCommGroup B] :
    (sylowOfLPrimary l B : Subgroup (Multiplicative B)) =
      AddSubgroup.toSubgroup (lPrimarySubgroup l B) :=
  rfl

/-- Every Sylow `l`-subgroup of `Multiplicative B` equals `sylowOfLPrimary l B`. -/
theorem eq_sylowOfLPrimary (l : ℕ) (B : Type*) [AddCommGroup B]
    (P : Sylow l (Multiplicative B)) :
    P = sylowOfLPrimary l B := by
  have hsub : (P : Subgroup (Multiplicative B)) ≤
      AddSubgroup.toSubgroup (lPrimarySubgroup l B) := by
    intro y hy
    rcases P.2.1 ⟨y, hy⟩ with ⟨k, hk⟩
    exact ⟨k, by simpa [toAdd_pow] using congrArg Multiplicative.toAdd (congrArg Subtype.val hk)⟩
  have hsup := P.2.2 (isPGroup_toSubgroup_lPrimarySubgroup l B) hsub
  ext x
  exact ⟨fun hx => hsub hx, fun hx => hsup hx⟩

/-- For finite `B` and prime `l`, `Nat.card (lPrimarySubgroup l B) = l ^ padicValNat l |B|`. -/
theorem natCard_lPrimarySubgroup (l : ℕ) [Fact l.Prime] (B : Type*) [AddCommGroup B] [Finite B]
    (hB : 0 < Nat.card B) :
    Nat.card (lPrimarySubgroup l B) = l ^ padicValNat l (Nat.card B) := by
  have h1 := Sylow.card_eq_multiplicity (sylowOfLPrimary l B)
  have h2 : (Nat.card (Multiplicative B)).factorization l = padicValNat l (Nat.card B) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.factorization_def _ (Fact.out : l.Prime),
      ← Nat.padicValNat_def]
  have h3 : Nat.card (lPrimarySubgroup l B) =
      Nat.card ↥(sylowOfLPrimary l B : Subgroup (Multiplicative B)) :=
    Nat.card_congr
      { toFun := fun x => ⟨Multiplicative.ofAdd x.1, x.2⟩
        invFun := fun y => ⟨Multiplicative.toAdd y.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact Nat.mul_right_cancel hB (by rw [h3, h1, h2])

/-- If finite `A` has order coprime to `l`, then `lPrimarySubgroup l A = ⊥` and has cardinality
`1`. -/
theorem lPrimarySubgroup_eq_bot_of_coprime (l : ℕ) (A : Type*) [AddCommGroup A] [Finite A]
    (hcop : Nat.Coprime l (Nat.card A)) :
    lPrimarySubgroup l A = ⊥ ∧ Nat.card (lPrimarySubgroup l A) = 1 := by
  have hbot : lPrimarySubgroup l A = ⊥ := by
    ext a
    rw [mem_lPrimarySubgroup_iff, AddSubgroup.mem_bot]
    refine ⟨?_, fun h => ⟨0, by rw [h, smul_zero]⟩⟩
    rintro ⟨k, hk⟩
    exact eq_zero_of_coprime_nsmul (hcop.pow_left k) hk (natCard_nsmul_eq_zero a)
  have hsub : Subsingleton (lPrimarySubgroup l A) := ⟨fun x y => Subtype.ext (by
    have hx : x.1 ∈ (⊥ : AddSubgroup A) := hbot ▸ x.2
    have hy : y.1 ∈ (⊥ : AddSubgroup A) := hbot ▸ y.2
    rw [AddSubgroup.mem_bot.mp hx, AddSubgroup.mem_bot.mp hy])⟩
  exact ⟨hbot, Nat.card_unique⟩

/-! ### 2. Mod-`l ^ n` Quotients and `ℤ_[l]`-Tensor Completion on `AddCommGroup` -/

/-- Subgroup `l ^ n • A` of `l ^ n`-multiples inside an additive commutative group `A`. -/
def lPowMultipleSubgroup (l n : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {a : A | ∃ x : A, (l ^ n) • x = a}
  zero_mem' := ⟨0, smul_zero (l ^ n)⟩
  add_mem' := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, smul_add (l ^ n) x y⟩
  neg_mem' := by
    rintro a ⟨x, rfl⟩
    exact ⟨-x, smul_neg (l ^ n) x⟩

/-- Membership in `lPowMultipleSubgroup l n A` holds iff an element is an `l ^ n`-multiple. -/
@[scoped simp]
theorem mem_lPowMultipleSubgroup_iff {l n : ℕ} {A : Type*} [AddCommGroup A] {a : A} :
    a ∈ lPowMultipleSubgroup l n A ↔ ∃ x : A, (l ^ n) • x = a :=
  Iff.rfl

/-- At `n = 0`, `lPowMultipleSubgroup l 0 A = ⊤`, and `n ↦ lPowMultipleSubgroup l n A` is
antitone. -/
theorem antitone_lPowMultipleSubgroup (l : ℕ) (A : Type*) [AddCommGroup A] :
    lPowMultipleSubgroup l 0 A = ⊤ ∧ Antitone (fun n => lPowMultipleSubgroup l n A) := by
  constructor
  · ext a
    simp [mem_lPowMultipleSubgroup_iff]
  · intro m n hmn a ha
    rcases ha with ⟨x, rfl⟩
    exact ⟨(l ^ (n - m)) • x, by rw [← mul_nsmul, ← pow_add, Nat.sub_add_cancel hmn]⟩

/-- Concrete mod-`l ^ n` quotient `A / (l ^ n • A)` of an additive commutative group `A`. -/
def modLPowQuot (l n : ℕ) (A : Type*) [AddCommGroup A] : Type _ :=
  A ⧸ lPowMultipleSubgroup l n A

/-- Additive commutative group structure on `modLPowQuot l n A`. -/
scoped instance instAddCommGroupModLPowQuot (l n : ℕ) (A : Type*) [AddCommGroup A] :
    AddCommGroup (modLPowQuot l n A) :=
  QuotientAddGroup.Quotient.addCommGroup (lPowMultipleSubgroup l n A)

/-- Canonical quotient projection `A →+ modLPowQuot l n A`. -/
def mkModLPowQuot (l n : ℕ) (A : Type*) [AddCommGroup A] : A →+ modLPowQuot l n A :=
  QuotientAddGroup.mk' (lPowMultipleSubgroup l n A)

/-- Surjectivity and kernel characterization of `mkModLPowQuot l n A`. -/
theorem surjective_and_ker_mkModLPowQuot (l n : ℕ) (A : Type*) [AddCommGroup A] :
    Function.Surjective (mkModLPowQuot l n A) ∧
      AddMonoidHom.ker (mkModLPowQuot l n A) = lPowMultipleSubgroup l n A :=
  ⟨QuotientAddGroup.mk'_surjective (lPowMultipleSubgroup l n A),
    QuotientAddGroup.ker_mk' (lPowMultipleSubgroup l n A)⟩

/-- Functorial pushforward `modLPowQuot l n B →+ modLPowQuot l n C` induced by `f : B →+ C`. -/
def mapModLPowQuot (l n : ℕ) {B C : Type*} [AddCommGroup B] [AddCommGroup C] (f : B →+ C) :
    modLPowQuot l n B →+ modLPowQuot l n C :=
  QuotientAddGroup.map (lPowMultipleSubgroup l n B) (lPowMultipleSubgroup l n C) f (by
    rintro b ⟨x, rfl⟩
    exact ⟨f x, (map_nsmul f (l ^ n) x).symm⟩)

/-- Action of `mapModLPowQuot l n f` on quotient classes. -/
@[scoped simp]
theorem mapModLPowQuot_mk (l n : ℕ) {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (f : B →+ C) (b : B) :
    mapModLPowQuot l n f (mkModLPowQuot l n B b) = mkModLPowQuot l n C (f b) :=
  rfl

/-- `mapModLPowQuot` preserves identity and composition of homomorphisms. -/
@[scoped simp]
theorem mapModLPowQuot_id (l n : ℕ) (B : Type*) [AddCommGroup B] :
    mapModLPowQuot l n (AddMonoidHom.id B) = AddMonoidHom.id (modLPowQuot l n B) := by
  ext x
  rcases (surjective_and_ker_mkModLPowQuot l n B).1 x with ⟨b, rfl⟩
  rfl

/-- Projective transition homomorphism `modLPowQuot l n A →+ modLPowQuot l m A` for `m ≤ n`. -/
def transitionModLPowQuot (l : ℕ) {m n : ℕ} (hmn : m ≤ n) (A : Type*) [AddCommGroup A] :
    modLPowQuot l n A →+ modLPowQuot l m A :=
  QuotientAddGroup.map (lPowMultipleSubgroup l n A) (lPowMultipleSubgroup l m A)
    (AddMonoidHom.id A) ((antitone_lPowMultipleSubgroup l A).2 hmn)

/-- Naturality of projective transition maps `transitionModLPowQuot` along `f : B →+ C`. -/
theorem transitionModLPowQuot_naturality (l : ℕ) {m n : ℕ} (hmn : m ≤ n) {B C : Type*}
    [AddCommGroup B] [AddCommGroup C] (f : B →+ C) :
    (transitionModLPowQuot l hmn C).comp (mapModLPowQuot l n f) =
      (mapModLPowQuot l m f).comp (transitionModLPowQuot l hmn B) := by
  ext x
  rcases (surjective_and_ker_mkModLPowQuot l n B).1 x with ⟨b, rfl⟩
  rfl

/-- If finite `A` has order coprime to `l`, then `lPowMultipleSubgroup l n A = ⊤` and
`modLPowQuot l n A` is a subsingleton of cardinality `1`. -/
theorem modLPowQuot_subsingleton_of_coprime (l n : ℕ) (A : Type*) [AddCommGroup A] [Finite A]
    (hcop : Nat.Coprime l (Nat.card A)) :
    lPowMultipleSubgroup l n A = ⊤ ∧ Subsingleton (modLPowQuot l n A) ∧
      Nat.card (modLPowQuot l n A) = 1 := by
  have htop : lPowMultipleSubgroup l n A = ⊤ := by
    ext a
    simp only [mem_lPowMultipleSubgroup_iff, AddSubgroup.mem_top, iff_true]
    refine ⟨Nat.gcdA (l ^ n) (Nat.card A) • a, ?_⟩
    have h := zsmul_bezout_coprime (hcop.pow_left n) a
    rw [natCard_nsmul_eq_zero a, smul_zero, add_zero, smul_comm] at h
    exact h
  have hsub : Subsingleton (modLPowQuot l n A) := ⟨fun x y => by
    rcases (surjective_and_ker_mkModLPowQuot l n A).1 x with ⟨a, rfl⟩
    rcases (surjective_and_ker_mkModLPowQuot l n A).1 y with ⟨b, rfl⟩
    have hab : a - b ∈ AddMonoidHom.ker (mkModLPowQuot l n A) := by
      rw [(surjective_and_ker_mkModLPowQuot l n A).2, htop]
      trivial
    rw [AddMonoidHom.mem_ker, map_sub] at hab
    exact sub_eq_zero.mp hab⟩
  have : Nonempty (modLPowQuot l n A) := ⟨0⟩
  exact ⟨htop, hsub, Nat.card_unique⟩

/-- In `ℤ_[l]`, a natural number `m` casts to a unit iff `Nat.Coprime l m`. -/
theorem isUnit_natCast_padicInt_iff_coprime (l : ℕ) [Fact l.Prime] (m : ℕ) :
    IsUnit (m : ℤ_[l]) ↔ Nat.Coprime l m := by
  rw [PadicInt.isUnit_iff, (Fact.out : l.Prime).coprime_iff_not_dvd]
  have hle : ‖((m : ℤ) : ℤ_[l])‖ ≤ 1 := PadicInt.norm_le_one ((m : ℤ) : ℤ_[l])
  have hdvd : ‖((m : ℤ) : ℤ_[l])‖ < 1 ↔ (l : ℤ) ∣ (m : ℤ) :=
    PadicInt.norm_int_lt_one_iff_dvd (m : ℤ)
  simp only [Int.natCast_dvd_natCast, Int.cast_natCast] at hdvd hle
  refine ⟨fun hnorm hlm => ?_, fun hndvd => ?_⟩
  · have hlt : ‖(m : ℤ_[l])‖ < 1 := hdvd.mpr hlm
    linarith
  · have hnlt : ¬ ‖(m : ℤ_[l])‖ < 1 := mt hdvd.mp hndvd
    linarith

/-- If `m • a = 0` with `Nat.Coprime l m`, then `z ⊗ₜ[ℤ] a = 0` in `ℤ_[l] ⊗[ℤ] A`. -/
theorem tmul_eq_zero_padicInt_of_nsmul (l : ℕ) [Fact l.Prime] {A : Type*} [AddCommGroup A]
    {m : ℕ} {a : A} (hcop : Nat.Coprime l m) (hm : m • a = 0) (z : ℤ_[l]) :
    z ⊗ₜ[ℤ] a = (0 : ℤ_[l] ⊗[ℤ] A) := by
  rcases (isUnit_natCast_padicInt_iff_coprime l m).mpr hcop with ⟨u, hu⟩
  have hdecomp : z = (m : ℤ) • (z * ↑u⁻¹) := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm (m : ℤ_[l]), ← hu, mul_assoc, Units.inv_mul,
      mul_one]
  rw [hdecomp, TensorProduct.smul_tmul, natCast_zsmul, hm, TensorProduct.tmul_zero]

/-- If finite `A` has order coprime to prime `l`, then `ℤ_[l] ⊗[ℤ] A` is a subsingleton. -/
theorem subsingleton_padicTensor_of_coprime (l : ℕ) [Fact l.Prime] (A : Type*) [AddCommGroup A]
    [Finite A] (hcop : Nat.Coprime l (Nat.card A)) :
    Subsingleton (ℤ_[l] ⊗[ℤ] A) := by
  refine ⟨fun x y => ?_⟩
  suffices hzero : ∀ t : ℤ_[l] ⊗[ℤ] A, t = 0 by rw [hzero x, hzero y]
  intro t
  refine TensorProduct.inductionOn t
    (fun z a => tmul_eq_zero_padicInt_of_nsmul l hcop (natCard_nsmul_eq_zero a) z) ?_
  intro u v hu hv
  rw [hu, hv, add_zero]

/-- Functorial `ℤ_[l]`-linear map `(ℤ_[l] ⊗[ℤ] B) →ₗ[ℤ_[l]] (ℤ_[l] ⊗[ℤ] C)` along `f : B →+ C`. -/
noncomputable def mapPadicTensor (l : ℕ) [Fact l.Prime] {B C : Type*} [AddCommGroup B]
    [AddCommGroup C] (f : B →+ C) :
    (ℤ_[l] ⊗[ℤ] B) →ₗ[ℤ_[l]] (ℤ_[l] ⊗[ℤ] C) :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id f.toIntLinearMap

/-- Action of `mapPadicTensor l f` on pure tensors `z ⊗ₜ[ℤ] b`. -/
@[scoped simp]
theorem mapPadicTensor_tmul (l : ℕ) [Fact l.Prime] {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (f : B →+ C) (z : ℤ_[l]) (b : B) :
    mapPadicTensor l f (z ⊗ₜ[ℤ] b) = z ⊗ₜ[ℤ] (f b) :=
  rfl

/-- `mapPadicTensor` preserves identity maps and homomorphism composition. -/
@[scoped simp]
theorem mapPadicTensor_id (l : ℕ) [Fact l.Prime] (B : Type*) [AddCommGroup B] :
    mapPadicTensor l (AddMonoidHom.id B) = LinearMap.id :=
  TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl

/-- `mapPadicTensor` is functorial under homomorphism composition. -/
theorem mapPadicTensor_comp (l : ℕ) [Fact l.Prime] {A B C : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] (g : B →+ C) (f : A →+ B) :
    mapPadicTensor l (g.comp f) = (mapPadicTensor l g).comp (mapPadicTensor l f) :=
  TensorProduct.AlgebraTensorModule.ext fun _ _ => rfl

/-! ### 3. Four-Term Exact Sequence Localization Invariance Across `l`-Coprime Flanking Terms -/

/-- A concrete four-term diagram `A →+ B →+ C →+ D` of additive commutative groups. -/
structure FourTermSeq (A B C D : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] where
  /-- Left flanking homomorphism `A →+ B`. -/
  leftMap : A →+ B
  /-- Central homomorphism `B →+ C`. -/
  midMap : B →+ C
  /-- Right flanking homomorphism `C →+ D`. -/
  rightMap : C →+ D

section FourTermInvariance

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- Exactness of `S : FourTermSeq A B C D` at both interior positions `B` and `C`. -/
def ExactAtBoth (S : FourTermSeq A B C D) : Prop :=
  S.leftMap.range = S.midMap.ker ∧ S.midMap.range = S.rightMap.ker

/-- Unfolding characterization of `ExactAtBoth S`. -/
theorem exactAtBoth_iff (S : FourTermSeq A B C D) :
    ExactAtBoth S ↔ S.leftMap.range = S.midMap.ker ∧ S.midMap.range = S.rightMap.ker :=
  Iff.rfl

/-- Bijectivity of `mapLPrimary l S.midMap` across finite `l`-coprime flanking terms. -/
theorem bijective_mapLPrimary_of_coprime (l : ℕ) [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    Function.Bijective (mapLPrimary l S.midMap) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    have hker : x.1 - y.1 ∈ S.midMap.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    rw [← hS.1] at hker
    rcases hker with ⟨a, ha⟩
    have hcard : (Nat.card A) • (x.1 - y.1) = 0 := by
      rw [← ha, ← map_nsmul, natCard_nsmul_eq_zero a, map_zero]
    rcases (lPrimarySubgroup l B).sub_mem x.2 y.2 with ⟨k, hk⟩
    exact sub_eq_zero.mp (eq_zero_of_coprime_nsmul (hA.pow_left k) hk hcard)
  · intro c
    rcases c.2 with ⟨k, hk⟩
    have hkerD : (Nat.card D) • c.1 ∈ S.rightMap.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, natCard_nsmul_eq_zero (S.rightMap c.1)]
    rw [← hS.2] at hkerD
    rcases hkerD with ⟨b0, hb0⟩
    have hkerB : (l ^ k) • b0 ∈ S.midMap.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, hb0, smul_comm, hk, smul_zero]
    rw [← hS.1] at hkerB
    rcases hkerB with ⟨a0, ha0⟩
    set b1 : B := (Nat.card A) • b0
    have hb1_mem : b1 ∈ lPrimarySubgroup l B := ⟨k, by
      change (l ^ k) • ((Nat.card A) • b0) = 0
      rw [smul_comm, ← ha0, ← map_nsmul, natCard_nsmul_eq_zero a0, map_zero]⟩
    set m : ℕ := Nat.card A * Nat.card D
    have hcop_m : Nat.Coprime (l ^ k) m := (hA.mul_right hD).pow_left k
    refine ⟨⟨Nat.gcdB (l ^ k) m • b1, (lPrimarySubgroup l B).zsmul_mem hb1_mem _⟩, Subtype.ext ?_⟩
    change S.midMap (Nat.gcdB (l ^ k) m • b1) = c.1
    have hfb1 : S.midMap b1 = m • c.1 := by
      change S.midMap ((Nat.card A) • b0) = (Nat.card A * Nat.card D) • c.1
      rw [map_nsmul, hb0, ← mul_nsmul']
    rw [map_zsmul, hfb1]
    have hbez := zsmul_bezout_coprime hcop_m c.1
    rw [hk, smul_zero, zero_add] at hbez
    exact hbez

/-- On-the-nose additive isomorphism `lPrimarySubgroup l B ≃+ lPrimarySubgroup l C` across finite
`l`-coprime flanking terms `A` and `D`. -/
noncomputable def lPrimaryEquivOfCoprime (l : ℕ) [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    lPrimarySubgroup l B ≃+ lPrimarySubgroup l C :=
  AddEquiv.ofBijective (mapLPrimary l S.midMap) (bijective_mapLPrimary_of_coprime l S hS hA hD)

/-- Coercing `lPrimaryEquivOfCoprime` to `AddMonoidHom` recovers `mapLPrimary l S.midMap`. -/
@[scoped simp]
theorem toAddMonoidHom_lPrimaryEquivOfCoprime (l : ℕ) [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    AddEquiv.toAddMonoidHom (lPrimaryEquivOfCoprime l S hS hA hD) = mapLPrimary l S.midMap :=
  rfl

/-- Exact equality of `l`-primary cardinalities and `l`-adic valuations across finite `l`-coprime
flanking terms. -/
theorem natCard_and_padicValNat_eq_of_coprime (l : ℕ) [Fact l.Prime] [Finite A] [Finite B]
    [Finite C] [Finite D] (S : FourTermSeq A B C D) (hS : ExactAtBoth S)
    (hA : Nat.Coprime l (Nat.card A)) (hD : Nat.Coprime l (Nat.card D))
    (hB : 0 < Nat.card B) (hC : 0 < Nat.card C) :
    Nat.card (lPrimarySubgroup l B) = Nat.card (lPrimarySubgroup l C) ∧
      padicValNat l (Nat.card B) = padicValNat l (Nat.card C) := by
  have hcard : Nat.card (lPrimarySubgroup l B) = Nat.card (lPrimarySubgroup l C) :=
    Nat.card_congr (lPrimaryEquivOfCoprime l S hS hA hD).toEquiv
  have hpow : l ^ padicValNat l (Nat.card B) = l ^ padicValNat l (Nat.card C) := by
    rw [← natCard_lPrimarySubgroup l B hB, ← natCard_lPrimarySubgroup l C hC, hcard]
  exact ⟨hcard, Nat.pow_right_injective (Fact.out : l.Prime).two_le hpow⟩

/-- Bijectivity of `mapModLPowQuot l n S.midMap` across finite `l`-coprime flanking terms. -/
theorem bijective_mapModLPowQuot_of_coprime (l n : ℕ) [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    Function.Bijective (mapModLPowQuot l n S.midMap) := by
  constructor
  · intro x y hxy
    have hsub : mapModLPowQuot l n S.midMap (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rcases (surjective_and_ker_mkModLPowQuot l n B).1 (x - y) with ⟨b, hb⟩
    rw [← hb, mapModLPowQuot_mk] at hsub
    have hmemC : S.midMap b ∈ lPowMultipleSubgroup l n C :=
      (surjective_and_ker_mkModLPowQuot l n C).2 ▸ hsub
    rcases hmemC with ⟨c0, hc0⟩
    have hkerD : (Nat.card D) • c0 ∈ S.rightMap.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, natCard_nsmul_eq_zero (S.rightMap c0)]
    rw [← hS.2] at hkerD
    rcases hkerD with ⟨b1, hb1⟩
    have hkerB : (Nat.card D) • b - (l ^ n) • b1 ∈ S.midMap.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, map_nsmul, hb1, ← hc0, smul_comm, sub_self]
    rw [← hS.1] at hkerB
    rcases hkerB with ⟨a0, ha0⟩
    have hkill : (Nat.card A) • ((Nat.card D) • b - (l ^ n) • b1) = 0 := by
      rw [← ha0, ← map_nsmul, natCard_nsmul_eq_zero a0, map_zero]
    set m : ℕ := Nat.card A * Nat.card D
    have hm_eq : m • b = (l ^ n) • ((Nat.card A) • b1) := by
      rw [smul_sub, ← mul_nsmul', smul_comm (Nat.card A) (l ^ n) b1] at hkill
      exact sub_eq_zero.mp hkill
    have hcop_m : Nat.Coprime (l ^ n) m := (hA.mul_right hD).pow_left n
    have hb_mem : b ∈ lPowMultipleSubgroup l n B := by
      refine ⟨Nat.gcdA (l ^ n) m • b + Nat.gcdB (l ^ n) m • ((Nat.card A) • b1), ?_⟩
      have hbez := zsmul_bezout_coprime hcop_m b
      rw [hm_eq, smul_comm (Nat.gcdA (l ^ n) m) (l ^ n) b,
        smul_comm (Nat.gcdB (l ^ n) m) (l ^ n) ((Nat.card A) • b1), ← smul_add] at hbez
      exact hbez
    have hb_ker : b ∈ AddMonoidHom.ker (mkModLPowQuot l n B) := by
      rw [(surjective_and_ker_mkModLPowQuot l n B).2]
      exact hb_mem
    have hzero : x - y = 0 := by
      rw [← hb]
      exact hb_ker
    exact sub_eq_zero.mp hzero
  · intro y
    rcases (surjective_and_ker_mkModLPowQuot l n C).1 y with ⟨c, rfl⟩
    have hkerD : (Nat.card D) • c ∈ S.rightMap.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, natCard_nsmul_eq_zero (S.rightMap c)]
    rw [← hS.2] at hkerD
    rcases hkerD with ⟨b0, hb0⟩
    have hcop : Nat.Coprime (l ^ n) (Nat.card D) := hD.pow_left n
    refine ⟨mkModLPowQuot l n B (Nat.gcdB (l ^ n) (Nat.card D) • b0), ?_⟩
    rw [mapModLPowQuot_mk]
    apply eq_of_sub_eq_zero
    rw [← map_sub]
    have hmem : S.midMap (Nat.gcdB (l ^ n) (Nat.card D) • b0) - c ∈
        lPowMultipleSubgroup l n C := by
      refine ⟨-(Nat.gcdA (l ^ n) (Nat.card D) • c), ?_⟩
      have hbez := zsmul_bezout_coprime hcop c
      rw [smul_comm (Nat.gcdA (l ^ n) (Nat.card D)) (l ^ n) c, ← hb0, ← map_zsmul] at hbez
      rw [smul_neg]
      nth_rw 2 [← hbez]
      abel
    have hkerC : S.midMap (Nat.gcdB (l ^ n) (Nat.card D) • b0) - c ∈
        AddMonoidHom.ker (mkModLPowQuot l n C) := by
      rw [(surjective_and_ker_mkModLPowQuot l n C).2]
      exact hmem
    exact hkerC

/-- On-the-nose mod-`l ^ n` quotient additive isomorphism `modLPowQuot l n B ≃+ modLPowQuot l n C`
for every `n : ℕ`. -/
noncomputable def modLPowQuotEquivOfCoprime (l n : ℕ) [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    modLPowQuot l n B ≃+ modLPowQuot l n C :=
  AddEquiv.ofBijective (mapModLPowQuot l n S.midMap)
    (bijective_mapModLPowQuot_of_coprime l n S hS hA hD)

/-- Coercing `modLPowQuotEquivOfCoprime` to `AddMonoidHom` recovers
`mapModLPowQuot l n S.midMap`. -/
@[scoped simp]
theorem toAddMonoidHom_modLPowQuotEquivOfCoprime (l n : ℕ) [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    AddEquiv.toAddMonoidHom (modLPowQuotEquivOfCoprime l n S hS hA hD) =
      mapModLPowQuot l n S.midMap :=
  rfl

/-- Preimage independence in `ℤ_[l] ⊗[ℤ] B` when `S.midMap b₁ = S.midMap b₂` and `A` has finite
order coprime to `l`. -/
private theorem padicTensor_eq_of_midMap_eq (l : ℕ) [Fact l.Prime] [Finite A]
    (S : FourTermSeq A B C D) (hleft : S.leftMap.range = S.midMap.ker)
    (hA : Nat.Coprime l (Nat.card A)) {b1 b2 : B} (hb : S.midMap b1 = S.midMap b2) (z : ℤ_[l]) :
    z ⊗ₜ[ℤ] b1 = (z ⊗ₜ[ℤ] b2 : ℤ_[l] ⊗[ℤ] B) := by
  apply sub_eq_zero.mp
  rw [← TensorProduct.tmul_sub]
  have hker : b1 - b2 ∈ S.midMap.ker := by rw [AddMonoidHom.mem_ker, map_sub, hb, sub_self]
  rw [← hleft] at hker
  rcases hker with ⟨a, ha⟩
  have hkill : (Nat.card A) • (b1 - b2) = 0 := by
    rw [← ha, ← map_nsmul, natCard_nsmul_eq_zero a, map_zero]
  exact tmul_eq_zero_padicInt_of_nsmul l hA hkill z

/-- `mapPadicTensor l S.midMap` is bijective across finite `l`-coprime flanking terms. -/
theorem bijective_mapPadicTensor_of_coprime (l : ℕ) [Fact l.Prime] [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    Function.Bijective (mapPadicTensor l S.midMap) := by
  let uD : (ℤ_[l])ˣ := ((isUnit_natCast_padicInt_iff_coprime l (Nat.card D)).mpr hD).unit
  have huD : (uD : ℤ_[l]) = (Nat.card D : ℤ_[l]) :=
    IsUnit.unit_spec ((isUnit_natCast_padicInt_iff_coprime l (Nat.card D)).mpr hD)
  have hex : ∀ c : C, ∃ b : B, S.midMap b = (Nat.card D) • c := fun c => by
    have hker : (Nat.card D) • c ∈ S.rightMap.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, natCard_nsmul_eq_zero (S.rightMap c)]
    rw [← hS.2] at hker
    exact hker
  let g0 : C →+ (ℤ_[l] ⊗[ℤ] B) :=
    { toFun := fun c => (↑uD⁻¹ : ℤ_[l]) ⊗ₜ[ℤ] Classical.choose (hex c)
      map_zero' := by
        have h0 : S.midMap (Classical.choose (hex 0)) = S.midMap 0 := by
          rw [Classical.choose_spec (hex 0), smul_zero, map_zero]
        rw [padicTensor_eq_of_midMap_eq l S hS.1 hA h0 (↑uD⁻¹ : ℤ_[l]), TensorProduct.tmul_zero]
      map_add' := fun c1 c2 => by
        have hadd : S.midMap (Classical.choose (hex (c1 + c2))) =
            S.midMap (Classical.choose (hex c1) + Classical.choose (hex c2)) := by
          rw [Classical.choose_spec (hex (c1 + c2)), smul_add, map_add,
            Classical.choose_spec (hex c1), Classical.choose_spec (hex c2)]
        rw [padicTensor_eq_of_midMap_eq l S hS.1 hA hadd (↑uD⁻¹ : ℤ_[l]), TensorProduct.tmul_add] }
  let g : (ℤ_[l] ⊗[ℤ] C) →ₗ[ℤ_[l]] (ℤ_[l] ⊗[ℤ] B) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun z =>
          { toFun := fun c => z • g0 c
            map_add' := fun c1 c2 => by rw [map_add, smul_add]
            map_smul' := fun n c => by
              simp only [RingHom.id_apply, map_zsmul]
              exact smul_comm z n (g0 c) }
        map_add' := fun _ _ => LinearMap.ext fun _ => add_smul _ _ _
        map_smul' := fun _ _ => LinearMap.ext fun _ => mul_smul _ _ _ }
  have hleft_inv : g.comp (mapPadicTensor l S.midMap) = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun z b => ?_
    change z • ((↑uD⁻¹ : ℤ_[l]) ⊗ₜ[ℤ] Classical.choose (hex (S.midMap b))) = z ⊗ₜ[ℤ] b
    have hmid : S.midMap (Classical.choose (hex (S.midMap b))) = S.midMap ((Nat.card D) • b) := by
      rw [Classical.choose_spec (hex (S.midMap b)), map_nsmul]
    rw [padicTensor_eq_of_midMap_eq l S hS.1 hA hmid (↑uD⁻¹ : ℤ_[l]), ← natCast_zsmul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast,
      mul_comm (Nat.card D : ℤ_[l]), ← huD, Units.inv_mul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  have hright_inv : (mapPadicTensor l S.midMap).comp g = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun z c => ?_
    change mapPadicTensor l S.midMap (z • ((↑uD⁻¹ : ℤ_[l]) ⊗ₜ[ℤ] Classical.choose (hex c))) =
      z ⊗ₜ[ℤ] c
    rw [map_smul, mapPadicTensor_tmul, Classical.choose_spec (hex c), ← natCast_zsmul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast,
      mul_comm (Nat.card D : ℤ_[l]), ← huD, Units.inv_mul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  refine ⟨fun x y hxy => ?_, fun y => ⟨g y, LinearMap.congr_fun hright_inv y⟩⟩
  have hgx := congrArg g hxy
  simpa using LinearMap.congr_fun hleft_inv x |>.symm.trans
    (hgx.trans (LinearMap.congr_fun hleft_inv y))

/-- Canonical `ℤ_[l]`-linear equivalence `(ℤ_[l] ⊗[ℤ] B) ≃ₗ[ℤ_[l]] (ℤ_[l] ⊗[ℤ] C)` induced by
`S.midMap` across finite `l`-coprime flanking terms `A` and `D`. -/
noncomputable def padicTensorEquivOfCoprime (l : ℕ) [Fact l.Prime] [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    (ℤ_[l] ⊗[ℤ] B) ≃ₗ[ℤ_[l]] (ℤ_[l] ⊗[ℤ] C) :=
  LinearEquiv.ofBijective (mapPadicTensor l S.midMap)
    (bijective_mapPadicTensor_of_coprime l S hS hA hD)

/-- Underlying `LinearMap` of `padicTensorEquivOfCoprime` equals `mapPadicTensor l S.midMap`. -/
@[scoped simp]
theorem toLinearMap_padicTensorEquivOfCoprime (l : ℕ) [Fact l.Prime] [Finite A] [Finite D]
    (S : FourTermSeq A B C D) (hS : ExactAtBoth S) (hA : Nat.Coprime l (Nat.card A))
    (hD : Nat.Coprime l (Nat.card D)) :
    LinearEquiv.toLinearMap (padicTensorEquivOfCoprime l S hS hA hD) = mapPadicTensor l S.midMap :=
  rfl

end FourTermInvariance

/-! ### 4. Number-Field Residue Coprimality and Higher-`K` Soulé Étale Twist Identification -/

/-- Cardinality `Nat.card (𝓞_F ⧸ P)` of the residue ring at an ideal `P` of `𝓞_F`. -/
noncomputable def residueCard (F : Type*) [Field F]
    (P : Ideal (NumberField.RingOfIntegers F)) : ℕ :=
  Nat.card (NumberField.RingOfIntegers F ⧸ P)

section ResidueFieldArithmetic

variable (F : Type*) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime]

/-- In `𝓞_F` for a number field `F`, no rational prime `l` is a unit. -/
theorem not_isUnit_natCast_ringOfIntegers :
    ¬ IsUnit (l : NumberField.RingOfIntegers F) := by
  intro hu
  have hnorm : IsUnit (Algebra.norm ℤ (l : NumberField.RingOfIntegers F)) :=
    hu.map (Algebra.norm ℤ)
  have halg : (l : NumberField.RingOfIntegers F) =
      algebraMap ℤ (NumberField.RingOfIntegers F) (l : ℤ) := by simp
  rw [halg, Algebra.norm_algebraMap] at hnorm
  have hpos : 0 < Module.finrank ℤ (NumberField.RingOfIntegers F) := Module.finrank_pos
  have hl2 : (2 : ℤ) ≤ (l : ℤ) := by exact_mod_cast (Fact.out : l.Prime).two_le
  have hge : (2 : ℤ) ≤ (l : ℤ) ^ Module.finrank ℤ (NumberField.RingOfIntegers F) :=
    calc (2 : ℤ) ≤ (l : ℤ) ^ 1 := by simpa using hl2
      _ ≤ (l : ℤ) ^ Module.finrank ℤ (NumberField.RingOfIntegers F) :=
        pow_le_pow_right₀ (by omega) hpos
  rcases Int.isUnit_iff.mp hnorm with h1 | hm1
  · omega
  · omega

/-- Every rational prime `l` lies inside at least one maximal ideal `P` of `𝓞_F`. -/
theorem exists_maximal_ideal_above_prime :
    ∃ P : Ideal (NumberField.RingOfIntegers F),
      P.IsMaximal ∧ (l : NumberField.RingOfIntegers F) ∈ P := by
  have hne_top : Ideal.span {(l : NumberField.RingOfIntegers F)} ≠ ⊤ :=
    Ideal.span_singleton_ne_top (not_isUnit_natCast_ringOfIntegers F l)
  rcases Ideal.exists_le_maximal (Ideal.span {(l : NumberField.RingOfIntegers F)}) hne_top with
    ⟨P, hPmax, hle⟩
  exact ⟨P, hPmax, hle (Ideal.subset_span (Set.mem_singleton _))⟩

/-- For any ideal `P` of `𝓞_F` containing `(l : 𝓞_F)`, `𝓞_F ⧸ P` is finite. -/
theorem finite_quotient_above_prime (P : Ideal (NumberField.RingOfIntegers F))
    (hlP : (l : NumberField.RingOfIntegers F) ∈ P) :
    Finite (NumberField.RingOfIntegers F ⧸ P) := by
  have hl0 : (l : NumberField.RingOfIntegers F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  have hP0 : P ≠ ⊥ := fun h => hl0 (Ideal.mem_bot.mp (h ▸ hlP))
  have : NeZero P := ⟨hP0⟩
  infer_instance

/-- Every maximal ideal `P` of `𝓞_F` above `l` satisfies `residueCard F P = l ^ f` (`1 ≤ f`). -/
theorem residueCard_eq_prime_pow (P : Ideal (NumberField.RingOfIntegers F)) [P.IsMaximal]
    (hlP : (l : NumberField.RingOfIntegers F) ∈ P) :
    ∃ f : ℕ, 1 ≤ f ∧ residueCard F P = l ^ f := by
  have hfin : Finite (NumberField.RingOfIntegers F ⧸ P) := finite_quotient_above_prime F l P hlP
  let _ : Field (NumberField.RingOfIntegers F ⧸ P) := Ideal.Quotient.field P
  let _ : Fintype (NumberField.RingOfIntegers F ⧸ P) := @Fintype.ofFinite _ hfin
  have hchar : CharP (NumberField.RingOfIntegers F ⧸ P) l := by
    refine ⟨fun n => ⟨fun hn => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
    · have hnP : (n : NumberField.RingOfIntegers F) ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
        exact hn
      by_contra hndvd
      have hcop : Nat.Coprime l n := (Fact.out : l.Prime).coprime_iff_not_dvd.mpr hndvd
      have hbez : (Nat.gcd l n : ℤ) = (l : ℤ) * Nat.gcdA l n + (n : ℤ) * Nat.gcdB l n :=
        Nat.gcd_eq_gcd_ab l n
      rw [hcop.gcd_eq_one] at hbez
      have h1 : (1 : NumberField.RingOfIntegers F) ∈ P := by
        have hmem : ((l : ℤ) * Nat.gcdA l n + (n : ℤ) * Nat.gcdB l n :
            NumberField.RingOfIntegers F) ∈ P :=
          P.add_mem
            (by simpa using P.mul_mem_right (Nat.gcdA l n : NumberField.RingOfIntegers F) hlP)
            (by simpa using P.mul_mem_right (Nat.gcdB l n : NumberField.RingOfIntegers F) hnP)
        have hcast : ((l : ℤ) * Nat.gcdA l n + (n : ℤ) * Nat.gcdB l n :
            NumberField.RingOfIntegers F) = 1 := by exact_mod_cast hbez.symm
        rwa [hcast] at hmem
      exact Ideal.IsMaximal.ne_top ‹_› (P.eq_top_of_isUnit_mem h1 isUnit_one)
    · rw [hk, ← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_mul]
      exact P.mul_mem_right (k : NumberField.RingOfIntegers F) hlP
  obtain ⟨f, _, hf⟩ := FiniteField.card (NumberField.RingOfIntegers F ⧸ P) l
  refine ⟨f.val, f.pos, ?_⟩
  change Nat.card (NumberField.RingOfIntegers F ⧸ P) = l ^ f.val
  simpa [Nat.card_eq_fintype_card] using hf

/-- At any maximal ideal `P` above `l`, `2 ≤ residueCard F P`. -/
theorem two_le_residueCard_of_mem (P : Ideal (NumberField.RingOfIntegers F)) [P.IsMaximal]
    (hlP : (l : NumberField.RingOfIntegers F) ∈ P) :
    2 ≤ residueCard F P := by
  rcases residueCard_eq_prime_pow F l P hlP with ⟨f, hf, heq⟩
  rw [heq]
  calc 2 ≤ l ^ 1 := by simpa using (Fact.out : l.Prime).two_le
    _ ≤ l ^ f := Nat.pow_le_pow_right (Fact.out : l.Prime).pos hf

/-- At any maximal ideal `P` above an odd prime `l ≥ 3`, `3 ≤ residueCard F P`. -/
theorem three_le_residueCard_of_odd_mem (hl3 : 3 ≤ l) (P : Ideal (NumberField.RingOfIntegers F))
    [P.IsMaximal] (hlP : (l : NumberField.RingOfIntegers F) ∈ P) :
    3 ≤ residueCard F P := by
  rcases residueCard_eq_prime_pow F l P hlP with ⟨f, hf, heq⟩
  rw [heq]
  calc 3 ≤ l ^ 1 := by simpa using hl3
    _ ≤ l ^ f := Nat.pow_le_pow_right (by omega) hf

/-- For every maximal ideal `P` above `l` and `1 ≤ m`, `Nat.Coprime l (residueCard F P ^ m - 1)`. -/
theorem coprime_pow_residueCard_sub_one (P : Ideal (NumberField.RingOfIntegers F)) [P.IsMaximal]
    (hlP : (l : NumberField.RingOfIntegers F) ∈ P) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ residueCard F P ^ m ∧ Nat.Coprime l (residueCard F P ^ m - 1) := by
  rcases residueCard_eq_prime_pow F l P hlP with ⟨f, hf, heq⟩
  have hfm : 1 ≤ f * m := Nat.mul_pos hf hm
  have hpow2 : 2 ≤ residueCard F P ^ m := by
    rw [heq, ← pow_mul]
    calc 2 ≤ l ^ 1 := by simpa using (Fact.out : l.Prime).two_le
      _ ≤ l ^ (f * m) := Nat.pow_le_pow_right (Fact.out : l.Prime).pos hfm
  refine ⟨by omega, (Fact.out : l.Prime).coprime_iff_not_dvd.mpr fun hdvd_sub => ?_⟩
  have hdvd_pow : l ∣ residueCard F P ^ m := by
    rw [heq, ← pow_mul]
    exact dvd_pow_self l (by omega)
  have hdvd_one : l ∣ residueCard F P ^ m - (residueCard F P ^ m - 1) :=
    Nat.dvd_sub hdvd_pow hdvd_sub
  have hdiff : residueCard F P ^ m - (residueCard F P ^ m - 1) = 1 := by omega
  exact (Fact.out : l.Prime).not_dvd_one (hdiff ▸ hdvd_one)

end ResidueFieldArithmetic

/-- Over `ℚ`, `Ideal.span {(l : 𝓞_ℚ)}` is maximal with residue cardinality `l`. -/
theorem isMaximal_and_residueCard_rat_span_prime (l : ℕ) [Fact l.Prime] :
    (Ideal.span {(l : NumberField.RingOfIntegers ℚ)}).IsMaximal ∧
      residueCard ℚ (Ideal.span {(l : NumberField.RingOfIntegers ℚ)}) = l := by
  have hirr : Irreducible (l : ℤ) :=
    Prime.irreducible (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : l.Prime)))
  have : (Ideal.span {(l : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  have hmap : Ideal.map Rat.ringOfIntegersEquiv.symm.toRingHom (Ideal.span {(l : ℤ)}) =
      Ideal.span {(l : NumberField.RingOfIntegers ℚ)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have heq : Ideal.map Rat.ringOfIntegersEquiv.toRingHom
      (Ideal.span {(l : NumberField.RingOfIntegers ℚ)}) = Ideal.span {(l : ℤ)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let e1 := Ideal.quotientEquiv _ _ Rat.ringOfIntegersEquiv heq.symm
  refine ⟨hmap ▸ Ideal.map_isMaximal_of_equiv Rat.ringOfIntegersEquiv.symm, ?_⟩
  change Nat.card _ = l
  rw [Nat.card_congr (e1.trans (Int.quotientSpanNatEquivZMod l)).toEquiv, Nat.card_zmod]


end PaperLib.Algebra.KTheory.QuillenPlus.CoprimeLocalizationAlgebra
