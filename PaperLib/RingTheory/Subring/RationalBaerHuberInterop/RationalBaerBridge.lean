/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Localization.RationalExtension
public import TauCeti.RingTheory.Huber.LocalizationTopology.CompleteSeparated.RefinementCategory

import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.UniformSpace.Completion
import TauCeti.RingTheory.Huber.Basic
import TauCeti.RingTheory.Huber.Completion.Basic
import TauCeti.RingTheory.Huber.LocalizationTopology.Basic
import TauCeti.RingTheory.Huber.LocalizationTopology.Completion
import TauCeti.RingTheory.Huber.LocalizationTopology.CompleteSeparated.Basic
import TauCeti.RingTheory.Huber.Pair

/-!
# Huber Localization Subring, Rational Extension, and Baer Ring Bridge

This module bridges algebraic rational/essential ring extensions and commutative Baer rings
(`PaperLib.RingTheory.Localization.RationalExtension`) with the Huber localization subring
`locSubring`, its integral closure, and the separated completed rational localization
`completionLocObj` (`TauCeti.RingTheory.Huber.*`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `nonzerodivisorLocalization_isRationalExt` and
  `nonzerodivisorLocalization_submonoid_isRationalExt`: localization of a commutative ring at a
  non-zero-divisor (or any submonoid of non-zero-divisors) is a rational extension.
* `isRationalExt_implies_isEssentialExt`: every rational extension is an essential extension.
* `isRationalExt_left_of_tower` and `isRationalExt_right_of_tower`: stability of rational
  extensions in intermediate towers `A → B → C` with `B → C` injective, applied to Huber
  pair-of-definition towers `A₀ → A₀[T/s] → Aₛ`.
* `baerCommRing_idempotentAnnihilator_transfer` and `baerCommRingIdempotentEquiv`: localization
  at a non-zero-divisor preserves the commutative Baer property, transfers annihilator idempotents
  explicitly from numerator sets, induces a bijection on idempotents, and passes to the integral
  closure of `locSubring`.
* `locSubring_integrallyBounded_closure`: under `locUniformSpace`, the integral closure of
  `locSubring` in `S` and its topological closure in `UniformSpace.Completion S` are rings of
  integral elements, with the completed closure containing the completed ring of definition and
  lying inside the power-bounded subring.
* `denseRational_range_in_completionLoc`, `denseRational_range_in_completionLocObj`, and
  `denseRational_baer_idempotent_lift`: density of the rational localization in the completed
  localization object `p.completionLocObj`, Hausdorff uniqueness of continuous extensions, and
  unique lifting of idempotents over Baer bases.
* Concrete non-vacuity witnesses on `ℤ × ℤ` at `(2, 3)` and discrete `ℤ` at `2`.
-/

open CategoryTheory Filter Topology
open TauCeti.Huber

namespace PaperLib.Condensed.HuberLocCompletionInterop

public section

/-! ### Section 1: Non-zero-divisor localizations, rational extensions, and towers -/

section RationalLocalization

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Localization of a commutative ring `A` at any submonoid `M ≤ nonZeroDivisors A` is a rational
ring extension `A ↪ S`. -/
theorem nonzerodivisorLocalization_submonoid_isRationalExt
    (M : Submonoid A) (hM : M ≤ nonZeroDivisors A) [IsLocalization M S] :
    PaperLib.Algebra.IsRationalExt A S where
  injective := IsLocalization.injective S hM
  exists_mul_mem b₁ b₂ hb₂ := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M b₁
    refine ⟨(m : A), ⟨r, ?_⟩, ?_⟩
    · rw [mul_comm]
      exact hrm
    · intro hzero
      have hu : IsUnit (algebraMap A S (m : A)) := IsLocalization.map_units S m
      exact hb₂ (hu.mul_right_eq_zero.mp hzero)

/-- Localization of a commutative ring `A` away from a non-zero-divisor `s` is a rational ring
extension `A ↪ S`. -/
theorem nonzerodivisorLocalization_isRationalExt
    {s : A} (hs : s ∈ nonZeroDivisors A) [IsLocalization.Away s S] :
    PaperLib.Algebra.IsRationalExt A S :=
  nonzerodivisorLocalization_submonoid_isRationalExt (Submonoid.powers s)
    (Submonoid.powers_le.mpr hs)

/-- Every rational ring extension is an essential ring extension. -/
theorem isRationalExt_implies_isEssentialExt
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (h : PaperLib.Algebra.IsRationalExt R T) : PaperLib.Algebra.IsEssentialExt R T :=
  h.isEssentialExt

/-- Localization of a commutative ring `A` at any submonoid `M ≤ nonZeroDivisors A` is an essential
ring extension. -/
theorem nonzerodivisorLocalization_submonoid_isEssentialExt
    (M : Submonoid A) (hM : M ≤ nonZeroDivisors A) [IsLocalization M S] :
    PaperLib.Algebra.IsEssentialExt A S :=
  isRationalExt_implies_isEssentialExt
    (nonzerodivisorLocalization_submonoid_isRationalExt M hM)

/-- Localization of a commutative ring `A` away from a non-zero-divisor `s` is an essential ring
extension. -/
theorem nonzerodivisorLocalization_isEssentialExt
    {s : A} (hs : s ∈ nonZeroDivisors A) [IsLocalization.Away s S] :
    PaperLib.Algebra.IsEssentialExt A S :=
  isRationalExt_implies_isEssentialExt (nonzerodivisorLocalization_isRationalExt hs)

end RationalLocalization

section TowerStability

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- In a tower `A → B → C` with `algebraMap B C` injective, if `A → C` is rational then `A → B`
is rational. -/
theorem isRationalExt_left_of_tower
    (hBC_inj : Function.Injective (algebraMap B C))
    (hAC : PaperLib.Algebra.IsRationalExt A C) : PaperLib.Algebra.IsRationalExt A B where
  injective a₁ a₂ ha := by
    apply hAC.injective
    rw [IsScalarTower.algebraMap_apply A B C, IsScalarTower.algebraMap_apply A B C, ha]
  exists_mul_mem b₁ b₂ hb₂ := by
    have hb₂C : algebraMap B C b₂ ≠ 0 := by
      intro h0
      exact hb₂ (hBC_inj (by rw [h0, map_zero]))
    obtain ⟨a, ⟨a', ha'⟩, hne⟩ :=
      hAC.exists_mul_mem (algebraMap B C b₁) (algebraMap B C b₂) hb₂C
    refine ⟨a, ⟨a', ?_⟩, ?_⟩
    · apply hBC_inj
      rw [map_mul, ← IsScalarTower.algebraMap_apply A B C,
        ← IsScalarTower.algebraMap_apply A B C]
      exact ha'
    · intro h0
      apply hne
      have h0' := congrArg (algebraMap B C) h0
      rwa [map_mul, map_zero, ← IsScalarTower.algebraMap_apply A B C] at h0'

/-- In a tower `A → B → C` with `algebraMap B C` injective, if `A → C` is rational then `B → C`
is rational. -/
theorem isRationalExt_right_of_tower
    (hBC_inj : Function.Injective (algebraMap B C))
    (hAC : PaperLib.Algebra.IsRationalExt A C) : PaperLib.Algebra.IsRationalExt B C where
  injective := hBC_inj
  exists_mul_mem c₁ c₂ hc₂ := by
    obtain ⟨a, ⟨a', ha'⟩, hne⟩ := hAC.exists_mul_mem c₁ c₂ hc₂
    refine ⟨algebraMap A B a, ⟨algebraMap A B a', ?_⟩, ?_⟩
    · rwa [← IsScalarTower.algebraMap_apply A B C, ← IsScalarTower.algebraMap_apply A B C]
    · rwa [← IsScalarTower.algebraMap_apply A B C]

/-- In a tower `A → B → C` with `algebraMap B C` injective, if `A → C` is rational then `A → B`
is essential. -/
theorem isRationalExt_isEssentialExt_left_of_tower
    (hBC_inj : Function.Injective (algebraMap B C))
    (hAC : PaperLib.Algebra.IsRationalExt A C) : PaperLib.Algebra.IsEssentialExt A B :=
  isRationalExt_implies_isEssentialExt (isRationalExt_left_of_tower hBC_inj hAC)

/-- In a tower `A → B → C` with `algebraMap B C` injective, if `A → C` is essential then `B → C`
is essential. -/
theorem isRationalExt_isEssentialExt_right_of_tower
    (hBC_inj : Function.Injective (algebraMap B C))
    (hAC : PaperLib.Algebra.IsEssentialExt A C) : PaperLib.Algebra.IsEssentialExt B C where
  injective := hBC_inj
  exists_mul_mem c hc := by
    obtain ⟨d, a, ha0, hdc⟩ := hAC.exists_mul_mem c hc
    refine ⟨d, algebraMap A B a, ?_, ?_⟩
    · intro h0
      apply ha0
      apply hAC.injective
      rw [IsScalarTower.algebraMap_apply A B C, h0, map_zero, map_zero]
    · rwa [← IsScalarTower.algebraMap_apply A B C]

end TowerStability

section HuberTowerBridge

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- If `s ∈ P.ringOfDefinition` is topologically nilpotent and a non-zero-divisor in a topological
ring `A`, then any localization `S` of `A` away from `s` is a rational extension of the ring of
definition `P.ringOfDefinition`. -/
theorem locSubring_ringOfDefinition_isRationalExt_localization
    [IsTopologicalRing A] (P : PairOfDefinition A) {s : A}
    (hs_mem : s ∈ P.ringOfDefinition) (hs_nilp : IsTopologicallyNilpotent s)
    (hs_nzd : s ∈ nonZeroDivisors A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] :
    PaperLib.Algebra.IsRationalExt P.ringOfDefinition S where
  injective a₁ a₂ ha := by
    have hinj := IsLocalization.injective S (Submonoid.powers_le.mpr hs_nzd)
    exact Subtype.ext (hinj ha)
  exists_mul_mem b₁ b₂ hb₂ := by
    obtain ⟨⟨x, ⟨_, k, rfl⟩⟩, hxk⟩ := IsLocalization.surj (Submonoid.powers s) b₁
    have hmul : b₁ * algebraMap A S (s ^ k) = algebraMap A S x := hxk
    have htend : Tendsto (fun n : ℕ ↦ s ^ n * x) atTop (𝓝 (0 : A)) := by
      simpa using hs_nilp.mul tendsto_const_nhds
    have hnhds : (P.ringOfDefinition : Set A) ∈ 𝓝 (0 : A) :=
      P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem
    obtain ⟨m, hm⟩ := (htend.eventually hnhds).exists
    refine ⟨⟨s ^ (m + k), pow_mem hs_mem (m + k)⟩, ⟨⟨s ^ m * x, hm⟩, ?_⟩, ?_⟩
    · change algebraMap A S (s ^ (m + k)) * b₁ = algebraMap A S (s ^ m * x)
      rw [pow_add, map_mul, map_mul, mul_assoc, mul_comm (algebraMap A S (s ^ k)) b₁, hmul]
    · intro h0
      change algebraMap A S (s ^ (m + k)) * b₂ = 0 at h0
      have hu : IsUnit (algebraMap A S (s ^ (m + k))) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit s).pow (m + k)
      exact hb₂ (hu.mul_right_eq_zero.mp h0)

/-- Essential-extension corollary of `locSubring_ringOfDefinition_isRationalExt_localization`. -/
theorem locSubring_ringOfDefinition_isEssentialExt_localization
    [IsTopologicalRing A] (P : PairOfDefinition A) {s : A}
    (hs_mem : s ∈ P.ringOfDefinition) (hs_nilp : IsTopologicallyNilpotent s)
    (hs_nzd : s ∈ nonZeroDivisors A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] :
    PaperLib.Algebra.IsEssentialExt P.ringOfDefinition S :=
  isRationalExt_implies_isEssentialExt
    (locSubring_ringOfDefinition_isRationalExt_localization P hs_mem hs_nilp hs_nzd S)

/-- Under the topologically nilpotent non-zero-divisor hypotheses on `s ∈ P.ringOfDefinition`, the
extension `P.ringOfDefinition → P.locSubring T s S` is rational. -/
theorem locSubring_ringOfDefinition_isRationalExt_locSubring
    [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) {s : A}
    (hs_mem : s ∈ P.ringOfDefinition) (hs_nilp : IsTopologicallyNilpotent s)
    (hs_nzd : s ∈ nonZeroDivisors A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] :
    let _ := (P.toLocSubring T s S).toAlgebra
    PaperLib.Algebra.IsRationalExt P.ringOfDefinition (P.locSubring T s S) := by
  let _ := (P.toLocSubring T s S).toAlgebra
  have htower : IsScalarTower P.ringOfDefinition (P.locSubring T s S) S :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (P.toLocSubring_apply T s S a).symm
  exact isRationalExt_left_of_tower (B := P.locSubring T s S) (C := S)
    Subtype.val_injective
    (locSubring_ringOfDefinition_isRationalExt_localization P hs_mem hs_nilp hs_nzd S)

/-- Essential-extension corollary of `locSubring_ringOfDefinition_isRationalExt_locSubring`. -/
theorem locSubring_ringOfDefinition_isEssentialExt_locSubring
    [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) {s : A}
    (hs_mem : s ∈ P.ringOfDefinition) (hs_nilp : IsTopologicallyNilpotent s)
    (hs_nzd : s ∈ nonZeroDivisors A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] :
    let _ := (P.toLocSubring T s S).toAlgebra
    PaperLib.Algebra.IsEssentialExt P.ringOfDefinition (P.locSubring T s S) := by
  let _ := (P.toLocSubring T s S).toAlgebra
  exact isRationalExt_implies_isEssentialExt
    (locSubring_ringOfDefinition_isRationalExt_locSubring P T hs_mem hs_nilp hs_nzd S)

/-- Under the topologically nilpotent non-zero-divisor hypotheses on `s ∈ P.ringOfDefinition`, the
extension `P.locSubring T s S ↪ S` is rational. -/
theorem locSubring_isRationalExt_localization_of_isTopologicallyNilpotent
    [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) {s : A}
    (hs_mem : s ∈ P.ringOfDefinition) (hs_nilp : IsTopologicallyNilpotent s)
    (hs_nzd : s ∈ nonZeroDivisors A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] :
    PaperLib.Algebra.IsRationalExt (P.locSubring T s S) S := by
  let _ := (P.toLocSubring T s S).toAlgebra
  have htower : IsScalarTower P.ringOfDefinition (P.locSubring T s S) S :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (P.toLocSubring_apply T s S a).symm
  exact isRationalExt_right_of_tower (A := P.ringOfDefinition) (B := P.locSubring T s S) (C := S)
    Subtype.val_injective
    (locSubring_ringOfDefinition_isRationalExt_localization P hs_mem hs_nilp hs_nzd S)

/-- Essential-extension corollary of
`locSubring_isRationalExt_localization_of_isTopologicallyNilpotent`. -/
theorem locSubring_isEssentialExt_localization_of_isTopologicallyNilpotent
    [IsTopologicalRing A] (P : PairOfDefinition A) (T : Set A) {s : A}
    (hs_mem : s ∈ P.ringOfDefinition) (hs_nilp : IsTopologicallyNilpotent s)
    (hs_nzd : s ∈ nonZeroDivisors A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] :
    PaperLib.Algebra.IsEssentialExt (P.locSubring T s S) S :=
  isRationalExt_implies_isEssentialExt
    (locSubring_isRationalExt_localization_of_isTopologicallyNilpotent P T hs_mem hs_nilp hs_nzd S)

/-- When `P.ringOfDefinition = ⊤`, the localization map `algebraMap A S` corestricts to a ring
homomorphism `A →+* P.locSubring T s S`. -/
noncomputable def locSubringAlgebraMap
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hA₀ : P.ringOfDefinition = ⊤) :
    A →+* P.locSubring T s S :=
  (algebraMap A S).codRestrict (P.locSubring T s S) fun a ↦
    P.algebraMap_mem_locSubring T s S (by rw [hA₀]; trivial)

/-- Evaluation formula for `locSubringAlgebraMap`. -/
@[simp]
theorem locSubringAlgebraMap_apply
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hA₀ : P.ringOfDefinition = ⊤) (a : A) :
    ((locSubringAlgebraMap P T s S hA₀ a : P.locSubring T s S) : S) =
      algebraMap A S a := by
  rfl

/-- Adic-ring case (`P.ringOfDefinition = ⊤`, no topological nilpotence required): for any
non-zero-divisor `s`, the extension `A → P.locSubring T s S` is rational. -/
theorem locSubring_isRationalExt_of_ringOfDefinition_eq_top
    (P : PairOfDefinition A) (T : Set A) {s : A} (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hA₀ : P.ringOfDefinition = ⊤) (hs : s ∈ nonZeroDivisors A) :
    let _ := (locSubringAlgebraMap P T s S hA₀).toAlgebra
    PaperLib.Algebra.IsRationalExt A (P.locSubring T s S) := by
  let _ := (locSubringAlgebraMap P T s S hA₀).toAlgebra
  have htower : IsScalarTower A (P.locSubring T s S) S :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (locSubringAlgebraMap_apply P T s S hA₀ a).symm
  exact isRationalExt_left_of_tower (A := A) (B := P.locSubring T s S) (C := S)
    Subtype.val_injective (nonzerodivisorLocalization_isRationalExt hs)

/-- Adic-ring case (`P.ringOfDefinition = ⊤`, no topological nilpotence required): for any
non-zero-divisor `s`, the extension `P.locSubring T s S ↪ S` is rational. -/
theorem locSubring_isRationalExt_localization_of_ringOfDefinition_eq_top
    (P : PairOfDefinition A) (T : Set A) {s : A} (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hA₀ : P.ringOfDefinition = ⊤) (hs : s ∈ nonZeroDivisors A) :
    PaperLib.Algebra.IsRationalExt (P.locSubring T s S) S := by
  let _ := (locSubringAlgebraMap P T s S hA₀).toAlgebra
  have htower : IsScalarTower A (P.locSubring T s S) S :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (locSubringAlgebraMap_apply P T s S hA₀ a).symm
  exact isRationalExt_right_of_tower (A := A) (B := P.locSubring T s S) (C := S)
    Subtype.val_injective (nonzerodivisorLocalization_isRationalExt hs)

/-- Essential-extension corollary in the adic-ring case for `A → P.locSubring T s S`. -/
theorem locSubring_isEssentialExt_of_ringOfDefinition_eq_top
    (P : PairOfDefinition A) (T : Set A) {s : A} (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hA₀ : P.ringOfDefinition = ⊤) (hs : s ∈ nonZeroDivisors A) :
    let _ := (locSubringAlgebraMap P T s S hA₀).toAlgebra
    PaperLib.Algebra.IsEssentialExt A (P.locSubring T s S) := by
  let _ := (locSubringAlgebraMap P T s S hA₀).toAlgebra
  exact isRationalExt_implies_isEssentialExt
    (locSubring_isRationalExt_of_ringOfDefinition_eq_top P T S hA₀ hs)

/-- Essential-extension corollary in the adic-ring case for `P.locSubring T s S ↪ S`. -/
theorem locSubring_isEssentialExt_localization_of_ringOfDefinition_eq_top
    (P : PairOfDefinition A) (T : Set A) {s : A} (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hA₀ : P.ringOfDefinition = ⊤) (hs : s ∈ nonZeroDivisors A) :
    PaperLib.Algebra.IsEssentialExt (P.locSubring T s S) S :=
  isRationalExt_implies_isEssentialExt
    (locSubring_isRationalExt_localization_of_ringOfDefinition_eq_top P T S hA₀ hs)

end HuberTowerBridge

/-! ### Section 2: Commutative Baer ring transfer and idempotent annihilator stability -/

section BaerTransfer

/-- Uniqueness of an idempotent generating the annihilator of a subset in any commutative ring. -/
private theorem idempotent_annihilator_unique {R : Type*} [CommRing R] {X : Set R}
    {e₁ e₂ : R} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (h₁ : ∀ y : R, (∀ x ∈ X, y * x = 0) ↔ y * e₁ = y)
    (h₂ : ∀ y : R, (∀ x ∈ X, y * x = 0) ↔ y * e₂ = y) : e₁ = e₂ := by
  have h12 : e₁ * e₂ = e₁ := (h₂ e₁).mp ((h₁ e₁).mpr he₁.eq)
  have h21 : e₂ * e₁ = e₂ := (h₁ e₂).mp ((h₂ e₂).mpr he₂.eq)
  rw [← h12, mul_comm, h21]

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Explicit annihilator-idempotent transfer along localization at a submonoid
`M ≤ nonZeroDivisors A`: if `f ∈ A` is the annihilator idempotent of the numerator set of `X ⊆ S`,
then `algebraMap A S f` is the unique annihilator idempotent of `X` in `S`. -/
theorem baerCommRing_submonoidLocalization_annihilator_transfer
    (M : Submonoid A) (hM : M ≤ nonZeroDivisors A) [IsLocalization M S]
    (X : Set S) {f : A} (hf : IsIdempotentElem f)
    (hchar : ∀ r : A,
      (∀ a ∈ {a : A | ∃ x ∈ X, ∃ m : M, x * algebraMap A S (m : A) = algebraMap A S a},
        r * a = 0) ↔ r * f = r) :
    (IsIdempotentElem (algebraMap A S f) ∧
      ∀ y : S, (∀ x ∈ X, y * x = 0) ↔ y * algebraMap A S f = y) ∧
      ∀ e : S, IsIdempotentElem e →
        (∀ y : S, (∀ x ∈ X, y * x = 0) ↔ y * e = y) → e = algebraMap A S f := by
  have hinj := IsLocalization.injective S hM
  have hfS : IsIdempotentElem (algebraMap A S f) := hf.map (algebraMap A S)
  have hcharS : ∀ y : S, (∀ x ∈ X, y * x = 0) ↔ y * algebraMap A S f = y := by
    intro y
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M y
    have hum : IsUnit (algebraMap A S (m : A)) := IsLocalization.map_units S m
    constructor
    · intro hyx
      have hrf : r * f = r := (hchar r).mp (by
        rintro a ⟨x, hx, n, hxn⟩
        apply hinj
        rw [map_mul, map_zero, ← hrm, ← hxn]
        calc (y * algebraMap A S (m : A)) * (x * algebraMap A S (n : A))
            = (y * x) * (algebraMap A S (m : A) * algebraMap A S (n : A)) := by ring
          _ = 0 := by rw [hyx x hx, zero_mul])
      apply hum.mul_right_cancel
      calc (y * algebraMap A S f) * algebraMap A S (m : A)
          = (y * algebraMap A S (m : A)) * algebraMap A S f := by ring
        _ = algebraMap A S (r * f) := by rw [hrm, map_mul]
        _ = algebraMap A S r := by rw [hrf]
        _ = y * algebraMap A S (m : A) := hrm.symm
    · intro hyf x hx
      obtain ⟨⟨a, n⟩, han⟩ := IsLocalization.surj M x
      have hun : IsUnit (algebraMap A S (n : A)) := IsLocalization.map_units S n
      have hrf : r * f = r := by
        apply hinj
        rw [map_mul, ← hrm]
        calc (y * algebraMap A S (m : A)) * algebraMap A S f
            = (y * algebraMap A S f) * algebraMap A S (m : A) := by ring
          _ = y * algebraMap A S (m : A) := by rw [hyf]
      have hra : r * a = 0 := (hchar r).mpr hrf a ⟨x, hx, n, han⟩
      have hprod : (y * x) * (algebraMap A S (m : A) * algebraMap A S (n : A)) = 0 := by
        calc (y * x) * (algebraMap A S (m : A) * algebraMap A S (n : A))
            = (y * algebraMap A S (m : A)) * (x * algebraMap A S (n : A)) := by ring
          _ = algebraMap A S (r * a) := by rw [hrm, han, map_mul]
          _ = 0 := by rw [hra, map_zero]
      exact (hum.mul hun).mul_left_eq_zero.mp hprod
  refine ⟨⟨hfS, hcharS⟩, fun e he hcharE ↦ idempotent_annihilator_unique he hfS hcharE hcharS⟩

/-- Localization of a commutative Baer ring at any submonoid `M ≤ nonZeroDivisors A` is a
commutative Baer ring. -/
theorem baerCommRing_submonoidLocalization
    (M : Submonoid A) (hM : M ≤ nonZeroDivisors A) [PaperLib.CommRing.IsBaer A]
    [IsLocalization M S] :
    PaperLib.CommRing.IsBaer S := by
  rw [PaperLib.CommRing.isBaer_iff]
  intro X
  let N : Set A := {a : A | ∃ x ∈ X, ∃ m : M, x * algebraMap A S (m : A) = algebraMap A S a}
  obtain ⟨f, hf, hchar⟩ :=
    PaperLib.CommRing.isBaer_iff.mp (inferInstance : PaperLib.CommRing.IsBaer A) N
  have htr := baerCommRing_submonoidLocalization_annihilator_transfer M hM X hf hchar
  exact ⟨algebraMap A S f, htr.1.1, htr.1.2⟩

/-- Localization of a commutative Baer ring `A` away from a non-zero-divisor `s` is a commutative
Baer ring. -/
theorem baerCommRing_isBaer_away
    {s : A} (hs : s ∈ nonZeroDivisors A) [PaperLib.CommRing.IsBaer A] [IsLocalization.Away s S] :
    PaperLib.CommRing.IsBaer S :=
  baerCommRing_submonoidLocalization (Submonoid.powers s) (Submonoid.powers_le.mpr hs)

/-- Commutative Baer transfer and explicit annihilator-idempotent stability under localization away
from a non-zero-divisor `s ∈ nonZeroDivisors A`: `S` is a Baer ring, and for every `X : Set S`,
the annihilator idempotent `e ∈ S` of `X` equals `algebraMap A S f` where `f ∈ A` is the
annihilator idempotent of
`{a : A | ∃ x ∈ X, ∃ k : ℕ, x * algebraMap A S (s ^ k) = algebraMap A S a}`. -/
theorem baerCommRing_idempotentAnnihilator_transfer
    {s : A} (hs : s ∈ nonZeroDivisors A) [PaperLib.CommRing.IsBaer A] [IsLocalization.Away s S] :
    PaperLib.CommRing.IsBaer S ∧
      ∀ (X : Set S) (f : A), IsIdempotentElem f →
        (∀ r : A,
          (∀ a ∈ {a : A | ∃ x ∈ X, ∃ k : ℕ, x * algebraMap A S (s ^ k) = algebraMap A S a},
            r * a = 0) ↔ r * f = r) →
        (IsIdempotentElem (algebraMap A S f) ∧
          ∀ y : S, (∀ x ∈ X, y * x = 0) ↔ y * algebraMap A S f = y) ∧
        ∀ e : S, IsIdempotentElem e →
          (∀ y : S, (∀ x ∈ X, y * x = 0) ↔ y * e = y) → e = algebraMap A S f := by
  refine ⟨baerCommRing_isBaer_away hs, fun X f hf hchar ↦ ?_⟩
  have hchar' : ∀ r : A,
      (∀ a ∈ {a : A | ∃ x ∈ X, ∃ m : Submonoid.powers s,
          x * algebraMap A S (m : A) = algebraMap A S a}, r * a = 0) ↔ r * f = r := by
    intro r
    rw [← hchar r]
    constructor
    · rintro h a ⟨x, hx, k, hxk⟩
      exact h a ⟨x, hx, ⟨s ^ k, k, rfl⟩, hxk⟩
    · rintro h a ⟨x, hx, ⟨m, k, rfl⟩, hxm⟩
      exact h a ⟨x, hx, k, hxm⟩
  exact baerCommRing_submonoidLocalization_annihilator_transfer
    (Submonoid.powers s) (Submonoid.powers_le.mpr hs) X hf hchar'

/-- Bijective idempotent correspondence between a commutative Baer ring `A` and its localization `S`
away from a non-zero-divisor `s`. -/
noncomputable def baerCommRingIdempotentEquiv
    {s : A} (hs : s ∈ nonZeroDivisors A) [PaperLib.CommRing.IsBaer A] [IsLocalization.Away s S] :
    {f : A // IsIdempotentElem f} ≃ {e : S // IsIdempotentElem e} :=
  Equiv.ofBijective
    (fun f ↦ ⟨algebraMap A S f.1, f.2.map (algebraMap A S)⟩)
    ⟨fun f₁ f₂ h ↦ Subtype.ext <|
        IsLocalization.injective S (Submonoid.powers_le.mpr hs) (congrArg Subtype.val h),
     fun e ↦ by
        obtain ⟨f, hf, hfe⟩ :=
          PaperLib.CommRing.IsBaer.exists_algebraMap_eq_of_isIdempotentElem_of_isEssentialExt
            (nonzerodivisorLocalization_isEssentialExt hs) e.2
        exact ⟨⟨f, hf⟩, Subtype.ext hfe⟩⟩

/-- Forward evaluation formula for `baerCommRingIdempotentEquiv`. -/
@[simp]
theorem baerCommRingIdempotentEquiv_apply
    {s : A} (hs : s ∈ nonZeroDivisors A) [PaperLib.CommRing.IsBaer A] [IsLocalization.Away s S]
    (f : {f : A // IsIdempotentElem f}) :
    (baerCommRingIdempotentEquiv (S := S) hs f : S) = algebraMap A S f.1 := by
  rfl

/-- Inverse evaluation formula for `baerCommRingIdempotentEquiv`. -/
@[simp]
theorem baerCommRingIdempotentEquiv_symm_apply
    {s : A} (hs : s ∈ nonZeroDivisors A) [PaperLib.CommRing.IsBaer A] [IsLocalization.Away s S]
    (e : {e : S // IsIdempotentElem e}) :
    algebraMap A S ((baerCommRingIdempotentEquiv (S := S) hs).symm e).1 = e.1 := by
  have h := (baerCommRingIdempotentEquiv (S := S) hs).apply_symm_apply e
  exact congrArg Subtype.val h

/-- Converse Baer criterion: if a localization `S` of `A` away from a non-zero-divisor `s` is Baer
and every idempotent of `S` lies in the image of `A`, then `A` is Baer. -/
theorem baerCommRing_of_localization_idempotents
    {s : A} (hs : s ∈ nonZeroDivisors A) [IsLocalization.Away s S] [PaperLib.CommRing.IsBaer S]
    (hidem : ∀ e : S, IsIdempotentElem e → ∃ a : A, algebraMap A S a = e) :
    PaperLib.CommRing.IsBaer A :=
  PaperLib.CommRing.isBaer_of_idempotents_subset
    (IsLocalization.injective S (Submonoid.powers_le.mpr hs)) hidem

/-- If `A` is a commutative Baer ring and `s ∈ nonZeroDivisors A`, then the integral closure of
`P.locSubring T s S` in `S` is a commutative Baer ring. -/
theorem baerCommRing_locSubring_integralClosure
    [TopologicalSpace A] (P : PairOfDefinition A) (T : Set A)
    {s : A} (hs : s ∈ nonZeroDivisors A) [PaperLib.CommRing.IsBaer A] [IsLocalization.Away s S] :
    PaperLib.CommRing.IsBaer (integralClosure (P.locSubring T s S) S).toSubring := by
  have _ : PaperLib.CommRing.IsBaer S := baerCommRing_isBaer_away hs
  refine PaperLib.CommRing.isBaer_of_idempotents_subset Subtype.val_injective fun e he ↦ ?_
  by_cases hnt : Nontrivial (P.locSubring T s S)
  · have hint : IsIntegral (P.locSubring T s S) e := by
      refine ⟨Polynomial.X ^ 2 + (-Polynomial.X), Polynomial.monic_X_pow_add (by
        rw [Polynomial.degree_neg, Polynomial.degree_X]
        exact WithBot.coe_lt_coe.mpr (by decide)), ?_⟩
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X,
        sq]
      exact add_neg_eq_zero.mpr he.eq
    exact ⟨⟨e, hint⟩, rfl⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h10 : (1 : S) = 0 :=
      congrArg Subtype.val (Subsingleton.elim (1 : P.locSubring T s S) 0)
    have he0 : e = 0 := by
      calc e = e * 1 := (mul_one e).symm
        _ = 0 := by rw [h10, mul_zero]
    exact ⟨⟨e, by rw [he0]; exact isIntegral_zero⟩, rfl⟩

end BaerTransfer

/-! ### Section 3: Integrally bounded closure of `locSubring` and its completion -/

section IntegrallyBoundedClosure

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- Under `locUniformSpace P T s S hden`, the integral closure `R⁺` of `P.locSubring T s S` in `S`
is a ring of integral elements (`IsRingOfIntegralElements R⁺`), and its topological closure in
`UniformSpace.Completion S` is a ring of integral elements that contains the completed ring of
definition `(P.localizationUniform T s S hden).completionRingOfDefinition` and lies in
`powerBoundedSubring (UniformSpace.Completion S)`. -/
theorem locSubring_integrallyBounded_closure [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    let _ := P.isHuberRing_locUniformSpace T s S hden
    let Rplus : Subring S := (integralClosure (P.locSubring T s S) S).toSubring
    let RplusHat : Subring (UniformSpace.Completion S) :=
      (Rplus.map (UniformSpace.Completion.coeRingHom :
        S →+* UniformSpace.Completion S)).topologicalClosure
    IsRingOfIntegralElements Rplus ∧
      IsRingOfIntegralElements RplusHat ∧
      (P.localizationUniform T s S hden).completionRingOfDefinition ≤ RplusHat ∧
      RplusHat ≤ powerBoundedSubring (UniformSpace.Completion S) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isHuberRing_locUniformSpace T s S hden
  let Rplus : Subring S := (integralClosure (P.locSubring T s S) S).toSubring
  have hopen : IsOpen (P.locSubring T s S : Set S) := by
    have h := P.isOpen_locSubring T s S hden
    rwa [← P.locUniformSpace_toTopologicalSpace T s S hden] at h
  have hpb : P.locSubring T s S ≤ powerBoundedSubring S := fun x hx ↦ by
    have h := P.isPowerBounded_of_mem_locSubring T s S hden hx
    rw [← P.locUniformSpace_toTopologicalSpace T s S hden] at h
    exact mem_powerBoundedSubring.mpr h
  have hRplus : IsRingOfIntegralElements Rplus :=
    Pair.isRingOfIntegralElements_integralClosure hopen hpb
  have hRplusHat : IsRingOfIntegralElements
      (Rplus.map (UniformSpace.Completion.coeRingHom : S →+*
        UniformSpace.Completion S)).topologicalClosure :=
    hRplus.completion
  have hsub : P.locSubring T s S ≤ Rplus := fun x hx ↦
    isIntegral_algebraMap (x := (⟨x, hx⟩ : P.locSubring T s S))
  have hdef_le : (P.localizationUniform T s S hden).completionRingOfDefinition ≤
      (Rplus.map (UniformSpace.Completion.coeRingHom : S →+*
        UniformSpace.Completion S)).topologicalClosure := by
    intro y hy
    rw [PairOfDefinition.mem_completionRingOfDefinition_iff,
      P.localizationUniform_ringOfDefinition T s S hden] at hy
    refine closure_mono ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hsub hx, rfl⟩
  exact ⟨hRplus, hRplusHat, hdef_le, hRplusHat.le_powerBoundedSubring⟩

/-- Monotonicity of the integral closure of `locSubring` in the numerator set `T`. -/
theorem locSubring_integralClosure_mono (P : PairOfDefinition A) {T U : Set A} (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hTU : T ⊆ U) :
    (integralClosure (P.locSubring T s S) S).toSubring ≤
      (integralClosure (P.locSubring U s S) S).toSubring := by
  intro x hx
  have hle : P.locSubring T s S ≤ P.locSubring U s S := P.locSubring_mono s S hTU
  let _ : Algebra (P.locSubring T s S) (P.locSubring U s S) := (Subring.inclusion hle).toAlgebra
  have _ : IsScalarTower (P.locSubring T s S) (P.locSubring U s S) S :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact IsIntegral.tower_top (R := P.locSubring T s S) hx

/-- Rescaling invariance of the integral closure of `locSubring` under common left multiplication
of numerators and denominator. -/
theorem locSubring_integralClosure_eq_of_eq_image_mul_left
    (P : PairOfDefinition A) (T T' : Set A) (u s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] [IsLocalization.Away (u * s) S]
    (hT' : T' = (u * ·) '' T) :
    (integralClosure (P.locSubring T' (u * s) S) S).toSubring =
      (integralClosure (P.locSubring T s S) S).toSubring := by
  rw [P.locSubring_eq_of_eq_image_mul_left T T' u s S hT']

/-- Every element of `S` that is integral over `P.locSubring T s S` is power-bounded under
`locUniformSpace P T s S hden`. -/
theorem locSubring_isPowerBounded_of_isIntegral [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) {x : S} (hx : IsIntegral (P.locSubring T s S) x) :
    let _ := P.locUniformSpace T s S hden
    IsPowerBounded x := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isHuberRing_locUniformSpace T s S hden
  exact (locSubring_integrallyBounded_closure P T s S hden).1.isPowerBounded_of_mem hx

/-- Equivalent `completionPlus` formulation of `locSubring_integrallyBounded_closure`. -/
theorem locSubring_completionPlus_integrallyBounded [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    let _ := P.isHuberRing_locUniformSpace T s S hden
    let Rplus : Subring S := (integralClosure (P.locSubring T s S) S).toSubring
    IsRingOfIntegralElements (completionPlus Rplus) ∧
      (P.localizationUniform T s S hden).completionRingOfDefinition ≤ completionPlus Rplus ∧
      completionPlus Rplus ≤ powerBoundedSubring (UniformSpace.Completion S) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isHuberRing_locUniformSpace T s S hden
  have h := locSubring_integrallyBounded_closure P T s S hden
  simpa only [completionPlus_def] using ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end IntegrallyBoundedClosure

/-! ### Section 4: Dense rational image in `completionLocObj` and Baer idempotent lifting -/

section DenseRationalCompletion

universe v

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- The canonical completion homomorphism `S →+* UniformSpace.Completion S` under
`locUniformSpace P T s S hden` has dense range. -/
theorem denseRational_range_in_completionLoc
    (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    DenseRange (UniformSpace.Completion.coeRingHom : S →+* UniformSpace.Completion S) := by
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  exact UniformSpace.Completion.denseRange_coe

/-- Combined dense-range and rational-extension theorem for `locUniformSpace` at a non-zero-divisor
`s ∈ nonZeroDivisors A`. -/
theorem denseRational_range_in_completionLoc_of_nonZeroDivisor
    (P : PairOfDefinition A) (T : Set A) {s : A} (hs : s ∈ nonZeroDivisors A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S) :
    let _ := P.locUniformSpace T s S hden
    let _ := P.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P.isTopologicalRing_locUniformSpace T s S hden
    DenseRange (UniformSpace.Completion.coeRingHom : S →+* UniformSpace.Completion S) ∧
      PaperLib.Algebra.IsRationalExt A S :=
  ⟨denseRational_range_in_completionLoc P T s S hden,
    nonzerodivisorLocalization_isRationalExt hs⟩

/-- The canonical ring homomorphism from the algebraic localization `Localization.Away p.den`
into the underlying topological commutative ring of `p.completionLocObj`, obtained by transporting
`UniformSpace.Completion.coeRingHom` along `completionLocObj_obj`. -/
noncomputable def denseRationalToCompletionLocObj {P : PairOfDefinition A} (p : P.Presentation) :
    Localization.Away p.den →+* p.completionLocObj.obj :=
  let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
  let _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
  let _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
  (eqToHom (P.completionLocObj_obj p.num p.den _
    p.hasDenominatorPower).symm).1.comp UniformSpace.Completion.coeRingHom

/-- Defining equation for `denseRationalToCompletionLocObj`. -/
theorem denseRationalToCompletionLocObj_def {P : PairOfDefinition A} (p : P.Presentation) :
    let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
    let _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
    let _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
    denseRationalToCompletionLocObj p =
      (eqToHom (P.completionLocObj_obj p.num p.den _
        p.hasDenominatorPower).symm).1.comp UniformSpace.Completion.coeRingHom := by
  rfl

/-- Shared proof bundle for the isomorphism compatibility, continuity, and density properties of
`denseRationalToCompletionLocObj p`. -/
private theorem denseRationalToCompletionLocObj_properties {P : PairOfDefinition A}
    (p : P.Presentation) :
    let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
    let _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
    let _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
    ((PairOfDefinition.Presentation.completionLocObjCommRingCatIso p).hom.hom.comp
      (denseRationalToCompletionLocObj p) = UniformSpace.Completion.coeRingHom) ∧
      Continuous (denseRationalToCompletionLocObj p) ∧
      Continuous ((denseRationalToCompletionLocObj p).comp
        (algebraMap A (Localization.Away p.den))) ∧
      DenseRange (denseRationalToCompletionLocObj p) := by
  let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have hobj := P.completionLocObj_obj p.num p.den _ p.hasDenominatorPower
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    change (PairOfDefinition.Presentation.completionLocObjCommRingCatIso p).hom.hom
        (denseRationalToCompletionLocObj p x) = UniformSpace.Completion.coeRingHom x
    rw [denseRationalToCompletionLocObj_def,
      PairOfDefinition.Presentation.completionLocObjCommRingCatIso_hom]
    have hcomp : eqToHom hobj.symm ≫ eqToHom hobj = 𝟙 _ := by simp
    change ((eqToHom hobj.symm ≫ eqToHom hobj).1 (UniformSpace.Completion.coeRingHom x)) =
      UniformSpace.Completion.coeRingHom x
    rw [hcomp]
    rfl
  · rw [denseRationalToCompletionLocObj_def]
    exact (eqToHom hobj.symm).2.comp (UniformSpace.Completion.continuous_coe _)
  · have hcont := P.continuous_toCompletionLoc p.num p.den _ p.hasDenominatorPower
    have hcomp : Continuous fun a : A ↦
        (eqToHom hobj.symm).1 (P.toCompletionLoc p.num p.den _ p.hasDenominatorPower a) :=
      (eqToHom hobj.symm).2.comp hcont
    refine hcomp.congr fun a ↦ ?_
    rw [RingHom.comp_apply, denseRationalToCompletionLocObj_def, RingHom.comp_apply]
    congr 1
    exact P.toCompletionLoc_apply p.num p.den _ p.hasDenominatorPower a
  · rw [denseRationalToCompletionLocObj_def]
    have hsurj : Function.Surjective ((eqToHom hobj.symm).1) := by
      intro y
      refine ⟨(eqToHom hobj).1 y, ?_⟩
      have hcomp : eqToHom hobj ≫ eqToHom hobj.symm = 𝟙 _ := by simp
      change ((eqToHom hobj ≫ eqToHom hobj.symm).1 y) = y
      rw [hcomp]
      rfl
    exact hsurj.denseRange.comp UniformSpace.Completion.denseRange_coe (eqToHom hobj.symm).2

/-- Compatibility of `denseRationalToCompletionLocObj` with
`Presentation.completionLocObjCommRingCatIso`. -/
theorem denseRationalToCompletionLocObj_comp_iso {P : PairOfDefinition A} (p : P.Presentation) :
    let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
    let _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
    let _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
    (PairOfDefinition.Presentation.completionLocObjCommRingCatIso p).hom.hom.comp
      (denseRationalToCompletionLocObj p) = UniformSpace.Completion.coeRingHom :=
  (denseRationalToCompletionLocObj_properties p).1

/-- `denseRationalToCompletionLocObj p` is continuous for `locUniformSpace`. -/
theorem denseRationalToCompletionLocObj_continuous {P : PairOfDefinition A} (p : P.Presentation) :
    let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
    Continuous (denseRationalToCompletionLocObj p) :=
  (denseRationalToCompletionLocObj_properties p).2.1

/-- The composite map `A → Localization.Away p.den → p.completionLocObj.obj` is continuous. -/
theorem denseRationalToCompletionLocObj_comp_algebraMap_continuous
    {P : PairOfDefinition A} (p : P.Presentation) :
    Continuous ((denseRationalToCompletionLocObj p).comp
      (algebraMap A (Localization.Away p.den))) :=
  (denseRationalToCompletionLocObj_properties p).2.2.1

/-- The canonical image of `Localization.Away p.den` inside `p.completionLocObj` is dense. -/
theorem denseRational_range_in_completionLocObj {P : PairOfDefinition A} (p : P.Presentation) :
    DenseRange (denseRationalToCompletionLocObj p) :=
  (denseRationalToCompletionLocObj_properties p).2.2.2

/-- Two continuous maps from `p.completionLocObj.obj` into a Hausdorff space `Y` that agree on
the dense rational localization `Localization.Away p.den` are equal. -/
theorem denseRational_ext_of_continuous_on_completionLocObj
    {P : PairOfDefinition A} (p : P.Presentation)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {g₁ g₂ : p.completionLocObj.obj → Y} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hagree : ∀ x : Localization.Away p.den,
      g₁ (denseRationalToCompletionLocObj p x) = g₂ (denseRationalToCompletionLocObj p x)) :
    g₁ = g₂ :=
  (denseRational_range_in_completionLocObj p).equalizer hg₁ hg₂ (funext hagree)

/-- A morphism `g : p.completionLocObj ⟶ q.completionLocObj` in `CompleteSeparatedTopCommRingCat`
that agrees with `Presentation.restrictionHom h` on the dense rational localization
`Localization.Away p.den` equals `Presentation.restrictionHom h`. -/
theorem denseRational_restrictionHom_ext_on_away {P : PairOfDefinition A}
    {p q : P.Presentation} (h : p ≤ q) (g : p.completionLocObj ⟶ q.completionLocObj)
    (hagree : ∀ x : Localization.Away p.den,
      g.hom.1 (denseRationalToCompletionLocObj p x) =
        (PairOfDefinition.Presentation.restrictionHom h).hom.1
          (denseRationalToCompletionLocObj p x)) :
    g = PairOfDefinition.Presentation.restrictionHom h := by
  have hfun : (g.hom.1 : p.completionLocObj.obj → q.completionLocObj.obj) =
      (PairOfDefinition.Presentation.restrictionHom h).hom.1 :=
    denseRational_ext_of_continuous_on_completionLocObj p g.hom.2
      (PairOfDefinition.Presentation.restrictionHom h).hom.2 hagree
  ext y
  exact congrFun hfun y

/-- Over a commutative Baer base ring `A`, for any presentation `p : P.Presentation` whose
denominator `p.den` is a non-zero-divisor, every idempotent of the dense rational subring
`Localization.Away p.den` lifts uniquely to an idempotent of `A` and maps continuously into an
idempotent of `p.completionLocObj`. -/
theorem denseRational_baer_idempotent_lift
    {P : PairOfDefinition A} (p : P.Presentation) [PaperLib.CommRing.IsBaer A]
    (hp : p.den ∈ nonZeroDivisors A) {e : Localization.Away p.den} (he : IsIdempotentElem e) :
    (∃! f : A, IsIdempotentElem f ∧ algebraMap A (Localization.Away p.den) f = e) ∧
      IsIdempotentElem (denseRationalToCompletionLocObj p e) ∧
      Continuous ((denseRationalToCompletionLocObj p).comp
        (algebraMap A (Localization.Away p.den))) := by
  have hinj := IsLocalization.injective (Localization.Away p.den) (Submonoid.powers_le.mpr hp)
  obtain ⟨f, hf, hfe⟩ :=
    PaperLib.CommRing.IsBaer.exists_algebraMap_eq_of_isIdempotentElem_of_isEssentialExt
      (nonzerodivisorLocalization_isEssentialExt (S := Localization.Away p.den) hp) he
  refine ⟨⟨f, ⟨hf, hfe⟩, fun f' ⟨_, hf'e⟩ ↦ hinj (hf'e.trans hfe.symm)⟩,
    he.map (denseRationalToCompletionLocObj p),
    denseRationalToCompletionLocObj_comp_algebraMap_continuous p⟩

end DenseRationalCompletion

/-! ### Section 5: Concrete non-vacuity witnesses -/

section ConcreteWitnesses

-- Non-domain Baer localization witness on `ℤ × ℤ` at `s = (2, 3)`: `s` is a non-zero-divisor, the
-- localization is a non-domain commutative Baer rational extension of `ℤ × ℤ`, and the nontrivial
-- idempotent `(1, 0)` transfers to a nontrivial idempotent under `baerCommRingIdempotentEquiv`.
example :
    let s : ℤ × ℤ := (2, 3)
    let S := Localization.Away s
    let _ : PaperLib.CommRing.IsBaer (ℤ × ℤ) := PaperLib.CommRing.isBaer_prod_int
    ∃ hs : s ∈ nonZeroDivisors (ℤ × ℤ),
      PaperLib.CommRing.IsBaer S ∧
      PaperLib.Algebra.IsRationalExt (ℤ × ℤ) S ∧
      ¬ IsDomain S ∧
      IsIdempotentElem (algebraMap (ℤ × ℤ) S (1, 0)) ∧
      algebraMap (ℤ × ℤ) S (1, 0) ≠ 0 ∧
      algebraMap (ℤ × ℤ) S (1, 0) ≠ 1 ∧
      (baerCommRingIdempotentEquiv (S := S) hs
        ⟨(1, 0), by ext <;> norm_num⟩ : S) = algebraMap (ℤ × ℤ) S (1, 0) := by
  let s : ℤ × ℤ := (2, 3)
  let S := Localization.Away s
  have _ : PaperLib.CommRing.IsBaer (ℤ × ℤ) := PaperLib.CommRing.isBaer_prod_int
  have hs : s ∈ nonZeroDivisors (ℤ × ℤ) := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun ⟨a, b⟩ hx ↦ ?_, fun ⟨a, b⟩ hx ↦ ?_⟩
    · have h1 : a = 0 := by simpa [s] using congrArg Prod.fst hx
      have h2 : b = 0 := by simpa [s] using congrArg Prod.snd hx
      exact Prod.ext h1 h2
    · have h1 : a = 0 := by simpa [s] using congrArg Prod.fst hx
      have h2 : b = 0 := by simpa [s] using congrArg Prod.snd hx
      exact Prod.ext h1 h2
  have hrat : PaperLib.Algebra.IsRationalExt (ℤ × ℤ) S :=
    nonzerodivisorLocalization_isRationalExt hs
  have hbaer : PaperLib.CommRing.IsBaer S := baerCommRing_isBaer_away hs
  have hnotdom : ¬ IsDomain S := by
    intro hdom
    have hmul : algebraMap (ℤ × ℤ) S (1, 0) * algebraMap (ℤ × ℤ) S (0, 1) = 0 := by
      rw [← map_mul]
      have h0 : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := by ext <;> norm_num
      rw [h0, map_zero]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · have := hrat.injective (h1.trans (map_zero _).symm)
      exact absurd (congrArg Prod.fst this) (by norm_num)
    · have := hrat.injective (h2.trans (map_zero _).symm)
      exact absurd (congrArg Prod.snd this) (by norm_num)
  have hidem0 : IsIdempotentElem ((1, 0) : ℤ × ℤ) := by ext <;> norm_num
  have hne0 : algebraMap (ℤ × ℤ) S (1, 0) ≠ 0 := fun h ↦ by
    have := hrat.injective (h.trans (map_zero _).symm)
    exact absurd (congrArg Prod.fst this) (by norm_num)
  have hne1 : algebraMap (ℤ × ℤ) S (1, 0) ≠ 1 := fun h ↦ by
    have := hrat.injective (h.trans (map_one _).symm)
    exact absurd (congrArg Prod.snd this) (by norm_num)
  exact ⟨hs, hbaer, hrat, hnotdom, hidem0.map (algebraMap (ℤ × ℤ) S), hne0, hne1, rfl⟩

-- Concrete Huber `locSubring`, Baer integral closure, integrally bounded closure, and dense
-- rational completion witness on discrete `ℤ` at denominator `s = 2` and numerator `{1}`.
example :
    let _ : TopologicalSpace ℤ := ⊥
    let _ : DiscreteTopology ℤ := ⟨rfl⟩
    let _ : IsTopologicalRing ℤ := by infer_instance
    let P : PairOfDefinition ℤ := PairOfDefinition.discrete ℤ
    ∃ p : P.Presentation,
      p.den = 2 ∧
      PaperLib.Algebra.IsRationalExt ℤ (Localization.Away (2 : ℤ)) ∧
      PaperLib.Algebra.IsRationalExt (P.locSubring ({1} : Set ℤ) 2 (Localization.Away (2 : ℤ)))
        (Localization.Away (2 : ℤ)) ∧
      PaperLib.CommRing.IsBaer
        (integralClosure (P.locSubring ({1} : Set ℤ) 2 (Localization.Away (2 : ℤ)))
          (Localization.Away (2 : ℤ))).toSubring ∧
      (let _ := P.locUniformSpace p.num p.den (Localization.Away p.den) p.hasDenominatorPower
       let _ := P.isTopologicalRing_locUniformSpace p.num p.den (Localization.Away p.den)
         p.hasDenominatorPower
       let _ := P.isHuberRing_locUniformSpace p.num p.den (Localization.Away p.den)
         p.hasDenominatorPower
       IsRingOfIntegralElements
         (integralClosure (P.locSubring p.num p.den (Localization.Away p.den))
           (Localization.Away p.den)).toSubring) ∧
      DenseRange (denseRationalToCompletionLocObj p) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have _ : IsTopologicalRing ℤ := by infer_instance
  let P : PairOfDefinition ℤ := PairOfDefinition.discrete ℤ
  have hden : P.HasDenominatorPower (({1} : Finset ℤ) : Set ℤ) 2 (Localization.Away (2 : ℤ)) := by
    rw [P.hasDenominatorPower_iff]
    refine ⟨1, fun b hb ↦ ?_⟩
    rw [pow_one, PairOfDefinition.discrete_idealOfDefinition] at hb
    have hb0 : (b : ℤ) = 0 := by
      have : b = 0 := Ideal.mem_bot.mp hb
      simpa using congrArg Subtype.val this
    rw [hb0]
    simp
  let p : P.Presentation := ⟨{1}, 2, hden⟩
  have h2 : (2 : ℤ) ∈ nonZeroDivisors ℤ := by
    rw [mem_nonZeroDivisors_iff]
    exact ⟨fun x hx ↦ by omega, fun x hx ↦ by omega⟩
  have _ : PaperLib.CommRing.IsBaer ℤ := PaperLib.CommRing.isBaer_of_isDomain
  refine ⟨p, rfl, nonzerodivisorLocalization_isRationalExt h2,
    locSubring_isRationalExt_localization_of_ringOfDefinition_eq_top P ({1} : Set ℤ)
      (Localization.Away (2 : ℤ)) (PairOfDefinition.discrete_ringOfDefinition ℤ) h2,
    baerCommRing_locSubring_integralClosure P ({1} : Set ℤ) h2,
    (locSubring_integrallyBounded_closure P p.num p.den (Localization.Away p.den)
      p.hasDenominatorPower).1,
    denseRational_range_in_completionLocObj p⟩

end ConcreteWitnesses

end

end PaperLib.Condensed.HuberLocCompletionInterop
