/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.CalkinDirectSum
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting

import PaperLib.Analysis.CStarAlgebra.Calkin
import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.CStarAlgebra.Quasicentral
import PaperLib.Analysis.InvariantSubspace.Universal

/-!
# Brown–Douglas–Fillmore Extensions, $\mathrm{Ext}(A)$, and Arveson's Invertibility Theorem

This module builds the Brown–Douglas–Fillmore (BDF) extension semigroup $\mathrm{Ext}(A)$ for
separable nontrivial unital $C^*$-algebras $A$ (on top of the direct-sum Calkin machinery in
`PaperLib.Analysis.CStarAlgebra.CalkinDirectSum`) and proves Arveson's invertibility theorem
(1977) under standard Lean axioms:

1. **BDF extensions and the abelian monoid $\mathrm{Ext}(A)$**: `CStarAlgebra.CStarExtension A`,
   `CStarExtension.IsTrivial`, `CStarExtension.directSum`, `CStarExtension.WeaklyEquiv`,
   `CStarExtension.StablyEquiv`, `CStarExtension.exists_trivial`,
   `CStarExtension.stablyEquiv_equivalence`, `CStarAlgebra.ExtSemigroup A` with canonical
   `AddCommMonoid` structure, and `ExtSemigroup.IsGroup`.
2. **Arveson's invertibility theorem (1977, p. 353)**:
   `CStarExtension.exists_ucp_lift_of_isInvertible`,
   `CStarExtension.isInvertible_of_exists_ucp_lift`,
   `CStarExtension.isInvertible_iff_exists_ucp_lift`,
   `ExtSemigroup.isGroup_iff_forall_exists_ucp_lift`, and `ExtSemigroup.isGroup_complex`.

## Main declarations

- `CStarAlgebra.CStarExtension`, `CStarExtension.IsTrivial`, `CStarExtension.directSum`,
  `CStarExtension.WeaklyEquiv`, `CStarExtension.StablyEquiv`, `CStarExtension.exists_trivial`,
  `CStarExtension.stablyEquiv_equivalence`, `CStarExtension.stablyEquivSetoid`.
- `CStarAlgebra.ExtSemigroup`, `ExtSemigroup.mk`, `ExtSemigroup.instAddCommMonoid`,
  `ExtSemigroup.IsGroup`.
- `CStarExtension.exists_ucp_lift_of_isInvertible`,
  `CStarExtension.isInvertible_of_exists_ucp_lift`,
  `CStarExtension.isInvertible_iff_exists_ucp_lift`,
  `ExtSemigroup.isGroup_iff_forall_exists_ucp_lift`, `ExtSemigroup.isGroup_complex`.

## Source correspondence

- Arveson (1977), *Notes on extensions of $C^*$-algebras*, Duke Math. J. 44(2), 329–355 (p. 353).
- Brown, Douglas, and Fillmore (1977), *Extensions of $C^*$-algebras and $K$-homology*,
  Ann. of Math. 105(2), 265–324.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace lp

namespace CStarAlgebra

/-! ### Section 1: BDF Extensions `CStarExtension A` and the Semigroup `ExtSemigroup A` -/

section Extensions

/-- A unital essential **Brown–Douglas–Fillmore (BDF) extension** of a unital $C^*$-algebra `A`:
an injective unital $*$-homomorphism `A →⋆ₐ[ℂ] CalkinAlgebra ℂ Ell2` (the Busby invariant). -/
@[ext]
structure CStarExtension (A : Type*) [CStarAlgebra A] where
  /-- The underlying unital $*$-homomorphism (Busby invariant) into the Calkin algebra. -/
  toStarAlgHom : A →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ Ell2
  /-- Essentiality: the Busby invariant is injective. -/
  injective : Function.Injective toStarAlgHom

namespace CStarExtension

section Basic

variable {A : Type*} [CStarAlgebra A]

instance instFunLike : FunLike (CStarExtension A) A (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) where
  coe σ := σ.toStarAlgHom
  coe_injective _ _ h := CStarExtension.ext (DFunLike.coe_injective h)

instance instAlgHomClass :
    AlgHomClass (CStarExtension A) ℂ A (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) where
  map_mul σ := map_mul σ.toStarAlgHom
  map_one σ := map_one σ.toStarAlgHom
  map_add σ := map_add σ.toStarAlgHom
  map_zero σ := map_zero σ.toStarAlgHom
  commutes σ := AlgHomClass.commutes σ.toStarAlgHom

instance instStarHomClass :
    StarHomClass (CStarExtension A) A (ContinuousLinearMap.CalkinAlgebra ℂ Ell2) where
  map_star σ := map_star σ.toStarAlgHom

/-- Definitional evaluation of a `CStarExtension` via its underlying `StarAlgHom`. -/
@[simp, grind =]
theorem coe_toStarAlgHom (σ : CStarExtension A) (a : A) : σ.toStarAlgHom a = σ a := rfl

/-- A BDF extension `σ` is **trivial** (split) if it lifts to a unital $*$-representation
`ρ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2)` modulo the compact operators. -/
def IsTrivial (σ : CStarExtension A) : Prop :=
  ∃ ρ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2),
    ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (ρ a) = σ a

/-- Definitional unfolding of `CStarExtension.IsTrivial`. -/
theorem isTrivial_def (σ : CStarExtension A) :
    σ.IsTrivial ↔ ∃ ρ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2),
      ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (ρ a) = σ a := Iff.rfl

/-- Characterization of `CStarExtension.IsTrivial`. -/
@[simp, grind =]
theorem isTrivial_iff (σ : CStarExtension A) :
    σ.IsTrivial ↔ ∃ ρ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2),
      ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (ρ a) = σ a := Iff.rfl

/-- Direct sum of two BDF extensions via `calkinDirectSumHom`. -/
def directSum (σ₁ σ₂ : CStarExtension A) : CStarExtension A where
  toStarAlgHom :=
    { toFun := fun a ↦ calkinDirectSumHom (σ₁ a, σ₂ a)
      map_one' := by rw [map_one, map_one]; exact map_one calkinDirectSumHom
      map_mul' := fun a b ↦ by
        rw [map_mul, map_mul]; exact map_mul calkinDirectSumHom (σ₁ a, σ₂ a) (σ₁ b, σ₂ b)
      map_zero' := by rw [map_zero, map_zero]; exact map_zero calkinDirectSumHom
      map_add' := fun a b ↦ by
        rw [map_add, map_add]; exact map_add calkinDirectSumHom (σ₁ a, σ₂ a) (σ₁ b, σ₂ b)
      commutes' := fun c ↦ by
        rw [AlgHomClass.commutes σ₁ c, AlgHomClass.commutes σ₂ c]
        exact calkinDirectSumHom.commutes c
      map_star' := fun a ↦ by
        rw [map_star, map_star]; exact map_star calkinDirectSumHom (σ₁ a, σ₂ a) }
  injective := fun _ _ h ↦ σ₁.injective (congrArg Prod.fst (calkinDirectSumHom_injective h))

/-- Pointwise evaluation of `CStarExtension.directSum`. -/
@[simp, grind =]
theorem directSum_apply (σ₁ σ₂ : CStarExtension A) (a : A) :
    σ₁.directSum σ₂ a = calkinDirectSumHom (σ₁ a, σ₂ a) := rfl

/-- The direct sum of two trivial extensions is trivial. -/
theorem IsTrivial.directSum {σ₁ σ₂ : CStarExtension A} (h₁ : σ₁.IsTrivial) (h₂ : σ₂.IsTrivial) :
    (σ₁.directSum σ₂).IsTrivial := by
  obtain ⟨ρ₁, hρ₁⟩ := h₁; obtain ⟨ρ₂, hρ₂⟩ := h₂
  refine ⟨{ toFun := fun a ↦ opDirectSumHom (ρ₁ a, ρ₂ a)
            map_one' := by rw [map_one, map_one]; exact map_one opDirectSumHom
            map_mul' := fun a b ↦ by
              rw [map_mul, map_mul]; exact map_mul opDirectSumHom (ρ₁ a, ρ₂ a) (ρ₁ b, ρ₂ b)
            map_zero' := by rw [map_zero, map_zero]; exact map_zero opDirectSumHom
            map_add' := fun a b ↦ by
              rw [map_add, map_add]; exact map_add opDirectSumHom (ρ₁ a, ρ₂ a) (ρ₁ b, ρ₂ b)
            commutes' := fun c ↦ by
              rw [AlgHomClass.commutes ρ₁ c, AlgHomClass.commutes ρ₂ c]
              exact opDirectSumHom.commutes c
            map_star' := fun a ↦ by
              rw [map_star, map_star]; exact map_star opDirectSumHom (ρ₁ a, ρ₂ a) },
    fun a ↦ by
      change ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom (ρ₁ a, ρ₂ a)) = _
      rw [← calkinDirectSumHom_calkinStarAlgHom, hρ₁ a, hρ₂ a]; rfl⟩

/-- Two BDF extensions `σ₁, σ₂` are **weakly equivalent** if they are conjugate by a unitary in the
Calkin algebra `unitary (CalkinAlgebra ℂ Ell2)`. -/
def WeaklyEquiv (σ₁ σ₂ : CStarExtension A) : Prop :=
  ∃ u : unitary (ContinuousLinearMap.CalkinAlgebra ℂ Ell2),
    ∀ a : A, (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) * σ₁ a *
      star (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) = σ₂ a

/-- Definitional unfolding of `CStarExtension.WeaklyEquiv`. -/
theorem weaklyEquiv_def (σ₁ σ₂ : CStarExtension A) :
    σ₁.WeaklyEquiv σ₂ ↔ ∃ u : unitary (ContinuousLinearMap.CalkinAlgebra ℂ Ell2),
      ∀ a : A, (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) * σ₁ a *
        star (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) = σ₂ a := Iff.rfl

/-- Characterization of `CStarExtension.WeaklyEquiv`. -/
@[simp, grind =]
theorem weaklyEquiv_iff (σ₁ σ₂ : CStarExtension A) :
    σ₁.WeaklyEquiv σ₂ ↔ ∃ u : unitary (ContinuousLinearMap.CalkinAlgebra ℂ Ell2),
      ∀ a : A, (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) * σ₁ a *
        star (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2) = σ₂ a := Iff.rfl

theorem WeaklyEquiv.refl (σ : CStarExtension A) : σ.WeaklyEquiv σ :=
  ⟨1, fun a ↦ by rw [OneMemClass.coe_one, star_one, one_mul, mul_one]⟩

theorem WeaklyEquiv.symm {σ₁ σ₂ : CStarExtension A} (h : σ₁.WeaklyEquiv σ₂) :
    σ₂.WeaklyEquiv σ₁ := by
  obtain ⟨u, hu⟩ := h
  let uc : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := u
  refine ⟨star u, fun a ↦ ?_⟩
  rw [Unitary.coe_star, star_star, ← hu a]
  calc star uc * (uc * σ₁ a * star uc) * uc
      = (star uc * uc) * σ₁ a * (star uc * uc) := by simp only [mul_assoc]
    _ = σ₁ a := by rw [Unitary.coe_star_mul_self, one_mul, mul_one]

theorem WeaklyEquiv.trans {σ₁ σ₂ σ₃ : CStarExtension A}
    (h₁₂ : σ₁.WeaklyEquiv σ₂) (h₂₃ : σ₂.WeaklyEquiv σ₃) : σ₁.WeaklyEquiv σ₃ := by
  obtain ⟨u, hu⟩ := h₁₂; obtain ⟨v, hv⟩ := h₂₃
  let uc : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := u
  let vc : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := v
  refine ⟨v * u, fun a ↦ ?_⟩
  rw [Submonoid.coe_mul, star_mul vc uc]
  calc (vc * uc) * σ₁ a * (star uc * star vc)
      = vc * (uc * σ₁ a * star uc) * star vc := by simp only [mul_assoc]
    _ = σ₃ a := by rw [hu a, hv a]

/-- Direct sum respects weak equivalence in both variables. -/
theorem WeaklyEquiv.directSum {σ₁ σ₁' σ₂ σ₂' : CStarExtension A}
    (h₁ : σ₁.WeaklyEquiv σ₁') (h₂ : σ₂.WeaklyEquiv σ₂') :
    (σ₁.directSum σ₂).WeaklyEquiv (σ₁'.directSum σ₂') := by
  obtain ⟨u₁, hu₁⟩ := h₁; obtain ⟨u₂, hu₂⟩ := h₂
  refine ⟨calkinDirectSumUnitary u₁ u₂, fun a ↦ ?_⟩
  rw [directSum_apply, directSum_apply, calkinDirectSumHom_unitary_conj, hu₁ a, hu₂ a]

/-- Direct sum is commutative up to weak equivalence. -/
theorem directSum_comm_weaklyEquiv (σ₁ σ₂ : CStarExtension A) :
    (σ₁.directSum σ₂).WeaklyEquiv (σ₂.directSum σ₁) := by
  obtain ⟨u, hu⟩ := exists_unitary_calkinDirectSumHom_comm
  exact ⟨u, fun a ↦ hu (σ₁ a) (σ₂ a)⟩

/-- Direct sum is associative up to weak equivalence. -/
theorem directSum_assoc_weaklyEquiv (σ₁ σ₂ σ₃ : CStarExtension A) :
    ((σ₁.directSum σ₂).directSum σ₃).WeaklyEquiv (σ₁.directSum (σ₂.directSum σ₃)) := by
  obtain ⟨u, hu⟩ := exists_unitary_calkinDirectSumHom_assoc
  exact ⟨u, fun a ↦ hu (σ₁ a) (σ₂ a) (σ₃ a)⟩

/-- Two BDF extensions `σ₁, σ₂` are **stably equivalent** if there exist trivial extensions
`τ₁, τ₂` such that `σ₁ ⊕ τ₁` is weakly equivalent to `σ₂ ⊕ τ₂`. -/
def StablyEquiv (σ₁ σ₂ : CStarExtension A) : Prop :=
  ∃ τ₁ τ₂ : CStarExtension A,
    τ₁.IsTrivial ∧ τ₂.IsTrivial ∧ (σ₁.directSum τ₁).WeaklyEquiv (σ₂.directSum τ₂)

/-- Definitional unfolding of `CStarExtension.StablyEquiv`. -/
theorem stablyEquiv_def (σ₁ σ₂ : CStarExtension A) :
    σ₁.StablyEquiv σ₂ ↔ ∃ τ₁ τ₂ : CStarExtension A,
      τ₁.IsTrivial ∧ τ₂.IsTrivial ∧ (σ₁.directSum τ₁).WeaklyEquiv (σ₂.directSum τ₂) := Iff.rfl

/-- Characterization of `CStarExtension.StablyEquiv`. -/
@[simp, grind =]
theorem stablyEquiv_iff (σ₁ σ₂ : CStarExtension A) :
    σ₁.StablyEquiv σ₂ ↔ ∃ τ₁ τ₂ : CStarExtension A,
      τ₁.IsTrivial ∧ τ₂.IsTrivial ∧ (σ₁.directSum τ₁).WeaklyEquiv (σ₂.directSum τ₂) := Iff.rfl

/-- Every separable nontrivial unital $C^*$-algebra `A` admits a trivial essential BDF extension. -/
theorem exists_trivial [SeparableSpace A] [Nontrivial A] :
    ∃ τ : CStarExtension A, τ.IsTrivial := by
  obtain ⟨ρ, -, hinj⟩ := exists_faithful_rep_ell2_calkin_injective (A := A)
  exact ⟨⟨(ContinuousLinearMap.calkinStarAlgHom Ell2).comp ρ, hinj⟩, ⟨ρ, fun _ ↦ rfl⟩⟩

/-- Weak equivalence implies stable equivalence (for separable nontrivial `A`). -/
theorem WeaklyEquiv.stablyEquiv [SeparableSpace A] [Nontrivial A] {σ₁ σ₂ : CStarExtension A}
    (h : σ₁.WeaklyEquiv σ₂) : σ₁.StablyEquiv σ₂ := by
  obtain ⟨τ, hτ⟩ := exists_trivial (A := A)
  exact ⟨τ, τ, hτ, hτ, h.directSum (WeaklyEquiv.refl τ)⟩

/-- Any two trivial extensions are stably equivalent. -/
theorem IsTrivial.stablyEquiv {τ₁ τ₂ : CStarExtension A} (h₁ : τ₁.IsTrivial) (h₂ : τ₂.IsTrivial) :
    τ₁.StablyEquiv τ₂ :=
  ⟨τ₂, τ₁, h₂, h₁, directSum_comm_weaklyEquiv τ₁ τ₂⟩

/-- Adding a trivial extension does not change the stable equivalence class. -/
theorem stablyEquiv_directSum_of_isTrivial [SeparableSpace A] [Nontrivial A]
    (σ : CStarExtension A) {τ : CStarExtension A} (hτ : τ.IsTrivial) :
    (σ.directSum τ).StablyEquiv σ := by
  obtain ⟨τ₀, hτ₀⟩ := exists_trivial (A := A)
  exact ⟨τ₀, τ.directSum τ₀, hτ₀, hτ.directSum hτ₀, directSum_assoc_weaklyEquiv σ τ τ₀⟩

/-- `CStarExtension.StablyEquiv` is transitive. -/
theorem StablyEquiv.trans {σ₁ σ₂ σ₃ : CStarExtension A}
    (h₁₂ : σ₁.StablyEquiv σ₂) (h₂₃ : σ₂.StablyEquiv σ₃) : σ₁.StablyEquiv σ₃ := by
  obtain ⟨τ₁, τ₂, h₁, h₂, hw₁₂⟩ := h₁₂; obtain ⟨τ₂', τ₃, h₂', h₃, hw₂₃⟩ := h₂₃
  refine ⟨τ₁.directSum τ₂', τ₃.directSum τ₂, h₁.directSum h₂', h₃.directSum h₂, ?_⟩
  exact (((((((directSum_assoc_weaklyEquiv σ₁ τ₁ τ₂').symm.trans
    (hw₁₂.directSum (WeaklyEquiv.refl τ₂'))).trans
    (directSum_assoc_weaklyEquiv σ₂ τ₂ τ₂')).trans
    ((WeaklyEquiv.refl σ₂).directSum (directSum_comm_weaklyEquiv τ₂ τ₂'))).trans
    (directSum_assoc_weaklyEquiv σ₂ τ₂' τ₂).symm).trans
    (hw₂₃.directSum (WeaklyEquiv.refl τ₂))).trans
    (directSum_assoc_weaklyEquiv σ₃ τ₃ τ₂))

/-- `CStarExtension.StablyEquiv` is an equivalence relation for separable nontrivial `A`. -/
theorem stablyEquiv_equivalence [SeparableSpace A] [Nontrivial A] :
    Equivalence (StablyEquiv (A := A)) where
  refl σ := (WeaklyEquiv.refl σ).stablyEquiv
  symm := fun ⟨τ₁, τ₂, h₁, h₂, hw⟩ ↦ ⟨τ₂, τ₁, h₂, h₁, hw.symm⟩
  trans h₁₂ h₂₃ := h₁₂.trans h₂₃

/-- Direct sum respects stable equivalence in both variables. -/
theorem StablyEquiv.directSum {σ₁ σ₁' σ₂ σ₂' : CStarExtension A}
    (h₁ : σ₁.StablyEquiv σ₁') (h₂ : σ₂.StablyEquiv σ₂') :
    (σ₁.directSum σ₂).StablyEquiv (σ₁'.directSum σ₂') := by
  obtain ⟨τ₁, τ₁', hτ₁, hτ₁', hw₁⟩ := h₁; obtain ⟨τ₂, τ₂', hτ₂, hτ₂', hw₂⟩ := h₂
  refine ⟨τ₁.directSum τ₂, τ₁'.directSum τ₂', hτ₁.directSum hτ₂, hτ₁'.directSum hτ₂', ?_⟩
  have reorg (a b c d : CStarExtension A) :
      ((a.directSum b).directSum (c.directSum d)).WeaklyEquiv
        ((a.directSum c).directSum (b.directSum d)) :=
    ((((directSum_assoc_weaklyEquiv a b (c.directSum d)).trans
      ((WeaklyEquiv.refl a).directSum (directSum_assoc_weaklyEquiv b c d).symm)).trans
      ((WeaklyEquiv.refl a).directSum
        ((directSum_comm_weaklyEquiv b c).directSum (WeaklyEquiv.refl d)))).trans
      ((WeaklyEquiv.refl a).directSum (directSum_assoc_weaklyEquiv c b d))).trans
      (directSum_assoc_weaklyEquiv a c (b.directSum d)).symm
  exact ((reorg σ₁ σ₂ τ₁ τ₂).trans (hw₁.directSum hw₂)).trans (reorg σ₁' σ₂' τ₁' τ₂').symm

end Basic

/-- The setoid of BDF extensions modulo stable equivalence. -/
def stablyEquivSetoid (A : Type*) [CStarAlgebra A] [SeparableSpace A] [Nontrivial A] :
    Setoid (CStarExtension A) where
  r := StablyEquiv
  iseqv := stablyEquiv_equivalence

end CStarExtension

/-- The **BDF extension semigroup** $\mathrm{Ext}(A)$ of a separable nontrivial unital
$C^*$-algebra `A`: stable equivalence classes of unital essential extensions. -/
def ExtSemigroup (A : Type*) [CStarAlgebra A] [SeparableSpace A] [Nontrivial A] : Type _ :=
  Quotient (CStarExtension.stablyEquivSetoid A)

namespace ExtSemigroup

/-- Canonical trivial extension chosen for defining `0 : ExtSemigroup A`. -/
def defaultTrivial (A : Type*) [CStarAlgebra A] [SeparableSpace A] [Nontrivial A] :
    CStarExtension A :=
  Classical.choose (CStarExtension.exists_trivial (A := A))

section Monoid

variable {A : Type*} [CStarAlgebra A] [SeparableSpace A] [Nontrivial A]

/-- Quotient projection `CStarExtension A → ExtSemigroup A`. -/
def mk (σ : CStarExtension A) : ExtSemigroup A :=
  Quotient.mk (CStarExtension.stablyEquivSetoid A) σ

/-- Equality of classes in `ExtSemigroup A` is stable equivalence. -/
@[simp, grind =]
theorem mk_eq_mk_iff {σ₁ σ₂ : CStarExtension A} : mk σ₁ = mk σ₂ ↔ σ₁.StablyEquiv σ₂ :=
  Quotient.eq (r := CStarExtension.stablyEquivSetoid A)

/-- Surjectivity induction principle on `ExtSemigroup A`. -/
theorem ind {p : ExtSemigroup A → Prop} (h : ∀ σ : CStarExtension A, p (mk σ))
    (x : ExtSemigroup A) : p x :=
  Quotient.ind h x

theorem isTrivial_defaultTrivial : (defaultTrivial A).IsTrivial :=
  Classical.choose_spec (CStarExtension.exists_trivial (A := A))

/-- Canonical `AddCommMonoid` structure on `ExtSemigroup A` with addition induced by
`CStarExtension.directSum` and zero given by the class of trivial extensions. -/
instance instAddCommMonoid : AddCommMonoid (ExtSemigroup A) :=
  let zeroVal : ExtSemigroup A := mk (defaultTrivial A)
  let addFn : ExtSemigroup A → ExtSemigroup A → ExtSemigroup A :=
    Quotient.lift₂ (s₁ := CStarExtension.stablyEquivSetoid A)
      (s₂ := CStarExtension.stablyEquivSetoid A) (fun σ₁ σ₂ ↦ mk (σ₁.directSum σ₂))
      fun _ _ _ _ h₁ h₂ ↦ mk_eq_mk_iff.mpr (h₁.directSum h₂)
  { zero := zeroVal
    add := addFn
    add_assoc x y z := Quotient.inductionOn₃ x y z fun σ₁ σ₂ σ₃ ↦
      mk_eq_mk_iff.mpr (CStarExtension.directSum_assoc_weaklyEquiv σ₁ σ₂ σ₃).stablyEquiv
    zero_add x := Quotient.inductionOn x fun σ ↦ mk_eq_mk_iff.mpr
      ((CStarExtension.directSum_comm_weaklyEquiv (defaultTrivial A) σ).stablyEquiv.trans
        (CStarExtension.stablyEquiv_directSum_of_isTrivial σ isTrivial_defaultTrivial))
    add_zero x := Quotient.inductionOn x fun σ ↦ mk_eq_mk_iff.mpr
      (CStarExtension.stablyEquiv_directSum_of_isTrivial σ isTrivial_defaultTrivial)
    add_comm x y := Quotient.inductionOn₂ x y fun σ₁ σ₂ ↦
      mk_eq_mk_iff.mpr (CStarExtension.directSum_comm_weaklyEquiv σ₁ σ₂).stablyEquiv
    nsmul := @nsmulRec _ ⟨zeroVal⟩ ⟨addFn⟩ }

/-- Addition formula on `ExtSemigroup A` classes: `mk σ₁ + mk σ₂ = mk (σ₁.directSum σ₂)`. -/
@[simp, grind =]
theorem mk_add_mk (σ₁ σ₂ : CStarExtension A) : mk σ₁ + mk σ₂ = mk (σ₁.directSum σ₂) := rfl

/-- Any trivial extension represents `0 : ExtSemigroup A`. -/
theorem mk_eq_zero_of_isTrivial {τ : CStarExtension A} (hτ : τ.IsTrivial) :
    mk τ = (0 : ExtSemigroup A) :=
  mk_eq_mk_iff.mpr (hτ.stablyEquiv isTrivial_defaultTrivial)

/-- `mk σ = 0` iff `σ` is stably equivalent to a trivial extension. -/
theorem mk_eq_zero_iff (σ : CStarExtension A) :
    mk σ = (0 : ExtSemigroup A) ↔ ∃ τ₁ τ₂ : CStarExtension A,
      τ₁.IsTrivial ∧ τ₂.IsTrivial ∧ (σ.directSum τ₁).WeaklyEquiv τ₂ := by
  change mk σ = mk (defaultTrivial A) ↔ _; rw [mk_eq_mk_iff]
  refine ⟨fun ⟨τ₁, τ₂, h₁, h₂, hw⟩ ↦ ⟨τ₁, _, h₁, isTrivial_defaultTrivial.directSum h₂, hw⟩,
    fun ⟨τ₁, τ₂, h₁, h₂, hw⟩ ↦ ⟨τ₁.directSum (defaultTrivial A), τ₂,
      h₁.directSum isTrivial_defaultTrivial, h₂,
      ((CStarExtension.directSum_assoc_weaklyEquiv σ τ₁ _).symm.trans
        (hw.directSum (CStarExtension.WeaklyEquiv.refl _))).trans
        (CStarExtension.directSum_comm_weaklyEquiv _ _)⟩⟩

end Monoid

/-- `ExtSemigroup.IsGroup A` holds if every element of `ExtSemigroup A` is additively invertible
(so `ExtSemigroup A` is an abelian group). -/
def IsGroup (A : Type*) [CStarAlgebra A] [SeparableSpace A] [Nontrivial A] : Prop :=
  ∀ x : ExtSemigroup A, ∃ y : ExtSemigroup A, x + y = 0

/-- Definitional unfolding of `ExtSemigroup.IsGroup`. -/
theorem isGroup_def (A : Type*) [CStarAlgebra A] [SeparableSpace A] [Nontrivial A] :
    IsGroup A ↔ ∀ x : ExtSemigroup A, ∃ y : ExtSemigroup A, x + y = 0 := Iff.rfl

/-- Characterization of `ExtSemigroup.IsGroup`. -/
@[simp, grind =]
theorem isGroup_iff (A : Type*) [CStarAlgebra A] [SeparableSpace A] [Nontrivial A] :
    IsGroup A ↔ ∀ x : ExtSemigroup A, ∃ y : ExtSemigroup A, x + y = 0 := Iff.rfl

end ExtSemigroup

end Extensions

/-! ### Section 2: Arveson's Invertibility Theorem (1977, p. 353) -/

section ArvesonInvertibility

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def toCompletelyPositiveMapOfTop {Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2)}
    (hΨ : PaperLib.Submodule.IsCompletelyPositiveOn (⊤ : Submodule ℂ A) Ψ) :
    A →CP (Ell2 →L[ℂ] Ell2) where
  toLinearMap := Ψ.comp (Submodule.topEquiv.symm.toLinearMap)
  map_cstarMatrix_nonneg' k M hM := by
    have hM' : (M.map Submodule.topEquiv.symm).map (⊤ : Submodule ℂ A).subtype = M := by
      ext i j; rfl
    rw [show M.map (Ψ.comp Submodule.topEquiv.symm.toLinearMap) =
        (M.map Submodule.topEquiv.symm).map Ψ from by ext i j; rfl]
    exact hΨ k _ (hM'.symm ▸ hM)

private lemma state_exists [Nontrivial A] :
    ∃ ω : A →ₗ[ℂ] ℂ, ω 1 = 1 ∧
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A), 0 ≤ M → 0 ≤ M.map ω := by
  obtain ⟨φ, hφ_ext, -⟩ := TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self (1 : A)
  let ωp : A →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap φ hφ_ext.1
  refine ⟨ωp.toLinearMap, TauCeti.map_one_of_mem_stateSpace hφ_ext.1, fun k M hM ↦ ?_⟩
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
  have hsum : (∑ i : Fin k, ∑ j : Fin k, star (v i) * ((star R * R).map ωp.toLinearMap) i j * v j) =
      ∑ r : Fin k, ωp (star (∑ j : Fin k, v j • R r j) * (∑ j : Fin k, v j • R r j)) := by
    have hterm (r : Fin k) :
        ωp (star (∑ j : Fin k, v j • R r j) * (∑ j : Fin k, v j • R r j)) =
          ∑ i : Fin k, ∑ j : Fin k, star (v i) * ωp (star (R r i) * R r j) * v j := by
      rw [star_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]; ring
    simp_rw [hterm, CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      show ∀ i j : Fin k, ωp.toLinearMap (∑ r : Fin k, star (R r i) * R r j) =
        ∑ r : Fin k, ωp (star (R r i) * R r j) from fun i j ↦ by rw [map_sum]; rfl,
      Finset.mul_sum, Finset.sum_mul]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hsum]; exact Finset.sum_nonneg fun r _ ↦ map_nonneg ωp (star_mul_self_nonneg _)

private def ell2FstIncl : Ell2 →L[ℂ] Ell2 :=
  ell2SumEquiv.toLinearIsometry.toContinuousLinearMap ∘L WithLp.inlL 2 ℂ Ell2 Ell2

private lemma ell2FstIncl_norm_le : ‖ell2FstIncl‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [ell2FstIncl]

private lemma ell2FstIncl_adjoint :
    ell2FstIncl.adjoint =
      WithLp.fstL 2 ℂ Ell2 Ell2 ∘L ell2SumEquiv.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun a b ↦ ?_).symm
  change ⟪(ell2SumEquiv.symm a).fst, b⟫_ℂ = ⟪a, ell2SumEquiv (WithLp.toLp 2 (b, 0))⟫_ℂ
  conv_rhs => rw [← ell2SumEquiv.apply_symm_apply a]
  rw [ell2SumEquiv.inner_map_map, WithLp.prod_inner_apply]; simp

private lemma ell2FstIncl_compress (T₁ T₂ : Ell2 →L[ℂ] Ell2) :
    ell2FstIncl.adjoint * opDirectSumHom (T₁, T₂) * ell2FstIncl = T₁ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change ell2FstIncl.adjoint (opDirectSumHom (T₁, T₂) (ell2FstIncl x)) = T₁ x
  rw [ell2FstIncl_adjoint]; simp [ell2FstIncl]

/-- **Arveson's Invertibility Theorem (forward direction, 1977 p. 353)**: if a BDF extension
`σ : CStarExtension A` is invertible in `ExtSemigroup A`, then `σ` admits a unital completely
positive lift `Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2)` modulo the compact operators. -/
theorem CStarExtension.exists_ucp_lift_of_isInvertible [SeparableSpace A] [Nontrivial A]
    (σ : CStarExtension A) (hinv : ∃ y : ExtSemigroup A, ExtSemigroup.mk σ + y = 0) :
    ∃ Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2),
      (⊤ : Submodule ℂ A).IsUCPOn PaperLib.Submodule.isOperatorSystem_top Ψ ∧
      ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Ψ ⟨a, Submodule.mem_top⟩) = σ a := by
  obtain ⟨y, hy⟩ := hinv
  induction y using ExtSemigroup.ind with | _ σ' =>
  rw [ExtSemigroup.mk_add_mk, ExtSemigroup.mk_eq_zero_iff] at hy
  obtain ⟨τ₁, τ₂, -, hτ₂, u, hu⟩ := hy; obtain ⟨ρ, hρ⟩ := hτ₂
  obtain ⟨V, hV_mk, hV_norm⟩ := TwoSidedIdeal.Quotient.exists_lift_norm_eq
    (ContinuousLinearMap.compactTwoSidedIdeal ℂ Ell2) (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2)
  have hV_calkin : ContinuousLinearMap.calkinStarAlgHom Ell2 V = u := by
    rwa [ContinuousLinearMap.calkinStarAlgHom_def]
  have hu_norm : ‖(u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2)‖ ≤ 1 := by
    have hsq : ‖(u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2)‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, Unitary.coe_star_mul_self]; exact norm_one.le
    nlinarith [norm_nonneg (u : ContinuousLinearMap.CalkinAlgebra ℂ Ell2)]
  let W : Ell2 →L[ℂ] Ell2 := V ∘L (ell2FstIncl ∘L ell2FstIncl)
  let Φ₀ : A →CP (Ell2 →L[ℂ] Ell2) := compressionCP ρ.toNonUnitalStarAlgHom W
  have hW_norm : ‖W‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le V _).trans <| by
    have h := (ContinuousLinearMap.opNorm_comp_le ell2FstIncl ell2FstIncl).trans
      (mul_le_mul ell2FstIncl_norm_le ell2FstIncl_norm_le (norm_nonneg _) zero_le_one)
    nlinarith [norm_nonneg (ell2FstIncl ∘L ell2FstIncl), hV_norm.le.trans hu_norm]
  have hΦ₀_one_le : Φ₀ 1 ≤ 1 := by
    have hΦ1 : Φ₀ 1 = star W * W := by
      change W.adjoint.comp ((ρ 1).comp W) = star W * W
      rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
    rw [hΦ1]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg (star W * W) (star_mul_self_nonneg W)).mp ?_
    rw [CStarRing.norm_star_mul_self (x := W)]; nlinarith [norm_nonneg W]
  have hK_nonneg : 0 ≤ (1 : Ell2 →L[ℂ] Ell2) - Φ₀ 1 := sub_nonneg.mpr hΦ₀_one_le
  have hΦ₀_calkin : ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Φ₀ a) = σ a := fun a ↦ by
    obtain ⟨S, hS⟩ := calkinStarAlgHom_surjective (σ a)
    obtain ⟨S', hS'⟩ := calkinStarAlgHom_surjective (σ' a)
    obtain ⟨T₁, hT₁⟩ := calkinStarAlgHom_surjective (τ₁ a)
    let uc : ContinuousLinearMap.CalkinAlgebra ℂ Ell2 := u
    have hconj : ContinuousLinearMap.calkinStarAlgHom Ell2 (star V * ρ a * V) =
        ContinuousLinearMap.calkinStarAlgHom Ell2
          (opDirectSumHom (opDirectSumHom (S, S'), T₁)) := by
      rw [map_mul, map_mul, map_star, hV_calkin, hρ a, ← hu a]
      have hLHS : star uc * (uc * ((σ.directSum σ').directSum τ₁ a) * star uc) * uc =
          (σ.directSum σ').directSum τ₁ a := by
        calc star uc * (uc * ((σ.directSum σ').directSum τ₁ a) * star uc) * uc
            = (star uc * uc) * ((σ.directSum σ').directSum τ₁ a) * (star uc * uc) := by
                simp only [mul_assoc]
          _ = (σ.directSum σ').directSum τ₁ a := by rw [Unitary.coe_star_mul_self, one_mul, mul_one]
      change star uc * (uc * ((σ.directSum σ').directSum τ₁ a) * star uc) * uc = _
      rw [hLHS]; simp only [CStarExtension.directSum_apply, ← hS, ← hS', ← hT₁,
        calkinDirectSumHom_calkinStarAlgHom]
    have hΦ₀_eq : Φ₀ a =
        ell2FstIncl.adjoint * (ell2FstIncl.adjoint * (star V * ρ a * V) * ell2FstIncl) *
          ell2FstIncl := by
      change W.adjoint.comp ((ρ a).comp W) = _
      simp only [W, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    rw [hΦ₀_eq, map_mul, map_mul, map_mul, map_mul, hconj, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ell2FstIncl_compress, ell2FstIncl_compress, hS]
  have hK_calkin : ContinuousLinearMap.calkinStarAlgHom Ell2 (1 - Φ₀ 1) = 0 := by
    rw [map_sub, map_one, hΦ₀_calkin 1, map_one, sub_self]
  obtain ⟨ω, hω1, hω_cp⟩ := state_exists (A := A)
  let K : Ell2 →L[ℂ] Ell2 := 1 - Φ₀ 1
  let ΨA : A →ₗ[ℂ] (Ell2 →L[ℂ] Ell2) :=
    Φ₀.toLinearMap + { toFun := fun a ↦ ω a • K
                       map_add' := fun a b ↦ by rw [map_add]; exact add_smul (ω a) (ω b) K
                       map_smul' := fun c a ↦ by simp [smul_smul] }
  let Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2) := ΨA.comp (⊤ : Submodule ℂ A).subtype
  refine ⟨Ψ, ⟨?_, fun k M hM ↦ ?_⟩, fun a ↦ ?_⟩
  · change Φ₀ 1 + ω 1 • (1 - Φ₀ 1) = 1; rw [hω1, one_smul, add_sub_cancel]
  · have hdecomp : M.map Ψ = (M.map (⊤ : Submodule ℂ A).subtype).map Φ₀ +
        ((M.map (⊤ : Submodule ℂ A).subtype).map ω).map (fun z : ℂ ↦ z • K) := by ext i j; rfl
    rw [hdecomp]
    exact add_nonneg (Φ₀.map_cstarMatrix_nonneg' k _ hM)
      (Submodule.cstarMatrix_smul_nonneg (hω_cp k _ hM) hK_nonneg)
  · change ContinuousLinearMap.calkinStarAlgHom Ell2 (Φ₀ a + ω a • (1 - Φ₀ 1)) = σ a
    have hK_smul : ContinuousLinearMap.calkinStarAlgHom Ell2 (ω a • (1 - Φ₀ 1)) = 0 := by
      rw [show ω a • (1 - Φ₀ 1) = (ω a • (1 : Ell2 →L[ℂ] Ell2)) * (1 - Φ₀ 1) from by
        rw [smul_mul_assoc, one_mul], map_mul, hK_calkin, mul_zero]
    rw [map_add, hΦ₀_calkin a, hK_smul, add_zero]

private lemma separableSpace_stinespringSpace [SeparableSpace A]
    (Φ : A →CP (Ell2 →L[ℂ] Ell2)) : SeparableSpace Φ.StinespringSpace := by
  have _ : SeparableSpace Ell2 := ContinuousLinearMap.separableSpace_lp_nat
  obtain ⟨sA, hsA_cnt, hsA_dense⟩ := TopologicalSpace.exists_countable_dense A
  obtain ⟨sH, hsH_cnt, hsH_dense⟩ := TopologicalSpace.exists_countable_dense Ell2
  let gen : Set Φ.StinespringSpace :=
    (fun p : A × Ell2 ↦ Φ.toStinespringSpace (p.1 ⊗ₜ[ℂ] p.2)) '' (sA ×ˢ sH)
  have hgen_cnt : gen.Countable := (hsA_cnt.prod hsH_cnt).image _
  let D : Set Φ.StinespringSpace :=
    (fun l : List Φ.StinespringSpace ↦ l.sum) '' {l : List Φ.StinespringSpace | ∀ x ∈ l, x ∈ gen}
  have hD_cnt : D.Countable := by
    have _ : Countable gen := hgen_cnt.to_subtype
    refine (Set.countable_range (fun l : List gen ↦ (l.map Subtype.val).sum)).mono ?_
    rintro _ ⟨l, hl, rfl⟩
    have hpmap : ∀ (m : List Φ.StinespringSpace) (hm : ∀ x ∈ m, x ∈ gen),
        (m.pmap (fun x hx ↦ (⟨x, hx⟩ : gen)) hm).map Subtype.val = m := by
      intro m hm; induction m with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.pmap, List.map_cons]
        exact congrArg (List.cons hd) (ih fun x hx ↦ hm x (List.mem_cons_of_mem hd hx))
    exact ⟨l.pmap (fun x hx ↦ ⟨x, hx⟩) hl, congrArg List.sum (hpmap l hl)⟩
  have hcl_add : ∀ x ∈ closure D, ∀ y ∈ closure D, x + y ∈ closure D := fun x hx y hy ↦ by
    have hmem : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_add ⟨(x, y), hmem, rfl⟩)
    rintro _ ⟨⟨_, _⟩, ⟨⟨l₁, hl₁, rfl⟩, ⟨l₂, hl₂, rfl⟩⟩, rfl⟩
    exact ⟨l₁ ++ l₂, fun p hp ↦ (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), List.sum_append⟩
  have hgen_sub : ∀ a : A, ∀ ξ : Ell2, Φ.toStinespringSpace (a ⊗ₜ[ℂ] ξ) ∈ closure D := by
    intro a ξ; rw [Metric.mem_closure_iff]; intro ε hε
    let M := ‖Φ.stinespringOp‖ + 1
    have hM : 0 < M := by positivity
    let δ₁ := ε / (2 * M * (‖ξ‖ + 1))
    obtain ⟨a', ha', hda⟩ := Metric.mem_closure_iff.mp (hsA_dense a) δ₁ (by positivity)
    let δ₂ := ε / (2 * M * (‖a'‖ + 1))
    obtain ⟨ξ', hξ', hdξ⟩ := Metric.mem_closure_iff.mp (hsH_dense ξ) δ₂ (by positivity)
    refine ⟨Φ.toStinespringSpace (a' ⊗ₜ[ℂ] ξ'), ⟨[Φ.toStinespringSpace (a' ⊗ₜ[ℂ] ξ')],
      fun p hp ↦ by
        simp only [List.mem_singleton] at hp; rw [hp]; exact ⟨(a', ξ'), ⟨ha', hξ'⟩, rfl⟩,
      by simp⟩, ?_⟩
    rw [dist_eq_norm] at hda hdξ ⊢
    rw [← Φ.stinespringRep_apply_stinespringOp, ← Φ.stinespringRep_apply_stinespringOp,
      show Φ.stinespringRep a (Φ.stinespringOp ξ) - Φ.stinespringRep a' (Φ.stinespringOp ξ') =
        Φ.stinespringRep (a - a') (Φ.stinespringOp ξ) +
          Φ.stinespringRep a' (Φ.stinespringOp (ξ - ξ')) by simp [map_sub]]
    have hterm (b : A) (η : Ell2) (c₁ c₂ : ℝ) (hc₁ : ‖b‖ < c₁) (hc₂ : ‖η‖ < c₂)
        (hc₁p : 0 < c₁) (hc₂p : 0 < c₂) (heq : M * (c₁ * c₂) = ε / 2) :
        ‖Φ.stinespringRep b (Φ.stinespringOp η)‖ < ε / 2 := by
      have hb1 := ((Φ.stinespringRep b).le_opNorm _).trans (mul_le_mul
        (NonUnitalStarAlgHom.norm_apply_le _ _) (Φ.stinespringOp.le_opNorm η)
        (norm_nonneg _) (norm_nonneg _))
      have hle : ‖b‖ * (‖Φ.stinespringOp‖ * ‖η‖) ≤ M * (‖b‖ * ‖η‖) := by
        nlinarith [norm_nonneg b, norm_nonneg Φ.stinespringOp, norm_nonneg η]
      have hlt : M * (‖b‖ * ‖η‖) < M * (c₁ * c₂) :=
        mul_lt_mul_of_pos_left (mul_lt_mul' hc₁.le hc₂ (norm_nonneg η) hc₁p) hM
      linarith
    have h1 := hterm (a - a') ξ δ₁ (‖ξ‖ + 1) hda (lt_add_one _) (by positivity) (by positivity)
      (by dsimp only [δ₁]; field_simp [hM.ne', (show (0 : ℝ) < ‖ξ‖ + 1 by positivity).ne'])
    have h2 := hterm a' (ξ - ξ') (‖a'‖ + 1) δ₂ (lt_add_one _) hdξ (by positivity) (by positivity)
      (by dsimp only [δ₂]; field_simp [hM.ne', (show (0 : ℝ) < ‖a'‖ + 1 by positivity).ne'])
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨⟨D, hD_cnt, fun w ↦
    closure_minimal ?_ isClosed_closure (Φ.denseRange_toStinespringSpace w)⟩⟩
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul a ξ => exact hgen_sub a ξ
  | add _ _ hx hy => rw [map_add]; exact hcl_add _ hx _ hy

private lemma ring_diag_decomp {R : Type*} [Ring R] (T P : R) :
    T - (P * T * P + (1 - P) * T * (1 - P)) = (1 - P) * T * P + P * T * (1 - P) := by
  noncomm_ring

private lemma starRing_offDiag_adj {R : Type*} [Ring R] [StarRing R] {T P : R}
    (hP : star P = P) : star ((1 - P) * star T * P) = P * T * (1 - P) := by
  rw [star_mul, star_mul, hP, star_sub, star_one, hP, star_star]
  noncomm_ring

private lemma offDiag_isCompact_of_lift {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : Ell2 →L[ℂ] K) (hV_adj_V : V.adjoint ∘L V = 1)
    (Φ : A →CP (Ell2 →L[ℂ] Ell2)) (hcompress : ∀ a : A, V.adjoint ∘L (π a ∘L V) = Φ a)
    (σ : CStarExtension A)
    (hΦ_lift : ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Φ a) = σ a) (a : A) :
    IsCompactOperator ⇑((1 - V ∘L V.adjoint) * π a * (V ∘L V.adjoint)) := by
  let P : K →L[ℂ] K := V ∘L V.adjoint
  have hVaV : ∀ x : Ell2, V.adjoint (V x) = x := fun x ↦ DFunLike.congr_fun hV_adj_V x
  have hdiff_cpt : IsCompactOperator ⇑(Φ (star a * a) - Φ (star a) * Φ a) := by
    rw [← ContinuousLinearMap.calkinMk_eq_zero_iff, ← ContinuousLinearMap.calkinStarAlgHom_apply,
      map_sub, map_mul (ContinuousLinearMap.calkinStarAlgHom Ell2),
      hΦ_lift (star a * a), hΦ_lift (star a), hΦ_lift a, map_mul σ, sub_self]
  have hP_sa : P.adjoint = P := by simp [P, ContinuousLinearMap.adjoint_comp]
  have hP_idem : P * P = P := by
    ext z; change V (V.adjoint (V (V.adjoint z))) = V (V.adjoint z); rw [hVaV]
  have h1P_sa : (1 - P).adjoint = 1 - P := by
    rw [map_sub, hP_sa, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_idem]; abel
  let T : K →L[ℂ] K := (1 - P) * π a * P
  have hTT_eq : T.adjoint * T = V ∘L (Φ (star a * a) - Φ (star a) * Φ a) ∘L V.adjoint := by
    have hadj : T.adjoint * T = P * π (star a) * (1 - P) * π a * P := by
      dsimp only [T]
      rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, hP_sa, h1P_sa,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      calc P * π (star a) * (1 - P) * ((1 - P) * π a * P)
          = P * π (star a) * ((1 - P) * (1 - P)) * π a * P := by noncomm_ring
        _ = P * π (star a) * (1 - P) * π a * P := by rw [h1P_idem]
    rw [hadj]; ext z
    have h1 : P (π (star a) ((1 - P) (π a (P z)))) =
        V (V.adjoint (π (star a * a) (V (V.adjoint z))) -
          V.adjoint (π (star a) (V (V.adjoint (π a (V (V.adjoint z))))))) := by
      simp only [P, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub,
        map_mul, mul_apply_eq_comp]
    have hΦ : ∀ b : A, ∀ x : Ell2, V.adjoint (π b (V x)) = Φ b x := fun b x ↦
      DFunLike.congr_fun (hcompress b) x
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply, hΦ] using h1
  have hTT_cpt : IsCompactOperator ⇑(star T * T) := by
    rw [ContinuousLinearMap.star_eq_adjoint, hTT_eq]
    exact (hdiff_cpt.comp_clm V.adjoint).clm_comp V
  have hsq := ContinuousLinearMap.essentialNorm_star_mul_self T
  rw [ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator hTT_cpt] at hsq
  exact ContinuousLinearMap.essentialNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq.symm)

private lemma stinespring_conj_diag {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : K →L[ℂ] K) (V ι₂ : Ell2 →L[ℂ] K) (M : Submodule ℂ K) [M.HasOrthogonalProjection]
    (eM : Ell2 ≃ₗᵢ[ℂ] M) (eP : Mᗮ ≃ₗᵢ[ℂ] Ell2)
    (heM : ∀ x : Ell2, (eM x : K) = V x) (heP : ∀ y : Ell2, (eP.symm y : K) = ι₂ y)
    (hVaV : ∀ x : Ell2, V.adjoint (V x) = x) (hVι : ∀ y : Ell2, V.adjoint (ι₂ y) = 0)
    (hι₂_comp_adj : ι₂ ∘L ι₂.adjoint = 1 - V ∘L V.adjoint)
    (Φa : Ell2 →L[ℂ] Ell2) (hcomp : V.adjoint ∘L (T ∘L V) = Φa) :
    ((M.orthogonalDecomposition.trans (prodL2Congr eM.symm eP)).trans
        ell2SumEquiv).conjStarAlgEquiv
      ((V ∘L V.adjoint) * T * (V ∘L V.adjoint) +
        (1 - V ∘L V.adjoint) * T * (1 - V ∘L V.adjoint)) =
      opDirectSumHom (Φa, ι₂.adjoint ∘L T ∘L ι₂) := by
  let P : K →L[ℂ] K := V ∘L V.adjoint
  let U : K ≃ₗᵢ[ℂ] Ell2 :=
    (M.orthogonalDecomposition.trans (prodL2Congr eM.symm eP)).trans ell2SumEquiv
  let ψa : Ell2 →L[ℂ] Ell2 := ι₂.adjoint ∘L T ∘L ι₂
  refine ContinuousLinearMap.ext fun z ↦ ?_
  let x := (ell2SumEquiv.symm z).fst
  let y := (ell2SumEquiv.symm z).snd
  have hz : z = ell2SumEquiv (WithLp.toLp 2 (x, y)) := by
    rw [show WithLp.toLp 2 (x, y) = ell2SumEquiv.symm z from WithLp.ofLp_injective 2 rfl,
      ell2SumEquiv.apply_symm_apply]
  conv_lhs => rw [hz, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  conv_rhs => rw [hz, opDirectSumHom_apply_ell2SumEquiv, WithLp.toLp_fst, WithLp.toLp_snd]
  have hUsymm : U.symm (ell2SumEquiv (WithLp.toLp 2 (x, y))) = V x + ι₂ y := by
    change M.orthogonalDecomposition.symm ((prodL2Congr eM.symm eP).symm
      (ell2SumEquiv.symm (ell2SumEquiv (WithLp.toLp 2 (x, y))))) = V x + ι₂ y
    simp only [ell2SumEquiv.symm_apply_apply, prodL2Congr_symm_apply, LinearIsometryEquiv.symm_symm,
      Submodule.orthogonalDecomposition_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      heM x, heP y]
  rw [hUsymm]
  have hPV : P (V x) = V x := by change V (V.adjoint (V x)) = V x; rw [hVaV]
  have hPι : P (ι₂ y) = 0 := by change V (V.adjoint (ι₂ y)) = 0; rw [hVι, map_zero]
  have heval : (P * T * P + (1 - P) * T * (1 - P)) (V x + ι₂ y) = V (Φa x) + ι₂ (ψa y) := by
    have h1PV : (1 - P) (V x) = 0 := by simp [hPV]
    have h1Pι : (1 - P) (ι₂ y) = ι₂ y := by simp [hPι]
    simp only [add_apply, mul_apply_eq_comp, map_add, hPV, hPι, h1PV, h1Pι,
      add_zero, zero_add, map_zero]
    congr 1
    · change V (V.adjoint (T (V x))) = V (Φa x); rw [← hcomp]; rfl
    · change (1 - P) (T (ι₂ y)) = ι₂ (ι₂.adjoint (T (ι₂ y))); rw [← hι₂_comp_adj]; rfl
  rw [heval]
  have h1 : M.orthogonalDecomposition (V (Φa x) + ι₂ (ψa y)) =
      WithLp.toLp 2 (eM (Φa x), eP.symm (ψa y)) := by
    rw [← heM (Φa x), ← heP (ψa y)]
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · rw [WithLp.ofLp_fst, Submodule.fst_orthogonalDecomposition_apply, map_add,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (eP.symm (ψa y)).2, add_zero]
    · rw [WithLp.ofLp_snd, Submodule.snd_orthogonalDecomposition_apply, map_add,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          (Submodule.le_orthogonal_orthogonal M (eM (Φa x)).2),
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
  dsimp only [U]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, h1, prodL2Congr_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, eM.symm_apply_apply, eP.apply_symm_apply]

private lemma stinespring_tau_of_block [SeparableSpace A] [Nontrivial A] {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (ρ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2)) (ι₂ : Ell2 →L[ℂ] K)
    (hι₂_adj_comp : ι₂.adjoint ∘L ι₂ = 1) (Φ : A →CP (Ell2 →L[ℂ] Ell2))
    (σ : CStarExtension A)
    (hΦ_lift : ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Φ a) = σ a)
    (hρ_block : ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (ρ a) =
      ContinuousLinearMap.calkinStarAlgHom Ell2 (opDirectSumHom (Φ a, ι₂.adjoint ∘L π a ∘L ι₂)))
    (hψ_inj : ∀ a : A,
      ContinuousLinearMap.calkinStarAlgHom Ell2 (ι₂.adjoint ∘L π a ∘L ι₂) = 0 → a = 0) :
    ∃ y : ExtSemigroup A, ExtSemigroup.mk σ + y = 0 := by
  let ψ : A → (Ell2 →L[ℂ] Ell2) := fun a ↦ ι₂.adjoint ∘L π a ∘L ι₂
  let τHom : A →⋆ₐ[ℂ] ContinuousLinearMap.CalkinAlgebra ℂ Ell2 :=
    { toFun := fun a ↦ ContinuousLinearMap.calkinStarAlgHom Ell2 (ψ a)
      map_one' := by
        rw [show ψ 1 = 1 from by dsimp only [ψ]; rw [map_one,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hι₂_adj_comp], map_one]
      map_mul' := fun a b ↦ by
        have hmul := map_mul (ContinuousLinearMap.calkinStarAlgHom Ell2) (ρ a) (ρ b)
        rw [← map_mul ρ, hρ_block (a * b), hρ_block a, hρ_block b,
          ← calkinDirectSumHom_calkinStarAlgHom, ← calkinDirectSumHom_calkinStarAlgHom,
          ← calkinDirectSumHom_calkinStarAlgHom, ← map_mul calkinDirectSumHom] at hmul
        exact congrArg Prod.snd (calkinDirectSumHom_injective hmul)
      map_zero' := by rw [show ψ 0 = 0 from by simp [ψ], map_zero]
      map_add' := fun a b ↦ by
        rw [show ψ (a + b) = ψ a + ψ b from by
          dsimp only [ψ]; rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add],
          map_add]
      commutes' := fun c ↦ by
        rw [show ψ (algebraMap ℂ A c) = algebraMap ℂ _ c from by
          dsimp only [ψ]
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
            ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
            ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hι₂_adj_comp],
          AlgHomClass.commutes (ContinuousLinearMap.calkinStarAlgHom Ell2) c]
      map_star' := fun a ↦ by
        rw [show ψ (star a) = star (ψ a) from by dsimp only [ψ]; rw [map_star,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc], map_star] }
  exact ⟨ExtSemigroup.mk ⟨τHom, (injective_iff_map_eq_zero _).mpr hψ_inj⟩, by
    rw [ExtSemigroup.mk_add_mk]; exact ExtSemigroup.mk_eq_zero_of_isTrivial ⟨ρ, fun a ↦ by
      rw [hρ_block a, ← calkinDirectSumHom_calkinStarAlgHom, hΦ_lift a]; rfl⟩⟩

private lemma stinespring_complement_block {K₀ : Type*}
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (π₀ : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (V₀ : Ell2 →L[ℂ] K₀)
    (Φ : A →CP (Ell2 →L[ℂ] Ell2))
    (hcompress₀ : ∀ a : A, V₀.adjoint ∘L (π₀ a ∘L V₀) = Φ a) (σ : CStarExtension A)
    (hΦ_lift : ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Φ a) = σ a)
    (ρ₀ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2))
    (π : A →⋆ₐ[ℂ] (WithLp 2 (K₀ × Ell2) →L[ℂ] WithLp 2 (K₀ × Ell2)))
    (hπ : ∀ a : A, π a = ContinuousLinearMap.blockOp (π₀ a) 0 0 (ρ₀ a))
    (V ι₂ : Ell2 →L[ℂ] WithLp 2 (K₀ × Ell2))
    (hV : V = WithLp.inlL 2 ℂ K₀ Ell2 ∘L V₀)
    (hV_isom : Isometry V) (hVaV : ∀ x : Ell2, V.adjoint (V x) = x)
    (M : Submodule ℂ (WithLp 2 (K₀ × Ell2))) (hM : M = LinearMap.range V.toLinearMap)
    [M.HasOrthogonalProjection]
    (eM : Ell2 ≃ₗᵢ[ℂ] M) (heM : ∀ x : Ell2, (eM x : WithLp 2 (K₀ × Ell2)) = V x)
    (eP : Mᗮ ≃ₗᵢ[ℂ] Ell2) (hι₂ : ι₂ = Mᗮ.subtypeL ∘L eP.symm.toLinearIsometry.toContinuousLinearMap)
    (a : A) :
    ContinuousLinearMap.calkinStarAlgHom Ell2
      (((M.orthogonalDecomposition.trans (prodL2Congr eM.symm eP)).trans
        ell2SumEquiv).conjStarAlgEquiv (π a)) =
      ContinuousLinearMap.calkinStarAlgHom Ell2
        (opDirectSumHom (Φ a, ι₂.adjoint ∘L π a ∘L ι₂)) := by
  let K := WithLp 2 (K₀ × Ell2)
  have hV_adj_V : V.adjoint ∘L V = 1 :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self V).mp hV_isom
  have hcompress : ∀ b : A, V.adjoint ∘L (π b ∘L V) = Φ b := fun b ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hVa : V.adjoint = V₀.adjoint ∘L WithLp.fstL 2 ℂ K₀ Ell2 := by
      rw [hV, ContinuousLinearMap.adjoint_comp, WithLp.adjoint_inlL]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hVa, hπ b, hV]
    change V₀.adjoint (π₀ b (V₀ x) + 0) = Φ b x; rw [add_zero]
    exact DFunLike.congr_fun (hcompress₀ b) x
  let P : K →L[ℂ] K := V ∘L V.adjoint
  have hV_perp : ∀ w ∈ Mᗮ, V.adjoint w = 0 := fun w hw ↦ ext_inner_left ℂ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact (Submodule.mem_orthogonal M w).mp hw (V u) (hM ▸ ⟨u, rfl⟩)
  have hP_proj : P = M.starProjection := by
    ext z
    have hz : z = (M.orthogonalProjectionOnto z : K) + (Mᗮ.orthogonalProjectionOnto z : K) :=
      (M.starProjection_add_starProjection_orthogonal z).symm
    have hP_M : ∀ x : M, P x.1 = x.1 := fun x ↦ by
      obtain ⟨u, hu⟩ : ∃ u : Ell2, V u = x.1 := hM ▸ x.2
      rw [← hu]; change V (V.adjoint (V u)) = V u; rw [hVaV]
    conv_lhs => rw [hz]; rw [map_add, hP_M,
      show P (Mᗮ.orthogonalProjectionOnto z).1 = 0 from by
        change V (V.adjoint (Mᗮ.orthogonalProjectionOnto z).1) = 0
        rw [hV_perp _ (Mᗮ.orthogonalProjectionOnto z).2, map_zero], add_zero]
    rfl
  have hι₂_adj : ι₂.adjoint =
      eP.toLinearIsometry.toContinuousLinearMap ∘L Mᗮ.orthogonalProjectionOnto := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    rw [hι₂]
    change ⟪eP (Mᗮ.orthogonalProjectionOnto x), y⟫_ℂ = ⟪x, (eP.symm y : K)⟫_ℂ
    rw [eP.inner_map_eq_flip]; exact Mᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right (eP.symm y) x
  have hι₂_comp_adj : ι₂ ∘L ι₂.adjoint = 1 - P := by
    rw [hι₂_adj, hP_proj, hι₂]; refine ContinuousLinearMap.ext fun z ↦ ?_
    change (eP.symm (eP (Mᗮ.orthogonalProjectionOnto z)) : K) = z - M.starProjection z
    rw [eP.symm_apply_apply]
    exact eq_sub_of_add_eq' (M.starProjection_add_starProjection_orthogonal z)
  have hVι : ∀ y : Ell2, V.adjoint (ι₂ y) = 0 := fun y ↦ hV_perp _ (hι₂ ▸ (eP.symm y).2)
  have heP : ∀ y : Ell2, (eP.symm y : K) = ι₂ y := fun y ↦ by rw [hι₂]; rfl
  have hdiag_diff : IsCompactOperator ⇑(π a - (P * π a * P + (1 - P) * π a * (1 - P))) := by
    rw [ring_diag_decomp (π a) P]
    have hst : star ((1 - P) * π (star a) * P) = P * π a * (1 - P) := by
      rw [map_star]; exact starRing_offDiag_adj (by
        rw [ContinuousLinearMap.star_eq_adjoint]; simp [P, ContinuousLinearMap.adjoint_comp])
    exact (offDiag_isCompact_of_lift π V hV_adj_V Φ hcompress σ hΦ_lift a).add
      (hst ▸ (offDiag_isCompact_of_lift π V hV_adj_V Φ hcompress σ hΦ_lift (star a)).star)
  rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinStarAlgHom_apply,
    ContinuousLinearMap.calkinMk_eq_iff, ← stinespring_conj_diag (π a) V ι₂ M eM eP
      heM heP hVaV hVι hι₂_comp_adj (Φ a) (hcompress a), ← map_sub]
  exact hdiag_diff.conjStarAlgEquiv
    ((M.orthogonalDecomposition.trans (prodL2Congr eM.symm eP)).trans ell2SumEquiv)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma stinespring_complement_inj {K₀ : Type*}
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (π₀ : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (ρ₀ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2))
    (hρ₀_inj : Function.Injective ((ContinuousLinearMap.calkinStarAlgHom Ell2).comp ρ₀))
    (π : A →⋆ₐ[ℂ] (WithLp 2 (K₀ × Ell2) →L[ℂ] WithLp 2 (K₀ × Ell2)))
    (hπ : ∀ a : A, π a = ContinuousLinearMap.blockOp (π₀ a) 0 0 (ρ₀ a))
    (M : Submodule ℂ (WithLp 2 (K₀ × Ell2))) [M.HasOrthogonalProjection]
    (hMperp_sub : ∀ y : Ell2, WithLp.inrL 2 ℂ K₀ Ell2 y ∈ Mᗮ)
    (eP : Mᗮ ≃ₗᵢ[ℂ] Ell2) (ι₂ : Ell2 →L[ℂ] WithLp 2 (K₀ × Ell2))
    (hι₂ : ι₂ = Mᗮ.subtypeL ∘L eP.symm.toLinearIsometry.toContinuousLinearMap)
    (a : A) (ha : ContinuousLinearMap.calkinStarAlgHom Ell2 (ι₂.adjoint ∘L π a ∘L ι₂) = 0) :
    a = 0 := by
  rw [ContinuousLinearMap.calkinStarAlgHom_apply, ContinuousLinearMap.calkinMk_eq_zero_iff] at ha
  let j : Ell2 →L[ℂ] Ell2 := eP.toLinearIsometry.toContinuousLinearMap ∘L
    (Mᗮ.orthogonalProjectionOnto ∘L WithLp.inrL 2 ℂ K₀ Ell2)
  have hj_eq (y : Ell2) : ι₂ (j y) = WithLp.inrL 2 ℂ K₀ Ell2 y := by
    rw [hι₂]
    change (eP.symm (eP (Mᗮ.orthogonalProjectionOnto (WithLp.inrL 2 ℂ K₀ Ell2 y))) :
      WithLp 2 (K₀ × Ell2)) = _
    rw [eP.symm_apply_apply]; exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hMperp_sub y⟩)
  have hj_adj (w : WithLp 2 (K₀ × Ell2)) :
      j.adjoint (ι₂.adjoint w) = WithLp.sndL 2 ℂ K₀ Ell2 w :=
    ext_inner_right ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hj_eq y]
      change ⟪w, WithLp.toLp 2 ((0 : K₀), y)⟫_ℂ = ⟪w.snd, y⟫_ℂ
      rw [WithLp.prod_inner_apply]; simp
  have hρ₀_eq : ρ₀ a = j.adjoint ∘L ((ι₂.adjoint ∘L π a ∘L ι₂) ∘L j) := by
    have hcomp : j.adjoint ∘L ((ι₂.adjoint ∘L π a ∘L ι₂) ∘L j) =
        WithLp.sndL 2 ℂ K₀ Ell2 ∘L π a ∘L WithLp.inrL 2 ℂ K₀ Ell2 := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      change j.adjoint (ι₂.adjoint (π a (ι₂ (j y)))) = _
      rw [hj_adj, hj_eq]; rfl
    rw [hcomp]
    change ρ₀ a = (π a).blockEntry22
    rw [hπ a, ContinuousLinearMap.blockEntry22_blockOp]
  have h0 : (ContinuousLinearMap.calkinStarAlgHom Ell2).comp ρ₀ a = 0 := by
    rw [StarAlgHom.comp_apply, ContinuousLinearMap.calkinStarAlgHom_apply,
      ContinuousLinearMap.calkinMk_eq_zero_iff, hρ₀_eq]
    exact (ha.comp_clm j).clm_comp j.adjoint
  exact hρ₀_inj (h0.trans (map_zero ((ContinuousLinearMap.calkinStarAlgHom Ell2).comp ρ₀)).symm)

private lemma stinespring_complement_split [SeparableSpace A] [Nontrivial A] {K₀ : Type*}
    [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀] [SeparableSpace K₀]
    (π₀ : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (V₀ : Ell2 →L[ℂ] K₀) (hV₀_isom : Isometry V₀)
    (Φ : A →CP (Ell2 →L[ℂ] Ell2))
    (hcompress₀ : ∀ a : A, V₀.adjoint ∘L (π₀ a ∘L V₀) = Φ a) (σ : CStarExtension A)
    (hΦ_lift : ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Φ a) = σ a)
    (ρ₀ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2))
    (hρ₀_inj : Function.Injective ((ContinuousLinearMap.calkinStarAlgHom Ell2).comp ρ₀)) :
    ∃ y : ExtSemigroup A, ExtSemigroup.mk σ + y = 0 := by
  let K := WithLp 2 (K₀ × Ell2)
  have _ : SeparableSpace Ell2 := ContinuousLinearMap.separableSpace_lp_nat
  have _ : SeparableSpace K :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ K₀ Ell2).symm.surjective.denseRange.separableSpace
      (WithLp.prodContinuousLinearEquiv 2 ℂ K₀ Ell2).symm.continuous
  let π : A →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun a ↦ ContinuousLinearMap.blockOp (π₀ a) 0 0 (ρ₀ a)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [ContinuousLinearMap.mul_def]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [map_add, map_add, ← ContinuousLinearMap.blockOp_add]; simp
      commutes' := fun c ↦ by
        change ContinuousLinearMap.blockOp (π₀ (algebraMap ℂ A c)) 0 0 (ρ₀ (algebraMap ℂ A c)) =
          algebraMap ℂ _ c
        rw [AlgHomClass.commutes π₀ c, AlgHomClass.commutes ρ₀ c]
        simp_rw [Algebra.algebraMap_eq_smul_one]
        rw [← ContinuousLinearMap.blockOp_one, ← ContinuousLinearMap.blockOp_smul,
          smul_zero, smul_zero]
      map_star' := fun a ↦ by
        simp only [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_blockOp, map_zero] }
  let V : Ell2 →L[ℂ] K := WithLp.inlL 2 ℂ K₀ Ell2 ∘L V₀
  have hV_isom : Isometry V := (WithLp.inlLi 2 ℂ K₀ Ell2).isometry.comp hV₀_isom
  have hVaV : ∀ x : Ell2, V.adjoint (V x) = x := fun x ↦ DFunLike.congr_fun
    ((ContinuousLinearMap.isometry_iff_adjoint_comp_self V).mp hV_isom) x
  let M : Submodule ℂ K := LinearMap.range V.toLinearMap
  have _ : CompleteSpace M := hV_isom.isClosedEmbedding.isClosed_range.completeSpace_coe
  have _ : M.HasOrthogonalProjection := inferInstance
  let eM : Ell2 ≃ₗᵢ[ℂ] M :=
    { toFun := fun x ↦ ⟨V x, ⟨x, rfl⟩⟩
      invFun := fun y ↦ V.adjoint y.1
      left_inv := hVaV
      right_inv := fun ⟨_, x, rfl⟩ ↦ Subtype.ext (by change V (V.adjoint (V x)) = V x; rw [hVaV])
      map_add' := fun _ _ ↦ Subtype.ext (map_add V _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul V _ _)
      norm_map' := fun x ↦ hV_isom.norm_map_of_map_zero (map_zero V) x }
  have hMperp_sub : ∀ y : Ell2, WithLp.inrL 2 ℂ K₀ Ell2 y ∈ Mᗮ := fun y ↦ by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨x, rfl⟩
    change ⟪WithLp.toLp 2 (V₀ x, (0 : Ell2)), WithLp.toLp 2 ((0 : K₀), y)⟫_ℂ = 0; simp
  have hMperp_inf : ¬ FiniteDimensional ℂ Mᗮ := fun _ ↦ by
    let j : Ell2 →ₗ[ℂ] Mᗮ :=
      { toFun := fun y ↦ ⟨WithLp.inrL 2 ℂ K₀ Ell2 y, hMperp_sub y⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    exact ContinuousLinearMap.not_finiteDimensional_lp_nat <| Module.Finite.of_injective j
      fun _ _ h ↦ by simpa [j] using congrArg (fun z : Mᗮ ↦ z.1.snd) h
  have _ : SeparableSpace Mᗮ := by
    have _ : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
    infer_instance
  obtain ⟨eP⟩ := ContinuousLinearMap.exists_linearIsometryEquiv_l2 Mᗮ hMperp_inf
  let U : K ≃ₗᵢ[ℂ] Ell2 :=
    (M.orthogonalDecomposition.trans (prodL2Congr eM.symm eP)).trans ell2SumEquiv
  let ρ : A →⋆ₐ[ℂ] (Ell2 →L[ℂ] Ell2) := U.conjStarAlgEquiv.toStarAlgHom.comp π
  let ι₂ : Ell2 →L[ℂ] K := Mᗮ.subtypeL ∘L eP.symm.toLinearIsometry.toContinuousLinearMap
  have hι₂_adj_comp : ι₂.adjoint ∘L ι₂ = 1 := by
    have hι₂_adj : ι₂.adjoint =
        eP.toLinearIsometry.toContinuousLinearMap ∘L Mᗮ.orthogonalProjectionOnto := by
      refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
      change ⟪eP (Mᗮ.orthogonalProjectionOnto x), y⟫_ℂ = ⟪x, (eP.symm y : K)⟫_ℂ
      rw [eP.inner_map_eq_flip]
      exact Mᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right (eP.symm y) x
    rw [hι₂_adj]; refine ContinuousLinearMap.ext fun x ↦ ?_
    change eP (Mᗮ.orthogonalProjectionOnto (eP.symm x : K)) = x
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (eP.symm x), eP.apply_symm_apply]
  exact stinespring_tau_of_block π ρ ι₂ hι₂_adj_comp Φ σ hΦ_lift
    (stinespring_complement_block π₀ V₀ Φ hcompress₀ σ hΦ_lift ρ₀ π (fun _ ↦ rfl) V ι₂
      rfl hV_isom hVaV M rfl eM (fun _ ↦ rfl) eP rfl)
    (stinespring_complement_inj π₀ ρ₀ hρ₀_inj π (fun _ ↦ rfl) M hMperp_sub eP ι₂ rfl)

/-- **Arveson's Invertibility Theorem (converse direction, 1977 p. 353)**: if a BDF extension
`σ : CStarExtension A` admits a unital completely positive lift
`Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2)` modulo the compact operators, then `mk σ` is
invertible in `ExtSemigroup A`. -/
theorem CStarExtension.isInvertible_of_exists_ucp_lift [SeparableSpace A] [Nontrivial A]
    (σ : CStarExtension A)
    (hΨ : ∃ Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2),
      (⊤ : Submodule ℂ A).IsUCPOn PaperLib.Submodule.isOperatorSystem_top Ψ ∧
      ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Ψ ⟨a, Submodule.mem_top⟩) = σ a) :
    ∃ y : ExtSemigroup A, ExtSemigroup.mk σ + y = 0 := by
  obtain ⟨Ψ, hΨ_ucp, hΨ_lift⟩ := hΨ
  let Φ : A →CP (Ell2 →L[ℂ] Ell2) := toCompletelyPositiveMapOfTop hΨ_ucp.isCompletelyPositiveOn
  have _ : SeparableSpace Φ.StinespringSpace := separableSpace_stinespringSpace Φ
  obtain ⟨ρ₀, -, hρ₀_inj⟩ := exists_faithful_rep_ell2_calkin_injective (A := A)
  exact stinespring_complement_split Φ.stinespringRep Φ.stinespringOp
    (Φ.isometry_stinespringOp_iff.mpr hΨ_ucp.map_one) Φ
    Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp σ hΨ_lift ρ₀ hρ₀_inj

/-- **Arveson's Invertibility Theorem (1977, p. 353)**: for a separable nontrivial unital
$C^*$-algebra `A`, a BDF extension `σ : CStarExtension A` is invertible in `ExtSemigroup A` if and
only if it admits a unital completely positive lift to `Ell2 →L[ℂ] Ell2` modulo compacts. -/
theorem CStarExtension.isInvertible_iff_exists_ucp_lift [SeparableSpace A] [Nontrivial A]
    (σ : CStarExtension A) :
    (∃ y : ExtSemigroup A, ExtSemigroup.mk σ + y = 0) ↔
      ∃ Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2),
        (⊤ : Submodule ℂ A).IsUCPOn PaperLib.Submodule.isOperatorSystem_top Ψ ∧
        ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Ψ ⟨a, Submodule.mem_top⟩) = σ a :=
  ⟨σ.exists_ucp_lift_of_isInvertible, σ.isInvertible_of_exists_ucp_lift⟩

/-- `ExtSemigroup A` is a group if and only if every BDF extension of `A` admits a unital
completely positive lift into $\mathcal{B}(\ell^2(\mathbb{N}))$. -/
theorem ExtSemigroup.isGroup_iff_forall_exists_ucp_lift [SeparableSpace A] [Nontrivial A] :
    ExtSemigroup.IsGroup A ↔
      ∀ σ : CStarExtension A,
        ∃ Ψ : (⊤ : Submodule ℂ A) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2),
          (⊤ : Submodule ℂ A).IsUCPOn PaperLib.Submodule.isOperatorSystem_top Ψ ∧
          ∀ a : A, ContinuousLinearMap.calkinStarAlgHom Ell2 (Ψ ⟨a, Submodule.mem_top⟩) = σ a := by
  rw [ExtSemigroup.isGroup_iff]
  refine ⟨fun h σ ↦ (σ.isInvertible_iff_exists_ucp_lift).mp (h (ExtSemigroup.mk σ)),
    fun h x ↦ ?_⟩
  induction x using ExtSemigroup.ind with | _ σ =>
  exact (σ.isInvertible_iff_exists_ucp_lift).mpr (h σ)

/-- Positive witness: `ExtSemigroup ℂ` is a group (every extension of `ℂ` lifts trivially via
`z ↦ z • 1`). -/
theorem ExtSemigroup.isGroup_complex : ExtSemigroup.IsGroup ℂ := by
  rw [ExtSemigroup.isGroup_iff_forall_exists_ucp_lift]
  intro σ
  let Ψ : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] (Ell2 →L[ℂ] Ell2) :=
    { toFun := fun z ↦ (z : ℂ) • (1 : Ell2 →L[ℂ] Ell2)
      map_add' := fun z w ↦ add_smul (z : ℂ) (w : ℂ) _
      map_smul' := fun c z ↦ mul_smul c (z : ℂ) (1 : Ell2 →L[ℂ] Ell2) }
  refine ⟨Ψ, ⟨by simp [Ψ], fun k M hM ↦ ?_⟩, fun z ↦ ?_⟩
  · have heq : M.map Ψ = (M.map (⊤ : Submodule ℂ ℂ).subtype).map
        (fun c : ℂ ↦ c • (1 : Ell2 →L[ℂ] Ell2)) := by ext i j; rfl
    rw [heq]; exact Submodule.cstarMatrix_smul_nonneg hM zero_le_one
  · change ContinuousLinearMap.calkinStarAlgHom Ell2 (z • (1 : Ell2 →L[ℂ] Ell2)) = σ z
    rw [map_smul, map_one, show σ z = σ (z • (1 : ℂ)) from by rw [smul_eq_mul, mul_one],
      map_smul, map_one]

end ArvesonInvertibility

end CStarAlgebra

end
