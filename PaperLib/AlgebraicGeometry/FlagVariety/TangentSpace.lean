/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Grassmannian.Tangent

import PaperLib.AlgebraicGeometry.Grassmannian.Descent
import PaperLib.AlgebraicGeometry.Grassmannian.Duality
import Mathlib.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.Dual.Rank

/-!
# Infinitesimal Deformations and Zariski Tangent Spaces of Partial Flag Schemes

First-order deformation theory and parabolic Zariski tangent spaces for multi-step quotient flags
`(F₀, …, F_{r-1}) ∈ ∏_t G(k t, A ⊗[R] M; A)` (`i ≤ j → Fᵢ ≤ Fⱼ`) along `TrivSqZeroExt A I` and
`DualNumber A`:

1. Two-step square-zero lift nestedness (`squareZeroLift_le_iff`), parabolic compatibility
   (`IsFlagTangentCompatible`, `flagSquareZeroTangentSubmodule`, `flagTangentSubmodule`), and
   adjacent-step reduction (`mem_flagTangentSubmodule_iff_succ`).
2. Multi-step fiber bijections (`flagSquareZeroFiberEquiv`, `flagDualNumberFiberEquiv`) with zero
   sections and base-change naturality (`flagDualNumberFiberEquiv_naturality`).
3. Nested complement splitting (`exists_isCompl_comap_of_le`, `flagTangentSplitEquiv`), finite
   projectivity (`instFiniteFlagTangentSubmodule`, `instProjectiveFlagTangentSubmodule`), and stalk
   rank `(n - k 0) * k 0 + ∑ t, (k t.castSucc - k t.succ) * k t.succ` (`n.choose 2` for complete
   flags via `rankAtStalk_completeFlagTangent`).
4. Integral witnesses on `Fin 3 → ℤ` (`intCompleteFlag3`, nontrivial dual-number deformation, and
   compatibility failure).

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.FlagVariety.IsFlagTangentCompatible`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagSquareZeroTangentSubmodule`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagTangentSubmodule`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagTangentLinearEquivSquareZeroSelf`
- `PaperLib.AlgebraicGeometry.FlagVariety.flagSquareZeroFiberEquiv`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagDualNumberFiberEquiv`
- `PaperLib.AlgebraicGeometry.FlagVariety.flagTangentSplitEquiv`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagTangentSubmoduleOneEquiv`,
  `PaperLib.AlgebraicGeometry.FlagVariety.intCompleteFlag3`

## Main results

- `PaperLib.AlgebraicGeometry.FlagVariety.squareZeroLift_le_iff`,
  `PaperLib.AlgebraicGeometry.FlagVariety.squareZeroLift_le_iff_of_le`,
  `PaperLib.AlgebraicGeometry.FlagVariety.dualNumberFiberEquiv_le_iff`
- `PaperLib.AlgebraicGeometry.FlagVariety.mem_flagTangentSubmodule_iff_succ`,
  `PaperLib.AlgebraicGeometry.FlagVariety.flagDualNumberFiberEquiv_naturality`
- `PaperLib.AlgebraicGeometry.FlagVariety.exists_isCompl_comap_of_le`,
  `PaperLib.AlgebraicGeometry.FlagVariety.rankAtStalk_flagTangentSubmodule`,
  `PaperLib.AlgebraicGeometry.FlagVariety.rankAtStalk_completeFlagTangent`
- `PaperLib.AlgebraicGeometry.FlagVariety.exists_nontrivial_flagDualNumber_deformation_int`,
  `PaperLib.AlgebraicGeometry.FlagVariety.exists_not_isFlagTangentCompatible_int`

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. I,
  §9.7, ISBN 978-3-540-05113-8.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II,
  Section 8, ISBN 0-387-90244-9, MR463157.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Sections 2, 25, doi:10.1017/cbo9781139171762, ISBN 9781139171762.

## Tags

flag scheme, Grassmannian, Zariski tangent space, square-zero extension, dual numbers
-/

public section

universe u v w

namespace PaperLib.AlgebraicGeometry.FlagVariety

open TensorProduct hiding map
open _root_.Module.Grassmannian
open PaperLib.Module.Grassmannian

/-! ### 1. Two-step square-zero lift nestedness -/

section TwoStepSquareZero

private lemma lTensor_factor_comp_mkQ {A P I : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    [AddCommGroup I] [Module A I] {S₁ S₂ : Submodule A P} (h : S₁ ≤ S₂) (u : I ⊗[A] P) :
    (Submodule.factor h).lTensor I (S₁.mkQ.lTensor I u) = S₂.mkQ.lTensor I u := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.factor_comp_mk]

private lemma factor_self_comp {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    {S : Submodule A P} (h : S ≤ S) (φ : S →ₗ[A] P ⧸ S) :
    Submodule.factor h ∘ₗ φ = φ ∘ₗ Submodule.inclusion h := by
  ext x
  obtain ⟨p, hp⟩ := S.mkQ_surjective (φ x)
  simp only [LinearMap.comp_apply, Submodule.inclusion_apply]
  rw [← hp, Submodule.factor_mk]

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A I : Type w} [CommRing A] [Algebra R A] [AddCommGroup I] [Module R I]
  [Module A I] [IsScalarTower R A I]
  [Module Aᵐᵒᵖ I] [IsCentralScalar A I] [IsScalarTower R Aᵐᵒᵖ I]

/-- `(squareZeroLift N₁ θ₁).toSubmodule ≤ (squareZeroLift N₂ θ₂).toSubmodule` holds iff
`N₁.toSubmodule ≤ N₂.toSubmodule` and `(Submodule.factor h).lTensor I ∘ₗ θ₁ = θ₂ ∘ₗ inclusion h`. -/
theorem squareZeroLift_le_iff {k₁ k₂ : ℕ} (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A))
    (θ₁ : N₁.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N₁.toSubmodule))
    (θ₂ : N₂.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N₂.toSubmodule)) :
    (squareZeroLift N₁ θ₁).toSubmodule ≤ (squareZeroLift N₂ θ₂).toSubmodule ↔
      ∃ h : N₁.toSubmodule ≤ N₂.toSubmodule,
        (Submodule.factor h).lTensor I ∘ₗ θ₁ = θ₂ ∘ₗ Submodule.inclusion h := by
  refine ⟨fun hle ↦ ?_, fun ⟨h, hcomp⟩ z hz ↦ ?_⟩
  · -- Step 1: lift each `x : N₁` into `squareZeroLift N₁ θ₁ ⊆ squareZeroLift N₂ θ₂`
    have hmem₂ (x : N₁.toSubmodule) : ∃ w : I ⊗[A] (A ⊗[R] M),
        N₁.toSubmodule.mkQ.lTensor I w = θ₁ x ∧
          (trivSqZeroExtTensorEquiv R M A I).symm (x.1, w) ∈
            (squareZeroLift N₂ θ₂).toSubmodule := by
      obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective I N₁.toSubmodule.mkQ_surjective (θ₁ x)
      refine ⟨w, hw, hle ?_⟩
      rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff,
        LinearEquiv.apply_symm_apply]
      exact ⟨x.2, hw⟩
    have hsub : N₁.toSubmodule ≤ N₂.toSubmodule := fun p hp ↦ by
      obtain ⟨_, _, hz₂⟩ := hmem₂ ⟨p, hp⟩
      rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff,
        LinearEquiv.apply_symm_apply] at hz₂
      exact hz₂.1
    refine ⟨hsub, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨w, hw, hz₂⟩ := hmem₂ x
    rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff,
      LinearEquiv.apply_symm_apply] at hz₂
    simp only [LinearMap.comp_apply, Submodule.inclusion_apply]
    rw [← hw, lTensor_factor_comp_mkQ hsub w, hz₂.2]
  · -- Step 2: deduce lift containment from inclusion and compatibility
    rw [toSubmodule_squareZeroLift, mem_squareZeroLiftSubmodule_iff] at hz ⊢
    rcases hz with ⟨hz₁, hz₂⟩
    refine ⟨h hz₁, ?_⟩
    have hθ := LinearMap.congr_fun hcomp ⟨(trivSqZeroExtTensorEquiv R M A I z).1, hz₁⟩
    simp only [LinearMap.comp_apply, Submodule.inclusion_apply] at hθ
    rw [← lTensor_factor_comp_mkQ h, hz₂, hθ]

/-- Given `h : N₁.toSubmodule ≤ N₂.toSubmodule`, the lifted square-zero submodules satisfy
`squareZeroLiftSubmodule N₁ θ₁ ≤ squareZeroLiftSubmodule N₂ θ₂` iff
`(Submodule.factor h).lTensor I ∘ₗ θ₁ = θ₂ ∘ₗ Submodule.inclusion h`. -/
@[simp, grind =] theorem squareZeroLiftSubmodule_le_iff_of_le {k₁ k₂ : ℕ} {N₁ : G(k₁, A ⊗[R] M; A)}
    {N₂ : G(k₂, A ⊗[R] M; A)} (h : N₁.toSubmodule ≤ N₂.toSubmodule)
    (θ₁ : N₁.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N₁.toSubmodule))
    (θ₂ : N₂.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N₂.toSubmodule)) :
    squareZeroLiftSubmodule N₁ θ₁ ≤ squareZeroLiftSubmodule N₂ θ₂ ↔
      (Submodule.factor h).lTensor I ∘ₗ θ₁ = θ₂ ∘ₗ Submodule.inclusion h := by
  rw [← toSubmodule_squareZeroLift, ← toSubmodule_squareZeroLift, squareZeroLift_le_iff]
  exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨h, hc⟩⟩

/-- When `h : N₁.toSubmodule ≤ N₂.toSubmodule` holds, nestedness of square-zero lifts is
equivalent to `(Submodule.factor h).lTensor I ∘ₗ θ₁ = θ₂ ∘ₗ Submodule.inclusion h`. -/
@[grind =] theorem squareZeroLift_le_iff_of_le {k₁ k₂ : ℕ} {N₁ : G(k₁, A ⊗[R] M; A)}
    {N₂ : G(k₂, A ⊗[R] M; A)} (h : N₁.toSubmodule ≤ N₂.toSubmodule)
    (θ₁ : N₁.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N₁.toSubmodule))
    (θ₂ : N₂.toSubmodule →ₗ[A] I ⊗[A] ((A ⊗[R] M) ⧸ N₂.toSubmodule)) :
    (squareZeroLift N₁ θ₁).toSubmodule ≤ (squareZeroLift N₂ θ₂).toSubmodule ↔
      (Submodule.factor h).lTensor I ∘ₗ θ₁ = θ₂ ∘ₗ Submodule.inclusion h := by
  rw [toSubmodule_squareZeroLift, toSubmodule_squareZeroLift,
    squareZeroLiftSubmodule_le_iff_of_le h]

end TwoStepSquareZero

section TwoStepDualNumber

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A : Type w} [CommRing A] [Algebra R A]

/-- Dual-number specialization of `squareZeroLift_le_iff` along `dualNumberFiberEquiv`. -/
theorem dualNumberFiberEquiv_le_iff {k₁ k₂ : ℕ} (N₁ : G(k₁, A ⊗[R] M; A))
    (N₂ : G(k₂, A ⊗[R] M; A)) (ϑ₁ : N₁.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N₁.toSubmodule)
    (ϑ₂ : N₂.toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ N₂.toSubmodule) :
    (dualNumberFiberEquiv N₁ ϑ₁).1.toSubmodule ≤ (dualNumberFiberEquiv N₂ ϑ₂).1.toSubmodule ↔
      ∃ h : N₁.toSubmodule ≤ N₂.toSubmodule,
        Submodule.factor h ∘ₗ ϑ₁ = ϑ₂ ∘ₗ Submodule.inclusion h := by
  rw [dualNumberFiberEquiv_apply, dualNumberFiberEquiv_apply, squareZeroLift_le_iff]
  refine exists_congr fun h ↦ ?_
  have hlid : (Submodule.factor h).lTensor A ∘ₗ (TensorProduct.lid A _).symm.toLinearMap =
      (TensorProduct.lid A _).symm.toLinearMap ∘ₗ Submodule.factor h := by ext; simp
  rw [← LinearMap.comp_assoc, hlid, LinearMap.comp_assoc, LinearMap.comp_assoc]
  exact ⟨fun hc ↦ LinearMap.ext fun x ↦ (TensorProduct.lid A _).symm.injective
      (LinearMap.congr_fun hc x), fun hc ↦ by rw [hc]⟩

end TwoStepDualNumber

/-! ### 2. Parabolic tangent compatibility modules and adjacent-step reduction -/

section ParabolicSubmodules

variable {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]

/-- Parabolic filtration compatibility of `θ : ∀ t, F t →ₗ[A] I ⊗[A] (P ⧸ F t)` along a nested
`r`-step quotient flag `F`: for all `i ≤ j`, `(id_I ⊗ π_{i, j}) ∘ θ i = θ j ∘ ι_{i, j}`. -/
def IsFlagTangentCompatible {r : ℕ} {k : Fin r → ℕ} {I : Type*} [AddCommGroup I] [Module A I]
    {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (θ : ∀ t : Fin r, (F t).toSubmodule →ₗ[A] I ⊗[A] (P ⧸ (F t).toSubmodule)) : Prop :=
  ∀ ⦃i j : Fin r⦄ (hij : i ≤ j),
    (Submodule.factor (hF hij)).lTensor I ∘ₗ θ i = θ j ∘ₗ Submodule.inclusion (hF hij)

/-- Definitional unfolding of `IsFlagTangentCompatible`. -/
theorem isFlagTangentCompatible_def {r : ℕ} {k : Fin r → ℕ} {I : Type*} [AddCommGroup I]
    [Module A I] {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (θ : ∀ t : Fin r, (F t).toSubmodule →ₗ[A] I ⊗[A] (P ⧸ (F t).toSubmodule)) :
    IsFlagTangentCompatible hF θ = ∀ ⦃i j : Fin r⦄ (hij : i ≤ j),
      (Submodule.factor (hF hij)).lTensor I ∘ₗ θ i = θ j ∘ₗ Submodule.inclusion (hF hij) := by rfl

/-- Characterization of `IsFlagTangentCompatible hF θ` as the family of compatibility equations
for all `i ≤ j`. -/
@[grind =] theorem isFlagTangentCompatible_iff {r : ℕ} {k : Fin r → ℕ} {I : Type*}
    [AddCommGroup I] [Module A I] {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {θ : ∀ t : Fin r, (F t).toSubmodule →ₗ[A] I ⊗[A] (P ⧸ (F t).toSubmodule)} :
    IsFlagTangentCompatible hF θ ↔ ∀ ⦃i j : Fin r⦄ (hij : i ≤ j),
      (Submodule.factor (hF hij)).lTensor I ∘ₗ θ i = θ j ∘ₗ Submodule.inclusion (hF hij) := Iff.rfl

/-- The parabolic square-zero tangent `A`-submodule `Tang_A(F; I)` of flag-compatible tuples
`θ ∈ ∏_t Hom_A(F t, I ⊗[A] (P ⧸ F t))`. -/
def flagSquareZeroTangentSubmodule (I : Type*) [AddCommGroup I] [Module A I]
    {r : ℕ} {k : Fin r → ℕ} {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    Submodule A (∀ t : Fin r, (F t).toSubmodule →ₗ[A] I ⊗[A] (P ⧸ (F t).toSubmodule)) where
  carrier := {θ | IsFlagTangentCompatible hF θ}
  add_mem' h₁ h₂ _ _ hij := by simp [LinearMap.comp_add, LinearMap.add_comp, h₁ hij, h₂ hij]
  zero_mem' _ _ _ := by simp
  smul_mem' _ _ hθ _ _ hij := by simp [LinearMap.comp_smul, LinearMap.smul_comp, hθ hij]

/-- Definitional unfolding of the carrier of `flagSquareZeroTangentSubmodule I hF`. -/
theorem flagSquareZeroTangentSubmodule_def (I : Type*) [AddCommGroup I] [Module A I]
    {r : ℕ} {k : Fin r → ℕ} {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    SetLike.coe (flagSquareZeroTangentSubmodule I hF) = {θ | IsFlagTangentCompatible hF θ} := by rfl

/-- Membership in `flagSquareZeroTangentSubmodule I hF` is equivalent to
`IsFlagTangentCompatible hF`. -/
@[simp, grind =] theorem mem_flagSquareZeroTangentSubmodule_iff {I : Type*} [AddCommGroup I]
    [Module A I] {r : ℕ} {k : Fin r → ℕ} {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {θ : ∀ t : Fin r, (F t).toSubmodule →ₗ[A] I ⊗[A] (P ⧸ (F t).toSubmodule)} :
    θ ∈ flagSquareZeroTangentSubmodule I hF ↔ IsFlagTangentCompatible hF θ := Iff.rfl

/-- The parabolic Zariski tangent `A`-submodule `T_A(F)` of a nested `r`-step quotient flag `F`,
consisting of all tuples `ϑ ∈ ∏_t Hom_A(F t, P ⧸ F t)` satisfying
`Submodule.factor (hF hij) ∘ₗ ϑ i = ϑ j ∘ₗ Submodule.inclusion (hF hij)` for all `i ≤ j`. -/
def flagTangentSubmodule {r : ℕ} {k : Fin r → ℕ} {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    Submodule A (∀ t : Fin r, (F t).toSubmodule →ₗ[A] P ⧸ (F t).toSubmodule) where
  carrier := {ϑ | ∀ ⦃i j : Fin r⦄ (hij : i ≤ j),
    Submodule.factor (hF hij) ∘ₗ ϑ i = ϑ j ∘ₗ Submodule.inclusion (hF hij)}
  add_mem' h₁ h₂ _ _ hij := by simp [LinearMap.comp_add, LinearMap.add_comp, h₁ hij, h₂ hij]
  zero_mem' _ _ _ := by simp
  smul_mem' _ _ hϑ _ _ hij := by simp [LinearMap.comp_smul, LinearMap.smul_comp, hϑ hij]

/-- Definitional unfolding of the carrier of `flagTangentSubmodule hF`. -/
theorem flagTangentSubmodule_def {r : ℕ} {k : Fin r → ℕ} {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    SetLike.coe (flagTangentSubmodule hF) = {ϑ | ∀ ⦃i j : Fin r⦄ (hij : i ≤ j),
      Submodule.factor (hF hij) ∘ₗ ϑ i = ϑ j ∘ₗ Submodule.inclusion (hF hij)} := by rfl

/-- Membership in `flagTangentSubmodule hF` holds iff every pair `i ≤ j` satisfies the
quotient-inclusion compatibility equation. -/
@[grind =] theorem mem_flagTangentSubmodule_iff {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {ϑ : ∀ t : Fin r, (F t).toSubmodule →ₗ[A] P ⧸ (F t).toSubmodule} :
    ϑ ∈ flagTangentSubmodule hF ↔ ∀ ⦃i j : Fin r⦄ (hij : i ≤ j),
      Submodule.factor (hF hij) ∘ₗ ϑ i = ϑ j ∘ₗ Submodule.inclusion (hF hij) := Iff.rfl

/-- Canonical `A`-linear isomorphism `T_A(F) ≃ₗ[A] Tang_A(F; A)`. -/
noncomputable def flagTangentLinearEquivSquareZeroSelf {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    flagTangentSubmodule hF ≃ₗ[A] flagSquareZeroTangentSubmodule A hF where
  toFun ϑ := ⟨fun t ↦ (TensorProduct.lid A (P ⧸ (F t).toSubmodule)).symm.toLinearMap ∘ₗ ϑ.1 t,
    fun _ _ hij ↦ LinearMap.ext fun x ↦ by
      simpa using congrArg ((1 : A) ⊗ₜ[A] ·) (LinearMap.congr_fun (ϑ.2 hij) x)⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ by simp [tmul_add]
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  invFun θ := ⟨fun t ↦ (TensorProduct.lid A (P ⧸ (F t).toSubmodule)).toLinearMap ∘ₗ θ.1 t,
    fun i j hij ↦ by
      have hlid : (TensorProduct.lid A (P ⧸ (F j).toSubmodule)).toLinearMap ∘ₗ
          (Submodule.factor (hF hij)).lTensor A = Submodule.factor (hF hij) ∘ₗ
          (TensorProduct.lid A (P ⧸ (F i).toSubmodule)).toLinearMap :=
        TensorProduct.ext' fun _ _ ↦ by simp
      change Submodule.factor (hF hij) ∘ₗ (_ ∘ₗ θ.1 i) =
        (_ ∘ₗ θ.1 j) ∘ₗ Submodule.inclusion (hF hij)
      rw [← LinearMap.comp_assoc, ← hlid, LinearMap.comp_assoc, θ.2 hij, ← LinearMap.comp_assoc]⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| funext fun _ ↦ LinearMap.ext fun _ ↦ by simp

/-- Componentwise evaluation of `flagTangentLinearEquivSquareZeroSelf hF ϑ` at step `t`. -/
@[simp, grind =] theorem flagTangentLinearEquivSquareZeroSelf_apply {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (ϑ : flagTangentSubmodule hF) (t : Fin r) :
    (flagTangentLinearEquivSquareZeroSelf hF ϑ).1 t =
      (TensorProduct.lid A (P ⧸ (F t).toSubmodule)).symm.toLinearMap ∘ₗ ϑ.1 t := by rfl

/-- Componentwise evaluation of `(flagTangentLinearEquivSquareZeroSelf hF).symm θ` at step `t`. -/
@[simp] theorem flagTangentLinearEquivSquareZeroSelf_symm_apply {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (θ : flagSquareZeroTangentSubmodule A hF) (t : Fin r) :
    ((flagTangentLinearEquivSquareZeroSelf hF).symm θ).1 t =
      (TensorProduct.lid A (P ⧸ (F t).toSubmodule)).toLinearMap ∘ₗ θ.1 t := by rfl

/-- **Adjacent-step reduction**: for an `(m + 1)`-step flag `F`, a tuple `ϑ` belongs to
`flagTangentSubmodule hF` iff compatibility holds for every adjacent step `t.castSucc ≤ t.succ`. -/
theorem mem_flagTangentSubmodule_iff_succ {m : ℕ} {k : Fin (m + 1) → ℕ}
    {F : ∀ t : Fin (m + 1), G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {ϑ : ∀ t : Fin (m + 1), (F t).toSubmodule →ₗ[A] P ⧸ (F t).toSubmodule} :
    ϑ ∈ flagTangentSubmodule hF ↔ ∀ t : Fin m,
      Submodule.factor (hF t.castSucc_le_succ) ∘ₗ ϑ t.castSucc =
        ϑ t.succ ∘ₗ Submodule.inclusion (hF t.castSucc_le_succ) := by
  rw [mem_flagTangentSubmodule_iff]
  refine ⟨fun h t ↦ h t.castSucc_le_succ, fun h i j hij ↦ ?_⟩
  have hstep (d : ℕ) : ∀ (j : Fin (m + 1)) (hij : i ≤ j), j.val = i.val + d →
      Submodule.factor (hF hij) ∘ₗ ϑ i = ϑ j ∘ₗ Submodule.inclusion (hF hij) := by
    induction d with
    | zero =>
      intro j hij hd
      cases Fin.ext (by omega : i.val = j.val)
      exact factor_self_comp (hF hij) (ϑ i)
    | succ d ih =>
      intro j hij hd
      have hgoal : ∀ (t : Fin m), j = t.succ → j.val = i.val + (d + 1) →
          Submodule.factor (hF hij) ∘ₗ ϑ i = ϑ j ∘ₗ Submodule.inclusion (hF hij) := by
        rintro t rfl hjt
        have ht_eq : t.castSucc.val = i.val + d := by
          simp only [Fin.val_castSucc]
          simp only [Fin.val_succ] at hjt
          omega
        have hij' : i ≤ t.castSucc := Fin.le_iff_val_le_val.mpr (by omega)
        have hfac := (Submodule.factor_comp (hF hij') (hF t.castSucc_le_succ)).symm
        have hinc : Submodule.inclusion (hF hij) =
            Submodule.inclusion (hF t.castSucc_le_succ) ∘ₗ Submodule.inclusion (hF hij') := by
          ext; rfl
        rw [hfac, LinearMap.comp_assoc, ih t.castSucc hij' ht_eq, ← LinearMap.comp_assoc, h t,
          LinearMap.comp_assoc, ← hinc]
      exact hgoal ⟨i.val + d, by omega⟩ (Fin.ext (by simp; omega)) hd
  exact hstep (j.val - i.val) j hij (Nat.add_sub_of_le hij).symm

end ParabolicSubmodules

/-! ### 3. Multi-step square-zero and dual-number deformation fiber bijections -/

section MultiStepFiber

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {A B I : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
  [Module Aᵐᵒᵖ I] [IsCentralScalar A I] [IsScalarTower R Aᵐᵒᵖ I]

variable (I) in
/-- **Multi-step square-zero deformation fiber bijection**: identifies
`flagSquareZeroTangentSubmodule I hF` with `TrivSqZeroExt A I`-flags over `F`. -/
noncomputable def flagSquareZeroFiberEquiv {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    flagSquareZeroTangentSubmodule I hF ≃
      {F' : ∀ t : Fin r, G(k t, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) //
        (∀ ⦃i j : Fin r⦄, i ≤ j → (F' i).toSubmodule ≤ (F' j).toSubmodule) ∧
          ∀ t : Fin r, map (TrivSqZeroExt.fstHom R A I) (F' t) = F t} where
  toFun θ := ⟨fun t ↦ squareZeroLift (F t) (θ.1 t),
    ⟨fun _ _ hij ↦ (squareZeroLift_le_iff_of_le (hF hij) _ _).mpr (θ.2 hij),
      fun t ↦ map_fstHom_squareZeroLift (F t) (θ.1 t)⟩⟩
  invFun F' := ⟨fun t ↦ (squareZeroFiberEquiv (F t)).symm ⟨F'.1 t, F'.2.2 t⟩, fun _ _ hij ↦ by
    rw [← squareZeroLift_le_iff_of_le (hF hij), squareZeroLift_squareZeroFiberEquiv_symm,
      squareZeroLift_squareZeroFiberEquiv_symm]
    exact F'.2.1 hij⟩
  left_inv θ := Subtype.ext <| funext fun t ↦ by
    change (squareZeroFiberEquiv (F t)).symm
      ⟨squareZeroLift (F t) (θ.1 t), map_fstHom_squareZeroLift (F t) (θ.1 t)⟩ = θ.1 t
    rw [← squareZeroFiberEquiv_def]
    exact (squareZeroFiberEquiv (F t)).symm_apply_apply (θ.1 t)
  right_inv F' := Subtype.ext <| funext fun t ↦
    squareZeroLift_squareZeroFiberEquiv_symm (F t) ⟨F'.1 t, F'.2.2 t⟩

/-- Componentwise evaluation of `flagSquareZeroFiberEquiv` at step `t` via `squareZeroLift`. -/
@[simp, grind =] theorem flagSquareZeroFiberEquiv_apply {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (θ : flagSquareZeroTangentSubmodule I hF) (t : Fin r) :
    (flagSquareZeroFiberEquiv I hF θ).1 t = squareZeroLift (F t) (θ.1 t) := by rfl

/-- Componentwise evaluation of `(flagSquareZeroFiberEquiv I hF).symm` at step `t` via
`(squareZeroFiberEquiv (F t)).symm`. -/
@[simp] theorem flagSquareZeroFiberEquiv_symm_apply {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (F' : {F' : ∀ t : Fin r, G(k t, TrivSqZeroExt A I ⊗[R] M; TrivSqZeroExt A I) //
      (∀ ⦃i j : Fin r⦄, i ≤ j → (F' i).toSubmodule ≤ (F' j).toSubmodule) ∧
        ∀ t : Fin r, map (TrivSqZeroExt.fstHom R A I) (F' t) = F t}) (t : Fin r) :
    ((flagSquareZeroFiberEquiv I hF).symm F').1 t =
      (squareZeroFiberEquiv (F t)).symm ⟨F'.1 t, F'.2.2 t⟩ := by rfl

/-- Under `flagSquareZeroFiberEquiv`, `0` maps to `map (TrivSqZeroExt.inlAlgHom R A I)`. -/
@[simp] theorem flagSquareZeroFiberEquiv_zero {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    (flagSquareZeroFiberEquiv I hF 0).1 = fun t ↦ map (TrivSqZeroExt.inlAlgHom R A I) (F t) :=
  funext fun t ↦ squareZeroLift_zero (F t)

/-- **Multi-step dual-number fiber bijection**: identifies `flagTangentSubmodule hF` bijectively
with `DualNumber A`-flags reducing componentwise to `F` along `TrivSqZeroExt.fstHom R A A`. -/
noncomputable def flagDualNumberFiberEquiv {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    flagTangentSubmodule hF ≃
      {F' : ∀ t : Fin r, G(k t, DualNumber A ⊗[R] M; DualNumber A) //
        (∀ ⦃i j : Fin r⦄, i ≤ j → (F' i).toSubmodule ≤ (F' j).toSubmodule) ∧
          ∀ t : Fin r, map (TrivSqZeroExt.fstHom R A A) (F' t) = F t} :=
  (flagTangentLinearEquivSquareZeroSelf hF).toEquiv.trans (flagSquareZeroFiberEquiv A hF)

/-- Definitional unfolding of `flagDualNumberFiberEquiv` as the composition of
`flagTangentLinearEquivSquareZeroSelf` with `flagSquareZeroFiberEquiv A hF`. -/
theorem flagDualNumberFiberEquiv_def {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    flagDualNumberFiberEquiv hF =
      (flagTangentLinearEquivSquareZeroSelf hF).toEquiv.trans (flagSquareZeroFiberEquiv A hF) := by
  rfl

/-- Componentwise evaluation of `flagDualNumberFiberEquiv` at step `t` via
`dualNumberFiberEquiv`. -/
@[simp, grind =] theorem flagDualNumberFiberEquiv_apply {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (ϑ : flagTangentSubmodule hF) (t : Fin r) :
    (flagDualNumberFiberEquiv hF ϑ).1 t = (dualNumberFiberEquiv (F t) (ϑ.1 t)).1 := by
  rw [flagDualNumberFiberEquiv_def, Equiv.trans_apply, flagSquareZeroFiberEquiv_apply,
    dualNumberFiberEquiv_apply]
  rfl

/-- Componentwise evaluation of `(flagDualNumberFiberEquiv hF).symm` at step `t` via
`(dualNumberFiberEquiv (F t)).symm`. -/
@[simp] theorem flagDualNumberFiberEquiv_symm_apply {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (F' : {F' : ∀ t : Fin r, G(k t, DualNumber A ⊗[R] M; DualNumber A) //
      (∀ ⦃i j : Fin r⦄, i ≤ j → (F' i).toSubmodule ≤ (F' j).toSubmodule) ∧
        ∀ t : Fin r, map (TrivSqZeroExt.fstHom R A A) (F' t) = F t}) (t : Fin r) :
    ((flagDualNumberFiberEquiv hF).symm F').1 t =
      (dualNumberFiberEquiv (F t)).symm ⟨F'.1 t, F'.2.2 t⟩ := by
  rw [flagDualNumberFiberEquiv_def, Equiv.symm_trans_apply, dualNumberFiberEquiv_symm_apply]
  rfl

/-- Under `flagDualNumberFiberEquiv`, `0` corresponds to `map (TrivSqZeroExt.inlAlgHom R A A)`. -/
@[simp] theorem flagDualNumberFiberEquiv_zero {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    (flagDualNumberFiberEquiv hF 0).1 = fun t ↦ map (TrivSqZeroExt.inlAlgHom R A A) (F t) := by
  ext t : 1
  rw [flagDualNumberFiberEquiv_apply]
  exact dualNumberFiberEquiv_zero (F t)

private lemma map_le_map_of_le {C₁ C₂ : Type w} [CommRing C₁] [Algebra R C₁]
    [CommRing C₂] [Algebra R C₂] (g : C₁ →ₐ[R] C₂) {k₁ k₂ : ℕ}
    {N₁ : G(k₁, C₁ ⊗[R] M; C₁)} {N₂ : G(k₂, C₁ ⊗[R] M; C₁)} (h : N₁.toSubmodule ≤ N₂.toSubmodule) :
    (map g N₁).toSubmodule ≤ (map g N₂).toSubmodule := by
  rw [← incidenceLocus_eq_bot_iff, incidenceLocus_map, (incidenceLocus_eq_bot_iff N₁ N₂).mpr h,
    Ideal.map_bot]

/-- **Base-change naturality of `flagDualNumberFiberEquiv`** along `f : A →ₐ[R] B`. -/
theorem flagDualNumberFiberEquiv_naturality (f : A →ₐ[R] B) {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (ϑ : flagTangentSubmodule hF) :
    ∃ (hFB : ∀ ⦃i j : Fin r⦄, i ≤ j → (map f (F i)).toSubmodule ≤ (map f (F j)).toSubmodule)
      (hF' : (∀ ⦃i j : Fin r⦄, i ≤ j →
          (map f.dualNumberMap ((flagDualNumberFiberEquiv hF ϑ).1 i)).toSubmodule ≤
            (map f.dualNumberMap ((flagDualNumberFiberEquiv hF ϑ).1 j)).toSubmodule) ∧
        ∀ t : Fin r,
          map (TrivSqZeroExt.fstHom R B B)
            (map f.dualNumberMap ((flagDualNumberFiberEquiv hF ϑ).1 t)) = map f (F t)),
      ∀ (t : Fin r) (n : (F t).toSubmodule),
        let : Algebra A B := f.toRingHom.toAlgebra
        let : IsScalarTower R A B :=
          IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
        (baseChangeMkQ B (F t).toSubmodule).quotKerEquivOfSurjective
            (baseChangeMkQ_surjective (F t).toSubmodule)
          ((Submodule.quotEquivOfEq _ _ (map_toSubmodule f (F t)))
            ((((flagDualNumberFiberEquiv hFB).symm
              ⟨fun s ↦ map f.dualNumberMap ((flagDualNumberFiberEquiv hF ϑ).1 s), hF'⟩).1 t)
              ⟨f.toLinearMap.rTensor M n.1, rTensor_mem_map f n.2⟩)) =
          (1 : B) ⊗ₜ[A] ϑ.1 t n := by
  -- Step 1: establish base-changed nestedness and componentwise Grassmannian naturality
  have hFB : ∀ ⦃i j : Fin r⦄, i ≤ j → (map f (F i)).toSubmodule ≤ (map f (F j)).toSubmodule :=
    fun _ _ hij ↦ map_le_map_of_le f (hF hij)
  have hnat := fun t : Fin r ↦ dualNumberFiberEquiv_naturality f (F t) (ϑ.1 t)
  have hred (t : Fin r) : map (TrivSqZeroExt.fstHom R B B)
      (map f.dualNumberMap ((flagDualNumberFiberEquiv hF ϑ).1 t)) = map f (F t) := by
    rw [flagDualNumberFiberEquiv_apply]
    exact (hnat t).choose
  -- Step 2: reduce multi-step naturality componentwise to single-step naturality
  refine ⟨hFB, ⟨fun _ _ hij ↦ map_le_map_of_le f.dualNumberMap
      ((flagDualNumberFiberEquiv hF ϑ).2.1 hij), hred⟩, fun t n ↦ ?_⟩
  rw [flagDualNumberFiberEquiv_symm_apply]
  have hpt : (⟨map f.dualNumberMap ((flagDualNumberFiberEquiv hF ϑ).1 t), hred t⟩ :
      {N' // map (TrivSqZeroExt.fstHom R B B) N' = map f (F t)}) =
      ⟨map f.dualNumberMap (dualNumberFiberEquiv (F t) (ϑ.1 t)).1, (hnat t).choose⟩ :=
    Subtype.ext <| congrArg (map f.dualNumberMap) (flagDualNumberFiberEquiv_apply hF ϑ t)
  rw [hpt]
  exact (hnat t).choose_spec n

end MultiStepFiber

/-! ### 4. Projective direct-sum splitting and parabolic tangent stalk-rank formula -/

section Splitting

variable {A : Type*} [CommRing A] {P : Type*} [AddCommGroup P] [Module A P]

private noncomputable def stepQuotientPoint {k₁ k₂ : ℕ} (N₁ : G(k₁, P; A)) (N₂ : G(k₂, P; A))
    (h : N₁.toSubmodule ≤ N₂.toSubmodule) : G(k₂, P ⧸ N₁.toSubmodule; A) :=
  (flagEquiv k₁ k₂ ⟨(N₁, N₂), h⟩).2

private noncomputable def stepQuotientSurj {k₁ k₂ : ℕ} (N₁ : G(k₁, P; A)) (N₂ : G(k₂, P; A))
    (h : N₁.toSubmodule ≤ N₂.toSubmodule) :
    N₂.toSubmodule →ₗ[A] (stepQuotientPoint N₁ N₂ h).toSubmodule :=
  (N₁.toSubmodule.mkQ ∘ₗ N₂.toSubmodule.subtype).codRestrict _ fun x ↦ ⟨x.1, x.2, rfl⟩

private lemma stepQuotientSurj_surjective {k₁ k₂ : ℕ} (N₁ : G(k₁, P; A)) (N₂ : G(k₂, P; A))
    (h : N₁.toSubmodule ≤ N₂.toSubmodule) : Function.Surjective (stepQuotientSurj N₁ N₂ h) :=
  fun ⟨_, x, hx, hq⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hq⟩

private lemma ker_stepQuotientSurj {k₁ k₂ : ℕ} (N₁ : G(k₁, P; A)) (N₂ : G(k₂, P; A))
    (h : N₁.toSubmodule ≤ N₂.toSubmodule) :
    LinearMap.ker (stepQuotientSurj N₁ N₂ h) = N₁.toSubmodule.comap N₂.toSubmodule.subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap, Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero N₁.toSubmodule

/-- For nested `N₁ ∈ G(k₁, P; A)` and `N₂ ∈ G(k₂, P; A)`, `N₁.comap N₂.subtype` is a direct
summand of `N₂.toSubmodule`. -/
theorem exists_isCompl_comap_of_le {k₁ k₂ : ℕ} (N₁ : G(k₁, P; A)) (N₂ : G(k₂, P; A))
    (h : N₁.toSubmodule ≤ N₂.toSubmodule) :
    ∃ C : Submodule A N₂.toSubmodule,
      IsCompl (N₁.toSubmodule.comap N₂.toSubmodule.subtype) C := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (stepQuotientSurj N₁ N₂ h) LinearMap.id
    (stepQuotientSurj_surjective N₁ N₂ h)
  refine ⟨LinearMap.range σ, ker_stepQuotientSurj N₁ N₂ h ▸ ⟨disjoint_iff.mpr ?_,
    codisjoint_iff.mpr ?_⟩⟩
  · ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨fun ⟨hxk, y, hy⟩ ↦ ?_, fun hx ↦ ⟨by simp [hx], 0, by simp [hx]⟩⟩
    subst hy
    have hy0 : y = 0 := by simpa [hxk] using (LinearMap.congr_fun hσ y).symm
    simp [hy0]
  · ext x
    simp only [Submodule.mem_sup, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_top,
      iff_true]
    refine ⟨x - σ (stepQuotientSurj N₁ N₂ h x), ?_, σ (stepQuotientSurj N₁ N₂ h x), ⟨_, rfl⟩,
      sub_add_cancel _ _⟩
    rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]

private noncomputable def extendHomOfIsCompl {N₁ N₂ : Submodule A P} (h : N₁ ≤ N₂)
    {C : Submodule A N₂} (hC : IsCompl (N₁.comap N₂.subtype) C)
    (φ : N₁ →ₗ[A] P ⧸ N₁) (ψ : C →ₗ[A] P ⧸ N₂) : N₂ →ₗ[A] P ⧸ N₂ :=
  LinearMap.ofIsCompl hC
    (Submodule.factor h ∘ₗ φ ∘ₗ (Submodule.comapSubtypeEquivOfLe h).toLinearMap) ψ

private lemma extendHomOfIsCompl_inclusion {N₁ N₂ : Submodule A P} (h : N₁ ≤ N₂)
    {C : Submodule A N₂} (hC : IsCompl (N₁.comap N₂.subtype) C)
    (φ : N₁ →ₗ[A] P ⧸ N₁) (ψ : C →ₗ[A] P ⧸ N₂) :
    extendHomOfIsCompl h hC φ ψ ∘ₗ Submodule.inclusion h = Submodule.factor h ∘ₗ φ := by
  ext y
  have hy : Submodule.inclusion h y =
      (((Submodule.comapSubtypeEquivOfLe h).symm y : N₁.comap N₂.subtype) : N₂) := rfl
  simp only [LinearMap.comp_apply, extendHomOfIsCompl]
  rw [hy, LinearMap.ofIsCompl_apply_left]
  exact congrArg (Submodule.factor h ∘ₗ φ) ((Submodule.comapSubtypeEquivOfLe h).apply_symm_apply y)

private lemma extendHomOfIsCompl_subtype {N₁ N₂ : Submodule A P} (h : N₁ ≤ N₂)
    {C : Submodule A N₂} (hC : IsCompl (N₁.comap N₂.subtype) C)
    (φ : N₁ →ₗ[A] P ⧸ N₁) (ψ : C →ₗ[A] P ⧸ N₂) :
    extendHomOfIsCompl h hC φ ψ ∘ₗ C.subtype = ψ := by
  ext c
  simp [extendHomOfIsCompl]

private lemma extendHomOfIsCompl_unique {N₁ N₂ : Submodule A P} (h : N₁ ≤ N₂)
    {C : Submodule A N₂} (hC : IsCompl (N₁.comap N₂.subtype) C)
    (θ : N₂ →ₗ[A] P ⧸ N₂) (φ : N₁ →ₗ[A] P ⧸ N₁)
    (hθ : Submodule.factor h ∘ₗ φ = θ ∘ₗ Submodule.inclusion h) :
    extendHomOfIsCompl h hC φ (θ ∘ₗ C.subtype) = θ :=
  LinearMap.ofIsCompl_eq' hC (by
    ext l
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact LinearMap.congr_fun hθ ⟨l.1.1, l.2⟩) rfl

private noncomputable def flagTangentSplitInvFun {m : ℕ} {k : Fin (m + 2) → ℕ}
    {F : ∀ t : Fin (m + 2), G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin (m + 2)⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {C : Submodule A (F (Fin.last (m + 1))).toSubmodule}
    (hC : IsCompl ((F (Fin.castSucc (Fin.last m))).toSubmodule.comap
      (F (Fin.last (m + 1))).toSubmodule.subtype) C)
    (p : flagTangentSubmodule (F := fun t : Fin (m + 1) ↦ F t.castSucc)
        (fun _ _ hij ↦ hF (Fin.castSucc_le_castSucc_iff.mpr hij)) ×
      (C →ₗ[A] P ⧸ (F (Fin.last (m + 1))).toSubmodule)) :
    ∀ t : Fin (m + 2), (F t).toSubmodule →ₗ[A] P ⧸ (F t).toSubmodule :=
  Fin.lastCases (extendHomOfIsCompl (hF (Fin.le_last _)) hC (p.1.1 (Fin.last m)) p.2) p.1.1

private lemma flagTangentSplitInvFun_mem {m : ℕ} {k : Fin (m + 2) → ℕ}
    {F : ∀ t : Fin (m + 2), G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin (m + 2)⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {C : Submodule A (F (Fin.last (m + 1))).toSubmodule}
    (hC : IsCompl ((F (Fin.castSucc (Fin.last m))).toSubmodule.comap
      (F (Fin.last (m + 1))).toSubmodule.subtype) C)
    (p : flagTangentSubmodule (F := fun t : Fin (m + 1) ↦ F t.castSucc)
        (fun _ _ hij ↦ hF (Fin.castSucc_le_castSucc_iff.mpr hij)) ×
      (C →ₗ[A] P ⧸ (F (Fin.last (m + 1))).toSubmodule)) :
    flagTangentSplitInvFun hF hC p ∈ flagTangentSubmodule hF := by
  rw [mem_flagTangentSubmodule_iff]
  intro i j
  refine Fin.lastCases (Fin.lastCases (fun hij ↦ ?_) (fun i₀ hij ↦ ?_) i)
    (fun j₀ ↦ Fin.lastCases (fun hij ↦ ?_) (fun i₀ hij ↦ ?_) i) j
  · dsimp only [flagTangentSplitInvFun]
    rw [Fin.lastCases_last]
    exact factor_self_comp (hF hij) _
  · dsimp only [flagTangentSplitInvFun]
    rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    have hfac := (Submodule.factor_comp
      (hF (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i₀)))
      (hF (Fin.le_last (Fin.castSucc (Fin.last m))))).symm
    have hinc : Submodule.inclusion (hF hij) =
        Submodule.inclusion (hF (Fin.le_last (Fin.castSucc (Fin.last m)))) ∘ₗ
          Submodule.inclusion (hF (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i₀))) := by
      ext; rfl
    rw [hfac, LinearMap.comp_assoc, p.1.2 (Fin.le_last i₀), ← LinearMap.comp_assoc,
      (extendHomOfIsCompl_inclusion (hF (Fin.le_last _)) hC (p.1.1 (Fin.last m)) p.2).symm,
      LinearMap.comp_assoc, ← hinc]
  · exact absurd (hij.trans_lt (Fin.castSucc_lt_last j₀)) (lt_irrefl _)
  · dsimp only [flagTangentSplitInvFun]
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact p.1.2 (Fin.castSucc_le_castSucc_iff.mp hij)

/-- **Inductive direct-sum splitting of parabolic Zariski tangent modules**: for an `(m + 2)`-step
nested flag `F` and any `A`-submodule complement `C` of `F_m` inside `F_{m+1}`, restricting `ϑ` to
`(F_0, …, F_m)` and to `C ≤ F_{m+1}` gives an explicit `A`-linear isomorphism
`T_A(F) ≃ₗ[A] T_A(F') × Hom_A(C, P ⧸ F_{m+1})`. -/
noncomputable def flagTangentSplitEquiv {m : ℕ} {k : Fin (m + 2) → ℕ}
    {F : ∀ t : Fin (m + 2), G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin (m + 2)⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {C : Submodule A (F (Fin.last (m + 1))).toSubmodule}
    (hC : IsCompl ((F (Fin.castSucc (Fin.last m))).toSubmodule.comap
      (F (Fin.last (m + 1))).toSubmodule.subtype) C) :
    flagTangentSubmodule hF ≃ₗ[A]
      flagTangentSubmodule (F := fun t : Fin (m + 1) ↦ F t.castSucc)
        (fun _ _ hij ↦ hF (Fin.castSucc_le_castSucc_iff.mpr hij)) ×
      (C →ₗ[A] P ⧸ (F (Fin.last (m + 1))).toSubmodule) where
  toFun ϑ :=
    (⟨fun t ↦ ϑ.1 t.castSucc, fun _ _ hij ↦ ϑ.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩,
      ϑ.1 (Fin.last (m + 1)) ∘ₗ C.subtype)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨flagTangentSplitInvFun hF hC p, flagTangentSplitInvFun_mem hF hC p⟩
  left_inv ϑ := Subtype.ext <| funext fun t ↦ Fin.lastCases
    (by change flagTangentSplitInvFun hF hC _ (Fin.last (m + 1)) = _
        dsimp only [flagTangentSplitInvFun]
        rw [Fin.lastCases_last]
        exact extendHomOfIsCompl_unique _ hC _ _ (ϑ.2 (Fin.le_last _)))
    (fun t₀ ↦ by change flagTangentSplitInvFun hF hC _ t₀.castSucc = ϑ.1 t₀.castSucc
                 dsimp only [flagTangentSplitInvFun]
                 exact Fin.lastCases_castSucc t₀) t
  right_inv p := Prod.ext
    (Subtype.ext <| funext fun t ↦ by
      change flagTangentSplitInvFun hF hC p t.castSucc = p.1.1 t
      dsimp only [flagTangentSplitInvFun]
      exact Fin.lastCases_castSucc t)
    (by change flagTangentSplitInvFun hF hC p (Fin.last (m + 1)) ∘ₗ C.subtype = p.2
        dsimp only [flagTangentSplitInvFun]
        rw [Fin.lastCases_last]
        exact extendHomOfIsCompl_subtype _ hC _ _)

/-- The first component of `flagTangentSplitEquiv hF hC ϑ` restricts `ϑ` to the initial
`(m + 1)`-step subflag. -/
@[simp] theorem flagTangentSplitEquiv_apply_fst_val {m : ℕ} {k : Fin (m + 2) → ℕ}
    {F : ∀ t : Fin (m + 2), G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin (m + 2)⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {C : Submodule A (F (Fin.last (m + 1))).toSubmodule}
    (hC : IsCompl ((F (Fin.castSucc (Fin.last m))).toSubmodule.comap _) C)
    (ϑ : flagTangentSubmodule hF) (t : Fin (m + 1)) :
    (flagTangentSplitEquiv hF hC ϑ).1.1 t = ϑ.1 t.castSucc := by rfl

/-- The second component of `flagTangentSplitEquiv hF hC ϑ` restricts `ϑ` at the top step to the
complement `C`. -/
@[simp] theorem flagTangentSplitEquiv_apply_snd {m : ℕ} {k : Fin (m + 2) → ℕ}
    {F : ∀ t : Fin (m + 2), G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin (m + 2)⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    {C : Submodule A (F (Fin.last (m + 1))).toSubmodule}
    (hC : IsCompl ((F (Fin.castSucc (Fin.last m))).toSubmodule.comap _) C)
    (ϑ : flagTangentSubmodule hF) :
    (flagTangentSplitEquiv hF hC ϑ).2 = ϑ.1 (Fin.last (m + 1)) ∘ₗ C.subtype := by rfl

/-- Base-case `A`-linear isomorphism for a `1`-step flag `(F 0)`. -/
def flagTangentSubmoduleOneEquiv {k : Fin 1 → ℕ} {F : ∀ t : Fin 1, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin 1⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    flagTangentSubmodule hF ≃ₗ[A] ((F 0).toSubmodule →ₗ[A] P ⧸ (F 0).toSubmodule) :=
  { toFun := fun ϑ ↦ ϑ.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := fun θ ↦ ⟨fun t ↦ Fin.cases θ (fun i ↦ Fin.elim0 i) t, by
      rw [mem_flagTangentSubmodule_iff_succ]; exact fun t ↦ Fin.elim0 t⟩,
    left_inv := fun ϑ ↦ Subtype.ext <| funext fun t ↦ by fin_cases t; rfl,
    right_inv := fun _ ↦ rfl }

/-- Evaluation of `flagTangentSubmoduleOneEquiv hF ϑ` returns the unique step `ϑ.1 0`. -/
@[simp, grind =] theorem flagTangentSubmoduleOneEquiv_apply {k : Fin 1 → ℕ}
    {F : ∀ t : Fin 1, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin 1⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (ϑ : flagTangentSubmodule hF) :
    flagTangentSubmoduleOneEquiv hF ϑ = ϑ.1 0 := by rfl

/-- Evaluating `(flagTangentSubmoduleOneEquiv hF).symm θ` at index `0` recovers `θ`. -/
@[simp] theorem flagTangentSubmoduleOneEquiv_symm_apply_zero {k : Fin 1 → ℕ}
    {F : ∀ t : Fin 1, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin 1⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (θ : (F 0).toSubmodule →ₗ[A] P ⧸ (F 0).toSubmodule) :
    ((flagTangentSubmoduleOneEquiv hF).symm θ).1 0 = θ := by rfl

/-- For a `0`-step (empty) flag, `flagTangentSubmodule hF` has stalk rank `0` at every prime. -/
@[simp] theorem rankAtStalk_flagTangentSubmodule_zero {k : Fin 0 → ℕ}
    {F : ∀ t : Fin 0, G(k t, P; A)}
    (hF : ∀ ⦃i j : Fin 0⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) (q : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (flagTangentSubmodule hF) q = 0 := by
  simp [Module.rankAtStalk_eq_zero_of_subsingleton]

private noncomputable def complHomEquiv {k₁ k₂ : ℕ}
    (N₁ : G(k₁, P; A)) (N₂ : G(k₂, P; A)) (h : N₁.toSubmodule ≤ N₂.toSubmodule)
    {C : Submodule A N₂.toSubmodule}
    (hC : IsCompl (N₁.toSubmodule.comap N₂.toSubmodule.subtype) C) :
    (C →ₗ[A] P ⧸ N₂.toSubmodule) ≃ₗ[A]
      Module.Dual A (stepQuotientPoint N₁ N₂ h).toSubmodule ⊗[A] (P ⧸ N₂.toSubmodule) :=
  let eCK : C ≃ₗ[A] (stepQuotientPoint N₁ N₂ h).toSubmodule :=
    (Submodule.quotientEquivOfIsCompl (R := A) (E := N₂.toSubmodule) _ C hC).symm.trans <|
      (Submodule.quotEquivOfEq (R := A) (M := N₂.toSubmodule) _ _
        (ker_stepQuotientSurj N₁ N₂ h).symm).trans
        ((stepQuotientSurj N₁ N₂ h).quotKerEquivOfSurjective (stepQuotientSurj_surjective N₁ N₂ h))
  (eCK.arrowCongr (LinearEquiv.refl A (P ⧸ N₂.toSubmodule))).trans
    (dualTensorHomEquiv A (stepQuotientPoint N₁ N₂ h).toSubmodule (P ⧸ N₂.toSubmodule)).symm

private lemma finite_and_projective_compl {k₁ k₂ : ℕ}
    (N₁ : G(k₁, P; A)) (N₂ : G(k₂, P; A)) (h : N₁.toSubmodule ≤ N₂.toSubmodule)
    {C : Submodule A N₂.toSubmodule}
    (hC : IsCompl (N₁.toSubmodule.comap N₂.toSubmodule.subtype) C) :
    Module.Finite A (C →ₗ[A] P ⧸ N₂.toSubmodule) ∧
      Module.Projective A (C →ₗ[A] P ⧸ N₂.toSubmodule) :=
  ⟨.equiv (complHomEquiv N₁ N₂ h hC).symm, .of_equiv (complHomEquiv N₁ N₂ h hC).symm⟩

private lemma rankAtStalk_compl_hom {k₁ k₂ : ℕ}
    (N₁ : G(k₁, P; A)) (N₂ : G(k₂, P; A)) (h : N₁.toSubmodule ≤ N₂.toSubmodule)
    {C : Submodule A N₂.toSubmodule}
    (hC : IsCompl (N₁.toSubmodule.comap N₂.toSubmodule.subtype) C) (q : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (C →ₗ[A] P ⧸ N₂.toSubmodule) q = (k₁ - k₂) * k₂ := by
  rw [congrFun (Module.rankAtStalk_eq_of_equiv (R := A) (M := C →ₗ[A] P ⧸ N₂.toSubmodule)
      (N := Module.Dual A (stepQuotientPoint N₁ N₂ h).toSubmodule ⊗[A] (P ⧸ N₂.toSubmodule))
      (complHomEquiv N₁ N₂ h hC)) q,
    Module.rankAtStalk_tensorProduct, Pi.mul_apply,
    congrFun (TauCeti.Module.rankAtStalk_dual A (stepQuotientPoint N₁ N₂ h).toSubmodule) q,
    rankAtStalk_toSubmodule_eq_sub (stepQuotientPoint N₁ N₂ h) (N₁.rankAtStalk_eq q),
    N₂.rankAtStalk_eq q]

end Splitting

section StalkRank

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]
  {A : Type w} [CommRing A] [Algebra R A]

private lemma finite_and_projective_flagTangent {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    Module.Finite A (flagTangentSubmodule hF) ∧ Module.Projective A (flagTangentSubmodule hF) := by
  induction r with
  | zero => exact ⟨inferInstance, inferInstance⟩
  | succ d ih =>
    cases d with
    | zero => exact ⟨.equiv (flagTangentSubmoduleOneEquiv hF).symm,
        .of_equiv (flagTangentSubmoduleOneEquiv hF).symm⟩
    | succ m =>
      obtain ⟨C, hC⟩ := exists_isCompl_comap_of_le
        (F (Fin.castSucc (Fin.last m))) (F (Fin.last (m + 1))) (hF (Fin.le_last _))
      obtain ⟨_, _⟩ := ih (k := fun t ↦ k t.castSucc) (F := fun t ↦ F t.castSucc)
        (fun _ _ hij ↦ hF (Fin.castSucc_le_castSucc_iff.mpr hij))
      obtain ⟨_, _⟩ := finite_and_projective_compl
        (F (Fin.castSucc (Fin.last m))) (F (Fin.last (m + 1))) (hF (Fin.le_last _)) hC
      exact ⟨.equiv (flagTangentSplitEquiv hF hC).symm,
        .of_equiv (flagTangentSplitEquiv hF hC).symm⟩

/-- When `M` is finite projective over `R`, `flagTangentSubmodule hF` is finite over `A`. -/
instance instFiniteFlagTangentSubmodule {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    Module.Finite A (flagTangentSubmodule hF) := (finite_and_projective_flagTangent hF).1

/-- When `M` is finite projective over `R`, `flagTangentSubmodule hF` is projective over `A`. -/
instance instProjectiveFlagTangentSubmodule {r : ℕ} {k : Fin r → ℕ}
    {F : ∀ t : Fin r, G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin r⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule) :
    Module.Projective A (flagTangentSubmodule hF) := (finite_and_projective_flagTangent hF).2

/-- At any prime `q : PrimeSpectrum A`, a nested `(m + 1)`-step quotient flag `F` in `A ⊗[R] M`
(with `M` finite projective of constant stalk rank `n`) automatically satisfies `k 0 ≤ n` and
`Antitone k`. -/
theorem le_and_antitone_of_nested_flag {n m : ℕ}
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) {k : Fin (m + 1) → ℕ}
    {F : ∀ t : Fin (m + 1), G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (q : PrimeSpectrum A) : k 0 ≤ n ∧ Antitone k :=
  ⟨(le_rankAtStalk_of_mem (F 0) q).trans_eq ((Module.rankAtStalk_baseChange q).trans (hn _)),
    fun i j hij ↦ (le_rankAtStalk_of_mem (stepQuotientPoint (F i) (F j) (hF hij)) q).trans_eq
      ((F i).rankAtStalk_eq q)⟩

/-- **Parabolic Zariski tangent stalk-rank formula**: for finite projective `M` of stalk rank `n`
and an `(m + 1)`-step nested flag `F` in `A ⊗[R] M`, `flagTangentSubmodule hF` has stalk rank
`(n - k 0) * k 0 + ∑ t : Fin m, (k t.castSucc - k t.succ) * k t.succ` at every `q`. -/
theorem rankAtStalk_flagTangentSubmodule {n m : ℕ}
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) {k : Fin (m + 1) → ℕ}
    {F : ∀ t : Fin (m + 1), G(k t, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (q : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (flagTangentSubmodule hF) q =
      (n - k 0) * k 0 + ∑ t : Fin m, (k t.castSucc - k t.succ) * k t.succ := by
  induction m with
  | zero =>
    -- Step 1: 1-step flag reduces via `flagTangentSubmoduleOneEquiv` to `rankAtStalk_tangentHom`
    have hk₀ := (le_and_antitone_of_nested_flag hn hF q).1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [congrFun (Module.rankAtStalk_eq_of_equiv (R := A) (M := flagTangentSubmodule hF)
      (N := (F 0).toSubmodule →ₗ[A] (A ⊗[R] M) ⧸ (F 0).toSubmodule)
      (flagTangentSubmoduleOneEquiv hF)) q]
    exact rankAtStalk_tangentHom (F 0) (l := n - k 0)
      (fun p ↦ by rw [Module.rankAtStalk_baseChange p, hn]; omega) q
  | succ m' ih =>
    -- Step 2: split off the top complement `C` and sum the subflag and complement stalk ranks
    obtain ⟨C, hC⟩ := exists_isCompl_comap_of_le
      (F (Fin.castSucc (Fin.last m'))) (F (Fin.last (m' + 1))) (hF (Fin.le_last _))
    let hF_init : ∀ ⦃i j : Fin (m' + 1)⦄, i ≤ j →
        (F i.castSucc).toSubmodule ≤ (F j.castSucc).toSubmodule :=
      fun _ _ hij ↦ hF (Fin.castSucc_le_castSucc_iff.mpr hij)
    obtain ⟨_, _⟩ := finite_and_projective_compl
      (F (Fin.castSucc (Fin.last m'))) (F (Fin.last (m' + 1))) (hF (Fin.le_last _)) hC
    rw [congrFun (Module.rankAtStalk_eq_of_equiv (R := A) (M := flagTangentSubmodule hF)
        (N := flagTangentSubmodule hF_init ×
          (C →ₗ[A] (A ⊗[R] M) ⧸ (F (Fin.last (m' + 1))).toSubmodule))
        (flagTangentSplitEquiv hF hC)) q,
      Module.rankAtStalk_prod, Pi.add_apply,
      ih (k := fun t ↦ k t.castSucc) (F := fun t ↦ F t.castSucc) hF_init,
      rankAtStalk_compl_hom (F (Fin.castSucc (Fin.last m')))
        (F (Fin.last (m' + 1))) (hF (Fin.le_last _)) hC q,
      Fin.sum_univ_castSucc, Fin.succ_last, add_assoc]
    rfl

private lemma sum_complete_flag_steps (n : ℕ) : (∑ t : Fin n, (n - 1 - t.val)) = n.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ n - 1 - t), Finset.sum_range_reflect (fun i ↦ i) n,
    Finset.sum_range_id, Nat.choose_two_right]

/-- **Complete-flag Zariski tangent stalk-rank corollary**: for a complete flag `F` of profile
`k t = n - 1 - t.val` (`0 ≤ t < n`) in `A ⊗[R] M` where `M` has constant stalk rank `n`,
`flagTangentSubmodule hF` has constant stalk rank `n.choose 2` at every `q : PrimeSpectrum A`. -/
theorem rankAtStalk_completeFlagTangent {n : ℕ}
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n)
    {F : ∀ t : Fin n, G(n - 1 - t.val, A ⊗[R] M; A)}
    (hF : ∀ ⦃i j : Fin n⦄, i ≤ j → (F i).toSubmodule ≤ (F j).toSubmodule)
    (q : PrimeSpectrum A) :
    Module.rankAtStalk (R := A) (flagTangentSubmodule hF) q = n.choose 2 := by
  cases n with
  | zero => rw [rankAtStalk_flagTangentSubmodule_zero]; rfl
  | succ d =>
    rw [rankAtStalk_flagTangentSubmodule hn hF q]
    rw [← sum_complete_flag_steps (d + 1), Fin.sum_univ_succ]
    congr 1; · simp
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hdiff : (d + 1 - 1 - t.castSucc.val) - (d + 1 - 1 - t.succ.val) = 1 := by
      have := t.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [hdiff, one_mul]

end StalkRank

/-! ### 5. Explicit nontrivial integral flag tangent witnesses -/

section IntWitnesses

private def intCoord3 (i : Fin 3) : ℤ ⊗[ℤ] (Fin 3 → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.proj i ∘ₗ (TensorProduct.lid ℤ (Fin 3 → ℤ)).toLinearMap

private lemma intCoord3_tmul (i : Fin 3) (a : ℤ) (v : Fin 3 → ℤ) :
    intCoord3 i (a ⊗ₜ[ℤ] v) = a * v i := by
  change (TensorProduct.lid ℤ (Fin 3 → ℤ) (a ⊗ₜ[ℤ] v)) i = _
  rw [lid_tmul, Pi.smul_apply]
  rfl

private def intProjFirstTwo : ℤ ⊗[ℤ] (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  LinearMap.pi fun j : Fin 2 ↦ intCoord3 j.castSucc

private lemma intProjFirstTwo_surjective : Function.Surjective intProjFirstTwo :=
  fun v ↦ ⟨1 ⊗ₜ ![v 0, v 1, 0], by ext j; fin_cases j <;> simp [intProjFirstTwo, intCoord3_tmul]⟩

private lemma intCoord3_zero_surjective : Function.Surjective (intCoord3 0) :=
  fun z ↦ ⟨1 ⊗ₜ ![z, 0, 0], by simp [intCoord3_tmul]⟩

/-- Concrete two-step quotient flag `F = (ker(pr₀, pr₁), ker(pr₀))` of profile `t ↦ 2 - t.val`
(`![2, 1]`) inside `ℤ ⊗[ℤ] (Fin 3 → ℤ)`. -/
noncomputable def intCompleteFlag3 : ∀ t : Fin 2, G(2 - t.val, ℤ ⊗[ℤ] (Fin 3 → ℤ); ℤ)
  | ⟨0, _⟩ => ofSurjective intProjFirstTwo intProjFirstTwo_surjective
      (Module.rankAtStalk_fin_fun 2)
  | ⟨1, _⟩ => ofSurjective (intCoord3 0) intCoord3_zero_surjective
      fun p ↦ congrFun Module.rankAtStalk_self p

private lemma mem_intCompleteFlag3_zero_iff (z : ℤ ⊗[ℤ] (Fin 3 → ℤ)) :
    z ∈ (intCompleteFlag3 0).toSubmodule ↔ intProjFirstTwo z = 0 :=
  (toSubmodule_ofSurjective intProjFirstTwo intProjFirstTwo_surjective _) ▸ LinearMap.mem_ker

private lemma mem_intCompleteFlag3_one_iff (z : ℤ ⊗[ℤ] (Fin 3 → ℤ)) :
    z ∈ (intCompleteFlag3 1).toSubmodule ↔ intCoord3 0 z = 0 :=
  (toSubmodule_ofSurjective (intCoord3 0) intCoord3_zero_surjective _) ▸ LinearMap.mem_ker

/-- Nestedness `F 0 ≤ F 1` of the integral flag `intCompleteFlag3`. -/
theorem intCompleteFlag3_nested : ∀ ⦃i j : Fin 2⦄, i ≤ j →
    (intCompleteFlag3 i).toSubmodule ≤ (intCompleteFlag3 j).toSubmodule := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · intro z hz
    exact (mem_intCompleteFlag3_one_iff z).mpr
      (congrFun ((mem_intCompleteFlag3_zero_iff z).mp hz) 0)
  · exact absurd hij (by decide)
  · exact le_rfl

/-- At every prime `q : PrimeSpectrum ℤ`, the Zariski tangent module of `intCompleteFlag3` has
stalk rank `3 = Nat.choose 3 2`. -/
theorem rankAtStalk_flagTangentSubmodule_intCompleteFlag3 (q : PrimeSpectrum ℤ) :
    Module.rankAtStalk (R := ℤ) (flagTangentSubmodule intCompleteFlag3_nested) q = 3 :=
  rankAtStalk_flagTangentSubmodule (R := ℤ) (M := Fin 3 → ℤ) (A := ℤ) (n := 3) (m := 1)
    (Module.rankAtStalk_fin_fun (R := ℤ) 3) intCompleteFlag3_nested q

private def intBasisVec (idx : Fin 3) : ℤ →ₗ[ℤ] ℤ ⊗[ℤ] (Fin 3 → ℤ) :=
  { toFun := fun z ↦ z ⊗ₜ[ℤ] Pi.single idx 1, map_add' := fun x y ↦ add_tmul x y _,
    map_smul' := fun _ _ ↦ by simp [smul_tmul'] }

private lemma intBasisVec_apply (idx : Fin 3) (z : ℤ) :
    intBasisVec idx z = z ⊗ₜ[ℤ] Pi.single idx 1 := rfl

private noncomputable def intStep0Hom (idx : Fin 3) :
    (intCompleteFlag3 0).toSubmodule →ₗ[ℤ]
      (ℤ ⊗[ℤ] (Fin 3 → ℤ)) ⧸ (intCompleteFlag3 0).toSubmodule :=
  (intCompleteFlag3 0).toSubmodule.mkQ ∘ₗ intBasisVec idx ∘ₗ intCoord3 2 ∘ₗ
    (intCompleteFlag3 0).toSubmodule.subtype

private lemma one_tmul_single2_mem_zero :
    ((1 : ℤ) ⊗ₜ[ℤ] (Pi.single 2 1 : Fin 3 → ℤ)) ∈ (intCompleteFlag3 0).toSubmodule := by
  rw [mem_intCompleteFlag3_zero_iff]
  ext j
  fin_cases j <;> simp [intProjFirstTwo, intCoord3_tmul]

private lemma intStep0Hom_one_ne_zero :
    intStep0Hom 1 ⟨1 ⊗ₜ Pi.single 2 1, one_tmul_single2_mem_zero⟩ ≠ 0 := fun heval ↦ by
  dsimp only [intStep0Hom, LinearMap.comp_apply, Submodule.coe_subtype] at heval
  rw [intCoord3_tmul, Pi.single_eq_same, mul_one, intBasisVec_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, mem_intCompleteFlag3_zero_iff] at heval
  have h1 := congrFun heval 1
  simp [intProjFirstTwo, intCoord3_tmul] at h1

/-- Non-vacuity witness over `[Nontrivial ℤ]`: there exists a nonzero tangent vector in
`flagTangentSubmodule intCompleteFlag3_nested` producing a nontrivial dual-number flag deformation
distinct from the zero-section lift. -/
theorem exists_nontrivial_flagDualNumber_deformation_int :
    ∃ ϑ : flagTangentSubmodule intCompleteFlag3_nested, ϑ ≠ 0 ∧
      (flagDualNumberFiberEquiv intCompleteFlag3_nested ϑ).1 ≠
        (flagDualNumberFiberEquiv intCompleteFlag3_nested 0).1 := by
  let raw := Fin.cases (motive := fun t : Fin 2 ↦ (intCompleteFlag3 t).toSubmodule →ₗ[ℤ]
      (ℤ ⊗[ℤ] (Fin 3 → ℤ)) ⧸ (intCompleteFlag3 t).toSubmodule) (intStep0Hom 1) (fun _ ↦ 0)
  have hmem : raw ∈ flagTangentSubmodule intCompleteFlag3_nested := by
    rw [mem_flagTangentSubmodule_iff_succ]
    intro t
    fin_cases t
    ext x
    change Submodule.factor (intCompleteFlag3_nested (Fin.zero_le 1)) (intStep0Hom 1 x) = 0
    dsimp only [intStep0Hom, LinearMap.comp_apply]
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_intCompleteFlag3_one_iff]
    simp [intBasisVec_apply, intCoord3_tmul]
  have hne : (⟨raw, hmem⟩ : flagTangentSubmodule intCompleteFlag3_nested) ≠ 0 := fun hzero ↦
    intStep0Hom_one_ne_zero (LinearMap.congr_fun (congrFun (congrArg Subtype.val hzero) 0) _)
  exact ⟨⟨raw, hmem⟩, hne, fun heq ↦
    hne ((flagDualNumberFiberEquiv intCompleteFlag3_nested).injective (Subtype.ext heq))⟩

/-- Non-tautology witness over `[Nontrivial ℤ]`: there exists a tuple of `ℤ`-linear maps on
`intCompleteFlag3` failing `IsFlagTangentCompatible`. -/
theorem exists_not_isFlagTangentCompatible_int :
    ∃ θ : ∀ t : Fin 2, (intCompleteFlag3 t).toSubmodule →ₗ[ℤ]
        ℤ ⊗[ℤ] ((ℤ ⊗[ℤ] (Fin 3 → ℤ)) ⧸ (intCompleteFlag3 t).toSubmodule),
      ¬ IsFlagTangentCompatible intCompleteFlag3_nested θ := by
  let raw := Fin.cases (motive := fun t : Fin 2 ↦ (intCompleteFlag3 t).toSubmodule →ₗ[ℤ]
      (ℤ ⊗[ℤ] (Fin 3 → ℤ)) ⧸ (intCompleteFlag3 t).toSubmodule) (intStep0Hom 0) (fun _ ↦ 0)
  refine ⟨fun t ↦ (TensorProduct.lid ℤ _).symm.toLinearMap ∘ₗ raw t, fun hcomp ↦ ?_⟩
  have h01 := hcomp (Fin.zero_le 1)
  have happ := congrArg (TensorProduct.lid ℤ _)
    (LinearMap.congr_fun h01 ⟨1 ⊗ₜ Pi.single 2 1, one_tmul_single2_mem_zero⟩)
  change TensorProduct.lid ℤ _ ((Submodule.factor _).lTensor ℤ
    ((1 : ℤ) ⊗ₜ[ℤ] intStep0Hom 0 ⟨1 ⊗ₜ Pi.single 2 1, one_tmul_single2_mem_zero⟩)) = 0 at happ
  rw [LinearMap.lTensor_tmul, TensorProduct.lid_tmul, one_smul] at happ
  dsimp only [intStep0Hom, LinearMap.comp_apply, Submodule.coe_subtype] at happ
  rw [Submodule.factor_mk, intCoord3_tmul, Pi.single_eq_same, mul_one, intBasisVec_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_intCompleteFlag3_one_iff] at happ
  simp [intCoord3_tmul] at happ

end IntWitnesses

end PaperLib.AlgebraicGeometry.FlagVariety
