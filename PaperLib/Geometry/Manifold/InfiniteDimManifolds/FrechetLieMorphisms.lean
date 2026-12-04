/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.FrechetManifold
public import PaperLib.Geometry.Lie.FrechetLieGroup
public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.BastianiFrechetCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Fréchet Lie Group Morphisms, Regularity Invariance, Products, and Exponential Map

Smooth morphisms and isomorphisms of Michal–Bastiani Fréchet Lie groups, the identity-tangent
functor `FrechetLie.derivAtOne`, functorial invariance of Omori–Milnor–Schmeding regularity under
smooth Lie group and continuous Lie algebra isomorphisms, finite products of Fréchet Lie groups,
the canonical exponential map `FrechetLie.frechetExp` on regular Fréchet Lie groups, and an
unconditional infinite-dimensional witness, proved under standard Lean axioms.

## Main declarations

- `FrechetLie.FrechetLieGroupMorphism`, `FrechetLie.FrechetLieGroupMorphism.id`,
  `FrechetLie.FrechetLieGroupMorphism.comp`, `FrechetLie.FrechetLieGroupIso`,
  `FrechetLie.FrechetLieGroupIso.refl`, `FrechetLie.FrechetLieGroupIso.symm`,
  `FrechetLie.FrechetLieGroupIso.trans`, `FrechetLie.FrechetLieGroupIso.toMorphism`,
  `FrechetLie.FrechetLieGroupIso.symmMorphism`, `FrechetLie.FrechetLieGroupIso.toHomeomorph`.
- `FrechetLie.derivAtOne`, `FrechetLie.derivAtOne_def`, `FrechetLie.derivAtOne_id`,
  `FrechetLie.derivAtOne_comp`, `FrechetLie.derivAtOneCLE`,
  `FrechetLie.isRegularFrechetLieGroup_of_iso`,
  `FrechetLie.isInfiniteDimRegularFrechetLieGroup_of_iso`.
- `FrechetLie.isFrechetLieGroup_prod`, `FrechetLie.frechetExp`, `FrechetLie.frechetExp_def`,
  `FrechetLie.frechetExp_zero`, `FrechetLie.frechetExp_add_smul`, `FrechetLie.frechetExp_neg`,
  `FrechetLie.isSmooth_frechetExp`, `FrechetLie.frechetExp_multiplicative_eq`.
- `FrechetLie.frechetExp_natPi_witness`.
-/

public section

open Filter Set Topology OpenPartialHomeomorph
open scoped ContDiff

namespace FrechetLie

/-! ### Private calculus helpers for open covers and 1D curve chain rules -/

section PrivateCalculus

private theorem hasDerivAt_comp_real_left {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {ψ : ℝ → F} {w : F} {f : ℝ → ℝ} {a t₀ : ℝ}
    (hψ : HasDerivAt ψ w (f t₀)) (hf : HasDerivAt f a t₀) :
    HasDerivAt (ψ ∘ f) (a • w) t₀ := by
  have h1 := (hasDerivAt_iff_hasFDerivAt.mp hψ).comp t₀ (hasDerivAt_iff_hasFDerivAt.mp hf)
  rw [hasDerivAt_iff_hasFDerivAt]
  convert h1 using 1
  ext; simp [smul_smul, mul_comm]

private theorem hasDerivAt_comp_hasDirectionalDerivAt {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [PolynormableSpace ℝ F]
    {γ : ℝ → E} {v : E} {t₀ : ℝ}
    {g : E → F} {dg : E → E →L[ℝ] F} {U : Set E}
    (hU : U ∈ 𝓝 (γ t₀)) (hγ : HasDerivAt γ v t₀)
    (hg : ∀ y ∈ U, BastianiDiff.HasDirectionalDerivAt g (dg y) y)
    (hdg_cont : ContinuousOn (fun p : E × E ↦ dg p.1 p.2) (U ×ˢ Set.univ)) :
    HasDerivAt (g ∘ γ) (dg (γ t₀) v) t₀ := by
  have hγ_dir : BastianiDiff.HasDirectionalDerivAt γ
      (ContinuousLinearMap.toSpanSingleton ℝ v) t₀ := by
    rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro s
    have haff : HasDerivAt (fun τ : ℝ ↦ t₀ + τ * s) s 0 := by
      have hmul : HasDerivAt (fun τ : ℝ ↦ τ * s) s 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
      simpa [add_comm] using hmul.const_add t₀
    have hcomp := hasDerivAt_comp_real_left (f := fun τ : ℝ ↦ t₀ + τ * s) (a := s)
      (by simpa using hγ) haff
    simpa [Function.comp_def, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply] using hcomp
  have h1 := (hγ_dir.comp hU hg hdg_cont).hasDerivAt 1
  have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have hshift := hasDerivAt_comp_real_left (f := fun t : ℝ ↦ t - t₀) (a := 1)
    (by simpa [sub_self] using h1) hsub
  simpa [Function.comp_def, one_smul, add_sub_cancel] using hshift

private theorem hasDerivAt_congr_eventually {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F]
    {g₁ g₂ : ℝ → F} {w : F} {t₀ : ℝ} (h : g₁ =ᶠ[𝓝 t₀] g₂) (hg : HasDerivAt g₁ w t₀) :
    HasDerivAt g₂ w t₀ :=
  (hasDerivAt_iff_hasFDerivAt.mp hg).congr_of_eventuallyEq h.symm |> hasDerivAt_iff_hasFDerivAt.mpr

end PrivateCalculus

/-! ### Section 1: Fréchet Lie Group Morphisms, Identity-Tangent Functor, and Regularity -/

section MorphismsAndFunctor

/-- A **Fréchet Lie group morphism** `φ : G → H` between Fréchet Lie groups modeled on `E` and `F`
is a group homomorphism whose underlying map is Michal–Bastiani smooth (`FrechetLie.IsSmooth`). -/
@[ext]
structure FrechetLieGroupMorphism (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    (H : Type*) [Group H] [TopologicalSpace H] [ChartedSpace F H] where
  /-- Underlying group homomorphism `G →* H`. -/
  toMonoidHom : G →* H
  /-- Michal–Bastiani smoothness of the underlying group homomorphism. -/
  isSmooth : IsSmooth E F toMonoidHom

namespace FrechetLieGroupMorphism

section BasicAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
  {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]

instance : CoeFun (FrechetLieGroupMorphism E G F H) (fun _ ↦ G → H) :=
  ⟨fun φ ↦ φ.toMonoidHom⟩

/-- Constructor application formula for `FrechetLieGroupMorphism`. -/
@[simp]
theorem mk_apply (f : G →* H) (hf : IsSmooth E F f) (g : G) :
    (⟨f, hf⟩ : FrechetLieGroupMorphism E G F H) g = f g :=
  rfl

/-- Every `FrechetLieGroupMorphism` preserves the group identity. -/
@[simp, grind =]
theorem map_one (φ : FrechetLieGroupMorphism E G F H) : φ 1 = 1 :=
  φ.toMonoidHom.map_one

/-- Every `FrechetLieGroupMorphism` preserves group multiplication. -/
@[simp, grind =]
theorem map_mul (φ : FrechetLieGroupMorphism E G F H) (a b : G) :
    φ (a * b) = φ a * φ b :=
  φ.toMonoidHom.map_mul a b

/-- Every `FrechetLieGroupMorphism` preserves group inversion. -/
@[simp, grind =]
theorem map_inv (φ : FrechetLieGroupMorphism E G F H) (a : G) :
    φ a⁻¹ = (φ a)⁻¹ :=
  φ.toMonoidHom.map_inv a

/-- Every `FrechetLieGroupMorphism` is globally continuous. -/
theorem continuous (φ : FrechetLieGroupMorphism E G F H) : Continuous φ :=
  φ.isSmooth.continuous

end BasicAPI

/-- The identity Fréchet Lie group morphism on `G`. -/
@[expose]
def id (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FrechetLieGroupMorphism E G E G where
  toMonoidHom := MonoidHom.id G
  isSmooth := IsSmooth.id

/-- Definitional characterization of `FrechetLieGroupMorphism.id`. -/
theorem id_def (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FrechetLieGroupMorphism.id E G =
      { toMonoidHom := MonoidHom.id G, isSmooth := IsSmooth.id } :=
  rfl

/-- Pointwise evaluation of `FrechetLieGroupMorphism.id`. -/
@[simp, grind =]
theorem id_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] (g : G) :
    FrechetLieGroupMorphism.id E G g = g :=
  rfl

/-- Composition `ψ.comp φ` of two Fréchet Lie group morphisms. -/
@[expose]
def comp {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    {K : Type*} [AddCommGroup K] [Module ℝ K] [TopologicalSpace K]
    [PolynormableSpace ℝ K]
    {L : Type*} [Group L] [TopologicalSpace L] [ChartedSpace K L]
    (ψ : FrechetLieGroupMorphism F H K L) (φ : FrechetLieGroupMorphism E G F H) :
    FrechetLieGroupMorphism E G K L where
  toMonoidHom := ψ.toMonoidHom.comp φ.toMonoidHom
  isSmooth := ψ.isSmooth.comp φ.isSmooth

/-- Definitional characterization of `FrechetLieGroupMorphism.comp`. -/
theorem comp_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    {K : Type*} [AddCommGroup K] [Module ℝ K] [TopologicalSpace K]
    [PolynormableSpace ℝ K]
    {L : Type*} [Group L] [TopologicalSpace L] [ChartedSpace K L]
    (ψ : FrechetLieGroupMorphism F H K L) (φ : FrechetLieGroupMorphism E G F H) :
    ψ.comp φ =
      { toMonoidHom := ψ.toMonoidHom.comp φ.toMonoidHom
        isSmooth := ψ.isSmooth.comp φ.isSmooth } :=
  rfl

/-- Pointwise evaluation of `FrechetLieGroupMorphism.comp`. -/
@[simp, grind =]
theorem comp_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    {K : Type*} [AddCommGroup K] [Module ℝ K] [TopologicalSpace K]
    [PolynormableSpace ℝ K]
    {L : Type*} [Group L] [TopologicalSpace L] [ChartedSpace K L]
    (ψ : FrechetLieGroupMorphism F H K L) (φ : FrechetLieGroupMorphism E G F H) (g : G) :
    (ψ.comp φ) g = ψ (φ g) :=
  rfl

/-- Right identity law for `FrechetLieGroupMorphism.comp`. -/
@[simp]
theorem comp_id {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PolynormableSpace ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    (φ : FrechetLieGroupMorphism E G F H) :
    φ.comp (FrechetLieGroupMorphism.id E G) = φ := by
  ext g; rfl

/-- Left identity law for `FrechetLieGroupMorphism.comp`. -/
@[simp]
theorem id_comp {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [PolynormableSpace ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    (φ : FrechetLieGroupMorphism E G F H) :
    (FrechetLieGroupMorphism.id F H).comp φ = φ := by
  ext g; rfl

end FrechetLieGroupMorphism

/-- A **Fréchet Lie group isomorphism** `Φ : G ≃ H` between Fréchet Lie groups modeled on `E` and
`F` is a group isomorphism `G ≃* H` whose forward and inverse maps are both Michal–Bastiani
smooth. -/
@[ext]
structure FrechetLieGroupIso (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    (H : Type*) [Group H] [TopologicalSpace H] [ChartedSpace F H] where
  /-- Underlying group isomorphism `G ≃* H`. -/
  toMulEquiv : G ≃* H
  /-- Michal–Bastiani smoothness of the forward map `G → H`. -/
  isSmooth_toFun : IsSmooth E F toMulEquiv
  /-- Michal–Bastiani smoothness of the inverse map `H → G`. -/
  isSmooth_invFun : IsSmooth F E toMulEquiv.symm

namespace FrechetLieGroupIso

section BasicAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
  {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]

instance : CoeFun (FrechetLieGroupIso E G F H) (fun _ ↦ G → H) :=
  ⟨fun Φ ↦ Φ.toMulEquiv⟩

/-- Every `FrechetLieGroupIso` preserves the group identity. -/
@[simp, grind =]
theorem map_one (Φ : FrechetLieGroupIso E G F H) : Φ 1 = 1 :=
  Φ.toMulEquiv.map_one

/-- Every `FrechetLieGroupIso` preserves group multiplication. -/
@[simp, grind =]
theorem map_mul (Φ : FrechetLieGroupIso E G F H) (a b : G) :
    Φ (a * b) = Φ a * Φ b :=
  Φ.toMulEquiv.map_mul a b

/-- Every `FrechetLieGroupIso` preserves group inversion. -/
@[simp, grind =]
theorem map_inv (Φ : FrechetLieGroupIso E G F H) (a : G) :
    Φ a⁻¹ = (Φ a)⁻¹ :=
  Φ.toMulEquiv.map_inv a

/-- Inverse Fréchet Lie group isomorphism `Φ.symm : H ≃ G`. -/
@[expose]
def symm (Φ : FrechetLieGroupIso E G F H) : FrechetLieGroupIso F H E G where
  toMulEquiv := Φ.toMulEquiv.symm
  isSmooth_toFun := Φ.isSmooth_invFun
  isSmooth_invFun := Φ.isSmooth_toFun

/-- Definitional characterization of `FrechetLieGroupIso.symm`. -/
theorem symm_def (Φ : FrechetLieGroupIso E G F H) :
    Φ.symm =
      { toMulEquiv := Φ.toMulEquiv.symm
        isSmooth_toFun := Φ.isSmooth_invFun
        isSmooth_invFun := Φ.isSmooth_toFun } :=
  rfl

/-- Left inverse cancellation for `FrechetLieGroupIso`. -/
@[simp, grind =]
theorem symm_apply_apply (Φ : FrechetLieGroupIso E G F H) (g : G) :
    Φ.symm (Φ g) = g :=
  Φ.toMulEquiv.symm_apply_apply g

/-- Right inverse cancellation for `FrechetLieGroupIso`. -/
@[simp, grind =]
theorem apply_symm_apply (Φ : FrechetLieGroupIso E G F H) (h : H) :
    Φ (Φ.symm h) = h :=
  Φ.toMulEquiv.apply_symm_apply h

/-- Forgetful morphism `Φ.toMorphism : FrechetLieGroupMorphism E G F H`. -/
@[expose]
def toMorphism (Φ : FrechetLieGroupIso E G F H) : FrechetLieGroupMorphism E G F H where
  toMonoidHom := Φ.toMulEquiv.toMonoidHom
  isSmooth := Φ.isSmooth_toFun

/-- Definitional characterization of `FrechetLieGroupIso.toMorphism`. -/
theorem toMorphism_def (Φ : FrechetLieGroupIso E G F H) :
    Φ.toMorphism =
      { toMonoidHom := Φ.toMulEquiv.toMonoidHom, isSmooth := Φ.isSmooth_toFun } :=
  rfl

/-- Pointwise evaluation of `FrechetLieGroupIso.toMorphism`. -/
@[simp, grind =]
theorem toMorphism_apply (Φ : FrechetLieGroupIso E G F H) (g : G) :
    Φ.toMorphism g = Φ g :=
  rfl

/-- Inverse morphism `Φ.symmMorphism : FrechetLieGroupMorphism F H E G`. -/
@[expose]
def symmMorphism (Φ : FrechetLieGroupIso E G F H) : FrechetLieGroupMorphism F H E G :=
  Φ.symm.toMorphism

/-- Definitional characterization of `FrechetLieGroupIso.symmMorphism`. -/
theorem symmMorphism_def (Φ : FrechetLieGroupIso E G F H) :
    Φ.symmMorphism = Φ.symm.toMorphism :=
  rfl

/-- Pointwise evaluation of `FrechetLieGroupIso.symmMorphism`. -/
@[simp, grind =]
theorem symmMorphism_apply (Φ : FrechetLieGroupIso E G F H) (h : H) :
    Φ.symmMorphism h = Φ.symm h :=
  rfl

/-- Underlying homeomorphism `G ≃ₜ H` of a Fréchet Lie group isomorphism. -/
@[expose]
def toHomeomorph (Φ : FrechetLieGroupIso E G F H) : G ≃ₜ H where
  toEquiv := Φ.toMulEquiv.toEquiv
  continuous_toFun := Φ.isSmooth_toFun.continuous
  continuous_invFun := Φ.isSmooth_invFun.continuous

/-- Definitional characterization of `FrechetLieGroupIso.toHomeomorph`. -/
theorem toHomeomorph_def (Φ : FrechetLieGroupIso E G F H) :
    Φ.toHomeomorph =
      { toEquiv := Φ.toMulEquiv.toEquiv
        continuous_toFun := Φ.isSmooth_toFun.continuous
        continuous_invFun := Φ.isSmooth_invFun.continuous } :=
  rfl

/-- Pointwise forward evaluation of `FrechetLieGroupIso.toHomeomorph`. -/
@[simp, grind =]
theorem toHomeomorph_apply (Φ : FrechetLieGroupIso E G F H) (g : G) :
    Φ.toHomeomorph g = Φ g :=
  rfl

/-- Pointwise inverse evaluation of `FrechetLieGroupIso.toHomeomorph`. -/
@[simp, grind =]
theorem toHomeomorph_symm_apply (Φ : FrechetLieGroupIso E G F H) (h : H) :
    Φ.toHomeomorph.symm h = Φ.symm h :=
  rfl

end BasicAPI

/-- Identity Fréchet Lie group isomorphism on `G`. -/
@[expose]
def refl (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FrechetLieGroupIso E G E G where
  toMulEquiv := MulEquiv.refl G
  isSmooth_toFun := IsSmooth.id
  isSmooth_invFun := IsSmooth.id

/-- Definitional characterization of `FrechetLieGroupIso.refl`. -/
theorem refl_def (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FrechetLieGroupIso.refl E G =
      { toMulEquiv := MulEquiv.refl G, isSmooth_toFun := IsSmooth.id,
        isSmooth_invFun := IsSmooth.id } :=
  rfl

/-- Pointwise evaluation of `FrechetLieGroupIso.refl`. -/
@[simp, grind =]
theorem refl_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] (g : G) :
    FrechetLieGroupIso.refl E G g = g :=
  rfl

/-- Composition `Φ.trans Ψ` of two Fréchet Lie group isomorphisms. -/
@[expose]
def trans {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    {K : Type*} [AddCommGroup K] [Module ℝ K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [PolynormableSpace ℝ K]
    {L : Type*} [Group L] [TopologicalSpace L] [ChartedSpace K L]
    (Φ : FrechetLieGroupIso E G F H) (Ψ : FrechetLieGroupIso F H K L) :
    FrechetLieGroupIso E G K L where
  toMulEquiv := Φ.toMulEquiv.trans Ψ.toMulEquiv
  isSmooth_toFun := Ψ.isSmooth_toFun.comp Φ.isSmooth_toFun
  isSmooth_invFun := Φ.isSmooth_invFun.comp Ψ.isSmooth_invFun

/-- Definitional characterization of `FrechetLieGroupIso.trans`. -/
theorem trans_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    {K : Type*} [AddCommGroup K] [Module ℝ K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [PolynormableSpace ℝ K]
    {L : Type*} [Group L] [TopologicalSpace L] [ChartedSpace K L]
    (Φ : FrechetLieGroupIso E G F H) (Ψ : FrechetLieGroupIso F H K L) :
    Φ.trans Ψ =
      { toMulEquiv := Φ.toMulEquiv.trans Ψ.toMulEquiv
        isSmooth_toFun := Ψ.isSmooth_toFun.comp Φ.isSmooth_toFun
        isSmooth_invFun := Φ.isSmooth_invFun.comp Ψ.isSmooth_invFun } :=
  rfl

/-- Pointwise evaluation of `FrechetLieGroupIso.trans`. -/
@[simp, grind =]
theorem trans_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    {K : Type*} [AddCommGroup K] [Module ℝ K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [PolynormableSpace ℝ K]
    {L : Type*} [Group L] [TopologicalSpace L] [ChartedSpace K L]
    (Φ : FrechetLieGroupIso E G F H) (Ψ : FrechetLieGroupIso F H K L) (g : G) :
    (Φ.trans Ψ) g = Ψ (Φ g) :=
  rfl

end FrechetLieGroupIso

/-- The **identity-tangent functor** `derivAtOne φ : E →L[ℝ] F` of a Fréchet Lie group morphism
`φ : G → H`, defined as the canonical directional derivative at `0 ∈ E` of the coordinate
representation `chartAt F (1 : H) ∘ φ ∘ (chartAt E (1 : G)).symm`. -/
@[expose]
noncomputable def derivAtOne {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    (φ : FrechetLieGroupMorphism E G F H) : E →L[ℝ] F :=
  BastianiDiff.bastianiDeriv (chartAt F (1 : H) ∘ φ ∘ (chartAt E (1 : G)).symm) 0

/-- Definitional characterization of `FrechetLie.derivAtOne`. -/
theorem derivAtOne_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    (φ : FrechetLieGroupMorphism E G F H) :
    derivAtOne φ =
      BastianiDiff.bastianiDeriv (chartAt F (1 : H) ∘ φ ∘ (chartAt E (1 : G)).symm) 0 :=
  rfl

private theorem hasDirectionalDerivAt_derivAtOne {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    (φ : FrechetLieGroupMorphism E G F H)
    (hG1 : chartAt E (1 : G) 1 = 0) (_ : chartAt F (1 : H) 1 = 0) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧
      W ⊆ (chartAt E (1 : G)).target ∩
        (chartAt E (1 : G)).symm ⁻¹' (φ ⁻¹' (chartAt F (1 : H)).source) ∧
      BastianiDiff.ContDiffOn ⊤ (chartAt F (1 : H) ∘ φ ∘ (chartAt E (1 : G)).symm) W ∧
      BastianiDiff.HasDirectionalDerivAt
        (chartAt F (1 : H) ∘ φ ∘ (chartAt E (1 : G)).symm) (derivAtOne φ) 0 := by
  obtain ⟨_, U, hU_open, h1U, hU_sub, hU_cd⟩ := isSmooth_iff.mp φ.isSmooth 1
  have hφ1 : φ 1 = 1 := φ.map_one
  let eG := chartAt E (1 : G)
  let eH := chartAt F (1 : H)
  let W : Set E := eG '' U
  have hU_sub_eG : U ⊆ eG.source := hU_sub.trans inter_subset_left
  have hW_open : IsOpen W := (eG.isOpen_image_iff_of_subset_source hU_sub_eG).mpr hU_open
  have h0W : (0 : E) ∈ W := hG1 ▸ mem_image_of_mem eG h1U
  have hW_sub : W ⊆ eG.target ∩ eG.symm ⁻¹' (φ ⁻¹' eH.source) := by
    rintro x ⟨g, hgU, rfl⟩
    refine ⟨eG.map_source (hU_sub_eG hgU), ?_⟩
    rw [mem_preimage, mem_preimage, eG.left_inv (hU_sub_eG hgU)]
    have h2 := (hU_sub hgU).2
    rw [mem_preimage, hφ1] at h2
    exact h2
  have hW_cd : BastianiDiff.ContDiffOn ⊤ (eH ∘ φ ∘ eG.symm) W := by
    simpa only [eG, eH, W, hφ1] using hU_cd
  have hdir : BastianiDiff.HasDirectionalDerivAt (eH ∘ φ ∘ eG.symm)
      (BastianiDiff.bastianiDeriv (eH ∘ φ ∘ eG.symm) 0) 0 :=
    (hW_cd.of_le le_top).hasDirectionalDerivAt_bastianiDeriv h0W
  exact ⟨W, hW_open, h0W, hW_sub, hW_cd, hdir⟩

/-- **Functoriality at identities**: when the preferred chart at `1 : G` sends `1 ↦ 0`,
`derivAtOne (FrechetLieGroupMorphism.id E G) = ContinuousLinearMap.id ℝ E`. -/
@[simp]
theorem derivAtOne_id {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (hG1 : chartAt E (1 : G) 1 = 0) :
    derivAtOne (FrechetLieGroupMorphism.id E G) = ContinuousLinearMap.id ℝ E := by
  let e := chartAt E (1 : G)
  have hopen : IsOpen e.target := e.open_target
  have h0_mem : (0 : E) ∈ e.target := hG1 ▸ e.map_source (mem_chart_source E 1)
  have hev : (e ∘ (FrechetLieGroupMorphism.id E G : G → G) ∘ e.symm) =ᶠ[𝓝 (0 : E)] id := by
    filter_upwards [hopen.mem_nhds h0_mem] with x hx
    change e (e.symm x) = x
    exact e.right_inv hx
  have hid_dir : BastianiDiff.HasDirectionalDerivAt
      (e ∘ (FrechetLieGroupMorphism.id E G : G → G) ∘ e.symm)
      (ContinuousLinearMap.id ℝ E) 0 :=
    (BastianiDiff.HasDirectionalDerivAt.id 0).congr_of_eventuallyEq hev
  exact hid_dir.bastianiDeriv

/-- **Chain rule for `derivAtOne`**: when the preferred identity charts on `G`, `H`, `L` send
`1 ↦ 0`, `derivAtOne (ψ.comp φ) = (derivAtOne ψ).comp (derivAtOne φ)`. -/
theorem derivAtOne_comp {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    {K : Type*} [AddCommGroup K] [Module ℝ K] [TopologicalSpace K]
    [PolynormableSpace ℝ K] [T2Space K]
    {L : Type*} [Group L] [TopologicalSpace L] [ChartedSpace K L]
    (ψ : FrechetLieGroupMorphism F H K L) (φ : FrechetLieGroupMorphism E G F H)
    (hG1 : chartAt E (1 : G) 1 = 0) (hH1 : chartAt F (1 : H) 1 = 0)
    (hL1 : chartAt K (1 : L) 1 = 0) :
    derivAtOne (ψ.comp φ) = (derivAtOne ψ).comp (derivAtOne φ) := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ K
  let eG := chartAt E (1 : G)
  let eH := chartAt F (1 : H)
  let eL := chartAt K (1 : L)
  let f_coord := eH ∘ φ ∘ eG.symm
  let g_coord := eL ∘ ψ ∘ eH.symm
  obtain ⟨W_G, hWG_open, h0WG, hWG_sub, _, hf_dir⟩ := hasDirectionalDerivAt_derivAtOne φ hG1 hH1
  obtain ⟨W_H, hWH_open, h0WH, _, hWH_cd, _⟩ := hasDirectionalDerivAt_derivAtOne ψ hH1 hL1
  have hf0 : f_coord 0 = 0 := by
    have hsymm0 : eG.symm 0 = 1 := by
      have h := eG.left_inv (mem_chart_source E (1 : G))
      simpa only [eG, hG1] using h
    change eH (φ (eG.symm 0)) = 0
    rw [hsymm0, φ.map_one]
    exact hH1
  have hWH_cd1 : BastianiDiff.ContDiffOn 1 g_coord W_H := hWH_cd.of_le le_top
  have hg_all : ∀ y ∈ W_H,
      BastianiDiff.HasDirectionalDerivAt g_coord (BastianiDiff.bastianiDeriv g_coord y) y :=
    fun _ hy ↦ hWH_cd1.hasDirectionalDerivAt_bastianiDeriv hy
  have hdg_cont : ContinuousOn
      (fun q : F × F ↦ BastianiDiff.bastianiDeriv g_coord q.1 q.2) (W_H ×ˢ Set.univ) :=
    BastianiDiff.contDiffOn_zero_iff.mp
      (BastianiDiff.contDiffOn_nat_iff.mpr (hWH_cd1.contDiffOnNat_bastianiDeriv (m := 0) hWH_open))
  have hcomp_dir : BastianiDiff.HasDirectionalDerivAt (g_coord ∘ f_coord)
      ((BastianiDiff.bastianiDeriv g_coord (f_coord 0)).comp (derivAtOne φ)) 0 :=
    hf_dir.comp (hf0 ▸ hWH_open.mem_nhds h0WH) hg_all hdg_cont
  rw [hf0] at hcomp_dir
  have hev : (eL ∘ (ψ.comp φ : G → L) ∘ eG.symm) =ᶠ[𝓝 (0 : E)] (g_coord ∘ f_coord) := by
    filter_upwards [hWG_open.mem_nhds h0WG] with x hx
    have hx_src : φ (eG.symm x) ∈ eH.source := (hWG_sub hx).2
    change eL (ψ (φ (eG.symm x))) = eL (ψ (eH.symm (eH (φ (eG.symm x)))))
    rw [eH.left_inv hx_src]
  exact (hcomp_dir.congr_of_eventuallyEq hev).bastianiDeriv

/-- Induced continuous linear equivalence `derivAtOneCLE Φ : E ≃L[ℝ] F` of a Fréchet Lie group
isomorphism `Φ : G ≃ H` between Fréchet spaces when both preferred identity charts send `1 ↦ 0`. -/
@[expose]
noncomputable def derivAtOneCLE {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [hE : IsFrechetSpace ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [hF : IsFrechetSpace ℝ F] {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    (Φ : FrechetLieGroupIso E G F H)
    (hG1 : chartAt E (1 : G) 1 = 0) (hH1 : chartAt F (1 : H) 1 = 0) :
    E ≃L[ℝ] F := by
  have := hE.isUniformAddGroup; have := hE.t2Space
  have := hF.isUniformAddGroup; have := hF.t2Space
  refine ContinuousLinearEquiv.equivOfInverse
    (derivAtOne Φ.toMorphism) (derivAtOne Φ.symmMorphism) ?_ ?_
  · intro x
    have hcomp : Φ.symmMorphism.comp Φ.toMorphism = FrechetLieGroupMorphism.id E G := by
      ext g; exact Φ.symm_apply_apply g
    have hd := derivAtOne_comp Φ.symmMorphism Φ.toMorphism hG1 hH1 hG1
    rw [hcomp, derivAtOne_id hG1] at hd
    exact DFunLike.congr_fun hd.symm x
  · intro y
    have hcomp : Φ.toMorphism.comp Φ.symmMorphism = FrechetLieGroupMorphism.id F H := by
      ext h; exact Φ.apply_symm_apply h
    have hd := derivAtOne_comp Φ.toMorphism Φ.symmMorphism hH1 hG1 hH1
    rw [hcomp, derivAtOne_id hH1] at hd
    exact DFunLike.congr_fun hd.symm y

/-- Definitional forward evaluation of `FrechetLie.derivAtOneCLE`. -/
@[simp, grind =]
theorem derivAtOneCLE_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsFrechetSpace ℝ F] {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    (Φ : FrechetLieGroupIso E G F H)
    (hG1 : chartAt E (1 : G) 1 = 0) (hH1 : chartAt F (1 : H) 1 = 0) (x : E) :
    derivAtOneCLE Φ hG1 hH1 x = derivAtOne Φ.toMorphism x :=
  rfl

/-- Definitional inverse evaluation of `FrechetLie.derivAtOneCLE`. -/
@[simp, grind =]
theorem derivAtOneCLE_symm_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsFrechetSpace ℝ F] {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    (Φ : FrechetLieGroupIso E G F H)
    (hG1 : chartAt E (1 : G) 1 = 0) (hH1 : chartAt F (1 : H) 1 = 0) (y : F) :
    (derivAtOneCLE Φ hG1 hH1).symm y = derivAtOne Φ.symmMorphism y :=
  rfl

private theorem isFrechetLieGroup_of_iso {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [hG : IsFrechetLieGroup E G]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [hmfld : IsSmoothFrechetManifold F H]
    (Φ : FrechetLieGroupIso E G F H) :
    IsFrechetLieGroup F H := by
  have := hE.isUniformAddGroup
  have := hF.isUniformAddGroup
  let instCS_H : ChartedSpace (F × F) (H × H) := prodChartedSpaceDirect (E := F) (F := F) H H
  let instCS_G : ChartedSpace (E × E) (G × G) := prodChartedSpaceDirect (E := E) (F := E) G G
  have hpair : @IsSmooth (F × F) _ _ _ (E × E) _ _ _ _ (H × H) (G × G) _ instCS_H _ instCS_G
      (fun p : H × H ↦ (Φ.symm p.1, Φ.symm p.2)) :=
    (Φ.isSmooth_invFun.comp (IsSmooth.fst (E := F) (F := F) (M := H) (N := H))).prodMk
      (Φ.isSmooth_invFun.comp (IsSmooth.snd (E := F) (F := F) (M := H) (N := H)))
  have hdivG : @IsSmooth (F × F) _ _ _ E _ _ _ _ (H × H) G _ instCS_H _ _
      (fun p : H × H ↦ Φ.symm p.1 * (Φ.symm p.2)⁻¹) :=
    IsSmooth.comp (F := E × E) (G := E) (M := H × H) (N := G × G) (P := G) hG.isSmooth_div hpair
  have hdivH : @IsSmooth (F × F) _ _ _ F _ _ _ _ (H × H) H _ instCS_H _ _
      (fun p : H × H ↦ p.1 * p.2⁻¹) := by
    have hcomp := IsSmooth.comp (F := E) (G := F) (M := H × H) (N := G) (P := H)
      Φ.isSmooth_toFun hdivG
    have hfun : (fun p : H × H ↦ p.1 * p.2⁻¹) =
        (Φ ∘ fun p : H × H ↦ Φ.symm p.1 * (Φ.symm p.2)⁻¹) := by
      funext p; dsimp only [Function.comp_def]
      rw [Φ.map_mul, Φ.map_inv, Φ.apply_symm_apply, Φ.apply_symm_apply]
    rw [hfun]; exact hcomp
  exact @IsFrechetLieGroup.mk F _ _ _ _ H _ _ _ hmfld hdivH

private theorem hasDerivWithinAt_congr_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F]
    {g₁ g₂ : ℝ → F} {w : F} {s : Set ℝ} {t₀ : ℝ}
    (h : ∀ t ∈ s, g₁ t = g₂ t) (h₀ : g₁ t₀ = g₂ t₀)
    (hg : HasDerivWithinAt g₁ w s t₀) :
    HasDerivWithinAt g₂ w s t₀ := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at hg ⊢
  exact hg.congr_of_eventuallyEq
    (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (h t ht).symm) h₀.symm

private theorem hasDerivWithinAt_of_hasDerivAt_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {g : ℝ → F} {w : F} {s : Set ℝ} {t₀ : ℝ}
    (hg : HasDerivAt g w t₀) : HasDerivWithinAt g w s t₀ :=
  hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hasDerivAt_iff_hasFDerivAt.mp hg).hasFDerivWithinAt

private theorem hasDerivWithinAt_union_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F]
    {g : ℝ → F} {w : F} {s t : Set ℝ} {t₀ : ℝ}
    (hs : HasDerivWithinAt g w s t₀) (ht : HasDerivWithinAt g w t t₀) :
    HasDerivWithinAt g w (s ∪ t) t₀ := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_iff_isLittleOTVS] at hs ht ⊢
  rw [nhdsWithin_union]
  exact hs.sup ht

private theorem evol_one_eq_of_eqOn_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace E G]
    {L : Type*} [AddCommMonoid L] [Module ℝ L] [TopologicalSpace L]
    (ι : L ≃L[ℝ] E) (evol : C(ℝ, L) → ℝ → G)
    (hevol_spec : ∀ u : C(ℝ, L), IsRightEvolutionCurve ι u (evol u) ∧
      ∀ γ : ℝ → G, IsRightEvolutionCurve ι u γ → γ = evol u)
    {u₁ u₂ : C(ℝ, L)} (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, u₁ t = u₂ t) :
    evol u₁ 1 = evol u₂ 1 := by
  have hev1 := isRightEvolutionCurve_iff.mp (hevol_spec u₁).1
  have hev2 := isRightEvolutionCurve_iff.mp (hevol_spec u₂).1
  let eG := chartAt E (1 : G)
  let γ₃ : ℝ → G := fun t ↦
    if t ≤ 0 then evol u₂ t
    else if t ≤ 1 then evol u₁ t
    else evol u₂ t * (evol u₂ 1)⁻¹ * evol u₁ 1
  have h12 : Continuous (fun t : ℝ ↦
      if t ≤ 1 then evol u₁ t else evol u₂ t * (evol u₂ 1)⁻¹ * evol u₁ 1) :=
    Continuous.if_le hev1.1 ((hev2.1.mul continuous_const).mul continuous_const)
      continuous_id continuous_const fun t ht ↦ by
        subst ht; simp
  have hγ₃_cont : Continuous γ₃ :=
    Continuous.if_le hev2.1 h12 continuous_id continuous_const fun t ht ↦ by
      subst ht; simp [hev2.2.1, hev1.2.1]
  have hγ₃_zero : γ₃ 0 = 1 := by
    simp [γ₃, hev2.2.1]
  have hγ₃_ode : ∀ t₀ : ℝ,
      HasDerivAt (fun t : ℝ ↦ eG (γ₃ t * (γ₃ t₀)⁻¹)) (ι (u₂ t₀)) t₀ := by
    intro t₀
    rcases lt_trichotomy t₀ 0 with ht₀_neg | rfl | ht₀_pos
    · have hγ₃_t₀ : γ₃ t₀ = evol u₂ t₀ := ite_eq_left_iff.mpr fun h ↦ absurd ht₀_neg.le h
      have hev : (fun t : ℝ ↦ eG (evol u₂ t * (evol u₂ t₀)⁻¹)) =ᶠ[𝓝 t₀]
          (fun t : ℝ ↦ eG (γ₃ t * (γ₃ t₀)⁻¹)) := by
        filter_upwards [Iio_mem_nhds ht₀_neg] with t (ht : t < 0)
        have hγ₃_t : γ₃ t = evol u₂ t := ite_eq_left_iff.mpr fun h ↦ absurd ht.le h
        rw [hγ₃_t, hγ₃_t₀]
      exact hasDerivAt_congr_eventually hev (hev2.2.2 t₀)
    · have hleft : HasDerivWithinAt (fun t : ℝ ↦ eG (γ₃ t * (γ₃ 0)⁻¹)) (ι (u₂ 0)) (Iic 0) 0 := by
        refine hasDerivWithinAt_congr_tvs (fun t (ht : t ≤ 0) ↦ ?_) ?_
          (hasDerivWithinAt_of_hasDerivAt_tvs (hev2.2.2 0))
        · have hγ₃_t : γ₃ t = evol u₂ t := ite_eq_left_iff.mpr fun h ↦ absurd ht h
          rw [hγ₃_t, hγ₃_zero, hev2.2.1]
        · rw [hγ₃_zero, hev2.2.1]
      have h1 : HasDerivWithinAt (fun t : ℝ ↦ eG (evol u₁ t * (evol u₁ 0)⁻¹))
          (ι (u₂ 0)) (Ici 0) 0 := by
        rw [← hu_eq 0 ⟨le_refl 0, zero_le_one⟩]
        exact hasDerivWithinAt_of_hasDerivAt_tvs (hev1.2.2 0)
      have hright : HasDerivWithinAt (fun t : ℝ ↦ eG (γ₃ t * (γ₃ 0)⁻¹)) (ι (u₂ 0)) (Ici 0) 0 := by
        refine (hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
          ((hasDerivWithinAt_iff_hasFDerivWithinAt.mp h1).congr_of_eventuallyEq ?_
            (by rw [hγ₃_zero, hev1.2.1])))
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
          with t (ht_ge : 0 ≤ t) (ht_lt : t < 1)
        by_cases ht0 : t ≤ 0
        · have hteq : t = 0 := le_antisymm ht0 ht_ge
          subst hteq; simp [hγ₃_zero, hev1.2.1]
        · have hγ₃_t : γ₃ t = evol u₁ t := by
            dsimp only [γ₃]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht0),
              ite_eq_left_iff.mpr (fun h ↦ absurd ht_lt.le h)]
          rw [hγ₃_t, hγ₃_zero, hev1.2.1]
      have hunion := hasDerivWithinAt_union_tvs hleft hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_iff_hasFDerivWithinAt,
        hasFDerivWithinAt_univ, ← hasDerivAt_iff_hasFDerivAt] at hunion
      exact hunion
    · rcases lt_trichotomy t₀ 1 with ht₀_lt1 | rfl | ht₀_gt1
      · have hγ₃_t₀ : γ₃ t₀ = evol u₁ t₀ := by
          dsimp only [γ₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₀_pos)),
            ite_eq_left_iff.mpr (fun h ↦ absurd ht₀_lt1.le h)]
        have hev : (fun t : ℝ ↦ eG (evol u₁ t * (evol u₁ t₀)⁻¹)) =ᶠ[𝓝 t₀]
            (fun t : ℝ ↦ eG (γ₃ t * (γ₃ t₀)⁻¹)) := by
          filter_upwards [Ioo_mem_nhds ht₀_pos ht₀_lt1] with t ht
          have hγ₃_t : γ₃ t = evol u₁ t := by
            dsimp only [γ₃]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht.1)),
              ite_eq_left_iff.mpr (fun h ↦ absurd ht.2.le h)]
          rw [hγ₃_t, hγ₃_t₀]
        rw [← hu_eq t₀ ⟨ht₀_pos.le, ht₀_lt1.le⟩]
        exact hasDerivAt_congr_eventually hev (hev1.2.2 t₀)
      · have hγ₃_one : γ₃ 1 = evol u₁ 1 := by
          dsimp only [γ₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
            ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl 1) h)]
        have h1 : HasDerivWithinAt (fun t : ℝ ↦ eG (evol u₁ t * (evol u₁ 1)⁻¹))
            (ι (u₂ 1)) (Iic 1) 1 := by
          rw [← hu_eq 1 ⟨zero_le_one, le_refl 1⟩]
          exact hasDerivWithinAt_of_hasDerivAt_tvs (hev1.2.2 1)
        have hleft : HasDerivWithinAt (fun t : ℝ ↦ eG (γ₃ t * (γ₃ 1)⁻¹)) (ι (u₂ 1)) (Iic 1) 1 := by
          refine (hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
            ((hasDerivWithinAt_iff_hasFDerivWithinAt.mp h1).congr_of_eventuallyEq ?_
              (by rw [hγ₃_one])))
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)]
            with t (ht_le : t ≤ 1) (ht_gt : 0 < t)
          have hγ₃_t : γ₃ t = evol u₁ t := by
            dsimp only [γ₃]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht_gt)),
              ite_eq_left_iff.mpr (fun h ↦ absurd ht_le h)]
          rw [hγ₃_t, hγ₃_one]
        have hright : HasDerivWithinAt (fun t : ℝ ↦ eG (γ₃ t * (γ₃ 1)⁻¹)) (ι (u₂ 1)) (Ici 1) 1 := by
          refine hasDerivWithinAt_congr_tvs (fun (t : ℝ) (ht : 1 ≤ t) ↦ ?_) ?_
            (hasDerivWithinAt_of_hasDerivAt_tvs (hev2.2.2 1))
          · by_cases ht1 : t ≤ 1
            · have hteq : t = 1 := le_antisymm ht1 ht
              subst hteq; simp only [hγ₃_one, mul_inv_cancel]; rfl
            · have hγ₃_t : γ₃ t = evol u₂ t * (evol u₂ 1)⁻¹ * evol u₁ 1 := by
                dsimp only [γ₃]
                rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h ht1)]
              rw [hγ₃_t, hγ₃_one, mul_inv_cancel_right]
          · simp only [hγ₃_one, mul_inv_cancel]; rfl
        have hunion := hasDerivWithinAt_union_tvs hleft hright
        rw [Set.Iic_union_Ici, hasDerivWithinAt_iff_hasFDerivWithinAt,
          hasFDerivWithinAt_univ, ← hasDerivAt_iff_hasFDerivAt] at hunion
        exact hunion
      · have hγ₃_t₀ : γ₃ t₀ = evol u₂ t₀ * (evol u₂ 1)⁻¹ * evol u₁ 1 := by
          dsimp only [γ₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht₀_gt1))]
        have hev : (fun t : ℝ ↦ eG (evol u₂ t * (evol u₂ t₀)⁻¹)) =ᶠ[𝓝 t₀]
            (fun t : ℝ ↦ eG (γ₃ t * (γ₃ t₀)⁻¹)) := by
          filter_upwards [Ioi_mem_nhds ht₀_gt1] with t (ht : 1 < t)
          have hγ₃_t : γ₃ t = evol u₂ t * (evol u₂ 1)⁻¹ * evol u₁ 1 := by
            dsimp only [γ₃]
            rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]
          rw [hγ₃_t, hγ₃_t₀]
          group
        exact hasDerivAt_congr_eventually hev (hev2.2.2 t₀)
  have hγ₃_spec : IsRightEvolutionCurve ι u₂ γ₃ :=
    isRightEvolutionCurve_iff.mpr ⟨hγ₃_cont, hγ₃_zero, hγ₃_ode⟩
  have hγ₃_eq := (hevol_spec u₂).2 γ₃ hγ₃_spec
  have h1 := congrFun hγ₃_eq 1
  have hγ₃_one : γ₃ 1 = evol u₁ 1 := by
    dsimp only [γ₃]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
      ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl 1) h)]
  exact hγ₃_one.symm.trans h1

/-- **Functorial invariance of `IsRegularFrechetLieGroup`**: if `G` is a regular Fréchet Lie
group modeled on `E` with Fréchet Lie algebra `L`, `Φ : G ≃ H` is a Fréchet Lie group
isomorphism onto a smooth Fréchet manifold `H` (whose identity chart sends `1 ↦ 0`), and
`ψ : L ≃L[ℝ] L'` is a continuous linear equivalence onto a Fréchet Lie algebra `L'`, then `H` is
a regular Fréchet Lie group modeled on `F` with Fréchet Lie algebra `L'`. -/
theorem isRegularFrechetLieGroup_of_iso {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [hmfldH : IsSmoothFrechetManifold F H]
    {L' : Type*} [LieRing L'] [LieAlgebra ℝ L'] [UniformSpace L'] [IsUniformAddGroup L']
    [hL' : IsFrechetLieAlgebra L']
    (Φ : FrechetLieGroupIso E G F H) (hH1 : chartAt F (1 : H) 1 = 0)
    (ψ : L ≃L[ℝ] L') [hReg : IsRegularFrechetLieGroup E G L] :
    IsRegularFrechetLieGroup F H L' := by
  have := hE.isUniformAddGroup; have := hE.t2Space
  have := hF.isUniformAddGroup; have := hF.t2Space
  have := hReg.toIsFrechetLieAlgebra.t2Space
  have := hReg.toIsFrechetLieGroup.isTopologicalGroup
  have hG1 : chartAt E (1 : G) 1 = 0 := hReg.chartAt_one_one
  have hlie_H : IsFrechetLieGroup F H := isFrechetLieGroup_of_iso Φ
  have := hlie_H.isTopologicalGroup
  obtain ⟨ι, exp, evol, evol₁, hexp_sm, hexp0, hexp_add, hexp_deriv, hevol_spec,
    hevol_const, hevol₁_eq, hevol₁_sm⟩ := hReg.exists_regular_structure
  let DΦ : E ≃L[ℝ] F := derivAtOneCLE Φ hG1 hH1
  let ι' : L' ≃L[ℝ] F := ψ.symm.trans (ι.trans DΦ)
  let exp' : L' → H := fun v' ↦ Φ (exp (ψ.symm v'))
  let pull : C(ℝ, L') → C(ℝ, L) := fun u' ↦
    ⟨fun s ↦ ψ.symm (u' s), ψ.symm.continuous.comp u'.continuous⟩
  let pullI : C(Set.Icc (0 : ℝ) 1, L') → C(Set.Icc (0 : ℝ) 1, L) := fun u' ↦
    ⟨fun s ↦ ψ.symm (u' s), ψ.symm.continuous.comp u'.continuous⟩
  let evol' : C(ℝ, L') → ℝ → H := fun u' t ↦ Φ (evol (pull u') t)
  let evol₁' : C(Set.Icc (0 : ℝ) 1, L') → H := fun u' ↦ Φ (evol₁ (pullI u'))
  let eG := chartAt E (1 : G)
  let eH := chartAt F (1 : H)
  let g_coord := eH ∘ Φ ∘ eG.symm
  let f_coord := eG ∘ Φ.symm ∘ eH.symm
  obtain ⟨W_G, hWG_open, h0WG, _, hWG_cd, _⟩ :=
    hasDirectionalDerivAt_derivAtOne Φ.toMorphism hG1 hH1
  obtain ⟨W_H, hWH_open, h0WH, _, hWH_cd, _⟩ :=
    hasDirectionalDerivAt_derivAtOne Φ.symmMorphism hH1 hG1
  have hWG_cd1 : BastianiDiff.ContDiffOn 1 g_coord W_G := hWG_cd.of_le le_top
  have hWH_cd1 : BastianiDiff.ContDiffOn 1 f_coord W_H := hWH_cd.of_le le_top
  have hdg_cont : ContinuousOn
      (fun q : E × E ↦ BastianiDiff.bastianiDeriv g_coord q.1 q.2) (W_G ×ˢ Set.univ) :=
    BastianiDiff.contDiffOn_zero_iff.mp
      (BastianiDiff.contDiffOn_nat_iff.mpr (hWG_cd1.contDiffOnNat_bastianiDeriv (m := 0) hWG_open))
  have hdf_cont : ContinuousOn
      (fun q : F × F ↦ BastianiDiff.bastianiDeriv f_coord q.1 q.2) (W_H ×ˢ Set.univ) :=
    BastianiDiff.contDiffOn_zero_iff.mp
      (BastianiDiff.contDiffOn_nat_iff.mpr (hWH_cd1.contDiffOnNat_bastianiDeriv (m := 0) hWH_open))
  have hchain_fwd : ∀ {α : ℝ → G} {w : E} {t₀ : ℝ},
      α t₀ = 1 → ContinuousAt α t₀ →
      HasDerivAt (fun t : ℝ ↦ eG (α t)) w t₀ →
      HasDerivAt (fun t : ℝ ↦ eH (Φ (α t))) (DΦ w) t₀ := by
    intro α w t₀ hα0 hα_cont hα_deriv
    have h0_mem : eG (α t₀) ∈ W_G := by rw [hα0, hG1]; exact h0WG
    have hev : (g_coord ∘ fun t : ℝ ↦ eG (α t)) =ᶠ[𝓝 t₀] (fun t : ℝ ↦ eH (Φ (α t))) := by
      have hsrc_mem : α ⁻¹' eG.source ∈ 𝓝 t₀ :=
        hα_cont.preimage_mem_nhds
          (by rw [hα0]; exact eG.open_source.mem_nhds (mem_chart_source E 1))
      filter_upwards [hsrc_mem] with t ht
      change eH (Φ (eG.symm (eG (α t)))) = eH (Φ (α t))
      rw [eG.left_inv ht]
    have hcomp := hasDerivAt_comp_hasDirectionalDerivAt (hWG_open.mem_nhds h0_mem) hα_deriv
      (fun _ hy ↦ hWG_cd1.hasDirectionalDerivAt_bastianiDeriv hy) hdg_cont
    rw [hα0, hG1] at hcomp
    exact hasDerivAt_congr_eventually hev hcomp
  have hchain_bwd : ∀ {β : ℝ → H} {w' : F} {t₀ : ℝ},
      β t₀ = 1 → ContinuousAt β t₀ →
      HasDerivAt (fun t : ℝ ↦ eH (β t)) w' t₀ →
      HasDerivAt (fun t : ℝ ↦ eG (Φ.symm (β t))) (DΦ.symm w') t₀ := by
    intro β w' t₀ hβ0 hβ_cont hβ_deriv
    have h0_mem : eH (β t₀) ∈ W_H := by rw [hβ0, hH1]; exact h0WH
    have hev : (f_coord ∘ fun t : ℝ ↦ eH (β t)) =ᶠ[𝓝 t₀] (fun t : ℝ ↦ eG (Φ.symm (β t))) := by
      have hsrc_mem : β ⁻¹' eH.source ∈ 𝓝 t₀ :=
        hβ_cont.preimage_mem_nhds
          (by rw [hβ0]; exact eH.open_source.mem_nhds (mem_chart_source F 1))
      filter_upwards [hsrc_mem] with t ht
      change eG (Φ.symm (eH.symm (eH (β t)))) = eG (Φ.symm (β t))
      rw [eH.left_inv ht]
    have hcomp := hasDerivAt_comp_hasDirectionalDerivAt (hWH_open.mem_nhds h0_mem) hβ_deriv
      (fun _ hy ↦ hWH_cd1.hasDirectionalDerivAt_bastianiDeriv hy) hdf_cont
    rw [hβ0, hH1] at hcomp
    exact hasDerivAt_congr_eventually hev hcomp
  have hex : ∃ (tangentEquiv : L' ≃L[ℝ] F) (expH : L' → H)
      (evolH : C(ℝ, L') → ℝ → H) (evol₁H : C(Set.Icc (0 : ℝ) 1, L') → H),
      IsSmooth L' F expH ∧ expH 0 = 1 ∧
        (∀ (s t : ℝ) (v : L'), expH ((s + t) • v) = expH (s • v) * expH (t • v)) ∧
        (∀ v : L', HasDerivAt (fun t : ℝ ↦ chartAt F (1 : H) (expH (t • v))) (tangentEquiv v) 0) ∧
        (∀ u : C(ℝ, L'), IsRightEvolutionCurve tangentEquiv u (evolH u) ∧
          ∀ γ : ℝ → H, IsRightEvolutionCurve tangentEquiv u γ → γ = evolH u) ∧
        (∀ v : L', evolH (ContinuousMap.const ℝ v) 1 = expH v) ∧
        (∀ u : C(Set.Icc (0 : ℝ) 1, L'), evol₁H u = evolH (extendUnitInterval u) 1) ∧
        IsSmooth C(Set.Icc (0 : ℝ) 1, L') F evol₁H := by
    refine ⟨ι', exp', evol', evol₁', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hψ_sm : IsSmooth L' L ψ.symm :=
        isSmooth_vectorSpace_iff.mpr (BastianiDiff.ContDiff.clm ψ.symm.toContinuousLinearMap)
      exact Φ.isSmooth_toFun.comp (hexp_sm.comp hψ_sm)
    · dsimp only [exp']; rw [map_zero, hexp0, Φ.map_one]
    · intro s t v'
      simp only [exp', map_smul, hexp_add, Φ.map_mul]
    · intro v'
      have hcont0 : ContinuousAt (fun t : ℝ ↦ exp (t • ψ.symm v')) 0 :=
        (hexp_sm.continuous.comp (continuous_id.smul continuous_const)).continuousAt
      have hd := hchain_fwd (by simp [hexp0]) hcont0 (hexp_deriv (ψ.symm v'))
      simpa only [exp', map_smul, eH, ι', ContinuousLinearEquiv.trans_apply,
        derivAtOneCLE_apply] using hd
    · intro u'
      refine ⟨?_, ?_⟩
      · have hev_u := isRightEvolutionCurve_iff.mp (hevol_spec (pull u')).1
        refine isRightEvolutionCurve_iff.mpr
          ⟨Φ.isSmooth_toFun.continuous.comp hev_u.1,
            by dsimp only [evol']; rw [hev_u.2.1, Φ.map_one], fun t₀ ↦ ?_⟩
        have hfn : (fun t : ℝ ↦ eH (evol' u' t * (evol' u' t₀)⁻¹)) =
            fun t : ℝ ↦ eH (Φ (evol (pull u') t * (evol (pull u') t₀)⁻¹)) := by
          funext t; dsimp only [evol']; rw [← Φ.map_inv, ← Φ.map_mul]
        rw [hfn]
        have hα_cont : ContinuousAt (fun t : ℝ ↦ evol (pull u') t * (evol (pull u') t₀)⁻¹) t₀ :=
          (hev_u.1.mul continuous_const).continuousAt
        exact hchain_fwd (mul_inv_cancel _) hα_cont (hev_u.2.2 t₀)
      · intro γ' hγ'
        have hγ'_curve := isRightEvolutionCurve_iff.mp hγ'
        let γ : ℝ → G := fun t ↦ Φ.symm (γ' t)
        have hγ_evol : IsRightEvolutionCurve ι (pull u') γ := by
          refine isRightEvolutionCurve_iff.mpr
            ⟨Φ.isSmooth_invFun.continuous.comp hγ'_curve.1,
              by dsimp only [γ]; rw [hγ'_curve.2.1, Φ.symm.map_one], fun t₀ ↦ ?_⟩
          have hfn : (fun t : ℝ ↦ eG (γ t * (γ t₀)⁻¹)) =
              fun t : ℝ ↦ eG (Φ.symm (γ' t * (γ' t₀)⁻¹)) := by
            funext t; dsimp only [γ]; rw [← Φ.symm.map_inv, ← Φ.symm.map_mul]
          rw [hfn]
          have hβ_cont : ContinuousAt (fun t : ℝ ↦ γ' t * (γ' t₀)⁻¹) t₀ :=
            (hγ'_curve.1.mul continuous_const).continuousAt
          have hd := hchain_bwd (mul_inv_cancel _) hβ_cont (hγ'_curve.2.2 t₀)
          simpa only [ι', ContinuousLinearEquiv.trans_apply, derivAtOneCLE_symm_apply,
            ContinuousLinearEquiv.symm_apply_apply, pull, ContinuousMap.coe_mk] using hd
        have hγ_eq := (hevol_spec (pull u')).2 γ hγ_evol
        funext t
        have ht := congrArg Φ (congrFun hγ_eq t)
        simpa only [γ, Φ.apply_symm_apply, evol'] using ht
    · intro v'
      have hpull : pull (ContinuousMap.const ℝ v') = ContinuousMap.const ℝ (ψ.symm v') := rfl
      simp only [evol', hpull, hevol_const, exp']
    · intro u'
      have hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          pull (extendUnitInterval u') t = extendUnitInterval (pullI u') t := fun t ht ↦ by
        change ψ.symm (extendUnitInterval u' t) = extendUnitInterval (pullI u') t
        rw [extendUnitInterval_apply_mem u' ht, extendUnitInterval_apply_mem (pullI u') ht]
        rfl
      have hevol_eq := evol_one_eq_of_eqOn_Icc ι evol hevol_spec hu_eq
      dsimp only [evol₁', evol']
      rw [hevol₁_eq, hevol_eq]
    · have hpullI_clm : IsSmooth C(Set.Icc (0 : ℝ) 1, L') C(Set.Icc (0 : ℝ) 1, L) pullI := by
        have hF_I' : IsFrechetSpace ℝ C(Set.Icc (0 : ℝ) 1, L') :=
          isFrechetSpace_continuousMap_compact
        have hF_I : IsFrechetSpace ℝ C(Set.Icc (0 : ℝ) 1, L) := isFrechetSpace_continuousMap_compact
        have := hF_I'.isUniformAddGroup; have := hF_I.isUniformAddGroup
        let T : C(Set.Icc (0 : ℝ) 1, L') →L[ℝ] C(Set.Icc (0 : ℝ) 1, L) :=
          { toFun := pullI
            map_add' := fun _ _ ↦ by ext s; exact map_add ψ.symm _ _
            map_smul' := fun _ _ ↦ by ext s; exact map_smul ψ.symm _ _
            cont := ContinuousMap.continuous_postcomp ⟨ψ.symm, ψ.symm.continuous⟩ }
        exact isSmooth_vectorSpace_iff.mpr (BastianiDiff.ContDiff.clm T)
      exact Φ.isSmooth_toFun.comp (hevol₁_sm.comp hpullI_clm)
  exact
    { toIsFrechetLieGroup := hlie_H
      toIsFrechetLieAlgebra := hL'
      chartAt_one_one := hH1
      exists_regular_structure := hex }

/-- **Functorial invariance of `IsInfiniteDimRegularFrechetLieGroup`**: if `G` is an
infinite-dimensional regular Fréchet Lie group, `Φ : G ≃ H` is a Fréchet Lie group isomorphism
onto a smooth Fréchet manifold `H` (with `chartAt F 1 1 = 0`), and `ψ : L ≃L[ℝ] L'` is a
continuous linear equivalence onto a Fréchet Lie algebra `L'`, then `H` is also an
infinite-dimensional regular Fréchet Lie group. -/
theorem isInfiniteDimRegularFrechetLieGroup_of_iso {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [hE : IsFrechetSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [IsSmoothFrechetManifold F H]
    {L' : Type*} [LieRing L'] [LieAlgebra ℝ L'] [UniformSpace L'] [IsUniformAddGroup L']
    [hL' : IsFrechetLieAlgebra L']
    (hInf : IsInfiniteDimRegularFrechetLieGroup E G L)
    (Φ : FrechetLieGroupIso E G F H) (hH1 : chartAt F (1 : H) 1 = 0)
    (ψ : L ≃L[ℝ] L') :
    IsInfiniteDimRegularFrechetLieGroup F H L' := by
  obtain ⟨hReg, hnotfin⟩ := isInfiniteDimRegularFrechetLieGroup_iff.mp hInf
  refine isInfiniteDimRegularFrechetLieGroup_iff.mpr ⟨isRegularFrechetLieGroup_of_iso Φ hH1 ψ, ?_⟩
  intro hfin
  apply hnotfin
  let DΦ : E ≃L[ℝ] F := derivAtOneCLE Φ hReg.chartAt_one_one hH1
  exact Module.Finite.equiv DΦ.symm.toLinearEquiv

end MorphismsAndFunctor

/-! ### Section 2: Products of Fréchet Lie Groups and the Exponential Map -/

section ProductsAndExp

/-- The direct product `G₁ × G₂` of two Fréchet Lie groups (equipped with
`prodChartedSpaceDirect`) is a Fréchet Lie group modeled on `E × F`. -/
theorem isFrechetLieGroup_prod (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [hE : IsFrechetSpace ℝ E] (G₁ : Type*) [Group G₁] [TopologicalSpace G₁] [ChartedSpace E G₁]
    [hG₁ : IsFrechetLieGroup E G₁]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [hF : IsFrechetSpace ℝ F] (G₂ : Type*) [Group G₂] [TopologicalSpace G₂] [ChartedSpace F G₂]
    [hG₂ : IsFrechetLieGroup F G₂] :
    @IsFrechetLieGroup (E × F) _ _ _ IsFrechetSpace.prod (G₁ × G₂) _ _
      (prodChartedSpaceDirect (E := E) (F := F) G₁ G₂) := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  have instEF : IsFrechetSpace ℝ (E × F) := IsFrechetSpace.prod
  let instCS : ChartedSpace (E × F) (G₁ × G₂) := prodChartedSpaceDirect (E := E) (F := F) G₁ G₂
  let instCS₂ : ChartedSpace ((E × F) × (E × F)) ((G₁ × G₂) × (G₁ × G₂)) :=
    prodChartedSpaceDirect (E := E × F) (F := E × F) (G₁ × G₂) (G₁ × G₂)
  let instCS_E : ChartedSpace (E × E) (G₁ × G₁) := prodChartedSpaceDirect (E := E) (F := E) G₁ G₁
  let instCS_F : ChartedSpace (F × F) (G₂ × G₂) := prodChartedSpaceDirect (E := F) (F := F) G₂ G₂
  refine { toIsSmoothFrechetManifold := isSmoothFrechetManifold_prod, isSmooth_div := ?_ }
  rw [isSmooth_prod_iff]
  refine ⟨?_, ?_⟩
  · have h1 : @IsSmooth ((E × F) × (E × F)) _ _ _ (E × E) _ _ _ _
        ((G₁ × G₂) × (G₁ × G₂)) (G₁ × G₁) _ instCS₂ _ instCS_E
        (fun p : (G₁ × G₂) × (G₁ × G₂) ↦ (p.1.1, p.2.1)) :=
      ((IsSmooth.fst (E := E) (F := F) (M := G₁) (N := G₂)).comp
        (IsSmooth.fst (E := E × F) (F := E × F) (M := G₁ × G₂) (N := G₁ × G₂))).prodMk
        ((IsSmooth.fst (E := E) (F := F) (M := G₁) (N := G₂)).comp
          (IsSmooth.snd (E := E × F) (F := E × F) (M := G₁ × G₂) (N := G₁ × G₂)))
    exact IsSmooth.comp (F := E × E) (G := E) (M := (G₁ × G₂) × (G₁ × G₂))
      (N := G₁ × G₁) (P := G₁) hG₁.isSmooth_div h1
  · have h2 : @IsSmooth ((E × F) × (E × F)) _ _ _ (F × F) _ _ _ _
        ((G₁ × G₂) × (G₁ × G₂)) (G₂ × G₂) _ instCS₂ _ instCS_F
        (fun p : (G₁ × G₂) × (G₁ × G₂) ↦ (p.1.2, p.2.2)) :=
      ((IsSmooth.snd (E := E) (F := F) (M := G₁) (N := G₂)).comp
        (IsSmooth.fst (E := E × F) (F := E × F) (M := G₁ × G₂) (N := G₁ × G₂))).prodMk
        ((IsSmooth.snd (E := E) (F := F) (M := G₁) (N := G₂)).comp
          (IsSmooth.snd (E := E × F) (F := E × F) (M := G₁ × G₂) (N := G₁ × G₂)))
    exact IsSmooth.comp (F := F × F) (G := F) (M := (G₁ × G₂) × (G₁ × G₂))
      (N := G₂ × G₂) (P := G₂) hG₂.isSmooth_div h2

/-- Canonical **exponential map** `frechetExp E G L : L → G` on a regular Fréchet Lie group `G`
with Fréchet Lie algebra `L`, defined as the time-`1` endpoint of the unique right evolution
curve for the constant path `t ↦ ξ`. -/
@[expose]
noncomputable def frechetExp (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    [hReg : IsRegularFrechetLieGroup E G L] (ξ : L) : G :=
  Classical.choose hReg.exists_regular_structure.choose_spec.choose_spec
    (ContinuousMap.const ℝ ξ) 1

/-- Definitional characterization of `FrechetLie.frechetExp`. -/
theorem frechetExp_def (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    [hReg : IsRegularFrechetLieGroup E G L] (ξ : L) :
    frechetExp E G L ξ =
      Classical.choose hReg.exists_regular_structure.choose_spec.choose_spec
        (ContinuousMap.const ℝ ξ) 1 :=
  rfl

private theorem frechetExp_eq_chosen_exp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E] {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace E G] {L : Type*} [LieRing L] [LieAlgebra ℝ L] [UniformSpace L]
    [IsUniformAddGroup L] [hReg : IsRegularFrechetLieGroup E G L] (ξ : L) :
    frechetExp E G L ξ = hReg.exists_regular_structure.choose_spec.choose ξ :=
  hReg.exists_regular_structure.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 ξ

/-- The exponential map of a regular Fréchet Lie group sends `0` to `1`. -/
@[simp, grind =]
theorem frechetExp_zero (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    [hReg : IsRegularFrechetLieGroup E G L] :
    frechetExp E G L (0 : L) = 1 := by
  rw [frechetExp_eq_chosen_exp]
  exact hReg.exists_regular_structure.choose_spec.choose_spec.choose_spec.choose_spec.2.1

/-- One-parameter subgroup law `exp ((s + t) • ξ) = exp (s • ξ) * exp (t • ξ)`. -/
theorem frechetExp_add_smul (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    [hReg : IsRegularFrechetLieGroup E G L] (s t : ℝ) (ξ : L) :
    frechetExp E G L ((s + t) • ξ) = frechetExp E G L (s • ξ) * frechetExp E G L (t • ξ) := by
  simp only [frechetExp_eq_chosen_exp]
  exact hReg.exists_regular_structure.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 s t ξ

/-- Negation law `exp (-ξ) = (exp ξ)⁻¹` for the exponential map on a regular Fréchet Lie group. -/
@[simp, grind =]
theorem frechetExp_neg (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    [hReg : IsRegularFrechetLieGroup E G L] (ξ : L) :
    frechetExp E G L (-ξ) = (frechetExp E G L ξ)⁻¹ := by
  have h1 := frechetExp_add_smul E G L (-1) 1 ξ
  have h0 : (-1 + 1 : ℝ) • ξ = 0 := by simp
  rw [h0, frechetExp_zero, neg_one_smul, one_smul] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- The canonical exponential map `frechetExp E G L : L → G` is Michal–Bastiani smooth. -/
theorem isSmooth_frechetExp (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] [IsUniformAddGroup L]
    [hReg : IsRegularFrechetLieGroup E G L] :
    IsSmooth L E (frechetExp E G L) := by
  have hfn : frechetExp E G L = hReg.exists_regular_structure.choose_spec.choose :=
    funext frechetExp_eq_chosen_exp
  rw [hfn]
  exact hReg.exists_regular_structure.choose_spec.choose_spec.choose_spec.choose_spec.1

/-- Explicit evaluation of `frechetExp` on the abelian multiplicative group `Multiplicative E`
modeled on a real Fréchet space `E` with preferred identity chart `Multiplicative.toAdd`. -/
theorem frechetExp_multiplicative_eq (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [hE : IsFrechetSpace ℝ E] [TopologicalSpace (Multiplicative E)]
    [ChartedSpace E (Multiplicative E)]
    [IsUniformAddGroup (AbelianFrechetLie E)]
    [hReg : IsRegularFrechetLieGroup E (Multiplicative E) (AbelianFrechetLie E)]
    (hchart : ∀ g : Multiplicative E, chartAt E (1 : Multiplicative E) g = Multiplicative.toAdd g)
    (ξ : AbelianFrechetLie E) :
    frechetExp E (Multiplicative E) (AbelianFrechetLie E) ξ =
      Multiplicative.ofAdd (hReg.exists_regular_structure.choose ξ) := by
  have := hE.isUniformAddGroup; have := hE.t2Space
  let ι := hReg.exists_regular_structure.choose
  let evol := hReg.exists_regular_structure.choose_spec.choose_spec.choose
  have hevol_spec :=
    hReg.exists_regular_structure.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      (ContinuousMap.const ℝ ξ)
  have hevol_curve := isRightEvolutionCurve_iff.mp hevol_spec.1
  let γ : ℝ → Multiplicative E := evol (ContinuousMap.const ℝ ξ)
  let φ : ℝ → E := fun t ↦ Multiplicative.toAdd (γ t) - t • ι ξ
  have hφ_deriv : ∀ t₀ : ℝ, HasDerivAt φ 0 t₀ := fun t₀ ↦ by
    have hode := hevol_curve.2.2 t₀
    have hfn : (fun t : ℝ ↦ chartAt E (1 : Multiplicative E) (γ t * (γ t₀)⁻¹)) =
        fun t : ℝ ↦ Multiplicative.toAdd (γ t) - Multiplicative.toAdd (γ t₀) := by
      funext t; rw [hchart]
      simp [toAdd_mul, toAdd_inv, sub_eq_add_neg]
    rw [hfn] at hode
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hode ⊢
    refine hode.congr_left fun t ↦ ?_
    simp only [φ, ι, sub_self, sub_zero, ContinuousMap.const_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_zero, sub_smul]
    abel
  have hφ_zero_dir : ∀ t₀ : ℝ,
      BastianiDiff.HasDirectionalDerivAt φ (0 : ℝ →L[ℝ] E) t₀ := fun t₀ ↦ by
    rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro s
    have haff : HasDerivAt (fun τ : ℝ ↦ t₀ + τ * s) s 0 := by
      have hmul : HasDerivAt (fun τ : ℝ ↦ τ * s) s 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
      simpa [add_comm] using hmul.const_add t₀
    have hcomp := hasDerivAt_comp_real_left (f := fun τ : ℝ ↦ t₀ + τ * s) (a := s)
      (by simpa using hφ_deriv t₀) haff
    simpa [Function.comp_def, smul_zero] using hcomp
  have hφ_const := BastianiDiff.bastiani_eq_const_of_deriv_zero convex_univ
    (fun t₀ _ ↦ hφ_zero_dir t₀) (1 : ℝ) trivial (0 : ℝ) trivial
  have hφ0 : φ 0 = 0 := by
    have hγ0 : γ 0 = 1 := hevol_curve.2.1
    change Multiplicative.toAdd (γ 0) - (0 : ℝ) • ι ξ = 0
    rw [hγ0]; simp
  rw [hφ0] at hφ_const
  have h1 : Multiplicative.toAdd (γ 1) = (1 : ℝ) • ι ξ := sub_eq_zero.mp hφ_const
  rw [one_smul] at h1
  change γ 1 = Multiplicative.ofAdd (ι ξ)
  exact congrArg Multiplicative.ofAdd h1

end ProductsAndExp


/-! ### Section 3: Unconditional Infinite-Dimensional Exponential Witness -/

section Witnesses

/-- **Infinite-dimensional regular exponential witness**: on the infinite-dimensional regular
Fréchet Lie group `Multiplicative (ℕ → ℝ)` with abelian Fréchet Lie algebra
`AbelianFrechetLie (ℕ → ℝ)`, there exists a Lie algebra element `ξ ≠ 0` whose canonical
exponential `frechetExp` is nontrivial (`≠ 1`). -/
theorem frechetExp_natPi_witness :
    let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
      TopologicalSpace.induced Multiplicative.toAdd inferInstance
    let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        continuous_toFun := continuous_induced_dom,
        continuous_invFun := continuous_induced_rng.mpr continuous_id }
    let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
      chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
    have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
    have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
    have huagL : IsUniformAddGroup (AbelianFrechetLie (ℕ → ℝ)) :=
      (AbelianFrechetLie.instIsFrechetLieAlgebra (E := ℕ → ℝ)).isUniformAddGroup
    have hReg : @IsRegularFrechetLieGroup (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) _ tG csG
        (AbelianFrechetLie (ℕ → ℝ)) _ _ _ huagL :=
      (isInfiniteDimRegularFrechetLieGroup_iff.mp
        isInfiniteDimRegularFrechetLieGroup_natPi_multiplicative).1
    ∃ ξ : AbelianFrechetLie (ℕ → ℝ),
      ξ ≠ 0 ∧
        @frechetExp (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) _ tG csG
          (AbelianFrechetLie (ℕ → ℝ)) _ _ _ huagL hReg ξ ≠ 1 := by
  let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
    TopologicalSpace.induced Multiplicative.toAdd inferInstance
  let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
    { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_induced_dom,
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
    chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  have huagL : IsUniformAddGroup (AbelianFrechetLie (ℕ → ℝ)) :=
    (AbelianFrechetLie.instIsFrechetLieAlgebra (E := ℕ → ℝ)).isUniformAddGroup
  have hReg : @IsRegularFrechetLieGroup (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) _ tG csG
      (AbelianFrechetLie (ℕ → ℝ)) _ _ _ huagL :=
    (isInfiniteDimRegularFrechetLieGroup_iff.mp
      isInfiniteDimRegularFrechetLieGroup_natPi_multiplicative).1
  let ξ : AbelianFrechetLie (ℕ → ℝ) := ⟨fun _ ↦ 1⟩
  have hξ_ne : ξ ≠ 0 := fun hξ0 ↦ by
    have h00 : (1 : ℝ) = 0 := congrArg (fun x : AbelianFrechetLie (ℕ → ℝ) ↦ x.toVec 0) hξ0
    norm_num at h00
  refine ⟨ξ, hξ_ne, fun h1 ↦ ?_⟩
  have hformula := @frechetExp_multiplicative_eq (ℕ → ℝ) _ _ _ hNat tG csG huagL hReg
    (fun _ ↦ rfl) ξ
  rw [hformula] at h1
  have hvec : hReg.exists_regular_structure.choose ξ = 0 :=
    congrArg Multiplicative.toAdd h1
  exact hξ_ne (hReg.exists_regular_structure.choose.injective (hvec.trans (map_zero _).symm))

end Witnesses

end FrechetLie
