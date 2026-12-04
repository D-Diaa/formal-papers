/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Compact.TannakaKrein
public import PaperLib.RepresentationTheory.Compact.UnitaryRepCategory

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.RingTheory.HopfAlgebra.Convolution
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Unitary Monoidal Automorphisms of the Fiber Functor and the Tannaka--Krein $*$-Spectrum

For a monoidal category `C`, a monoidal dagger category `D`, and `ω : LaxMonoidalFunctor C D`, this
module constructs the group `MonoidalUnitaryAut ω` (and `unitaryMonoidalAutSubgroup ω ≤ Aut ω`) of
unitary monoidal natural automorphisms of `ω`.

For the forgetful fiber functor `ω = UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G`, we equip
`MonoidalUnitaryAut ω` with the topology of pointwise operator-norm convergence, prove that it is a
compact Hausdorff topological group, construct the continuous evaluation homomorphism
`tannakaEvalAut : G →* MonoidalUnitaryAut ω`, prove the topological group isomorphism
`MonoidalUnitaryAut ω ≃ₜ* TannakaSpectrum G` for compact `G` (`𝕜 = ℂ`), deduce categorical
Tannaka--Krein reconstruction `G ≃ₜ* MonoidalUnitaryAut ω` for compact Hausdorff `G`, and provide
nontriviality and sharpness-of-unitarity witnesses on `Multiplicative (AddCircle (1 : ℝ))`.

Every result in this module is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All declarations live in `PaperLib.RepresentationTheory.Compact`.

## Main definitions

* `PaperLib.RepresentationTheory.Compact.unitaryMonoidalAutSubgroup`,
  `PaperLib.RepresentationTheory.Compact.MonoidalUnitaryAut`: subgroup and bundled group of unitary
  monoidal natural automorphisms of a lax monoidal functor into a monoidal dagger category, with
  `instGroup`, `toAutHom`, `equivSubgroup`, and pointwise operator-norm topology
  `instTopologicalSpace`.
* `PaperLib.RepresentationTheory.Compact.tannakaEvalAut`: canonical continuous evaluation
  homomorphism `G →* MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G)`.
* `PaperLib.RepresentationTheory.Compact.ofTannakaSpectrum`,
  `PaperLib.RepresentationTheory.Compact.toTannakaSpectrum`,
  `PaperLib.RepresentationTheory.Compact.monoidalUnitaryAutEquivTannakaSpectrum`: mutually inverse
  continuous group homomorphisms and topological group isomorphism
  `MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor ℂ G) ≃ₜ* TannakaSpectrum G`.
* `PaperLib.RepresentationTheory.Compact.tannakaEvalAutEquiv`: categorical compact Tannaka--Krein
  topological group isomorphism
  `G ≃ₜ* MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor ℂ G)`.
* `PaperLib.RepresentationTheory.Compact.circleRadiusTwoMonoidalAut`: explicit non-unitary monoidal
  natural automorphism of the circle fiber functor.

## Main results

* `PaperLib.RepresentationTheory.Compact.MonoidalUnitaryAut.instT2Space`,
  `PaperLib.RepresentationTheory.Compact.MonoidalUnitaryAut.instIsTopologicalGroup`,
  `PaperLib.RepresentationTheory.Compact.instCompactSpaceMonoidalUnitaryAut`,
  `PaperLib.RepresentationTheory.Compact.continuous_tannakaEvalAut`: compact Hausdorff topological
  group structure on `MonoidalUnitaryAut` and continuity of `tannakaEvalAut`.
* `PaperLib.RepresentationTheory.Compact.inner_ofTannakaSpectrum_app`,
  `PaperLib.RepresentationTheory.Compact.continuous_ofTannakaSpectrum`,
  `PaperLib.RepresentationTheory.Compact.toTannakaSpectrum_matrixCoeff`,
  `PaperLib.RepresentationTheory.Compact.continuous_toTannakaSpectrum`,
  `PaperLib.RepresentationTheory.Compact.monoidalUnitaryAutEquivTannakaSpectrum_tannakaEvalAut`:
  characterization of the canonical isomorphism with `TannakaSpectrum G`.
* `PaperLib.RepresentationTheory.Compact.nontrivial_monoidalUnitaryAut_circle`,
  `PaperLib.RepresentationTheory.Compact.not_mem_unitaryMonoidalAutSubgroup_circleRadiusTwo`:
  nontriviality on `S¹ = ℝ / ℤ` and sharpness of unitarity.

## References

* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. II, Springer-Verlag, 1979
  (originally published 1970), `doi:10.1007/978-1-4419-8638-2`.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer-Verlag, 1985,
  `doi:10.1007/978-3-662-12918-0`.
* K. H. Hofmann and S. A. Morris, *The Structure of Compact Groups*, De Gruyter, 2006,
  `doi:10.1515/9783110199772`.
* A. Joyal and R. Street, *An Introduction to Tannaka Duality and Quantum Groups*, Lecture Notes in
  Math. 1488, Springer, 1991, pp. 413–492, `doi:10.1007/BFb0084235`.
* A. Joyal and R. Street, *Braided Tensor Categories*, Adv. Math. 102 (1993), 20–78,
  `doi:10.1006/aima.1993.1055`.

## Tags

Tannaka--Krein duality, monoidal natural automorphism, fiber functor, unitary representation,
compact group, dagger monoidal category
-/

public section

universe u v w u₁ v₁ u₂ v₂

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.DaggerCategory
open PaperLib.Analysis.InnerProductSpace TauCeti
open scoped TensorProduct InnerProductSpace DaggerCategory

namespace PaperLib.RepresentationTheory.Compact

/-! ### Unitary Monoidal Natural Automorphisms of a Lax Monoidal Functor -/

section GeneralMonoidalUnitaryAut

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [DaggerCategory.{v₂} D] [MonoidalCategory D]

private lemma aut_hom_app_one (ω : LaxMonoidalFunctor C D) (X : C) :
    ((1 : Aut ω).asIso.hom.hom.app X) = 𝟙 (ω.obj X) := rfl

private lemma aut_hom_app_mul (ω : LaxMonoidalFunctor C D) (η₁ η₂ : Aut ω) (X : C) :
    ((η₁ * η₂).asIso.hom.hom.app X) = η₂.asIso.hom.hom.app X ≫ η₁.asIso.hom.hom.app X := rfl

private lemma aut_hom_app_inv (ω : LaxMonoidalFunctor C D) (η : Aut ω) (X : C) :
    (η⁻¹.asIso.hom.hom.app X) = η.asIso.inv.hom.app X := rfl

private lemma aut_inv_app_eq_dagger {ω : LaxMonoidalFunctor C D} (η : Aut ω)
    (hη : ∀ X : C, IsUnitary (η.asIso.hom.hom.app X)) (X : C) :
    η.asIso.inv.hom.app X = (η.asIso.hom.hom.app X)† := by
  have h2 : η.asIso.inv.hom.app X ≫ η.asIso.hom.hom.app X = 𝟙 (ω.obj X) :=
    congrArg (fun k : ω ⟶ ω ↦ k.hom.app X) η.asIso.inv_hom_id
  calc
    η.asIso.inv.hom.app X = η.asIso.inv.hom.app X ≫ 𝟙 (ω.obj X) := (Category.comp_id _).symm
    _ = (η.asIso.inv.hom.app X ≫ η.asIso.hom.hom.app X) ≫ (η.asIso.hom.hom.app X)† := by
          rw [← (hη X).1, Category.assoc]
    _ = (η.asIso.hom.hom.app X)† := by rw [h2, Category.id_comp]

/-- The subgroup `unitaryMonoidalAutSubgroup ω ≤ Aut ω` of monoidal natural automorphisms of a lax
monoidal functor `ω : LaxMonoidalFunctor C D` into a monoidal dagger category `D` whose components
are unitary at every object `X : C`. -/
def unitaryMonoidalAutSubgroup (ω : LaxMonoidalFunctor C D) : Subgroup (Aut ω) where
  carrier := {η | ∀ X : C, IsUnitary (η.asIso.hom.hom.app X)}
  one_mem' X := by rw [aut_hom_app_one]; exact IsUnitary.id (ω.obj X)
  mul_mem' h₁ h₂ X := by rw [aut_hom_app_mul]; exact (h₂ X).comp (h₁ X)
  inv_mem' {η} hη X := by
    rw [aut_hom_app_inv, aut_inv_app_eq_dagger η hη X]; exact (hη X).dagger

/-- Membership characterization for `unitaryMonoidalAutSubgroup ω`. -/
theorem mem_unitaryMonoidalAutSubgroup_iff {ω : LaxMonoidalFunctor C D} (η : Aut ω) :
    η ∈ unitaryMonoidalAutSubgroup ω ↔ ∀ X : C, IsUnitary (η.asIso.hom.hom.app X) := Iff.rfl

/-- A unitary monoidal natural automorphism of a lax monoidal functor `ω : LaxMonoidalFunctor C D`
into a monoidal dagger category `D`. -/
@[ext]
structure MonoidalUnitaryAut (ω : LaxMonoidalFunctor C D) where
  /-- The underlying monoidal natural automorphism in `Aut ω`. -/
  toAut : Aut ω
  /-- Unitarity of every component `toAut.asIso.hom.hom.app X` in `D`. -/
  isUnitary (X : C) : IsUnitary (toAut.asIso.hom.hom.app X)

namespace MonoidalUnitaryAut

variable {ω : LaxMonoidalFunctor C D}

/-- The component endomorphism `η.app X : ω.obj X ⟶ ω.obj X` at an object `X : C`. -/
def app (η : MonoidalUnitaryAut ω) (X : C) : ω.obj X ⟶ ω.obj X :=
  η.toAut.asIso.hom.hom.app X

/-- Definitional unfolding of `MonoidalUnitaryAut.app`. -/
theorem app_def (η : MonoidalUnitaryAut ω) (X : C) :
    η.app X = η.toAut.asIso.hom.hom.app X := by rfl

/-- Unitarity of each component `η.app X`. -/
theorem isUnitary_app (η : MonoidalUnitaryAut ω) (X : C) : IsUnitary (η.app X) := η.isUnitary X

/-- Two unitary monoidal natural automorphisms are equal when all their components agree. -/
@[ext] theorem ext_app {η₁ η₂ : MonoidalUnitaryAut ω} (h : ∀ X : C, η₁.app X = η₂.app X) :
    η₁ = η₂ := by
  apply MonoidalUnitaryAut.ext; apply Aut.ext; apply Iso.ext; apply LaxMonoidalFunctor.hom_ext
  ext X; exact h X

/-- Group structure on `MonoidalUnitaryAut ω` inherited from `Aut ω` (with `(η₁ * η₂).app X =
η₂.app X ≫ η₁.app X` and `η⁻¹.app X = (η.app X)†`). -/
instance instGroup : Group (MonoidalUnitaryAut ω) where
  one := ⟨1, fun X ↦ by rw [aut_hom_app_one]; exact IsUnitary.id (ω.obj X)⟩
  mul η₁ η₂ := ⟨η₁.toAut * η₂.toAut, fun X ↦ by
    rw [aut_hom_app_mul]; exact (η₂.isUnitary X).comp (η₁.isUnitary X)⟩
  inv η := ⟨η.toAut⁻¹, fun X ↦ by
    rw [aut_hom_app_inv, aut_inv_app_eq_dagger η.toAut η.isUnitary X]; exact (η.isUnitary X).dagger⟩
  mul_assoc _ _ _ := MonoidalUnitaryAut.ext (mul_assoc _ _ _)
  one_mul _ := MonoidalUnitaryAut.ext (one_mul _)
  mul_one _ := MonoidalUnitaryAut.ext (mul_one _)
  inv_mul_cancel _ := MonoidalUnitaryAut.ext (inv_mul_cancel _)

/-- Canonical group homomorphism `MonoidalUnitaryAut ω →* Aut ω` forgetting unitarity. -/
def toAutHom : MonoidalUnitaryAut ω →* Aut ω where
  toFun := toAut; map_one' := rfl; map_mul' _ _ := rfl

/-- Pointwise evaluation of `toAutHom`. -/
@[simp, grind =] theorem toAutHom_apply (η : MonoidalUnitaryAut ω) :
    toAutHom η = η.toAut := by rfl

/-- Canonical group isomorphism between `MonoidalUnitaryAut ω` and
`unitaryMonoidalAutSubgroup ω ≤ Aut ω`. -/
def equivSubgroup : MonoidalUnitaryAut ω ≃* unitaryMonoidalAutSubgroup ω where
  toFun η := ⟨η.toAut, η.isUnitary⟩; invFun η := ⟨η.1, η.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Underlying automorphism of `equivSubgroup η`. -/
@[simp, grind =] theorem equivSubgroup_apply (η : MonoidalUnitaryAut ω) :
    (equivSubgroup η : Aut ω) = η.toAut := by rfl

/-- Underlying automorphism of `equivSubgroup.symm η`. -/
@[simp, grind =] theorem equivSubgroup_symm_apply (η : unitaryMonoidalAutSubgroup ω) :
    (equivSubgroup.symm η).toAut = η.1 := by rfl

/-- The identity unitary monoidal automorphism has identity components. -/
@[simp, grind =] theorem app_one (X : C) :
    (1 : MonoidalUnitaryAut ω).app X = 𝟙 (ω.obj X) := by rfl

/-- Multiplication of unitary monoidal automorphisms composes components in categorical order
`η₂.app X ≫ η₁.app X` (functional order `η₁ ∘ η₂`). -/
@[simp, grind =] theorem app_mul (η₁ η₂ : MonoidalUnitaryAut ω) (X : C) :
    (η₁ * η₂).app X = η₂.app X ≫ η₁.app X := by rfl

/-- Component formula for the inverse of a unitary monoidal automorphism via `asIso.inv`. -/
@[simp, grind =] theorem app_inv (η : MonoidalUnitaryAut ω) (X : C) :
    η⁻¹.app X = η.toAut.asIso.inv.hom.app X := by rfl

/-- Component formula for the inverse of a unitary monoidal automorphism via the dagger. -/
@[grind =] theorem app_inv_eq_dagger (η : MonoidalUnitaryAut ω) (X : C) :
    η⁻¹.app X = (η.app X)† := aut_inv_app_eq_dagger η.toAut η.isUnitary X

/-- Naturality of `η : MonoidalUnitaryAut ω` with respect to any morphism `f : X ⟶ Y` in `C`. -/
@[simp, grind =] theorem naturality (η : MonoidalUnitaryAut ω) {X Y : C} (f : X ⟶ Y) :
    ω.map f ≫ η.app Y = η.app X ≫ ω.map f := η.toAut.asIso.hom.hom.naturality f

/-- Monoidal unit compatibility `ε ≫ η.app (𝟙_ C) = ε` for any lax monoidal functor `ω`. -/
theorem ε_comp_app_tensorUnit (η : MonoidalUnitaryAut ω) :
    Functor.LaxMonoidal.ε ω.toFunctor ≫ η.app (𝟙_ C) = Functor.LaxMonoidal.ε ω.toFunctor :=
  η.toAut.asIso.hom.isMonoidal.unit

/-- Monoidal tensor compatibility `μ X Y ≫ η.app (X ⊗ Y) = (η.app X ⊗ₘ η.app Y) ≫ μ X Y`. -/
theorem μ_comp_app_tensorObj (η : MonoidalUnitaryAut ω) (X Y : C) :
    Functor.LaxMonoidal.μ ω.toFunctor X Y ≫ η.app (X ⊗ Y) =
      (η.app X ⊗ₘ η.app Y) ≫ Functor.LaxMonoidal.μ ω.toFunctor X Y :=
  η.toAut.asIso.hom.isMonoidal.tensor X Y

/-- When `ε` is an isomorphism (e.g., for any strong or strict monoidal functor),
`η.app (𝟙_ C) = 𝟙 (ω.obj (𝟙_ C))`. -/
@[simp, grind =] theorem app_tensorUnit [IsIso (Functor.LaxMonoidal.ε ω.toFunctor)]
    (η : MonoidalUnitaryAut ω) :
    η.app (𝟙_ C) = 𝟙 (ω.obj (𝟙_ C)) := by
  rw [← cancel_epi (Functor.LaxMonoidal.ε ω.toFunctor), Category.comp_id]
  exact η.ε_comp_app_tensorUnit

/-- For the strict monoidal forgetful fiber functor `UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G`,
every unitary monoidal natural automorphism satisfies `η.app (X ⊗ Y) = η.app X ⊗ₘ η.app Y`. -/
@[simp, grind =] theorem app_tensorHom {𝕜 : Type u} [RCLike 𝕜] {G : Type w} [Group G]
    [TopologicalSpace G]
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G))
    (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    η.app (X ⊗ Y) = η.app X ⊗ₘ η.app Y := by
  have h := η.μ_comp_app_tensorObj X Y
  change Functor.LaxMonoidal.μ (UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G) X Y ≫ η.app (X ⊗ Y) =
    (η.app X ⊗ₘ η.app Y) ≫ Functor.LaxMonoidal.μ (UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G) X Y
    at h
  rw [UnitaryFDRep.forgetFunctor_μ] at h
  let a : (X.toFDHilbCat ⊗ Y.toFDHilbCat : FDHilbCat.{u, v} 𝕜) ⟶
      (X.toFDHilbCat ⊗ Y.toFDHilbCat : FDHilbCat.{u, v} 𝕜) := η.app (X ⊗ Y)
  let b : (X.toFDHilbCat ⊗ Y.toFDHilbCat : FDHilbCat.{u, v} 𝕜) ⟶
      (X.toFDHilbCat ⊗ Y.toFDHilbCat : FDHilbCat.{u, v} 𝕜) := η.app X ⊗ₘ η.app Y
  have h' : 𝟙 (X.toFDHilbCat ⊗ Y.toFDHilbCat : FDHilbCat.{u, v} 𝕜) ≫ a =
      b ≫ 𝟙 (X.toFDHilbCat ⊗ Y.toFDHilbCat : FDHilbCat.{u, v} 𝕜) := h
  rw [Category.id_comp, Category.comp_id] at h'; exact h'

end MonoidalUnitaryAut

end GeneralMonoidalUnitaryAut

/-! ### Pointwise Operator-Norm Topology and Topological Group Structure -/

section FiberTopology

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]

private noncomputable def homEquivCLM (E F : FDHilbCat.{u, v} 𝕜) : (E ⟶ F) ≃ₗᵢ[𝕜] (E →L[𝕜] F) where
  toLinearEquiv :=
    { toFun := fun f ↦ f.hom, invFun := FDHilbCat.ofCLM
      left_inv := fun _ ↦ FDHilbCat.hom_ext rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  norm_map' _ := rfl

private lemma finiteDimensional_hom (E F : FDHilbCat.{u, v} 𝕜) : FiniteDimensional 𝕜 (E ⟶ F) :=
  (homEquivCLM E F).toLinearEquiv.symm.finiteDimensional

private lemma continuous_comp_hom (E : FDHilbCat.{u, v} 𝕜) :
    Continuous fun p : (E ⟶ E) × (E ⟶ E) ↦ p.1 ≫ p.2 := by
  have hcomp : Continuous fun q : (E →L[𝕜] E) × (E →L[𝕜] E) ↦ q.2.comp q.1 :=
    (ContinuousLinearMap.compL 𝕜 E E E).isBoundedBilinearMap.continuous.comp
      (continuous_snd.prodMk continuous_fst)
  exact ((homEquivCLM E E).symm.continuous.comp
    (hcomp.comp ((homEquivCLM E E).continuous.prodMap (homEquivCLM E E).continuous))).congr
    fun _ ↦ FDHilbCat.hom_ext rfl

private lemma continuous_dagger_hom (E : FDHilbCat.{u, v} 𝕜) :
    Continuous fun f : E ⟶ E ↦ f† :=
  ((homEquivCLM E E).symm.continuous.comp
    (ContinuousLinearMap.adjoint.continuous.comp (homEquivCLM E E).continuous)).congr
    fun _ ↦ FDHilbCat.hom_ext rfl

private lemma continuous_tmul (E F : FDHilbCat.{u, v} 𝕜) :
    Continuous fun p : E × F ↦ p.1 ⊗ₜ[𝕜] p.2 := by
  let B : E →ₗ[𝕜] F →ₗ[𝕜] TensorProduct 𝕜 E F := TensorProduct.mk 𝕜 E F
  let Bc : E →L[𝕜] F →L[𝕜] TensorProduct 𝕜 E F :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ (B x).toContinuousLinearMap
        map_add' := fun x₁ x₂ ↦ ContinuousLinearMap.ext fun y ↦
          congrArg (fun L ↦ L y) (B.map_add x₁ x₂)
        map_smul' := fun c x ↦ ContinuousLinearMap.ext fun y ↦
          congrArg (fun L ↦ L y) (B.map_smul c x) }
  exact Bc.isBoundedBilinearMap.continuous

namespace MonoidalUnitaryAut

/-- Pointwise operator-norm topology on
`MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G)`, induced by `η ↦ (η.app X)_X`. -/
noncomputable instance instTopologicalSpace :
    TopologicalSpace (MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G)) :=
  TopologicalSpace.induced
    (fun (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G))
      (X : UnitaryFDRep.{u, v, w} 𝕜 G) ↦ η.app X)
    inferInstance

/-- The component evaluation map `η ↦ (η.app X)_X` is topology-inducing. -/
theorem isInducing_app :
    Topology.IsInducing
      (fun (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G))
        (X : UnitaryFDRep.{u, v, w} 𝕜 G) ↦ η.app X) := ⟨rfl⟩

/-- Continuity into `MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G)` is equivalent
to componentwise continuity at every object `X : UnitaryFDRep 𝕜 G`. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G)} :
    Continuous φ ↔ ∀ X : UnitaryFDRep.{u, v, w} 𝕜 G, Continuous fun z ↦ (φ z).app X := by
  rw [isInducing_app.continuous_iff, continuous_pi_iff]; rfl

/-- Evaluation at any fixed object `X : UnitaryFDRep 𝕜 G` is continuous. -/
@[fun_prop]
theorem continuous_app (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    Continuous fun η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G) ↦
      η.app X := continuous_iff.mp continuous_id X

/-- `MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G)` is Hausdorff (`T2Space`). -/
instance instT2Space :
    T2Space (MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G)) :=
  T2Space.of_injective_continuous (fun _ _ h ↦ ext_app (congrFun h))
    (continuous_pi fun X ↦ continuous_app X)

/-- `MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G)` is a topological group under
componentwise composition and dagger inversion. -/
instance instIsTopologicalGroup :
    IsTopologicalGroup (MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G))
    where
  continuous_mul := continuous_iff.mpr fun X ↦
    ((continuous_comp_hom X.toFDHilbCat).comp
      (((continuous_app X).comp continuous_snd).prodMk
        ((continuous_app X).comp continuous_fst))).congr fun _ ↦ rfl
  continuous_inv := continuous_iff.mpr fun X ↦
    ((continuous_dagger_hom X.toFDHilbCat).comp (continuous_app X)).congr fun η ↦
      (app_inv_eq_dagger η X).symm

end MonoidalUnitaryAut

private noncomputable def evalApp
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G))
    (X : UnitaryFDRep.{u, v, w} 𝕜 G) : X.toFDHilbCat ⟶ X.toFDHilbCat := η.app X

private lemma evalApp_range_eq :
    Set.range (evalApp.{u, v, w} (𝕜 := 𝕜) (G := G)) =
      (⋂ X : UnitaryFDRep.{u, v, w} 𝕜 G,
        ({f : ∀ X : UnitaryFDRep.{u, v, w} 𝕜 G, X.toFDHilbCat ⟶ X.toFDHilbCat |
            f X ≫ (f X)† = 𝟙 X.toFDHilbCat} ∩ {f | (f X)† ≫ f X = 𝟙 X.toFDHilbCat})) ∩
      (⋂ X : UnitaryFDRep.{u, v, w} 𝕜 G, ⋂ Y : UnitaryFDRep.{u, v, w} 𝕜 G,
        ⋂ α : X ⟶ Y, {f | α.hom ≫ f Y = f X ≫ α.hom}) ∩
      {f | f (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)) = 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜))} ∩
      (⋂ X : UnitaryFDRep.{u, v, w} 𝕜 G, ⋂ Y : UnitaryFDRep.{u, v, w} 𝕜 G,
        {f | f (X ⊗ Y) = f X ⊗ₘ f Y}) := by
  ext f; simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter]
  constructor
  · rintro ⟨η, rfl⟩
    refine ⟨⟨⟨fun X ↦ η.isUnitary X, fun X Y α ↦ η.naturality α⟩, ?_⟩,
      fun X Y ↦ η.app_tensorHom X Y⟩
    have h := η.ε_comp_app_tensorUnit
    change Functor.LaxMonoidal.ε (UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G) ≫
        η.app (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)) =
      Functor.LaxMonoidal.ε (UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G) at h
    rw [UnitaryFDRep.forgetFunctor_ε] at h
    let a : 𝟙_ (FDHilbCat.{u, v} 𝕜) ⟶ 𝟙_ (FDHilbCat.{u, v} 𝕜) :=
      η.app (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G))
    have h' : 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜)) ≫ a = 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜)) := h
    rw [Category.id_comp] at h'; exact h'
  · rintro ⟨⟨⟨hunit, hnat⟩, h1⟩, htensor⟩
    let τ : UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G ⟶
        UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G :=
      { app := f, naturality := fun {X Y} α ↦ hnat X Y α }
    let τInv : UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G ⟶
        UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G :=
      { app := fun X ↦ (f X)†
        naturality := fun {X Y} α ↦ by
          have hX : (f X)† ≫ f X = 𝟙 X.toFDHilbCat := (hunit X).2
          have hY : f Y ≫ (f Y)† = 𝟙 Y.toFDHilbCat := (hunit Y).1
          have hα : α.hom ≫ f Y = f X ≫ α.hom := hnat X Y α
          calc
            α.hom ≫ (f Y)† = ((f X)† ≫ f X) ≫ α.hom ≫ (f Y)† := by rw [hX, Category.id_comp]
            _ = (f X)† ≫ (f X ≫ α.hom) ≫ (f Y)† := by simp only [Category.assoc]
            _ = (f X)† ≫ (α.hom ≫ f Y) ≫ (f Y)† := by rw [← hα]
            _ = (f X)† ≫ α.hom := by simp only [Category.assoc, hY, Category.comp_id] }
    have hτMon : NatTrans.IsMonoidal τ :=
      { unit := by
          rw [UnitaryFDRep.forgetFunctor_ε]
          have h1' : f (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)) = 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜)) := h1
          exact FDHilbCat.hom_ext <| by
            change (f (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G))).hom.comp (ContinuousLinearMap.id 𝕜 _) =
              ContinuousLinearMap.id 𝕜 _
            rw [h1', FDHilbCat.id_hom, ContinuousLinearMap.comp_id]; rfl
        tensor := fun X Y ↦ by
          rw [UnitaryFDRep.forgetFunctor_μ]
          have ht' : f (X ⊗ Y) = f X ⊗ₘ f Y := htensor X Y
          exact FDHilbCat.hom_ext <| by
            change (f (X ⊗ Y)).hom.comp (ContinuousLinearMap.id 𝕜 _) =
              (ContinuousLinearMap.id 𝕜 _).comp (f X ⊗ₘ f Y).hom
            rw [ht', ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] }
    have hτInvMon : NatTrans.IsMonoidal τInv :=
      { unit := by
          rw [UnitaryFDRep.forgetFunctor_ε]
          have h1d : (f (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)))† = 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜)) := by
            rw [show f (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)) = 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜)) from h1]
            exact CategoryTheory.DaggerCategory.dagger_id (𝟙_ (FDHilbCat.{u, v} 𝕜))
          exact FDHilbCat.hom_ext <| by
            change ((f (𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)))†).hom.comp (ContinuousLinearMap.id 𝕜 _) =
              ContinuousLinearMap.id 𝕜 _
            rw [h1d, FDHilbCat.id_hom, ContinuousLinearMap.comp_id]; rfl
        tensor := fun X Y ↦ by
          rw [UnitaryFDRep.forgetFunctor_μ]
          have htd : (f (X ⊗ Y))† = (f X)† ⊗ₘ (f Y)† := by
            rw [show f (X ⊗ Y) = f X ⊗ₘ f Y from htensor X Y]
            exact DaggerMonoidalCategory.tensorHom_dagger (f X) (f Y)
          exact FDHilbCat.hom_ext <| by
            change ((f (X ⊗ Y))†).hom.comp (ContinuousLinearMap.id 𝕜 _) =
              (ContinuousLinearMap.id 𝕜 _).comp ((f X)† ⊗ₘ (f Y)†).hom
            rw [htd, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] }
    exact ⟨{ toAut := { asIso :=
                { hom := ⟨τ, hτMon⟩, inv := ⟨τInv, hτInvMon⟩
                  hom_inv_id := LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun X ↦
                    (hunit X).1))
                  inv_hom_id := LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun X ↦
                    (hunit X).2)) } }
             isUnitary := hunit }, rfl⟩

private lemma isClosed_tensor_pair (X Y : UnitaryFDRep.{u, v, w} 𝕜 G) :
    IsClosed {f : ∀ Z : UnitaryFDRep.{u, v, w} 𝕜 G, Z.toFDHilbCat ⟶ Z.toFDHilbCat |
      f (X ⊗ Y) = f X ⊗ₘ f Y} := by
  let P := ∀ Z : UnitaryFDRep.{u, v, w} 𝕜 G, Z.toFDHilbCat ⟶ Z.toFDHilbCat
  have hset : {f : P | f (X ⊗ Y) = f X ⊗ₘ f Y} =
      ⋂ x : X, ⋂ y : Y,
        {f : P | (f (X ⊗ Y)).hom (x ⊗ₜ[𝕜] y) = (f X).hom x ⊗ₜ[𝕜] (f Y).hom y} := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hf x y ↦ (congrArg
        (fun k : (X.toFDHilbCat ⊗ Y.toFDHilbCat : FDHilbCat.{u, v} 𝕜) ⟶ _ ↦
          k.hom (x ⊗ₜ[𝕜] y)) hf).trans (FDHilbCat.tensorHom_tmul (f X) (f Y) x y),
      fun h ↦ FDHilbCat.hom_ext <| ContinuousLinearMap.coe_inj.mp <| TensorProduct.ext'
        fun (x : X) (y : Y) ↦ (h x y).trans (FDHilbCat.tensorHom_tmul (f X) (f Y) x y).symm⟩
  rw [hset]; refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
  let XY : UnitaryFDRep.{u, v, w} 𝕜 G := X ⊗ Y
  exact isClosed_eq
    ((ContinuousLinearMap.apply 𝕜 (TensorProduct 𝕜 X Y) (x ⊗ₜ[𝕜] y)).continuous.comp
      ((homEquivCLM XY.toFDHilbCat XY.toFDHilbCat).continuous.comp (continuous_apply XY)))
    ((continuous_tmul X.toFDHilbCat Y.toFDHilbCat).comp
      (((ContinuousLinearMap.apply 𝕜 X x).continuous.comp
        ((homEquivCLM X.toFDHilbCat X.toFDHilbCat).continuous.comp (continuous_apply X))).prodMk
      ((ContinuousLinearMap.apply 𝕜 Y y).continuous.comp
        ((homEquivCLM Y.toFDHilbCat Y.toFDHilbCat).continuous.comp (continuous_apply Y)))))

private lemma isClosed_range_evalApp :
    IsClosed (Set.range (evalApp.{u, v, w} (𝕜 := 𝕜) (G := G))) := by
  let P := ∀ X : UnitaryFDRep.{u, v, w} 𝕜 G, X.toFDHilbCat ⟶ X.toFDHilbCat
  rw [evalApp_range_eq]
  have hC1 : IsClosed (⋂ X : UnitaryFDRep.{u, v, w} 𝕜 G,
      ({f : P | f X ≫ (f X)† = 𝟙 X.toFDHilbCat} ∩ {f : P | (f X)† ≫ f X = 𝟙 X.toFDHilbCat})) :=
    isClosed_iInter fun X ↦ by
      have hdag : Continuous fun f : P ↦ (f X)† :=
        (continuous_dagger_hom X.toFDHilbCat).comp (continuous_apply X)
      exact (isClosed_eq (((continuous_comp_hom X.toFDHilbCat).comp
          ((continuous_apply X).prodMk hdag)).congr fun _ ↦ rfl) continuous_const).inter
        (isClosed_eq (((continuous_comp_hom X.toFDHilbCat).comp
          (hdag.prodMk (continuous_apply X))).congr fun _ ↦ rfl) continuous_const)
  have hC2 : IsClosed (⋂ X : UnitaryFDRep.{u, v, w} 𝕜 G, ⋂ Y : UnitaryFDRep.{u, v, w} 𝕜 G,
      ⋂ α : X ⟶ Y, {f : P | α.hom ≫ f Y = f X ≫ α.hom}) :=
    isClosed_iInter fun X ↦ isClosed_iInter fun Y ↦ isClosed_iInter fun α ↦
      isClosed_eq
        ((((homEquivCLM X.toFDHilbCat Y.toFDHilbCat).symm.continuous.comp
          ((ContinuousLinearMap.compL 𝕜 X.toFDHilbCat Y.toFDHilbCat Y.toFDHilbCat).flip
            α.hom.hom).continuous).comp
          ((homEquivCLM Y.toFDHilbCat Y.toFDHilbCat).continuous.comp (continuous_apply Y))).congr
            fun _ ↦ FDHilbCat.hom_ext rfl)
        ((((homEquivCLM X.toFDHilbCat Y.toFDHilbCat).symm.continuous.comp
          (ContinuousLinearMap.compL 𝕜 X.toFDHilbCat X.toFDHilbCat Y.toFDHilbCat
            α.hom.hom).continuous).comp
          ((homEquivCLM X.toFDHilbCat X.toFDHilbCat).continuous.comp (continuous_apply X))).congr
            fun _ ↦ FDHilbCat.hom_ext rfl)
  exact ((hC1.inter hC2).inter (isClosed_eq (continuous_apply _) continuous_const)).inter
    (isClosed_iInter fun X ↦ isClosed_iInter fun Y ↦ isClosed_tensor_pair X Y)

/-- For any topological group `G` and `𝕜 ∈ {ℝ, ℂ}`, the group
`MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G)` is compact (realized as a closed
subset of the compact Tychonoff product of operator-norm unit balls on all objects). -/
instance instCompactSpaceMonoidalUnitaryAut :
    CompactSpace (MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G)) := by
  have hind : Topology.IsInducing (evalApp.{u, v, w} (𝕜 := 𝕜) (G := G)) :=
    MonoidalUnitaryAut.isInducing_app
  have hball : IsCompact (Set.univ.pi fun X : UnitaryFDRep.{u, v, w} 𝕜 G ↦
      Metric.closedBall (0 : X.toFDHilbCat ⟶ X.toFDHilbCat) 1) :=
    isCompact_univ_pi fun X ↦ by
      have : FiniteDimensional 𝕜 (X.toFDHilbCat ⟶ X.toFDHilbCat) :=
        finiteDimensional_hom X.toFDHilbCat X.toFDHilbCat
      have : ProperSpace (X.toFDHilbCat ⟶ X.toFDHilbCat) :=
        FiniteDimensional.proper 𝕜 (X.toFDHilbCat ⟶ X.toFDHilbCat)
      exact isCompact_closedBall 0 1
  have hsub : Set.range (evalApp.{u, v, w} (𝕜 := 𝕜) (G := G)) ⊆
      Set.univ.pi fun X : UnitaryFDRep.{u, v, w} 𝕜 G ↦
        Metric.closedBall (0 : X.toFDHilbCat ⟶ X.toFDHilbCat) 1 := by
    rintro _ ⟨η, rfl⟩ X _
    rw [Metric.mem_closedBall, dist_zero_right, FDHilbCat.norm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; change ‖(η.app X).hom v‖ ≤ ‖v‖
    rw [← FDHilbCat.linearIsometryEquivOfUnitary_apply (η.isUnitary_app X) v]
    exact le_of_eq ((FDHilbCat.linearIsometryEquivOfUnitary (η.isUnitary_app X)).norm_map v)
  rw [← isCompact_univ_iff, hind.isCompact_iff, Set.image_univ]
  exact hball.of_isClosed_subset isClosed_range_evalApp hsub

end FiberTopology

/-! ### Canonical Evaluation Homomorphism `G →* MonoidalUnitaryAut ω` -/

section EvaluationAut

variable (𝕜 : Type u) [RCLike 𝕜] (G : Type w) [Group G] [TopologicalSpace G]

private noncomputable def evalNatTrans (g : G) :
    UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G ⟶ UnitaryFDRep.forgetFunctor.{u, v, w} 𝕜 G where
  app X := FDHilbCat.ofCLM (X.rep g)
  naturality {_ _} f := FDHilbCat.hom_ext (f.comm g).symm

private lemma isMonoidal_evalNatTrans (g : G) :
    NatTrans.IsMonoidal (evalNatTrans.{u, v, w} 𝕜 G g) where
  unit := by
    rw [UnitaryFDRep.forgetFunctor_ε]
    change 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜)) ≫ FDHilbCat.ofCLM ((𝟙_ (UnitaryFDRep.{u, v, w} 𝕜 G)).rep g)
      = 𝟙 (𝟙_ (FDHilbCat.{u, v} 𝕜))
    rw [Category.id_comp]; apply FDHilbCat.hom_ext; ext c
    exact ContRepresentation.trivial_apply g c
  tensor X Y := by
    rw [UnitaryFDRep.forgetFunctor_μ]
    change 𝟙 (X.toFDHilbCat ⊗ Y.toFDHilbCat) ≫ FDHilbCat.ofCLM ((X ⊗ Y).rep g) =
      (FDHilbCat.ofCLM (X.rep g) ⊗ₘ FDHilbCat.ofCLM (Y.rep g)) ≫
        𝟙 (X.toFDHilbCat ⊗ Y.toFDHilbCat)
    rw [Category.id_comp, Category.comp_id]
    apply FDHilbCat.hom_ext; apply ContinuousLinearMap.coe_inj.mp; apply TensorProduct.ext'
    intro (x : X) (y : Y)
    change (X.rep.tprod Y.rep g) (x ⊗ₜ[𝕜] y) =
      (FDHilbCat.ofCLM (X.rep g) ⊗ₘ FDHilbCat.ofCLM (Y.rep g)).hom (x ⊗ₜ[𝕜] y)
    rw [ContRepresentation.tprod_apply, TensorProduct.mapL_tmul, FDHilbCat.tensorHom_tmul]; rfl

private lemma isUnitary_evalApp (g : G) (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    IsUnitary (FDHilbCat.ofCLM (X.rep g)) := by
  let e : X ≃ₗᵢ[𝕜] X :=
    { toLinearEquiv :=
        { toLinearMap := (X.rep g).toLinearMap, invFun := X.rep g⁻¹
          left_inv := fun v ↦ by
            change ((X.rep g⁻¹).comp (X.rep g)) v = v
            rw [← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel, map_one]; rfl
          right_inv := fun v ↦ by
            change ((X.rep g).comp (X.rep g⁻¹)) v = v
            rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel, map_one]; rfl }
      norm_map' := fun v ↦ X.isUnitary_rep.norm_map g v }
  rw [show FDHilbCat.ofCLM (X.rep g) = FDHilbCat.ofLinearIsometryEquiv e from
    FDHilbCat.hom_ext (ContinuousLinearMap.ext fun _ ↦ rfl)]
  exact FDHilbCat.isUnitary_ofLinearIsometryEquiv e

/-- Canonical evaluation homomorphism
`tannakaEvalAut 𝕜 G : G →* MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor 𝕜 G)` sending
`g : G` to the unitary monoidal natural automorphism with components `X ↦ X.rep g`. -/
noncomputable def tannakaEvalAut :
    G →* MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{u, v, w} 𝕜 G) where
  toFun g :=
    { toAut :=
        { asIso :=
            { hom := ⟨evalNatTrans.{u, v, w} 𝕜 G g, isMonoidal_evalNatTrans.{u, v, w} 𝕜 G g⟩
              inv := ⟨evalNatTrans.{u, v, w} 𝕜 G g⁻¹, isMonoidal_evalNatTrans.{u, v, w} 𝕜 G g⁻¹⟩
              hom_inv_id := LaxMonoidalFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦
                FDHilbCat.hom_ext <| by
                  change (X.rep g⁻¹).comp (X.rep g) = ContinuousLinearMap.id 𝕜 X
                  rw [← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel, map_one]; rfl
              inv_hom_id := LaxMonoidalFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦
                FDHilbCat.hom_ext <| by
                  change (X.rep g).comp (X.rep g⁻¹) = ContinuousLinearMap.id 𝕜 X
                  rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel, map_one]; rfl } }
      isUnitary := isUnitary_evalApp 𝕜 G g }
  map_one' := MonoidalUnitaryAut.ext_app fun X ↦ FDHilbCat.hom_ext <| by
    change X.rep 1 = ContinuousLinearMap.id 𝕜 X; rw [map_one]; rfl
  map_mul' g₁ g₂ := MonoidalUnitaryAut.ext_app fun X ↦ FDHilbCat.hom_ext <| by
    change X.rep (g₁ * g₂) = (X.rep g₁).comp (X.rep g₂); rw [map_mul]; rfl

/-- Component formula for `tannakaEvalAut 𝕜 G g` at an object `X : UnitaryFDRep 𝕜 G`. -/
@[simp, grind =] theorem tannakaEvalAut_app (g : G) (X : UnitaryFDRep.{u, v, w} 𝕜 G) :
    (tannakaEvalAut.{u, v, w} 𝕜 G g).app X = FDHilbCat.ofCLM (X.rep g) := by rfl

/-- Pointwise evaluation of `tannakaEvalAut 𝕜 G g` on a vector `v : X`. -/
@[grind =] theorem tannakaEvalAut_app_apply (g : G) (X : UnitaryFDRep.{u, v, w} 𝕜 G) (v : X) :
    ((tannakaEvalAut.{u, v, w} 𝕜 G g).app X).hom v = X.rep g v := by rfl

/-- The canonical evaluation homomorphism `tannakaEvalAut 𝕜 G` is continuous. -/
@[fun_prop] theorem continuous_tannakaEvalAut : Continuous (tannakaEvalAut.{u, v, w} 𝕜 G) :=
  MonoidalUnitaryAut.continuous_iff.mpr fun X ↦
    (homEquivCLM X.toFDHilbCat X.toFDHilbCat).symm.continuous.comp X.continuous_rep

end EvaluationAut

/-! ### Algebraic Construction and Homomorphism `TannakaSpectrum G →* MonoidalUnitaryAut ω` -/

section AlgebraicConstruction

variable {G : Type w} [Group G] [TopologicalSpace G]

private noncomputable def appCLM
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (X : UnitaryFDRep.{0, v, w} ℂ G) : X →L[ℂ] X := (η.app X).hom

private lemma appCLM_one (X : UnitaryFDRep.{0, v, w} ℂ G) :
    appCLM (1 : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G)) X =
      ContinuousLinearMap.id ℂ X := rfl

private lemma appCLM_mul
    (η₁ η₂ : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (X : UnitaryFDRep.{0, v, w} ℂ G) (v : X) :
    appCLM (η₁ * η₂) X v = appCLM η₁ X (appCLM η₂ X v) := rfl

private lemma appCLM_naturality
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    {X Y : UnitaryFDRep.{0, v, w} ℂ G} (f : X ⟶ Y) (v : X) :
    appCLM η Y (f.hom.hom v) = f.hom.hom (appCLM η X v) :=
  congrArg (fun k : X.toFDHilbCat ⟶ Y.toFDHilbCat ↦ k.hom v) (η.naturality f)

private lemma appCLM_tensorUnit
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (u : 𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) :
    appCLM η (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) u = u := by
  have hε := η.ε_comp_app_tensorUnit
  change Functor.LaxMonoidal.ε (UnitaryFDRep.forgetFunctor.{0, v, w} ℂ G) ≫
      η.app (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) =
    Functor.LaxMonoidal.ε (UnitaryFDRep.forgetFunctor.{0, v, w} ℂ G) at hε
  rw [UnitaryFDRep.forgetFunctor_ε] at hε
  let a : 𝟙_ (FDHilbCat.{0, v} ℂ) ⟶ 𝟙_ (FDHilbCat.{0, v} ℂ) :=
    η.app (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G))
  have hε' : 𝟙 (𝟙_ (FDHilbCat.{0, v} ℂ)) ≫ a = 𝟙 (𝟙_ (FDHilbCat.{0, v} ℂ)) := hε
  rw [Category.id_comp] at hε'
  exact congrArg (fun k : 𝟙_ (FDHilbCat.{0, v} ℂ) ⟶ 𝟙_ (FDHilbCat.{0, v} ℂ) ↦ k.hom u) hε'

private lemma appCLM_tensor_tmul
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (X Y : UnitaryFDRep.{0, v, w} ℂ G) (x : X) (y : Y) :
    appCLM η (X ⊗ Y : UnitaryFDRep.{0, v, w} ℂ G) (x ⊗ₜ[ℂ] y) =
      appCLM η X x ⊗ₜ[ℂ] appCLM η Y y :=
  (congrArg (fun k : (X.toFDHilbCat ⊗ Y.toFDHilbCat : FDHilbCat.{0, v} ℂ) ⟶ _ ↦
    k.hom (x ⊗ₜ[ℂ] y)) (η.app_tensorHom X Y)).trans
    (FDHilbCat.tensorHom_tmul (η.app X) (η.app Y) x y)

private lemma inner_unitVec_self :
    inner ℂ (WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ (1 : ℂ)))
      (WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ (1 : ℂ))) = 1 := by
  rw [PiLp.inner_apply]; simp

private noncomputable def repMatrixCoeff (X : UnitaryFDRep.{0, v, w} ℂ G) (v w : X) :
    representativeStarSubalgebra ℂ G :=
  ⟨X.rep.matrixCoeff X.continuous_rep v w,
    (mem_representativeStarSubalgebra_iff).mpr
      (matrixCoeff_mem_representativeSubmodule X.rep X.continuous_rep v w)⟩

private lemma coe_repMatrixCoeff_apply (X : UnitaryFDRep.{0, v, w} ℂ G) (v w : X) (g : G) :
    (repMatrixCoeff X v w : C(G, ℂ)) g = inner ℂ (X.rep g v) w :=
  ContRepresentation.matrixCoeff_apply X.rep X.continuous_rep v w g

private lemma repMatrixCoeff_add_left (X : UnitaryFDRep.{0, v, w} ℂ G) (v₁ v₂ w : X) :
    repMatrixCoeff X (v₁ + v₂) w = repMatrixCoeff X v₁ w + repMatrixCoeff X v₂ w := by
  ext g; simp [coe_repMatrixCoeff_apply, map_add, inner_add_left]

private lemma repMatrixCoeff_smul_left (X : UnitaryFDRep.{0, v, w} ℂ G) (c : ℂ) (v w : X) :
    repMatrixCoeff X (c • v) w = star c • repMatrixCoeff X v w := by
  ext g; simp [coe_repMatrixCoeff_apply, map_smul, inner_smul_left]

private lemma repMatrixCoeff_smul_right (X : UnitaryFDRep.{0, v, w} ℂ G) (c : ℂ) (v w : X) :
    repMatrixCoeff X v (c • w) = c • repMatrixCoeff X v w := by
  ext g; simp [coe_repMatrixCoeff_apply, inner_smul_right]

private lemma repMatrixCoeff_sum_right {ι : Type*} (s : Finset ι)
    (X : UnitaryFDRep.{0, v, w} ℂ G) (v : X) (f : ι → X) :
    repMatrixCoeff X v (∑ i ∈ s, f i) = ∑ i ∈ s, repMatrixCoeff X v (f i) := by
  ext g; simp [coe_repMatrixCoeff_apply, inner_sum]

private lemma repMatrixCoeff_intertwiner {X Y : UnitaryFDRep.{0, v, w} ℂ G} (f : X ⟶ Y)
    (v : X) (w : Y) :
    repMatrixCoeff X v (ContinuousLinearMap.adjoint f.hom.hom w) =
      repMatrixCoeff Y (f.hom.hom v) w := by
  ext g; rw [coe_repMatrixCoeff_apply, coe_repMatrixCoeff_apply,
    ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (fun u ↦ inner ℂ u w) (UnitaryFDRep.comm_apply f g v)

private lemma repMatrixCoeff_tensorUnit (v w : 𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) :
    repMatrixCoeff (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) v w =
      algebraMap ℂ (representativeStarSubalgebra ℂ G) (inner ℂ v w) := by
  ext g; rw [coe_repMatrixCoeff_apply, show (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)).rep g v = v from
    ContRepresentation.trivial_apply g v]; rfl

private lemma repMatrixCoeff_tensorObj (X Y : UnitaryFDRep.{0, v, w} ℂ G)
    (v₁ w₁ : X) (v₂ w₂ : Y) :
    repMatrixCoeff (X ⊗ Y : UnitaryFDRep.{0, v, w} ℂ G) (v₁ ⊗ₜ[ℂ] v₂) (w₁ ⊗ₜ[ℂ] w₂) =
      repMatrixCoeff X v₁ w₁ * repMatrixCoeff Y v₂ w₂ := by
  ext g; exact congrArg (fun F : C(G, ℂ) ↦ F g)
    (ContRepresentation.matrixCoeff_tprod X.rep Y.rep X.continuous_rep Y.continuous_rep
      v₁ w₁ v₂ w₂)

private noncomputable def clmOfAlgHom (φ : representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ)
    (X : UnitaryFDRep.{0, v, w} ℂ G) : X →L[ℂ] X :=
  let e := stdOrthonormalBasis ℂ X
  ({ toFun := fun v ↦ ∑ i, star (φ (repMatrixCoeff X v (e i))) • e i
     map_add' := fun v₁ v₂ ↦ by
       rw [← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl fun i _ ↦ by rw [repMatrixCoeff_add_left, map_add, star_add,
         add_smul]
     map_smul' := fun c v ↦ by
       simp only [RingHom.id_apply, Finset.smul_sum]
       exact Finset.sum_congr rfl fun i _ ↦ by rw [repMatrixCoeff_smul_left, map_smul, smul_eq_mul,
         star_mul', star_star, mul_smul] } :
    X →ₗ[ℂ] X).toContinuousLinearMap

private lemma inner_clmOfAlgHom (φ : representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ)
    (X : UnitaryFDRep.{0, v, w} ℂ G) (v w : X) :
    inner ℂ (clmOfAlgHom φ X v) w = φ (repMatrixCoeff X v w) := by
  let e := stdOrthonormalBasis ℂ X
  change inner ℂ (∑ i, star (φ (repMatrixCoeff X v (e i))) • e i) w = φ (repMatrixCoeff X v w)
  rw [sum_inner]
  calc
    ∑ i, inner ℂ (star (φ (repMatrixCoeff X v (e i))) • e i) w
        = ∑ i, φ (repMatrixCoeff X v (e i)) * inner ℂ (e i) w :=
          Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left]; simp
    _ = ∑ i, φ (inner ℂ (e i) w • repMatrixCoeff X v (e i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    _ = φ (∑ i, repMatrixCoeff X v (inner ℂ (e i) w • e i)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [repMatrixCoeff_smul_right]
    _ = φ (repMatrixCoeff X v (∑ i, inner ℂ (e i) w • e i)) := by rw [repMatrixCoeff_sum_right]
    _ = φ (repMatrixCoeff X v w) := by rw [e.sum_repr' w]

private lemma clmOfAlgHom_naturality (φ : representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ)
    {X Y : UnitaryFDRep.{0, v, w} ℂ G} (f : X ⟶ Y) :
    f.hom ≫ FDHilbCat.ofCLM (clmOfAlgHom φ Y) = FDHilbCat.ofCLM (clmOfAlgHom φ X) ≫ f.hom := by
  apply FDHilbCat.hom_ext; ext (v : X); apply ext_inner_right ℂ; intro (w : Y)
  change inner ℂ (clmOfAlgHom φ Y (f.hom.hom v)) w = inner ℂ (f.hom.hom (clmOfAlgHom φ X v)) w
  rw [inner_clmOfAlgHom, ← ContinuousLinearMap.adjoint_inner_right, inner_clmOfAlgHom]
  exact congrArg φ (repMatrixCoeff_intertwiner f v w).symm

private lemma clmOfAlgHom_unit (φ : representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ) :
    FDHilbCat.ofCLM (clmOfAlgHom φ (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G))) =
      𝟙 (𝟙_ (FDHilbCat.{0, v} ℂ)) := by
  apply FDHilbCat.hom_ext; ext v; apply ext_inner_right ℂ; intro w
  change inner ℂ (clmOfAlgHom φ (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) v) w = inner ℂ v w
  rw [inner_clmOfAlgHom, repMatrixCoeff_tensorUnit, AlgHom.commutes]; rfl

private lemma clmOfAlgHom_tensor (φ : representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ)
    (X Y : UnitaryFDRep.{0, v, w} ℂ G) :
    FDHilbCat.ofCLM (clmOfAlgHom φ (X ⊗ Y : UnitaryFDRep.{0, v, w} ℂ G)) =
      FDHilbCat.ofCLM (clmOfAlgHom φ X) ⊗ₘ FDHilbCat.ofCLM (clmOfAlgHom φ Y) := by
  apply FDHilbCat.hom_ext; apply ContinuousLinearMap.coe_inj.mp; apply TensorProduct.ext'
  intro (v₁ : X) (v₂ : Y); apply ext_inner_right ℂ; intro w
  induction w using TensorProduct.inductionOn with
  | tmul w₁ w₂ =>
    change inner ℂ (clmOfAlgHom φ (X ⊗ Y : UnitaryFDRep.{0, v, w} ℂ G) (v₁ ⊗ₜ[ℂ] v₂))
        (w₁ ⊗ₜ[ℂ] w₂) =
      inner ℂ ((FDHilbCat.ofCLM (clmOfAlgHom φ X) ⊗ₘ FDHilbCat.ofCLM (clmOfAlgHom φ Y)).hom
        (v₁ ⊗ₜ[ℂ] v₂)) (w₁ ⊗ₜ[ℂ] w₂)
    rw [inner_clmOfAlgHom, repMatrixCoeff_tensorObj, map_mul, FDHilbCat.tensorHom_tmul]
    change φ (repMatrixCoeff X v₁ w₁) * φ (repMatrixCoeff Y v₂ w₂) =
      inner ℂ (clmOfAlgHom φ X v₁ ⊗ₜ[ℂ] clmOfAlgHom φ Y v₂) (w₁ ⊗ₜ[ℂ] w₂)
    rw [TensorProduct.inner_tmul, inner_clmOfAlgHom, inner_clmOfAlgHom]
  | add w₁ w₂ hw₁ hw₂ => rw [inner_add_right, inner_add_right, hw₁, hw₂]

private noncomputable def convMulAlgHom (φ₁ φ₂ : representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ) :
    representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.lmul' ℂ (S := ℂ)).comp
    ((Algebra.TensorProduct.map φ₁ φ₂).comp (representativeComul ℂ G))

private lemma clmOfAlgHom_convMul (φ₁ φ₂ : representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ)
    (X : UnitaryFDRep.{0, v, w} ℂ G) :
    clmOfAlgHom (convMulAlgHom φ₁ φ₂) X = (clmOfAlgHom φ₁ X).comp (clmOfAlgHom φ₂ X) := by
  let e := stdOrthonormalBasis ℂ X
  ext v; apply ext_inner_right ℂ; intro w
  rw [inner_clmOfAlgHom]
  change (Algebra.TensorProduct.lmul' ℂ (S := ℂ))
      ((Algebra.TensorProduct.map φ₁ φ₂) (representativeComul ℂ G (repMatrixCoeff X v w))) =
    inner ℂ (clmOfAlgHom φ₁ X (clmOfAlgHom φ₂ X v)) w
  have hcomul : representativeComul ℂ G (repMatrixCoeff X v w) =
      ∑ i, repMatrixCoeff X (e i) w ⊗ₜ[ℂ] repMatrixCoeff X v (e i) :=
    representativeComul_matrixCoeff X.rep X.continuous_rep e v w
  rw [hcomul, map_sum, map_sum]
  conv_rhs => rw [← e.sum_repr' (clmOfAlgHom φ₂ X v), map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, map_smul,
    inner_smul_left, inner_conj_symm, inner_clmOfAlgHom, inner_clmOfAlgHom, mul_comm]

private lemma clmOfAlgHom_counit (X : UnitaryFDRep.{0, v, w} ℂ G) :
    clmOfAlgHom (representativeCounit ℂ G).toAlgHom X = ContinuousLinearMap.id ℂ X := by
  ext v; apply ext_inner_right ℂ; intro w
  rw [inner_clmOfAlgHom]
  exact representativeCounit_matrixCoeff X.rep X.continuous_rep v w

private noncomputable def laxMonoidalHomOfAlgHom (φ : representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ) :
    UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G ⟶
      UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G :=
  let τ : UnitaryFDRep.forgetFunctor.{0, v, w} ℂ G ⟶ UnitaryFDRep.forgetFunctor.{0, v, w} ℂ G :=
    { app := fun X ↦ FDHilbCat.ofCLM (clmOfAlgHom φ X)
      naturality := fun {_ _} f ↦ clmOfAlgHom_naturality φ f }
  have hτ : NatTrans.IsMonoidal τ :=
    { unit := by
        rw [UnitaryFDRep.forgetFunctor_ε]
        exact FDHilbCat.hom_ext <| by
          change (clmOfAlgHom φ (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G))).comp
              (ContinuousLinearMap.id ℂ _) = ContinuousLinearMap.id ℂ _
          rw [ContinuousLinearMap.comp_id]
          exact congrArg (fun k ↦ k.hom) (clmOfAlgHom_unit φ)
      tensor := fun X Y ↦ by
        rw [UnitaryFDRep.forgetFunctor_μ]
        exact FDHilbCat.hom_ext <| by
          change (clmOfAlgHom φ (X ⊗ Y : UnitaryFDRep.{0, v, w} ℂ G)).comp
              (ContinuousLinearMap.id ℂ _) =
            (ContinuousLinearMap.id ℂ _).comp
              (FDHilbCat.ofCLM (clmOfAlgHom φ X) ⊗ₘ FDHilbCat.ofCLM (clmOfAlgHom φ Y)).hom
          rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
          exact congrArg (fun k ↦ k.hom) (clmOfAlgHom_tensor φ X Y) }
  ⟨τ, hτ⟩

private lemma isUnitary_clmOfAlgHom (ω : TannakaSpectrum G) (X : UnitaryFDRep.{0, v, w} ℂ G) :
    IsUnitary (FDHilbCat.ofCLM (clmOfAlgHom ω.toStarAlgHom.toAlgHom X)) := by
  let e := stdOrthonormalBasis ℂ X
  let T : X →L[ℂ] X := clmOfAlgHom ω.toStarAlgHom.toAlgHom X
  have hisom : ∀ v₁ v₂ : X, inner ℂ (T v₁) (T v₂) = inner ℂ v₁ v₂ := fun v₁ v₂ ↦ by
    have hsum : ∑ i, repMatrixCoeff X v₁ (e i) * star (repMatrixCoeff X v₂ (e i)) =
        algebraMap ℂ (representativeStarSubalgebra ℂ G) (inner ℂ v₁ v₂) := by
      ext g
      change ((representativeStarSubalgebra ℂ G).subtype
          (∑ i, repMatrixCoeff X v₁ (e i) * star (repMatrixCoeff X v₂ (e i)))) g = inner ℂ v₁ v₂
      rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
      have hterm : ∀ i,
          ((representativeStarSubalgebra ℂ G).subtype
              (repMatrixCoeff X v₁ (e i) * star (repMatrixCoeff X v₂ (e i)))) g =
            inner ℂ (X.rep g v₁) (e i) * inner ℂ (e i) (X.rep g v₂) := fun i ↦ by
        rw [map_mul, map_star, ContinuousMap.mul_apply, ContinuousMap.star_apply]
        change (repMatrixCoeff X v₁ (e i) : C(G, ℂ)) g *
            star ((repMatrixCoeff X v₂ (e i) : C(G, ℂ)) g) = _
        rw [coe_repMatrixCoeff_apply, coe_repMatrixCoeff_apply, RCLike.star_def, inner_conj_symm]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, e.sum_inner_mul_inner,
        X.isUnitary_rep.inner_map_map]
    calc
      inner ℂ (T v₁) (T v₂)
          = ∑ i, inner ℂ (T v₁) (e i) * inner ℂ (e i) (T v₂) :=
            (e.sum_inner_mul_inner (T v₁) (T v₂)).symm
      _ = ∑ i, inner ℂ (T v₁) (e i) * star (inner ℂ (T v₂) (e i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.star_def, inner_conj_symm]
      _ = ∑ i, ω (repMatrixCoeff X v₁ (e i)) * star (ω (repMatrixCoeff X v₂ (e i))) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [inner_clmOfAlgHom, inner_clmOfAlgHom]; rfl
      _ = ω (∑ i, repMatrixCoeff X v₁ (e i) * star (repMatrixCoeff X v₂ (e i))) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_star]
      _ = ω (algebraMap ℂ (representativeStarSubalgebra ℂ G) (inner ℂ v₁ v₂)) := by rw [hsum]
      _ = inner ℂ v₁ v₂ := AlgHomClass.commutes ω _
  have hnorm : ∀ v : X, ‖T v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hre := congrArg Complex.re (hisom v v)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
      simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
        using hre
    nlinarith [norm_nonneg (T v), norm_nonneg v]
  let iso : X →ₗᵢ[ℂ] X := ⟨T.toLinearMap, hnorm⟩
  let eqv : X ≃ₗᵢ[ℂ] X :=
    { LinearEquiv.ofBijective iso.toLinearMap
        ⟨iso.injective, LinearMap.surjective_of_injective iso.injective⟩ with norm_map' := hnorm }
  rw [show FDHilbCat.ofCLM T = FDHilbCat.ofLinearIsometryEquiv eqv from
    FDHilbCat.hom_ext (ContinuousLinearMap.ext fun _ ↦ rfl)]
  exact FDHilbCat.isUnitary_ofLinearIsometryEquiv eqv

private lemma continuous_sum_aux {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
      fun a ↦ by simp [Finset.sum_insert hi]

private lemma convMul_eq_counit_of_mul_eq_one {ω₁ ω₂ : TannakaSpectrum G} (h : ω₁ * ω₂ = 1) :
    convMulAlgHom ω₁.toStarAlgHom.toAlgHom ω₂.toStarAlgHom.toAlgHom =
      (representativeCounit ℂ G).toAlgHom := by
  ext f
  have hf : (ω₁ * ω₂) f = (1 : TannakaSpectrum G) f := congrArg (fun χ : TannakaSpectrum G ↦ χ f) h
  rw [TannakaSpectrum.mul_apply, TannakaSpectrum.one_apply] at hf
  simpa only [convMulAlgHom, AlgHom.comp_apply, StarAlgHom.coe_toAlgHom,
    representativeCounit_apply] using hf

variable (G) [ContinuousInv G]

/-- Canonical group homomorphism `ofTannakaSpectrum G` from `TannakaSpectrum G` to
`MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor ℂ G)`, realizing every `ω` with
`⟪((ofTannakaSpectrum G ω).app X).hom v, w⟫_ℂ = ω (c^X_{v, w})`. -/
noncomputable def ofTannakaSpectrum :
    TannakaSpectrum G →* MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G)
    where
  toFun ω :=
    { toAut :=
        { asIso :=
            { hom := laxMonoidalHomOfAlgHom.{v, w} ω.toStarAlgHom.toAlgHom
              inv := laxMonoidalHomOfAlgHom.{v, w} ω⁻¹.toStarAlgHom.toAlgHom
              hom_inv_id := LaxMonoidalFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦
                FDHilbCat.hom_ext <| by
                  change (clmOfAlgHom ω⁻¹.toStarAlgHom.toAlgHom X).comp
                      (clmOfAlgHom ω.toStarAlgHom.toAlgHom X) = ContinuousLinearMap.id ℂ X
                  rw [← clmOfAlgHom_convMul, convMul_eq_counit_of_mul_eq_one (inv_mul_cancel ω),
                    clmOfAlgHom_counit]
              inv_hom_id := LaxMonoidalFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦
                FDHilbCat.hom_ext <| by
                  change (clmOfAlgHom ω.toStarAlgHom.toAlgHom X).comp
                      (clmOfAlgHom ω⁻¹.toStarAlgHom.toAlgHom X) = ContinuousLinearMap.id ℂ X
                  rw [← clmOfAlgHom_convMul, convMul_eq_counit_of_mul_eq_one (mul_inv_cancel ω),
                    clmOfAlgHom_counit] } }
      isUnitary := isUnitary_clmOfAlgHom ω }
  map_one' := MonoidalUnitaryAut.ext_app fun X ↦ FDHilbCat.hom_ext <| clmOfAlgHom_counit X
  map_mul' ω₁ ω₂ := MonoidalUnitaryAut.ext_app fun X ↦ FDHilbCat.hom_ext <| by
    change clmOfAlgHom (ω₁ * ω₂).toStarAlgHom.toAlgHom X =
      (clmOfAlgHom ω₁.toStarAlgHom.toAlgHom X).comp (clmOfAlgHom ω₂.toStarAlgHom.toAlgHom X)
    rw [← clmOfAlgHom_convMul]; rfl

variable {G} in
/-- Defining inner-product formula for `ofTannakaSpectrum`:
`⟪((ofTannakaSpectrum G ω).app X).hom v, w⟫_ℂ = ω (c^X_{v, w})`. -/
@[grind =] theorem inner_ofTannakaSpectrum_app
    (ω : TannakaSpectrum G) (X : UnitaryFDRep.{0, v, w} ℂ G) (v w : X) :
    inner ℂ (((ofTannakaSpectrum.{v, w} G ω).app X).hom v) w =
      ω ⟨X.rep.matrixCoeff X.continuous_rep v w,
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule X.rep X.continuous_rep v w)⟩ :=
  inner_clmOfAlgHom ω.toStarAlgHom.toAlgHom X v w

/-- `ofTannakaSpectrum G` is continuous for the pointwise topology on `TannakaSpectrum G` and the
pointwise operator-norm topology on `MonoidalUnitaryAut`. -/
@[fun_prop]
theorem continuous_ofTannakaSpectrum : Continuous (ofTannakaSpectrum.{v, w} G) := by
  refine MonoidalUnitaryAut.continuous_iff.mpr fun X ↦ ?_
  let e := stdOrthonormalBasis ℂ X
  have hL : Continuous fun ω : TannakaSpectrum G ↦
      ∑ i, ∑ j, star (ω (repMatrixCoeff X (e j) (e i))) •
        ((InnerProductSpace.toDual ℂ X (e j)).smulRight (e i)) :=
    continuous_sum_aux Finset.univ _ fun i _ ↦ continuous_sum_aux Finset.univ _ fun j _ ↦
      (continuous_star.comp
        (TannakaSpectrum.continuous_eval (repMatrixCoeff X (e j) (e i)))).smul continuous_const
  refine ((homEquivCLM X.toFDHilbCat X.toFDHilbCat).symm.continuous.comp
    (hL.congr fun ω ↦ ?_)).congr fun _ ↦ FDHilbCat.hom_ext rfl
  ext v; conv_rhs => rw [← e.sum_repr' v]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ∑ i, star (ω (repMatrixCoeff X (e j) (e i))) • inner ℂ (e j) v • e i =
    inner ℂ (e j) v • ∑ i, star (ω (repMatrixCoeff X (e j) (e i))) • e i
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

end AlgebraicConstruction

/-! ### Inverse Homomorphism `MonoidalUnitaryAut ω →* TannakaSpectrum G` and Isomorphisms -/

section SpectrumEquivalence

variable {G : Type w} [Group G] [TopologicalSpace G]

private lemma withLp_prod_eq_inl_add_inr {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (x : E) (y : F) :
    (WithLp.toLp 2 (x, (0 : F)) : WithLp 2 (E × F)) + WithLp.toLp 2 ((0 : E), y) =
      WithLp.toLp 2 (x, y) := by
  apply (WithLp.equiv 2 (E × F)).injective
  ext <;> simp

private lemma directSum_app_apply
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (X Y : UnitaryFDRep.{0, v, w} ℂ G) (p : WithLp 2 (X × Y)) :
    appCLM η (UnitaryFDRep.directSum X Y) p =
      WithLp.toLp 2 (appCLM η X p.ofLp.1, appCLM η Y p.ofLp.2) := by
  have hp : p = (UnitaryFDRep.directSumInl X Y).hom.hom p.ofLp.1 +
      (UnitaryFDRep.directSumInr X Y).hom.hom p.ofLp.2 := by
    rw [UnitaryFDRep.directSumInl_apply, UnitaryFDRep.directSumInr_apply]
    exact (withLp_prod_eq_inl_add_inr p.ofLp.1 p.ofLp.2).symm
  conv_lhs =>
    rw [hp, map_add, appCLM_naturality η (UnitaryFDRep.directSumInl X Y) p.ofLp.1,
      appCLM_naturality η (UnitaryFDRep.directSumInr X Y) p.ofLp.2]
  rw [UnitaryFDRep.directSumInl_apply, UnitaryFDRep.directSumInr_apply]
  exact withLp_prod_eq_inl_add_inr (appCLM η X p.ofLp.1) (appCLM η Y p.ofLp.2)

private lemma inner_app_eq_zero_of_matrixCoeff_eq_zero
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (X : UnitaryFDRep.{0, v, w} ℂ G) {v w : X}
    (h0 : X.rep.matrixCoeff X.continuous_rep v w = 0) :
    inner ℂ (appCLM η X v) w = 0 := by
  let S := UnitaryFDRep.cyclicSubmodule X v
  have hS : ∀ g : G, ∀ u ∈ S, X.rep g u ∈ S := fun g _ hu ↦
    UnitaryFDRep.rep_mem_cyclicSubmodule X v g hu
  let ι : UnitaryFDRep.subrep X S hS ⟶ X := UnitaryFDRep.subrepIncl X S hS
  let v₀ : UnitaryFDRep.subrep X S hS := ⟨v, UnitaryFDRep.mem_cyclicSubmodule_self X v⟩
  have hmem : appCLM η X v ∈ S := by
    have hv : ι.hom.hom v₀ = v := UnitaryFDRep.subrepIncl_apply X S hS v₀
    rw [← hv, appCLM_naturality η ι v₀]
    let u : S := appCLM η (UnitaryFDRep.subrep X S hS) v₀
    rw [show ι.hom.hom u = (u : X) from UnitaryFDRep.subrepIncl_apply X S hS u]; exact u.2
  exact UnitaryFDRep.inner_eq_zero_of_matrixCoeff_eq_zero X h0 hmem

private lemma inner_app_well_defined
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    {X Y : UnitaryFDRep.{0, v, w} ℂ G} {v w : X} {v' w' : Y}
    (hEq : X.rep.matrixCoeff X.continuous_rep v w = Y.rep.matrixCoeff Y.continuous_rep v' w') :
    inner ℂ (appCLM η X v) w = inner ℂ (appCLM η Y v') w' := by
  let Z := UnitaryFDRep.directSum X Y
  let vz : WithLp 2 (X × Y) := WithLp.toLp 2 (v, -v')
  let wz : WithLp 2 (X × Y) := WithLp.toLp 2 (w, w')
  have h0 : Z.rep.matrixCoeff Z.continuous_rep vz wz = 0 := by
    rw [UnitaryFDRep.matrixCoeff_directSum]; ext g
    simp [vz, wz, ContRepresentation.matrixCoeff_apply, map_neg, inner_neg_left,
      congrArg (fun F : C(G, ℂ) ↦ F g) hEq]
  have hinner0 : inner ℂ (appCLM η (UnitaryFDRep.directSum X Y) vz) wz = 0 :=
    inner_app_eq_zero_of_matrixCoeff_eq_zero η Z h0
  rw [directSum_app_apply η X Y vz] at hinner0
  change inner ℂ (WithLp.toLp 2 (appCLM η X v, appCLM η Y (-v'))) (WithLp.toLp 2 (w, w')) = 0
    at hinner0
  rw [WithLp.prod_inner_apply] at hinner0
  change inner ℂ (appCLM η X v) w + inner ℂ (appCLM η Y (-v')) w' = 0 at hinner0
  rw [map_neg, inner_neg_left] at hinner0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hinner0)

private lemma inner_app_conjugate_basis
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    {ι : Type*} [Fintype ι]
    (X : UnitaryFDRep.{0, v, w} ℂ G) (e : OrthonormalBasis ι ℂ X) (c b : ι) :
    inner ℂ (appCLM η (UnitaryFDRep.conjugate X e) (e c)) (e b) =
      star (inner ℂ (appCLM η X (e c)) (e b)) := by
  classical
  let Xc := UnitaryFDRep.conjugate X e; let ec : ι → Xc := fun i ↦ e i
  let T : X →L[ℂ] X := appCLM η X; let Tc : X →L[ℂ] X := appCLM η Xc
  let u : 𝟙_ (UnitaryFDRep.{0, v, w} ℂ G) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
  have hcoev : ∑ i : ι, T (e i) ⊗ₜ[ℂ] Tc (e i) = ∑ i : ι, e i ⊗ₜ[ℂ] e i := by
    have hnat := appCLM_naturality η (UnitaryFDRep.conjugateCoeval X e) u
    have hLHS : appCLM η (X ⊗ Xc : UnitaryFDRep.{0, v, w} ℂ G)
        ((UnitaryFDRep.conjugateCoeval X e).hom.hom u) = ∑ i : ι, T (e i) ⊗ₜ[ℂ] Tc (e i) := by
      rw [UnitaryFDRep.conjugateCoeval_apply]
      change appCLM η (X ⊗ Xc : UnitaryFDRep.{0, v, w} ℂ G)
          ((1 : ℂ) • ∑ i : ι, e i ⊗ₜ[ℂ] ec i) = _
      rw [one_smul, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ appCLM_tensor_tmul η X Xc (e i) (ec i)
    have hRHS : (UnitaryFDRep.conjugateCoeval X e).hom.hom
        (appCLM η (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) u) = ∑ i : ι, e i ⊗ₜ[ℂ] e i := by
      rw [appCLM_tensorUnit η u, UnitaryFDRep.conjugateCoeval_apply]
      change (1 : ℂ) • ∑ i : ι, e i ⊗ₜ[ℂ] e i = _; rw [one_smul]
    exact hLHS.symm.trans (hnat.trans hRHS)
  have horth : ∀ i j : ι, inner ℂ (e i) (e j) = if i = j then (1 : ℂ) else 0 :=
    (orthonormal_iff_ite (𝕜 := ℂ)).mp e.orthonormal
  have hdelta : ∀ a : ι,
      ∑ i : ι, inner ℂ (T (e i)) (e a) * inner ℂ (Tc (e i)) (e b) =
        if a = b then (1 : ℂ) else 0 := fun a ↦ by
    have hinner := congrArg (fun z : TensorProduct ℂ X X ↦ inner ℂ z (e a ⊗ₜ[ℂ] e b)) hcoev
    rw [sum_inner, sum_inner] at hinner
    have hL : ∑ i : ι, inner ℂ (T (e i) ⊗ₜ[ℂ] Tc (e i)) (e a ⊗ₜ[ℂ] e b) =
        ∑ i : ι, inner ℂ (T (e i)) (e a) * inner ℂ (Tc (e i)) (e b) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [TensorProduct.inner_tmul]
    have hR : ∑ i : ι, inner ℂ (e i ⊗ₜ[ℂ] e i) (e a ⊗ₜ[ℂ] e b) =
        if a = b then (1 : ℂ) else 0 := by
      calc
        ∑ i : ι, inner ℂ (e i ⊗ₜ[ℂ] e i) (e a ⊗ₜ[ℂ] e b)
            = ∑ i : ι, (if i = a then (1 : ℂ) else 0) * (if i = b then (1 : ℂ) else 0) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [TensorProduct.inner_tmul, horth i a, horth i b]
        _ = if a = b then (1 : ℂ) else 0 := by simp [eq_comm]
    exact hL.symm.trans (hinner.trans hR)
  have hT_unit : ∀ i j : ι, inner ℂ (T (e i)) (T (e j)) = inner ℂ (e i) (e j) := fun i j ↦ by
    let eqv := FDHilbCat.linearIsometryEquivOfUnitary (η.isUnitary_app X)
    rw [show T (e i) = eqv (e i) from
        (FDHilbCat.linearIsometryEquivOfUnitary_apply (η.isUnitary_app X) (e i)).symm,
      show T (e j) = eqv (e j) from
        (FDHilbCat.linearIsometryEquivOfUnitary_apply (η.isUnitary_app X) (e j)).symm]
    exact eqv.inner_map_map (e i) (e j)
  calc
    inner ℂ (Tc (e c)) (e b)
        = ∑ i : ι, inner ℂ (e i) (e c) * inner ℂ (Tc (e i)) (e b) := by simp [horth]
    _ = ∑ i : ι, inner ℂ (T (e i)) (T (e c)) * inner ℂ (Tc (e i)) (e b) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hT_unit]
    _ = ∑ i : ι, (∑ a : ι, inner ℂ (T (e i)) (e a) * inner ℂ (e a) (T (e c))) *
          inner ℂ (Tc (e i)) (e b) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [e.sum_inner_mul_inner]
    _ = ∑ a : ι, (∑ i : ι, inner ℂ (T (e i)) (e a) * inner ℂ (Tc (e i)) (e b)) *
          inner ℂ (e a) (T (e c)) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ a : ι, (if a = b then (1 : ℂ) else 0) * inner ℂ (e a) (T (e c)) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hdelta a]
    _ = inner ℂ (e b) (T (e c)) := by simp
    _ = star (inner ℂ (T (e c)) (e b)) := by rw [RCLike.star_def, inner_conj_symm]

variable [IsTopologicalGroup G] [CompactSpace G]

private lemma exists_unitaryFDRep_matrixCoeff (f : representativeStarSubalgebra ℂ G) :
    ∃ (X : UnitaryFDRep.{0, v, w} ℂ G) (v w : X),
      (f : C(G, ℂ)) = X.rep.matrixCoeff X.continuous_rep v w := by
  have hf : (f : C(G, ℂ)) ∈ representativeSubmodule ℂ G :=
    (mem_representativeStarSubalgebra_iff).mp f.2
  rw [representativeSubmodule_eq_span] at hf
  refine Submodule.span_induction (p := fun (g : C(G, ℂ)) _ ↦
      ∃ (X : UnitaryFDRep.{0, v, w} ℂ G) (v w : X), g = X.rep.matrixCoeff X.continuous_rep v w)
    ?_ ?_ ?_ ?_ hf
  · intro g hg
    rw [Set.mem_ofPred_eq, TauCeti.isRepresentative_iff_exists_isUnitary] at hg
    rcases hg with ⟨n, π, hπ, hunit, v, w, hEq⟩
    exact ⟨UnitaryFDRep.ofEuclideanSpace.{v} π hπ hunit,
      UnitaryFDRep.ofEuclideanSpaceEquiv.{v} n v,
      UnitaryFDRep.ofEuclideanSpaceEquiv.{v} n w,
      by rw [UnitaryFDRep.matrixCoeff_ofEuclideanSpace π hπ hunit v w, hEq]⟩
  · exact ⟨𝟙_ (UnitaryFDRep.{0, v, w} ℂ G), 0, 0, by ext g; simp⟩
  · rintro g₁ g₂ _ _ ⟨X₁, v₁, w₁, rfl⟩ ⟨X₂, v₂, w₂, rfl⟩
    exact ⟨UnitaryFDRep.directSum X₁ X₂, WithLp.toLp 2 (v₁, v₂), WithLp.toLp 2 (w₁, w₂),
      (UnitaryFDRep.matrixCoeff_directSum X₁ X₂ (WithLp.toLp 2 (v₁, v₂))
        (WithLp.toLp 2 (w₁, w₂))).symm⟩
  · rintro c g _ ⟨X, v, w, rfl⟩
    exact ⟨X, v, c • w, by ext x; simp [ContRepresentation.matrixCoeff_apply]⟩

private noncomputable def evalAutOnRep
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (f : representativeStarSubalgebra ℂ G) : ℂ :=
  let h := exists_unitaryFDRep_matrixCoeff.{v, w} f
  inner ℂ (appCLM η h.choose h.choose_spec.choose) h.choose_spec.choose_spec.choose

private lemma evalAutOnRep_matrixCoeff
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (X : UnitaryFDRep.{0, v, w} ℂ G) (v w : X) :
    evalAutOnRep η (repMatrixCoeff X v w) = inner ℂ (appCLM η X v) w := by
  let h := exists_unitaryFDRep_matrixCoeff.{v, w} (repMatrixCoeff X v w)
  exact inner_app_well_defined η h.choose_spec.choose_spec.choose_spec.symm

private noncomputable def algHomOfAut
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G)) :
    representativeStarSubalgebra ℂ G →ₐ[ℂ] ℂ where
  toFun := evalAutOnRep η
  map_one' := by
    let u : 𝟙_ (UnitaryFDRep.{0, v, w} ℂ G) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    have h1 : (1 : representativeStarSubalgebra ℂ G) =
        repMatrixCoeff (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) u u := by
      ext g; rw [coe_repMatrixCoeff_apply, show (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)).rep g u = u from
        ContRepresentation.trivial_apply g u]; exact inner_unitVec_self.symm
    rw [h1, evalAutOnRep_matrixCoeff, appCLM_tensorUnit η u]; exact inner_unitVec_self
  map_mul' f₁ f₂ := by
    rcases exists_unitaryFDRep_matrixCoeff.{v, w} f₁ with ⟨X₁, v₁, w₁, hf₁⟩
    rcases exists_unitaryFDRep_matrixCoeff.{v, w} f₂ with ⟨X₂, v₂, w₂, hf₂⟩
    have h₁ : f₁ = repMatrixCoeff X₁ v₁ w₁ := Subtype.ext hf₁
    have h₂ : f₂ = repMatrixCoeff X₂ v₂ w₂ := Subtype.ext hf₂
    rw [h₁, h₂, ← repMatrixCoeff_tensorObj, evalAutOnRep_matrixCoeff, evalAutOnRep_matrixCoeff,
      evalAutOnRep_matrixCoeff, appCLM_tensor_tmul, TensorProduct.inner_tmul]
  map_zero' := by
    have h0 : (0 : representativeStarSubalgebra ℂ G) =
        repMatrixCoeff (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) 0 0 := by
      ext g; simp [coe_repMatrixCoeff_apply]
    rw [h0, evalAutOnRep_matrixCoeff, map_zero, inner_zero_left]
  map_add' f₁ f₂ := by
    rcases exists_unitaryFDRep_matrixCoeff.{v, w} f₁ with ⟨X₁, v₁, w₁, hf₁⟩
    rcases exists_unitaryFDRep_matrixCoeff.{v, w} f₂ with ⟨X₂, v₂, w₂, hf₂⟩
    have h₁ : f₁ = repMatrixCoeff X₁ v₁ w₁ := Subtype.ext hf₁
    have h₂ : f₂ = repMatrixCoeff X₂ v₂ w₂ := Subtype.ext hf₂
    let Z := UnitaryFDRep.directSum X₁ X₂
    let vz : Z := WithLp.toLp 2 (v₁, v₂); let wz : Z := WithLp.toLp 2 (w₁, w₂)
    have hsum : f₁ + f₂ = repMatrixCoeff Z vz wz := Subtype.ext <| by
      change (f₁ : C(G, ℂ)) + (f₂ : C(G, ℂ)) = Z.rep.matrixCoeff Z.continuous_rep vz wz
      rw [hf₁, hf₂]; exact (UnitaryFDRep.matrixCoeff_directSum X₁ X₂ vz wz).symm
    rw [hsum, evalAutOnRep_matrixCoeff, h₁, h₂, evalAutOnRep_matrixCoeff, evalAutOnRep_matrixCoeff]
    change inner ℂ (appCLM η (UnitaryFDRep.directSum X₁ X₂) (WithLp.toLp 2 (v₁, v₂)))
        (WithLp.toLp 2 (w₁, w₂)) = _
    rw [directSum_app_apply η X₁ X₂ (WithLp.toLp 2 (v₁, v₂))]
    change inner ℂ (WithLp.toLp 2 (appCLM η X₁ v₁, appCLM η X₂ v₂)) (WithLp.toLp 2 (w₁, w₂)) = _
    rw [WithLp.prod_inner_apply]
  commutes' c := by
    let u : 𝟙_ (UnitaryFDRep.{0, v, w} ℂ G) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    have hc : algebraMap ℂ (representativeStarSubalgebra ℂ G) c =
        repMatrixCoeff (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)) u (c • u) := by
      ext g; rw [coe_repMatrixCoeff_apply, show (𝟙_ (UnitaryFDRep.{0, v, w} ℂ G)).rep g u = u from
        ContRepresentation.trivial_apply g u, inner_smul_right, inner_unitVec_self, mul_one]; rfl
    rw [hc, evalAutOnRep_matrixCoeff, appCLM_tensorUnit η u, inner_smul_right, inner_unitVec_self,
      mul_one]; rfl

private noncomputable def starAlgHomOfAut
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G)) :
    representativeStarSubalgebra ℂ G →⋆ₐ[ℂ] ℂ :=
  { algHomOfAut η with
    map_star' := fun f ↦ by
      rcases exists_unitaryFDRep_matrixCoeff.{v, w} f with ⟨X, v, w, hf⟩
      have hf' : f = repMatrixCoeff X v w := Subtype.ext hf
      let e := stdOrthonormalBasis ℂ X; let Xc := UnitaryFDRep.conjugate X e
      let ec : Fin (Module.finrank ℂ X) → Xc := fun i ↦ e i
      have hstar : star (repMatrixCoeff X v w) =
          ∑ c, ∑ b, (inner ℂ (e c) v * star (inner ℂ (e b) w)) •
            repMatrixCoeff Xc (ec c) (ec b) := by
        ext g
        change ((representativeStarSubalgebra ℂ G).subtype (star (repMatrixCoeff X v w))) g =
          ((representativeStarSubalgebra ℂ G).subtype
            (∑ c, ∑ b, (inner ℂ (e c) v * star (inner ℂ (e b) w)) •
              repMatrixCoeff Xc (ec c) (ec b))) g
        rw [map_star, ContinuousMap.star_apply, map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
        change star ((repMatrixCoeff X v w : C(G, ℂ)) g) = _; rw [coe_repMatrixCoeff_apply]
        conv_lhs => rw [← e.sum_repr' v, ← e.sum_repr' w, map_sum, sum_inner, star_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, map_smul, inner_smul_left, inner_sum,
          Finset.mul_sum, star_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, inner_smul_right, star_mul',
          star_mul', ← RCLike.star_def, star_star]
        change inner ℂ (e c) v * (star (inner ℂ (e b) w) * star (inner ℂ (X.rep g (e c)) (e b))) =
          (inner ℂ (e c) v * star (inner ℂ (e b) w)) * (repMatrixCoeff Xc (ec c) (ec b) : C(G, ℂ)) g
        have hcb : (repMatrixCoeff Xc (ec c) (ec b) : C(G, ℂ)) g =
            star (inner ℂ (X.rep g (e c)) (e b)) :=
          (congrArg (fun F : C(G, ℂ) ↦ F g)
            (UnitaryFDRep.matrixCoeff_conjugate_basis X e c b)).trans
            (by rw [ContinuousMap.star_apply, ContRepresentation.matrixCoeff_apply])
        rw [hcb]; ring
      change algHomOfAut η (star f) = star (algHomOfAut η f); rw [hf', hstar, map_sum]
      change ∑ c, algHomOfAut η (∑ b, (inner ℂ (e c) v * star (inner ℂ (e b) w)) •
          repMatrixCoeff Xc (ec c) (ec b)) = star (evalAutOnRep η (repMatrixCoeff X v w))
      rw [evalAutOnRep_matrixCoeff]
      conv_rhs => rw [← e.sum_repr' v, ← e.sum_repr' w, map_sum, sum_inner, star_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_sum, map_smul, inner_smul_left, inner_sum, Finset.mul_sum, star_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_eq_mul, inner_smul_right, star_mul', star_mul', ← RCLike.star_def,
        star_star]
      change (inner ℂ (e c) v * star (inner ℂ (e b) w)) *
          evalAutOnRep η (repMatrixCoeff Xc (ec c) (ec b)) = _
      rw [evalAutOnRep_matrixCoeff, show inner ℂ (appCLM η Xc (ec c)) (ec b) =
        star (inner ℂ (appCLM η X (e c)) (e b)) from inner_app_conjugate_basis η X e c b]; ring }

variable (G)

/-- Canonical group homomorphism `toTannakaSpectrum G` from
`MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor ℂ G)` to `TannakaSpectrum G` on any
compact topological group `G`, satisfying
`toTannakaSpectrum G η (c^X_{v, w}) = ⟪(η.app X).hom v, w⟫_ℂ`. -/
noncomputable def toTannakaSpectrum :
    MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G) →* TannakaSpectrum G
    where
  toFun η := ⟨starAlgHomOfAut η⟩
  map_one' := by
    ext f; rcases exists_unitaryFDRep_matrixCoeff.{v, w} f with ⟨X, v, w, hf⟩
    have hf' : f = repMatrixCoeff X v w := Subtype.ext hf; rw [hf']
    change evalAutOnRep 1 (repMatrixCoeff X v w) = (1 : TannakaSpectrum G) (repMatrixCoeff X v w)
    rw [evalAutOnRep_matrixCoeff, TannakaSpectrum.one_apply, coe_repMatrixCoeff_apply, appCLM_one]
    simp
  map_mul' η₁ η₂ := by
    ext f; rcases exists_unitaryFDRep_matrixCoeff.{v, w} f with ⟨X, v, w, hf⟩
    have hf' : f = repMatrixCoeff X v w := Subtype.ext hf; rw [hf']
    let e := stdOrthonormalBasis ℂ X
    change evalAutOnRep (η₁ * η₂) (repMatrixCoeff X v w) =
      (⟨starAlgHomOfAut η₁⟩ * ⟨starAlgHomOfAut η₂⟩ : TannakaSpectrum G) (repMatrixCoeff X v w)
    have hcomul : representativeComul ℂ G (repMatrixCoeff X v w) =
        ∑ i, repMatrixCoeff X (e i) w ⊗ₜ[ℂ] repMatrixCoeff X v (e i) :=
      representativeComul_matrixCoeff X.rep X.continuous_rep e v w
    rw [evalAutOnRep_matrixCoeff, TannakaSpectrum.mul_apply, hcomul, map_sum, map_sum, appCLM_mul]
    conv_lhs => rw [← e.sum_repr' (appCLM η₂ X v), map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_conj_symm, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    change inner ℂ (appCLM η₂ X v) (e i) * inner ℂ (appCLM η₁ X (e i)) w =
      evalAutOnRep η₁ (repMatrixCoeff X (e i) w) * evalAutOnRep η₂ (repMatrixCoeff X v (e i))
    rw [evalAutOnRep_matrixCoeff, evalAutOnRep_matrixCoeff, mul_comm]

variable {G} in
/-- Defining matrix-coefficient formula for `toTannakaSpectrum`:
`toTannakaSpectrum G η (c^X_{v, w}) = ⟪(η.app X).hom v, w⟫_ℂ`. -/
@[simp, grind =] theorem toTannakaSpectrum_matrixCoeff
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G))
    (X : UnitaryFDRep.{0, v, w} ℂ G) (v w : X) :
    toTannakaSpectrum.{v, w} G η
      ⟨X.rep.matrixCoeff X.continuous_rep v w,
        (mem_representativeStarSubalgebra_iff).mpr
          (matrixCoeff_mem_representativeSubmodule X.rep X.continuous_rep v w)⟩ =
      inner ℂ ((η.app X).hom v) w := evalAutOnRep_matrixCoeff η X v w

/-- `toTannakaSpectrum G` is continuous from the pointwise operator-norm topology on
`MonoidalUnitaryAut` to the pointwise topology on `TannakaSpectrum G`. -/
@[fun_prop]
theorem continuous_toTannakaSpectrum : Continuous (toTannakaSpectrum.{v, w} G) := by
  refine TannakaSpectrum.continuous_iff.mpr fun f ↦ ?_
  rcases exists_unitaryFDRep_matrixCoeff.{v, w} f with ⟨X, v, w, hf⟩
  have hf' : f = repMatrixCoeff X v w := Subtype.ext hf
  have heq : (fun η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G) ↦
      toTannakaSpectrum.{v, w} G η f) = fun η ↦ inner ℂ (appCLM η X v) w := by
    funext η; rw [hf']; exact evalAutOnRep_matrixCoeff η X v w
  rw [heq]
  exact ((ContinuousLinearMap.apply ℂ X v).continuous.comp
    ((homEquivCLM X.toFDHilbCat X.toFDHilbCat).continuous.comp
      (MonoidalUnitaryAut.continuous_app X))).inner continuous_const

/-- **Canonical topological group isomorphism**
`MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor ℂ G) ≃ₜ* TannakaSpectrum G` for every
compact topological group `G`. -/
noncomputable def monoidalUnitaryAutEquivTannakaSpectrum :
    MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G) ≃ₜ*
      TannakaSpectrum G where
  toFun := toTannakaSpectrum.{v, w} G
  invFun := ofTannakaSpectrum.{v, w} G
  left_inv η := by
    apply MonoidalUnitaryAut.ext_app; intro X; apply FDHilbCat.hom_ext
    ext (v : X); apply ext_inner_right ℂ; intro (w : X)
    exact (inner_ofTannakaSpectrum_app (toTannakaSpectrum.{v, w} G η) X v w).trans
      (toTannakaSpectrum_matrixCoeff η X v w)
  right_inv ω := by
    ext f; rcases exists_unitaryFDRep_matrixCoeff.{v, w} f with ⟨X, v, w, hf⟩
    have hf' : f = repMatrixCoeff X v w := Subtype.ext hf; rw [hf']
    exact (toTannakaSpectrum_matrixCoeff (ofTannakaSpectrum.{v, w} G ω) X v w).trans
      (inner_ofTannakaSpectrum_app ω X v w)
  map_mul' := (toTannakaSpectrum.{v, w} G).map_mul
  continuous_toFun := continuous_toTannakaSpectrum.{v, w} G
  continuous_invFun := continuous_ofTannakaSpectrum.{v, w} G

variable {G} in
/-- Forward evaluation of `monoidalUnitaryAutEquivTannakaSpectrum G` is `toTannakaSpectrum G`. -/
@[simp, grind =] theorem monoidalUnitaryAutEquivTannakaSpectrum_apply
    (η : MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G)) :
    monoidalUnitaryAutEquivTannakaSpectrum.{v, w} G η = toTannakaSpectrum.{v, w} G η := by rfl

variable {G} in
/-- Inverse evaluation of `monoidalUnitaryAutEquivTannakaSpectrum G` is `ofTannakaSpectrum G`. -/
@[simp, grind =] theorem monoidalUnitaryAutEquivTannakaSpectrum_symm_apply
    (ω : TannakaSpectrum G) :
    (monoidalUnitaryAutEquivTannakaSpectrum.{v, w} G).symm ω = ofTannakaSpectrum.{v, w} G ω := by
  rfl

variable {G} in
/-- Compatibility of `monoidalUnitaryAutEquivTannakaSpectrum` with point evaluation:
`Φ (tannakaEvalAut ℂ G g) = tannakaEval G g`. -/
@[grind =] theorem monoidalUnitaryAutEquivTannakaSpectrum_tannakaEvalAut (g : G) :
    monoidalUnitaryAutEquivTannakaSpectrum.{v, w} G (tannakaEvalAut.{0, v, w} ℂ G g) =
      tannakaEval G g := by
  ext f; rcases exists_unitaryFDRep_matrixCoeff.{v, w} f with ⟨X, v, w, hf⟩
  have hf' : f = repMatrixCoeff X v w := Subtype.ext hf
  rw [hf', TannakaSpectrum.toStarAlgHom_apply, TannakaSpectrum.toStarAlgHom_apply,
    monoidalUnitaryAutEquivTannakaSpectrum_apply]
  change evalAutOnRep (tannakaEvalAut.{0, v, w} ℂ G g) (repMatrixCoeff X v w) =
    tannakaEval G g (repMatrixCoeff X v w)
  rw [evalAutOnRep_matrixCoeff, tannakaEval_apply_apply, coe_repMatrixCoeff_apply]; rfl

/-- **Categorical Compact Tannaka--Krein Reconstruction Theorem**: for every compact Hausdorff
topological group `G`, the canonical evaluation map `tannakaEvalAut ℂ G` is a topological group
isomorphism `G ≃ₜ* MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor ℂ G)`. -/
noncomputable def tannakaEvalAutEquiv [T2Space G] :
    G ≃ₜ* MonoidalUnitaryAut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, v, w} ℂ G) :=
  (tannakaEquiv G).trans (monoidalUnitaryAutEquivTannakaSpectrum.{v, w} G).symm

variable {G} in
/-- `tannakaEvalAutEquiv G` agrees pointwise with `tannakaEvalAut ℂ G`. -/
@[simp, grind =] theorem tannakaEvalAutEquiv_apply [T2Space G] (g : G) :
    tannakaEvalAutEquiv.{v, w} G g = tannakaEvalAut.{0, v, w} ℂ G g := by
  apply (monoidalUnitaryAutEquivTannakaSpectrum.{v, w} G).injective
  rw [monoidalUnitaryAutEquivTannakaSpectrum_tannakaEvalAut]
  change monoidalUnitaryAutEquivTannakaSpectrum.{v, w} G
      ((monoidalUnitaryAutEquivTannakaSpectrum.{v, w} G).symm (tannakaEquiv G g)) = tannakaEval G g
  rw [(monoidalUnitaryAutEquivTannakaSpectrum.{v, w} G).apply_symm_apply, tannakaEquiv_apply]

variable {G} in
/-- Component evaluation of `tannakaEvalAutEquiv G g` on a vector `v : X`. -/
@[grind =] theorem tannakaEvalAutEquiv_app_apply [T2Space G] (g : G)
    (X : UnitaryFDRep.{0, v, w} ℂ G) (v : X) :
    ((tannakaEvalAutEquiv.{v, w} G g).app X).hom v = X.rep g v := by
  rw [tannakaEvalAutEquiv_apply, tannakaEvalAut_app_apply]

end SpectrumEquivalence

/-! ### Concrete Witnesses and Sharpness of Unitarity on `S¹ = ℝ / ℤ` -/

section CircleWitnesses

open AddCircle

/-- Nontriviality witness on `S¹ = ℝ / ℤ`: `MonoidalUnitaryAut` of the complex forgetful fiber
functor on `Multiplicative (AddCircle (1 : ℝ))` is nontrivial. -/
theorem nontrivial_monoidalUnitaryAut_circle :
    Nontrivial (MonoidalUnitaryAut
      (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, 0, 0} ℂ
        (Multiplicative (AddCircle (1 : ℝ))))) := by
  have : Nontrivial (TannakaSpectrum (Multiplicative (AddCircle (1 : ℝ)))) :=
    nontrivial_tannakaSpectrum_circle
  exact (monoidalUnitaryAutEquivTannakaSpectrum.{0, 0}
    (Multiplicative (AddCircle (1 : ℝ)))).symm.injective.nontrivial

private noncomputable def circleRadiusHalfAlgHom :
    representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))) →ₐ[ℂ] ℂ :=
  let φL := circleFourierBasis.constr ℂ fun n : ℤ ↦ (2 : ℂ) ^ (-n)
  have h_apply : ∀ n : ℤ, φL (circleFourierRep n) = (2 : ℂ) ^ (-n) := fun n ↦ by
    rw [← circleFourierBasis_apply]; exact circleFourierBasis.constr_basis ℂ _ n
  AlgHom.ofLinearMap φL (by rw [← circleFourierRep_zero, h_apply, neg_zero, zpow_zero])
    fun f h ↦ DFunLike.congr_fun (DFunLike.congr_fun
      (circleFourierBasis.ext fun m ↦ circleFourierBasis.ext fun n ↦ by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
          LinearMap.mul_apply', circleFourierBasis_apply, ← circleFourierRep_add, h_apply,
          neg_add, zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0)] :
        LinearMap.compr₂ (LinearMap.mul ℂ _) φL =
          LinearMap.compl₂ (LinearMap.mul ℂ ℂ ∘ₗ φL) φL) f) h

private lemma circleRadiusHalfAlgHom_circleFourierRep (n : ℤ) :
    circleRadiusHalfAlgHom (circleFourierRep n) = (2 : ℂ) ^ (-n) := by
  change (circleFourierBasis.constr ℂ fun k : ℤ ↦ (2 : ℂ) ^ (-k)) (circleFourierRep n) = _
  rw [← circleFourierBasis_apply]; exact circleFourierBasis.constr_basis ℂ _ n

private lemma representativeComul_circleFourierRep (n : ℤ) :
    representativeComul ℂ (Multiplicative (AddCircle (1 : ℝ))) (circleFourierRep n) =
      circleFourierRep n ⊗ₜ[ℂ] circleFourierRep n :=
  representativeComul_eq_of_tensorEval_eq fun x y ↦ by
    rw [representativeTensorEval_tmul, coe_circleFourierRep_apply, coe_circleFourierRep_apply,
      coe_circleFourierRep_apply, toAdd_mul]
    simp [fourier_apply, smul_add, AddCircle.toCircle_add]

private lemma convMul_circleRadius_eq_counit
    {φ₁ φ₂ : representativeStarSubalgebra ℂ (Multiplicative (AddCircle (1 : ℝ))) →ₐ[ℂ] ℂ}
    (h : ∀ n : ℤ, φ₁ (circleFourierRep n) * φ₂ (circleFourierRep n) = 1) :
    convMulAlgHom φ₁ φ₂ =
      (representativeCounit ℂ (Multiplicative (AddCircle (1 : ℝ)))).toAlgHom := by
  apply AlgHom.toLinearMap_injective; refine circleFourierBasis.ext fun n ↦ ?_
  simp only [AlgHom.toLinearMap_apply, circleFourierBasis_apply, convMulAlgHom, AlgHom.comp_apply,
    representativeComul_circleFourierRep, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, h n, StarAlgHom.coe_toAlgHom,
    representativeCounit_apply, coe_circleFourierRep_apply, toAdd_one, fourier_eval_zero]

/-- Explicit non-unitary monoidal natural automorphism in
`Aut (UnitaryFDRep.forgetLaxMonoidalFunctor ℂ (Multiplicative (AddCircle 1)))` induced by
`circleRadiusTwoAlgHom` (acting on `circleFourierObj n` as multiplication by `2 ^ (-n)`). -/
noncomputable def circleRadiusTwoMonoidalAut :
    Aut (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, 0, 0} ℂ (Multiplicative (AddCircle (1 : ℝ)))) :=
  have h12 := convMul_circleRadius_eq_counit (φ₁ := circleRadiusTwoAlgHom)
    (φ₂ := circleRadiusHalfAlgHom) fun n ↦ by
      rw [circleRadiusTwoAlgHom_circleFourierRep, circleRadiusHalfAlgHom_circleFourierRep,
        ← zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0), add_neg_cancel, zpow_zero]
  have h21 := convMul_circleRadius_eq_counit (φ₁ := circleRadiusHalfAlgHom)
    (φ₂ := circleRadiusTwoAlgHom) fun n ↦ by
      rw [circleRadiusHalfAlgHom_circleFourierRep, circleRadiusTwoAlgHom_circleFourierRep,
        ← zpow_add₀ (two_ne_zero : (2 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
  { asIso :=
      { hom := laxMonoidalHomOfAlgHom.{0, 0} circleRadiusTwoAlgHom
        inv := laxMonoidalHomOfAlgHom.{0, 0} circleRadiusHalfAlgHom
        hom_inv_id := LaxMonoidalFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦
          FDHilbCat.hom_ext <| by
            change (clmOfAlgHom circleRadiusHalfAlgHom X).comp
                (clmOfAlgHom circleRadiusTwoAlgHom X) = ContinuousLinearMap.id ℂ X
            rw [← clmOfAlgHom_convMul, h21, clmOfAlgHom_counit]
        inv_hom_id := LaxMonoidalFunctor.hom_ext <| NatTrans.ext <| funext fun X ↦
          FDHilbCat.hom_ext <| by
            change (clmOfAlgHom circleRadiusTwoAlgHom X).comp
                (clmOfAlgHom circleRadiusHalfAlgHom X) = ContinuousLinearMap.id ℂ X
            rw [← clmOfAlgHom_convMul, h12, clmOfAlgHom_counit] } }

/-- **Sharpness of unitarity**: `circleRadiusTwoMonoidalAut` does not belong to
`unitaryMonoidalAutSubgroup`, demonstrating that unitarity cannot be omitted in the Tannaka--Krein
isomorphism `Aut^⊗_u(ω) ≃ₜ* Spec_⋆(𝓡_ℂ(G))`. -/
theorem not_mem_unitaryMonoidalAutSubgroup_circleRadiusTwo :
    circleRadiusTwoMonoidalAut ∉
      unitaryMonoidalAutSubgroup
        (UnitaryFDRep.forgetLaxMonoidalFunctor.{0, 0, 0} ℂ (Multiplicative (AddCircle (1 : ℝ)))) :=
  by
  intro hmem
  let X := UnitaryFDRep.circleFourierObj (-1); let v : X := (1 : ℂ)
  have hunit := (mem_unitaryMonoidalAutSubgroup_iff _).mp hmem X
  let T : ℂ →L[ℂ] ℂ := clmOfAlgHom circleRadiusTwoAlgHom X
  have hcoeff : repMatrixCoeff X v v = circleFourierRep 1 := by
    ext g; rw [coe_repMatrixCoeff_apply, coe_circleFourierRep_apply]
    change inner ℂ ((UnitaryFDRep.circleFourierObj (-1)).rep g (1 : ℂ)) (1 : ℂ) =
      fourier (1 : ℤ) (Multiplicative.toAdd g)
    rw [UnitaryFDRep.circleFourierObj_rep_apply, mul_one]
    change inner ℂ (fourier (-1 : ℤ) (Multiplicative.toAdd g)) (1 : ℂ) =
      fourier (1 : ℤ) (Multiplicative.toAdd g)
    rw [RCLike.inner_apply, one_mul, ← fourier_neg]; simp
  have hT1 : T (1 : ℂ) = (2 : ℂ) := by
    have hinner : inner ℂ (T (1 : ℂ)) (1 : ℂ) = (2 : ℂ) := by
      change inner ℂ (clmOfAlgHom circleRadiusTwoAlgHom X v) v = (2 : ℂ)
      rw [inner_clmOfAlgHom, hcoeff, circleRadiusTwoAlgHom_circleFourierRep, zpow_one]
    have hstar : star (T (1 : ℂ)) = (2 : ℂ) := by
      simpa [RCLike.inner_apply, RCLike.star_def] using hinner
    simpa using congrArg star hstar
  have hnorm : ‖T (1 : ℂ)‖ = ‖(1 : ℂ)‖ := by
    let eqv := FDHilbCat.linearIsometryEquivOfUnitary hunit
    have h2 : ‖eqv v‖ = ‖v‖ := eqv.norm_map v
    rwa [FDHilbCat.linearIsometryEquivOfUnitary_apply hunit v] at h2
  rw [hT1] at hnorm; simp only [Complex.norm_ofNat, norm_one] at hnorm; norm_num at hnorm

end CircleWitnesses

end PaperLib.RepresentationTheory.Compact
