/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality

import PaperLib.GroupTheory.Profinite.QuotientSurjectivity

/-!
# Relative Fundamental-Group Kernel of a Scheme Morphism

This module develops the relative fundamental-group kernel of a morphism of schemes `f : X ⟶ S`
at a geometric point `η : Spec (.of Ω) ⟶ X` valued in a separably closed field `Ω`.

Specifically, `relativePiOneKer f η` is defined as the kernel of the induced continuous group
homomorphism `mapAutFiber f : Aut (fiber η) →ₜ* Aut (fiber (η ≫ f))` between the profinite
automorphism groups of the geometric fiber functors on finite étale covers. This closed normal
subgroup coincides with the image of (and, under Grothendieck homotopy exactness hypotheses, the
étale fundamental group of) the geometric fiber `X_{η ≫ f}` at `η`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.FiniteEtale.relativePiOneKer`: the relative fundamental-group
  kernel `ker (mapAutFiber f : Aut (fiber η) →ₜ* Aut (fiber (η ≫ f)))`.
* `PaperLib.AlgebraicGeometry.FiniteEtale.relativePiOneKer.map`: covariant functoriality of
  `relativePiOneKer` along `S`-morphisms `g : X ⟶ Y` preserving basepoints.
* `PaperLib.AlgebraicGeometry.FiniteEtale.relativePiOneKer.quotientEquiv`: topological group
  isomorphism `Aut (fiber η) ⧸ relativePiOneKer f η ≃ₜ* Aut (fiber (η ≫ f))` when
  `mapAutFiber f` is surjective.

## Main results

* `PaperLib.AlgebraicGeometry.FiniteEtale.relativePiOneKer_def`,
  `PaperLib.AlgebraicGeometry.FiniteEtale.mem_relativePiOneKer_iff`,
  `PaperLib.AlgebraicGeometry.FiniteEtale.mapAutFiber_eq_one_iff_mem_relativePiOneKer`:
  definitional unfolding and membership characterizations for `relativePiOneKer`.
* `PaperLib.AlgebraicGeometry.FiniteEtale.isClosed_relativePiOneKer`,
  `PaperLib.AlgebraicGeometry.FiniteEtale.instNormalRelativePiOneKer`: closedness and normality
  of `relativePiOneKer f η` in `Aut (fiber η)`.
* `PaperLib.AlgebraicGeometry.FiniteEtale.relativePiOneKer.map_coe_apply`,
  `PaperLib.AlgebraicGeometry.FiniteEtale.relativePiOneKer.map_id`,
  `PaperLib.AlgebraicGeometry.FiniteEtale.relativePiOneKer.map_comp`: evaluation, identity, and
  composition laws for `relativePiOneKer.map`.
* `PaperLib.AlgebraicGeometry.FiniteEtale.relativePiOneKer.quotientEquiv_mk`: evaluation of
  `relativePiOneKer.quotientEquiv` on cosets.
* `PaperLib.AlgebraicGeometry.FiniteEtale.surjective_mapAutFiber_iff_forall_openNormalSubgroup`:
  profinite finite-quotient surjectivity criterion for `mapAutFiber f h`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Lecture Notes in
  Mathematics 224, Springer-Verlag, Berlin, 1971, Exposés V and X, Section 1,
  doi:10.1007/bfb0058656.
* T. Szamuely, *Galois Groups and Fundamental Groups*, Cambridge Studies in Advanced
  Mathematics 117, Cambridge University Press, Cambridge, 2009, Chapter 5, Section 5.6,
  doi:10.1017/cbo9780511627064.

## Tags

étale fundamental group, finite étale morphism, relative kernel, profinite group, SGA 1
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.FiniteEtaleScheme

namespace PaperLib.AlgebraicGeometry.FiniteEtale

universe u

section RelativePiOneKer

variable {S X Y Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Relative fundamental-group kernel of `f : X ⟶ S` at a geometric point `η : Spec (.of Ω) ⟶ X`:
the kernel `(mapAutFiber f (y := η ≫ f) rfl).toMonoidHom.ker` inside `Aut (fiber η)`. Under
Grothendieck homotopy exactness hypotheses (and in general as its image in `Aut (fiber η)`),
this subgroup recovers the étale fundamental group of the geometric fiber over `η ≫ f`. -/
noncomputable def relativePiOneKer (f : X ⟶ S) (η : Spec (.of Ω) ⟶ X) :
    Subgroup (Aut (fiber η)) :=
  (mapAutFiber f (y := η ≫ f) rfl).toMonoidHom.ker

/-- Definitional unfolding of `relativePiOneKer f η` as the kernel of `mapAutFiber f`. -/
theorem relativePiOneKer_def (f : X ⟶ S) (η : Spec (.of Ω) ⟶ X) :
    relativePiOneKer f η = (mapAutFiber f (y := η ≫ f) rfl).toMonoidHom.ker := by
  rfl

/-- Membership criterion in `relativePiOneKer f η`. -/
@[simp, grind =]
theorem mem_relativePiOneKer_iff (f : X ⟶ S) (η : Spec (.of Ω) ⟶ X) (σ : Aut (fiber η)) :
    σ ∈ relativePiOneKer f η ↔ mapAutFiber f (y := η ≫ f) rfl σ = 1 := by
  rfl

/-- Characterization of `relativePiOneKer f η` via `mapAutFiber f h` for any `h : η ≫ f = y`. -/
theorem mapAutFiber_eq_one_iff_mem_relativePiOneKer (f : X ⟶ S) {η : Spec (.of Ω) ⟶ X}
    {y : Spec (.of Ω) ⟶ S} (h : η ≫ f = y) (σ : Aut (fiber η)) :
    mapAutFiber f h σ = 1 ↔ σ ∈ relativePiOneKer f η := by
  subst h
  rfl

/-- `relativePiOneKer f η` is a closed subgroup of `Aut (fiber η)`. -/
theorem isClosed_relativePiOneKer (f : X ⟶ S) (η : Spec (.of Ω) ⟶ X) :
    IsClosed (relativePiOneKer f η : Set (Aut (fiber η))) :=
  isClosed_singleton.preimage (mapAutFiber f (y := η ≫ f) rfl).continuous

/-- `relativePiOneKer f η` is a normal subgroup of `Aut (fiber η)`. -/
instance instNormalRelativePiOneKer (f : X ⟶ S) (η : Spec (.of Ω) ⟶ X) :
    (relativePiOneKer f η).Normal :=
  MonoidHom.normal_ker _

namespace relativePiOneKer

/-- Covariant functoriality of `relativePiOneKer` along `g : X ⟶ Y` (`hg : g ≫ fY = fX`) and
basepoint compatibility `hη : η ≫ g = η'`. -/
noncomputable def map (fX : X ⟶ S) (fY : Y ⟶ S) (g : X ⟶ Y) (hg : g ≫ fY = fX)
    {η : Spec (.of Ω) ⟶ X} {η' : Spec (.of Ω) ⟶ Y} (hη : η ≫ g = η') :
    relativePiOneKer fX η →ₜ* relativePiOneKer fY η' where
  toMonoidHom :=
    ((mapAutFiber g hη).toMonoidHom.comp (relativePiOneKer fX η).subtype).codRestrict
      (relativePiOneKer fY η') fun ⟨σ, hσ⟩ ↦ by
        rw [mem_relativePiOneKer_iff]
        have hcomp : mapAutFiber (g ≫ fY) (by rw [← Category.assoc, hη]) σ =
            mapAutFiber fY (y := η' ≫ fY) rfl (mapAutFiber g hη σ) :=
          DFunLike.congr_fun (mapAutFiber_comp g fY hη rfl (by rw [← Category.assoc, hη])) σ
        change mapAutFiber fY (y := η' ≫ fY) rfl (mapAutFiber g hη σ) = 1
        rw [← hcomp]
        exact (mapAutFiber_eq_one_iff_mem_relativePiOneKer (g ≫ fY)
          (by rw [← Category.assoc, hη]) σ).mpr (hg.symm ▸ hσ)
  continuous_toFun :=
    ((mapAutFiber g hη).continuous.comp continuous_subtype_val).subtype_mk _

/-- Underlying automorphism in `Aut (fiber η')` of `relativePiOneKer.map fX fY g hg hη σ`. -/
@[simp, grind =]
theorem map_coe_apply (fX : X ⟶ S) (fY : Y ⟶ S) (g : X ⟶ Y) (hg : g ≫ fY = fX)
    {η : Spec (.of Ω) ⟶ X} {η' : Spec (.of Ω) ⟶ Y} (hη : η ≫ g = η')
    (σ : relativePiOneKer fX η) :
    ((map fX fY g hg hη σ : relativePiOneKer fY η') : Aut (fiber η')) =
      mapAutFiber g hη (σ : Aut (fiber η)) := by
  rfl

/-- Identity functoriality for `relativePiOneKer.map`. -/
@[simp]
theorem map_id (f : X ⟶ S) {η : Spec (.of Ω) ⟶ X} (hη : η ≫ 𝟙 X = η) :
    map f f (𝟙 X) (Category.id_comp f) hη = ContinuousMonoidHom.id (relativePiOneKer f η) :=
  ContinuousMonoidHom.ext fun σ ↦ Subtype.ext <| by simp [mapAutFiber_id]

/-- Composition functoriality for `relativePiOneKer.map`. -/
theorem map_comp (fX : X ⟶ S) (fY : Y ⟶ S) (fZ : Z ⟶ S) (g : X ⟶ Y) (h : Y ⟶ Z)
    (hg : g ≫ fY = fX) (hh : h ≫ fZ = fY)
    {ηX : Spec (.of Ω) ⟶ X} {ηY : Spec (.of Ω) ⟶ Y} {ηZ : Spec (.of Ω) ⟶ Z}
    (hηY : ηX ≫ g = ηY) (hηZ : ηY ≫ h = ηZ) (hηXZ : ηX ≫ g ≫ h = ηZ) :
    map fX fZ (g ≫ h) (by rw [Category.assoc, hh, hg]) hηXZ =
      (map fY fZ h hh hηZ).comp (map fX fY g hg hηY) :=
  ContinuousMonoidHom.ext fun σ ↦ Subtype.ext <| by
    simpa [map_coe_apply] using DFunLike.congr_fun (mapAutFiber_comp g h hηY hηZ hηXZ) σ.1

/-- Topological group isomorphism `Aut (fiber η) ⧸ relativePiOneKer f η ≃ₜ* Aut (fiber (η ≫ f))`
induced when `mapAutFiber f` is surjective. -/
noncomputable def quotientEquiv (f : X ⟶ S) (η : Spec (.of Ω) ⟶ X)
    (hsurj : Function.Surjective (mapAutFiber f (y := η ≫ f) rfl)) :
    Aut (fiber η) ⧸ relativePiOneKer f η ≃ₜ* Aut (fiber (η ≫ f)) :=
  PaperLib.ContinuousMonoidHom.quotientKerContinuousMulEquiv (mapAutFiber f rfl) hsurj

/-- Evaluation of `relativePiOneKer.quotientEquiv` on a coset `σ` in
`Aut (fiber η) ⧸ relativePiOneKer f η`. -/
@[simp, grind =]
theorem quotientEquiv_mk (f : X ⟶ S) (η : Spec (.of Ω) ⟶ X)
    (hsurj : Function.Surjective (mapAutFiber f (y := η ≫ f) rfl)) (σ : Aut (fiber η)) :
    quotientEquiv f η hsurj (σ : Aut (fiber η) ⧸ relativePiOneKer f η) =
      mapAutFiber f rfl σ := by
  exact PaperLib.ContinuousMonoidHom.quotientKerContinuousMulEquiv_mk
    (mapAutFiber f rfl) hsurj σ

end relativePiOneKer

/-- Profinite finite-quotient surjectivity criterion for `mapAutFiber f h`: `mapAutFiber f h` is
surjective iff `(QuotientGroup.mk' U.toSubgroup).comp (mapAutFiber f h).toMonoidHom` is surjective
for every open normal subgroup `U : OpenNormalSubgroup (Aut (fiber y))`. -/
theorem surjective_mapAutFiber_iff_forall_openNormalSubgroup (f : X ⟶ S)
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of Ω) ⟶ S} (h : x ≫ f = y) :
    Function.Surjective (mapAutFiber f h) ↔
      ∀ U : OpenNormalSubgroup (Aut (fiber y)),
        Function.Surjective
          ((QuotientGroup.mk' U.toSubgroup).comp (mapAutFiber f h).toMonoidHom) :=
  PaperLib.ContinuousMonoidHom.surjective_iff_forall_openNormalSubgroup (mapAutFiber f h)

private theorem relativePiOneKer_id_eq_bot (X : Scheme.{u}) (η : Spec (.of Ω) ⟶ X) :
    relativePiOneKer (𝟙 X) η = ⊥ ∧
      Function.Surjective (mapAutFiber (𝟙 X) (y := η ≫ 𝟙 X) rfl) := by
  have hbij : ∀ (y : Spec (.of Ω) ⟶ X) (hy : η ≫ 𝟙 X = y),
      Function.Bijective (mapAutFiber (𝟙 X) hy) := by
    intro y hy
    obtain rfl : y = η := hy.symm.trans (Category.comp_id η)
    rw [mapAutFiber_id hy]
    exact Function.bijective_id
  obtain ⟨hinj, hsurj⟩ := hbij (η ≫ 𝟙 X) rfl
  refine ⟨?_, hsurj⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  rw [mem_relativePiOneKer_iff] at hσ
  exact hinj (hσ.trans (mapAutFiber (𝟙 X) (y := η ≫ 𝟙 X) rfl).map_one.symm)

end RelativePiOneKer

end PaperLib.AlgebraicGeometry.FiniteEtale
