/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Subgroup.Radical.CellularCover

import PaperLib.GroupTheory.Subgroup.Radical.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Coreflections of Closed Group Classes and Separation Counterexamples

This module establishes a unified coreflectivity criterion for universal group covers on `GrpCat`
in universe `u`, constructs the `CategoryTheory.Coreflective` instances and colocalization bridges
for `GrpCat.cellularClass`, `GrpCat.socularClass`, and `GrpCat.radicalClass`, and provides concrete
finite-group separation counterexamples, all proved unconditionally under standard Lean axioms:

1. **Universal cover coreflections**: categorical hom-equivalence
   `PaperLib.GroupTheory.Subgroup.Radical.universalCoverHomEquiv`, right-adjoint functor
   `PaperLib.GroupTheory.Subgroup.Radical.universalCoverFunctor`, adjunction
   `PaperLib.GroupTheory.Subgroup.Radical.universalCoverAdjunction`, and general coreflectivity
   constructor `PaperLib.GroupTheory.Subgroup.Radical.coreflectiveOfUniversalCover` for any
   object property on `GrpCat` possessing universal covers.
2. **Closed group-class coreflections and colocalization bridges**: hom-bijectivity of subgroup
   inclusions on `GrpCat.socularClass` and `GrpCat.radicalClass`, yielding the
   `CategoryTheory.Coreflective` instances
   `PaperLib.GroupTheory.Subgroup.Radical.instCoreflectiveCellularClass`,
   `PaperLib.GroupTheory.Subgroup.Radical.instCoreflectiveSocularClass`, and
   `PaperLib.GroupTheory.Subgroup.Radical.instCoreflectiveRadicalClass`, colocality and
   colocal-equivalence characterizations, and coherent counit-compatible comparison natural
   transformations along `GrpCat.cellularClass ≤ GrpCat.socularClass ≤ GrpCat.radicalClass`.
3. **Finite-group separation counterexamples**: concrete witnesses on `ZMod 2` and `ZMod 3`
   establishing non-vacuity and non-tautology for the four closed group classes and
   `GrpCat.bijectiveCompProp`.

## Main definitions

* `PaperLib.GroupTheory.Subgroup.Radical.universalCoverHomEquiv`: canonical hom-set equivalence
  `(X.obj ⟶ Y) ≃ (X ⟶ ⟨GrpCat.of (cover Y), hmem Y⟩)` from a universal cover family.
* `PaperLib.GroupTheory.Subgroup.Radical.universalCoverFunctor`: right-adjoint coreflector functor
  `GrpCat.{u} ⥤ P.FullSubcategory` induced by a universal cover family.
* `PaperLib.GroupTheory.Subgroup.Radical.universalCoverAdjunction`: coreflection adjunction
  `P.ι ⊣ universalCoverFunctor P cover hmem aug hbij`.
* `PaperLib.GroupTheory.Subgroup.Radical.coreflectiveOfUniversalCover`: general
  `CategoryTheory.Coreflective P.ι` constructor from universal covers.
* `PaperLib.GroupTheory.Subgroup.Radical.instCoreflectiveCellularClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.instCoreflectiveSocularClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.instCoreflectiveRadicalClass`:
  `CategoryTheory.Coreflective` instances for `GrpCat.cellularClass`, `GrpCat.socularClass`, and
  `GrpCat.radicalClass`.
* `PaperLib.GroupTheory.Subgroup.Radical.cellularToSocularNatTrans`,
  `PaperLib.GroupTheory.Subgroup.Radical.socularToRadicalNatTrans`,
  `PaperLib.GroupTheory.Subgroup.Radical.cellularToRadicalNatTrans`: counit-compatible comparison
  natural transformations between the coreflector endofunctors.

## Main results

* `PaperLib.GroupTheory.Subgroup.Radical.universalCover_comp_bijective`,
  `PaperLib.GroupTheory.Subgroup.Radical.universalCoverHomEquiv_symm_apply`,
  `PaperLib.GroupTheory.Subgroup.Radical.universalCoverHomEquiv_hom_comp_aug`,
  `PaperLib.GroupTheory.Subgroup.Radical.eq_universalCoverHomEquiv`,
  `PaperLib.GroupTheory.Subgroup.Radical.universalCoverFunctor_obj`,
  `PaperLib.GroupTheory.Subgroup.Radical.universalCoverFunctor_map`,
  `PaperLib.GroupTheory.Subgroup.Radical.universalCoverAdjunction_homEquiv`,
  `PaperLib.GroupTheory.Subgroup.Radical.universalCoverAdjunction_counit_app`,
  `PaperLib.GroupTheory.Subgroup.Radical.bijective_postcomp_ofHom_iff_bijectiveCompProp`:
  interface and universal-property API for universal cover coreflections.
* `PaperLib.GroupTheory.Subgroup.Radical.groupSocle_subtype_comp_bijective_of_socularClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.groupRadical_subtype_comp_bijective_of_radicalClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.socularClass_groupSocle`,
  `PaperLib.GroupTheory.Subgroup.Radical.radicalClass_groupRadical`,
  `PaperLib.GroupTheory.Subgroup.Radical.coreflector_cellularClass_obj`,
  `PaperLib.GroupTheory.Subgroup.Radical.coreflectorAdjunction_cellularClass_counit_app`,
  `PaperLib.GroupTheory.Subgroup.Radical.coreflector_socularClass_obj`,
  `PaperLib.GroupTheory.Subgroup.Radical.coreflectorAdjunction_socularClass_counit_app`,
  `PaperLib.GroupTheory.Subgroup.Radical.coreflector_radicalClass_obj`,
  `PaperLib.GroupTheory.Subgroup.Radical.coreflectorAdjunction_radicalClass_counit_app`:
  subgroup-inclusion universal properties and explicit coreflector/counit identifications.
* `PaperLib.GroupTheory.Subgroup.Radical.cellularClass_iff_isColocalObj`,
  `PaperLib.GroupTheory.Subgroup.Radical.socularClass_iff_isColocalObj`,
  `PaperLib.GroupTheory.Subgroup.Radical.radicalClass_iff_isColocalObj`,
  `PaperLib.GroupTheory.Subgroup.Radical.isColocalEquiv_cellularClass_iff_bijectiveCompProp`,
  `PaperLib.GroupTheory.Subgroup.Radical.isColocalEquiv_socularClass_iff`:
  colocality and Chachólski colocal-equivalence characterizations.
* `PaperLib.GroupTheory.Subgroup.Radical.cellularToSocularNatTrans_counit`,
  `PaperLib.GroupTheory.Subgroup.Radical.socularToRadicalNatTrans_counit`,
  `PaperLib.GroupTheory.Subgroup.Radical.cellularToRadicalNatTrans_counit`,
  `PaperLib.GroupTheory.Subgroup.Radical.cellularToSocularNatTrans_comp_socularToRadicalNatTrans`:
  counit compatibility and coherence of the comparison natural transformations.
* `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_cellularClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_socularClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_radicalClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_acyclicClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_not_radicalClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_not_socularClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_not_cellularClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_not_acyclicClass`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_bijectiveCompProp`,
  `PaperLib.GroupTheory.Subgroup.Radical.exists_nontrivial_not_bijectiveCompProp`:
  concrete finite-group non-vacuity and separation counterexamples.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Springer New York, NY, Ch. I,
  Sections 2–5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [S. Mac Lane, *Categories for the Working Mathematician*][maclane-1998] (1998), 2nd ed.,
  Graduate Texts in Mathematics **5**, Springer-Verlag, New York, Ch. IV, Sections 1, 3,
  doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 4,
  ISBN 048680903X.

## Tags

group theory, coreflection, cellular cover, group radical, group socle, colocal equivalence
-/

public section

namespace PaperLib.GroupTheory.Subgroup.Radical

open CategoryTheory

section UniversalCoverCoreflection

/- Coreflections induced by universal covers on `GrpCat.{u}` operate in a single fixed universe
`u`. -/
universe u

/-- Postcomposition with a universal cover augmentation $\alpha_Y : K_Y \to^* Y$ induces a
bijection on morphisms in `CategoryTheory.ObjectProperty.FullSubcategory` into the cover object. -/
lemma universalCover_comp_bijective (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    (X : P.FullSubcategory) (Y : GrpCat.{u}) :
    Function.Bijective
      (fun g : X ⟶ ⟨GrpCat.of (cover Y), hmem Y⟩ ↦ P.ι.map g ≫ GrpCat.ofHom (aug Y)) := by
  have hb := hbij X.obj Y X.property
  refine ⟨fun g₁ g₂ h ↦ P.ι.map_injective (GrpCat.Hom.ext (DFunLike.ext _ _ fun x ↦
    DFunLike.congr_fun (hb.1 (congrArg GrpCat.Hom.hom h)) x)), fun f ↦ ?_⟩
  obtain ⟨g₀, hg₀⟩ := hb.2 f.hom
  exact ⟨ObjectProperty.homMk (GrpCat.ofHom g₀), GrpCat.Hom.ext hg₀⟩

/-- Canonical hom-set equivalence (`Equiv`) between morphisms in `GrpCat` and morphisms in
`CategoryTheory.ObjectProperty.FullSubcategory` into the universal cover object associated to an
object property $\mathcal{P}$. -/
@[expose]
noncomputable def universalCoverHomEquiv (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    (X : P.FullSubcategory) (Y : GrpCat.{u}) :
    (X.obj ⟶ Y) ≃ (X ⟶ ⟨GrpCat.of (cover Y), hmem Y⟩) :=
  (Equiv.ofBijective _ (universalCover_comp_bijective P cover hmem aug hbij X Y)).symm

/-- Inverse action of `PaperLib.GroupTheory.Subgroup.Radical.universalCoverHomEquiv`, given by
postcomposing the image under `CategoryTheory.ObjectProperty.ι` with `GrpCat.ofHom` of the
augmentation. -/
@[simp, grind =]
lemma universalCoverHomEquiv_symm_apply (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    {X : P.FullSubcategory} {Y : GrpCat.{u}}
    (g : X ⟶ ⟨GrpCat.of (cover Y), hmem Y⟩) :
    (universalCoverHomEquiv P cover hmem aug hbij X Y).symm g =
      P.ι.map g ≫ GrpCat.ofHom (aug Y) :=
  rfl

/-- Postcomposing the underlying `GrpCat` morphism of
`PaperLib.GroupTheory.Subgroup.Radical.universalCoverHomEquiv` applied to `f` with the augmentation
$\alpha_Y$ recovers `f`. -/
@[simp, grind =]
lemma universalCoverHomEquiv_hom_comp_aug (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    {X : P.FullSubcategory} {Y : GrpCat.{u}} (f : X.obj ⟶ Y) :
    (universalCoverHomEquiv P cover hmem aug hbij X Y f).hom ≫ GrpCat.ofHom (aug Y) = f :=
  (universalCoverHomEquiv P cover hmem aug hbij X Y).symm_apply_apply f

/-- Uniqueness characterization of
`PaperLib.GroupTheory.Subgroup.Radical.universalCoverHomEquiv`: a morphism into the universal
cover equals the lift of `f` if and only if postcomposition with the augmentation yields `f`. -/
lemma eq_universalCoverHomEquiv (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    {X : P.FullSubcategory} {Y : GrpCat.{u}}
    {f : X.obj ⟶ Y} {g : X ⟶ ⟨GrpCat.of (cover Y), hmem Y⟩}
    (hg : P.ι.map g ≫ GrpCat.ofHom (aug Y) = f) :
    g = universalCoverHomEquiv P cover hmem aug hbij X Y f :=
  (universalCoverHomEquiv P cover hmem aug hbij X Y).symm.injective <| by
    rw [universalCoverHomEquiv_symm_apply, Equiv.symm_apply_apply, hg]

/-- Right-adjoint coreflector functor from `GrpCat` in universe `u` into
`CategoryTheory.ObjectProperty.FullSubcategory` induced by a universal cover family for an object
property $\mathcal{P}$. -/
@[expose]
noncomputable def universalCoverFunctor (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g)) :
    GrpCat.{u} ⥤ P.FullSubcategory where
  obj Y := ⟨GrpCat.of (cover Y), hmem Y⟩
  map {Y₁ Y₂} f :=
    universalCoverHomEquiv P cover hmem aug hbij ⟨GrpCat.of (cover Y₁), hmem Y₁⟩ Y₂
      (GrpCat.ofHom (aug Y₁) ≫ f)
  map_id Y := (eq_universalCoverHomEquiv P cover hmem aug hbij (by simp)).symm
  map_comp {Y₁ Y₂ Y₃} f₁ f₂ := by
    let e := universalCoverHomEquiv P cover hmem aug hbij
    let m₁ := e ⟨GrpCat.of (cover Y₁), hmem Y₁⟩ Y₂ (GrpCat.ofHom (aug Y₁) ≫ f₁)
    let m₂ := e ⟨GrpCat.of (cover Y₂), hmem Y₂⟩ Y₃ (GrpCat.ofHom (aug Y₂) ≫ f₂)
    have hm₁ : m₁.hom ≫ GrpCat.ofHom (aug Y₂) = GrpCat.ofHom (aug Y₁) ≫ f₁ :=
      universalCoverHomEquiv_hom_comp_aug P cover hmem aug hbij _
    have hm₂ : m₂.hom ≫ GrpCat.ofHom (aug Y₃) = GrpCat.ofHom (aug Y₂) ≫ f₂ :=
      universalCoverHomEquiv_hom_comp_aug P cover hmem aug hbij _
    apply (e ⟨GrpCat.of (cover Y₁), hmem Y₁⟩ Y₃).symm.injective
    calc
      (e _ Y₃).symm (e _ Y₃ (GrpCat.ofHom (aug Y₁) ≫ f₁ ≫ f₂)) =
          GrpCat.ofHom (aug Y₁) ≫ f₁ ≫ f₂ := Equiv.symm_apply_apply _ _
      _ = (m₁.hom ≫ GrpCat.ofHom (aug Y₂)) ≫ f₂ := by
        rw [← Category.assoc, hm₁]
      _ = m₁.hom ≫ (m₂.hom ≫ GrpCat.ofHom (aug Y₃)) := by
        rw [Category.assoc, hm₂]
      _ = (e _ Y₃).symm (m₁ ≫ m₂) := by
        rw [← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.ι_map]
        rfl

/-- Object action of `PaperLib.GroupTheory.Subgroup.Radical.universalCoverFunctor`. -/
@[simp, grind =]
lemma universalCoverFunctor_obj (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    (Y : GrpCat.{u}) :
    (universalCoverFunctor P cover hmem aug hbij).obj Y = ⟨GrpCat.of (cover Y), hmem Y⟩ :=
  rfl

/-- Morphism action of `PaperLib.GroupTheory.Subgroup.Radical.universalCoverFunctor`. -/
@[simp, grind =]
lemma universalCoverFunctor_map (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    {Y₁ Y₂ : GrpCat.{u}} (f : Y₁ ⟶ Y₂) :
    (universalCoverFunctor P cover hmem aug hbij).map f =
      universalCoverHomEquiv P cover hmem aug hbij ⟨GrpCat.of (cover Y₁), hmem Y₁⟩ Y₂
        (GrpCat.ofHom (aug Y₁) ≫ f) :=
  rfl

/-- Right-adjoint coreflection adjunction (`CategoryTheory.Adjunction`) between
`CategoryTheory.ObjectProperty.ι` and
`PaperLib.GroupTheory.Subgroup.Radical.universalCoverFunctor` induced by a universal cover family
on `GrpCat` in universe `u`. -/
@[expose]
noncomputable def universalCoverAdjunction (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g)) :
    P.ι ⊣ universalCoverFunctor P cover hmem aug hbij :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ universalCoverHomEquiv P cover hmem aug hbij X Y
      homEquiv_naturality_left_symm := fun {_ _ Y} f g ↦
        Category.assoc (P.ι.map f) (P.ι.map g) (GrpCat.ofHom (aug Y))
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        let R := universalCoverFunctor P cover hmem aug hbij
        let e : ∀ (W : P.FullSubcategory) (Z : GrpCat.{u}), (P.ι.obj W ⟶ Z) ≃ (W ⟶ R.obj Z) :=
          universalCoverHomEquiv P cover hmem aug hbij
        have hR : P.ι.map (R.map g) ≫ GrpCat.ofHom (aug Y') = GrpCat.ofHom (aug Y) ≫ g :=
          (e (R.obj Y) Y').symm_apply_apply (GrpCat.ofHom (aug Y) ≫ g)
        have hf : P.ι.map (e X Y f) ≫ GrpCat.ofHom (aug Y) = f :=
          (e X Y).symm_apply_apply f
        apply (e X Y').symm.injective
        exact ((e X Y').symm_apply_apply (f ≫ g)).trans <|
          (congrArg (· ≫ g) hf.symm).trans <|
            (Category.assoc (P.ι.map (e X Y f)) (GrpCat.ofHom (aug Y)) g).trans <|
              (congrArg (P.ι.map (e X Y f) ≫ ·) hR.symm).trans
                (Category.assoc (P.ι.map (e X Y f)) (P.ι.map (R.map g))
                  (GrpCat.ofHom (aug Y'))).symm }

/-- Hom-equivalence of `PaperLib.GroupTheory.Subgroup.Radical.universalCoverAdjunction`. -/
@[simp, grind =]
lemma universalCoverAdjunction_homEquiv (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    (X : P.FullSubcategory) (Y : GrpCat.{u}) :
    (universalCoverAdjunction P cover hmem aug hbij).homEquiv X Y =
      universalCoverHomEquiv P cover hmem aug hbij X Y :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

/-- Counit component of `PaperLib.GroupTheory.Subgroup.Radical.universalCoverAdjunction` at `Y`,
equal to `GrpCat.ofHom` of the universal cover augmentation $\alpha_Y : K_Y \to^* Y$. -/
@[simp, grind =]
lemma universalCoverAdjunction_counit_app (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g))
    (Y : GrpCat.{u}) :
    (universalCoverAdjunction P cover hmem aug hbij).counit.app Y = GrpCat.ofHom (aug Y) :=
  (Adjunction.mkOfHomEquiv_counit_app _ Y).trans (Category.id_comp (GrpCat.ofHom (aug Y)))

/-- General coreflectivity constructor (`CategoryTheory.Coreflective`) for an object property
$\mathcal{P}$ on `GrpCat` in universe `u` possessing a universal cover $\alpha_H : K_H \to^* H$
with $K_H \in \mathcal{P}$ such that postcomposition with $\alpha_H$ is bijective on
homomorphisms out of every $L$ satisfying $\mathcal{P}$. -/
@[expose, instance_reducible]
noncomputable def coreflectiveOfUniversalCover (P : ObjectProperty GrpCat.{u})
    (cover : ∀ (H : Type u) [Group H], Type u)
    [∀ (G : Type u) [Group G], Group (cover G)]
    (hmem : ∀ (K : Type u) [Group K], P (GrpCat.of (cover K)))
    (aug : ∀ (M : Type u) [Group M], cover M →* M)
    (hbij : ∀ (L N : Type u) [Group L] [Group N], P (GrpCat.of L) →
      Function.Bijective (fun g : L →* cover N ↦ (aug N).comp g)) :
    Coreflective P.ι where
  R := universalCoverFunctor P cover hmem aug hbij
  adj := universalCoverAdjunction P cover hmem aug hbij

/-- Categorical postcomposition with `GrpCat.ofHom` applied to $\varphi$ on morphisms out of an
object `Z` of `GrpCat` in universe `u` is bijective if and only if `GrpCat.bijectiveCompProp` holds
for $\varphi$ at `Z`. -/
lemma bijective_postcomp_ofHom_iff_bijectiveCompProp {K H : Type u} [Group K] [Group H]
    (φ : K →* H) (Z : GrpCat.{u}) :
    Function.Bijective (fun g : Z ⟶ GrpCat.of K ↦ g ≫ GrpCat.ofHom φ) ↔
      GrpCat.bijectiveCompProp φ Z := by
  rw [GrpCat.bijectiveCompProp_iff]
  constructor
  · intro h
    refine ⟨fun g₁ g₂ hg ↦ ?_, fun f ↦ ?_⟩
    · have hg' : GrpCat.ofHom g₁ ≫ GrpCat.ofHom φ = GrpCat.ofHom g₂ ≫ GrpCat.ofHom φ :=
        GrpCat.Hom.ext hg
      exact congrArg GrpCat.Hom.hom (h.1 hg')
    · obtain ⟨g, hg⟩ := h.2 (GrpCat.ofHom f)
      exact ⟨g.hom, congrArg GrpCat.Hom.hom hg⟩
  · intro h
    refine ⟨fun g₁ g₂ hg ↦ ?_, fun f ↦ ?_⟩
    · exact GrpCat.Hom.ext (h.1 (congrArg GrpCat.Hom.hom hg))
    · obtain ⟨g, hg⟩ := h.2 f.hom
      exact ⟨GrpCat.ofHom g, GrpCat.Hom.ext hg⟩

end UniversalCoverCoreflection

section GroupClassCoreflections

/- Coreflections of closed group classes on `GrpCat.{u}` operate in a single fixed universe `u`. -/
universe u

private lemma subtype_comp_bijective_of_map_top_le {L H : Type u} [Group L] [Group H]
    (K : Subgroup H) (hmap : ∀ f : L →* H, (⊤ : Subgroup L).map f ≤ K) :
    Function.Bijective (fun g : L →* K ↦ K.subtype.comp g) :=
  ⟨fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ Subtype.ext (DFunLike.congr_fun h x),
    fun f ↦ ⟨f.codRestrict K fun x ↦ hmap f ⟨x, trivial, rfl⟩, by ext x; rfl⟩⟩

private lemma mem_iff_isColocalObj_of_closed (P : ObjectProperty GrpCat.{u})
    [P.IsClosedUnderIsomorphisms] [Coreflective P.ι] (G : Type u) [Group G] :
    P (GrpCat.of G) ↔
      Functor.IsColocalObj P.ι (coreflector P.ι) (coreflectorAdjunction P.ι).counit
        (GrpCat.of G) := by
  rw [Functor.isColocalObj_iff_mem_essImage (coreflectorAdjunction P.ι)]
  exact ⟨fun hG ↦ ⟨⟨GrpCat.of G, hG⟩, ⟨Iso.refl _⟩⟩,
    fun ⟨Y, ⟨e⟩⟩ ↦ P.prop_of_iso e Y.property⟩

variable (A : Type u) [Group A]

/-- For any group `L` in `GrpCat.socularClass` and any group `H`, postcomposition with the subgroup
inclusion (`Subgroup.subtype`) of `Subgroup.groupSocle` induces a bijection
$(L \to^* S_A H) \to (L \to^* H)$. -/
theorem groupSocle_subtype_comp_bijective_of_socularClass {L H : Type u} [Group L] [Group H]
    (hL : GrpCat.socularClass A (GrpCat.of L)) :
    Function.Bijective
      (fun g : L →* Subgroup.groupSocle A H ↦ (Subgroup.groupSocle A H).subtype.comp g) := by
  have htop : Subgroup.groupSocle A L = ⊤ := (GrpCat.socularClass_iff_groupSocle_eq_top A L).1 hL
  refine subtype_comp_bijective_of_map_top_le (Subgroup.groupSocle A H) fun f ↦ ?_
  simpa only [htop] using Subgroup.map_groupSocle_le A f

/-- For any group `L` in `GrpCat.radicalClass` and any group `H`, postcomposition with the subgroup
inclusion (`Subgroup.subtype`) of `Subgroup.groupRadical` induces a bijection
$(L \to^* T_A H) \to (L \to^* H)$. -/
theorem groupRadical_subtype_comp_bijective_of_radicalClass {L H : Type u} [Group L] [Group H]
    (hL : GrpCat.radicalClass A (GrpCat.of L)) :
    Function.Bijective
      (fun g : L →* Subgroup.groupRadical A H ↦ (Subgroup.groupRadical A H).subtype.comp g) := by
  have htop : Subgroup.groupRadical A L = ⊤ :=
    (GrpCat.radicalClass_iff_groupRadical_eq_top A L).1 hL
  refine subtype_comp_bijective_of_map_top_le (Subgroup.groupRadical A H) fun f ↦ ?_
  simpa only [htop] using Subgroup.map_groupRadical_le A f

/-- For any group `H`, its $A$-socle `Subgroup.groupSocle A H` belongs to
`GrpCat.socularClass A`. -/
theorem socularClass_groupSocle (H : Type u) [Group H] :
    GrpCat.socularClass A (GrpCat.of (Subgroup.groupSocle A H)) :=
  (GrpCat.socularClass_iff_groupSocle_eq_top A _).2 (Subgroup.groupSocle_groupSocle A H)

/-- For any group `H`, its $A$-radical `Subgroup.groupRadical A H` belongs to
`GrpCat.radicalClass A`. -/
theorem radicalClass_groupRadical (H : Type u) [Group H] :
    GrpCat.radicalClass A (GrpCat.of (Subgroup.groupRadical A H)) :=
  (GrpCat.radicalClass_iff_groupRadical_eq_top A _).2 (Subgroup.groupRadical_groupRadical A H)

/- Global `Coreflective` instance on `(GrpCat.cellularClass A).ι`: safe because the target head is
`GrpCat.cellularClass`. -/
/-- The full subcategory of `GrpCat` in universe `u` determined by `GrpCat.cellularClass` is
coreflective (`CategoryTheory.Coreflective`), with coreflection given by
`GrpCat.groupCellularCover`. -/
noncomputable instance instCoreflectiveCellularClass :
    Coreflective (GrpCat.cellularClass A).ι :=
  coreflectiveOfUniversalCover (GrpCat.cellularClass A)
    (fun H _ ↦ GrpCat.groupCellularCover A H)
    (fun H _ ↦ GrpCat.groupCellularCover_mem_cellularClass A H)
    (fun H _ ↦ GrpCat.groupCellularCoverHom A H)
    (fun _ _ _ _ hL ↦ GrpCat.groupCellularCoverHom_comp_bijective_of_cellularClass A hL)

/- Global `Coreflective` instance on `(GrpCat.socularClass A).ι`: safe because the target head is
`GrpCat.socularClass`. -/
/-- The full subcategory of `GrpCat` in universe `u` determined by `GrpCat.socularClass` is
coreflective (`CategoryTheory.Coreflective`), with coreflection given by
`Subgroup.groupSocle`. -/
noncomputable instance instCoreflectiveSocularClass :
    Coreflective (GrpCat.socularClass A).ι :=
  coreflectiveOfUniversalCover (GrpCat.socularClass A)
    (fun H _ ↦ Subgroup.groupSocle A H)
    (fun H _ ↦ socularClass_groupSocle A H)
    (fun H _ ↦ (Subgroup.groupSocle A H).subtype)
    (fun _ _ _ _ hL ↦ groupSocle_subtype_comp_bijective_of_socularClass A hL)

/- Global `Coreflective` instance on `(GrpCat.radicalClass A).ι`: safe because the target head is
`GrpCat.radicalClass`. -/
/-- The full subcategory of `GrpCat` in universe `u` determined by `GrpCat.radicalClass` is
coreflective (`CategoryTheory.Coreflective`), with coreflection given by
`Subgroup.groupRadical`. -/
noncomputable instance instCoreflectiveRadicalClass :
    Coreflective (GrpCat.radicalClass A).ι :=
  coreflectiveOfUniversalCover (GrpCat.radicalClass A)
    (fun H _ ↦ Subgroup.groupRadical A H)
    (fun H _ ↦ radicalClass_groupRadical A H)
    (fun H _ ↦ (Subgroup.groupRadical A H).subtype)
    (fun _ _ _ _ hL ↦ groupRadical_subtype_comp_bijective_of_radicalClass A hL)

/-- Object action of the coreflector of `GrpCat.cellularClass A` at `H`, given by
`GrpCat.groupCellularCover A H`. -/
theorem coreflector_cellularClass_obj (H : GrpCat.{u}) :
    (coreflector (GrpCat.cellularClass A).ι).obj H =
      ⟨GrpCat.of (GrpCat.groupCellularCover A H),
        GrpCat.groupCellularCover_mem_cellularClass A H⟩ :=
  rfl

/-- Counit component of the coreflection adjunction for `GrpCat.cellularClass A` at `H`, given by
`GrpCat.groupCellularCoverHom A H`. -/
theorem coreflectorAdjunction_cellularClass_counit_app (H : GrpCat.{u}) :
    (coreflectorAdjunction (GrpCat.cellularClass A).ι).counit.app H =
      GrpCat.ofHom (GrpCat.groupCellularCoverHom A H) :=
  universalCoverAdjunction_counit_app _ _ _ _ _ H

/-- Object action of the coreflector of `GrpCat.socularClass A` at `H`, given by
`Subgroup.groupSocle A H`. -/
theorem coreflector_socularClass_obj (H : GrpCat.{u}) :
    (coreflector (GrpCat.socularClass A).ι).obj H =
      ⟨GrpCat.of (Subgroup.groupSocle A H), socularClass_groupSocle A H⟩ :=
  rfl

/-- Counit component of the coreflection adjunction for `GrpCat.socularClass A` at `H`, given by
the subgroup inclusion `(Subgroup.groupSocle A H).subtype`. -/
theorem coreflectorAdjunction_socularClass_counit_app (H : GrpCat.{u}) :
    (coreflectorAdjunction (GrpCat.socularClass A).ι).counit.app H =
      GrpCat.ofHom (Subgroup.groupSocle A H).subtype :=
  universalCoverAdjunction_counit_app _ _ _ _ _ H

/-- Object action of the coreflector of `GrpCat.radicalClass A` at `H`, given by
`Subgroup.groupRadical A H`. -/
theorem coreflector_radicalClass_obj (H : GrpCat.{u}) :
    (coreflector (GrpCat.radicalClass A).ι).obj H =
      ⟨GrpCat.of (Subgroup.groupRadical A H), radicalClass_groupRadical A H⟩ :=
  rfl

/-- Counit component of the coreflection adjunction for `GrpCat.radicalClass A` at `H`, given by
the subgroup inclusion `(Subgroup.groupRadical A H).subtype`. -/
theorem coreflectorAdjunction_radicalClass_counit_app (H : GrpCat.{u}) :
    (coreflectorAdjunction (GrpCat.radicalClass A).ι).counit.app H =
      GrpCat.ofHom (Subgroup.groupRadical A H).subtype :=
  universalCoverAdjunction_counit_app _ _ _ _ _ H

/-- A group `G` belongs to `GrpCat.cellularClass` if and only if its object in `GrpCat` is colocal
(`CategoryTheory.Functor.IsColocalObj`) with respect to `CategoryTheory.coreflectorAdjunction` on
`GrpCat.cellularClass`. -/
theorem cellularClass_iff_isColocalObj (G : Type u) [Group G] :
    GrpCat.cellularClass A (GrpCat.of G) ↔
      Functor.IsColocalObj (GrpCat.cellularClass A).ι
        (coreflector (GrpCat.cellularClass A).ι)
        (coreflectorAdjunction (GrpCat.cellularClass A).ι).counit (GrpCat.of G) :=
  mem_iff_isColocalObj_of_closed (GrpCat.cellularClass A) G

/-- A group `G` belongs to `GrpCat.socularClass` if and only if its object in `GrpCat` is colocal
(`CategoryTheory.Functor.IsColocalObj`) with respect to `CategoryTheory.coreflectorAdjunction` on
`GrpCat.socularClass`. -/
theorem socularClass_iff_isColocalObj (G : Type u) [Group G] :
    GrpCat.socularClass A (GrpCat.of G) ↔
      Functor.IsColocalObj (GrpCat.socularClass A).ι
        (coreflector (GrpCat.socularClass A).ι)
        (coreflectorAdjunction (GrpCat.socularClass A).ι).counit (GrpCat.of G) :=
  mem_iff_isColocalObj_of_closed (GrpCat.socularClass A) G

/-- A group `G` belongs to `GrpCat.radicalClass` if and only if its object in `GrpCat` is colocal
(`CategoryTheory.Functor.IsColocalObj`) with respect to `CategoryTheory.coreflectorAdjunction` on
`GrpCat.radicalClass`. -/
theorem radicalClass_iff_isColocalObj (G : Type u) [Group G] :
    GrpCat.radicalClass A (GrpCat.of G) ↔
      Functor.IsColocalObj (GrpCat.radicalClass A).ι
        (coreflector (GrpCat.radicalClass A).ι)
        (coreflectorAdjunction (GrpCat.radicalClass A).ι).counit (GrpCat.of G) :=
  mem_iff_isColocalObj_of_closed (GrpCat.radicalClass A) G

/-- Chachólski's categorical $A$-cellular equivalence criterion: a group homomorphism
$\varphi : K \to^* H$ is a colocal equivalence (`CategoryTheory.IsColocalEquiv`) with respect to
the coreflector (`CategoryTheory.coreflector`) of `GrpCat.cellularClass` if and only if
postcomposition with $\varphi$ induces a bijection $(A \to^* K) \to (A \to^* H)$. -/
theorem isColocalEquiv_cellularClass_iff_bijectiveCompProp {K H : Type u} [Group K] [Group H]
    (φ : K →* H) :
    IsColocalEquiv (coreflector (GrpCat.cellularClass A).ι) (GrpCat.ofHom φ) ↔
      GrpCat.bijectiveCompProp φ (GrpCat.of A) := by
  rw [isColocalEquiv_iff_forall_bijective (coreflectorAdjunction (GrpCat.cellularClass A).ι)]
  constructor
  · intro h
    exact (bijective_postcomp_ofHom_iff_bijectiveCompProp φ (GrpCat.of A)).1
      (h (GrpCat.of A) ((cellularClass_iff_isColocalObj A A).1 (GrpCat.self_mem_cellularClass A)))
  · intro hA Z hZ
    have hcell : GrpCat.cellularClass A (GrpCat.of Z) := (cellularClass_iff_isColocalObj A Z).2 hZ
    exact (bijective_postcomp_ofHom_iff_bijectiveCompProp φ Z).2
      (GrpCat.bijective_comp_of_cellularClass A φ hA hcell)

/-- A group homomorphism $\varphi : K \to^* H$ is a colocal equivalence
(`CategoryTheory.IsColocalEquiv`) with respect to the coreflector (`CategoryTheory.coreflector`) of
`GrpCat.socularClass` if and only if `GrpCat.bijectiveCompProp` holds for $\varphi$ at every `Z` in
`GrpCat.socularClass`. -/
theorem isColocalEquiv_socularClass_iff {K H : Type u} [Group K] [Group H] (φ : K →* H) :
    IsColocalEquiv (coreflector (GrpCat.socularClass A).ι) (GrpCat.ofHom φ) ↔
      ∀ Z : GrpCat.{u}, GrpCat.socularClass A Z → GrpCat.bijectiveCompProp φ Z := by
  rw [isColocalEquiv_iff_forall_bijective (coreflectorAdjunction (GrpCat.socularClass A).ι)]
  refine forall_congr' fun Z ↦ ?_
  rw [← socularClass_iff_isColocalObj A Z, bijective_postcomp_ofHom_iff_bijectiveCompProp]

/-- Canonical comparison natural transformation from the $A$-cellular coreflector endofunctor to
the $A$-socular coreflector endofunctor induced by `GrpCat.cellularClass_le_socularClass`. -/
noncomputable def cellularToSocularNatTrans :
    coreflector (GrpCat.cellularClass A).ι ⋙ (GrpCat.cellularClass A).ι ⟶
      coreflector (GrpCat.socularClass A).ι ⋙ (GrpCat.socularClass A).ι :=
  ObjectProperty.coreflectionNatTransOfLE (GrpCat.cellularClass_le_socularClass A)

/-- Definitional identification of `PaperLib.GroupTheory.Subgroup.Radical.cellularToSocularNatTrans`
via `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`. -/
lemma cellularToSocularNatTrans_def :
    cellularToSocularNatTrans A =
      ObjectProperty.coreflectionNatTransOfLE (GrpCat.cellularClass_le_socularClass A) := by
  rfl

/-- Component at `X` of `PaperLib.GroupTheory.Subgroup.Radical.cellularToSocularNatTrans`. -/
@[simp, grind =]
lemma cellularToSocularNatTrans_app (X : GrpCat.{u}) :
    (cellularToSocularNatTrans A).app X =
      (GrpCat.socularClass A).ι.map ((coreflectorAdjunction (GrpCat.socularClass A).ι).homEquiv
        (((GrpCat.cellularClass A).ιOfLE (GrpCat.cellularClass_le_socularClass A)).obj
          ((coreflector (GrpCat.cellularClass A).ι).obj X)) X
        ((coreflectorAdjunction (GrpCat.cellularClass A).ι).counit.app X)) := by
  rfl

/-- The comparison natural transformation
`PaperLib.GroupTheory.Subgroup.Radical.cellularToSocularNatTrans` commutes with the coreflection
counits. -/
@[reassoc (attr := simp)]
theorem cellularToSocularNatTrans_counit :
    cellularToSocularNatTrans A ≫ (coreflectorAdjunction (GrpCat.socularClass A).ι).counit =
      (coreflectorAdjunction (GrpCat.cellularClass A).ι).counit :=
  ObjectProperty.coreflectionNatTransOfLE_counit (GrpCat.cellularClass_le_socularClass A)

/-- Canonical comparison natural transformation from the $A$-socular coreflector endofunctor to
the $A$-radical coreflector endofunctor induced by `GrpCat.socularClass_le_radicalClass`. -/
noncomputable def socularToRadicalNatTrans :
    coreflector (GrpCat.socularClass A).ι ⋙ (GrpCat.socularClass A).ι ⟶
      coreflector (GrpCat.radicalClass A).ι ⋙ (GrpCat.radicalClass A).ι :=
  ObjectProperty.coreflectionNatTransOfLE (GrpCat.socularClass_le_radicalClass A)

/-- Definitional identification of `PaperLib.GroupTheory.Subgroup.Radical.socularToRadicalNatTrans`
via `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`. -/
lemma socularToRadicalNatTrans_def :
    socularToRadicalNatTrans A =
      ObjectProperty.coreflectionNatTransOfLE (GrpCat.socularClass_le_radicalClass A) := by
  rfl

/-- Component at `X` of `PaperLib.GroupTheory.Subgroup.Radical.socularToRadicalNatTrans`. -/
@[simp, grind =]
lemma socularToRadicalNatTrans_app (X : GrpCat.{u}) :
    (socularToRadicalNatTrans A).app X =
      (GrpCat.radicalClass A).ι.map ((coreflectorAdjunction (GrpCat.radicalClass A).ι).homEquiv
        (((GrpCat.socularClass A).ιOfLE (GrpCat.socularClass_le_radicalClass A)).obj
          ((coreflector (GrpCat.socularClass A).ι).obj X)) X
        ((coreflectorAdjunction (GrpCat.socularClass A).ι).counit.app X)) := by
  rfl

/-- The comparison natural transformation
`PaperLib.GroupTheory.Subgroup.Radical.socularToRadicalNatTrans` commutes with the coreflection
counits. -/
@[reassoc (attr := simp)]
theorem socularToRadicalNatTrans_counit :
    socularToRadicalNatTrans A ≫ (coreflectorAdjunction (GrpCat.radicalClass A).ι).counit =
      (coreflectorAdjunction (GrpCat.socularClass A).ι).counit :=
  ObjectProperty.coreflectionNatTransOfLE_counit (GrpCat.socularClass_le_radicalClass A)

/-- Canonical comparison natural transformation from the $A$-cellular coreflector endofunctor to
the $A$-radical coreflector endofunctor induced by the composite inclusion from
`GrpCat.cellularClass` into `GrpCat.radicalClass`. -/
noncomputable def cellularToRadicalNatTrans :
    coreflector (GrpCat.cellularClass A).ι ⋙ (GrpCat.cellularClass A).ι ⟶
      coreflector (GrpCat.radicalClass A).ι ⋙ (GrpCat.radicalClass A).ι :=
  ObjectProperty.coreflectionNatTransOfLE
    ((GrpCat.cellularClass_le_socularClass A).trans (GrpCat.socularClass_le_radicalClass A))

/-- Definitional identification of `PaperLib.GroupTheory.Subgroup.Radical.cellularToRadicalNatTrans`
via `CategoryTheory.ObjectProperty.coreflectionNatTransOfLE`. -/
lemma cellularToRadicalNatTrans_def :
    cellularToRadicalNatTrans A =
      ObjectProperty.coreflectionNatTransOfLE
        ((GrpCat.cellularClass_le_socularClass A).trans
          (GrpCat.socularClass_le_radicalClass A)) := by
  rfl

/-- Component at `X` of `PaperLib.GroupTheory.Subgroup.Radical.cellularToRadicalNatTrans`. -/
@[simp, grind =]
lemma cellularToRadicalNatTrans_app (X : GrpCat.{u}) :
    (cellularToRadicalNatTrans A).app X =
      (GrpCat.radicalClass A).ι.map ((coreflectorAdjunction (GrpCat.radicalClass A).ι).homEquiv
        (((GrpCat.cellularClass A).ιOfLE
          ((GrpCat.cellularClass_le_socularClass A).trans
            (GrpCat.socularClass_le_radicalClass A))).obj
          ((coreflector (GrpCat.cellularClass A).ι).obj X)) X
        ((coreflectorAdjunction (GrpCat.cellularClass A).ι).counit.app X)) := by
  rfl

/-- The comparison natural transformation
`PaperLib.GroupTheory.Subgroup.Radical.cellularToRadicalNatTrans` commutes with the coreflection
counits. -/
@[reassoc (attr := simp)]
theorem cellularToRadicalNatTrans_counit :
    cellularToRadicalNatTrans A ≫ (coreflectorAdjunction (GrpCat.radicalClass A).ι).counit =
      (coreflectorAdjunction (GrpCat.cellularClass A).ι).counit :=
  ObjectProperty.coreflectionNatTransOfLE_counit
    ((GrpCat.cellularClass_le_socularClass A).trans (GrpCat.socularClass_le_radicalClass A))

/-- Coherence of the comparison natural transformations along the inclusion chain
$\mathcal{C}(A) \subseteq \mathcal{C}_q(A) \subseteq \mathcal{C}_t(A)$ (`GrpCat.cellularClass`,
`GrpCat.socularClass`, `GrpCat.radicalClass`). -/
@[reassoc (attr := simp)]
theorem cellularToSocularNatTrans_comp_socularToRadicalNatTrans :
    cellularToSocularNatTrans A ≫ socularToRadicalNatTrans A = cellularToRadicalNatTrans A := by
  apply ObjectProperty.eq_coreflectionNatTransOfLE_of_counit
  rw [Category.assoc, socularToRadicalNatTrans_counit, cellularToSocularNatTrans_counit]

end GroupClassCoreflections

section SeparationCounterexamples

/-- There exists a nontrivial group `A` belonging to `GrpCat.cellularClass`. -/
theorem exists_nontrivial_cellularClass :
    ∃ (A : Type) (_ : Group A) (_ : Nontrivial A), GrpCat.cellularClass A (GrpCat.of A) :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, GrpCat.self_mem_cellularClass _⟩

/-- There exists a nontrivial group `A` belonging to `GrpCat.socularClass`. -/
theorem exists_nontrivial_socularClass :
    ∃ (A : Type) (_ : Group A) (_ : Nontrivial A), GrpCat.socularClass A (GrpCat.of A) :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, GrpCat.self_mem_socularClass _⟩

/-- There exists a nontrivial group `A` belonging to `GrpCat.radicalClass`. -/
theorem exists_nontrivial_radicalClass :
    ∃ (A : Type) (_ : Group A) (_ : Nontrivial A), GrpCat.radicalClass A (GrpCat.of A) :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, GrpCat.self_mem_radicalClass _⟩

/-- There exists a nontrivial group `A` belonging to `GrpCat.acyclicClass`. -/
theorem exists_nontrivial_acyclicClass :
    ∃ (A : Type) (_ : Group A) (_ : Nontrivial A), GrpCat.acyclicClass A (GrpCat.of A) :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, GrpCat.self_mem_acyclicClass _⟩

/-- There exist nontrivial groups `A` and `G` such that `G` does not belong to
`GrpCat.radicalClass`. -/
theorem exists_nontrivial_not_radicalClass :
    ∃ (A G : Type) (_ : Group A) (_ : Nontrivial A) (_ : Group G) (_ : Nontrivial G),
      ¬ GrpCat.radicalClass A (GrpCat.of G) := by
  let A := Multiplicative (ZMod 2)
  let G := Multiplicative (ZMod 3)
  refine ⟨A, G, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have h3 : ∀ y : ZMod 3, y + y = 0 → y = 0 := by decide
  have hsub : Subsingleton (A →* G) := ⟨fun f g ↦ DFunLike.ext f g fun x ↦ by
    have h2' : x * x = 1 := Multiplicative.toAdd.injective (h2 x.toAdd)
    have h3' (w : G) (hw : w * w = 1) : w = 1 :=
      Multiplicative.toAdd.injective (h3 w.toAdd (congrArg Multiplicative.toAdd hw))
    rw [h3' (f x) (by rw [← map_mul, h2', map_one]),
      h3' (g x) (by rw [← map_mul, h2', map_one])]⟩
  rw [GrpCat.radicalClass_iff_groupRadical_eq_top,
    (Subgroup.groupRadical_eq_bot_iff A G).2 hsub]
  exact bot_ne_top

/-- There exist nontrivial groups `A` and `G` such that `G` does not belong to
`GrpCat.socularClass`. -/
theorem exists_nontrivial_not_socularClass :
    ∃ (A G : Type) (_ : Group A) (_ : Nontrivial A) (_ : Group G) (_ : Nontrivial G),
      ¬ GrpCat.socularClass A (GrpCat.of G) := by
  obtain ⟨A, G, hA, hAn, hG, hGn, hnot⟩ := exists_nontrivial_not_radicalClass
  exact ⟨A, G, hA, hAn, hG, hGn, fun h ↦ hnot (GrpCat.socularClass_le_radicalClass A _ h)⟩

/-- There exist nontrivial groups `A` and `G` such that `G` does not belong to
`GrpCat.cellularClass`. -/
theorem exists_nontrivial_not_cellularClass :
    ∃ (A G : Type) (_ : Group A) (_ : Nontrivial A) (_ : Group G) (_ : Nontrivial G),
      ¬ GrpCat.cellularClass A (GrpCat.of G) := by
  obtain ⟨A, G, hA, hAn, hG, hGn, hnot⟩ := exists_nontrivial_not_socularClass
  exact ⟨A, G, hA, hAn, hG, hGn, fun h ↦ hnot (GrpCat.cellularClass_le_socularClass A _ h)⟩

/-- There exist nontrivial groups `A` and `G` such that `G` does not belong to
`GrpCat.acyclicClass`. -/
theorem exists_nontrivial_not_acyclicClass :
    ∃ (A G : Type) (_ : Group A) (_ : Nontrivial A) (_ : Group G) (_ : Nontrivial G),
      ¬ GrpCat.acyclicClass A (GrpCat.of G) := by
  obtain ⟨A, G, hA, hAn, hG, hGn, hnot⟩ := exists_nontrivial_not_radicalClass
  exact ⟨A, G, hA, hAn, hG, hGn, fun h ↦ hnot (GrpCat.acyclicClass_le_radicalClass A _ h)⟩

/-- There exist groups `K`, `H`, and a nontrivial group `A` together with the canonical
augmentation homomorphism $c_{A, H} : K \to^* H$ (`GrpCat.groupCellularCoverHom`) satisfying
`GrpCat.bijectiveCompProp` on `A`. -/
theorem exists_nontrivial_bijectiveCompProp :
    ∃ (K H A : Type) (_ : Group K) (_ : Group H) (_ : Group A) (_ : Nontrivial A)
      (φ : K →* H), GrpCat.bijectiveCompProp φ (GrpCat.of A) :=
  let A := Multiplicative (ZMod 2)
  let H := A × Multiplicative (ZMod 3)
  ⟨GrpCat.groupCellularCover A H, H, A, inferInstance, inferInstance, inferInstance, inferInstance,
    GrpCat.groupCellularCoverHom A H, GrpCat.groupCellularCoverHom_comp_bijective A H⟩

/-- There exist groups `K`, `H`, and a nontrivial group `A` together with a homomorphism
$\varphi : K \to^* H$ not satisfying `GrpCat.bijectiveCompProp` on `A`. -/
theorem exists_nontrivial_not_bijectiveCompProp :
    ∃ (K H A : Type) (_ : Group K) (_ : Group H) (_ : Group A) (_ : Nontrivial A)
      (φ : K →* H), ¬ GrpCat.bijectiveCompProp φ (GrpCat.of A) := by
  let A := Multiplicative (ZMod 2)
  refine ⟨A, A, A, inferInstance, inferInstance, inferInstance, inferInstance, 1, fun h ↦ ?_⟩
  have h1 : (MonoidHom.id A) (Multiplicative.ofAdd (1 : ZMod 2)) =
      (1 : A →* A) (Multiplicative.ofAdd (1 : ZMod 2)) :=
    DFunLike.congr_fun (h.1 (by ext; rfl)) _
  revert h1
  decide

end SeparationCounterexamples

end PaperLib.GroupTheory.Subgroup.Radical
