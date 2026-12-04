module

public import TauCeti.Topology.Sheaves.Cohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Cech
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import TauCeti.Topology.Covering.Monodromy.Transitive

import PaperLib.Topology.Covering.Section
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Single
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.CategoryTheory.Abelian.FunctorialResolution
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.Topology.Homotopy.Monodromy.Basic
import TauCeti.Topology.Sheaves.Cech.Colimit
import TauCeti.Topology.Sheaves.Cech.Resolution
import TauCeti.Topology.Sheaves.Cohomology.Forget
import TauCeti.Topology.Sheaves.Cohomology.Godement

/-!
# Čech–Godement–Derived Cohomology, Subcanonical Hypercover Descent, and Covering Monodromy

This module provides an interoperability bridge connecting four pillars of sheaf cohomology,
hypercover descent, and covering space theory across `Mathlib`, `TauCeti`, and `PaperLib`,
uniformly universe-polymorphic in `u`:

1. **Closed-embedding pushforward, free-Yoneda pullback, and Čech–derived naturality**:
   API lemmas for `TauCeti.Topology.pullbackFreeYonedaIso` and
   `TauCeti.Topology.cohomologyPushforwardNatIso`; naturality and Godement factorization of
   `TauCeti.Topology.cechCohomologyIsoRightDerivedΓ` along sheaf pushforward
   (`cechIsoRightDerived_pushforward_natural`); and the full closed-embedding comparison
   isomorphisms on both derived global sections (`closedEmbeddingDerivedPushforwardNatIso`) and
   cover-colimit Čech cohomology (`closedEmbeddingCechPushforwardNatIso`), mediated by
   `TauCeti.Topology.moduleCohomologyForgetComparison` and
   `CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH`.
2. **Degree-`0` Čech–Godement–derived–global-sections compatibility**:
   explicit identification of the composite from global sections through `cechCohomologyZeroIso`
   and `cechCohomologyIsoGodement 0` with the Godement augmentation cycle lift
   (`cechIsoGodement_degreeZero_sections_compat`), its naturality in `F`, and degree-`0` natural
   isomorphisms uniting `Γ(F)`, `H⁰_Č(X, F)`, `H⁰(Γ(G•(F)))`, and `R⁰Γ(F)`.
3. **Subcanonical `0`-hypercover descent and degree-`0` Čech cohomology**:
   subcanonicity of `Opens.grothendieckTopology X` (`opensGrothendieckTopology_subcanonical`
   and a `scoped instance` within `Topology.MonodromyCechDescentInterop`), canonical
   `0`-hypercovers attached to open covers (`openCoverZeroHypercover`) and point-neighborhood
   covers (`pointOpenCoverZeroHypercover`), overlap-compatible descent data
   (`ZeroHypercoverDescentData`), the canonical equivalence `zeroHypercoverCechH0Equiv` and
   descent theorem `zeroHypercover_homEquiv_cechH0_descent` between degree-`0` Čech cohomology
   and descent data, and identification with
   `CategoryTheory.Precoverage.ZeroHypercover.glueMorphisms` on representable sheaves
   `yoneda.obj V`.
4. **Trivial `2`-sheeted circle cover monodromy and compact-normal witnesses**:
   explicit verification on a `u`-lifted unit circle `AddCircle (1 : ℝ)` that the trivial
   `2`-sheeted cover has trivial monodromy on both fiber points over the basepoint, is neither
   fiberwise pretransitive nor fiberwise transitive, and admits two distinct continuous global
   sections (`trivialTwoSheetCover_monodromy_witness`), together with a concrete non-vacuity
   witness for `0`-hypercovers, subcanonical gluing, and closed-embedding Čech pushforward.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology TauCeti TauCeti.Topology
open TauCeti.CategoryTheory

namespace Topology.MonodromyCechDescentInterop

universe w u

/-! ### 1. Closed-Embedding Pushforward, Free-Yoneda Pullback & Čech–Derived Naturality -/

section PushforwardAndDerived

variable {X Y Z : TopCat.{u}}

section PullbackFreeYoneda

variable (f : X ⟶ Y)

@[reassoc]
theorem pullbackFreeYonedaIso_hom_inv_id (U : Opens Y) :
    (pullbackFreeYonedaIso f U).hom ≫ (pullbackFreeYonedaIso f U).inv = 𝟙 _ :=
  (pullbackFreeYonedaIso f U).hom_inv_id

@[reassoc]
theorem pullbackFreeYonedaIso_inv_hom_id (U : Opens Y) :
    (pullbackFreeYonedaIso f U).inv ≫ (pullbackFreeYonedaIso f U).hom = 𝟙 _ :=
  (pullbackFreeYonedaIso f U).inv_hom_id

/-- Compatibility of `TauCeti.Topology.pullbackFreeYonedaIso` on the top open `⊤ : Opens Y`,
identifying `(TopCat.Sheaf.pullback AddCommGrpCat f).obj ((freeYonedaSheafFunctor _).obj ⊤)`
with `(freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj ⊤`. -/
def pullbackFreeYonedaTopIso :
    (TopCat.Sheaf.pullback AddCommGrpCat f).obj
        ((freeYonedaSheafFunctor (Opens.grothendieckTopology Y)).obj ⊤) ≅
      (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj ⊤ :=
  pullbackFreeYonedaIso f ⊤ ≪≫
    (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).mapIso (eqToIso (Opens.map_top f))

@[reassoc]
theorem pullbackFreeYonedaTopIso_hom_def :
    (pullbackFreeYonedaTopIso f).hom =
      (pullbackFreeYonedaIso f ⊤).hom ≫
        (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
          (eqToHom (Opens.map_top f)) := by
  rfl

@[reassoc]
theorem pullbackFreeYonedaTopIso_inv_def :
    (pullbackFreeYonedaTopIso f).inv =
      (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
          (eqToHom (Opens.map_top f).symm) ≫
        (pullbackFreeYonedaIso f ⊤).inv := by
  rfl

/-- Transporting `Abelian.Ext` from the free abelian sheaf on `⊤` along
`pullbackFreeYonedaTopIso` yields a canonical natural isomorphism on `X.Sheaf AddCommGrpCat`. -/
def extPullbackFreeYonedaTopNatIso (n : ℕ) :
    ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).op ⋙
        Abelian.extFunctor n).obj (op ⊤) ≅
      (@Abelian.extFunctor (X.Sheaf AddCommGrpCat.{u}) _ _
        (IsGrothendieckAbelian.hasExt _) n).obj
          (op ((TopCat.Sheaf.pullback AddCommGrpCat f).obj
            ((freeYonedaSheafFunctor (Opens.grothendieckTopology Y)).obj ⊤))) :=
  (@Abelian.extFunctor (X.Sheaf AddCommGrpCat.{u}) _ _
    (IsGrothendieckAbelian.hasExt _) n).mapIso (pullbackFreeYonedaTopIso f).op

/-- Open-inclusion comparison on `Abelian.Ext` induced by `pullbackFreeYonedaIso` and an
inclusion `i : U ⟶ V` of opens in `Y`: precomposing the source comparison on `U` with
`(Opens.map f).map i`. -/
def extPullbackFreeYonedaInclusion {U V : Opens Y} (i : U ⟶ V) (n : ℕ) :
    (@Abelian.extFunctor (X.Sheaf AddCommGrpCat.{u}) _ _
        (IsGrothendieckAbelian.hasExt _) n).obj
          (op ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj
            ((Opens.map f).obj V))) ⟶
      (@Abelian.extFunctor (X.Sheaf AddCommGrpCat.{u}) _ _
        (IsGrothendieckAbelian.hasExt _) n).obj
          (op ((TopCat.Sheaf.pullback AddCommGrpCat f).obj
            ((freeYonedaSheafFunctor (Opens.grothendieckTopology Y)).obj U))) :=
  (@Abelian.extFunctor (X.Sheaf AddCommGrpCat.{u}) _ _
      (IsGrothendieckAbelian.hasExt _) n).map
    ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map ((Opens.map f).map i)).op ≫
    ((@Abelian.extFunctor (X.Sheaf AddCommGrpCat.{u}) _ _
      (IsGrothendieckAbelian.hasExt _) n).mapIso (pullbackFreeYonedaIso f U).op).hom

end PullbackFreeYoneda

section CohomologyPushforwardAPI

variable (f : X ⟶ Y) (hf : IsClosedEmbedding f)

@[simp]
theorem cohomologyPushforwardNatIso_inv_app (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ)
    (U : Opens Y) :
    (cohomologyPushforwardNatIso f hf n U).inv.app F =
      (cohomologyPushforwardIso f hf F n U).inv :=
  congrArg Iso.inv (cohomologyPushforwardNatIso_app f hf F n U)

@[reassoc]
theorem cohomologyPushforwardIso_hom_inv_id (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ)
    (U : Opens Y) :
    (cohomologyPushforwardIso f hf F n U).hom ≫
      (cohomologyPushforwardIso f hf F n U).inv = 𝟙 _ :=
  (cohomologyPushforwardIso f hf F n U).hom_inv_id

@[reassoc]
theorem cohomologyPushforwardIso_inv_hom_id (F : X.Sheaf AddCommGrpCat.{u}) (n : ℕ)
    (U : Opens Y) :
    (cohomologyPushforwardIso f hf F n U).inv ≫
      (cohomologyPushforwardIso f hf F n U).hom = 𝟙 _ :=
  (cohomologyPushforwardIso f hf F n U).inv_hom_id

/-- Inverse naturality of the closed-embedding pushforward cohomology isomorphism. -/
@[reassoc]
theorem cohomologyPushforwardIso_inv_naturality {F G : X.Sheaf AddCommGrpCat.{u}}
    (α : F ⟶ G) (n : ℕ) (U : Opens Y) :
    (_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ((Opens.map f).obj U))).map α ≫
        (cohomologyPushforwardIso f hf G n U).inv =
      (cohomologyPushforwardIso f hf F n U).inv ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙
          _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor
            (Opens.grothendieckTopology Y) n ⋙
          (evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj (op U)).map α := by
  rw [← cohomologyPushforwardNatIso_inv_app, ← cohomologyPushforwardNatIso_inv_app]
  exact (cohomologyPushforwardNatIso f hf n U).inv.naturality α

/-- Specialization of `cohomologyPushforwardNatIso` at `U = ⊤`, identifying cohomology of
`f_* F` on `Y` with cohomology of `F` on `X`. -/
def cohomologyPushforwardTopNatIso (n : ℕ) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙
        _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Y) n ⋙
          (evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤) ≅
      _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤) :=
  cohomologyPushforwardNatIso f hf n ⊤ ≪≫
    Functor.isoWhiskerLeft
      (_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n)
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).mapIso (eqToIso (Opens.map_top f)).op)

/-- For the identity map `𝟙 X`, `TopCat.Sheaf.pushforward C (𝟙 X)` is naturally isomorphic to
the identity functor on sheaves. -/
def sheafPushforwardIdIso (C : Type*) [Category* C] (X : TopCat.{u}) :
    TopCat.Sheaf.pushforward C (𝟙 X) ≅ 𝟭 (X.Sheaf C) :=
  NatIso.ofComponents
    (fun F ↦ ⟨ObjectProperty.homMk (𝟙 F.1), ObjectProperty.homMk (𝟙 F.1),
      by apply ObjectProperty.hom_ext; change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; exact Category.id_comp _,
      by apply ObjectProperty.hom_ext; change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; exact Category.id_comp _⟩)
    (fun α ↦ by
      apply ObjectProperty.hom_ext
      change (TopCat.Presheaf.pushforward C (𝟙 X)).map α.hom ≫ 𝟙 _ = 𝟙 _ ≫ α.hom
      rw [Category.comp_id, Category.id_comp]
      rfl)

/-- Composition compatibility of `TopCat.Sheaf.pushforward`: pushing forward along `f ≫ g` is
naturally isomorphic to pushing forward along `f` then `g`. -/
def sheafPushforwardCompIso (C : Type*) [Category* C] (f : X ⟶ Y) (g : Y ⟶ Z) :
    TopCat.Sheaf.pushforward C (f ≫ g) ≅
      TopCat.Sheaf.pushforward C f ⋙ TopCat.Sheaf.pushforward C g :=
  NatIso.ofComponents
    (fun F ↦ ⟨ObjectProperty.homMk (𝟙 _), ObjectProperty.homMk (𝟙 _),
      by apply ObjectProperty.hom_ext; change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; exact Category.id_comp _,
      by apply ObjectProperty.hom_ext; change 𝟙 _ ≫ 𝟙 _ = 𝟙 _; exact Category.id_comp _⟩)
    (fun α ↦ by
      apply ObjectProperty.hom_ext
      change (TopCat.Presheaf.pushforward C (f ≫ g)).map α.hom ≫ 𝟙 _ =
        𝟙 _ ≫ (TopCat.Presheaf.pushforward C g).map ((TopCat.Presheaf.pushforward C f).map α.hom)
      rw [Category.comp_id, Category.id_comp]
      rfl)

/-- Identity compatibility of `cohomologyPushforwardNatIso`: under `sheafPushforwardIdIso`,
`cohomologyPushforwardNatIso (𝟙 X) IsClosedEmbedding.id n U` relates cohomology of `(𝟙 X)_* F`
over `U` to cohomology of `F` over `U`. -/
def cohomologyPushforwardNatIsoIdCompat (n : ℕ) (U : Opens X) :
    _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ((Opens.map (𝟙 X)).obj U)) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (sheafPushforwardIdIso AddCommGrpCat.{u} X).symm _ ≪≫
    cohomologyPushforwardNatIso (𝟙 X) IsClosedEmbedding.id n U

/-- Composition compatibility of `cohomologyPushforwardNatIso`: for closed embeddings
`f : X ⟶ Y` and `g : Y ⟶ Z`, pushing forward along `f ≫ g` decomposes into pushing forward
along `f` and then along `g` on sheaf cohomology. -/
def cohomologyPushforwardNatIsoCompCompat (g : Y ⟶ Z) (hg : IsClosedEmbedding g)
    (n : ℕ) (U : Opens Z) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{u} (f ≫ g) ⋙
        _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Z) n ⋙
          (evaluation (Opens Z)ᵒᵖ AddCommGrpCat.{u}).obj (op U) ≅
      _root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj
          (op ((Opens.map (f ≫ g)).obj U)) :=
  Functor.isoWhiskerRight (sheafPushforwardCompIso AddCommGrpCat.{u} f g) _ ≪≫
    Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)
      (cohomologyPushforwardNatIso g hg n U) ≪≫
    cohomologyPushforwardNatIso f hf n ((Opens.map g).obj U) ≪≫
    Functor.isoWhiskerLeft
      (_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n)
      ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).mapIso
        (eqToIso (Opens.map_comp_obj f g U).symm).op)

end CohomologyPushforwardAPI

section CechRightDerivedPushforward

variable (f : X ⟶ Y) [CompactSpace Y] [NormalSpace Y]
  {R : Type u} [CommRing R]
  [(Sheaf.Γ (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).Additive]

/-- **Naturality of Čech-to-right-derived comparison along sheaf pushforward.**
On a compact normal space `Y`, for any continuous map `f : X ⟶ Y` and any morphism
`α : F ⟶ G` of sheaves of `R`-modules on `X`, the comparison `cechCohomologyIsoRightDerivedΓ n`
commutes with the pushforward map `(TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α`. -/
@[reassoc]
theorem cechIsoRightDerived_pushforward_natural (n : ℕ)
    {F G : X.Sheaf (ModuleCat.{u} R)} (α : F ⟶ G) :
    (cechCohomology Y (ModuleCat.{u} R) n).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α).hom ≫
      (cechCohomologyIsoRightDerivedΓ (X := Y) (R := R) n).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj G) =
      (cechCohomologyIsoRightDerivedΓ (X := Y) (R := R) n).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj F) ≫
      ((Sheaf.Γ (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).rightDerived n).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α) :=
  (cechCohomologyIsoRightDerivedΓ (X := Y) (R := R) n).hom.naturality
    ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α)

/-- Inverse naturality of `cechCohomologyIsoRightDerivedΓ` along sheaf pushforward. -/
@[reassoc]
theorem cechIsoRightDerived_pushforward_inv_natural (n : ℕ)
    {F G : X.Sheaf (ModuleCat.{u} R)} (α : F ⟶ G) :
    ((Sheaf.Γ (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).rightDerived n).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α) ≫
      (cechCohomologyIsoRightDerivedΓ (X := Y) (R := R) n).inv.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj G) =
      (cechCohomologyIsoRightDerivedΓ (X := Y) (R := R) n).inv.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj F) ≫
      (cechCohomology Y (ModuleCat.{u} R) n).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α).hom :=
  (cechCohomologyIsoRightDerivedΓ (X := Y) (R := R) n).inv.naturality
    ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α)

/-- Godement factorization of the Čech-to-right-derived naturality square along pushforward. -/
@[reassoc]
theorem cechIsoRightDerived_pushforward_godement_factor (n : ℕ)
    {F G : X.Sheaf (ModuleCat.{u} R)} (α : F ⟶ G) :
    (cechCohomology Y (ModuleCat.{u} R) n).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α).hom ≫
      (cechCohomologyIsoGodement (X := Y) (R := R) n).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj G) ≫
      (rightDerivedΓIsoGodement (X := Y) (R := R) n).inv.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj G) =
      (cechCohomologyIsoGodement (X := Y) (R := R) n).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj F) ≫
      (rightDerivedΓIsoGodement (X := Y) (R := R) n).inv.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj F) ≫
      ((Sheaf.Γ (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).rightDerived n).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α) := by
  rw [← cechCohomologyIsoRightDerivedΓ_hom_app]
  conv_rhs => rw [← Category.assoc, ← cechCohomologyIsoRightDerivedΓ_hom_app]
  exact cechIsoRightDerived_pushforward_natural f n α

end CechRightDerivedPushforward

section ClosedEmbeddingCechComparison

private def sheafComposeForgetPushforwardIso (f : X ⟶ Y) (R : Type u) [Ring R] :
    TopCat.Sheaf.pushforward (ModuleCat.{u} R) f ⋙
        sheafCompose (Opens.grothendieckTopology Y)
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ≅
      sheafCompose (Opens.grothendieckTopology X)
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ⋙
        TopCat.Sheaf.pushforward AddCommGrpCat.{u} f :=
  NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; rfl)

variable (f : X ⟶ Y) (hf : IsClosedEmbedding f) {R : Type u} [CommRing R]
  [(Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive]
  [(Sheaf.Γ (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).Additive]

/-- **Derived-functor pushforward comparison along a closed embedding.**
For a closed embedding `f : X ⟶ Y` and a commutative ring `R`, the underlying abelian group of
`RⁿΓ(Y, f_* F)` is naturally isomorphic to the underlying abelian group of `RⁿΓ(X, F)`. -/
def closedEmbeddingDerivedPushforwardNatIso (n : ℕ) :
    TopCat.Sheaf.pushforward (ModuleCat.{u} R) f ⋙
        (Sheaf.Γ (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).rightDerived n ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f)
      (moduleCohomologyForgetComparison Y R n) ≪≫
    Functor.isoWhiskerLeft
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f ⋙
        sheafCompose (Opens.grothendieckTopology Y)
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))
      (_root_.CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH
        (Opens.grothendieckTopology Y) n isTerminalTop).symm ≪≫
    Functor.isoWhiskerRight (sheafComposeForgetPushforwardIso f R)
      (_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology Y) n ⋙
        (evaluation (Opens Y)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤)) ≪≫
    Functor.isoWhiskerLeft
      (sheafCompose (Opens.grothendieckTopology X)
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))
      (cohomologyPushforwardTopNatIso f hf n) ≪≫
    Functor.isoWhiskerLeft
      (sheafCompose (Opens.grothendieckTopology X)
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}))
      (_root_.CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH
        (Opens.grothendieckTopology X) n isTerminalTop) ≪≫
    (moduleCohomologyForgetComparison X R n).symm

@[reassoc]
theorem closedEmbeddingDerivedPushforwardNatIso_naturality (n : ℕ)
    {F G : X.Sheaf (ModuleCat.{u} R)} (α : F ⟶ G) :
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        (((Sheaf.Γ (Opens.grothendieckTopology Y) (ModuleCat.{u} R)).rightDerived n).map
          ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α)) ≫
      (closedEmbeddingDerivedPushforwardNatIso f hf n).hom.app G =
      (closedEmbeddingDerivedPushforwardNatIso f hf n).hom.app F ≫
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        (((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n).map α) :=
  (closedEmbeddingDerivedPushforwardNatIso f hf n).hom.naturality α

variable [CompactSpace X] [NormalSpace X] [CompactSpace Y] [NormalSpace Y]

/-- **Čech cohomology pushforward comparison along a closed embedding.**
For a closed embedding `f : X ⟶ Y` between compact normal spaces, the underlying abelian group
of Čech cohomology `Hⁿ_Č(Y, f_* F)` is naturally isomorphic to that of `Hⁿ_Č(X, F)`. -/
def closedEmbeddingCechPushforwardNatIso (n : ℕ) :
    TopCat.Sheaf.pushforward (ModuleCat.{u} R) f ⋙
        sheafToPresheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} R) ⋙
        cechCohomology Y (ModuleCat.{u} R) n ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⋙
        cechCohomology X (ModuleCat.{u} R) n ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  Functor.isoWhiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f)
      (Functor.isoWhiskerRight (cechCohomologyIsoRightDerivedΓ (X := Y) (R := R) n)
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})) ≪≫
    closedEmbeddingDerivedPushforwardNatIso f hf n ≪≫
    Functor.isoWhiskerRight (cechCohomologyIsoRightDerivedΓ (X := X) (R := R) n).symm
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

@[reassoc]
theorem closedEmbeddingCechPushforwardNatIso_naturality (n : ℕ)
    {F G : X.Sheaf (ModuleCat.{u} R)} (α : F ⟶ G) :
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        ((cechCohomology Y (ModuleCat.{u} R) n).map
          ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map α).hom) ≫
      (closedEmbeddingCechPushforwardNatIso f hf n).hom.app G =
      (closedEmbeddingCechPushforwardNatIso f hf n).hom.app F ≫
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        ((cechCohomology X (ModuleCat.{u} R) n).map α.hom) :=
  (closedEmbeddingCechPushforwardNatIso f hf n).hom.naturality α

/-- **Commuting Čech–derived closed-embedding pushforward square.**
For a closed embedding `f : X ⟶ Y` between compact normal spaces and any `F`, the Čech
pushforward comparison intertwines the Čech-to-derived comparisons on `Y` and `X` with the
derived-functor pushforward comparison. -/
@[reassoc]
theorem closedEmbeddingCechPushforwardNatIso_comm_cechIsoRightDerived (n : ℕ)
    (F : X.Sheaf (ModuleCat.{u} R)) :
    (closedEmbeddingCechPushforwardNatIso f hf n).hom.app F ≫
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        ((cechCohomologyIsoRightDerivedΓ (X := X) (R := R) n).hom.app F) =
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        ((cechCohomologyIsoRightDerivedΓ (X := Y) (R := R) n).hom.app
          ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj F)) ≫
      (closedEmbeddingDerivedPushforwardNatIso f hf n).hom.app F := by
  simp only [closedEmbeddingCechPushforwardNatIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Iso.symm_hom, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

end ClosedEmbeddingCechComparison

end PushforwardAndDerived

/-! ### 2. Degree-0 Čech–Godement–Derived–GlobalSections Compatibility -/

section DegreeZeroCompatibility

section RingDegreeZero

variable {X : TopCat.{u}} {R : Type u} [Ring R]

/-- Global sections of `R`-module sheaves are naturally isomorphic to degree-`0` Čech
cohomology on any topological space `X`. -/
def gammaIsoCechZeroNatIso :
    Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R) ≅
      sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⋙
        cechCohomology X (ModuleCat.{u} R) 0 :=
  Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop ≪≫
    NatIso.ofComponents cechCohomologyZeroIso
      (fun {F G} α ↦ TauCeti.Topology.cechCohomologyZeroIso_hom_naturality (F := F) (G := G) α)

@[simp]
theorem gammaIsoCechZeroNatIso_hom_app
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    (gammaIsoCechZeroNatIso (X := X) (R := R)).hom.app F =
      (Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop).hom.app F ≫
        (cechCohomologyZeroIso F).hom := by
  rw [gammaIsoCechZeroNatIso]
  rfl

variable [CompactSpace X] [NormalSpace X]

/-- **Degree-`0` Čech–Godement global-sections compatibility.**
On a compact normal space `X`, for any `R`-module sheaf `F`, the composite from global
sections `Γ(F)` via `cechCohomologyZeroIso` and `cechCohomologyIsoGodement 0` equals the
cycle-lift-to-homology map of the Godement augmentation `(toGodementResolution _ X).app F`. -/
theorem cechIsoGodement_degreeZero_sections_compat
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    (Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop).hom.app F ≫
      (cechCohomologyZeroIso F).hom ≫
      (cechCohomologyIsoGodement (X := X) (R := R) 0).hom.app F =
      (((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).obj
          ((godementResolution (ModuleCat.{u} R) X).obj F)).liftCycles
        ((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map
          (CochainComplex.fromSingle₀Equiv _ F
            ((toGodementResolution (ModuleCat.{u} R) X).app F)).1)
        1 (by simp)
        (by
          dsimp
          rw [← Functor.map_comp,
            (CochainComplex.fromSingle₀Equiv _ F
              ((toGodementResolution (ModuleCat.{u} R) X).app F)).2,
            Functor.map_zero]) ≫
      (((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).obj
        ((godementResolution (ModuleCat.{u} R) X).obj F)).homologyπ 0 := by
  rw [← Iso.app_hom (cechCohomologyIsoGodement (X := X) (R := R) 0) F,
    cechCohomologyIsoGodement_app]
  exact cechCohomologyObjIsoOfIsFlasque_zero_hom
    ((toGodementResolution (ModuleCat.{u} R) X).app F)
    (isFlasque_godementResolution_obj_X (ModuleCat.{u} R) X F)

/-- Naturality in `F` of the degree-`0` Čech–Godement global-sections compatibility composite. -/
@[reassoc]
theorem cechIsoGodement_degreeZero_sections_compat_naturality
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (α : F ⟶ G) :
    (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map α ≫
      ((Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop).hom.app G ≫
        (cechCohomologyZeroIso G).hom ≫
        (cechCohomologyIsoGodement (X := X) (R := R) 0).hom.app G) =
      ((Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop).hom.app F ≫
        (cechCohomologyZeroIso F).hom ≫
        (cechCohomologyIsoGodement (X := X) (R := R) 0).hom.app F) ≫
      HomologicalComplex.homologyMap
        (((Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).map
          ((godementResolution (ModuleCat.{u} R) X).map α)) 0 := by
  have h := (gammaIsoCechZeroNatIso (X := X) (R := R) ≪≫
    cechCohomologyIsoGodement (X := X) (R := R) 0).hom.naturality α
  simpa only [Iso.trans_hom, NatTrans.comp_app, gammaIsoCechZeroNatIso_hom_app,
    Functor.comp_map, Category.assoc, HomologicalComplex.homologyFunctor_map] using h

/-- Global sections are naturally isomorphic to degree-`0` cohomology of the Godement
sections complex `Γ(G•(F))`. -/
def gammaIsoGodementZeroNatIso :
    Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R) ≅
      godementResolution (ModuleCat.{u} R) X ⋙
        (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ 0 :=
  gammaIsoCechZeroNatIso ≪≫ cechCohomologyIsoGodement 0

end RingDegreeZero

section CommRingDegreeZero

variable {X : TopCat.{u}} [CompactSpace X] [NormalSpace X] {R : Type u} [CommRing R]
  [(Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive]

/-- Global sections are naturally isomorphic to the degree-`0` right derived functor `R⁰Γ(F)`. -/
def gammaIsoRightDerivedZeroNatIso :
    Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R) ≅
      (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived 0 :=
  gammaIsoCechZeroNatIso ≪≫ cechCohomologyIsoRightDerivedΓ 0

/-- Compatibility triangle identifying the degree-`0` isomorphisms
`Γ(F) ≅ H⁰_Č(X, F) ≅ H⁰(Γ(G•(F))) ≅ R⁰Γ(F)`. -/
@[reassoc]
theorem gammaIsoRightDerivedZero_comp_rightDerivedΓIsoGodement
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    (gammaIsoRightDerivedZeroNatIso (X := X) (R := R)).hom.app F ≫
      (rightDerivedΓIsoGodement (X := X) (R := R) 0).hom.app F =
      (gammaIsoGodementZeroNatIso (X := X) (R := R)).hom.app F := by
  simp [gammaIsoRightDerivedZeroNatIso, gammaIsoGodementZeroNatIso,
    cechCohomologyIsoRightDerivedΓ_hom_app]

end CommRingDegreeZero

end DegreeZeroCompatibility

/-! ### 3. Subcanonical `0`-Hypercover Descent & Degree-0 Čech Cohomology -/

section SubcanonicalHypercoverDescent

/-- `Opens.grothendieckTopology X` is subcanonical for every topological space `X`:
every representable presheaf `yoneda.obj V` on `Opens X` is a sheaf. -/
theorem opensGrothendieckTopology_subcanonical (X : Type u) [TopologicalSpace X] :
    (Opens.grothendieckTopology X).Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun V U S hS x hx ↦ ?_
  have hUV : U ≤ V := by
    intro p hp
    obtain ⟨W, f, hf, hpW⟩ := hS p hp
    exact (x f hf).le hpW
  refine ⟨homOfLE hUV, fun {W} f hf ↦ ?_, fun t _ ↦ ?_⟩
  · have : Subsingleton (W ⟶ V) := inferInstance
    exact this.elim _ _
  · have : Subsingleton (U ⟶ V) := inferInstance
    exact this.elim _ _

/-- The Grothendieck topology generated by `(Opens.grothendieckTopology X).toPrecoverage` is
subcanonical. -/
theorem opensToPrecoverageToGrothendieck_subcanonical (X : Type u) [TopologicalSpace X] :
    (Opens.grothendieckTopology X).toPrecoverage.toGrothendieck.Subcanonical :=
  have := opensGrothendieckTopology_subcanonical X
  GrothendieckTopology.Subcanonical.of_le
    (GrothendieckTopology.toGrothendieck_toPrecoverage_le (Opens.grothendieckTopology X))

/-- Scoped subcanonical instance for `Opens.grothendieckTopology X` inside
`Topology.MonodromyCechDescentInterop`. -/
scoped instance instSubcanonicalOpensGrothendieckTopology (X : Type u) [TopologicalSpace X] :
    (Opens.grothendieckTopology X).Subcanonical :=
  opensGrothendieckTopology_subcanonical X

/-- Scoped subcanonical instance for `(Opens.grothendieckTopology X).toPrecoverage.toGrothendieck`
inside `Topology.MonodromyCechDescentInterop`. -/
scoped instance instSubcanonicalOpensToPrecoverageToGrothendieck
    (X : Type u) [TopologicalSpace X] :
    (Opens.grothendieckTopology X).toPrecoverage.toGrothendieck.Subcanonical :=
  opensToPrecoverageToGrothendieck_subcanonical X

/-- Canonical `0`-hypercover of `⊤ : Opens X` attached to any open cover `U : ι → Opens X`
satisfying `⨆ i, U i = ⊤`. -/
@[expose] def openCoverZeroHypercover {X : Type u} [TopologicalSpace X] {ι : Type w}
    (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) :
    CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤ where
  I₀ := ι
  X i := U i
  f i := homOfLE le_top
  mem₀ := by
    rw [GrothendieckTopology.mem_toPrecoverage_iff]
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ i, U i by rw [hU]; trivial)
    exact ⟨U i, homOfLE le_top, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk i), hi⟩

@[simp]
theorem openCoverZeroHypercover_X {X : Type u} [TopologicalSpace X] {ι : Type w}
    (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) (i : ι) :
    (openCoverZeroHypercover U hU).X i = U i := rfl

@[simp]
theorem openCoverZeroHypercover_f {X : Type u} [TopologicalSpace X] {ι : Type w}
    (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) (i : ι) :
    (openCoverZeroHypercover U hU).f i = homOfLE le_top := rfl

/-- Canonical `0`-hypercover of `⊤ : Opens X` attached to a `PointOpenCover X`. -/
@[expose] def pointOpenCoverZeroHypercover {X : Type u} [TopologicalSpace X] (U : PointOpenCover X)
  :
    CategoryTheory.Precoverage.ZeroHypercover.{u}
      (Opens.grothendieckTopology X).toPrecoverage ⊤ :=
  openCoverZeroHypercover U.opens U.isOpenCover.iSup_eq_top

@[simp]
theorem pointOpenCoverZeroHypercover_X {X : Type u} [TopologicalSpace X] (U : PointOpenCover X)
    (x : X) :
    (pointOpenCoverZeroHypercover U).X x = U.opens x := rfl

@[simp]
theorem pointOpenCoverZeroHypercover_f {X : Type u} [TopologicalSpace X] (U : PointOpenCover X)
    (x : X) :
    (pointOpenCoverZeroHypercover U).f x = homOfLE le_top := rfl

/-- Canonical isomorphism identifying categorical pullbacks along a `0`-hypercover of `⊤` in
`Opens X` with lattice infima `𝒰.X i ⊓ 𝒰.X j`. -/
def openCoverZeroHypercoverPullbackIsoInf {X : TopCat.{u}}
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (i j : 𝒰.I₀) :
    pullback (𝒰.f i) (𝒰.f j) ≅ 𝒰.X i ⊓ 𝒰.X j where
  hom := homOfLE (le_inf (leOfHom (pullback.fst _ _)) (leOfHom (pullback.snd _ _)))
  inv := pullback.lift (Opens.infLELeft (𝒰.X i) (𝒰.X j))
    (Opens.infLERight (𝒰.X i) (𝒰.X j)) (Subsingleton.elim _ _)
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

@[reassoc]
theorem openCoverZeroHypercoverPullbackIsoInf_hom_infLELeft {X : TopCat.{u}}
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (i j : 𝒰.I₀) :
    (openCoverZeroHypercoverPullbackIsoInf 𝒰 i j).hom ≫ Opens.infLELeft (𝒰.X i) (𝒰.X j) =
      pullback.fst (𝒰.f i) (𝒰.f j) :=
  Subsingleton.elim _ _

@[reassoc]
theorem openCoverZeroHypercoverPullbackIsoInf_hom_infLERight {X : TopCat.{u}}
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (i j : 𝒰.I₀) :
    (openCoverZeroHypercoverPullbackIsoInf 𝒰 i j).hom ≫ Opens.infLERight (𝒰.X i) (𝒰.X j) =
      pullback.snd (𝒰.f i) (𝒰.f j) :=
  Subsingleton.elim _ _

private lemma iSup_eq_top_of_zeroHypercover {X : TopCat.{u}}
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤) :
    ⨆ i : 𝒰.I₀, 𝒰.X i = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ?_
  have hmem : Sieve.generate (Presieve.ofArrows 𝒰.X 𝒰.f) ∈ Opens.grothendieckTopology X ⊤ :=
    (GrothendieckTopology.mem_toPrecoverage_iff _ _).1 𝒰.mem₀
  obtain ⟨V, g, ⟨W, a, b, ⟨i⟩, rfl⟩, hxV⟩ := hmem x trivial
  exact ⟨i, a.le hxV⟩

/-- The subtype of `0`-hypercover descent data for a sheaf `F` over an open `0`-hypercover `𝒰`
of `⊤`: families of local sections `s i ∈ F(𝒰.X i)` agreeing on all categorical pullbacks
`pullback (𝒰.f i) (𝒰.f j)`. -/
abbrev ZeroHypercoverDescentData {X : TopCat.{u}}
    {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
    [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) A) : Type _ :=
  { s : ∀ i : 𝒰.I₀, ToType (F.obj.obj (op (𝒰.X i))) //
    ∀ i j, F.obj.map (pullback.fst (𝒰.f i) (𝒰.f j)).op (s i) =
      F.obj.map (pullback.snd (𝒰.f i) (𝒰.f j)).op (s j) }

theorem ZeroHypercoverDescentData.ext {X : TopCat.{u}}
    {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
    [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]
    {𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤}
    {F : Sheaf (Opens.grothendieckTopology X) A}
    {d₁ d₂ : ZeroHypercoverDescentData 𝒰 F} (h : ∀ i, d₁.1 i = d₂.1 i) : d₁ = d₂ :=
  Subtype.ext (funext h)

private lemma compatible_iff_zeroHypercover {X : TopCat.{u}}
    {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
    [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) A)
    (s : ∀ i : 𝒰.I₀, ToType (F.obj.obj (op (𝒰.X i)))) :
    TopCat.Presheaf.IsCompatible F.1 𝒰.X s ↔
      ∀ i j, F.obj.map (pullback.fst (𝒰.f i) (𝒰.f j)).op (s i) =
        F.obj.map (pullback.snd (𝒰.f i) (𝒰.f j)).op (s j) := by
  constructor
  · intro h i j
    have hle : pullback (𝒰.f i) (𝒰.f j) ≤ 𝒰.X i ⊓ 𝒰.X j :=
      le_inf (leOfHom (pullback.fst _ _)) (leOfHom (pullback.snd _ _))
    let p : pullback (𝒰.f i) (𝒰.f j) ⟶ 𝒰.X i ⊓ 𝒰.X j := homOfLE hle
    have hp1 : p ≫ Opens.infLELeft (𝒰.X i) (𝒰.X j) = pullback.fst (𝒰.f i) (𝒰.f j) :=
      Subsingleton.elim _ _
    have hp2 : p ≫ Opens.infLERight (𝒰.X i) (𝒰.X j) = pullback.snd (𝒰.f i) (𝒰.f j) :=
      Subsingleton.elim _ _
    rw [← hp1, ← hp2, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h i j]
  · intro h i j
    let q : 𝒰.X i ⊓ 𝒰.X j ⟶ pullback (𝒰.f i) (𝒰.f j) :=
      pullback.lift (Opens.infLELeft (𝒰.X i) (𝒰.X j))
        (Opens.infLERight (𝒰.X i) (𝒰.X j)) (Subsingleton.elim _ _)
    have hq1 : q ≫ pullback.fst (𝒰.f i) (𝒰.f j) = Opens.infLELeft (𝒰.X i) (𝒰.X j) :=
      pullback.lift_fst _ _ _
    have hq2 : q ≫ pullback.snd (𝒰.f i) (𝒰.f j) = Opens.infLERight (𝒰.X i) (𝒰.X j) :=
      pullback.lift_snd _ _ _
    rw [← hq1, ← hq2, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h i j]

/-- Unique gluing identifies global sections `F(⊤)` with `ZeroHypercoverDescentData 𝒰 F` for
any sheaf valued in a complete concrete category whose forgetful functor preserves limits and
reflects isomorphisms. -/
def zeroHypercoverGlobalSectionsEquiv {X : TopCat.{u}}
    {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
    [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]
    [HasLimitsOfSize.{u, u} A] [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget A)]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    ToType (F.obj.obj (op ⊤)) ≃ ZeroHypercoverDescentData 𝒰 F where
  toFun s :=
    ⟨fun i ↦ F.obj.map (𝒰.f i).op s, fun i j ↦ by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
        ← F.obj.map_comp, ← op_comp, ← op_comp, pullback.condition]⟩
  invFun d :=
    (TopCat.Sheaf.existsUnique_gluing' (F := F) 𝒰.X ⊤ 𝒰.f
      (iSup_eq_top_of_zeroHypercover 𝒰).ge d.1
      ((compatible_iff_zeroHypercover 𝒰 F d.1).2 d.2)).choose
  left_inv s := by
    have hcompat : TopCat.Presheaf.IsCompatible F.1 𝒰.X (fun i ↦ F.obj.map (𝒰.f i).op s) :=
      (compatible_iff_zeroHypercover 𝒰 F _).2 fun i j ↦ by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
          ← F.obj.map_comp, ← op_comp, ← op_comp, pullback.condition]
    have huniq := TopCat.Sheaf.existsUnique_gluing' (F := F) 𝒰.X ⊤ 𝒰.f
      (iSup_eq_top_of_zeroHypercover 𝒰).ge (fun i ↦ F.obj.map (𝒰.f i).op s) hcompat
    exact (huniq.unique huniq.choose_spec.1 (fun i ↦ rfl))
  right_inv d := by
    apply ZeroHypercoverDescentData.ext
    intro i
    exact (TopCat.Sheaf.existsUnique_gluing' (F := F) 𝒰.X ⊤ 𝒰.f
      (iSup_eq_top_of_zeroHypercover 𝒰).ge d.1
      ((compatible_iff_zeroHypercover 𝒰 F d.1).2 d.2)).choose_spec.1 i

@[simp]
theorem zeroHypercoverGlobalSectionsEquiv_apply_coe {X : TopCat.{u}}
    {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
    [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]
    [HasLimitsOfSize.{u, u} A] [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget A)]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) A)
    (s : ToType (F.obj.obj (op ⊤))) (i : 𝒰.I₀) :
    (zeroHypercoverGlobalSectionsEquiv 𝒰 F s).1 i = F.obj.map (𝒰.f i).op s := by
  rw [zeroHypercoverGlobalSectionsEquiv]
  rfl

@[simp]
theorem zeroHypercoverGlobalSectionsEquiv_symm_eval {X : TopCat.{u}}
    {A : Type*} [Category* A] {FA : A → A → Type*} {CA : A → Type*}
    [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory A FA]
    [HasLimitsOfSize.{u, u} A] [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesLimitsOfSize.{u, u} (CategoryTheory.forget A)]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) A)
    (d : ZeroHypercoverDescentData 𝒰 F) (i : 𝒰.I₀) :
    F.obj.map (𝒰.f i).op ((zeroHypercoverGlobalSectionsEquiv 𝒰 F).symm d) = d.1 i := by
  rw [← zeroHypercoverGlobalSectionsEquiv_apply_coe]
  exact congrArg (fun z : ZeroHypercoverDescentData 𝒰 F ↦ z.1 i)
    ((zeroHypercoverGlobalSectionsEquiv 𝒰 F).apply_symm_apply d)

/-- **Subcanonical `0`-hypercover descent equivalence for degree-`0` Čech cohomology.**
For a sheaf `F` of `R`-modules on `X` and any open `0`-hypercover `𝒰` of `⊤`, degree-`0` Čech
cohomology `(cechCohomology X (ModuleCat.{u} R) 0).obj F.obj` is canonically equivalent to
`ZeroHypercoverDescentData 𝒰 F`. -/
def zeroHypercoverCechH0Equiv {X : TopCat.{u}} {R : Type u} [Ring R]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    ToType ((cechCohomology X (ModuleCat.{u} R) 0).obj F.obj) ≃
      ZeroHypercoverDescentData 𝒰 F :=
  (((CategoryTheory.forget (ModuleCat.{u} R)).mapIso
    (cechCohomologyZeroIso F).symm).toEquiv).trans (zeroHypercoverGlobalSectionsEquiv 𝒰 F)

@[simp]
theorem zeroHypercoverCechH0Equiv_apply_coe {X : TopCat.{u}} {R : Type u} [Ring R]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (x : ToType ((cechCohomology X (ModuleCat.{u} R) 0).obj F.obj)) (i : 𝒰.I₀) :
    (zeroHypercoverCechH0Equiv 𝒰 F x).1 i =
      F.obj.map (𝒰.f i).op ((cechCohomologyZeroIso F).inv x) := by
  rw [zeroHypercoverCechH0Equiv, Equiv.trans_apply,
    zeroHypercoverGlobalSectionsEquiv_apply_coe]
  rfl

theorem zeroHypercoverCechH0Equiv_cechZeroIso {X : TopCat.{u}} {R : Type u} [Ring R]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (s : ToType (F.obj.obj (op ⊤))) (i : 𝒰.I₀) :
    (zeroHypercoverCechH0Equiv 𝒰 F ((cechCohomologyZeroIso F).hom s)).1 i =
      F.obj.map (𝒰.f i).op s := by
  rw [zeroHypercoverCechH0Equiv_apply_coe,
    ← ConcreteCategory.comp_apply (cechCohomologyZeroIso F).hom (cechCohomologyZeroIso F).inv,
    Iso.hom_inv_id, ConcreteCategory.id_apply]

@[simp]
theorem zeroHypercoverCechH0Equiv_symm_eval {X : TopCat.{u}} {R : Type u} [Ring R]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (d : ZeroHypercoverDescentData 𝒰 F) (i : 𝒰.I₀) :
    F.obj.map (𝒰.f i).op
        ((cechCohomologyZeroIso F).inv ((zeroHypercoverCechH0Equiv 𝒰 F).symm d)) =
      d.1 i := by
  rw [← zeroHypercoverCechH0Equiv_apply_coe]
  exact congrArg (fun z : ZeroHypercoverDescentData 𝒰 F ↦ z.1 i)
    ((zeroHypercoverCechH0Equiv 𝒰 F).apply_symm_apply d)

/-- Naturality of `zeroHypercoverCechH0Equiv` in the coefficient sheaf `F`. -/
theorem zeroHypercoverCechH0Equiv_naturality {X : TopCat.{u}} {R : Type u} [Ring R]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (α : F ⟶ G)
    (x : ToType ((cechCohomology X (ModuleCat.{u} R) 0).obj F.obj)) (i : 𝒰.I₀) :
    (zeroHypercoverCechH0Equiv 𝒰 G
        ((cechCohomology X (ModuleCat.{u} R) 0).map α.hom x)).1 i =
      α.hom.app (op (𝒰.X i)) ((zeroHypercoverCechH0Equiv 𝒰 F x).1 i) := by
  have hinv :
      (cechCohomologyZeroIso G).inv ∘ (cechCohomology X (ModuleCat.{u} R) 0).map α.hom =
        α.hom.app (op ⊤) ∘ (cechCohomologyZeroIso F).inv := by
    have hnat :=
      TauCeti.Topology.cechCohomologyZeroIso_hom_naturality (F := F) (G := G) α
    have heq :
        (cechCohomology X (ModuleCat.{u} R) 0).map α.hom ≫ (cechCohomologyZeroIso G).inv =
          (cechCohomologyZeroIso F).inv ≫ α.hom.app (op ⊤) := by
      rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
    ext y
    exact ConcreteCategory.congr_hom heq y
  rw [zeroHypercoverCechH0Equiv_apply_coe,
    zeroHypercoverCechH0Equiv_apply_coe]
  have h1 := congr_fun hinv x
  dsimp only [Function.comp_apply] at h1
  rw [h1]
  exact (ConcreteCategory.congr_hom (α.hom.naturality (𝒰.f i).op)
    ((cechCohomologyZeroIso F).inv x)).symm

/-- **Canonical `0`-hypercover descent theorem for degree-`0` Čech cohomology.**
For a sheaf `F` of `R`-modules on `X` and any open `0`-hypercover `𝒰` of `⊤`, there exists a
unique equivalence between `(cechCohomology X (ModuleCat.{u} R) 0).obj F.obj` and
`ZeroHypercoverDescentData 𝒰 F` compatible with `cechCohomologyZeroIso` (realized by
`zeroHypercoverCechH0Equiv 𝒰 F`), satisfying inverse gluing evaluation and naturality in `F`. -/
theorem zeroHypercover_homEquiv_cechH0_descent {X : TopCat.{u}} {R : Type u} [Ring R]
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    (∃! e : ToType ((cechCohomology X (ModuleCat.{u} R) 0).obj F.obj) ≃
        ZeroHypercoverDescentData 𝒰 F,
      ∀ x i, (e x).1 i = F.obj.map (𝒰.f i).op ((cechCohomologyZeroIso F).inv x)) ∧
    (∀ s i,
      (zeroHypercoverCechH0Equiv 𝒰 F ((cechCohomologyZeroIso F).hom s)).1 i =
        F.obj.map (𝒰.f i).op s) ∧
    (∀ d i, F.obj.map (𝒰.f i).op
      ((cechCohomologyZeroIso F).inv ((zeroHypercoverCechH0Equiv 𝒰 F).symm d)) = d.1 i) ∧
    (∀ {G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)} (α : F ⟶ G) x i,
      (zeroHypercoverCechH0Equiv 𝒰 G
        ((cechCohomology X (ModuleCat.{u} R) 0).map α.hom x)).1 i =
      α.hom.app (op (𝒰.X i)) ((zeroHypercoverCechH0Equiv 𝒰 F x).1 i)) := by
  refine ⟨⟨zeroHypercoverCechH0Equiv 𝒰 F,
    zeroHypercoverCechH0Equiv_apply_coe 𝒰 F, fun e he ↦ ?_⟩,
    zeroHypercoverCechH0Equiv_cechZeroIso 𝒰 F,
    zeroHypercoverCechH0Equiv_symm_eval 𝒰 F,
    fun α x i ↦ zeroHypercoverCechH0Equiv_naturality 𝒰 α x i⟩
  exact Equiv.ext fun x ↦ ZeroHypercoverDescentData.ext fun i ↦
    (he x i).trans (zeroHypercoverCechH0Equiv_apply_coe 𝒰 F x i).symm

/-- On a representable sheaf `yoneda.obj V` over `Opens X`, the sheaf unique-gluing equivalence
`zeroHypercoverGlobalSectionsEquiv` coincides with subcanonical `0`-hypercover restriction. -/
theorem zeroHypercover_representable_gluing_eq_homEquiv {X : TopCat.{u}}
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (V : Opens X) :
    let F : Sheaf (Opens.grothendieckTopology X) (Type u) :=
      ⟨CategoryTheory.yoneda.obj V,
        (isSheaf_iff_isSheaf_of_type _ _).2
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
            (J := Opens.grothendieckTopology X) (CategoryTheory.yoneda.obj V))⟩
    ∀ (f : (⊤ : Opens X) ⟶ V),
      (zeroHypercoverGlobalSectionsEquiv 𝒰 F f).1 = fun i ↦ 𝒰.f i ≫ f := by
  intro F f
  funext i
  rw [zeroHypercoverGlobalSectionsEquiv_apply_coe]
  rfl

/-- Inverse gluing on `yoneda.obj V`: the inverse of `zeroHypercoverGlobalSectionsEquiv`
coincides with subcanonical `ZeroHypercover.glueMorphisms`. -/
theorem zeroHypercover_representable_symm_eq_glueMorphisms {X : TopCat.{u}}
    (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{w}
      (Opens.grothendieckTopology X).toPrecoverage ⊤)
    (V : Opens X) :
    let F : Sheaf (Opens.grothendieckTopology X) (Type u) :=
      ⟨CategoryTheory.yoneda.obj V,
        (isSheaf_iff_isSheaf_of_type _ _).2
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
            (J := Opens.grothendieckTopology X) (CategoryTheory.yoneda.obj V))⟩
    ∀ (d : ZeroHypercoverDescentData 𝒰 F),
      (zeroHypercoverGlobalSectionsEquiv 𝒰 F).symm d = 𝒰.glueMorphisms d.1 d.2 := by
  intro F d
  refine 𝒰.hom_ext fun i ↦ ?_
  have h1 : F.obj.map (𝒰.f i).op ((zeroHypercoverGlobalSectionsEquiv 𝒰 F).symm d) = d.1 i :=
    zeroHypercoverGlobalSectionsEquiv_symm_eval 𝒰 F d i
  change F.obj.map (𝒰.f i).op ((zeroHypercoverGlobalSectionsEquiv 𝒰 F).symm d) =
    𝒰.f i ≫ 𝒰.glueMorphisms d.1 d.2
  rw [h1, 𝒰.f_glueMorphisms]

end SubcanonicalHypercoverDescent

/-! ### 4. Trivial 2-Sheeted Cover Monodromy & Compact-Normal Cohomology Witness -/

section MonodromyAndCompactNormalWitnesses

private lemma compact_normal_path_locally_nontrivial_ulift_circle :
    ∃ (X : TopCat.{u}) (_ : CompactSpace X) (_ : NormalSpace X)
      (_ : PathConnectedSpace X) (_ : LocallyPathConnectedSpace X) (_ : Nontrivial X),
      Nonempty (X ≃ₜ AddCircle (1 : ℝ)) := by
  have : CompactSpace (ULift.{u, 0} (AddCircle (1 : ℝ))) :=
    (Homeomorph.ulift (X := AddCircle (1 : ℝ))).symm.compactSpace
  have : NormalSpace (ULift.{u, 0} (AddCircle (1 : ℝ))) :=
    (Homeomorph.ulift (X := AddCircle (1 : ℝ))).symm.normalSpace
  have : LocallyConvexSpace ℝ ℝ := NormedSpace.toLocallyConvexSpace' ℝ
  have : LocallyPathConnectedSpace (AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.isQuotientMap_mk
      (AddSubgroup.zmultiples (1 : ℝ))).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (ULift.{u, 0} (AddCircle (1 : ℝ))) :=
    (Homeomorph.ulift (X := AddCircle (1 : ℝ))).symm.locallyPathConnectedSpace
  have : PathConnectedSpace (ULift.{u, 0} (AddCircle (1 : ℝ))) :=
    (Homeomorph.ulift (X := AddCircle (1 : ℝ))).symm.surjective.pathConnectedSpace
      (Homeomorph.ulift (X := AddCircle (1 : ℝ))).symm.continuous
  have : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective 2).nontrivial
  have : Nontrivial (ULift.{u, 0} (AddCircle (1 : ℝ))) :=
    (Homeomorph.ulift (X := AddCircle (1 : ℝ))).symm.injective.nontrivial
  exact ⟨TopCat.of (ULift.{u, 0} (AddCircle (1 : ℝ))), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ⟨Homeomorph.ulift⟩⟩

/-- **Trivial `2`-sheeted circle cover monodromy witness.**
There exists a compact normal, path-connected, locally path-connected, nontrivial space `X`
(realized by a `u`-lifted unit circle `AddCircle (1 : ℝ)`) and a trivial `2`-sheeted covering
space `p : TauCeti.CoveringSpace X` (given by `Prod.fst : X × ULift (Fin 2) → X`, with global
sections constructed from `addCircleTrivialSectionZero` and `addCircleTrivialSectionOne`) such
that:
1. `p.proj` is not injective;
2. there are two distinct points in the fiber over a basepoint `x₀` both fixed by the monodromy
   functor `(monodromyFunctor X).obj p` under every loop at `x₀`;
3. `(monodromyFunctor X).obj p` is neither fiberwise pretransitive nor fiberwise transitive;
4. `p` admits two distinct continuous global sections over `X`. -/
theorem trivialTwoSheetCover_monodromy_witness :
    ∃ (X : TopCat.{u}) (_ : CompactSpace X) (_ : NormalSpace X)
      (_ : PathConnectedSpace X) (_ : LocallyPathConnectedSpace X) (_ : Nontrivial X)
      (p : TauCeti.CoveringSpace X) (x₀ : X),
      ¬ Function.Injective p.proj ∧
      (∃ e₀ e₁ : (p.proj ⁻¹' {x₀}), e₀ ≠ e₁ ∧
        ∀ γ : (FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀),
          ((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ e₀ = e₀ ∧
          ((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ e₁ = e₁) ∧
      ¬ TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive X
          ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) ∧
      ¬ TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X
          ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) ∧
      (∃ s₀ s₁ : C(X, (p : TopCat)), s₀ ≠ s₁ ∧
        (∀ x, p.proj (s₀ x) = x) ∧ (∀ x, p.proj (s₁ x) = x)) := by
  obtain ⟨X, hCpt, hNorm, hPC, hLPC, hNT, ⟨hX⟩⟩ :=
    compact_normal_path_locally_nontrivial_ulift_circle.{u}
  let F := ULift.{u, 0} (Fin 2)
  have : DiscreteTopology F := inferInstance
  let E := TopCat.of (X × F)
  let proj : E ⟶ X := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  have hcov : IsCoveringMap (proj : E → X) := isCoveringMap_prod_fst
  let p : TauCeti.CoveringSpace X := TauCeti.CoveringSpace.mk proj hcov
  let x₀ : X := hX.symm 0
  let e₀ : p.proj ⁻¹' {x₀} := ⟨(x₀, ULift.up 0), rfl⟩
  let e₁ : p.proj ⁻¹' {x₀} := ⟨(x₀, ULift.up 1), rfl⟩
  have he_ne : e₀ ≠ e₁ := by
    intro h
    have h1 : (0 : Fin 2) = 1 :=
      congrArg (fun z : p.proj ⁻¹' {x₀} ↦ z.1.2.down) h
    exact Fin.zero_ne_one h1
  let s₀ : C(X, (p : TopCat)) :=
    ⟨fun x ↦ (x, ULift.up (addCircleTrivialSectionZero (hX x)).2),
      continuous_id.prodMk (continuous_uliftUp.comp (continuous_snd.comp
        (addCircleTrivialSectionZero.continuous.comp hX.continuous)))⟩
  let s₁ : C(X, (p : TopCat)) :=
    ⟨fun x ↦ (x, ULift.up (addCircleTrivialSectionOne (hX x)).2),
      continuous_id.prodMk (continuous_uliftUp.comp (continuous_snd.comp
        (addCircleTrivialSectionOne.continuous.comp hX.continuous)))⟩
  have hs_ne : s₀ ≠ s₁ := by
    intro h
    have h0 : (s₀ x₀).2.down = (s₁ x₀).2.down :=
      congrArg (fun z : X × F ↦ z.2.down) (DFunLike.congr_fun h x₀)
    simp only [s₀, s₁, addCircleTrivialSectionZero_apply,
      addCircleTrivialSectionOne_apply] at h0
    exact Fin.zero_ne_one h0
  have hfix :
      ∀ γ : (FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀),
        ((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ e₀ = e₀ ∧
        ((TauCeti.CoveringSpace.monodromyFunctor X).obj p).map γ e₁ = e₁ := by
    intro γ
    have hperm : p.isCoveringMap_proj.monodromyPerm x₀ = 1 :=
      (p.isCoveringMap_proj.isGloballyTrivial_iff_monodromyPerm_eq_one x₀).1
        (isGloballyTrivial_prod_fst (X := X) (F := F))
    let g : FundamentalGroup X x₀ := FundamentalGroup.fromArrow γ
    have hg0 : p.isCoveringMap_proj.monodromy γ e₀ = e₀ := by
      have h1 : p.isCoveringMap_proj.monodromyPerm x₀ g e₀ = e₀ := by
        rw [hperm]; rfl
      rw [IsCoveringMap.coe_monodromyPerm] at h1
      exact h1
    have hg1 : p.isCoveringMap_proj.monodromy γ e₁ = e₁ := by
      have h1 : p.isCoveringMap_proj.monodromyPerm x₀ g e₁ = e₁ := by
        rw [hperm]; rfl
      rw [IsCoveringMap.coe_monodromyPerm] at h1
      exact h1
    exact ⟨hg0, hg1⟩
  have hnotPre :
      ¬ TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive X
          ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) := by
    intro hpre
    rw [TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive_iff] at hpre
    obtain ⟨γ, hγ⟩ := hpre (FundamentalGroupoid.mk x₀) e₀ e₁
    exact he_ne ((hfix γ).1.symm.trans hγ)
  have hnotTrans :
      ¬ TauCeti.FundamentalGroupoidAction.isFiberwiseTransitive X
          ((TauCeti.CoveringSpace.monodromyFunctor X).obj p) :=
    fun htrans ↦ hnotPre
      (TauCeti.FundamentalGroupoidAction.isFiberwisePretransitive_of_isFiberwiseTransitive htrans)
  refine ⟨X, hCpt, hNorm, hPC, hLPC, hNT, p, x₀, ?_, ⟨e₀, e₁, he_ne, hfix⟩,
    hnotPre, hnotTrans, ⟨s₀, s₁, hs_ne, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  intro hinj
  have h01 : (0 : Fin 2) = 1 :=
    congrArg (fun z : E ↦ z.2.down) (hinj (a₁ := (x₀, ULift.up 0)) (a₂ := (x₀, ULift.up 1)) rfl)
  exact Fin.zero_ne_one h01

/-- Concrete non-vacuity witness on a compact normal nontrivial space `X` (the `u`-lifted unit
circle `AddCircle (1 : ℝ)`), instantiating `openCoverZeroHypercover`, subcanonical
`ZeroHypercover.glueMorphisms`, `(Sheaf.Γ _ (ModuleCat.{u} R)).Additive`, and the closed-embedding
pushforward Čech–derived comparison `closedEmbeddingCechPushforwardNatIso`. -/
theorem compactNormal_hypercover_pushforward_witness :
    ∃ (X : TopCat.{u}) (_ : CompactSpace X) (_ : NormalSpace X) (_ : Nontrivial X)
      (𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{u}
        (Opens.grothendieckTopology X).toPrecoverage ⊤)
      (R : Type u) (_ : CommRing R)
      (_ : (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive),
      (𝒰.glueMorphisms 𝒰.f (fun _ _ ↦ pullback.condition) = 𝟙 ⊤) ∧
      ∀ (F : X.Sheaf (ModuleCat.{u} R)) (n : ℕ),
        IsIso ((closedEmbeddingCechPushforwardNatIso (𝟙 X) IsClosedEmbedding.id n).hom.app F) := by
  obtain ⟨X, hCpt, hNorm, _, _, hNT, _⟩ :=
    compact_normal_path_locally_nontrivial_ulift_circle.{u}
  let 𝒰 : CategoryTheory.Precoverage.ZeroHypercover.{u}
      (Opens.grothendieckTopology X).toPrecoverage ⊤ :=
    openCoverZeroHypercover (fun _ : PUnit.{u + 1} ↦ (⊤ : Opens X)) (by simp)
  let R := ULift.{u, 0} ℤ
  have : (Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive :=
    Functor.additive_of_preserves_binary_products _
  refine ⟨X, hCpt, hNorm, hNT, 𝒰, R, inferInstance, inferInstance,
    𝒰.hom_ext (fun i ↦ by rw [𝒰.f_glueMorphisms, Category.comp_id]), fun F n ↦ inferInstance⟩

end MonodromyAndCompactNormalWitnesses

end Topology.MonodromyCechDescentInterop
