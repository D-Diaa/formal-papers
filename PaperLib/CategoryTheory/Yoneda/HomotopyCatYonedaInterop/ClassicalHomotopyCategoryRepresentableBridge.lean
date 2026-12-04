module

public import PaperLib.AlgebraicTopology.Homotopy.ClassicalHomotopyCat
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.UnitInterval
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.Contractible

/-!
# Yoneda Representability and Invariant Factorization on `TopCat.HomotopyCat`

This module bridges the classical homotopy category `TopCat.HomotopyCat` with Yoneda
representability, homotopy-invariant contravariant functors (including singular cohomology), and
Seifert--van Kampen witnesses on compact contractible spaces under standard Lean axioms.

## Main declarations

- `homotopyCatFactorOp`, `homotopyCatFactorOp_comp`, `homotopyCatFactorOp_unique`,
  `homotopyCatFactorOpNatTrans`: universal factorization of homotopy-invariant contravariant
  functors `TopCatᵒᵖ ⥤ D` and natural transformations through `TopCat.HomotopyCat.quotient.op`.
- `homotopyCat_quotient_yoneda_invariance`: Yoneda naturality and homotopy invariance across
  `TopCat.HomotopyCat.quotient` for `yoneda` and `uliftYoneda`.
- `homotopyCatRepresentableNatIsoMapSSetPiZero`: natural isomorphism identifying
  `TopCat.HomotopyCat.quotient.op ⋙ yoneda.obj (TopCat.HomotopyCat.quotient.obj Z)` with the
  functor `X ↦ SSet.π₀ (TopCat.mapSSet X Z)`.
- `homotopyCatSingularCohomologyFunctor`, `homotopyCat_singularCohomology_factor`: factorization of
  `TauCeti.singularCohomologyFunctor` through `TopCat.HomotopyCat`, homotopy-equivalence
  isomorphisms, and evaluation at the terminal object `PUnit`.
- `isIso_homotopyCat_quotient_of_contractibleSpace`: every contractible space is terminal in
  `TopCat.HomotopyCat`, so every functor factoring through `TopCat.HomotopyCat` identifies it
  with `PUnit`.
- `compactContractible_vanKampen_witness`: concrete compact Hausdorff nontrivial contractible
  witness on `ULift unitInterval` exhibiting open-cover van Kampen simple connectedness,
  terminal status in `TopCat.HomotopyCat`, and vanishing of positive-degree singular cohomology,
  together with an `H⁰` separation witness for `PUnit → Bool`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Monoid.Coprod Simplicial

namespace AlgebraicTopology.VanKampenCompactSuppInterop

universe u v

/-! ### 1. Factoring Homotopy-Invariant Contravariant Functors through `TopCat.HomotopyCat` -/

section FactorOp

/-- Universal factorization of a homotopy-invariant contravariant functor `F : TopCat.{u}ᵒᵖ ⥤ D`
through `TopCat.HomotopyCat.quotient.{u}.op`. -/
@[expose] def homotopyCatFactorOp {D : Type*} [Category* D] (F : TopCat.{u}ᵒᵖ ⥤ D)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op) :
    TopCat.HomotopyCat.{u}ᵒᵖ ⥤ D where
  obj A := F.obj (op A.unop.as)
  map {A B} α :=
    Quot.liftOn α.unop (fun f ↦ F.map f.op) <| by
      rintro f₁ f₂ ⟨_, _, g₁, m₁, m₂, g₂, h⟩
      simp only [op_comp, Functor.map_comp]
      rw [hF h]
  map_id A := F.map_id (op A.unop.as)
  map_comp {A B C} α β := by
    obtain ⟨f, hf⟩ := TopCat.HomotopyCat.quotient.map_surjective α.unop
    obtain ⟨g, hg⟩ := TopCat.HomotopyCat.quotient.map_surjective β.unop
    have hα : α = (TopCat.HomotopyCat.quotient.map f).op := congrArg Quiver.Hom.op hf.symm
    have hβ : β = (TopCat.HomotopyCat.quotient.map g).op := congrArg Quiver.Hom.op hg.symm
    subst hα
    subst hβ
    change F.map (g ≫ f).op = F.map f.op ≫ F.map g.op
    rw [op_comp, F.map_comp]

@[simp]
theorem homotopyCatFactorOp_obj {D : Type*} [Category* D] (F : TopCat.{u}ᵒᵖ ⥤ D)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    (X : TopCat.{u}) :
    (homotopyCatFactorOp F hF).obj (op (TopCat.HomotopyCat.quotient.obj X)) = F.obj (op X) :=
  rfl

@[simp]
theorem homotopyCatFactorOp_map {D : Type*} [Category* D] (F : TopCat.{u}ᵒᵖ ⥤ D)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (homotopyCatFactorOp F hF).map (TopCat.HomotopyCat.quotient.map f).op = F.map f.op :=
  rfl

/-- Precomposing `homotopyCatFactorOp F hF` with `TopCat.HomotopyCat.quotient.op` recovers `F`
definitionally. -/
theorem homotopyCatFactorOp_comp {D : Type*} [Category* D] (F : TopCat.{u}ᵒᵖ ⥤ D)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op) :
    TopCat.HomotopyCat.quotient.{u}.op ⋙ homotopyCatFactorOp F hF = F :=
  rfl

/-- Uniqueness of the factorization `homotopyCatFactorOp F hF`. -/
theorem homotopyCatFactorOp_unique {D : Type*} [Category* D] (F : TopCat.{u}ᵒᵖ ⥤ D)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    (G : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ D)
    (hG : TopCat.HomotopyCat.quotient.{u}.op ⋙ G = F) :
    G = homotopyCatFactorOp F hF := by
  subst hG
  fapply Functor.hext
  · intro A
    rfl
  · intro A B α
    obtain ⟨f, hf⟩ := TopCat.HomotopyCat.quotient.map_surjective α.unop
    have hα : α = (TopCat.HomotopyCat.quotient.map f).op := congrArg Quiver.Hom.op hf.symm
    subst hα
    exact heq_of_eq rfl

/-- Whiskering on the left by `TopCat.HomotopyCat.quotient.op` is injective on functors. -/
theorem homotopyCatFactorOp_unique' {D : Type*} [Category* D]
    {G₁ G₂ : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ D}
    (h : TopCat.HomotopyCat.quotient.{u}.op ⋙ G₁ =
      TopCat.HomotopyCat.quotient.{u}.op ⋙ G₂) :
    G₁ = G₂ := by
  have hinv : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y}, TopCat.homotopicRel f g →
      (TopCat.HomotopyCat.quotient.{u}.op ⋙ G₂).map f.op =
        (TopCat.HomotopyCat.quotient.{u}.op ⋙ G₂).map g.op := by
    intro X Y f g hfg
    dsimp
    rw [(TopCat.HomotopyCat.quotient_map_eq_iff f g).2 (TopCat.homotopicRel_iff.1 hfg)]
  exact (homotopyCatFactorOp_unique _ hinv G₁ h).trans
    (homotopyCatFactorOp_unique _ hinv G₂ rfl).symm

/-- Natural transformations between homotopy-invariant contravariant functors lift across
`TopCat.HomotopyCat.quotient.op`. -/
@[expose] def homotopyCatFactorOpNatTrans {D : Type*} [Category* D]
    {F₁ F₂ : TopCat.{u}ᵒᵖ ⥤ D}
    {hF₁ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₁.map f.op = F₁.map g.op}
    {hF₂ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₂.map f.op = F₂.map g.op}
    (η : F₁ ⟶ F₂) :
    homotopyCatFactorOp F₁ hF₁ ⟶ homotopyCatFactorOp F₂ hF₂ where
  app A := η.app (op A.unop.as)
  naturality A B α := by
    obtain ⟨f, hf⟩ := TopCat.HomotopyCat.quotient.map_surjective α.unop
    have hα : α = (TopCat.HomotopyCat.quotient.map f).op := congrArg Quiver.Hom.op hf.symm
    subst hα
    exact η.naturality f.op

@[simp]
theorem homotopyCatFactorOpNatTrans_app {D : Type*} [Category* D]
    {F₁ F₂ : TopCat.{u}ᵒᵖ ⥤ D}
    {hF₁ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₁.map f.op = F₁.map g.op}
    {hF₂ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₂.map f.op = F₂.map g.op}
    (η : F₁ ⟶ F₂) (X : TopCat.{u}) :
    (homotopyCatFactorOpNatTrans (hF₁ := hF₁) (hF₂ := hF₂) η).app
      (op (TopCat.HomotopyCat.quotient.obj X)) = η.app (op X) :=
  rfl

/-- Whiskering `homotopyCatFactorOpNatTrans η` by `TopCat.HomotopyCat.quotient.op` recovers `η`. -/
theorem homotopyCatFactorOpNatTrans_whiskerLeft {D : Type*} [Category* D]
    {F₁ F₂ : TopCat.{u}ᵒᵖ ⥤ D}
    {hF₁ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₁.map f.op = F₁.map g.op}
    {hF₂ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₂.map f.op = F₂.map g.op}
    (η : F₁ ⟶ F₂) :
    Functor.whiskerLeft TopCat.HomotopyCat.quotient.{u}.op
      (homotopyCatFactorOpNatTrans (hF₁ := hF₁) (hF₂ := hF₂) η) = η :=
  rfl

/-- Uniqueness of natural transformations out of functors on `TopCat.HomotopyCatᵒᵖ` via
whiskering by `TopCat.HomotopyCat.quotient.op`. -/
theorem homotopyCatFactorOpNatTrans_ext {D : Type*} [Category* D]
    {G₁ G₂ : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ D} (τ₁ τ₂ : G₁ ⟶ G₂)
    (h : Functor.whiskerLeft TopCat.HomotopyCat.quotient.{u}.op τ₁ =
      Functor.whiskerLeft TopCat.HomotopyCat.quotient.{u}.op τ₂) :
    τ₁ = τ₂ := by
  ext A
  exact congrArg (fun τ ↦ τ.app (op A.unop.as)) h

/-- A natural transformation between factored functors whose whiskering equals `η` is
`homotopyCatFactorOpNatTrans η`. -/
theorem homotopyCatFactorOpNatTrans_unique {D : Type*} [Category* D]
    {F₁ F₂ : TopCat.{u}ᵒᵖ ⥤ D}
    {hF₁ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₁.map f.op = F₁.map g.op}
    {hF₂ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₂.map f.op = F₂.map g.op}
    (η : F₁ ⟶ F₂) (τ : homotopyCatFactorOp F₁ hF₁ ⟶ homotopyCatFactorOp F₂ hF₂)
    (hτ : Functor.whiskerLeft TopCat.HomotopyCat.quotient.{u}.op τ = η) :
    τ = homotopyCatFactorOpNatTrans (hF₁ := hF₁) (hF₂ := hF₂) η :=
  homotopyCatFactorOpNatTrans_ext τ _ hτ

/-- Whiskering on the left by `TopCat.HomotopyCat.quotient.{u}.op` is fully faithful. -/
@[expose] def homotopyCatWhiskeringLeftOpFullyFaithful (D : Type*) [Category* D] :
    ((Functor.whiskeringLeft TopCat.{u}ᵒᵖ TopCat.HomotopyCat.{u}ᵒᵖ D).obj
      TopCat.HomotopyCat.quotient.{u}.op).FullyFaithful where
  preimage {G₁ G₂} η :=
    { app := fun A ↦ η.app (op A.unop.as)
      naturality := fun A B α ↦ by
        obtain ⟨f, hf⟩ := TopCat.HomotopyCat.quotient.map_surjective α.unop
        have hα : α = (TopCat.HomotopyCat.quotient.map f).op := congrArg Quiver.Hom.op hf.symm
        subst hα
        exact η.naturality f.op }
  map_preimage _ := rfl
  preimage_map _ := homotopyCatFactorOpNatTrans_ext _ _ rfl

/-- Lifting a natural isomorphism between homotopy-invariant contravariant functors to
`TopCat.HomotopyCatᵒᵖ`. -/
@[expose] def homotopyCatFactorOpNatIso {D : Type*} [Category* D]
    {F₁ F₂ : TopCat.{u}ᵒᵖ ⥤ D}
    {hF₁ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₁.map f.op = F₁.map g.op}
    {hF₂ : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F₂.map f.op = F₂.map g.op}
    (e : F₁ ≅ F₂) :
    homotopyCatFactorOp F₁ hF₁ ≅ homotopyCatFactorOp F₂ hF₂ where
  hom := homotopyCatFactorOpNatTrans e.hom
  inv := homotopyCatFactorOpNatTrans e.inv
  hom_inv_id := by
    ext A
    exact congrArg (fun τ ↦ τ.app (op A.unop.as)) e.hom_inv_id
  inv_hom_id := by
    ext A
    exact congrArg (fun τ ↦ τ.app (op A.unop.as)) e.inv_hom_id

end FactorOp

/-! ### 2. Yoneda Representability and Naturality on `TopCat.HomotopyCat` -/

section YonedaRepresentability

/-- Precomposing any contravariant functor on `TopCat.HomotopyCat` with
`TopCat.HomotopyCat.quotient.op` yields a homotopy-invariant functor on `TopCat`. -/
theorem homotopyCat_quotient_comp_homotopyInvariant {D : Type*} [Category* D]
    (G : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ D) {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : TopCat.homotopicRel f g) :
    (TopCat.HomotopyCat.quotient.{u}.op ⋙ G).map f.op =
      (TopCat.HomotopyCat.quotient.{u}.op ⋙ G).map g.op := by
  dsimp
  rw [(TopCat.HomotopyCat.quotient_map_eq_iff f g).2 (TopCat.homotopicRel_iff.1 h)]

/-- Homotopic continuous maps induce equal Yoneda morphisms in `TopCat.HomotopyCat`. -/
theorem yoneda_map_quotient_eq_of_homotopicRel {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : TopCat.homotopicRel f g) :
    yoneda.map (TopCat.HomotopyCat.quotient.map f) =
      yoneda.map (TopCat.HomotopyCat.quotient.map g) := by
  rw [(TopCat.HomotopyCat.quotient_map_eq_iff f g).2 (TopCat.homotopicRel_iff.1 h)]

/-- Homotopic continuous maps induce equal universe-lifted Yoneda morphisms in
`TopCat.HomotopyCat`. -/
theorem uliftYoneda_map_quotient_eq_of_homotopicRel {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : TopCat.homotopicRel f g) :
    uliftYoneda.{v}.map (TopCat.HomotopyCat.quotient.map f) =
      uliftYoneda.{v}.map (TopCat.HomotopyCat.quotient.map g) := by
  rw [(TopCat.HomotopyCat.quotient_map_eq_iff f g).2 (TopCat.homotopicRel_iff.1 h)]

/-- Yoneda equivalence on `TopCat.HomotopyCat` for any functor
`G : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ Type v` via universe lifting. -/
@[expose] def homotopyCatUliftYonedaEquiv (G : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ Type v)
    (Y : TopCat.{u}) :
    (uliftYoneda.{v}.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶ G ⋙ uliftFunctor.{u}) ≃
      G.obj (op (TopCat.HomotopyCat.quotient.obj Y)) :=
  uliftYonedaEquiv.trans Equiv.ulift

/-- Yoneda equivalence identifying `Hom(yoneda.obj (quotient.obj Y), homotopyCatFactorOp F hF)`
with `F.obj (op Y)`. -/
@[expose] def homotopyCatFactorOpYonedaEquiv (F : TopCat.{u}ᵒᵖ ⥤ Type u)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    (Y : TopCat.{u}) :
    (yoneda.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶ homotopyCatFactorOp F hF) ≃
      F.obj (op Y) :=
  yonedaEquiv

/-- Naturality in `Y : TopCat.{u}ᵒᵖ` of `homotopyCatFactorOpYonedaEquiv`. -/
theorem homotopyCatFactorOpYonedaEquiv_naturality (F : TopCat.{u}ᵒᵖ ⥤ Type u)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    {X Y : TopCat.{u}} (k : X ⟶ Y)
    (α : yoneda.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶ homotopyCatFactorOp F hF) :
    F.map k.op (homotopyCatFactorOpYonedaEquiv F hF Y α) =
      homotopyCatFactorOpYonedaEquiv F hF X
        (yoneda.map (TopCat.HomotopyCat.quotient.map k) ≫ α) :=
  yonedaEquiv_naturality α (TopCat.HomotopyCat.quotient.map k)

/-- Natural isomorphism over `TopCat.{u}ᵒᵖ` representing `F` via `homotopyCatFactorOp F hF` and
the Yoneda embedding on `TopCat.HomotopyCat`. -/
@[expose] def homotopyCatFactorOpYonedaNatIso (F : TopCat.{u}ᵒᵖ ⥤ Type u)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op) :
    TopCat.HomotopyCat.quotient.{u}.op ⋙ yoneda.op ⋙ yoneda.obj (homotopyCatFactorOp F hF) ≅
      F ⋙ uliftFunctor.{u + 1} :=
  Functor.isoWhiskerLeft TopCat.HomotopyCat.quotient.{u}.op
    (yonedaOpCompYonedaObj (homotopyCatFactorOp F hF))

/-- Universe-lifted Yoneda equivalence for an arbitrary homotopy-invariant functor
`F : TopCat.{u}ᵒᵖ ⥤ Type v`. -/
@[expose] def homotopyCatFactorOpUliftYonedaEquiv (F : TopCat.{u}ᵒᵖ ⥤ Type v)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    (Y : TopCat.{u}) :
    (uliftYoneda.{v}.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶
        homotopyCatFactorOp (F ⋙ uliftFunctor.{u})
          (fun h ↦ by dsimp; rw [hF h])) ≃
      F.obj (op Y) :=
  uliftYonedaEquiv.trans Equiv.ulift

/-- Naturality of `homotopyCatFactorOpUliftYonedaEquiv` in `Y : TopCat.{u}ᵒᵖ`. -/
theorem homotopyCatFactorOpUliftYonedaEquiv_naturality (F : TopCat.{u}ᵒᵖ ⥤ Type v)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    {X Y : TopCat.{u}} (k : X ⟶ Y)
    (α : uliftYoneda.{v}.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶
      homotopyCatFactorOp (F ⋙ uliftFunctor.{u}) (fun h ↦ by dsimp; rw [hF h])) :
    F.map k.op (homotopyCatFactorOpUliftYonedaEquiv F hF Y α) =
      homotopyCatFactorOpUliftYonedaEquiv F hF X
        (uliftYoneda.{v}.map (TopCat.HomotopyCat.quotient.map k) ≫ α) := by
  have hnat := uliftYonedaEquiv_naturality.{v} α (TopCat.HomotopyCat.quotient.map k).op
  exact congrArg ULift.down hnat

/-- Core Yoneda naturality and homotopy invariance theorem across `TopCat.HomotopyCat.quotient`:
precomposition along `quotient.op` renders every presheaf on `TopCat.HomotopyCat` homotopy
invariant, `yoneda` and `uliftYoneda` evaluate identically along homotopic maps, and every
homotopy-invariant contravariant functor `F` is naturally Yoneda-evaluated via
`homotopyCatFactorOp F hF` both in universe `u` and via `uliftYoneda` in arbitrary universe `v`.
-/
theorem homotopyCat_quotient_yoneda_invariance :
    (∀ (G : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ Type v) {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g →
        (TopCat.HomotopyCat.quotient.{u}.op ⋙ G).map f.op =
          (TopCat.HomotopyCat.quotient.{u}.op ⋙ G).map g.op ∧
        yoneda.map (TopCat.HomotopyCat.quotient.map f) =
          yoneda.map (TopCat.HomotopyCat.quotient.map g) ∧
        uliftYoneda.{v}.map (TopCat.HomotopyCat.quotient.map f) =
          uliftYoneda.{v}.map (TopCat.HomotopyCat.quotient.map g) ∧
        (∀ α : uliftYoneda.{v}.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶ G ⋙ uliftFunctor.{u},
          α.app (op (TopCat.HomotopyCat.quotient.obj X))
              (ULift.up (TopCat.HomotopyCat.quotient.map f)) =
            α.app (op (TopCat.HomotopyCat.quotient.obj X))
              (ULift.up (TopCat.HomotopyCat.quotient.map g)) ∧
          G.map (TopCat.HomotopyCat.quotient.map f).op (homotopyCatUliftYonedaEquiv G Y α) =
            G.map (TopCat.HomotopyCat.quotient.map g).op (homotopyCatUliftYonedaEquiv G Y α) ∧
          homotopyCatUliftYonedaEquiv G X
            (uliftYoneda.{v}.map (TopCat.HomotopyCat.quotient.map f) ≫ α) =
            homotopyCatUliftYonedaEquiv G X
              (uliftYoneda.{v}.map (TopCat.HomotopyCat.quotient.map g) ≫ α))) ∧
    (∀ (G : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ Type u) {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g →
        ∀ α : yoneda.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶ G,
          α.app (op (TopCat.HomotopyCat.quotient.obj X)) (TopCat.HomotopyCat.quotient.map f) =
            α.app (op (TopCat.HomotopyCat.quotient.obj X)) (TopCat.HomotopyCat.quotient.map g) ∧
          G.map (TopCat.HomotopyCat.quotient.map f).op (yonedaEquiv α) =
            G.map (TopCat.HomotopyCat.quotient.map g).op (yonedaEquiv α) ∧
          yonedaEquiv (yoneda.map (TopCat.HomotopyCat.quotient.map f) ≫ α) =
            yonedaEquiv (yoneda.map (TopCat.HomotopyCat.quotient.map g) ≫ α)) ∧
    (∀ (F : TopCat.{u}ᵒᵖ ⥤ Type u)
      (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
        TopCat.homotopicRel f g → F.map f.op = F.map g.op)
      {X Y : TopCat.{u}} (k : X ⟶ Y)
      (α : yoneda.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶ homotopyCatFactorOp F hF),
      F.map k.op (homotopyCatFactorOpYonedaEquiv F hF Y α) =
        homotopyCatFactorOpYonedaEquiv F hF X
          (yoneda.map (TopCat.HomotopyCat.quotient.map k) ≫ α)) ∧
    (∀ (F : TopCat.{u}ᵒᵖ ⥤ Type v)
      (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
        TopCat.homotopicRel f g → F.map f.op = F.map g.op)
      {X Y : TopCat.{u}} (k : X ⟶ Y)
      (α : uliftYoneda.{v}.obj (TopCat.HomotopyCat.quotient.obj Y) ⟶
        homotopyCatFactorOp (F ⋙ uliftFunctor.{u}) (fun h ↦ by dsimp; rw [hF h])),
      F.map k.op (homotopyCatFactorOpUliftYonedaEquiv F hF Y α) =
        homotopyCatFactorOpUliftYonedaEquiv F hF X
          (uliftYoneda.{v}.map (TopCat.HomotopyCat.quotient.map k) ≫ α)) := by
  refine ⟨fun G X Y f g hfg ↦ ?_, fun G X Y f g hfg α ↦ ?_, ?_, ?_⟩
  · have hq : TopCat.HomotopyCat.quotient.map f = TopCat.HomotopyCat.quotient.map g :=
      (TopCat.HomotopyCat.quotient_map_eq_iff f g).2 (TopCat.homotopicRel_iff.1 hfg)
    refine ⟨homotopyCat_quotient_comp_homotopyInvariant G hfg,
      yoneda_map_quotient_eq_of_homotopicRel hfg,
      uliftYoneda_map_quotient_eq_of_homotopicRel hfg, fun α ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [hq]
    · rw [hq]
    · rw [hq]
  · have hq : TopCat.HomotopyCat.quotient.map f = TopCat.HomotopyCat.quotient.map g :=
      (TopCat.HomotopyCat.quotient_map_eq_iff f g).2 (TopCat.homotopicRel_iff.1 hfg)
    exact ⟨by rw [hq], by rw [hq], by rw [hq]⟩
  · exact fun F hF X Y k α ↦ homotopyCatFactorOpYonedaEquiv_naturality F hF k α
  · exact fun F hF X Y k α ↦ homotopyCatFactorOpUliftYonedaEquiv_naturality F hF k α

/-- Contravariant functor sending `X : TopCat.{u}ᵒᵖ` to `SSet.π₀ (TopCat.mapSSet X.unop Z)`
via `SSet.mapπ₀ (TopCat.mapSSetPre f.unop Z)`. -/
@[expose] def mapSSetPiZeroFunctor (Z : TopCat.{u}) : TopCat.{u}ᵒᵖ ⥤ Type u where
  obj X := SSet.π₀ (TopCat.mapSSet X.unop Z)
  map f := TypeCat.ofHom (SSet.mapπ₀ (TopCat.mapSSetPre f.unop Z))
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro c
    change SSet.mapπ₀ (TopCat.mapSSetPre (𝟙 X.unop) Z) c = c
    rw [TopCat.mapSSetPre_id, SSet.mapπ₀_id_apply]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro c
    change SSet.mapπ₀ (TopCat.mapSSetPre (g.unop ≫ f.unop) Z) c =
      SSet.mapπ₀ (TopCat.mapSSetPre g.unop Z) (SSet.mapπ₀ (TopCat.mapSSetPre f.unop Z) c)
    rw [TopCat.mapSSetPre_comp, SSet.mapπ₀_comp_apply]

@[simp]
theorem mapSSetPiZeroFunctor_obj (Z : TopCat.{u}) (X : TopCat.{u}ᵒᵖ) :
    (mapSSetPiZeroFunctor Z).obj X = SSet.π₀ (TopCat.mapSSet X.unop Z) :=
  rfl

/-- Pointwise evaluation of `(mapSSetPiZeroFunctor Z).map f`. -/
theorem mapSSetPiZeroFunctor_map_apply (Z : TopCat.{u}) {X Y : TopCat.{u}ᵒᵖ} (f : X ⟶ Y)
    (c : SSet.π₀ (TopCat.mapSSet X.unop Z)) :
    (mapSSetPiZeroFunctor Z).map f c = SSet.mapπ₀ (TopCat.mapSSetPre f.unop Z) c :=
  rfl

/-- Natural isomorphism identifying `TopCat.HomotopyCat.quotient.op ⋙ yoneda.obj (quotient.obj Z)`
with `mapSSetPiZeroFunctor Z`, showing that `[-, Z]` on `TopCat` is represented in
`TopCat.HomotopyCat` by `quotient.obj Z`. -/
@[expose] def homotopyCatRepresentableNatIsoMapSSetPiZero (Z : TopCat.{u}) :
    TopCat.HomotopyCat.quotient.{u}.op ⋙ yoneda.obj (TopCat.HomotopyCat.quotient.obj Z) ≅
      mapSSetPiZeroFunctor Z :=
  NatIso.ofComponents
    (fun X ↦ (TopCat.mapSSetPiZeroEquivHomotopyCat X.unop Z).symm.toIso)
    fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext
      intro α
      apply (TopCat.mapSSetPiZeroEquivHomotopyCat Y.unop Z).injective
      change TopCat.mapSSetPiZeroEquivHomotopyCat Y.unop Z
          ((TopCat.mapSSetPiZeroEquivHomotopyCat Y.unop Z).symm
            (TopCat.HomotopyCat.quotient.map f.unop ≫ α)) =
        TopCat.mapSSetPiZeroEquivHomotopyCat Y.unop Z
          (SSet.mapπ₀ (TopCat.mapSSetPre f.unop Z)
            ((TopCat.mapSSetPiZeroEquivHomotopyCat X.unop Z).symm α))
      rw [Equiv.apply_symm_apply, TopCat.mapSSetPiZeroEquivHomotopyCat_mapπ₀_pre,
        Equiv.apply_symm_apply]

/-- Forward component formula for `homotopyCatRepresentableNatIsoMapSSetPiZero`. -/
theorem homotopyCatRepresentableNatIsoMapSSetPiZero_hom_app_apply (Z : TopCat.{u})
    (X : TopCat.{u}ᵒᵖ)
    (α : TopCat.HomotopyCat.quotient.obj X.unop ⟶ TopCat.HomotopyCat.quotient.obj Z) :
    (homotopyCatRepresentableNatIsoMapSSetPiZero Z).hom.app X α =
      (TopCat.mapSSetPiZeroEquivHomotopyCat X.unop Z).symm α :=
  rfl

/-- Inverse component formula for `homotopyCatRepresentableNatIsoMapSSetPiZero`. -/
theorem homotopyCatRepresentableNatIsoMapSSetPiZero_inv_app_apply (Z : TopCat.{u})
    (X : TopCat.{u}ᵒᵖ) (c : SSet.π₀ (TopCat.mapSSet X.unop Z)) :
    (homotopyCatRepresentableNatIsoMapSSetPiZero Z).inv.app X c =
      TopCat.mapSSetPiZeroEquivHomotopyCat X.unop Z c :=
  rfl

/-- `mapSSetPiZeroFunctor Z` is homotopy-invariant on `TopCat`. -/
theorem mapSSetPiZeroFunctor_homotopyInvariant (Z : TopCat.{u}) {X Y : TopCat.{u}}
    {f g : X ⟶ Y} (h : TopCat.homotopicRel f g) :
    (mapSSetPiZeroFunctor Z).map f.op = (mapSSetPiZeroFunctor Z).map g.op := by
  have hnat := (homotopyCatRepresentableNatIsoMapSSetPiZero Z).hom.naturality f.op
  have hnat' := (homotopyCatRepresentableNatIsoMapSSetPiZero Z).hom.naturality g.op
  have heq : (TopCat.HomotopyCat.quotient.{u}.op ⋙
      yoneda.obj (TopCat.HomotopyCat.quotient.obj Z)).map f.op =
      (TopCat.HomotopyCat.quotient.{u}.op ⋙
        yoneda.obj (TopCat.HomotopyCat.quotient.obj Z)).map g.op :=
    homotopyCat_quotient_comp_homotopyInvariant _ h
  rw [← cancel_epi ((homotopyCatRepresentableNatIsoMapSSetPiZero Z).hom.app (op Y)),
    ← hnat, heq, hnat']

/-- `homotopyCatFactorOp (mapSSetPiZeroFunctor Z) _` is naturally isomorphic to
`yoneda.obj (TopCat.HomotopyCat.quotient.obj Z)` in `TopCat.HomotopyCat.{u}ᵒᵖ ⥤ Type u`. -/
def homotopyCatFactorMapSSetPiZeroIso (Z : TopCat.{u}) :
    yoneda.obj (TopCat.HomotopyCat.quotient.obj Z) ≅
      homotopyCatFactorOp (mapSSetPiZeroFunctor Z) (mapSSetPiZeroFunctor_homotopyInvariant Z) :=
  (homotopyCatWhiskeringLeftOpFullyFaithful (Type u)).preimageIso
    (homotopyCatRepresentableNatIsoMapSSetPiZero Z)

/-- The factored functor `X ↦ π₀(Map(X, Z))` on `TopCat.HomotopyCat` is represented by
`TopCat.HomotopyCat.quotient.obj Z`. -/
def homotopyCatFactorMapSSetPiZeroRepresentableBy (Z : TopCat.{u}) :
    (homotopyCatFactorOp (mapSSetPiZeroFunctor Z)
        (mapSSetPiZeroFunctor_homotopyInvariant Z)).RepresentableBy
      (TopCat.HomotopyCat.quotient.obj Z) :=
  Functor.representableByEquiv.symm (homotopyCatFactorMapSSetPiZeroIso Z)

end YonedaRepresentability

/-! ### 3. Factorization of Singular Cohomology through `TopCat.HomotopyCat` -/

section SingularCohomologyFactor

/-- Singular cohomology in degree `n` factored through `TopCat.HomotopyCat.{u}ᵒᵖ`. -/
@[expose] def homotopyCatSingularCohomologyFunctor
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    TopCat.HomotopyCat.{u}ᵒᵖ ⥤ ModuleCat.{v} k :=
  homotopyCatFactorOp (TauCeti.singularCohomologyFunctor R k M n) fun {X Y f g} h ↦ by
    obtain ⟨H⟩ := TopCat.homotopicRel_iff.1 h
    exact TopCat.Homotopy.congr_singularCohomologyMap H R k M n

@[simp]
theorem homotopyCatSingularCohomologyFunctor_obj
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) (X : TopCat.{u}) :
    (homotopyCatSingularCohomologyFunctor R k M n).obj
      (op (TopCat.HomotopyCat.quotient.obj X)) = X.singularCohomology R k M n :=
  rfl

@[simp]
theorem homotopyCatSingularCohomologyFunctor_map
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (homotopyCatSingularCohomologyFunctor R k M n).map
      (TopCat.HomotopyCat.quotient.map f).op =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n :=
  rfl

/-- `TauCeti.singularCohomologyFunctor R k M n` factors definitionally through
`TopCat.HomotopyCat.quotient.op` via `homotopyCatSingularCohomologyFunctor R k M n`. -/
theorem homotopyCat_singularCohomology_factor
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    TopCat.HomotopyCat.quotient.{u}.op ⋙ homotopyCatSingularCohomologyFunctor R k M n =
      TauCeti.singularCohomologyFunctor R k M n :=
  rfl

/-- Uniqueness of the factorization of singular cohomology through `TopCat.HomotopyCat.quotient.op`.
-/
theorem homotopyCatSingularCohomologyFunctor_unique
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    (G : TopCat.HomotopyCat.{u}ᵒᵖ ⥤ ModuleCat.{v} k)
    (hG : TopCat.HomotopyCat.quotient.{u}.op ⋙ G = TauCeti.singularCohomologyFunctor R k M n) :
    G = homotopyCatSingularCohomologyFunctor R k M n :=
  homotopyCatFactorOp_unique _ _ G hG

private def homotopyCatIsoOfHomotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    TopCat.HomotopyCat.quotient.obj (TopCat.of X) ≅
      TopCat.HomotopyCat.quotient.obj (TopCat.of Y) where
  hom := TopCat.HomotopyCat.quotient.map (TopCat.ofHom e.toFun)
  inv := TopCat.HomotopyCat.quotient.map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← TopCat.HomotopyCat.quotient.map_comp, ← TopCat.HomotopyCat.quotient.map_id,
      TopCat.HomotopyCat.quotient_map_eq_iff]
    exact e.left_inv
  inv_hom_id := by
    rw [← TopCat.HomotopyCat.quotient.map_comp, ← TopCat.HomotopyCat.quotient.map_id,
      TopCat.HomotopyCat.quotient_map_eq_iff]
    exact e.right_inv

/-- A homotopy equivalence induces an isomorphism in `TopCat.HomotopyCat`. -/
theorem isIso_homotopyCat_quotient_map_of_homotopyEquiv {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    IsIso (TopCat.HomotopyCat.quotient.map (TopCat.ofHom e.toFun)) :=
  (homotopyCatIsoOfHomotopyEquiv e).isIso_hom

/-- Any map becoming an isomorphism in `TopCat.HomotopyCat` induces an isomorphism on singular
cohomology. -/
theorem isIso_singularCohomologyMap_of_isIso_homotopyCat
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : IsIso (TopCat.HomotopyCat.quotient.map f)) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n) := by
  have h1 : IsIso ((homotopyCatSingularCohomologyFunctor R k M n).map
      (TopCat.HomotopyCat.quotient.map f).op) := inferInstance
  rwa [homotopyCatSingularCohomologyFunctor_map] at h1

/-- Any terminal object in `TopCat.HomotopyCat` is isomorphic to
`TopCat.HomotopyCat.quotient.obj (TopCat.of PUnit.{u + 1})`, so
`homotopyCatSingularCohomologyFunctor` evaluates to the cohomology of a point. -/
def homotopyCatSingularCohomologyFunctorTerminalIso
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ)
    {T : TopCat.HomotopyCat.{u}} (hT : IsTerminal T) :
    (homotopyCatSingularCohomologyFunctor R k M n).obj (op T) ≅
      (TopCat.of PUnit.{u + 1}).singularCohomology R k M n :=
  ((homotopyCatSingularCohomologyFunctor R k M n).mapIso
    (hT.uniqueUpToIso TopCat.HomotopyCat.isTerminalPUnit).symm.op) ≪≫
    eqToIso (homotopyCatSingularCohomologyFunctor_obj R k M n (TopCat.of PUnit.{u + 1}))

/-- Positive-degree singular cohomology of any terminal object in `TopCat.HomotopyCat` vanishes. -/
theorem homotopyCatSingularCohomologyFunctor_isZero_terminal
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) {n : ℕ} (hn : n ≠ 0)
    {T : TopCat.HomotopyCat.{u}} (hT : IsTerminal T) :
    IsZero ((homotopyCatSingularCohomologyFunctor R k M n).obj (op T)) :=
  (TauCeti.isZero_singularCohomology_point R k M (TopCat.of PUnit.{u + 1}) hn).of_iso
    (homotopyCatSingularCohomologyFunctorTerminalIso R k M n hT)

/-- Degree-zero singular cohomology of any terminal object in `TopCat.HomotopyCat` is isomorphic to
`ModuleCat.of k (R ⟶ M)`. -/
def homotopyCatSingularCohomologyFunctorTerminalZeroIso
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
    {T : TopCat.HomotopyCat.{u}} (hT : IsTerminal T) :
    (homotopyCatSingularCohomologyFunctor R k M 0).obj (op T) ≅ ModuleCat.of k (R ⟶ M) :=
  homotopyCatSingularCohomologyFunctorTerminalIso R k M 0 hT ≪≫
    TauCeti.singularCohomologyPointZeroIso R k M (TopCat.of PUnit.{u + 1})

/-- A contractible topological space is isomorphic to `TopCat.of PUnit.{u + 1}` in
`TopCat.HomotopyCat`. -/
def homotopyCatIsoPUnitOfContractibleSpace (X : TopCat.{u}) [ContractibleSpace X] :
    TopCat.HomotopyCat.quotient.obj X ≅
      TopCat.HomotopyCat.quotient.obj (TopCat.of PUnit.{u + 1}) :=
  let x₀ : X := Classical.arbitrary X
  let p : X ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  let s : TopCat.of PUnit.{u + 1} ⟶ X :=
    TopCat.ofHom ⟨fun _ ↦ x₀, continuous_const⟩
  { hom := TopCat.HomotopyCat.quotient.map p
    inv := TopCat.HomotopyCat.quotient.map s
    hom_inv_id := by
      rw [← TopCat.HomotopyCat.quotient.map_comp, ← TopCat.HomotopyCat.quotient.map_id,
        TopCat.HomotopyCat.quotient_map_eq_iff]
      exact ContinuousMap.homotopic_of_contractibleSpace _ _
    inv_hom_id := by
      rw [← TopCat.HomotopyCat.quotient.map_comp, ← TopCat.HomotopyCat.quotient.map_id,
        TopCat.HomotopyCat.quotient_map_eq_iff]
      have hsub : (s ≫ p) = 𝟙 (TopCat.of PUnit.{u + 1}) := by
        ext x
      rw [hsub] }

/-- Every contractible space is terminal in `TopCat.HomotopyCat`. -/
def homotopyCatIsTerminalOfContractibleSpace (X : TopCat.{u}) [ContractibleSpace X] :
    IsTerminal (TopCat.HomotopyCat.quotient.obj X) :=
  TopCat.HomotopyCat.isTerminalPUnit.ofIso (homotopyCatIsoPUnitOfContractibleSpace X).symm

/-- For any contractible space `X : TopCat.{u}`, the unique map to `TopCat.of PUnit` in
`TopCat.HomotopyCat` is an isomorphism. -/
theorem isIso_homotopyCat_quotient_of_contractibleSpace (X : TopCat.{u})
    [ContractibleSpace X] :
    IsIso (TopCat.HomotopyCat.isTerminalPUnit.from (TopCat.HomotopyCat.quotient.obj X)) := by
  have heq : TopCat.HomotopyCat.isTerminalPUnit.from (TopCat.HomotopyCat.quotient.obj X) =
      (homotopyCatIsoPUnitOfContractibleSpace X).hom :=
    TopCat.HomotopyCat.isTerminalPUnit.hom_ext _ _
  rw [heq]
  exact (homotopyCatIsoPUnitOfContractibleSpace X).isIso_hom

/-- Any homotopy-invariant contravariant functor `F : TopCat.{u}ᵒᵖ ⥤ D` sends every contractible
space `X` isomorphically to `F.obj (op (TopCat.of PUnit.{u + 1}))`. -/
def homotopyCatFactorOpIsoPUnitOfContractibleSpace {D : Type*} [Category* D]
    (F : TopCat.{u}ᵒᵖ ⥤ D)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    (X : TopCat.{u}) [ContractibleSpace X] :
    F.obj (op X) ≅ F.obj (op (TopCat.of PUnit.{u + 1})) :=
  (homotopyCatFactorOp F hF).mapIso (homotopyCatIsoPUnitOfContractibleSpace X).symm.op

/-- Any homotopy-invariant contravariant functor sends the terminal projection `X ⟶ PUnit` of a
contractible space `X` to an isomorphism. -/
theorem isIso_homotopyCatFactorOp_map_of_contractibleSpace {D : Type*} [Category* D]
    (F : TopCat.{u}ᵒᵖ ⥤ D)
    (hF : ∀ {X Y : TopCat.{u}} {f g : X ⟶ Y},
      TopCat.homotopicRel f g → F.map f.op = F.map g.op)
    (X : TopCat.{u}) [ContractibleSpace X] :
    IsIso (F.map (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ :
      X ⟶ TopCat.of PUnit.{u + 1}).op) := by
  have : IsIso (TopCat.HomotopyCat.isTerminalPUnit.from (TopCat.HomotopyCat.quotient.obj X)) :=
    isIso_homotopyCat_quotient_of_contractibleSpace X
  have heq : (TopCat.HomotopyCat.quotient.map
      (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ :
        X ⟶ TopCat.of PUnit.{u + 1})).op =
      (TopCat.HomotopyCat.isTerminalPUnit.from (TopCat.HomotopyCat.quotient.obj X)).op :=
    congrArg Quiver.Hom.op (TopCat.HomotopyCat.isTerminalPUnit.hom_ext _ _)
  have hiso : IsIso ((homotopyCatFactorOp F hF).map
      (TopCat.HomotopyCat.quotient.map
        (TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩ :
          X ⟶ TopCat.of PUnit.{u + 1})).op) := by
    rw [heq]
    infer_instance
  rwa [homotopyCatFactorOp_map] at hiso

/-- Positive-degree `homotopyCatSingularCohomologyFunctor` vanishes on every contractible space. -/
theorem homotopyCatSingularCohomologyFunctor_isZero_of_contractibleSpace
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) {n : ℕ} (hn : n ≠ 0)
    (X : TopCat.{u}) [ContractibleSpace X] :
    IsZero ((homotopyCatSingularCohomologyFunctor R k M n).obj
      (op (TopCat.HomotopyCat.quotient.obj X))) :=
  homotopyCatSingularCohomologyFunctor_isZero_terminal R k M hn
    (homotopyCatIsTerminalOfContractibleSpace X)

end SingularCohomologyFactor

/-! ### 4. Compact Contractible Van Kampen Witness and `H⁰` Separation Witness -/

section VanKampenWitness

open Convexity

private lemma compactContractible_cover_left_isOpen :
    IsOpen ({x | (x.down : ℝ) < 3 / 4} :
      Set (TopCat.of (ULift.{u} unitInterval))) :=
  isOpen_Iio.preimage (continuous_subtype_val.comp continuous_uliftDown)

private lemma compactContractible_cover_right_isOpen :
    IsOpen ({x | 1 / 4 < (x.down : ℝ)} :
      Set (TopCat.of (ULift.{u} unitInterval))) :=
  isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_uliftDown)

private def compactContractibleLeftHomeo :
    ({x | (x.down : ℝ) < 3 / 4} :
        Set (TopCat.of (ULift.{u} unitInterval))) ≃ₜ
      Set.Ico (0 : ℝ) (3 / 4) where
  toFun x := ⟨(x.1.down : ℝ), ⟨x.1.down.2.1, x.2⟩⟩
  invFun y := ⟨⟨⟨y.1, ⟨y.2.1, by linarith [y.2.2]⟩⟩⟩, y.2.2⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

private def compactContractibleRightHomeo :
    ({x | 1 / 4 < (x.down : ℝ)} :
        Set (TopCat.of (ULift.{u} unitInterval))) ≃ₜ
      Set.Ioc (1 / 4 : ℝ) 1 where
  toFun x := ⟨(x.1.down : ℝ), ⟨x.2, x.1.down.2.2⟩⟩
  invFun y := ⟨⟨⟨y.1, ⟨by linarith [y.2.1], y.2.2⟩⟩⟩, y.2.1⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

private def compactContractibleInterHomeo :
    (({x | (x.down : ℝ) < 3 / 4} ∩
        {x | 1 / 4 < (x.down : ℝ)}) :
        Set (TopCat.of (ULift.{u} unitInterval))) ≃ₜ
      Set.Ioo (1 / 4 : ℝ) (3 / 4) where
  toFun x := ⟨(x.1.down : ℝ), ⟨x.2.2, x.2.1⟩⟩
  invFun y :=
    ⟨⟨⟨y.1, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩⟩, ⟨y.2.2, y.2.1⟩⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

private lemma compactContractible_left_contractible :
    ContractibleSpace
      ({x | (x.down : ℝ) < 3 / 4} :
        Set (TopCat.of (ULift.{u} unitInterval))) := by
  have : ContractibleSpace (Set.Ico (0 : ℝ) (3 / 4)) :=
    (convex_Ico 0 (3 / 4)).contractibleSpace ⟨0, ⟨le_rfl, by norm_num⟩⟩
  exact compactContractibleLeftHomeo.contractibleSpace

private lemma compactContractible_right_contractible :
    ContractibleSpace
      ({x | 1 / 4 < (x.down : ℝ)} :
        Set (TopCat.of (ULift.{u} unitInterval))) := by
  have : ContractibleSpace (Set.Ioc (1 / 4 : ℝ) 1) :=
    (convex_Ioc (1 / 4) 1).contractibleSpace ⟨1, ⟨by norm_num, le_rfl⟩⟩
  exact compactContractibleRightHomeo.contractibleSpace

private lemma compactContractible_inter_contractible :
    ContractibleSpace
      (({x | (x.down : ℝ) < 3 / 4} ∩
          {x | 1 / 4 < (x.down : ℝ)}) :
        Set (TopCat.of (ULift.{u} unitInterval))) := by
  have : ContractibleSpace (Set.Ioo (1 / 4 : ℝ) (3 / 4)) :=
    (convex_Ioo (1 / 4) (3 / 4)).contractibleSpace ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  exact compactContractibleInterHomeo.contractibleSpace

private lemma compactContractible_interior_union :
    interior ({x | (x.down : ℝ) < 3 / 4} : Set (TopCat.of (ULift.{u} unitInterval))) ∪
      interior ({x | 1 / 4 < (x.down : ℝ)} : Set (TopCat.of (ULift.{u} unitInterval))) =
      Set.univ := by
  rw [compactContractible_cover_left_isOpen.interior_eq,
    compactContractible_cover_right_isOpen.interior_eq]
  refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
  by_cases h : (x.down : ℝ) < 3 / 4
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le (by norm_num) (not_lt.mp h))

/-- Van Kampen free-product equivalence for the two-open contractible cover of
`ULift.{u} unitInterval`. -/
def compactContractibleVanKampenEquiv :
    let X : TopCat.{u} := TopCat.of (ULift.{u} unitInterval)
    let A : Set X := {x | (x.down : ℝ) < 3 / 4}
    let B : Set X := {x | 1 / 4 < (x.down : ℝ)}
    let x₀ : X := ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩⟩
    (FundamentalGroup A ⟨x₀, show (1 / 2 : ℝ) < 3 / 4 by norm_num⟩ ∗
        FundamentalGroup B ⟨x₀, show (1 / 4 : ℝ) < 1 / 2 by norm_num⟩) ≃*
      FundamentalGroup X x₀ := by
  dsimp only
  let X : TopCat.{u} := TopCat.of (ULift.{u} unitInterval)
  let A : Set X := {x | (x.down : ℝ) < 3 / 4}
  let B : Set X := {x | 1 / 4 < (x.down : ℝ)}
  let x₀ : X := ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩⟩
  have : ContractibleSpace A := compactContractible_left_contractible
  have : ContractibleSpace B := compactContractible_right_contractible
  have : ContractibleSpace ↥(A ∩ B) := compactContractible_inter_contractible
  have hCover : interior A ∪ interior B = Set.univ := compactContractible_interior_union
  have hA : IsPathConnected A := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hB : IsPathConnected B := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hAB : IsSimplyConnected (A ∩ B) :=
    (inferInstance : SimplyConnectedSpace ↥(A ∩ B))
  exact TauCeti.vanKampenEquiv hCover hA hB hAB
    (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)

/-- Each open piece of the contractible cover of `ULift.{u} unitInterval` induces the trivial
subgroup in `FundamentalGroup X x₀`. -/
theorem compactContractible_fundamentalGroup_range_bot :
    let X : TopCat.{u} := TopCat.of (ULift.{u} unitInterval)
    let A : Set X := {x | (x.down : ℝ) < 3 / 4}
    let B : Set X := {x | 1 / 4 < (x.down : ℝ)}
    let x₀ : X := ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩⟩
    (FundamentalGroup.map (ContinuousMap.subtypeVal A)
        ⟨x₀, show (1 / 2 : ℝ) < 3 / 4 by norm_num⟩).range = ⊥ ∧
      (FundamentalGroup.map (ContinuousMap.subtypeVal B)
        ⟨x₀, show (1 / 4 : ℝ) < 1 / 2 by norm_num⟩).range = ⊥ := by
  dsimp only
  have : ContractibleSpace ({x | (x.down : ℝ) < 3 / 4} :
      Set (TopCat.of (ULift.{u} unitInterval))) := compactContractible_left_contractible
  have : ContractibleSpace ({x | 1 / 4 < (x.down : ℝ)} :
      Set (TopCat.of (ULift.{u} unitInterval))) := compactContractible_right_contractible
  exact ⟨TauCeti.FundamentalGroup.map_range_eq_bot_of_simplyConnectedSpace _ _,
    TauCeti.FundamentalGroup.map_range_eq_bot_of_simplyConnectedSpace _ _⟩

/-- Compact Hausdorff nontrivial contractible witness on `X := TopCat.of (ULift.{u} unitInterval)`:
(1) `X` is compact, `T2`, nontrivial (`0 ≠ 1`), and contractible;
(2) `A := {x | (x.down : ℝ) < 3 / 4}` and `B := {x | 1 / 4 < (x.down : ℝ)}` form an open cover of
`X` by path-connected sets with path-connected simply connected overlap `A ∩ B`, so
`TauCeti.vanKampenEquiv` applies and `TauCeti.simplyConnectedSpace_of_interior_union` yields
`SimplyConnectedSpace X`;
(3) `TopCat.HomotopyCat.quotient.obj X` is terminal in `TopCat.HomotopyCat` (isomorphic to
`TopCat.HomotopyCat.quotient.obj (TopCat.of PUnit.{u + 1})`); and
(4) positive-degree singular cohomology `X.singularCohomology R k M n` vanishes for all `n ≠ 0`. -/
theorem compactContractible_vanKampen_witness
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) :
    let X : TopCat.{u} := TopCat.of (ULift.{u} unitInterval)
    let A : Set X := {x | (x.down : ℝ) < 3 / 4}
    let B : Set X := {x | 1 / 4 < (x.down : ℝ)}
    let x₀ : X := ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩⟩
    (CompactSpace X ∧ T2Space X ∧ Nontrivial X ∧ ContractibleSpace X) ∧
    (IsOpen A ∧ IsOpen B ∧ interior A ∪ interior B = Set.univ ∧
      IsPathConnected A ∧ IsPathConnected B ∧ IsPathConnected (A ∩ B) ∧
      IsSimplyConnected (A ∩ B) ∧ SimplyConnectedSpace X ∧
      ∃ (hxA : x₀ ∈ A) (hxB : x₀ ∈ B),
        Nonempty ((FundamentalGroup A ⟨x₀, hxA⟩ ∗ FundamentalGroup B ⟨x₀, hxB⟩) ≃*
          FundamentalGroup X x₀)) ∧
    (Nonempty (IsTerminal (TopCat.HomotopyCat.quotient.obj X)) ∧
      Nonempty (TopCat.HomotopyCat.quotient.obj X ≅
        TopCat.HomotopyCat.quotient.obj (TopCat.of PUnit.{u + 1}))) ∧
    (∀ {n : ℕ}, n ≠ 0 → IsZero (X.singularCohomology R k M n)) := by
  dsimp only
  let X : TopCat.{u} := TopCat.of (ULift.{u} unitInterval)
  let A : Set X := {x | (x.down : ℝ) < 3 / 4}
  let B : Set X := {x | 1 / 4 < (x.down : ℝ)}
  let x₀ : X := ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩⟩
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : ContractibleSpace X := inferInstanceAs (ContractibleSpace (ULift.{u} unitInterval))
  have : CompactSpace X := inferInstanceAs (CompactSpace (ULift.{u} unitInterval))
  have : T2Space X := inferInstanceAs (T2Space (ULift.{u} unitInterval))
  have : Nontrivial X := inferInstanceAs (Nontrivial (ULift.{u} unitInterval))
  have : ContractibleSpace A := compactContractible_left_contractible
  have : ContractibleSpace B := compactContractible_right_contractible
  have : ContractibleSpace ↥(A ∩ B) := compactContractible_inter_contractible
  have hAo : IsOpen A := compactContractible_cover_left_isOpen
  have hBo : IsOpen B := compactContractible_cover_right_isOpen
  have hCover : interior A ∪ interior B = Set.univ := compactContractible_interior_union
  have hA : IsPathConnected A := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hB : IsPathConnected B := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hABp : IsPathConnected (A ∩ B) := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hABs : IsSimplyConnected (A ∩ B) :=
    (inferInstance : SimplyConnectedSpace ↥(A ∩ B))
  have hXsc : SimplyConnectedSpace X :=
    TauCeti.simplyConnectedSpace_of_interior_union hCover hABp
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨hAo, hBo, hCover, hA, hB, hABp, hABs, hXsc,
      ⟨show (1 / 2 : ℝ) < 3 / 4 by norm_num, show (1 / 4 : ℝ) < 1 / 2 by norm_num,
        ⟨compactContractibleVanKampenEquiv⟩⟩⟩,
    ⟨⟨homotopyCatIsTerminalOfContractibleSpace X⟩,
      ⟨homotopyCatIsoPUnitOfContractibleSpace X⟩⟩,
    fun {n} hn ↦ TauCeti.isZero_singularCohomology_of_contractibleSpace R k M X hn⟩

private def boolIndicatorCochain
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]
    {R M : C} (e : R ⟶ M) :
    ((TopCat.toSSet.obj (TopCat.of (ULift.{u} Bool))).chainComplex R).X 0 ⟶ M :=
  Cofan.IsColimit.desc
    ((TopCat.toSSet.obj (TopCat.of (ULift.{u} Bool))).isColimitChainComplexXCofan R 0)
    fun σ ↦
      if ((TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} Bool)) _ σ) default).down then 0 else e

private lemma ιChainComplex_boolIndicatorCochain
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]
    {R M : C} (e : R ⟶ M) (σ : (TopCat.toSSet.obj (TopCat.of (ULift.{u} Bool))) _⦋0⦌) :
    (TopCat.toSSet.obj (TopCat.of (ULift.{u} Bool))).ιChainComplex σ ≫
        boolIndicatorCochain e =
      if ((TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} Bool)) _ σ) default).down then 0 else e :=
  Cofan.IsColimit.fac _ _ σ

private lemma toSSet_bool_δ_zero_eq_one
    (σ : (TopCat.toSSet.obj (TopCat.of (ULift.{u} Bool))) _⦋1⦌) :
    (TopCat.toSSet.obj (TopCat.of (ULift.{u} Bool))).δ 0 σ =
      (TopCat.toSSet.obj (TopCat.of (ULift.{u} Bool))).δ 1 σ := by
  let fσ : C(StdSimplex ℝ (Fin 2), ULift.{u} Bool) :=
    TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} Bool)) (op ⦋1⦌) σ
  have hconst : ∀ s t : StdSimplex ℝ (Fin 2), fσ s = fσ t := by
    intro s t
    have hclopen : IsClopen (fσ ⁻¹' {fσ s}) :=
      (isClopen_discrete _).preimage fσ.continuous
    have huniv : fσ ⁻¹' {fσ s} = Set.univ :=
      isClopen_iff.1 hclopen |>.resolve_left (Set.Nonempty.ne_empty ⟨s, rfl⟩)
    exact (huniv ▸ Set.mem_univ t : t ∈ fσ ⁻¹' {fσ s}).symm
  apply (TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} Bool)) (op ⦋0⦌)).injective
  ext x
  rw [TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
  exact congrArg ULift.down (hconst (StdSimplex.map (0 : Fin 2).succAbove x)
    (StdSimplex.map (1 : Fin 2).succAbove x))

private lemma d_comp_boolIndicatorCochain
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]
    {R M : C} (e : R ⟶ M) :
    ((TopCat.toSSet.obj (TopCat.of (ULift.{u} Bool))).chainComplex R).d 1 0 ≫
      boolIndicatorCochain e = 0 := by
  ext σ
  simp [Fin.sum_univ_two, toSSet_bool_δ_zero_eq_one σ]

private def boolIndicatorCocycle
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] {M : C} (e : R ⟶ M) :
    ((TopCat.of (ULift.{u} Bool)).singularCochainComplex R k M).cycles 0 :=
  ((TopCat.of (ULift.{u} Bool)).singularCochainComplex R k M).moduleCatCyclesMk
    (boolIndicatorCochain e) 1 (by simp)
    ((TauCeti.ChainComplex.linearYonedaObj_d_apply 0 1 _).trans (d_comp_boolIndicatorCochain e))

private lemma iCycles_boolIndicatorCocycle
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] {M : C} (e : R ⟶ M) :
    ((TopCat.of (ULift.{u} Bool)).singularCochainComplex R k M).iCycles 0
        (boolIndicatorCocycle R k e) =
      boolIndicatorCochain e :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _

/-- Connecting `TopCat.HomotopyCat.exists_ne_hom_punit_bool` to singular cohomology in degree `0`:
any nonzero coefficient morphism `e : R ⟶ M` produces an `H⁰` class on `ULift.{u} Bool` whose
pullbacks along the two constant maps `PUnit → ULift.{u} Bool` take distinct values (`e` vs `0`) in
`H⁰(PUnit) ≅ Hom(R, M)`, distinguishing their homotopy classes in `TopCat.HomotopyCat`. -/
theorem homotopyCat_punit_bool_h0_distinguishes
    {C : Type*} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (R : C) (k : Type*) [Ring k] [Linear k C] {M : C} (e : R ⟶ M) (he : e ≠ 0) :
    let P : TopCat.{u} := TopCat.of PUnit.{u + 1}
    let B : TopCat.{u} := TopCat.of (ULift.{u} Bool)
    let fFalse : P ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up false, continuous_const⟩
    let fTrue : P ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_const⟩
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) fFalse 0 ≠
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) fTrue 0 ∧
    (homotopyCatSingularCohomologyFunctor R k M 0).map
        (TopCat.HomotopyCat.quotient.map fFalse).op ≠
      (homotopyCatSingularCohomologyFunctor R k M 0).map
        (TopCat.HomotopyCat.quotient.map fTrue).op ∧
    TopCat.HomotopyCat.quotient.map fFalse ≠ TopCat.HomotopyCat.quotient.map fTrue ∧
    (∃ f g : TopCat.HomotopyCat.quotient.obj P ⟶ TopCat.HomotopyCat.quotient.obj B, f ≠ g) := by
  dsimp only
  let P : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let B : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let fFalse : P ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up false, continuous_const⟩
  let fTrue : P ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_const⟩
  let α := (B.singularCochainComplex R k M).homologyπ 0 (boolIndicatorCocycle R k e)
  have hFalse : TopCat.singularCohomologyMap (R := R) (k := k) (M := M) fFalse 0 α =
      (P.singularCochainComplex R k M).homologyπ 0 (P.constSingularCocycle k e) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      iCycles_boolIndicatorCocycle, P.iCycles_constSingularCocycle]
    refine (TopCat.singularCochainComplexMap_f_apply fFalse 0 _).trans
      (SSet.chainComplex_hom_ext fun σ ↦ ?_)
    dsimp only [B]
    rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_boolIndicatorCochain,
      SSet.ιChainComplex_constCochain]
    have hval : ((TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} Bool)) (op ⦋0⦌)
        ((TopCat.toSSet.map fFalse).app (op ⦋0⦌) σ)) default).down = false := rfl
    rw [hval]
    rfl
  have hTrue : TopCat.singularCohomologyMap (R := R) (k := k) (M := M) fTrue 0 α =
      (P.singularCochainComplex R k M).homologyπ 0 (P.constSingularCocycle k 0) := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
      ConcreteCategory.comp_apply]
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      iCycles_boolIndicatorCocycle, P.iCycles_constSingularCocycle]
    refine (TopCat.singularCochainComplexMap_f_apply fTrue 0 _).trans
      (SSet.chainComplex_hom_ext fun σ ↦ ?_)
    dsimp only [B]
    rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_boolIndicatorCochain,
      SSet.ιChainComplex_constCochain]
    have hval : ((TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} Bool)) (op ⦋0⦌)
        ((TopCat.toSSet.map fTrue).app (op ⦋0⦌) σ)) default).down = true := rfl
    rw [hval]
    rfl
  have hmap_ne : TopCat.singularCohomologyMap (R := R) (k := k) (M := M) fFalse 0 ≠
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) fTrue 0 := by
    intro heq
    have hpt : (TauCeti.singularCohomologyPointZeroIso R k M P).hom
        (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) fFalse 0 α) =
        (TauCeti.singularCohomologyPointZeroIso R k M P).hom
          (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) fTrue 0 α) :=
      congrArg (fun x ↦ (TauCeti.singularCohomologyPointZeroIso R k M P).hom x)
        (ConcreteCategory.congr_hom heq α)
    rw [hFalse, hTrue, TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle,
      TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle] at hpt
    exact he hpt
  have hhom_ne : TopCat.HomotopyCat.quotient.map fFalse ≠
      TopCat.HomotopyCat.quotient.map fTrue := by
    intro hq
    apply hmap_ne
    have hfunc : (homotopyCatSingularCohomologyFunctor R k M 0).map
        (TopCat.HomotopyCat.quotient.map fFalse).op =
        (homotopyCatSingularCohomologyFunctor R k M 0).map
          (TopCat.HomotopyCat.quotient.map fTrue).op := by
      rw [hq]
    exact hfunc
  exact ⟨hmap_ne, hmap_ne, hhom_ne, TopCat.HomotopyCat.exists_ne_hom_punit_bool⟩

/-- Concrete integer-coefficient `H⁰` separation witness for the two constant maps
`PUnit → Bool` in `TopCat.HomotopyCat`. -/
theorem homotopyCat_punit_bool_h0_int_witness :
    let P : TopCat.{u} := TopCat.of PUnit.{u + 1}
    let B : TopCat.{u} := TopCat.of (ULift.{u} Bool)
    let fFalse : P ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up false, continuous_const⟩
    let fTrue : P ⟶ B := TopCat.ofHom ⟨fun _ ↦ ULift.up true, continuous_const⟩
    TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{u} ℤ)) fFalse 0 ≠
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{u} ℤ)) fTrue 0 ∧
    (homotopyCatSingularCohomologyFunctor (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) 0).map
        (TopCat.HomotopyCat.quotient.map fFalse).op ≠
      (homotopyCatSingularCohomologyFunctor (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) 0).map
        (TopCat.HomotopyCat.quotient.map fTrue).op ∧
    TopCat.HomotopyCat.quotient.map fFalse ≠ TopCat.HomotopyCat.quotient.map fTrue := by
  have he : (𝟙 (ModuleCat.of ℤ (ULift.{u} ℤ))) ≠ 0 := by
    intro h
    have h1 := congrArg (fun f ↦ f (ULift.up (1 : ℤ))) h
    exact one_ne_zero (congrArg ULift.down h1)
  have hw := homotopyCat_punit_bool_h0_distinguishes
    (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (𝟙 (ModuleCat.of ℤ (ULift.{u} ℤ))) he
  exact ⟨hw.1, hw.2.1, hw.2.2.1⟩

end VanKampenWitness

end AlgebraicTopology.VanKampenCompactSuppInterop
