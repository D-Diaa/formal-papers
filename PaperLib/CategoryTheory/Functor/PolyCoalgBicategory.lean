module

public import PaperLib.CategoryTheory.Functor.PolynomialCoalgebra
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# The Symmetric Monoidal Closed Bicategory of Polynomial Coalgebras

This module develops the bicategory `PolyCoalgCat` of polynomial coalgebras (often denoted
$\mathbf{PC}$ or $\mathrm{Org}$) and its wide locally-groupoidal sub-bicategory `PolyCoalgIsoCat`
(often denoted $\mathbf{PC}_{\cong}$), building on the Dirichlet symmetric monoidal closed
structure on `PolynomialFunctor.{u, u}` and the coalgebra theory in `PolynomialCoalgebra`:

1. **Dirichlet internal-hom enrichment and monoidal comparison maps**:
   we package the self-enrichment identity `dirichletId` and composition `dirichletComp` on
   `(ihom P).obj Q`, the monoidal comparison morphism
   `dirichletIHomTensor : [P₁, Q₁] ⊗ [P₂, Q₂] ⟶ [P₁ ⊗ P₂, Q₁ ⊗ Q₂]` and unit
   `dirichletIHomUnit : yon ⟶ [yon, yon]`, conjugation isomorphisms `dirichletIHomIso`, and the
   natural currying isomorphism `dirichletIHomCurryIso : [A ⊗ P, Q] ≅ [A, [P, Q]]`, together with
   their associativity, unitality, interchange, symmetry, and naturality laws.
2. **The bicategory `PolyCoalgCat`**:
   objects are polynomial functors `P : PolynomialFunctor.{u, u}`, hom-categories are the categories
   `PolyCoalg ((ihom P.as).obj Q.as)` of `[P, Q]`-coalgebras and coalgebra homomorphisms, identities
   are one-state `PUnit` coalgebras picking out `𝟙 P.as`, and horizontal composition takes the
   product state space `f.V × g.V` pushed forward along `dirichletComp`. We also provide the
   stateless embedding `PolyCoalgCat.ofHom` and adjoint equivalence lift `PolyCoalgCat.ofIso`.
3. **Symmetric monoidal closed structure on `PolyCoalgCat`**:
   Dirichlet tensor product on objects (`tensorObj`, `tensorUnit`), the hom-category tensor functor
   `tensorHomFunctor` and pseudofunctor `tensorPseudofunctor` (with unit and interchange
   2-isomorphisms `tensorIdIso`, `tensorCompIso`), adjoint equivalences for the associator,
   unitors, and symmetric braiding (`tensorAssociatorEquiv`, `tensorLeftUnitorEquiv`,
   `tensorRightUnitorEquiv`, `tensorBraidingEquiv`), internal hom `ihomObj`, and the hom-tensor
   and unit equivalences `homTensorEquiv` and `unitHomEquiv`.
4. **The locally-groupoidal wide sub-bicategory `PolyCoalgIsoCat` and its inclusion**:
   objects are polynomial functors, hom-categories are the monoidal core groupoids
   `MonoidalCore (PolyCoalg ((ihom P.as).obj Q.as))` (making `PolyCoalgIsoCat` locally groupoidal),
   inheriting the symmetric monoidal closed structure and admitting the strict/normal inclusion
   pseudofunctor `PolyCoalgIsoCat.inclusion : PolyCoalgIsoCat.{u} ⥤ᵖ PolyCoalgCat.{u}`, which is
   the identity on objects and 1-cells, faithful on 2-cells, and strictly preserves tensor and unit.
5. **Concrete examples**:
   two-state 1-cells and a non-identity invertible 2-cell on `linear.{0, 0} Bool`,
   illustrating identities, horizontal composition, tensor products, and the inclusion functor.

## Main declarations

* `PaperLib.CategoryTheory.PolynomialFunctor.dirichletId`,
  `PaperLib.CategoryTheory.PolynomialFunctor.dirichletComp`,
  `PaperLib.CategoryTheory.PolynomialFunctor.dirichletIHomTensor`,
  `PaperLib.CategoryTheory.PolynomialFunctor.dirichletIHomUnit`,
  `PaperLib.CategoryTheory.PolynomialFunctor.dirichletIHomIso`,
  `PaperLib.CategoryTheory.PolynomialFunctor.dirichletIHomCurryIso`:
  self-enrichment and symmetric monoidal closed comparison morphisms on Dirichlet internal homs.
* `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalg.equivOfIso`:
  category equivalence on coalgebras induced by an isomorphism of polynomial functors.
* `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.instBicategory`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.ofHom`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.ofIso`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorObj`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorUnit`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorHom`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorHomFunctor`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorPseudofunctor`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorAssociatorEquiv`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorLeftUnitorEquiv`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorRightUnitorEquiv`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.tensorBraidingEquiv`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.ihomObj`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.homTensorEquiv`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgCat.unitHomEquiv`:
  the symmetric monoidal closed bicategory of polynomial coalgebras.
* `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgIsoCat`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgIsoCat.instBicategory`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgIsoCat.isLocallyGroupoid`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgIsoCat.tensorPseudofunctor`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgIsoCat.homTensorEquiv`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgIsoCat.unitHomEquiv`,
  `PaperLib.CategoryTheory.PolynomialFunctor.PolyCoalgIsoCat.inclusion`:
  the locally-groupoidal wide sub-bicategory and its inclusion pseudofunctor into `PolyCoalgCat`.
* `PaperLib.CategoryTheory.PolynomialFunctor.boolToggleEndo`,
  `PaperLib.CategoryTheory.PolynomialFunctor.boolSwapEndo`,
  `PaperLib.CategoryTheory.PolynomialFunctor.boolSwapAuto`:
  concrete two-state 1-cells and an automorphism 2-cell on `linear.{0, 0} Bool`.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

open _root_.CategoryTheory MonoidalCategory BraidedCategory
open PaperLib.CategoryTheory

public section

universe u

namespace PaperLib.CategoryTheory.PolynomialFunctor

/-! ### Section 1: Dirichlet Internal-Hom Composition and Monoidal Comparison Maps -/

/-- The self-enrichment identity morphism `yon ⟶ [P, P]` in `PolynomialFunctor.{u, u}`,
selecting `𝟙 P` at the unique position of `yon`. -/
@[expose] def dirichletId (P : PolynomialFunctor.{u, u}) : yon.{u, u} ⟶ (ihom P).obj P :=
  MonoidalClosed.id P

/-- Definitional unfolding of `dirichletId`. -/
lemma dirichletId_def (P : PolynomialFunctor.{u, u}) :
    dirichletId P = MonoidalClosed.id P := rfl

@[simp, grind =] lemma dirichletId_onPos (P : PolynomialFunctor.{u, u}) (x : yon.{u, u}.pos) :
    (dirichletId P).onPos x = 𝟙 P := rfl

@[simp, grind =] lemma dirichletId_onDir (P : PolynomialFunctor.{u, u}) (x : yon.{u, u}.pos)
    (d : ((ihom P).obj P).dir ((dirichletId P).onPos x)) :
    (dirichletId P).onDir x d = PUnit.unit := rfl

/-- The self-enrichment composition morphism `[P, Q] ⊗ [Q, R] ⟶ [P, R]` in
`PolynomialFunctor.{u, u}`, sending `(φ, ψ)` to `φ ≫ ψ`. -/
@[expose] def dirichletComp (P Q R : PolynomialFunctor.{u, u}) :
    (ihom P).obj Q ⊗ (ihom Q).obj R ⟶ (ihom P).obj R :=
  MonoidalClosed.comp P Q R

/-- Definitional unfolding of `dirichletComp`. -/
lemma dirichletComp_def (P Q R : PolynomialFunctor.{u, u}) :
    dirichletComp P Q R = MonoidalClosed.comp P Q R := rfl

@[simp, grind =] lemma dirichletComp_onPos (P Q R : PolynomialFunctor.{u, u})
    (φψ : ((ihom P).obj Q ⊗ (ihom Q).obj R).pos) :
    (dirichletComp P Q R).onPos φψ = φψ.1 ≫ φψ.2 := rfl

@[simp, grind =] lemma dirichletComp_onDir (P Q R : PolynomialFunctor.{u, u})
    (φψ : ((ihom P).obj Q ⊗ (ihom Q).obj R).pos)
    (d : (i : P.pos) × R.dir ((φψ.1 ≫ φψ.2).onPos i)) :
    (dirichletComp P Q R).onDir φψ d =
      (⟨d.1, φψ.2.onDir (φψ.1.onPos d.1) d.2⟩, ⟨φψ.1.onPos d.1, d.2⟩) := rfl

/-- Left unitality of `dirichletComp` with respect to `dirichletId`. -/
theorem dirichletId_comp (P Q : PolynomialFunctor.{u, u}) :
    (dirichletId P ▷ (ihom P).obj Q) ≫ dirichletComp P P Q = (λ_ ((ihom P).obj Q)).hom := by
  have h := MonoidalClosed.id_comp P Q
  rw [← dirichletId_def, ← dirichletComp_def] at h
  simpa using (Iso.inv_comp_eq _).mp h

/-- Right unitality of `dirichletComp` with respect to `dirichletId`. -/
theorem dirichletComp_id (P Q : PolynomialFunctor.{u, u}) :
    ((ihom P).obj Q ◁ dirichletId Q) ≫ dirichletComp P Q Q = (ρ_ ((ihom P).obj Q)).hom := by
  have h := MonoidalClosed.comp_id P Q
  rw [← dirichletId_def, ← dirichletComp_def] at h
  simpa using (Iso.inv_comp_eq _).mp h

/-- Associativity of `dirichletComp` over the Dirichlet associator. -/
theorem dirichletComp_assoc (P Q R S : PolynomialFunctor.{u, u}) :
    (dirichletComp P Q R ▷ (ihom R).obj S) ≫ dirichletComp P R S =
      (α_ ((ihom P).obj Q) ((ihom Q).obj R) ((ihom R).obj S)).hom ≫
        ((ihom P).obj Q ◁ dirichletComp Q R S) ≫ dirichletComp P Q S := by
  have h := MonoidalClosed.assoc P Q R S
  rw [← dirichletComp_def, ← dirichletComp_def, ← dirichletComp_def, ← dirichletComp_def] at h
  exact (Iso.inv_comp_eq _).mp h

private lemma pre_app_eq_explicit {P Q : PolynomialFunctor.{u, u}} (f : P ⟶ Q)
    (R : PolynomialFunctor.{u, u}) :
    (MonoidalClosed.pre f).app R =
      ⟨fun ψ ↦ f ≫ ψ, fun _ x ↦ ⟨f.onPos x.1, x.2⟩⟩ := by
  have h1 : (MonoidalClosed.pre f).app R =
      MonoidalClosed.curry (f ▷ (ihom Q).obj R ≫ (ihom.ev Q).app R) := by
    apply MonoidalClosed.uncurry_injective
    simp [MonoidalClosed.uncurry_pre]
  rw [h1]
  exact hom_ext rfl HEq.rfl

/-- Explicit action of `MonoidalClosed.pre f` on positions. -/
@[simp, grind =] lemma pre_app_onPos {P Q : PolynomialFunctor.{u, u}} (f : P ⟶ Q)
    (R : PolynomialFunctor.{u, u}) (φ : ((ihom Q).obj R).pos) :
    ((MonoidalClosed.pre f).app R).onPos φ = f ≫ φ := by
  rw [pre_app_eq_explicit]

private lemma onDir_of_eq {P Q : PolynomialFunctor.{u, u}} {k k' : P ⟶ Q} (h : k = k')
    (p : P.pos) (d : Q.dir (k'.onPos p)) :
    k.onDir p (cast (congrArg Q.dir (congrArg (fun m ↦ m.onPos p) h.symm)) d) = k'.onDir p d := by
  subst h; rfl

/-- Explicit action of `MonoidalClosed.pre f` on directions. -/
lemma pre_app_onDir {P Q : PolynomialFunctor.{u, u}} (f : P ⟶ Q)
    (R : PolynomialFunctor.{u, u}) (φ : ((ihom Q).obj R).pos)
    (d : (i : P.pos) × R.dir ((f ≫ φ).onPos i)) :
    ((MonoidalClosed.pre f).app R).onDir φ
      (cast (congrArg ((ihom P).obj R).dir (pre_app_onPos f R φ).symm) d) =
      ⟨f.onPos d.1, d.2⟩ :=
  onDir_of_eq (pre_app_eq_explicit f R) φ d

/-- Conjugation isomorphism `[P, Q] ≅ [P', Q']` induced by polynomial isomorphisms `eP : P ≅ P'`
and `eQ : Q ≅ Q'`. -/
@[expose] def dirichletIHomIso {P P' Q Q' : PolynomialFunctor.{u, u}} (eP : P ≅ P') (eQ : Q ≅ Q') :
    (ihom P).obj Q ≅ (ihom P').obj Q' where
  hom :=
    { onPos := fun φ ↦ eP.inv ≫ φ ≫ eQ.hom
      onDir := fun φ d ↦ ⟨eP.inv.onPos d.1, eQ.hom.onDir (φ.onPos (eP.inv.onPos d.1)) d.2⟩ }
  inv :=
    { onPos := fun ψ ↦ eP.hom ≫ ψ ≫ eQ.inv
      onDir := fun ψ d ↦ ⟨eP.hom.onPos d.1, eQ.inv.onDir (ψ.onPos (eP.hom.onPos d.1)) d.2⟩ }
  hom_inv_id := by
    have hcomp :
        (⟨fun φ ↦ eP.inv ≫ φ ≫ eQ.hom,
          fun φ d ↦ ⟨eP.inv.onPos d.1, eQ.hom.onDir (φ.onPos (eP.inv.onPos d.1)) d.2⟩⟩ :
          (ihom P).obj Q ⟶ (ihom P').obj Q') =
        (MonoidalClosed.pre eP.inv).app Q ≫ (ihom P').map eQ.hom := by
      rw [pre_app_eq_explicit]; exact hom_ext rfl HEq.rfl
    have hcompInv :
        (⟨fun ψ ↦ eP.hom ≫ ψ ≫ eQ.inv,
          fun ψ d ↦ ⟨eP.hom.onPos d.1, eQ.inv.onDir (ψ.onPos (eP.hom.onPos d.1)) d.2⟩⟩ :
          (ihom P').obj Q' ⟶ (ihom P).obj Q) =
        (MonoidalClosed.pre eP.hom).app Q' ≫ (ihom P).map eQ.inv := by
      rw [pre_app_eq_explicit]; exact hom_ext rfl HEq.rfl
    rw [hcomp, hcompInv, Category.assoc]
    have hcomm : (ihom P').map eQ.hom ≫ (MonoidalClosed.pre eP.hom).app Q' =
        (MonoidalClosed.pre eP.hom).app Q ≫ (ihom P).map eQ.hom :=
      (MonoidalClosed.pre_comm_ihom_map eP.hom eQ.hom).symm
    rw [reassoc_of% hcomm, ← Functor.map_comp, Iso.hom_inv_id,
      _root_.CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
  inv_hom_id := by
    have hcomp :
        (⟨fun φ ↦ eP.inv ≫ φ ≫ eQ.hom,
          fun φ d ↦ ⟨eP.inv.onPos d.1, eQ.hom.onDir (φ.onPos (eP.inv.onPos d.1)) d.2⟩⟩ :
          (ihom P).obj Q ⟶ (ihom P').obj Q') =
        (MonoidalClosed.pre eP.inv).app Q ≫ (ihom P').map eQ.hom := by
      rw [pre_app_eq_explicit]; exact hom_ext rfl HEq.rfl
    have hcompInv :
        (⟨fun ψ ↦ eP.hom ≫ ψ ≫ eQ.inv,
          fun ψ d ↦ ⟨eP.hom.onPos d.1, eQ.inv.onDir (ψ.onPos (eP.hom.onPos d.1)) d.2⟩⟩ :
          (ihom P').obj Q' ⟶ (ihom P).obj Q) =
        (MonoidalClosed.pre eP.hom).app Q' ≫ (ihom P).map eQ.inv := by
      rw [pre_app_eq_explicit]; exact hom_ext rfl HEq.rfl
    rw [hcompInv, hcomp, Category.assoc]
    have hcomm : (ihom P).map eQ.inv ≫ (MonoidalClosed.pre eP.inv).app Q =
        (MonoidalClosed.pre eP.inv).app Q' ≫ (ihom P').map eQ.inv :=
      (MonoidalClosed.pre_comm_ihom_map eP.inv eQ.inv).symm
    rw [reassoc_of% hcomm, ← Functor.map_comp, Iso.inv_hom_id,
      _root_.CategoryTheory.Functor.map_id, Category.comp_id, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app]

@[simp, grind =] lemma dirichletIHomIso_hom_onPos
    {P P' Q Q' : PolynomialFunctor.{u, u}} (eP : P ≅ P') (eQ : Q ≅ Q')
    (φ : ((ihom P).obj Q).pos) :
    (dirichletIHomIso eP eQ).hom.onPos φ = eP.inv ≫ φ ≫ eQ.hom := rfl

@[simp, grind =] lemma dirichletIHomIso_hom_onDir
    {P P' Q Q' : PolynomialFunctor.{u, u}} (eP : P ≅ P') (eQ : Q ≅ Q')
    (φ : ((ihom P).obj Q).pos) (d : (i : P'.pos) × Q'.dir ((eP.inv ≫ φ ≫ eQ.hom).onPos i)) :
    (dirichletIHomIso eP eQ).hom.onDir φ d =
      ⟨eP.inv.onPos d.1, eQ.hom.onDir (φ.onPos (eP.inv.onPos d.1)) d.2⟩ := rfl

@[simp, grind =] lemma dirichletIHomIso_inv_onPos
    {P P' Q Q' : PolynomialFunctor.{u, u}} (eP : P ≅ P') (eQ : Q ≅ Q')
    (ψ : ((ihom P').obj Q').pos) :
    (dirichletIHomIso eP eQ).inv.onPos ψ = eP.hom ≫ ψ ≫ eQ.inv := rfl

@[simp, grind =] lemma dirichletIHomIso_inv_onDir
    {P P' Q Q' : PolynomialFunctor.{u, u}} (eP : P ≅ P') (eQ : Q ≅ Q')
    (ψ : ((ihom P').obj Q').pos) (d : (i : P.pos) × Q.dir ((eP.hom ≫ ψ ≫ eQ.inv).onPos i)) :
    (dirichletIHomIso eP eQ).inv.onDir ψ d =
      ⟨eP.hom.onPos d.1, eQ.inv.onDir (ψ.onPos (eP.hom.onPos d.1)) d.2⟩ := rfl

/-- The monoidal comparison morphism `[P₁, Q₁] ⊗ [P₂, Q₂] ⟶ [P₁ ⊗ P₂, Q₁ ⊗ Q₂]` sending a pair
`(φ₁, φ₂)` to its Dirichlet tensor product `φ₁ ⊗ₘ φ₂`. -/
@[expose] def dirichletIHomTensor (P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}) :
    (ihom P₁).obj Q₁ ⊗ (ihom P₂).obj Q₂ ⟶ (ihom (P₁ ⊗ P₂)).obj (Q₁ ⊗ Q₂) where
  onPos φ := φ.1 ⊗ₘ φ.2
  onDir _ d := (⟨d.1.1, d.2.1⟩, ⟨d.1.2, d.2.2⟩)

/-- Definitional unfolding of `dirichletIHomTensor`. -/
lemma dirichletIHomTensor_def (P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}) :
    dirichletIHomTensor P₁ Q₁ P₂ Q₂ =
      ⟨fun φ ↦ φ.1 ⊗ₘ φ.2, fun _ d ↦ (⟨d.1.1, d.2.1⟩, ⟨d.1.2, d.2.2⟩)⟩ := rfl

@[simp, grind =] lemma dirichletIHomTensor_onPos (P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u})
    (φ : ((ihom P₁).obj Q₁ ⊗ (ihom P₂).obj Q₂).pos) :
    (dirichletIHomTensor P₁ Q₁ P₂ Q₂).onPos φ = φ.1 ⊗ₘ φ.2 := rfl

@[simp, grind =] lemma dirichletIHomTensor_onDir (P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u})
    (φ : ((ihom P₁).obj Q₁ ⊗ (ihom P₂).obj Q₂).pos)
    (d : (i : (P₁ ⊗ P₂).pos) × (Q₁ ⊗ Q₂).dir ((φ.1 ⊗ₘ φ.2).onPos i)) :
    (dirichletIHomTensor P₁ Q₁ P₂ Q₂).onDir φ d = (⟨d.1.1, d.2.1⟩, ⟨d.1.2, d.2.2⟩) := rfl

/-- Characterization of `dirichletIHomTensor` as the curried transpose of evaluation paired with
the middle-four interchange morphism `tensorμ`. -/
theorem dirichletIHomTensor_eq_curry (P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}) :
    dirichletIHomTensor P₁ Q₁ P₂ Q₂ =
      MonoidalClosed.curry
        (tensorμ P₁ P₂ ((ihom P₁).obj Q₁) ((ihom P₂).obj Q₂) ≫
          ((ihom.ev P₁).app Q₁ ⊗ₘ (ihom.ev P₂).app Q₂)) :=
  hom_ext rfl HEq.rfl

/-- The monoidal unit map `yon ⟶ [yon, yon]` on Dirichlet internal homs. -/
@[expose] def dirichletIHomUnit : yon.{u, u} ⟶ (ihom yon.{u, u}).obj yon.{u, u} :=
  dirichletId yon.{u, u}

/-- Definitional unfolding of `dirichletIHomUnit`. -/
lemma dirichletIHomUnit_def :
    dirichletIHomUnit.{u} = dirichletId yon.{u, u} := rfl

@[simp, grind =] lemma dirichletIHomUnit_onPos (x : yon.{u, u}.pos) :
    dirichletIHomUnit.{u}.onPos x = 𝟙 yon.{u, u} := rfl

@[simp, grind =] lemma dirichletIHomUnit_onDir (x : yon.{u, u}.pos)
    (d : ((ihom yon.{u, u}).obj yon.{u, u}).dir (dirichletIHomUnit.{u}.onPos x)) :
    dirichletIHomUnit.{u}.onDir x d = PUnit.unit := rfl

/-- `dirichletIHomUnit` coincides with `(ihomYonIso yon).inv`. -/
theorem dirichletIHomUnit_eq_ihomYonIso_inv :
    dirichletIHomUnit.{u} = (ihomYonIso yon.{u, u}).inv :=
  hom_ext rfl HEq.rfl

/-- Functoriality of `dirichletIHomTensor` on enrichment identities. -/
theorem dirichletId_tensor (P₁ P₂ : PolynomialFunctor.{u, u}) :
    (dirichletId P₁ ⊗ₘ dirichletId P₂) ≫ dirichletIHomTensor P₁ P₁ P₂ P₂ =
      (λ_ yon.{u, u}).hom ≫ dirichletId (P₁ ⊗ P₂) :=
  hom_ext rfl HEq.rfl

/-- Interchange law expressing compatibility of `dirichletIHomTensor` with `dirichletComp`. -/
theorem dirichletIHomTensor_comp (P₁ Q₁ R₁ P₂ Q₂ R₂ : PolynomialFunctor.{u, u}) :
    tensorμ ((ihom P₁).obj Q₁) ((ihom Q₁).obj R₁) ((ihom P₂).obj Q₂) ((ihom Q₂).obj R₂) ≫
      (dirichletIHomTensor P₁ Q₁ P₂ Q₂ ⊗ₘ dirichletIHomTensor Q₁ R₁ Q₂ R₂) ≫
      dirichletComp (P₁ ⊗ P₂) (Q₁ ⊗ Q₂) (R₁ ⊗ R₂) =
      (dirichletComp P₁ Q₁ R₁ ⊗ₘ dirichletComp P₂ Q₂ R₂) ≫
        dirichletIHomTensor P₁ R₁ P₂ R₂ :=
  hom_ext rfl HEq.rfl

/-- Associativity of `dirichletIHomTensor` up to conjugation by the Dirichlet associator. -/
theorem dirichletIHomTensor_assoc (P₁ Q₁ P₂ Q₂ P₃ Q₃ : PolynomialFunctor.{u, u}) :
    (dirichletIHomTensor P₁ Q₁ P₂ Q₂ ▷ (ihom P₃).obj Q₃) ≫
      dirichletIHomTensor (P₁ ⊗ P₂) (Q₁ ⊗ Q₂) P₃ Q₃ ≫
      (dirichletIHomIso (α_ P₁ P₂ P₃) (α_ Q₁ Q₂ Q₃)).hom =
      (α_ ((ihom P₁).obj Q₁) ((ihom P₂).obj Q₂) ((ihom P₃).obj Q₃)).hom ≫
        ((ihom P₁).obj Q₁ ◁ dirichletIHomTensor P₂ Q₂ P₃ Q₃) ≫
        dirichletIHomTensor P₁ Q₁ (P₂ ⊗ P₃) (Q₂ ⊗ Q₃) :=
  hom_ext rfl HEq.rfl

/-- Symmetry of `dirichletIHomTensor` up to conjugation by the Dirichlet braiding. -/
theorem dirichletIHomTensor_braiding (P₁ Q₁ P₂ Q₂ : PolynomialFunctor.{u, u}) :
    (β_ ((ihom P₁).obj Q₁) ((ihom P₂).obj Q₂)).hom ≫
      dirichletIHomTensor P₂ Q₂ P₁ Q₁ ≫
      (dirichletIHomIso (β_ P₂ P₁) (β_ Q₂ Q₁)).hom =
      dirichletIHomTensor P₁ Q₁ P₂ Q₂ :=
  hom_ext rfl HEq.rfl

/-- Left unitality of `dirichletIHomTensor` with respect to `dirichletIHomUnit`. -/
theorem dirichletIHomTensor_leftUnitor (P Q : PolynomialFunctor.{u, u}) :
    (dirichletIHomUnit.{u} ▷ (ihom P).obj Q) ≫
      dirichletIHomTensor yon.{u, u} yon.{u, u} P Q ≫
      (dirichletIHomIso (λ_ P) (λ_ Q)).hom =
      (λ_ ((ihom P).obj Q)).hom :=
  hom_ext rfl HEq.rfl

/-- Right unitality of `dirichletIHomTensor` with respect to `dirichletIHomUnit`. -/
theorem dirichletIHomTensor_rightUnitor (P Q : PolynomialFunctor.{u, u}) :
    ((ihom P).obj Q ◁ dirichletIHomUnit.{u}) ≫
      dirichletIHomTensor P Q yon.{u, u} yon.{u, u} ≫
      (dirichletIHomIso (ρ_ P) (ρ_ Q)).hom =
      (ρ_ ((ihom P).obj Q)).hom :=
  hom_ext rfl HEq.rfl

/-- The canonical currying isomorphism `[A ⊗ P, Q] ≅ [A, [P, Q]]` for Dirichlet internal homs. -/
@[expose] def dirichletIHomCurryIso (A P Q : PolynomialFunctor.{u, u}) :
    (ihom (A ⊗ P)).obj Q ≅ (ihom A).obj ((ihom P).obj Q) where
  hom :=
    { onPos := fun φ ↦ dirichletHomEquiv A P Q φ
      onDir := fun _ d ↦ ⟨(d.1, d.2.1), d.2.2⟩ }
  inv :=
    { onPos := fun ψ ↦ (dirichletHomEquiv A P Q).symm ψ
      onDir := fun _ d ↦ ⟨d.1.1, ⟨d.1.2, d.2⟩⟩ }
  hom_inv_id := hom_ext rfl HEq.rfl
  inv_hom_id := hom_ext rfl HEq.rfl

@[simp, grind =] lemma dirichletIHomCurryIso_hom_onPos (A P Q : PolynomialFunctor.{u, u})
    (φ : ((ihom (A ⊗ P)).obj Q).pos) :
    (dirichletIHomCurryIso A P Q).hom.onPos φ = dirichletHomEquiv A P Q φ := rfl

@[simp, grind =] lemma dirichletIHomCurryIso_hom_onDir (A P Q : PolynomialFunctor.{u, u})
    (φ : ((ihom (A ⊗ P)).obj Q).pos)
    (d : (a : A.pos) × (p : P.pos) × Q.dir (φ.onPos (a, p))) :
    (dirichletIHomCurryIso A P Q).hom.onDir φ d = ⟨(d.1, d.2.1), d.2.2⟩ := rfl

@[simp, grind =] lemma dirichletIHomCurryIso_inv_onPos (A P Q : PolynomialFunctor.{u, u})
    (ψ : ((ihom A).obj ((ihom P).obj Q)).pos) :
    (dirichletIHomCurryIso A P Q).inv.onPos ψ = (dirichletHomEquiv A P Q).symm ψ := rfl

@[simp, grind =] lemma dirichletIHomCurryIso_inv_onDir (A P Q : PolynomialFunctor.{u, u})
    (ψ : ((ihom A).obj ((ihom P).obj Q)).pos)
    (d : (ap : (A ⊗ P).pos) × Q.dir ((ψ.onPos ap.1).onPos ap.2)) :
    (dirichletIHomCurryIso A P Q).inv.onDir ψ d = ⟨d.1.1, ⟨d.1.2, d.2⟩⟩ := rfl

/-- Covariant naturality of `dirichletIHomCurryIso` in the codomain `Q`. -/
theorem dirichletIHomCurryIso_natural_right (A P : PolynomialFunctor.{u, u})
    {Q Q' : PolynomialFunctor.{u, u}} (h : Q ⟶ Q') :
    (ihom (A ⊗ P)).map h ≫ (dirichletIHomCurryIso A P Q').hom =
      (dirichletIHomCurryIso A P Q).hom ≫ (ihom A).map ((ihom P).map h) :=
  hom_ext rfl HEq.rfl

/-- Contravariant naturality of `dirichletIHomCurryIso` in the first domain factor `A`. -/
theorem dirichletIHomCurryIso_natural_left {A' A : PolynomialFunctor.{u, u}} (f : A' ⟶ A)
    (P Q : PolynomialFunctor.{u, u}) :
    (MonoidalClosed.pre (f ▷ P)).app Q ≫ (dirichletIHomCurryIso A' P Q).hom =
      (dirichletIHomCurryIso A P Q).hom ≫ (MonoidalClosed.pre f).app ((ihom P).obj Q) := by
  rw [pre_app_eq_explicit, pre_app_eq_explicit]
  exact hom_ext rfl HEq.rfl

/-- Contravariant naturality of `dirichletIHomCurryIso` in the second domain factor `P`. -/
theorem dirichletIHomCurryIso_natural_middle (A : PolynomialFunctor.{u, u})
    {P' P : PolynomialFunctor.{u, u}} (g : P' ⟶ P) (Q : PolynomialFunctor.{u, u}) :
    (MonoidalClosed.pre (A ◁ g)).app Q ≫ (dirichletIHomCurryIso A P' Q).hom =
      (dirichletIHomCurryIso A P Q).hom ≫ (ihom A).map ((MonoidalClosed.pre g).app Q) := by
  rw [pre_app_eq_explicit, pre_app_eq_explicit]
  exact hom_ext rfl HEq.rfl

/-- Explicit action of `MonoidalClosed.curry' φ` on positions. -/
@[simp, grind =] lemma curry'_onPos {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q)
    (x : yon.{u, u}.pos) :
    (MonoidalClosed.curry' φ).onPos x = φ := rfl

/-- Explicit action of `MonoidalClosed.curry' φ` on directions. -/
@[simp, grind =] lemma curry'_onDir {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q)
    (x : yon.{u, u}.pos) (d : ((ihom P).obj Q).dir ((MonoidalClosed.curry' φ).onPos x)) :
    (MonoidalClosed.curry' φ).onDir x d = PUnit.unit := rfl

/-! ### Section 2: Coalgebra Equivalence from Polynomial Isomorphisms and `PolyCoalgCat` -/

private lemma coalg_eqToIso_hom_f {P : PolynomialFunctor.{u, u}} {a b : PolyCoalg P}
    (h : a = b) : (eqToIso h).hom.f = eqToHom (congrArg Endofunctor.Coalgebra.V h) := by
  subst h; rfl

namespace PolyCoalg

/-- An isomorphism `e : P ≅ Q` of polynomial functors induces an equivalence (in fact a strict
isomorphism) of coalgebra categories `PolyCoalg P ≌ PolyCoalg Q`. -/
@[expose] def equivOfIso {P Q : PolynomialFunctor.{u, u}} (e : P ≅ Q) :
    PolyCoalg P ≌ PolyCoalg Q where
  functor := map e.hom
  inverse := map e.inv
  unitIso := NatIso.ofComponents
    (fun c ↦ eqToIso (show c = (map e.hom ⋙ map e.inv).obj c by
      rw [← map_comp, e.hom_inv_id, map_id]; rfl))
    (fun {c d} f ↦ Endofunctor.Coalgebra.ext <| by
      rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.comp_f]
      dsimp only [Functor.id_map, Functor.comp_map]
      rw [coalg_eqToIso_hom_f, coalg_eqToIso_hom_f, map_map_f, map_map_f]
      change f.f = eqToHom (rfl : c.V = c.V) ≫ f.f ≫ eqToHom (rfl : d.V = d.V)
      simp)
  counitIso := NatIso.ofComponents
    (fun d ↦ eqToIso (show (map e.inv ⋙ map e.hom).obj d = d by
      rw [← map_comp, e.inv_hom_id, map_id]; rfl))
    (fun {c d} f ↦ Endofunctor.Coalgebra.ext <| by
      rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.comp_f]
      dsimp only [Functor.id_map, Functor.comp_map]
      rw [coalg_eqToIso_hom_f, coalg_eqToIso_hom_f, map_map_f, map_map_f]
      change f.f = eqToHom (rfl : c.V = c.V) ≫ f.f ≫ eqToHom (rfl : d.V = d.V)
      simp)
  functor_unitIso_comp c := Endofunctor.Coalgebra.ext <| by
    rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.id_f]
    dsimp only [NatIso.ofComponents_hom_app]
    rw [map_map_f, coalg_eqToIso_hom_f, coalg_eqToIso_hom_f]
    change eqToHom (rfl : c.V = c.V) ≫ eqToHom (rfl : c.V = c.V) = 𝟙 c.V
    simp

@[simp] lemma equivOfIso_functor {P Q : PolynomialFunctor.{u, u}} (e : P ≅ Q) :
    (equivOfIso e).functor = map e.hom := rfl

@[simp] lemma equivOfIso_inverse {P Q : PolynomialFunctor.{u, u}} (e : P ≅ Q) :
    (equivOfIso e).inverse = map e.inv := rfl

end PolyCoalg

/-- Wrapper type whose objects are polynomial functors in `PolynomialFunctor.{u, u}`, carrying the
bicategory structure `PolyCoalgCat` whose 1-morphisms `P ⟶ Q` are `[P, Q]`-coalgebras and whose
2-morphisms are coalgebra homomorphisms. -/
structure PolyCoalgCat where
  /-- The underlying polynomial functor. -/
  as : PolynomialFunctor.{u, u}

namespace PolyCoalgCat

/-- Construct an object of `PolyCoalgCat` from a polynomial functor. -/
@[expose] def of (P : PolynomialFunctor.{u, u}) : PolyCoalgCat.{u} := ⟨P⟩

@[simp] lemma of_as (P : PolynomialFunctor.{u, u}) : (of P).as = P := rfl

@[simp] lemma mk_as (P : PolyCoalgCat.{u}) : mk P.as = P := rfl

@[ext] lemma ext {P Q : PolyCoalgCat.{u}} (h : P.as = Q.as) : P = Q := by
  cases P; cases Q; congr

/-- The bicategory structure on `PolyCoalgCat.{u}`: 1-cells `P ⟶ Q` are `[P, Q]`-coalgebras,
2-cells are coalgebra homomorphisms, identities are `PUnit`-state coalgebras selecting `𝟙 P.as`,
and horizontal composition takes product state spaces along `dirichletComp`. -/
instance instBicategory : Bicategory.{u, u + 1, u + 1} PolyCoalgCat.{u} where
  Hom P Q := PolyCoalg ((ihom P.as).obj Q.as)
  id P := (PolyCoalg.map (dirichletId P.as)).obj PolyCoalg.unit
  comp {P Q R} f g :=
    (PolyCoalg.map (dirichletComp P.as Q.as R.as)).obj (PolyCoalg.tensor f g)
  homCategory P Q := (inferInstance : Category.{u} (PolyCoalg ((ihom P.as).obj Q.as)))
  whiskerLeft {P Q R} f {g h} η :=
    (PolyCoalg.map (dirichletComp P.as Q.as R.as)).map (PolyCoalg.tensorHom (𝟙 f) η)
  whiskerRight {P Q R} {f g} η h :=
    (PolyCoalg.map (dirichletComp P.as Q.as R.as)).map (PolyCoalg.tensorHom η (𝟙 h))
  associator {P Q R S} f g h :=
    { hom := PolyCoalg.homMk (fun x ↦ (x.1.1, (x.1.2, x.2))) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      inv := PolyCoalg.homMk (fun x ↦ ((x.1, x.2.1), x.2.2)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      hom_inv_id := Endofunctor.Coalgebra.ext <| by ext ⟨⟨_, _⟩, _⟩; rfl
      inv_hom_id := Endofunctor.Coalgebra.ext <| by ext ⟨_, ⟨_, _⟩⟩; rfl }
  leftUnitor {P Q} f :=
    { hom := PolyCoalg.homMk (fun x ↦ x.2) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      inv := PolyCoalg.homMk (fun s ↦ (PUnit.unit, s)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      hom_inv_id := Endofunctor.Coalgebra.ext <| by ext ⟨⟨⟩, _⟩; rfl
      inv_hom_id := Endofunctor.Coalgebra.ext <| by ext _; rfl }
  rightUnitor {P Q} f :=
    { hom := PolyCoalg.homMk (fun x ↦ x.1) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      inv := PolyCoalg.homMk (fun s ↦ (s, PUnit.unit)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      hom_inv_id := Endofunctor.Coalgebra.ext <| by ext ⟨_, ⟨⟩⟩; rfl
      inv_hom_id := Endofunctor.Coalgebra.ext <| by ext _; rfl }
  whiskerLeft_id := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨_, _⟩; rfl)
  whiskerLeft_comp := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨_, _⟩; rfl)
  id_whiskerLeft := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨⟨⟩, _⟩; rfl)
  comp_whiskerLeft := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨⟨_, _⟩, _⟩; rfl)
  id_whiskerRight := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨_, _⟩; rfl)
  comp_whiskerRight := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨_, _⟩; rfl)
  whiskerRight_id := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨_, ⟨⟩⟩; rfl)
  whiskerRight_comp := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨_, ⟨_, _⟩⟩; rfl)
  whisker_assoc := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨⟨_, _⟩, _⟩; rfl)
  whisker_exchange := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨_, _⟩; rfl)
  pentagon := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl)
  triangle := by intros; exact Endofunctor.Coalgebra.ext (by ext ⟨⟨_, ⟨⟩⟩, _⟩; rfl)

/-- Extensionality for 2-cells in `PolyCoalgCat`: two coalgebra morphisms are equal if they agree
on every state. -/
@[ext] lemma hom₂_ext {P Q : PolyCoalgCat.{u}} {f g : P ⟶ Q} {η θ : f ⟶ g}
    (h : ∀ s : f.V, η.f s = θ.f s) : η = θ :=
  Endofunctor.Coalgebra.ext <| by ext s; exact h s

/-- Definitional unfolding of the identity 1-cell in `PolyCoalgCat`. -/
lemma id_def (P : PolyCoalgCat.{u}) :
    (𝟙 P : P ⟶ P) = (PolyCoalg.map (dirichletId P.as)).obj PolyCoalg.unit := rfl

/-- Definitional unfolding of horizontal composition in `PolyCoalgCat`. -/
lemma comp_def {P Q R : PolyCoalgCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g : P ⟶ R) =
      (PolyCoalg.map (dirichletComp P.as Q.as R.as)).obj (PolyCoalg.tensor f g) := rfl

@[simp, grind =] lemma id_V (P : PolyCoalgCat.{u}) : (𝟙 P : P ⟶ P).V = PUnit.{u + 1} := rfl

@[simp, grind =] lemma id_readout (P : PolyCoalgCat.{u}) (s : PUnit.{u + 1}) :
    PolyCoalg.readout (𝟙 P : P ⟶ P) s = 𝟙 P.as := rfl

@[simp, grind =] lemma id_update (P : PolyCoalgCat.{u}) (s : PUnit.{u + 1})
    (d : ((ihom P.as).obj P.as).dir (𝟙 P.as)) :
    PolyCoalg.update (𝟙 P : P ⟶ P) s d = PUnit.unit := rfl

@[simp, grind =] lemma comp_V {P Q R : PolyCoalgCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).V = (f.V × g.V) := rfl

@[simp, grind =] lemma comp_readout {P Q R : PolyCoalgCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (st : f.V × g.V) :
    PolyCoalg.readout (f ≫ g) st = f.readout st.1 ≫ g.readout st.2 := rfl

@[simp, grind =] lemma comp_update {P Q R : PolyCoalgCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (st : f.V × g.V) (d : (i : P.as.pos) × R.as.dir ((f.readout st.1 ≫ g.readout st.2).onPos i)) :
    PolyCoalg.update (f ≫ g) st d =
      (f.update st.1 ⟨d.1, (g.readout st.2).onDir ((f.readout st.1).onPos d.1) d.2⟩,
       g.update st.2 ⟨(f.readout st.1).onPos d.1, d.2⟩) := rfl

/-- Helper constructor for a 1-cell `P ⟶ Q` in `PolyCoalgCat` from a state space `S`, a family
of polynomial morphisms `S → (P.as ⟶ Q.as)`, and a state-update map. -/
@[expose] def homMk {P Q : PolyCoalgCat.{u}} (S : Type u) (readout : S → (P.as ⟶ Q.as))
    (update : ∀ s : S, (i : P.as.pos) → Q.as.dir ((readout s).onPos i) → S) : P ⟶ Q :=
  PolyCoalg.mk' S readout (fun s d ↦ update s d.1 d.2)

@[simp, grind =] lemma homMk_V {P Q : PolyCoalgCat.{u}} (S : Type u)
    (readout : S → (P.as ⟶ Q.as))
    (update : ∀ s : S, (i : P.as.pos) → Q.as.dir ((readout s).onPos i) → S) :
    (homMk S readout update).V = S := rfl

@[simp, grind =] lemma homMk_readout {P Q : PolyCoalgCat.{u}} (S : Type u)
    (readout : S → (P.as ⟶ Q.as))
    (update : ∀ s : S, (i : P.as.pos) → Q.as.dir ((readout s).onPos i) → S) (s : S) :
    PolyCoalg.readout (homMk S readout update) s = readout s := rfl

@[simp, grind =] lemma homMk_update {P Q : PolyCoalgCat.{u}} (S : Type u)
    (readout : S → (P.as ⟶ Q.as))
    (update : ∀ s : S, (i : P.as.pos) → Q.as.dir ((readout s).onPos i) → S) (s : S)
    (d : (i : P.as.pos) × Q.as.dir ((readout s).onPos i)) :
    PolyCoalg.update (homMk S readout update) s d = update s d.1 d.2 := rfl

@[simp] lemma whiskerLeft_f_apply {P Q R : PolyCoalgCat.{u}} (f : P ⟶ Q) {g h : Q ⟶ R}
    (η : g ⟶ h) (st : f.V × g.V) :
    dsimp% (Bicategory.whiskerLeft f η).f st = (st.1, η.f st.2) := rfl

@[simp] lemma whiskerRight_f_apply {P Q R : PolyCoalgCat.{u}} {f g : P ⟶ Q}
    (η : f ⟶ g) (h : Q ⟶ R) (st : f.V × h.V) :
    dsimp% (Bicategory.whiskerRight η h).f st = (η.f st.1, st.2) := rfl

@[simp] lemma associator_hom_f_apply {P Q R S : PolyCoalgCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (h : R ⟶ S) (x : (f.V × g.V) × h.V) :
    dsimp% (Bicategory.associator f g h).hom.f x = (x.1.1, (x.1.2, x.2)) := rfl

@[simp] lemma associator_inv_f_apply {P Q R S : PolyCoalgCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (h : R ⟶ S) (x : f.V × (g.V × h.V)) :
    dsimp% (Bicategory.associator f g h).inv.f x = ((x.1, x.2.1), x.2.2) := rfl

@[simp] lemma leftUnitor_hom_f_apply {P Q : PolyCoalgCat.{u}} (f : P ⟶ Q)
    (x : PUnit.{u + 1} × f.V) :
    dsimp% (Bicategory.leftUnitor f).hom.f x = x.2 := rfl

@[simp] lemma leftUnitor_inv_f_apply {P Q : PolyCoalgCat.{u}} (f : P ⟶ Q) (s : f.V) :
    dsimp% (Bicategory.leftUnitor f).inv.f s = (PUnit.unit, s) := rfl

@[simp] lemma rightUnitor_hom_f_apply {P Q : PolyCoalgCat.{u}} (f : P ⟶ Q)
    (x : f.V × PUnit.{u + 1}) :
    dsimp% (Bicategory.rightUnitor f).hom.f x = x.1 := rfl

@[simp] lemma rightUnitor_inv_f_apply {P Q : PolyCoalgCat.{u}} (f : P ⟶ Q) (s : f.V) :
    dsimp% (Bicategory.rightUnitor f).inv.f s = (s, PUnit.unit) := rfl

/-- The associator of `PolyCoalgCat` agrees on underlying state maps with `PolyCoalg.associatorIso`.
-/
theorem associator_f_eq_polyCoalg {P Q R S : PolyCoalgCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (h : R ⟶ S) :
    (Bicategory.associator f g h).hom.f = (PolyCoalg.associatorIso f g h).hom.f := rfl

/-- The left unitor of `PolyCoalgCat` agrees on underlying state maps with
`PolyCoalg.leftUnitorIso`. -/
theorem leftUnitor_f_eq_polyCoalg {P Q : PolyCoalgCat.{u}} (f : P ⟶ Q) :
    (Bicategory.leftUnitor f).hom.f = (PolyCoalg.leftUnitorIso f).hom.f := rfl

/-- The right unitor of `PolyCoalgCat` agrees on underlying state maps with
`PolyCoalg.rightUnitorIso`. -/
theorem rightUnitor_f_eq_polyCoalg {P Q : PolyCoalgCat.{u}} (f : P ⟶ Q) :
    (Bicategory.rightUnitor f).hom.f = (PolyCoalg.rightUnitorIso f).hom.f := rfl

/-- Build a 2-isomorphism `f ≅ g` in `PolyCoalgCat` from an equivalence of state spaces preserving
readout and update. -/
@[expose] def hom₂IsoMk {P Q : PolyCoalgCat.{u}} {f g : P ⟶ Q} (e : f.V ≃ g.V)
    (hRead : ∀ s : f.V, f.readout s = g.readout (e s))
    (hUpd : ∀ (s : f.V) (d : ((ihom P.as).obj Q.as).dir (g.readout (e s))),
      e (f.update s (cast (congrArg ((ihom P.as).obj Q.as).dir (hRead s).symm) d)) =
        g.update (e s) d) : f ≅ g where
  hom := PolyCoalg.homMk e hRead hUpd
  inv := PolyCoalg.homMk e.symm
    (fun t ↦ by simpa using (hRead (e.symm t)).symm)
    (fun t d ↦ by
      apply e.injective
      rw [e.apply_symm_apply]
      have hsub : ∀ {s' : g.V} (_hs : e (e.symm t) = s')
          (hr : f.readout (e.symm t) = g.readout s')
          (d' : ((ihom P.as).obj Q.as).dir (f.readout (e.symm t))),
          e (f.update (e.symm t) d') =
            g.update s' (cast (congrArg ((ihom P.as).obj Q.as).dir hr) d') := by
        intro s' _hs hr d'
        subst _hs
        have h := hUpd (e.symm t) (cast (congrArg ((ihom P.as).obj Q.as).dir hr) d')
        have hcast :
            ∀ {p q : ((ihom P.as).obj Q.as).pos} (hp : p = q) (hq : q = p)
              (x : ((ihom P.as).obj Q.as).dir p),
              cast (congrArg ((ihom P.as).obj Q.as).dir hq)
                (cast (congrArg ((ihom P.as).obj Q.as).dir hp) x) = x := by
          intro p q hp hq x
          subst hp
          rfl
        rw [hcast hr (hRead (e.symm t)).symm d'] at h
        exact h
      exact (hsub (e.apply_symm_apply t) (by simpa using hRead (e.symm t)) d).symm)
  hom_inv_id := by ext s; exact e.symm_apply_apply s
  inv_hom_id := by ext t; exact e.apply_symm_apply t

@[simp] lemma hom₂IsoMk_hom_f_apply {P Q : PolyCoalgCat.{u}} {f g : P ⟶ Q} (e : f.V ≃ g.V)
    (hRead hUpd) (s : f.V) : dsimp% (hom₂IsoMk e hRead hUpd).hom.f s = e s := rfl

@[simp] lemma hom₂IsoMk_inv_f_apply {P Q : PolyCoalgCat.{u}} {f g : P ⟶ Q} (e : f.V ≃ g.V)
    (hRead hUpd) (t : g.V) : dsimp% (hom₂IsoMk e hRead hUpd).inv.f t = e.symm t := rfl

/-- Horizontal composition as a functor `(P ⟶ Q) × (Q ⟶ R) ⥤ (P ⟶ R)`. -/
@[expose] def compFunctor (P Q R : PolyCoalgCat.{u}) : (P ⟶ Q) × (Q ⟶ R) ⥤ (P ⟶ R) :=
  PolyCoalg.tensorFunctor ((ihom P.as).obj Q.as) ((ihom Q.as).obj R.as) ⋙
    PolyCoalg.map (dirichletComp P.as Q.as R.as)

@[simp] lemma compFunctor_obj (P Q R : PolyCoalgCat.{u}) (fg : (P ⟶ Q) × (Q ⟶ R)) :
    (compFunctor P Q R).obj fg = fg.1 ≫ fg.2 := rfl

@[simp] lemma compFunctor_map_f_apply (P Q R : PolyCoalgCat.{u})
    {fg₁ fg₂ : (P ⟶ Q) × (Q ⟶ R)} (ηθ : fg₁ ⟶ fg₂) (st : fg₁.1.V × fg₁.2.V) :
    dsimp% ((compFunctor P Q R).map ηθ).f st = (ηθ.1.f st.1, ηθ.2.f st.2) := rfl

/-- The stateless (one-state `PUnit`) 1-cell `P ⟶ Q` in `PolyCoalgCat` determined by a polynomial
morphism `φ : P.as ⟶ Q.as`. -/
@[expose] def ofHom {P Q : PolyCoalgCat.{u}} (φ : P.as ⟶ Q.as) : P ⟶ Q :=
  (PolyCoalg.map (MonoidalClosed.curry' φ)).obj PolyCoalg.unit

/-- Definitional unfolding of `ofHom`. -/
lemma ofHom_def {P Q : PolyCoalgCat.{u}} (φ : P.as ⟶ Q.as) :
    ofHom φ = (PolyCoalg.map (MonoidalClosed.curry' φ)).obj PolyCoalg.unit := rfl

@[simp, grind =] lemma ofHom_V {P Q : PolyCoalgCat.{u}} (φ : P.as ⟶ Q.as) :
    (ofHom φ).V = PUnit.{u + 1} := rfl

@[simp, grind =] lemma ofHom_readout {P Q : PolyCoalgCat.{u}} (φ : P.as ⟶ Q.as)
    (s : PUnit.{u + 1}) : PolyCoalg.readout (ofHom φ) s = φ := rfl

@[simp, grind =] lemma ofHom_update {P Q : PolyCoalgCat.{u}} (φ : P.as ⟶ Q.as)
    (s : PUnit.{u + 1}) (d : ((ihom P.as).obj Q.as).dir φ) :
    PolyCoalg.update (ofHom φ) s d = PUnit.unit := rfl

/-- `ofHom` maps the identity polynomial morphism strictly to the identity 1-cell. -/
theorem ofHom_id (P : PolyCoalgCat.{u}) : ofHom (𝟙 P.as) = 𝟙 P := rfl

/-- Composition 2-isomorphism `ofHom (φ ≫ ψ) ≅ ofHom φ ≫ ofHom ψ` for stateless 1-cells. -/
@[expose] def ofHomCompIso {P Q R : PolyCoalgCat.{u}} (φ : P.as ⟶ Q.as) (ψ : Q.as ⟶ R.as) :
    ofHom (φ ≫ ψ) ≅ ofHom φ ≫ ofHom ψ where
  hom := PolyCoalg.homMk (fun _ ↦ (PUnit.unit, PUnit.unit)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  inv := PolyCoalg.homMk (fun _ ↦ PUnit.unit) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := by ext ⟨⟩; rfl
  inv_hom_id := by ext ⟨⟨⟩, ⟨⟩⟩; rfl

@[simp] lemma ofHomCompIso_hom_f_apply {P Q R : PolyCoalgCat.{u}} (φ : P.as ⟶ Q.as)
    (ψ : Q.as ⟶ R.as) (u : PUnit.{u + 1}) :
    dsimp% (ofHomCompIso φ ψ).hom.f u = (PUnit.unit, PUnit.unit) := rfl

@[simp] lemma ofHomCompIso_inv_f_apply {P Q R : PolyCoalgCat.{u}} (φ : P.as ⟶ Q.as)
    (ψ : Q.as ⟶ R.as) (u : PUnit.{u + 1} × PUnit.{u + 1}) :
    dsimp% (ofHomCompIso φ ψ).inv.f u = PUnit.unit := rfl

/-- Any polynomial isomorphism `e : P.as ≅ Q.as` lifts to an adjoint equivalence in the bicategory
`PolyCoalgCat`. -/
@[expose] def ofIso {P Q : PolyCoalgCat.{u}} (e : P.as ≅ Q.as) : Bicategory.Equivalence P Q where
  hom := ofHom e.hom
  inv := ofHom e.inv
  unit := (eqToIso (by rw [← ofHom_id, ← e.hom_inv_id])) ≪≫ ofHomCompIso e.hom e.inv
  counit := (ofHomCompIso e.inv e.hom).symm ≪≫ eqToIso (by rw [e.inv_hom_id, ofHom_id])
  left_triangle := by ext; rfl

@[simp] lemma ofIso_hom {P Q : PolyCoalgCat.{u}} (e : P.as ≅ Q.as) :
    (ofIso e).hom = ofHom e.hom := rfl

@[simp] lemma ofIso_inv {P Q : PolyCoalgCat.{u}} (e : P.as ≅ Q.as) :
    (ofIso e).inv = ofHom e.inv := rfl

/-! ### Section 3: Symmetric Monoidal Closed Structure on `PolyCoalgCat` -/

/-- Dirichlet tensor product on objects of `PolyCoalgCat`. -/
@[expose] def tensorObj (P Q : PolyCoalgCat.{u}) : PolyCoalgCat.{u} := ⟨P.as ⊗ Q.as⟩

/-- Monoidal unit object `yon` in `PolyCoalgCat`. -/
@[expose] def tensorUnit : PolyCoalgCat.{u} := ⟨yon.{u, u}⟩

@[simp] lemma tensorObj_as (P Q : PolyCoalgCat.{u}) : (tensorObj P Q).as = P.as ⊗ Q.as := rfl

@[simp] lemma tensorUnit_as : tensorUnit.{u}.as = yon.{u, u} := rfl

/-- Dirichlet tensor product of 1-cells in `PolyCoalgCat`. -/
@[expose] def tensorHom {P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    P₁.tensorObj P₂ ⟶ Q₁.tensorObj Q₂ :=
  (PolyCoalg.map (dirichletIHomTensor P₁.as Q₁.as P₂.as Q₂.as)).obj (PolyCoalg.tensor f g)

/-- Definitional unfolding of `PolyCoalgCat.tensorHom`. -/
lemma tensorHom_def {P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    tensorHom f g =
      (PolyCoalg.map (dirichletIHomTensor P₁.as Q₁.as P₂.as Q₂.as)).obj (PolyCoalg.tensor f g) :=
  rfl

@[simp, grind =] lemma tensorHom_V {P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    (tensorHom f g).V = (f.V × g.V) := rfl

@[simp, grind =] lemma tensorHom_readout {P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}}
    (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) (st : f.V × g.V) :
    (tensorHom f g).readout st = f.readout st.1 ⊗ₘ g.readout st.2 := rfl

@[simp, grind =] lemma tensorHom_update {P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}}
    (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) (st : f.V × g.V)
    (d : (i : (P₁.as ⊗ P₂.as).pos) ×
      (Q₁.as ⊗ Q₂.as).dir ((f.readout st.1 ⊗ₘ g.readout st.2).onPos i)) :
    (tensorHom f g).update st d =
      (f.update st.1 ⟨d.1.1, d.2.1⟩, g.update st.2 ⟨d.1.2, d.2.2⟩) := rfl

/-- Dirichlet tensor product of 2-cells in `PolyCoalgCat`. -/
@[expose] def tensorHom₂ {P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}} {f₁ f₂ : P₁ ⟶ Q₁} {g₁ g₂ : P₂ ⟶ Q₂}
    (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) : tensorHom f₁ g₁ ⟶ tensorHom f₂ g₂ :=
  (PolyCoalg.map (dirichletIHomTensor P₁.as Q₁.as P₂.as Q₂.as)).map (PolyCoalg.tensorHom η θ)

@[simp] lemma tensorHom₂_f_apply {P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}}
    {f₁ f₂ : P₁ ⟶ Q₁} {g₁ g₂ : P₂ ⟶ Q₂} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) (st : f₁.V × g₁.V) :
    dsimp% (tensorHom₂ η θ).f st = (η.f st.1, θ.f st.2) := rfl

/-- The tensor product functor on hom-categories
`(P₁ ⟶ Q₁) × (P₂ ⟶ Q₂) ⥤ (P₁ ⊗ P₂ ⟶ Q₁ ⊗ Q₂)` in `PolyCoalgCat`. -/
@[expose] def tensorHomFunctor (P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}) :
    (P₁ ⟶ Q₁) × (P₂ ⟶ Q₂) ⥤ (P₁.tensorObj P₂ ⟶ Q₁.tensorObj Q₂) :=
  PolyCoalg.tensorFunctor ((ihom P₁.as).obj Q₁.as) ((ihom P₂.as).obj Q₂.as) ⋙
    PolyCoalg.map (dirichletIHomTensor P₁.as Q₁.as P₂.as Q₂.as)

@[simp] lemma tensorHomFunctor_obj (P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u})
    (fg : (P₁ ⟶ Q₁) × (P₂ ⟶ Q₂)) :
    (tensorHomFunctor P₁ Q₁ P₂ Q₂).obj fg = tensorHom fg.1 fg.2 := rfl

@[simp] lemma tensorHomFunctor_map (P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u})
    {fg₁ fg₂ : (P₁ ⟶ Q₁) × (P₂ ⟶ Q₂)} (ηθ : fg₁ ⟶ fg₂) :
    (tensorHomFunctor P₁ Q₁ P₂ Q₂).map ηθ = tensorHom₂ ηθ.1 ηθ.2 := rfl

/-- Compatibility 2-isomorphism of `tensorHom` with identity 1-cells. -/
@[expose] def tensorIdIso (P Q : PolyCoalgCat.{u}) :
    tensorHom (𝟙 P) (𝟙 Q) ≅ 𝟙 (P.tensorObj Q) where
  hom := PolyCoalg.homMk (fun _ ↦ PUnit.unit) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  inv := PolyCoalg.homMk (fun _ ↦ (PUnit.unit, PUnit.unit)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := by ext ⟨⟨⟩, ⟨⟩⟩; rfl
  inv_hom_id := by ext ⟨⟩; rfl

@[simp] lemma tensorIdIso_hom_f_apply (P Q : PolyCoalgCat.{u})
    (x : PUnit.{u + 1} × PUnit.{u + 1}) :
    dsimp% (tensorIdIso P Q).hom.f x = PUnit.unit := rfl

@[simp] lemma tensorIdIso_inv_f_apply (P Q : PolyCoalgCat.{u}) (x : PUnit.{u + 1}) :
    dsimp% (tensorIdIso P Q).inv.f x = (PUnit.unit, PUnit.unit) := rfl

/-- Interchange 2-isomorphism `tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) ≅ tensorHom f₁ f₂ ≫ tensorHom g₁ g₂`
making the tensor product pseudofunctorial on `PolyCoalgCat`. -/
@[expose] def tensorCompIso {P₁ Q₁ R₁ P₂ Q₂ R₂ : PolyCoalgCat.{u}}
    (f₁ : P₁ ⟶ Q₁) (g₁ : Q₁ ⟶ R₁) (f₂ : P₂ ⟶ Q₂) (g₂ : Q₂ ⟶ R₂) :
    tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) ≅ tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ where
  hom := PolyCoalg.homMk (fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  inv := PolyCoalg.homMk (fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  inv_hom_id := by ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

@[simp] lemma tensorCompIso_hom_f_apply {P₁ Q₁ R₁ P₂ Q₂ R₂ : PolyCoalgCat.{u}}
    (f₁ : P₁ ⟶ Q₁) (g₁ : Q₁ ⟶ R₁) (f₂ : P₂ ⟶ Q₂) (g₂ : Q₂ ⟶ R₂)
    (x : (f₁.V × g₁.V) × (f₂.V × g₂.V)) :
    dsimp% (tensorCompIso f₁ g₁ f₂ g₂).hom.f x = ((x.1.1, x.2.1), (x.1.2, x.2.2)) := rfl

@[simp] lemma tensorCompIso_inv_f_apply {P₁ Q₁ R₁ P₂ Q₂ R₂ : PolyCoalgCat.{u}}
    (f₁ : P₁ ⟶ Q₁) (g₁ : Q₁ ⟶ R₁) (f₂ : P₂ ⟶ Q₂) (g₂ : Q₂ ⟶ R₂)
    (x : (f₁.V × f₂.V) × (g₁.V × g₂.V)) :
    dsimp% (tensorCompIso f₁ g₁ f₂ g₂).inv.f x = ((x.1.1, x.2.1), (x.1.2, x.2.2)) := rfl

/-- The Dirichlet tensor product assembled as a pseudofunctor
`PolyCoalgCat.{u} × PolyCoalgCat.{u} ⥤ᵖ PolyCoalgCat.{u}`. -/
@[expose] def tensorPseudofunctor :
    Pseudofunctor (PolyCoalgCat.{u} × PolyCoalgCat.{u}) PolyCoalgCat.{u} where
  obj X := X.1.tensorObj X.2
  map f := tensorHom f.1 f.2
  map₂ η := tensorHom₂ η.1 η.2
  map₂_id := by intros; ext ⟨_, _⟩; rfl
  map₂_comp := by intros; ext ⟨_, _⟩; rfl
  mapId X := tensorIdIso X.1 X.2
  mapComp f g := tensorCompIso f.1 g.1 f.2 g.2
  map₂_whisker_left := by intros; ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  map₂_whisker_right := by intros; ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  map₂_associator := by intros; ext ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; rfl
  map₂_left_unitor := by intros; ext ⟨⟨⟨⟩, _⟩, ⟨⟨⟩, _⟩⟩; rfl
  map₂_right_unitor := by intros; ext ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩; rfl

@[simp] lemma tensorPseudofunctor_obj (X : PolyCoalgCat.{u} × PolyCoalgCat.{u}) :
    tensorPseudofunctor.obj X = X.1.tensorObj X.2 := rfl

@[simp] lemma tensorPseudofunctor_map {X Y : PolyCoalgCat.{u} × PolyCoalgCat.{u}} (f : X ⟶ Y) :
    tensorPseudofunctor.map f = tensorHom f.1 f.2 := rfl

@[simp] lemma tensorPseudofunctor_map₂ {X Y : PolyCoalgCat.{u} × PolyCoalgCat.{u}}
    {f g : X ⟶ Y} (η : f ⟶ g) :
    tensorPseudofunctor.map₂ η = tensorHom₂ η.1 η.2 := rfl

/-- Compatibility of `ofHom` with `tensorHom`: tensoring stateless 1-cells yields a 2-isomorphism
`tensorHom (ofHom φ) (ofHom ψ) ≅ ofHom (φ ⊗ₘ ψ)`. -/
@[expose] def ofHomTensorIso {P₁ Q₁ P₂ Q₂ : PolyCoalgCat.{u}}
    (φ : P₁.as ⟶ Q₁.as) (ψ : P₂.as ⟶ Q₂.as) :
    tensorHom (ofHom φ) (ofHom ψ) ≅ ofHom (φ ⊗ₘ ψ) where
  hom := PolyCoalg.homMk (fun _ ↦ PUnit.unit) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  inv := PolyCoalg.homMk (fun _ ↦ (PUnit.unit, PUnit.unit)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  hom_inv_id := by ext ⟨⟨⟩, ⟨⟩⟩; rfl
  inv_hom_id := by ext ⟨⟩; rfl

/-- Associator adjoint equivalence `((P ⊗ Q) ⊗ R) ≌ (P ⊗ (Q ⊗ R))` in `PolyCoalgCat`. -/
@[expose] def tensorAssociatorEquiv (P Q R : PolyCoalgCat.{u}) :
    Bicategory.Equivalence ((P.tensorObj Q).tensorObj R) (P.tensorObj (Q.tensorObj R)) :=
  ofIso (α_ P.as Q.as R.as)

/-- Left unitor adjoint equivalence `(tensorUnit ⊗ P) ≌ P` in `PolyCoalgCat`. -/
@[expose] def tensorLeftUnitorEquiv (P : PolyCoalgCat.{u}) :
    Bicategory.Equivalence (tensorUnit.tensorObj P) P :=
  ofIso (λ_ P.as)

/-- Right unitor adjoint equivalence `(P ⊗ tensorUnit) ≌ P` in `PolyCoalgCat`. -/
@[expose] def tensorRightUnitorEquiv (P : PolyCoalgCat.{u}) :
    Bicategory.Equivalence (P.tensorObj tensorUnit) P :=
  ofIso (ρ_ P.as)

/-- Symmetric braiding adjoint equivalence `(P ⊗ Q) ≌ (Q ⊗ P)` in `PolyCoalgCat`. -/
@[expose] def tensorBraidingEquiv (P Q : PolyCoalgCat.{u}) :
    Bicategory.Equivalence (P.tensorObj Q) (Q.tensorObj P) :=
  ofIso (β_ P.as Q.as)

/-- Symmetry involution 2-isomorphism
`(tensorBraidingEquiv P Q).hom ≫ (tensorBraidingEquiv Q P).hom ≅ 𝟙 (P ⊗ Q)`. -/
@[expose] def tensorBraidingSymmIso (P Q : PolyCoalgCat.{u}) :
    (tensorBraidingEquiv P Q).hom ≫ (tensorBraidingEquiv Q P).hom ≅ 𝟙 (P.tensorObj Q) :=
  (ofHomCompIso (β_ P.as Q.as).hom (β_ Q.as P.as).hom).symm ≪≫
    eqToIso (by rw [SymmetricCategory.symmetry, ofHom_id]; rfl)

/-- Internal hom object `[P, Q]` in `PolyCoalgCat`. -/
@[expose] def ihomObj (P Q : PolyCoalgCat.{u}) : PolyCoalgCat.{u} := ⟨(ihom P.as).obj Q.as⟩

@[simp] lemma ihomObj_as (P Q : PolyCoalgCat.{u}) : (ihomObj P Q).as = (ihom P.as).obj Q.as := rfl

/-- The monoidal closed hom-tensor equivalence of hom-categories
`(A ⊗ P ⟶ Q) ≌ (A ⟶ [P, Q])` in `PolyCoalgCat`, induced by `dirichletIHomCurryIso`. -/
@[expose] def homTensorEquiv (A P Q : PolyCoalgCat.{u}) :
    (A.tensorObj P ⟶ Q) ≌ (A ⟶ P.ihomObj Q) :=
  PolyCoalg.equivOfIso (dirichletIHomCurryIso A.as P.as Q.as)

@[simp] lemma homTensorEquiv_functor (A P Q : PolyCoalgCat.{u}) :
    (homTensorEquiv A P Q).functor = PolyCoalg.map (dirichletIHomCurryIso A.as P.as Q.as).hom := rfl

@[simp] lemma homTensorEquiv_inverse (A P Q : PolyCoalgCat.{u}) :
    (homTensorEquiv A P Q).inverse = PolyCoalg.map (dirichletIHomCurryIso A.as P.as Q.as).inv := rfl

@[grind =] lemma homTensorEquiv_functor_obj_V (A P Q : PolyCoalgCat.{u})
    (f : A.tensorObj P ⟶ Q) : ((homTensorEquiv A P Q).functor.obj f).V = f.V := rfl

@[grind =] lemma homTensorEquiv_functor_obj_readout (A P Q : PolyCoalgCat.{u})
    (f : A.tensorObj P ⟶ Q) (s : f.V) :
    ((homTensorEquiv A P Q).functor.obj f).readout s =
      dirichletHomEquiv A.as P.as Q.as (f.readout s) := rfl

/-- Canonical equivalence `(tensorUnit ⟶ P) ≌ PolyCoalg P.as` identifying 1-cells out of the
monoidal unit with `P.as`-coalgebras. -/
@[expose] def unitHomEquiv (P : PolyCoalgCat.{u}) : (tensorUnit ⟶ P) ≌ PolyCoalg P.as :=
  PolyCoalg.equivOfIso (ihomYonIso P.as)

@[simp] lemma unitHomEquiv_functor (P : PolyCoalgCat.{u}) :
    (unitHomEquiv P).functor = PolyCoalg.map (ihomYonIso P.as).hom := rfl

@[simp] lemma unitHomEquiv_inverse (P : PolyCoalgCat.{u}) :
    (unitHomEquiv P).inverse = PolyCoalg.map (ihomYonIso P.as).inv := rfl

@[grind =] lemma unitHomEquiv_functor_obj_V (P : PolyCoalgCat.{u}) (f : tensorUnit ⟶ P) :
    ((unitHomEquiv P).functor.obj f).V = f.V := rfl

@[grind =] lemma unitHomEquiv_functor_obj_readout (P : PolyCoalgCat.{u})
    (f : tensorUnit ⟶ P) (s : f.V) :
    ((unitHomEquiv P).functor.obj f).readout s = (f.readout s).onPos PUnit.unit := rfl

/-- Congruence equivalence of hom-categories `(P₁ ⟶ Q₁) ≌ (P₂ ⟶ Q₂)` induced by polynomial
isomorphisms `eP : P₁.as ≅ P₂.as` and `eQ : Q₁.as ≅ Q₂.as`. -/
@[expose] def congrHomEquiv {P₁ P₂ Q₁ Q₂ : PolyCoalgCat.{u}}
    (eP : P₁.as ≅ P₂.as) (eQ : Q₁.as ≅ Q₂.as) : (P₁ ⟶ Q₁) ≌ (P₂ ⟶ Q₂) :=
  PolyCoalg.equivOfIso (dirichletIHomIso eP eQ)

end PolyCoalgCat

/-! ### Section 4: The Locally-Groupoidal Wide Sub-Bicategory `PolyCoalgIsoCat` -/

/-- Lift a functor `F : PolyCoalg P ⥤ PolyCoalg Q` to the monoidal core groupoids. -/
@[expose] def PolyCoalg.coreMap {P Q : PolynomialFunctor.{u, u}} (φ : P ⟶ Q) :
    MonoidalCore (PolyCoalg P) ⥤ MonoidalCore (PolyCoalg Q) where
  obj X := ⟨(PolyCoalg.map φ).obj X.of⟩
  map f := ⟨(PolyCoalg.map φ).mapIso f.iso⟩
  map_id _ := MonoidalCore.hom_ext ((PolyCoalg.map φ).map_id _)
  map_comp _ _ := MonoidalCore.hom_ext ((PolyCoalg.map φ).map_comp _ _)

/-- Lift an equivalence `PolyCoalg P ≌ PolyCoalg Q` induced by `e : P ≅ Q` to an equivalence of
monoidal core groupoids `MonoidalCore (PolyCoalg P) ≌ MonoidalCore (PolyCoalg Q)`. -/
@[expose] def PolyCoalg.coreEquivOfIso {P Q : PolynomialFunctor.{u, u}} (e : P ≅ Q) :
    MonoidalCore (PolyCoalg P) ≌ MonoidalCore (PolyCoalg Q) :=
  let E := PolyCoalg.equivOfIso e
  { functor := PolyCoalg.coreMap e.hom
    inverse := PolyCoalg.coreMap e.inv
    unitIso := NatIso.ofComponents (fun X ↦ MonoidalCore.isoMk (E.unitIso.app X.of))
      (fun f ↦ MonoidalCore.hom_ext (E.unitIso.hom.naturality f.iso.hom))
    counitIso := NatIso.ofComponents (fun Y ↦ MonoidalCore.isoMk (E.counitIso.app Y.of))
      (fun g ↦ MonoidalCore.hom_ext (E.counitIso.hom.naturality g.iso.hom))
    functor_unitIso_comp X := MonoidalCore.hom_ext (E.functor_unitIso_comp X.of) }

/-- The wide locally-groupoidal sub-bicategory `PolyCoalgIsoCat` of `PolyCoalgCat`, whose objects
are polynomial functors, whose 1-cells `P ⟶ Q` are `[P, Q]`-coalgebras wrapped in `MonoidalCore`,
and whose 2-cells are coalgebra isomorphisms. -/
structure PolyCoalgIsoCat where
  /-- The underlying polynomial functor. -/
  as : PolynomialFunctor.{u, u}

namespace PolyCoalgIsoCat

/-- Construct an object of `PolyCoalgIsoCat` from a polynomial functor. -/
@[expose] def of (P : PolynomialFunctor.{u, u}) : PolyCoalgIsoCat.{u} := ⟨P⟩

@[simp] lemma of_as (P : PolynomialFunctor.{u, u}) : (of P).as = P := rfl

@[simp] lemma mk_as (P : PolyCoalgIsoCat.{u}) : mk P.as = P := rfl

@[ext] lemma ext {P Q : PolyCoalgIsoCat.{u}} (h : P.as = Q.as) : P = Q := by
  cases P; cases Q; congr

/-- The bicategory structure on `PolyCoalgIsoCat.{u}`, with hom-categories the groupoids
`MonoidalCore (PolyCoalg ((ihom P.as).obj Q.as))`. -/
instance instBicategory : Bicategory.{u, u + 1, u + 1} PolyCoalgIsoCat.{u} where
  Hom P Q := MonoidalCore (PolyCoalg ((ihom P.as).obj Q.as))
  id P := MonoidalCore.mk
    (𝟙 (PolyCoalgCat.of P.as) : PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of P.as)
  comp {P Q R} f g := MonoidalCore.mk
    ((MonoidalCore.of f : PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of Q.as) ≫
      (MonoidalCore.of g : PolyCoalgCat.of Q.as ⟶ PolyCoalgCat.of R.as))
  homCategory P Q := (MonoidalCore.instGroupoid (C := PolyCoalg ((ihom P.as).obj Q.as))).toCategory
  whiskerLeft {P Q R} f {g h} η := MonoidalCoreHom.mk
    (Bicategory.whiskerLeftIso
      (MonoidalCore.of f : PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of Q.as) (MonoidalCoreHom.iso η))
  whiskerRight {P Q R} {f g} η h := MonoidalCoreHom.mk
    (Bicategory.whiskerRightIso (MonoidalCoreHom.iso η)
      (MonoidalCore.of h : PolyCoalgCat.of Q.as ⟶ PolyCoalgCat.of R.as))
  associator {P Q R S} f g h :=
    MonoidalCore.isoMk (Bicategory.associator
      (MonoidalCore.of f : PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of Q.as)
      (MonoidalCore.of g : PolyCoalgCat.of Q.as ⟶ PolyCoalgCat.of R.as)
      (MonoidalCore.of h : PolyCoalgCat.of R.as ⟶ PolyCoalgCat.of S.as))
  leftUnitor {P Q} f :=
    MonoidalCore.isoMk (Bicategory.leftUnitor
      (MonoidalCore.of f : PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of Q.as))
  rightUnitor {P Q} f :=
    MonoidalCore.isoMk (Bicategory.rightUnitor
      (MonoidalCore.of f : PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of Q.as))
  whiskerLeft_id := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, _⟩; rfl))
  whiskerLeft_comp := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, _⟩; rfl))
  id_whiskerLeft := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨⟩, _⟩; rfl))
  comp_whiskerLeft := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨_, _⟩, _⟩; rfl))
  id_whiskerRight := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, _⟩; rfl))
  comp_whiskerRight := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, _⟩; rfl))
  whiskerRight_id := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, ⟨⟩⟩; rfl))
  whiskerRight_comp := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, ⟨_, _⟩⟩; rfl))
  whisker_assoc := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨_, _⟩, _⟩; rfl))
  whisker_exchange := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, _⟩; rfl))
  pentagon := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl))
  triangle := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨_, ⟨⟩⟩, _⟩; rfl))

/-- Every hom-category of `PolyCoalgIsoCat` is a groupoid via `MonoidalCore.instGroupoid`. -/
instance instHomGroupoid (P Q : PolyCoalgIsoCat.{u}) : Groupoid.{u} (P ⟶ Q) :=
  MonoidalCore.instGroupoid (C := PolyCoalg ((ihom P.as).obj Q.as))

/-- Forget the groupoid wrapper on a 1-cell of `PolyCoalgIsoCat` to obtain a 1-cell of
`PolyCoalgCat`. -/
@[expose] def toPC {P Q : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) :
    PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of Q.as :=
  MonoidalCore.of f

/-- Lift a 1-cell of `PolyCoalgCat` to a 1-cell of `PolyCoalgIsoCat`. -/
@[expose] def ofPC {P Q : PolyCoalgIsoCat.{u}} (f : PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of Q.as) :
    P ⟶ Q :=
  MonoidalCore.mk f

/-- Underlying coalgebra isomorphism of a 2-cell in `PolyCoalgIsoCat`. -/
@[expose] def hom₂Iso {P Q : PolyCoalgIsoCat.{u}} {f g : P ⟶ Q} (η : f ⟶ g) : toPC f ≅ toPC g :=
  MonoidalCoreHom.iso η

/-- Build a 2-cell in `PolyCoalgIsoCat` from a 2-isomorphism in `PolyCoalgCat`. -/
@[expose] def hom₂OfIso {P Q : PolyCoalgIsoCat.{u}} {f g : P ⟶ Q} (e : toPC f ≅ toPC g) : f ⟶ g :=
  MonoidalCoreHom.mk e

@[simp] lemma toPC_ofPC {P Q : PolyCoalgIsoCat.{u}}
    (f : PolyCoalgCat.of P.as ⟶ PolyCoalgCat.of Q.as) : toPC (ofPC f) = f := rfl

@[simp] lemma ofPC_toPC {P Q : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) : ofPC (toPC f) = f := rfl

@[simp] lemma hom₂Iso_hom₂OfIso {P Q : PolyCoalgIsoCat.{u}} {f g : P ⟶ Q}
    (e : toPC f ≅ toPC g) : hom₂Iso (hom₂OfIso e) = e := rfl

/-- Extensionality for 2-cells in `PolyCoalgIsoCat`. -/
@[ext] lemma hom₂_ext {P Q : PolyCoalgIsoCat.{u}} {f g : P ⟶ Q} {η θ : f ⟶ g}
    (h : (hom₂Iso η).hom = (hom₂Iso θ).hom) : η = θ :=
  MonoidalCore.hom_ext h

@[simp] lemma toPC_id (P : PolyCoalgIsoCat.{u}) :
    toPC (𝟙 P) = 𝟙 (PolyCoalgCat.of P.as) := rfl

@[simp] lemma toPC_comp {P Q R : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    toPC (f ≫ g) = toPC f ≫ toPC g := rfl

/-- `PolyCoalgIsoCat` is a locally groupoidal bicategory (a `(2, 1)`-category). -/
theorem isLocallyGroupoid : Bicategory.IsLocallyGroupoid PolyCoalgIsoCat.{u} :=
  fun _ _ ↦ ⟨fun {_ _} η ↦ ⟨⟨Groupoid.inv η, Groupoid.comp_inv η, Groupoid.inv_comp η⟩⟩⟩

@[simp] lemma hom₂Iso_whiskerLeft {P Q R : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) {g h : Q ⟶ R}
    (η : g ⟶ h) :
    hom₂Iso (Bicategory.whiskerLeft f η) = Bicategory.whiskerLeftIso (toPC f) (hom₂Iso η) := rfl

@[simp] lemma hom₂Iso_whiskerRight {P Q R : PolyCoalgIsoCat.{u}} {f g : P ⟶ Q}
    (η : f ⟶ g) (h : Q ⟶ R) :
    hom₂Iso (Bicategory.whiskerRight η h) = Bicategory.whiskerRightIso (hom₂Iso η) (toPC h) := rfl

@[simp] lemma hom₂Iso_associator {P Q R S : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (h : R ⟶ S) :
    hom₂Iso (Bicategory.associator f g h).hom =
      Bicategory.associator (toPC f) (toPC g) (toPC h) := rfl

@[simp] lemma hom₂Iso_leftUnitor {P Q : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) :
    hom₂Iso (Bicategory.leftUnitor f).hom = Bicategory.leftUnitor (toPC f) := rfl

@[simp] lemma hom₂Iso_rightUnitor {P Q : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) :
    hom₂Iso (Bicategory.rightUnitor f).hom = Bicategory.rightUnitor (toPC f) := rfl

/-- Dirichlet tensor product on objects of `PolyCoalgIsoCat`. -/
@[expose] def tensorObj (P Q : PolyCoalgIsoCat.{u}) : PolyCoalgIsoCat.{u} := ⟨P.as ⊗ Q.as⟩

/-- Monoidal unit object `yon` in `PolyCoalgIsoCat`. -/
@[expose] def tensorUnit : PolyCoalgIsoCat.{u} := ⟨yon.{u, u}⟩

@[simp] lemma tensorObj_as (P Q : PolyCoalgIsoCat.{u}) : (tensorObj P Q).as = P.as ⊗ Q.as := rfl

@[simp] lemma tensorUnit_as : tensorUnit.{u}.as = yon.{u, u} := rfl

/-- Dirichlet tensor product of 1-cells in `PolyCoalgIsoCat`. -/
@[expose] def tensorHom {P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u}} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    P₁.tensorObj P₂ ⟶ Q₁.tensorObj Q₂ :=
  ofPC (PolyCoalgCat.tensorHom (toPC f) (toPC g))

@[simp] lemma toPC_tensorHom {P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u}} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    toPC (tensorHom f g) = PolyCoalgCat.tensorHom (toPC f) (toPC g) := rfl

/-- Dirichlet tensor product of 2-cells (coalgebra isomorphisms) in `PolyCoalgIsoCat`. -/
@[expose] def tensorHom₂ {P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u}} {f₁ f₂ : P₁ ⟶ Q₁} {g₁ g₂ : P₂ ⟶ Q₂}
    (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) : tensorHom f₁ g₁ ⟶ tensorHom f₂ g₂ :=
  hom₂OfIso ((PolyCoalgCat.tensorHomFunctor (PolyCoalgCat.of P₁.as) (PolyCoalgCat.of Q₁.as)
    (PolyCoalgCat.of P₂.as) (PolyCoalgCat.of Q₂.as)).mapIso
      (Iso.prod (hom₂Iso η) (hom₂Iso θ)))

@[simp] lemma hom₂Iso_tensorHom₂_hom {P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u}}
    {f₁ f₂ : P₁ ⟶ Q₁} {g₁ g₂ : P₂ ⟶ Q₂} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    (hom₂Iso (tensorHom₂ η θ)).hom =
      PolyCoalgCat.tensorHom₂ (hom₂Iso η).hom (hom₂Iso θ).hom := rfl

/-- The tensor product functor on hom-groupoids
`(P₁ ⟶ Q₁) × (P₂ ⟶ Q₂) ⥤ (P₁ ⊗ P₂ ⟶ Q₁ ⊗ Q₂)` in `PolyCoalgIsoCat`. -/
@[expose] def tensorHomFunctor (P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u}) :
    (P₁ ⟶ Q₁) × (P₂ ⟶ Q₂) ⥤ (P₁.tensorObj P₂ ⟶ Q₁.tensorObj Q₂) where
  obj fg := tensorHom fg.1 fg.2
  map ηθ := tensorHom₂ ηθ.1 ηθ.2
  map_id _ := MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by ext ⟨_, _⟩; rfl))
  map_comp _ _ := MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by ext ⟨_, _⟩; rfl))

@[simp] lemma tensorHomFunctor_obj (P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u})
    (fg : (P₁ ⟶ Q₁) × (P₂ ⟶ Q₂)) :
    (tensorHomFunctor P₁ Q₁ P₂ Q₂).obj fg = tensorHom fg.1 fg.2 := rfl

@[simp] lemma tensorHomFunctor_map (P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u})
    {fg₁ fg₂ : (P₁ ⟶ Q₁) × (P₂ ⟶ Q₂)} (ηθ : fg₁ ⟶ fg₂) :
    (tensorHomFunctor P₁ Q₁ P₂ Q₂).map ηθ = tensorHom₂ ηθ.1 ηθ.2 := rfl

/-- Compatibility 2-isomorphism of `tensorHom` with identity 1-cells in `PolyCoalgIsoCat`. -/
@[expose] def tensorIdIso (P Q : PolyCoalgIsoCat.{u}) :
    tensorHom (𝟙 P) (𝟙 Q) ≅ 𝟙 (P.tensorObj Q) :=
  MonoidalCore.isoMk (PolyCoalgCat.tensorIdIso (PolyCoalgCat.of P.as) (PolyCoalgCat.of Q.as))

/-- Interchange 2-isomorphism for `tensorHom` in `PolyCoalgIsoCat`. -/
@[expose] def tensorCompIso {P₁ Q₁ R₁ P₂ Q₂ R₂ : PolyCoalgIsoCat.{u}}
    (f₁ : P₁ ⟶ Q₁) (g₁ : Q₁ ⟶ R₁) (f₂ : P₂ ⟶ Q₂) (g₂ : Q₂ ⟶ R₂) :
    tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) ≅ tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ :=
  MonoidalCore.isoMk (PolyCoalgCat.tensorCompIso (toPC f₁) (toPC g₁) (toPC f₂) (toPC g₂))

/-- The Dirichlet tensor product assembled as a pseudofunctor
`PolyCoalgIsoCat.{u} × PolyCoalgIsoCat.{u} ⥤ᵖ PolyCoalgIsoCat.{u}`. -/
@[expose] def tensorPseudofunctor :
    Pseudofunctor (PolyCoalgIsoCat.{u} × PolyCoalgIsoCat.{u}) PolyCoalgIsoCat.{u} where
  obj X := X.1.tensorObj X.2
  map f := tensorHom f.1 f.2
  map₂ η := tensorHom₂ η.1 η.2
  map₂_id := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, _⟩; rfl))
  map₂_comp := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨_, _⟩; rfl))
  mapId X := tensorIdIso X.1 X.2
  mapComp f g := tensorCompIso f.1 g.1 f.2 g.2
  map₂_whisker_left := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl))
  map₂_whisker_right := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl))
  map₂_associator := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; rfl))
  map₂_left_unitor := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨⟨⟩, _⟩, ⟨⟨⟩, _⟩⟩; rfl))
  map₂_right_unitor := by intros; exact MonoidalCore.hom_ext (Endofunctor.Coalgebra.ext (by
    ext ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩; rfl))

/-- The stateless 1-cell `P ⟶ Q` in `PolyCoalgIsoCat` induced by `φ : P.as ⟶ Q.as`. -/
@[expose] def ofHom {P Q : PolyCoalgIsoCat.{u}} (φ : P.as ⟶ Q.as) : P ⟶ Q :=
  ofPC (PolyCoalgCat.ofHom (P := PolyCoalgCat.of P.as) (Q := PolyCoalgCat.of Q.as) φ)

@[simp] lemma toPC_ofHom {P Q : PolyCoalgIsoCat.{u}} (φ : P.as ⟶ Q.as) :
    toPC (ofHom φ) =
      PolyCoalgCat.ofHom (P := PolyCoalgCat.of P.as) (Q := PolyCoalgCat.of Q.as) φ := rfl

/-- Any polynomial isomorphism `e : P.as ≅ Q.as` lifts to an adjoint equivalence in
`PolyCoalgIsoCat`. -/
@[expose] def ofIso {P Q : PolyCoalgIsoCat.{u}} (e : P.as ≅ Q.as) : Bicategory.Equivalence P Q where
  hom := ofHom e.hom
  inv := ofHom e.inv
  unit := MonoidalCore.isoMk (PolyCoalgCat.ofIso
    (P := PolyCoalgCat.of P.as) (Q := PolyCoalgCat.of Q.as) e).unit
  counit := MonoidalCore.isoMk (PolyCoalgCat.ofIso
    (P := PolyCoalgCat.of P.as) (Q := PolyCoalgCat.of Q.as) e).counit
  left_triangle := Iso.ext <| MonoidalCore.hom_ext <| Endofunctor.Coalgebra.ext <| by
    ext ⟨⟨⟩, ⟨⟩⟩; rfl

/-- Associator adjoint equivalence in `PolyCoalgIsoCat`. -/
@[expose] def tensorAssociatorEquiv (P Q R : PolyCoalgIsoCat.{u}) :
    Bicategory.Equivalence ((P.tensorObj Q).tensorObj R) (P.tensorObj (Q.tensorObj R)) :=
  ofIso (α_ P.as Q.as R.as)

/-- Left unitor adjoint equivalence in `PolyCoalgIsoCat`. -/
@[expose] def tensorLeftUnitorEquiv (P : PolyCoalgIsoCat.{u}) :
    Bicategory.Equivalence (tensorUnit.tensorObj P) P :=
  ofIso (λ_ P.as)

/-- Right unitor adjoint equivalence in `PolyCoalgIsoCat`. -/
@[expose] def tensorRightUnitorEquiv (P : PolyCoalgIsoCat.{u}) :
    Bicategory.Equivalence (P.tensorObj tensorUnit) P :=
  ofIso (ρ_ P.as)

/-- Symmetric braiding adjoint equivalence in `PolyCoalgIsoCat`. -/
@[expose] def tensorBraidingEquiv (P Q : PolyCoalgIsoCat.{u}) :
    Bicategory.Equivalence (P.tensorObj Q) (Q.tensorObj P) :=
  ofIso (β_ P.as Q.as)

/-- Internal hom object `[P, Q]` in `PolyCoalgIsoCat`. -/
@[expose] def ihomObj (P Q : PolyCoalgIsoCat.{u}) : PolyCoalgIsoCat.{u} := ⟨(ihom P.as).obj Q.as⟩

@[simp] lemma ihomObj_as (P Q : PolyCoalgIsoCat.{u}) :
    (ihomObj P Q).as = (ihom P.as).obj Q.as := rfl

/-- The monoidal closed hom-tensor equivalence of hom-groupoids
`(A ⊗ P ⟶ Q) ≌ (A ⟶ [P, Q])` in `PolyCoalgIsoCat`. -/
@[expose] def homTensorEquiv (A P Q : PolyCoalgIsoCat.{u}) :
    (A.tensorObj P ⟶ Q) ≌ (A ⟶ P.ihomObj Q) :=
  PolyCoalg.coreEquivOfIso (dirichletIHomCurryIso A.as P.as Q.as)

@[simp] lemma homTensorEquiv_functor_obj_toPC (A P Q : PolyCoalgIsoCat.{u})
    (f : A.tensorObj P ⟶ Q) :
    toPC ((homTensorEquiv A P Q).functor.obj f) =
      (PolyCoalgCat.homTensorEquiv (PolyCoalgCat.of A.as) (PolyCoalgCat.of P.as)
        (PolyCoalgCat.of Q.as)).functor.obj (toPC f) := rfl

/-- Canonical equivalence `(tensorUnit ⟶ P) ≌ MonoidalCore (PolyCoalg P.as)` in `PolyCoalgIsoCat`.
-/
@[expose] def unitHomEquiv (P : PolyCoalgIsoCat.{u}) :
    (tensorUnit ⟶ P) ≌ MonoidalCore (PolyCoalg P.as) :=
  PolyCoalg.coreEquivOfIso (ihomYonIso P.as)

@[simp] lemma unitHomEquiv_functor_obj_of (P : PolyCoalgIsoCat.{u}) (f : tensorUnit ⟶ P) :
    ((unitHomEquiv P).functor.obj f).of =
      (PolyCoalgCat.unitHomEquiv (PolyCoalgCat.of P.as)).functor.obj (toPC f) := rfl

/-- The strict/normal inclusion pseudofunctor `PolyCoalgIsoCat.{u} ⥤ᵖ PolyCoalgCat.{u}`, acting as
the identity on objects and 1-cells and by `MonoidalCore.inclusion` on 2-cells. -/
@[expose] def inclusion : Pseudofunctor PolyCoalgIsoCat.{u} PolyCoalgCat.{u} where
  obj P := PolyCoalgCat.of P.as
  map f := toPC f
  map₂ η := (hom₂Iso η).hom
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId P := Iso.refl (𝟙 (PolyCoalgCat.of P.as))
  mapComp f g := Iso.refl (toPC f ≫ toPC g)
  map₂_whisker_left := by intros; simp
  map₂_whisker_right := by intros; simp
  map₂_associator := by intros; simp
  map₂_left_unitor := by intros; simp
  map₂_right_unitor := by intros; simp

@[simp] lemma inclusion_obj (P : PolyCoalgIsoCat.{u}) :
    inclusion.obj P = PolyCoalgCat.of P.as := rfl

@[simp] lemma inclusion_map {P Q : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) :
    inclusion.map f = toPC f := rfl

@[simp] lemma inclusion_map₂ {P Q : PolyCoalgIsoCat.{u}} {f g : P ⟶ Q} (η : f ⟶ g) :
    inclusion.map₂ η = (hom₂Iso η).hom := rfl

@[simp] lemma inclusion_mapId (P : PolyCoalgIsoCat.{u}) :
    inclusion.mapId P = Iso.refl (𝟙 (PolyCoalgCat.of P.as)) := rfl

@[simp] lemma inclusion_mapComp {P Q R : PolyCoalgIsoCat.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    inclusion.mapComp f g = Iso.refl (inclusion.map f ≫ inclusion.map g) := rfl

/-- `inclusion` is faithful on 2-cells. -/
theorem inclusion_map₂_injective {P Q : PolyCoalgIsoCat.{u}} {f g : P ⟶ Q} {η θ : f ⟶ g}
    (h : inclusion.map₂ η = inclusion.map₂ θ) : η = θ :=
  MonoidalCore.hom_ext h

/-- The action of `inclusion` on each hom-category coincides strictly with
`MonoidalCore.inclusion`. -/
theorem inclusion_mapFunctor (P Q : PolyCoalgIsoCat.{u}) :
    inclusion.mapFunctor P Q = MonoidalCore.inclusion (PolyCoalg ((ihom P.as).obj Q.as)) := rfl

/-- `inclusion.mapFunctor P Q` is a faithful functor on every hom-category. -/
instance instFaithfulInclusionMapFunctor (P Q : PolyCoalgIsoCat.{u}) :
    (inclusion.mapFunctor P Q).Faithful :=
  MonoidalCore.instFaithfulInclusion _

/-- `inclusion` strictly preserves the Dirichlet tensor product on objects. -/
theorem inclusion_obj_tensorObj (P Q : PolyCoalgIsoCat.{u}) :
    inclusion.obj (P.tensorObj Q) = (inclusion.obj P).tensorObj (inclusion.obj Q) := rfl

/-- `inclusion` strictly preserves the monoidal unit object. -/
theorem inclusion_obj_tensorUnit :
    inclusion.obj tensorUnit.{u} = PolyCoalgCat.tensorUnit.{u} := rfl

/-- `inclusion` strictly preserves the internal hom on objects. -/
theorem inclusion_obj_ihomObj (P Q : PolyCoalgIsoCat.{u}) :
    inclusion.obj (P.ihomObj Q) = (inclusion.obj P).ihomObj (inclusion.obj Q) := rfl

/-- `inclusion` strictly preserves the tensor product of 1-cells. -/
@[simp] theorem inclusion_map_tensorHom {P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u}}
    (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    inclusion.map (tensorHom f g) =
      PolyCoalgCat.tensorHom (inclusion.map f) (inclusion.map g) := rfl

/-- `inclusion` strictly preserves the tensor product of 2-cells. -/
@[simp] theorem inclusion_map₂_tensorHom₂ {P₁ Q₁ P₂ Q₂ : PolyCoalgIsoCat.{u}}
    {f₁ f₂ : P₁ ⟶ Q₁} {g₁ g₂ : P₂ ⟶ Q₂} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    inclusion.map₂ (tensorHom₂ η θ) =
      PolyCoalgCat.tensorHom₂ (inclusion.map₂ η) (inclusion.map₂ θ) := rfl

/-- `inclusion` strictly commutes with `ofHom`. -/
@[simp] theorem inclusion_map_ofHom {P Q : PolyCoalgIsoCat.{u}} (φ : P.as ⟶ Q.as) :
    inclusion.map (ofHom φ) =
      PolyCoalgCat.ofHom (P := inclusion.obj P) (Q := inclusion.obj Q) φ := rfl

end PolyCoalgIsoCat

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

/-- A concrete two-state 1-cell `linear Bool ⟶ linear Bool` in `PolyCoalgCat.{0}`: state `false`
emits the identity morphism, state `true` emits Boolean negation, and each transition toggles the
internal state. -/
@[expose] def boolToggleEndo :
    PolyCoalgCat.of (linear.{0, 0} Bool) ⟶ PolyCoalgCat.of (linear.{0, 0} Bool) :=
  PolyCoalgCat.homMk Bool
    (fun s ↦ ⟨fun b ↦ xor s b, fun _ _ ↦ PUnit.unit⟩)
    (fun s _ _ ↦ !s)

@[simp] lemma boolToggleEndo_V : boolToggleEndo.V = Bool := rfl

@[simp] lemma boolToggleEndo_readout_onPos (s b : Bool) :
    (boolToggleEndo.readout s).onPos b = xor s b := rfl

/-- `boolToggleEndo` has genuinely distinct readouts in its two states. -/
theorem boolToggleEndo_readout_ne :
    boolToggleEndo.readout false ≠ boolToggleEndo.readout true := by
  intro h
  have hb := congrArg (fun φ : linear.{0, 0} Bool ⟶ linear.{0, 0} Bool ↦ φ.onPos false) h
  change (boolToggleEndo.readout false).onPos false =
    (boolToggleEndo.readout true).onPos false at hb
  simp only [boolToggleEndo_readout_onPos, Bool.false_xor, Bool.true_xor] at hb
  exact Bool.false_ne_true hb

/-- Horizontal composition of `boolToggleEndo` with itself acts by `xor` of both state bits. -/
theorem boolToggleEndo_comp_readout_onPos (s₁ s₂ b : Bool) :
    ((boolToggleEndo ≫ boolToggleEndo).readout (s₁, s₂)).onPos b = xor s₂ (xor s₁ b) := rfl

/-- Identity 1-cell readout on `linear Bool` acts as the identity on positions. -/
theorem id_linearBool_readout_onPos (b : Bool) :
    (PolyCoalg.readout (𝟙 (PolyCoalgCat.of (linear.{0, 0} Bool))) PUnit.unit).onPos b = b := rfl

/-- Tensor product of `boolToggleEndo` with itself acts componentwise on pairs of Booleans. -/
theorem boolToggleEndo_tensorHom_readout_onPos (s₁ s₂ b₁ b₂ : Bool) :
    ((PolyCoalgCat.tensorHom boolToggleEndo boolToggleEndo).readout (s₁, s₂)).onPos (b₁, b₂) =
      (xor s₁ b₁, xor s₂ b₂) := rfl

/-- A two-state endomorphism on `linear Bool` in `PolyCoalgIsoCat.{0}` with constant identity
readout and toggling state update, witnessing non-identity invertible 2-cells in `PolyCoalgIsoCat`.
-/
@[expose] def boolSwapEndo :
    PolyCoalgIsoCat.of (linear.{0, 0} Bool) ⟶ PolyCoalgIsoCat.of (linear.{0, 0} Bool) :=
  PolyCoalgIsoCat.ofPC (PolyCoalgCat.homMk Bool (fun _ ↦ 𝟙 (linear.{0, 0} Bool)) (fun s _ _ ↦ !s))

/-- A non-identity automorphism of `boolSwapEndo` in `PolyCoalgIsoCat.{0}` given by swapping the
two states via Boolean negation. -/
@[expose] def boolSwapAuto : boolSwapEndo ⟶ boolSwapEndo :=
  PolyCoalgIsoCat.hom₂OfIso
    (PolyCoalgCat.hom₂IsoMk ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
      (fun _ ↦ rfl) (fun s _ ↦ by cases s <;> rfl))

/-- `boolSwapAuto` is a genuinely non-identity 2-cell in `PolyCoalgIsoCat.{0}`. -/
theorem boolSwapAuto_ne_id : boolSwapAuto ≠ 𝟙 boolSwapEndo := by
  intro h
  have hf := congrArg (fun η : boolSwapEndo ⟶ boolSwapEndo ↦
    (PolyCoalgIsoCat.hom₂Iso η).hom.f false) h
  change (!false : Bool) = false at hf
  exact Bool.false_ne_true.symm hf

/-- The inclusion pseudofunctor sends `boolSwapEndo` and `boolSwapAuto` to the underlying
`PolyCoalgCat` 1-cell and state-swapping 2-cell. -/
theorem inclusion_boolSwapAuto_f (b : Bool) :
    (PolyCoalgIsoCat.inclusion.map₂ boolSwapAuto).f b = !b := rfl

/-- Lifting `boolToggleEndo` into `PolyCoalgIsoCat.{0}` recovers `boolToggleEndo` under
`PolyCoalgIsoCat.inclusion`. -/
theorem inclusion_boolToggleEndo :
    PolyCoalgIsoCat.inclusion.map (PolyCoalgIsoCat.ofPC boolToggleEndo) = boolToggleEndo := rfl

end PaperLib.CategoryTheory.PolynomialFunctor
