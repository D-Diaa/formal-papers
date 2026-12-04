module

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting

/-!
# Opposite Duality and Equivalence Lifting for Endofunctor (Co)Algebras

This module develops reusable categorical lifting and duality infrastructure for endofunctor
algebras (`CategoryTheory.Endofunctor.Algebra`) and coalgebras
(`CategoryTheory.Endofunctor.Coalgebra`):

1. **Covariant functorial lifting**: `Algebra.liftFunctor` and `Coalgebra.liftFunctor` along
   arbitrary functors `L : C ⥤ D` equipped with intertwining natural transformations
   `β : L ⋙ G ⟶ F ⋙ L` and `α : F ⋙ L ⟶ L ⋙ G`, strict compatibility with forgetful functors,
   and natural isomorphisms for identity functors (`liftFunctorId`), composite functors
   (`liftFunctorComp`), and intertwined natural isomorphisms (`liftFunctorIsoOfNatIso`).
2. **Covariant equivalence lifting**: conjugation of intertwining natural isomorphisms across an
   equivalence `e : C ≌ D` (`conjIntertwinerIso`, `conjAlgebraIntertwinerIso`) and the induced
   equivalences `Algebra.equivOfEquivalence : Algebra F ≌ Algebra G` and
   `Coalgebra.equivOfEquivalence : Coalgebra F ≌ Coalgebra G`.
3. **Opposite-category duality**: canonical opposite equivalences
   `Algebra.opEquivCoalgebraOp : (Algebra F)ᵒᵖ ≌ Coalgebra F.op` and
   `Coalgebra.opEquivAlgebraOp : (Coalgebra F)ᵒᵖ ≌ Algebra F.op` built from explicit opposite
   comparison functors (`Algebra.opToCoalgebraOp`, `Coalgebra.coalgebraOpToAlgebraOp`,
   `Coalgebra.opToAlgebraOp`, `Algebra.algebraOpToCoalgebraOp`).
4. **Contravariant / Jacobs dual-equivalence lifting and square compatibility**: contravariant
   lifting functors `Algebra.dualLiftToCoalgebra : (Algebra S)ᵒᵖ ⥤ Coalgebra T` and
   `Coalgebra.dualLiftToAlgebraOp : Coalgebra T ⥤ (Algebra S)ᵒᵖ`, mate natural isomorphisms across
   a dual equivalence `e : Cᵒᵖ ≌ D` (`dualIntertwinerMate`, `dualFunctorIntertwinerMate`), the
   lifted dual equivalences `Algebra.dualEquivCoalgebra` and
   `Algebra.dualEquivCoalgebraOfFunctorIso : (Algebra S)ᵒᵖ ≌ Coalgebra T`, commuting-square natural
   isomorphisms (`Algebra.dualLiftToCoalgebraSquareIso`, `Coalgebra.dualLiftToAlgebraOpSquareIso`),
   and duality-transported algebra functors (`Algebra.dualTransportFunctor`).
5. **Non-vacuity on powerset (co)algebras (standard Lean axioms)**: private witnesses on
   `PaperLib.CategoryTheory.powersetFunctor` algebras and coalgebras over `ULift.{u} Bool`
   verifying object separation and non-identity automorphism preservation across
   `Algebra.opEquivCoalgebraOp`, `Coalgebra.equivOfEquivalence`, and
   `Algebra.dualEquivCoalgebra`.

## Main declarations

- `PaperLib.CategoryTheory.Endofunctor.Algebra.liftFunctor`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.liftFunctor`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.liftFunctorId`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.liftFunctorComp`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.liftFunctorIsoOfNatIso`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.liftFunctorId`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.liftFunctorComp`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.liftFunctorIsoOfNatIso`: functorial lifting of
  endofunctor algebras and coalgebras along arbitrary functors and coherence natural isomorphisms.
- `PaperLib.CategoryTheory.Endofunctor.conjIntertwinerIso`,
  `PaperLib.CategoryTheory.Endofunctor.conjAlgebraIntertwinerIso`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.equivOfEquivalence`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.equivOfEquivalence`: mate conjugation of
  intertwining natural isomorphisms and covariant equivalence lifting for `Algebra` and `Coalgebra`.
- `PaperLib.CategoryTheory.Endofunctor.Algebra.opToCoalgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.coalgebraOpToAlgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.opEquivCoalgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.opToAlgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.algebraOpToCoalgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.opEquivAlgebraOp`: opposite-category dualities
  between algebras and coalgebras.
- `PaperLib.CategoryTheory.Endofunctor.Algebra.dualLiftToCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.dualLiftToAlgebraOp`,
  `PaperLib.CategoryTheory.Endofunctor.dualIntertwinerMate`,
  `PaperLib.CategoryTheory.Endofunctor.dualFunctorIntertwinerMate`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.dualEquivCoalgebra`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.dualEquivCoalgebraOfFunctorIso`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.dualLiftToCoalgebraSquareIso`,
  `PaperLib.CategoryTheory.Endofunctor.Coalgebra.dualLiftToAlgebraOpSquareIso`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.dualTransportFunctor`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.dualTransportFunctorInverseCompIso`,
  `PaperLib.CategoryTheory.Endofunctor.Algebra.dualTransportFunctorCompFunctorIso`: Jacobs
  contravariant duality lifting and commuting-square coherence.
-/

public section

namespace PaperLib.CategoryTheory.Endofunctor

open _root_.CategoryTheory _root_.CategoryTheory.Endofunctor Opposite

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### 1. Functorial Lifting of Algebras and Coalgebras Along Arbitrary Functors -/

section LiftFunctor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] {F : C ⥤ C} {G : D ⥤ D} {H : E ⥤ E}

/-- Lift a functor `L : C ⥤ D` equipped with a natural transformation `β : L ⋙ G ⟶ F ⋙ L` to a
functor `Algebra F ⥤ Algebra G` sending `(a, str)` to `(L.obj a, β.app a ≫ L.map str)`. -/
@[expose, implicit_reducible]
def Algebra.liftFunctor (L : C ⥤ D) (β : L ⋙ G ⟶ F ⋙ L) : Algebra F ⥤ Algebra G where
  obj A := { a := L.obj A.a, str := β.app A.a ≫ L.map A.str }
  map f :=
    { f := L.map f.f
      h := by
        rw [← Category.assoc, ← Functor.comp_map L G, β.naturality f.f,
          Functor.comp_map F L, Category.assoc, ← L.map_comp, f.h, L.map_comp, Category.assoc] }

@[simp, grind =]
lemma Algebra.liftFunctor_obj_a (L : C ⥤ D) (β : L ⋙ G ⟶ F ⋙ L) (A : Algebra F) :
    ((Algebra.liftFunctor L β).obj A).a = L.obj A.a := rfl

@[simp, grind =]
lemma Algebra.liftFunctor_obj_str (L : C ⥤ D) (β : L ⋙ G ⟶ F ⋙ L) (A : Algebra F) :
    ((Algebra.liftFunctor L β).obj A).str = β.app A.a ≫ L.map A.str := rfl

@[simp, grind =]
lemma Algebra.liftFunctor_map_f (L : C ⥤ D) (β : L ⋙ G ⟶ F ⋙ L)
    {A₀ A₁ : Algebra F} (f : A₀ ⟶ A₁) :
    ((Algebra.liftFunctor L β).map f).f = L.map f.f := rfl

/-- `Algebra.liftFunctor` commutes strictly with the forgetful functors to the base categories. -/
@[simp]
theorem Algebra.liftFunctor_forget (L : C ⥤ D) (β : L ⋙ G ⟶ F ⋙ L) :
    Algebra.liftFunctor L β ⋙ Algebra.forget G = Algebra.forget F ⋙ L := rfl

/-- Lift a functor `L : C ⥤ D` equipped with a natural transformation `α : F ⋙ L ⟶ L ⋙ G` to a
functor `Coalgebra F ⥤ Coalgebra G` sending `(V, str)` to `(L.obj V, L.map str ≫ α.app V)`. -/
@[expose, implicit_reducible]
def Coalgebra.liftFunctor (L : C ⥤ D) (α : F ⋙ L ⟶ L ⋙ G) : Coalgebra F ⥤ Coalgebra G where
  obj V := { V := L.obj V.V, str := L.map V.str ≫ α.app V.V }
  map f :=
    { f := L.map f.f
      h := by
        rw [Category.assoc, ← Functor.comp_map L G, ← α.naturality f.f,
          Functor.comp_map F L, ← Category.assoc, ← L.map_comp, f.h, L.map_comp, Category.assoc] }

@[simp, grind =]
lemma Coalgebra.liftFunctor_obj_V (L : C ⥤ D) (α : F ⋙ L ⟶ L ⋙ G) (V : Coalgebra F) :
    ((Coalgebra.liftFunctor L α).obj V).V = L.obj V.V := rfl

@[simp, grind =]
lemma Coalgebra.liftFunctor_obj_str (L : C ⥤ D) (α : F ⋙ L ⟶ L ⋙ G) (V : Coalgebra F) :
    ((Coalgebra.liftFunctor L α).obj V).str = L.map V.str ≫ α.app V.V := rfl

@[simp, grind =]
lemma Coalgebra.liftFunctor_map_f (L : C ⥤ D) (α : F ⋙ L ⟶ L ⋙ G)
    {V₀ V₁ : Coalgebra F} (f : V₀ ⟶ V₁) :
    ((Coalgebra.liftFunctor L α).map f).f = L.map f.f := rfl

/-- `Coalgebra.liftFunctor` commutes strictly with the forgetful functors to the base categories. -/
@[simp]
theorem Coalgebra.liftFunctor_forget (L : C ⥤ D) (α : F ⋙ L ⟶ L ⋙ G) :
    Coalgebra.liftFunctor L α ⋙ Coalgebra.forget G = Coalgebra.forget F ⋙ L := rfl

variable (F) in
/-- Lifting `𝟭 C` with `𝟙 F` is canonically naturally isomorphic to `𝟭 (Algebra F)`. -/
@[expose]
def Algebra.liftFunctorId : Algebra.liftFunctor (𝟭 C) (𝟙 F) ≅ 𝟭 (Algebra F) :=
  NatIso.ofComponents (fun A ↦ Algebra.isoMk (Iso.refl A.a) (by simp)) (fun f ↦ by ext; simp)

@[simp, grind =]
lemma Algebra.liftFunctorId_hom_app_f (F : C ⥤ C) (A : Algebra F) :
    ((Algebra.liftFunctorId F).hom.app A).f = 𝟙 A.a := rfl

@[simp, grind =]
lemma Algebra.liftFunctorId_inv_app_f (F : C ⥤ C) (A : Algebra F) :
    ((Algebra.liftFunctorId F).inv.app A).f = 𝟙 A.a := rfl

/-- Composite algebra-intertwining natural transformation `(L₁ ⋙ L₂) ⋙ H ⟶ F ⋙ (L₁ ⋙ L₂)` built
from `β₁ : L₁ ⋙ G ⟶ F ⋙ L₁` and `β₂ : L₂ ⋙ H ⟶ G ⋙ L₂`. -/
def Algebra.compLiftNatTrans {L₁ : C ⥤ D} {L₂ : D ⥤ E}
    (β₁ : L₁ ⋙ G ⟶ F ⋙ L₁) (β₂ : L₂ ⋙ H ⟶ G ⋙ L₂) :
    (L₁ ⋙ L₂) ⋙ H ⟶ F ⋙ (L₁ ⋙ L₂) :=
  (Functor.associator L₁ L₂ H).hom ≫ Functor.whiskerLeft L₁ β₂ ≫
    (Functor.associator L₁ G L₂).inv ≫ Functor.whiskerRight β₁ L₂ ≫
    (Functor.associator F L₁ L₂).hom

@[simp, grind =]
lemma Algebra.compLiftNatTrans_app {L₁ : C ⥤ D} {L₂ : D ⥤ E}
    (β₁ : L₁ ⋙ G ⟶ F ⋙ L₁) (β₂ : L₂ ⋙ H ⟶ G ⋙ L₂) (X : C) :
    (Algebra.compLiftNatTrans β₁ β₂).app X = β₂.app (L₁.obj X) ≫ L₂.map (β₁.app X) := by
  simp [Algebra.compLiftNatTrans]

/-- Composition coherence natural isomorphism for `Algebra.liftFunctor` along `L₁ : C ⥤ D` and
`L₂ : D ⥤ E`. -/
@[expose]
def Algebra.liftFunctorComp (L₁ : C ⥤ D) (L₂ : D ⥤ E)
    (β₁ : L₁ ⋙ G ⟶ F ⋙ L₁) (β₂ : L₂ ⋙ H ⟶ G ⋙ L₂) :
    Algebra.liftFunctor (L₁ ⋙ L₂) (Algebra.compLiftNatTrans β₁ β₂) ≅
      Algebra.liftFunctor L₁ β₁ ⋙ Algebra.liftFunctor L₂ β₂ :=
  NatIso.ofComponents
    (fun A ↦ Algebra.isoMk (Iso.refl (L₂.obj (L₁.obj A.a))) (by simp))
    (fun f ↦ by ext; simp)

@[simp, grind =]
lemma Algebra.liftFunctorComp_hom_app_f (L₁ : C ⥤ D) (L₂ : D ⥤ E)
    (β₁ : L₁ ⋙ G ⟶ F ⋙ L₁) (β₂ : L₂ ⋙ H ⟶ G ⋙ L₂) (A : Algebra F) :
    ((Algebra.liftFunctorComp L₁ L₂ β₁ β₂).hom.app A).f = 𝟙 (L₂.obj (L₁.obj A.a)) := rfl

@[simp, grind =]
lemma Algebra.liftFunctorComp_inv_app_f (L₁ : C ⥤ D) (L₂ : D ⥤ E)
    (β₁ : L₁ ⋙ G ⟶ F ⋙ L₁) (β₂ : L₂ ⋙ H ⟶ G ⋙ L₂) (A : Algebra F) :
    ((Algebra.liftFunctorComp L₁ L₂ β₁ β₂).inv.app A).f = 𝟙 (L₂.obj (L₁.obj A.a)) := rfl

/-- A natural isomorphism `eL : L₁ ≅ L₂` intertwining `β₁` and `β₂` lifts to a natural isomorphism
`Algebra.liftFunctor L₁ β₁ ≅ Algebra.liftFunctor L₂ β₂`. -/
@[expose]
def Algebra.liftFunctorIsoOfNatIso {L₁ L₂ : C ⥤ D} (eL : L₁ ≅ L₂)
    (β₁ : L₁ ⋙ G ⟶ F ⋙ L₁) (β₂ : L₂ ⋙ G ⟶ F ⋙ L₂)
    (w : Functor.whiskerRight eL.hom G ≫ β₂ = β₁ ≫ Functor.whiskerLeft F eL.hom) :
    Algebra.liftFunctor L₁ β₁ ≅ Algebra.liftFunctor L₂ β₂ :=
  NatIso.ofComponents
    (fun A ↦ Algebra.isoMk (eL.app A.a) (by
      have hw := NatTrans.congr_app w A.a
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hw
      rw [Algebra.liftFunctor_obj_str, Algebra.liftFunctor_obj_str, Iso.app_hom,
        ← Category.assoc, hw, Category.assoc, ← eL.hom.naturality A.str, Category.assoc]))
    (fun f ↦ by ext; exact eL.hom.naturality f.f)

@[simp, grind =]
lemma Algebra.liftFunctorIsoOfNatIso_hom_app_f {L₁ L₂ : C ⥤ D} (eL : L₁ ≅ L₂)
    (β₁ : L₁ ⋙ G ⟶ F ⋙ L₁) (β₂ : L₂ ⋙ G ⟶ F ⋙ L₂)
    (w : Functor.whiskerRight eL.hom G ≫ β₂ = β₁ ≫ Functor.whiskerLeft F eL.hom)
    (A : Algebra F) :
    ((Algebra.liftFunctorIsoOfNatIso eL β₁ β₂ w).hom.app A).f = eL.hom.app A.a := rfl

@[simp, grind =]
lemma Algebra.liftFunctorIsoOfNatIso_inv_app_f {L₁ L₂ : C ⥤ D} (eL : L₁ ≅ L₂)
    (β₁ : L₁ ⋙ G ⟶ F ⋙ L₁) (β₂ : L₂ ⋙ G ⟶ F ⋙ L₂)
    (w : Functor.whiskerRight eL.hom G ≫ β₂ = β₁ ≫ Functor.whiskerLeft F eL.hom)
    (A : Algebra F) :
    ((Algebra.liftFunctorIsoOfNatIso eL β₁ β₂ w).inv.app A).f = eL.inv.app A.a := rfl

variable (F) in
/-- Lifting `𝟭 C` with `𝟙 F` is canonically naturally isomorphic to `𝟭 (Coalgebra F)`. -/
@[expose]
def Coalgebra.liftFunctorId : Coalgebra.liftFunctor (𝟭 C) (𝟙 F) ≅ 𝟭 (Coalgebra F) :=
  NatIso.ofComponents (fun V ↦ Coalgebra.isoMk (Iso.refl V.V) (by simp)) (fun f ↦ by ext; simp)

@[simp, grind =]
lemma Coalgebra.liftFunctorId_hom_app_f (F : C ⥤ C) (V : Coalgebra F) :
    ((Coalgebra.liftFunctorId F).hom.app V).f = 𝟙 V.V := rfl

@[simp, grind =]
lemma Coalgebra.liftFunctorId_inv_app_f (F : C ⥤ C) (V : Coalgebra F) :
    ((Coalgebra.liftFunctorId F).inv.app V).f = 𝟙 V.V := rfl

/-- Composite coalgebra-intertwining natural transformation `F ⋙ (L₁ ⋙ L₂) ⟶ (L₁ ⋙ L₂) ⋙ H` built
from `α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G` and `α₂ : G ⋙ L₂ ⟶ L₂ ⋙ H`. -/
def Coalgebra.compLiftNatTrans {L₁ : C ⥤ D} {L₂ : D ⥤ E}
    (α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G) (α₂ : G ⋙ L₂ ⟶ L₂ ⋙ H) :
    F ⋙ (L₁ ⋙ L₂) ⟶ (L₁ ⋙ L₂) ⋙ H :=
  (Functor.associator F L₁ L₂).inv ≫ Functor.whiskerRight α₁ L₂ ≫
    (Functor.associator L₁ G L₂).hom ≫ Functor.whiskerLeft L₁ α₂ ≫
    (Functor.associator L₁ L₂ H).inv

@[simp, grind =]
lemma Coalgebra.compLiftNatTrans_app {L₁ : C ⥤ D} {L₂ : D ⥤ E}
    (α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G) (α₂ : G ⋙ L₂ ⟶ L₂ ⋙ H) (X : C) :
    (Coalgebra.compLiftNatTrans α₁ α₂).app X = L₂.map (α₁.app X) ≫ α₂.app (L₁.obj X) := by
  simp [Coalgebra.compLiftNatTrans]

/-- Composition coherence natural isomorphism for `Coalgebra.liftFunctor` along `L₁ : C ⥤ D` and
`L₂ : D ⥤ E`. -/
@[expose]
def Coalgebra.liftFunctorComp (L₁ : C ⥤ D) (L₂ : D ⥤ E)
    (α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G) (α₂ : G ⋙ L₂ ⟶ L₂ ⋙ H) :
    Coalgebra.liftFunctor (L₁ ⋙ L₂) (Coalgebra.compLiftNatTrans α₁ α₂) ≅
      Coalgebra.liftFunctor L₁ α₁ ⋙ Coalgebra.liftFunctor L₂ α₂ :=
  NatIso.ofComponents
    (fun V ↦ Coalgebra.isoMk (Iso.refl (L₂.obj (L₁.obj V.V))) (by simp))
    (fun f ↦ by ext; simp)

@[simp, grind =]
lemma Coalgebra.liftFunctorComp_hom_app_f (L₁ : C ⥤ D) (L₂ : D ⥤ E)
    (α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G) (α₂ : G ⋙ L₂ ⟶ L₂ ⋙ H) (V : Coalgebra F) :
    ((Coalgebra.liftFunctorComp L₁ L₂ α₁ α₂).hom.app V).f = 𝟙 (L₂.obj (L₁.obj V.V)) := rfl

@[simp, grind =]
lemma Coalgebra.liftFunctorComp_inv_app_f (L₁ : C ⥤ D) (L₂ : D ⥤ E)
    (α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G) (α₂ : G ⋙ L₂ ⟶ L₂ ⋙ H) (V : Coalgebra F) :
    ((Coalgebra.liftFunctorComp L₁ L₂ α₁ α₂).inv.app V).f = 𝟙 (L₂.obj (L₁.obj V.V)) := rfl

/-- A natural isomorphism `eL : L₁ ≅ L₂` intertwining `α₁` and `α₂` lifts to a natural isomorphism
`Coalgebra.liftFunctor L₁ α₁ ≅ Coalgebra.liftFunctor L₂ α₂`. -/
@[expose]
def Coalgebra.liftFunctorIsoOfNatIso {L₁ L₂ : C ⥤ D} (eL : L₁ ≅ L₂)
    (α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G) (α₂ : F ⋙ L₂ ⟶ L₂ ⋙ G)
    (w : α₁ ≫ Functor.whiskerRight eL.hom G = Functor.whiskerLeft F eL.hom ≫ α₂) :
    Coalgebra.liftFunctor L₁ α₁ ≅ Coalgebra.liftFunctor L₂ α₂ :=
  NatIso.ofComponents
    (fun V ↦ Coalgebra.isoMk (eL.app V.V) (by
      have hw := NatTrans.congr_app w V.V
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hw
      rw [Coalgebra.liftFunctor_obj_str, Coalgebra.liftFunctor_obj_str, Iso.app_hom,
        Category.assoc, hw, ← Category.assoc, eL.hom.naturality V.str, Category.assoc]))
    (fun f ↦ by ext; exact eL.hom.naturality f.f)

@[simp, grind =]
lemma Coalgebra.liftFunctorIsoOfNatIso_hom_app_f {L₁ L₂ : C ⥤ D} (eL : L₁ ≅ L₂)
    (α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G) (α₂ : F ⋙ L₂ ⟶ L₂ ⋙ G)
    (w : α₁ ≫ Functor.whiskerRight eL.hom G = Functor.whiskerLeft F eL.hom ≫ α₂)
    (V : Coalgebra F) :
    ((Coalgebra.liftFunctorIsoOfNatIso eL α₁ α₂ w).hom.app V).f = eL.hom.app V.V := rfl

@[simp, grind =]
lemma Coalgebra.liftFunctorIsoOfNatIso_inv_app_f {L₁ L₂ : C ⥤ D} (eL : L₁ ≅ L₂)
    (α₁ : F ⋙ L₁ ⟶ L₁ ⋙ G) (α₂ : F ⋙ L₂ ⟶ L₂ ⋙ G)
    (w : α₁ ≫ Functor.whiskerRight eL.hom G = Functor.whiskerLeft F eL.hom ≫ α₂)
    (V : Coalgebra F) :
    ((Coalgebra.liftFunctorIsoOfNatIso eL α₁ α₂ w).inv.app V).f = eL.inv.app V.V := rfl

end LiftFunctor

/-! ### 2. Covariant Equivalence Lifting (`Algebra` and `Coalgebra`) -/

section EquivOfEquivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ C} {G : D ⥤ D}

/-- Conjugate an intertwining natural isomorphism `α : F ⋙ e.functor ≅ e.functor ⋙ G` across an
equivalence `e : C ≌ D` to obtain `G ⋙ e.inverse ≅ e.inverse ⋙ F`. -/
@[expose, implicit_reducible]
def conjIntertwinerIso (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G) :
    G ⋙ e.inverse ≅ e.inverse ⋙ F :=
  NatIso.ofComponents
    (fun Y ↦
      e.inverse.mapIso (G.mapIso (e.counitIso.symm.app Y)) ≪≫
        e.inverse.mapIso (α.symm.app (e.inverse.obj Y)) ≪≫
        e.unitIso.symm.app (F.obj (e.inverse.obj Y)))
    (fun {Y₁ Y₂} g ↦ by
      dsimp
      have hc : g ≫ e.counitIso.inv.app Y₂ =
          e.counitIso.inv.app Y₁ ≫ e.functor.map (e.inverse.map g) :=
        e.counitIso.inv.naturality g
      have h₂ := α.inv.naturality (e.inverse.map g)
      simp only [Functor.comp_map] at h₂
      have h₃ : e.inverse.map (e.functor.map (F.map (e.inverse.map g))) ≫
          e.unitIso.inv.app (F.obj (e.inverse.obj Y₂)) =
          e.unitIso.inv.app (F.obj (e.inverse.obj Y₁)) ≫ F.map (e.inverse.map g) :=
        e.unitIso.inv.naturality (F.map (e.inverse.map g))
      rw [← e.inverse.map_comp_assoc, ← G.map_comp, hc, G.map_comp, e.inverse.map_comp_assoc,
        ← e.inverse.map_comp_assoc (G.map (e.functor.map _)), h₂, e.inverse.map_comp_assoc,
        h₃, Category.assoc, Category.assoc])

@[simp, grind =]
lemma conjIntertwinerIso_hom_app (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G) (Y : D) :
    (conjIntertwinerIso e α).hom.app Y =
      e.inverse.map (G.map (e.counitIso.inv.app Y)) ≫
        e.inverse.map (α.inv.app (e.inverse.obj Y)) ≫
        e.unitIso.inv.app (F.obj (e.inverse.obj Y)) := rfl

@[simp, grind =]
lemma conjIntertwinerIso_inv_app (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G) (Y : D) :
    (conjIntertwinerIso e α).inv.app Y =
      e.unitIso.hom.app (F.obj (e.inverse.obj Y)) ≫
        e.inverse.map (α.hom.app (e.inverse.obj Y)) ≫
        e.inverse.map (G.map (e.counitIso.hom.app Y)) := by
  dsimp [conjIntertwinerIso]
  rw [Category.assoc]

/-- Conjugating an intertwining natural isomorphism across `e` and then across `e.symm` recovers
the original natural isomorphism. -/
@[simp]
theorem conjIntertwinerIso_symm (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G) :
    conjIntertwinerIso e.symm (conjIntertwinerIso e α) = α := by
  ext X
  simp only [conjIntertwinerIso_hom_app, Equivalence.symm_inverse, Equivalence.symm_counitIso,
    Iso.symm_inv, Equivalence.symm_functor, Equivalence.symm_unitIso, conjIntertwinerIso_inv_app,
    Functor.map_comp, Category.assoc]
  have h₁ : e.functor.map (e.inverse.map (G.map (e.counitIso.hom.app (e.functor.obj X)))) ≫
      e.counitIso.hom.app (G.obj (e.functor.obj X)) =
      e.counitIso.hom.app (G.obj (e.functor.obj (e.inverse.obj (e.functor.obj X)))) ≫
        G.map (e.counitIso.hom.app (e.functor.obj X)) :=
    e.counitIso.hom.naturality (G.map (e.counitIso.hom.app (e.functor.obj X)))
  have h₂ : e.functor.map (e.inverse.map (α.hom.app (e.inverse.obj (e.functor.obj X)))) ≫
      e.counitIso.hom.app (G.obj (e.functor.obj (e.inverse.obj (e.functor.obj X)))) =
      e.counitIso.hom.app (e.functor.obj (F.obj (e.inverse.obj (e.functor.obj X)))) ≫
        α.hom.app (e.inverse.obj (e.functor.obj X)) :=
    e.counitIso.hom.naturality (α.hom.app (e.inverse.obj (e.functor.obj X)))
  rw [h₁, ← Category.assoc (e.functor.map (e.inverse.map (α.hom.app _))), h₂, Category.assoc,
    ← Category.assoc (e.functor.map (e.unitIso.hom.app _)),
    e.functor_unitIso_comp (F.obj (e.inverse.obj (e.functor.obj X)))]
  dsimp
  rw [Category.id_comp]
  have h₃ := α.hom.naturality (e.unitIso.hom.app X)
  dsimp at h₃
  rw [← Category.assoc, h₃, Category.assoc, ← G.map_comp, e.functor_unitIso_comp X,
    G.map_id, Category.comp_id]

/-- Conjugate an algebra-direction intertwining natural isomorphism
`β : e.functor ⋙ G ≅ F ⋙ e.functor` across `e : C ≌ D` to obtain
`e.inverse ⋙ F ≅ G ⋙ e.inverse`. -/
@[expose, implicit_reducible]
def conjAlgebraIntertwinerIso (e : C ≌ D) (β : e.functor ⋙ G ≅ F ⋙ e.functor) :
    e.inverse ⋙ F ≅ G ⋙ e.inverse :=
  (conjIntertwinerIso e β.symm).symm

/-- Unfolding equation for `conjAlgebraIntertwinerIso`. -/
theorem conjAlgebraIntertwinerIso_def (e : C ≌ D) (β : e.functor ⋙ G ≅ F ⋙ e.functor) :
    conjAlgebraIntertwinerIso e β = (conjIntertwinerIso e β.symm).symm := rfl

@[simp, grind =]
lemma conjAlgebraIntertwinerIso_hom_app (e : C ≌ D) (β : e.functor ⋙ G ≅ F ⋙ e.functor)
    (Y : D) :
    (conjAlgebraIntertwinerIso e β).hom.app Y =
      e.unitIso.hom.app (F.obj (e.inverse.obj Y)) ≫
        e.inverse.map (β.inv.app (e.inverse.obj Y)) ≫
        e.inverse.map (G.map (e.counitIso.hom.app Y)) := by
  simp [conjAlgebraIntertwinerIso]

@[simp, grind =]
lemma conjAlgebraIntertwinerIso_inv_app (e : C ≌ D) (β : e.functor ⋙ G ≅ F ⋙ e.functor)
    (Y : D) :
    (conjAlgebraIntertwinerIso e β).inv.app Y =
      e.inverse.map (G.map (e.counitIso.inv.app Y)) ≫
        e.inverse.map (β.hom.app (e.inverse.obj Y)) ≫
        e.unitIso.inv.app (F.obj (e.inverse.obj Y)) := rfl

private lemma conjIntertwinerIso_unit_w (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G) (X : C) :
    e.inverse.map (α.hom.app X) ≫ (conjIntertwinerIso e α).hom.app (e.functor.obj X) =
      e.unitIso.inv.app (F.obj X) ≫ F.map (e.unitIso.hom.app X) := by
  rw [conjIntertwinerIso_hom_app]
  have hcounit : e.counitIso.inv.app (e.functor.obj X) = e.functor.map (e.unitIso.hom.app X) := by
    apply (cancel_mono (e.counitIso.hom.app (e.functor.obj X))).mp
    rw [Iso.inv_hom_id_app, e.functor_unitIso_comp X]
    rfl
  rw [hcounit, ← e.inverse.map_comp_assoc, ← e.inverse.map_comp_assoc]
  have hα : α.hom.app X ≫ G.map (e.functor.map (e.unitIso.hom.app X)) =
      e.functor.map (F.map (e.unitIso.hom.app X)) ≫ α.hom.app (e.inverse.obj (e.functor.obj X)) :=
    (α.hom.naturality (e.unitIso.hom.app X)).symm
  rw [Category.assoc (α.hom.app X), reassoc_of% hα, Iso.hom_inv_id_app]
  dsimp
  rw [Category.comp_id]
  exact e.unitIso.inv.naturality (F.map (e.unitIso.hom.app X))

private lemma conjIntertwinerIso_counit_w (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G)
    (Y : D) :
    e.functor.map ((conjIntertwinerIso e α).hom.app Y) ≫ α.hom.app (e.inverse.obj Y) =
      e.counitIso.hom.app (G.obj Y) ≫ G.map (e.counitIso.inv.app Y) := by
  have h := conjIntertwinerIso_unit_w e.symm (conjIntertwinerIso e α) Y
  rw [conjIntertwinerIso_symm] at h
  exact h

/-- Lift an equivalence `e : C ≌ D` together with an intertwining natural isomorphism
`α : F ⋙ e.functor ≅ e.functor ⋙ G` to an equivalence `Coalgebra F ≌ Coalgebra G`. -/
@[expose, implicit_reducible]
def Coalgebra.equivOfEquivalence (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G) :
    Coalgebra F ≌ Coalgebra G where
  functor := Coalgebra.liftFunctor e.functor α.hom
  inverse := Coalgebra.liftFunctor e.inverse (conjIntertwinerIso e α).hom
  unitIso := NatIso.ofComponents
    (fun V ↦ Coalgebra.isoMk (e.unitIso.app V.V) (by
      simp only [Functor.id_obj, Functor.comp_obj, Coalgebra.liftFunctor_obj_str,
        Coalgebra.liftFunctor_obj_V, Iso.app_hom]
      rw [e.inverse.map_comp, Category.assoc, conjIntertwinerIso_unit_w e α V.V, ← Category.assoc]
      have hnat := e.unitIso.hom.naturality V.str
      simp only [Functor.id_map, Functor.comp_map] at hnat
      rw [← hnat, Category.assoc, Iso.hom_inv_id_app_assoc]))
    (fun f ↦ by ext; exact e.unitIso.hom.naturality f.f)
  counitIso := NatIso.ofComponents
    (fun W ↦ Coalgebra.isoMk (e.counitIso.app W.V) (by
      simp only [Functor.comp_obj, Coalgebra.liftFunctor_obj_str, Coalgebra.liftFunctor_obj_V,
        Functor.id_obj, Iso.app_hom]
      have hc := congrArg (fun u ↦ e.functor.map (e.inverse.map W.str) ≫ u ≫
        G.map (e.counitIso.hom.app W.V)) (conjIntertwinerIso_counit_w e α W.V)
      simp only [e.functor.map_comp, Category.assoc] at hc ⊢
      rw [hc, ← G.map_comp, Iso.inv_hom_id_app]
      dsimp
      rw [G.map_id, Category.comp_id]
      exact e.counitIso.hom.naturality W.str))
    (fun g ↦ by ext; exact e.counitIso.hom.naturality g.f)
  functor_unitIso_comp V := by ext; exact e.functor_unitIso_comp V.V

@[simp, grind =]
lemma Coalgebra.equivOfEquivalence_functor (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G) :
    (Coalgebra.equivOfEquivalence e α).functor = Coalgebra.liftFunctor e.functor α.hom := rfl

@[simp, grind =]
lemma Coalgebra.equivOfEquivalence_inverse (e : C ≌ D) (α : F ⋙ e.functor ≅ e.functor ⋙ G) :
    (Coalgebra.equivOfEquivalence e α).inverse =
      Coalgebra.liftFunctor e.inverse (conjIntertwinerIso e α).hom := rfl

@[simp, grind =]
lemma Coalgebra.equivOfEquivalence_unitIso_hom_app_f (e : C ≌ D)
    (α : F ⋙ e.functor ≅ e.functor ⋙ G) (V : Coalgebra F) :
    ((Coalgebra.equivOfEquivalence e α).unitIso.hom.app V).f = e.unitIso.hom.app V.V := rfl

@[simp, grind =]
lemma Coalgebra.equivOfEquivalence_unitIso_inv_app_f (e : C ≌ D)
    (α : F ⋙ e.functor ≅ e.functor ⋙ G) (V : Coalgebra F) :
    ((Coalgebra.equivOfEquivalence e α).unitIso.inv.app V).f = e.unitIso.inv.app V.V := rfl

@[simp, grind =]
lemma Coalgebra.equivOfEquivalence_counitIso_hom_app_f (e : C ≌ D)
    (α : F ⋙ e.functor ≅ e.functor ⋙ G) (W : Coalgebra G) :
    ((Coalgebra.equivOfEquivalence e α).counitIso.hom.app W).f = e.counitIso.hom.app W.V := rfl

@[simp, grind =]
lemma Coalgebra.equivOfEquivalence_counitIso_inv_app_f (e : C ≌ D)
    (α : F ⋙ e.functor ≅ e.functor ⋙ G) (W : Coalgebra G) :
    ((Coalgebra.equivOfEquivalence e α).counitIso.inv.app W).f = e.counitIso.inv.app W.V := rfl

private lemma conjAlgebraIntertwinerIso_unit_w (e : C ≌ D)
    (β : e.functor ⋙ G ≅ F ⋙ e.functor) (X : C) :
    F.map (e.unitIso.hom.app X) ≫
        (conjAlgebraIntertwinerIso e β).hom.app (e.functor.obj X) ≫
        e.inverse.map (β.hom.app X) =
      e.unitIso.hom.app (F.obj X) := by
  have hu : F.map (e.unitIso.hom.app X) =
      e.unitIso.hom.app (F.obj X) ≫
        (e.unitIso.inv.app (F.obj X) ≫ F.map (e.unitIso.hom.app X)) := by simp
  rw [hu, ← conjIntertwinerIso_unit_w e β.symm X, Category.assoc]
  change e.unitIso.hom.app (F.obj X) ≫ (e.inverse.map (β.inv.app X) ≫
    (conjIntertwinerIso e β.symm).hom.app (e.functor.obj X)) ≫
    (conjIntertwinerIso e β.symm).inv.app (e.functor.obj X) ≫ e.inverse.map (β.hom.app X) = _
  rw [Category.assoc (e.inverse.map _), Iso.hom_inv_id_app_assoc, ← e.inverse.map_comp,
    Iso.inv_hom_id_app]
  simp

private lemma conjAlgebraIntertwinerIso_counit_w (e : C ≌ D)
    (β : e.functor ⋙ G ≅ F ⋙ e.functor) (Y : D) :
    β.hom.app (e.inverse.obj Y) ≫
        e.functor.map ((conjAlgebraIntertwinerIso e β).hom.app Y) ≫
        e.counitIso.hom.app (G.obj Y) =
      G.map (e.counitIso.hom.app Y) := by
  have hc : e.counitIso.hom.app (G.obj Y) =
      (e.counitIso.hom.app (G.obj Y) ≫ G.map (e.counitIso.inv.app Y)) ≫
        G.map (e.counitIso.hom.app Y) := by simp [← G.map_comp]
  rw [hc, ← conjIntertwinerIso_counit_w e β.symm Y]
  change β.hom.app (e.inverse.obj Y) ≫
    e.functor.map ((conjIntertwinerIso e β.symm).inv.app Y) ≫
    (e.functor.map ((conjIntertwinerIso e β.symm).hom.app Y) ≫ β.inv.app (e.inverse.obj Y)) ≫
    G.map (e.counitIso.hom.app Y) = _
  rw [← Category.assoc (e.functor.map _), ← e.functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp

/-- Lift an equivalence `e : C ≌ D` together with an intertwining natural isomorphism
`β : e.functor ⋙ G ≅ F ⋙ e.functor` to an equivalence `Algebra F ≌ Algebra G`. -/
@[expose, implicit_reducible]
def Algebra.equivOfEquivalence (e : C ≌ D) (β : e.functor ⋙ G ≅ F ⋙ e.functor) :
    Algebra F ≌ Algebra G where
  functor := Algebra.liftFunctor e.functor β.hom
  inverse := Algebra.liftFunctor e.inverse (conjAlgebraIntertwinerIso e β).hom
  unitIso := NatIso.ofComponents
    (fun A ↦ Algebra.isoMk (e.unitIso.app A.a) (by
      simp only [Functor.id_obj, Functor.comp_obj, Algebra.liftFunctor_obj_str,
        Algebra.liftFunctor_obj_a, Iso.app_hom]
      rw [e.inverse.map_comp, ← Category.assoc, ← Category.assoc,
        show (F.map (e.unitIso.hom.app A.a) ≫
          (conjAlgebraIntertwinerIso e β).hom.app (e.functor.obj A.a)) ≫
          e.inverse.map (β.hom.app A.a) = e.unitIso.hom.app (F.obj A.a) from by
            rw [Category.assoc]; exact conjAlgebraIntertwinerIso_unit_w e β A.a]
      exact (e.unitIso.hom.naturality A.str).symm))
    (fun f ↦ by ext; exact e.unitIso.hom.naturality f.f)
  counitIso := NatIso.ofComponents
    (fun B ↦ Algebra.isoMk (e.counitIso.app B.a) (by
      simp only [Functor.comp_obj, Algebra.liftFunctor_obj_str, Algebra.liftFunctor_obj_a,
        Functor.id_obj, Iso.app_hom]
      have hnat : e.functor.map (e.inverse.map B.str) ≫ e.counitIso.hom.app B.a =
          e.counitIso.hom.app (G.obj B.a) ≫ B.str := e.counitIso.hom.naturality B.str
      rw [e.functor.map_comp, Category.assoc, Category.assoc, hnat, ← Category.assoc,
        ← Category.assoc, show (β.hom.app (e.inverse.obj B.a) ≫
          e.functor.map ((conjAlgebraIntertwinerIso e β).hom.app B.a)) ≫
          e.counitIso.hom.app (G.obj B.a) = G.map (e.counitIso.hom.app B.a) from by
            rw [Category.assoc]; exact conjAlgebraIntertwinerIso_counit_w e β B.a]))
    (fun g ↦ by ext; exact e.counitIso.hom.naturality g.f)
  functor_unitIso_comp A := by ext; exact e.functor_unitIso_comp A.a

@[simp, grind =]
lemma Algebra.equivOfEquivalence_functor (e : C ≌ D) (β : e.functor ⋙ G ≅ F ⋙ e.functor) :
    (Algebra.equivOfEquivalence e β).functor = Algebra.liftFunctor e.functor β.hom := rfl

@[simp, grind =]
lemma Algebra.equivOfEquivalence_inverse (e : C ≌ D) (β : e.functor ⋙ G ≅ F ⋙ e.functor) :
    (Algebra.equivOfEquivalence e β).inverse =
      Algebra.liftFunctor e.inverse (conjAlgebraIntertwinerIso e β).hom := rfl

@[simp, grind =]
lemma Algebra.equivOfEquivalence_unitIso_hom_app_f (e : C ≌ D)
    (β : e.functor ⋙ G ≅ F ⋙ e.functor) (A : Algebra F) :
    ((Algebra.equivOfEquivalence e β).unitIso.hom.app A).f = e.unitIso.hom.app A.a := rfl

@[simp, grind =]
lemma Algebra.equivOfEquivalence_unitIso_inv_app_f (e : C ≌ D)
    (β : e.functor ⋙ G ≅ F ⋙ e.functor) (A : Algebra F) :
    ((Algebra.equivOfEquivalence e β).unitIso.inv.app A).f = e.unitIso.inv.app A.a := rfl

@[simp, grind =]
lemma Algebra.equivOfEquivalence_counitIso_hom_app_f (e : C ≌ D)
    (β : e.functor ⋙ G ≅ F ⋙ e.functor) (B : Algebra G) :
    ((Algebra.equivOfEquivalence e β).counitIso.hom.app B).f = e.counitIso.hom.app B.a := rfl

@[simp, grind =]
lemma Algebra.equivOfEquivalence_counitIso_inv_app_f (e : C ≌ D)
    (β : e.functor ⋙ G ≅ F ⋙ e.functor) (B : Algebra G) :
    ((Algebra.equivOfEquivalence e β).counitIso.inv.app B).f = e.counitIso.inv.app B.a := rfl

end EquivOfEquivalence

/-! ### 3. Opposite Category Duality Between `Algebra` and `Coalgebra` -/

section OppositeDuality

variable {C : Type u₁} [Category.{v₁} C]

/-- Canonical functor `(Algebra F)ᵒᵖ ⥤ Coalgebra F.op` sending `op A` to `(op A.a, A.str.op)`. -/
@[expose, implicit_reducible]
def Algebra.opToCoalgebraOp (F : C ⥤ C) : (Algebra F)ᵒᵖ ⥤ Coalgebra F.op where
  obj A := { V := op A.unop.a, str := A.unop.str.op }
  map f := { f := f.unop.f.op, h := congrArg Quiver.Hom.op f.unop.h }

@[simp, grind =]
lemma Algebra.opToCoalgebraOp_obj_V (F : C ⥤ C) (A : (Algebra F)ᵒᵖ) :
    ((Algebra.opToCoalgebraOp F).obj A).V = op A.unop.a := rfl

@[simp, grind =]
lemma Algebra.opToCoalgebraOp_obj_str (F : C ⥤ C) (A : (Algebra F)ᵒᵖ) :
    ((Algebra.opToCoalgebraOp F).obj A).str = A.unop.str.op := rfl

@[simp, grind =]
lemma Algebra.opToCoalgebraOp_map_f (F : C ⥤ C) {A₁ A₂ : (Algebra F)ᵒᵖ} (f : A₁ ⟶ A₂) :
    ((Algebra.opToCoalgebraOp F).map f).f = f.unop.f.op := rfl

@[simp]
theorem Algebra.opToCoalgebraOp_forget (F : C ⥤ C) :
    Algebra.opToCoalgebraOp F ⋙ Coalgebra.forget F.op = (Algebra.forget F).op := rfl

/-- Canonical functor `Coalgebra F.op ⥤ (Algebra F)ᵒᵖ` sending `V` to `op (V.V.unop, V.str.unop)`.
-/
@[expose, implicit_reducible]
def Coalgebra.coalgebraOpToAlgebraOp (F : C ⥤ C) : Coalgebra F.op ⥤ (Algebra F)ᵒᵖ where
  obj V := op { a := V.V.unop, str := V.str.unop }
  map g := Quiver.Hom.op { f := g.f.unop, h := congrArg Quiver.Hom.unop g.h }

@[simp, grind =]
lemma Coalgebra.coalgebraOpToAlgebraOp_obj_unop_a (F : C ⥤ C) (V : Coalgebra F.op) :
    ((Coalgebra.coalgebraOpToAlgebraOp F).obj V).unop.a = V.V.unop := rfl

@[simp, grind =]
lemma Coalgebra.coalgebraOpToAlgebraOp_obj_unop_str (F : C ⥤ C) (V : Coalgebra F.op) :
    ((Coalgebra.coalgebraOpToAlgebraOp F).obj V).unop.str = V.str.unop := rfl

@[simp, grind =]
lemma Coalgebra.coalgebraOpToAlgebraOp_map_unop_f (F : C ⥤ C) {V₁ V₂ : Coalgebra F.op}
    (g : V₁ ⟶ V₂) :
    (((Coalgebra.coalgebraOpToAlgebraOp F).map g).unop).f = g.f.unop := rfl

@[simp]
theorem Coalgebra.coalgebraOpToAlgebraOp_forget (F : C ⥤ C) :
    Coalgebra.coalgebraOpToAlgebraOp F ⋙ (Algebra.forget F).op = Coalgebra.forget F.op := rfl

/-- Canonical equivalence `(Algebra F)ᵒᵖ ≌ Coalgebra F.op` identifying opposite `F`-algebras with
`F.op`-coalgebras. -/
@[expose, implicit_reducible]
def Algebra.opEquivCoalgebraOp (F : C ⥤ C) : (Algebra F)ᵒᵖ ≌ Coalgebra F.op where
  functor := Algebra.opToCoalgebraOp F
  inverse := Coalgebra.coalgebraOpToAlgebraOp F
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id,
      Category.id_comp]; apply Quiver.Hom.unop_inj; ext; rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)
  functor_unitIso_comp _ := by ext; simp

@[simp, grind =]
lemma Algebra.opEquivCoalgebraOp_functor (F : C ⥤ C) :
    (Algebra.opEquivCoalgebraOp F).functor = Algebra.opToCoalgebraOp F := rfl

@[simp, grind =]
lemma Algebra.opEquivCoalgebraOp_inverse (F : C ⥤ C) :
    (Algebra.opEquivCoalgebraOp F).inverse = Coalgebra.coalgebraOpToAlgebraOp F := rfl

/-- Canonical functor `(Coalgebra F)ᵒᵖ ⥤ Algebra F.op` sending `op V` to `(op V.V, V.str.op)`. -/
@[expose, implicit_reducible]
def Coalgebra.opToAlgebraOp (F : C ⥤ C) : (Coalgebra F)ᵒᵖ ⥤ Algebra F.op where
  obj V := { a := op V.unop.V, str := V.unop.str.op }
  map f := { f := f.unop.f.op, h := congrArg Quiver.Hom.op f.unop.h }

@[simp, grind =]
lemma Coalgebra.opToAlgebraOp_obj_a (F : C ⥤ C) (V : (Coalgebra F)ᵒᵖ) :
    ((Coalgebra.opToAlgebraOp F).obj V).a = op V.unop.V := rfl

@[simp, grind =]
lemma Coalgebra.opToAlgebraOp_obj_str (F : C ⥤ C) (V : (Coalgebra F)ᵒᵖ) :
    ((Coalgebra.opToAlgebraOp F).obj V).str = V.unop.str.op := rfl

@[simp, grind =]
lemma Coalgebra.opToAlgebraOp_map_f (F : C ⥤ C) {V₁ V₂ : (Coalgebra F)ᵒᵖ} (f : V₁ ⟶ V₂) :
    ((Coalgebra.opToAlgebraOp F).map f).f = f.unop.f.op := rfl

/-- Canonical functor `Algebra F.op ⥤ (Coalgebra F)ᵒᵖ` sending `A` to `op (A.a.unop, A.str.unop)`.
-/
@[expose, implicit_reducible]
def Algebra.algebraOpToCoalgebraOp (F : C ⥤ C) : Algebra F.op ⥤ (Coalgebra F)ᵒᵖ where
  obj A := op { V := A.a.unop, str := A.str.unop }
  map g := Quiver.Hom.op { f := g.f.unop, h := congrArg Quiver.Hom.unop g.h }

@[simp, grind =]
lemma Algebra.algebraOpToCoalgebraOp_obj_unop_V (F : C ⥤ C) (A : Algebra F.op) :
    ((Algebra.algebraOpToCoalgebraOp F).obj A).unop.V = A.a.unop := rfl

@[simp, grind =]
lemma Algebra.algebraOpToCoalgebraOp_obj_unop_str (F : C ⥤ C) (A : Algebra F.op) :
    ((Algebra.algebraOpToCoalgebraOp F).obj A).unop.str = A.str.unop := rfl

@[simp, grind =]
lemma Algebra.algebraOpToCoalgebraOp_map_unop_f (F : C ⥤ C) {A₁ A₂ : Algebra F.op}
    (g : A₁ ⟶ A₂) :
    (((Algebra.algebraOpToCoalgebraOp F).map g).unop).f = g.f.unop := rfl

/-- Canonical equivalence `(Coalgebra F)ᵒᵖ ≌ Algebra F.op` identifying opposite `F`-coalgebras with
`F.op`-algebras. -/
@[expose, implicit_reducible]
def Coalgebra.opEquivAlgebraOp (F : C ⥤ C) : (Coalgebra F)ᵒᵖ ≌ Algebra F.op where
  functor := Coalgebra.opToAlgebraOp F
  inverse := Algebra.algebraOpToCoalgebraOp F
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Category.comp_id,
      Category.id_comp]; apply Quiver.Hom.unop_inj; ext; rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; simp)
  functor_unitIso_comp _ := by ext; simp

@[simp, grind =]
lemma Coalgebra.opEquivAlgebraOp_functor (F : C ⥤ C) :
    (Coalgebra.opEquivAlgebraOp F).functor = Coalgebra.opToAlgebraOp F := rfl

@[simp, grind =]
lemma Coalgebra.opEquivAlgebraOp_inverse (F : C ⥤ C) :
    (Coalgebra.opEquivAlgebraOp F).inverse = Algebra.algebraOpToCoalgebraOp F := rfl

end OppositeDuality

/-! ### 4. Contravariant / Jacobs Dual-Equivalence Lifting (`(Algebra S)ᵒᵖ ≌ Coalgebra T`) -/

section DualEquivalenceLifting

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {S : C ⥤ C} {T : D ⥤ D}

/-- Contravariant lifting functor `(Algebra S)ᵒᵖ ⥤ Coalgebra T` along `Q : Cᵒᵖ ⥤ D` and
`ζ : S.op ⋙ Q ⟶ Q ⋙ T`, sending `op A` to `(Q.obj (op A.a), Q.map A.str.op ≫ ζ.app (op A.a))`. -/
@[expose, implicit_reducible]
def Algebra.dualLiftToCoalgebra (Q : Cᵒᵖ ⥤ D) (ζ : S.op ⋙ Q ⟶ Q ⋙ T) :
    (Algebra S)ᵒᵖ ⥤ Coalgebra T :=
  Algebra.opToCoalgebraOp S ⋙ Coalgebra.liftFunctor Q ζ

/-- Factorization of `Algebra.dualLiftToCoalgebra` through `Algebra.opToCoalgebraOp` and
`Coalgebra.liftFunctor`. -/
theorem Algebra.dualLiftToCoalgebra_eq_comp (Q : Cᵒᵖ ⥤ D) (ζ : S.op ⋙ Q ⟶ Q ⋙ T) :
    Algebra.dualLiftToCoalgebra Q ζ = Algebra.opToCoalgebraOp S ⋙ Coalgebra.liftFunctor Q ζ :=
  rfl

@[simp, grind =]
lemma Algebra.dualLiftToCoalgebra_obj_V (Q : Cᵒᵖ ⥤ D) (ζ : S.op ⋙ Q ⟶ Q ⋙ T) (A : (Algebra S)ᵒᵖ) :
    ((Algebra.dualLiftToCoalgebra Q ζ).obj A).V = Q.obj (op A.unop.a) := rfl

@[simp, grind =]
lemma Algebra.dualLiftToCoalgebra_obj_str (Q : Cᵒᵖ ⥤ D) (ζ : S.op ⋙ Q ⟶ Q ⋙ T)
    (A : (Algebra S)ᵒᵖ) :
    ((Algebra.dualLiftToCoalgebra Q ζ).obj A).str = Q.map A.unop.str.op ≫ ζ.app (op A.unop.a) :=
  rfl

@[simp, grind =]
lemma Algebra.dualLiftToCoalgebra_map_f (Q : Cᵒᵖ ⥤ D) (ζ : S.op ⋙ Q ⟶ Q ⋙ T)
    {A₁ A₂ : (Algebra S)ᵒᵖ} (f : A₁ ⟶ A₂) :
    ((Algebra.dualLiftToCoalgebra Q ζ).map f).f = Q.map f.unop.f.op := rfl

@[simp]
theorem Algebra.dualLiftToCoalgebra_forget (Q : Cᵒᵖ ⥤ D) (ζ : S.op ⋙ Q ⟶ Q ⋙ T) :
    Algebra.dualLiftToCoalgebra Q ζ ⋙ Coalgebra.forget T = (Algebra.forget S).op ⋙ Q := rfl

/-- Contravariant lifting functor `Coalgebra T ⥤ (Algebra S)ᵒᵖ` along `R : D ⥤ Cᵒᵖ` and
`θ : T ⋙ R ⟶ R ⋙ S.op`, sending `V` to
`op ((R.obj V.V).unop, (θ.app V.V).unop ≫ (R.map V.str).unop)`. -/
@[expose, implicit_reducible]
def Coalgebra.dualLiftToAlgebraOp (R : D ⥤ Cᵒᵖ) (θ : T ⋙ R ⟶ R ⋙ S.op) :
    Coalgebra T ⥤ (Algebra S)ᵒᵖ :=
  Coalgebra.liftFunctor R θ ⋙ Coalgebra.coalgebraOpToAlgebraOp S

/-- Factorization of `Coalgebra.dualLiftToAlgebraOp` through `Coalgebra.liftFunctor` and
`Coalgebra.coalgebraOpToAlgebraOp`. -/
theorem Coalgebra.dualLiftToAlgebraOp_eq_comp (R : D ⥤ Cᵒᵖ) (θ : T ⋙ R ⟶ R ⋙ S.op) :
    Coalgebra.dualLiftToAlgebraOp R θ =
      Coalgebra.liftFunctor R θ ⋙ Coalgebra.coalgebraOpToAlgebraOp S :=
  rfl

@[simp, grind =]
lemma Coalgebra.dualLiftToAlgebraOp_obj_unop_a (R : D ⥤ Cᵒᵖ) (θ : T ⋙ R ⟶ R ⋙ S.op)
    (V : Coalgebra T) :
    ((Coalgebra.dualLiftToAlgebraOp R θ).obj V).unop.a = (R.obj V.V).unop := rfl

@[simp, grind =]
lemma Coalgebra.dualLiftToAlgebraOp_obj_unop_str (R : D ⥤ Cᵒᵖ) (θ : T ⋙ R ⟶ R ⋙ S.op)
    (V : Coalgebra T) :
    ((Coalgebra.dualLiftToAlgebraOp R θ).obj V).unop.str =
      (θ.app V.V).unop ≫ (R.map V.str).unop := rfl

@[simp, grind =]
lemma Coalgebra.dualLiftToAlgebraOp_map_unop_f (R : D ⥤ Cᵒᵖ) (θ : T ⋙ R ⟶ R ⋙ S.op)
    {V₁ V₂ : Coalgebra T} (g : V₁ ⟶ V₂) :
    (((Coalgebra.dualLiftToAlgebraOp R θ).map g).unop).f = (R.map g.f).unop := rfl

@[simp]
theorem Coalgebra.dualLiftToAlgebraOp_forget (R : D ⥤ Cᵒᵖ) (θ : T ⋙ R ⟶ R ⋙ S.op) :
    Coalgebra.dualLiftToAlgebraOp R θ ⋙ (Algebra.forget S).op = Coalgebra.forget T ⋙ R := rfl

/-- Given a dual equivalence `e : Cᵒᵖ ≌ D` and `θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op`, construct
the mate natural isomorphism `ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T`. -/
@[expose, implicit_reducible]
def dualIntertwinerMate (e : Cᵒᵖ ≌ D) (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) :
    S.op ⋙ e.functor ≅ e.functor ⋙ T :=
  conjIntertwinerIso e.symm θ

/-- Unfolding equation for `dualIntertwinerMate`. -/
theorem dualIntertwinerMate_def (e : Cᵒᵖ ≌ D) (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) :
    dualIntertwinerMate e θ = conjIntertwinerIso e.symm θ := rfl

@[simp, grind =]
lemma dualIntertwinerMate_hom_app (e : Cᵒᵖ ≌ D) (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) (X : Cᵒᵖ) :
    (dualIntertwinerMate e θ).hom.app X =
      e.functor.map (S.op.map (e.unitIso.hom.app X)) ≫
        e.functor.map (θ.inv.app (e.functor.obj X)) ≫
        e.counitIso.hom.app (T.obj (e.functor.obj X)) := rfl

@[simp, grind =]
lemma dualIntertwinerMate_inv_app (e : Cᵒᵖ ≌ D) (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) (X : Cᵒᵖ) :
    (dualIntertwinerMate e θ).inv.app X =
      e.counitIso.inv.app (T.obj (e.functor.obj X)) ≫
        e.functor.map (θ.hom.app (e.functor.obj X)) ≫
        e.functor.map (S.op.map (e.unitIso.inv.app X)) := by
  simp [dualIntertwinerMate]

/-- Symmetric mate construction across `e : Cᵒᵖ ≌ D`, turning `ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T`
into `T ⋙ e.inverse ≅ e.inverse ⋙ S.op`. -/
@[expose, implicit_reducible]
def dualFunctorIntertwinerMate (e : Cᵒᵖ ≌ D) (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T) :
    T ⋙ e.inverse ≅ e.inverse ⋙ S.op :=
  conjIntertwinerIso e ζ

/-- Unfolding equation for `dualFunctorIntertwinerMate`. -/
theorem dualFunctorIntertwinerMate_def (e : Cᵒᵖ ≌ D) (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T) :
    dualFunctorIntertwinerMate e ζ = conjIntertwinerIso e ζ := rfl

@[simp, grind =]
lemma dualFunctorIntertwinerMate_hom_app (e : Cᵒᵖ ≌ D) (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T)
    (Y : D) :
    (dualFunctorIntertwinerMate e ζ).hom.app Y =
      e.inverse.map (T.map (e.counitIso.inv.app Y)) ≫
        e.inverse.map (ζ.inv.app (e.inverse.obj Y)) ≫
        e.unitIso.inv.app (S.op.obj (e.inverse.obj Y)) := rfl

@[simp, grind =]
lemma dualFunctorIntertwinerMate_inv_app (e : Cᵒᵖ ≌ D) (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T)
    (Y : D) :
    (dualFunctorIntertwinerMate e ζ).inv.app Y =
      e.unitIso.hom.app (S.op.obj (e.inverse.obj Y)) ≫
        e.inverse.map (ζ.hom.app (e.inverse.obj Y)) ≫
        e.inverse.map (T.map (e.counitIso.hom.app Y)) := by
  simp [dualFunctorIntertwinerMate]

@[simp]
theorem dualFunctorIntertwinerMate_dualIntertwinerMate (e : Cᵒᵖ ≌ D)
    (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) :
    dualFunctorIntertwinerMate e (dualIntertwinerMate e θ) = θ :=
  conjIntertwinerIso_symm e.symm θ

@[simp]
theorem dualIntertwinerMate_dualFunctorIntertwinerMate (e : Cᵒᵖ ≌ D)
    (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T) :
    dualIntertwinerMate e (dualFunctorIntertwinerMate e ζ) = ζ :=
  conjIntertwinerIso_symm e ζ

/-- Jacobs dual-equivalence lifting: a dual equivalence `e : Cᵒᵖ ≌ D` together with an intertwining
natural isomorphism `θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op` lifts to a dual equivalence
`(Algebra S)ᵒᵖ ≌ Coalgebra T` whose `inverse` is `Coalgebra.dualLiftToAlgebraOp e.inverse θ.hom`
and whose `functor` is `Algebra.dualLiftToCoalgebra e.functor (dualIntertwinerMate e θ).hom`. -/
@[expose, implicit_reducible]
def Algebra.dualEquivCoalgebra (e : Cᵒᵖ ≌ D) (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) :
    (Algebra S)ᵒᵖ ≌ Coalgebra T :=
  (Algebra.opEquivCoalgebraOp S).trans (Coalgebra.equivOfEquivalence e.symm θ).symm

/-- Unfolding equation for `Algebra.dualEquivCoalgebra`. -/
theorem Algebra.dualEquivCoalgebra_def (e : Cᵒᵖ ≌ D) (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) :
    Algebra.dualEquivCoalgebra e θ =
      (Algebra.opEquivCoalgebraOp S).trans (Coalgebra.equivOfEquivalence e.symm θ).symm := rfl

@[simp, grind =]
lemma Algebra.dualEquivCoalgebra_functor (e : Cᵒᵖ ≌ D) (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) :
    (Algebra.dualEquivCoalgebra e θ).functor =
      Algebra.dualLiftToCoalgebra e.functor (dualIntertwinerMate e θ).hom := rfl

@[simp, grind =]
lemma Algebra.dualEquivCoalgebra_inverse (e : Cᵒᵖ ≌ D) (θ : T ⋙ e.inverse ≅ e.inverse ⋙ S.op) :
    (Algebra.dualEquivCoalgebra e θ).inverse =
      Coalgebra.dualLiftToAlgebraOp e.inverse θ.hom := rfl

/-- Symmetric Jacobs dual-equivalence lifting starting from a forward-functor intertwining natural
isomorphism `ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T`. -/
@[expose, implicit_reducible]
def Algebra.dualEquivCoalgebraOfFunctorIso (e : Cᵒᵖ ≌ D) (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T) :
    (Algebra S)ᵒᵖ ≌ Coalgebra T :=
  (Algebra.opEquivCoalgebraOp S).trans (Coalgebra.equivOfEquivalence e ζ)

/-- Unfolding equation for `Algebra.dualEquivCoalgebraOfFunctorIso`. -/
theorem Algebra.dualEquivCoalgebraOfFunctorIso_def (e : Cᵒᵖ ≌ D)
    (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T) :
    Algebra.dualEquivCoalgebraOfFunctorIso e ζ =
      (Algebra.opEquivCoalgebraOp S).trans (Coalgebra.equivOfEquivalence e ζ) := rfl

@[simp, grind =]
lemma Algebra.dualEquivCoalgebraOfFunctorIso_functor (e : Cᵒᵖ ≌ D)
    (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T) :
    (Algebra.dualEquivCoalgebraOfFunctorIso e ζ).functor =
      Algebra.dualLiftToCoalgebra e.functor ζ.hom := rfl

@[simp, grind =]
lemma Algebra.dualEquivCoalgebraOfFunctorIso_inverse (e : Cᵒᵖ ≌ D)
    (ζ : S.op ⋙ e.functor ≅ e.functor ⋙ T) :
    (Algebra.dualEquivCoalgebraOfFunctorIso e ζ).inverse =
      Coalgebra.dualLiftToAlgebraOp e.inverse (dualFunctorIntertwinerMate e ζ).hom := rfl

end DualEquivalenceLifting

/-! ### 5. Compatibility of Lifted Functors with Commuting Duality Squares -/

section DualitySquares

variable {C₁ : Type u₁} [Category.{v₁} C₁] {D₁ : Type u₂} [Category.{v₂} D₁]
  {C₂ : Type u₃} [Category.{v₃} C₂] {D₂ : Type u₄} [Category.{v₄} D₂]
  {S₁ : C₁ ⥤ C₁} {T₁ : D₁ ⥤ D₁} {S₂ : C₂ ⥤ C₂} {T₂ : D₂ ⥤ D₂}

/-- Opposite of an algebra-lifting natural transformation `β : K ⋙ S₂ ⟶ S₁ ⋙ K`, typed as a
coalgebra-lifting natural transformation `S₁.op ⋙ K.op ⟶ K.op ⋙ S₂.op`. -/
@[expose, implicit_reducible]
def Algebra.opLiftNatTrans {K : C₁ ⥤ C₂} (β : K ⋙ S₂ ⟶ S₁ ⋙ K) :
    S₁.op ⋙ K.op ⟶ K.op ⋙ S₂.op where
  app X := (β.app X.unop).op
  naturality _ _ f := Quiver.Hom.unop_inj (β.naturality f.unop).symm

@[simp, grind =]
lemma Algebra.opLiftNatTrans_app {K : C₁ ⥤ C₂} (β : K ⋙ S₂ ⟶ S₁ ⋙ K) (X : C₁ᵒᵖ) :
    (Algebra.opLiftNatTrans β).app X = (β.app X.unop).op := rfl

/-- Strict compatibility of `Algebra.liftFunctor` with `Algebra.opToCoalgebraOp` under opposite
functors. -/
theorem Algebra.liftFunctor_op_comp_opToCoalgebraOp (K : C₁ ⥤ C₂) (β : K ⋙ S₂ ⟶ S₁ ⋙ K) :
    (Algebra.liftFunctor K β).op ⋙ Algebra.opToCoalgebraOp S₂ =
      Algebra.opToCoalgebraOp S₁ ⋙ Coalgebra.liftFunctor K.op (Algebra.opLiftNatTrans β) :=
  rfl

/-- Strict compatibility of `Coalgebra.coalgebraOpToAlgebraOp` with `(Algebra.liftFunctor K β).op`.
-/
theorem Coalgebra.coalgebraOpToAlgebraOp_comp_liftFunctor_op (K : C₁ ⥤ C₂)
    (β : K ⋙ S₂ ⟶ S₁ ⋙ K) :
    Coalgebra.coalgebraOpToAlgebraOp S₁ ⋙ (Algebra.liftFunctor K β).op =
      Coalgebra.liftFunctor K.op (Algebra.opLiftNatTrans β) ⋙
        Coalgebra.coalgebraOpToAlgebraOp S₂ :=
  rfl

/-- Commuting-square natural isomorphism for contravariant algebra-to-coalgebra liftings along a
natural isomorphism `eQ : Q₁ ⋙ U ≅ K.op ⋙ Q₂`. -/
@[expose]
def Algebra.dualLiftToCoalgebraSquareIso {Q₁ : C₁ᵒᵖ ⥤ D₁} {Q₂ : C₂ᵒᵖ ⥤ D₂}
    {K : C₁ ⥤ C₂} {U : D₁ ⥤ D₂}
    (ζ₁ : S₁.op ⋙ Q₁ ⟶ Q₁ ⋙ T₁) (ζ₂ : S₂.op ⋙ Q₂ ⟶ Q₂ ⋙ T₂)
    (βK : K ⋙ S₂ ⟶ S₁ ⋙ K) (αU : T₁ ⋙ U ⟶ U ⋙ T₂) (eQ : Q₁ ⋙ U ≅ K.op ⋙ Q₂)
    (w : Coalgebra.compLiftNatTrans ζ₁ αU ≫ Functor.whiskerRight eQ.hom T₂ =
      Functor.whiskerLeft S₁.op eQ.hom ≫
        Coalgebra.compLiftNatTrans (Algebra.opLiftNatTrans βK) ζ₂) :
    Algebra.dualLiftToCoalgebra Q₁ ζ₁ ⋙ Coalgebra.liftFunctor U αU ≅
      (Algebra.liftFunctor K βK).op ⋙ Algebra.dualLiftToCoalgebra Q₂ ζ₂ :=
  NatIso.ofComponents
    (fun A ↦ Coalgebra.isoMk (eQ.app (op A.unop.a)) (by
      have hw := NatTrans.congr_app w (op A.unop.a)
      simp only [NatTrans.comp_app, Coalgebra.compLiftNatTrans_app, Functor.whiskerRight_app,
        Functor.whiskerLeft_app, Functor.op_obj, unop_op, Algebra.opLiftNatTrans_app,
        Category.assoc] at hw
      dsimp
      rw [U.map_comp, Category.assoc, Category.assoc, hw, ← Category.assoc (U.map _),
        ← Functor.comp_map Q₁ U, eQ.hom.naturality A.unop.str.op, Functor.comp_map K.op Q₂,
        Functor.op_map, Q₂.map_comp]
      simp only [Category.assoc, Quiver.Hom.unop_op]))
    (fun f ↦ by ext; exact eQ.hom.naturality f.unop.f.op)

@[simp, grind =]
lemma Algebra.dualLiftToCoalgebraSquareIso_hom_app_f {Q₁ : C₁ᵒᵖ ⥤ D₁} {Q₂ : C₂ᵒᵖ ⥤ D₂}
    {K : C₁ ⥤ C₂} {U : D₁ ⥤ D₂}
    (ζ₁ : S₁.op ⋙ Q₁ ⟶ Q₁ ⋙ T₁) (ζ₂ : S₂.op ⋙ Q₂ ⟶ Q₂ ⋙ T₂)
    (βK : K ⋙ S₂ ⟶ S₁ ⋙ K) (αU : T₁ ⋙ U ⟶ U ⋙ T₂) (eQ : Q₁ ⋙ U ≅ K.op ⋙ Q₂)
    (w : Coalgebra.compLiftNatTrans ζ₁ αU ≫ Functor.whiskerRight eQ.hom T₂ =
      Functor.whiskerLeft S₁.op eQ.hom ≫
        Coalgebra.compLiftNatTrans (Algebra.opLiftNatTrans βK) ζ₂)
    (A : (Algebra S₁)ᵒᵖ) :
    ((Algebra.dualLiftToCoalgebraSquareIso ζ₁ ζ₂ βK αU eQ w).hom.app A).f =
      eQ.hom.app (op A.unop.a) := rfl

/-- Commuting-square natural isomorphism for contravariant coalgebra-to-algebra liftings along a
natural isomorphism `eR : R₁ ⋙ K.op ≅ U ⋙ R₂`. -/
@[expose]
def Coalgebra.dualLiftToAlgebraOpSquareIso {R₁ : D₁ ⥤ C₁ᵒᵖ} {R₂ : D₂ ⥤ C₂ᵒᵖ}
    {K : C₁ ⥤ C₂} {U : D₁ ⥤ D₂}
    (θ₁ : T₁ ⋙ R₁ ⟶ R₁ ⋙ S₁.op) (θ₂ : T₂ ⋙ R₂ ⟶ R₂ ⋙ S₂.op)
    (βK : K ⋙ S₂ ⟶ S₁ ⋙ K) (αU : T₁ ⋙ U ⟶ U ⋙ T₂) (eR : R₁ ⋙ K.op ≅ U ⋙ R₂)
    (w : Coalgebra.compLiftNatTrans θ₁ (Algebra.opLiftNatTrans βK) ≫
        Functor.whiskerRight eR.hom S₂.op =
      Functor.whiskerLeft T₁ eR.hom ≫ Coalgebra.compLiftNatTrans αU θ₂) :
    Coalgebra.dualLiftToAlgebraOp R₁ θ₁ ⋙ (Algebra.liftFunctor K βK).op ≅
      Coalgebra.liftFunctor U αU ⋙ Coalgebra.dualLiftToAlgebraOp R₂ θ₂ :=
  NatIso.ofComponents
    (fun V ↦ Iso.op (Algebra.isoMk (Iso.unop (eR.app V.V)) (by
      have hw := congrArg (· ≫ K.map (R₁.map V.str).unop)
        (congrArg Quiver.Hom.unop (NatTrans.congr_app w V.V))
      simp only [NatTrans.comp_app, Coalgebra.compLiftNatTrans_app, Functor.whiskerRight_app,
        Functor.whiskerLeft_app, Algebra.opLiftNatTrans_app, Functor.op_map, unop_comp,
        Quiver.Hom.unop_op, Category.assoc] at hw
      dsimp
      simp only [K.map_comp, Category.assoc]
      rw [show S₂.map (eR.app V.V).unop.hom ≫ βK.app (R₁.obj V.V).unop ≫
        K.map (θ₁.app V.V).unop ≫ K.map (R₁.map V.str).unop = _ from hw]
      simp only [Category.assoc, R₂.map_comp, unop_comp]
      have hnat := congrArg Quiver.Hom.unop (eR.hom.naturality V.str)
      simp only [Functor.comp_map, Functor.op_map, unop_comp, Quiver.Hom.unop_op] at hnat
      rw [hnat]; rfl)))
    (fun g ↦ Quiver.Hom.unop_inj (by
      ext
      dsimp
      exact congrArg Quiver.Hom.unop (eR.hom.naturality g.f)))

@[simp, grind =]
lemma Coalgebra.dualLiftToAlgebraOpSquareIso_hom_app_unop_f {R₁ : D₁ ⥤ C₁ᵒᵖ} {R₂ : D₂ ⥤ C₂ᵒᵖ}
    {K : C₁ ⥤ C₂} {U : D₁ ⥤ D₂}
    (θ₁ : T₁ ⋙ R₁ ⟶ R₁ ⋙ S₁.op) (θ₂ : T₂ ⋙ R₂ ⟶ R₂ ⋙ S₂.op)
    (βK : K ⋙ S₂ ⟶ S₁ ⋙ K) (αU : T₁ ⋙ U ⟶ U ⋙ T₂) (eR : R₁ ⋙ K.op ≅ U ⋙ R₂)
    (w : Coalgebra.compLiftNatTrans θ₁ (Algebra.opLiftNatTrans βK) ≫
        Functor.whiskerRight eR.hom S₂.op =
      Functor.whiskerLeft T₁ eR.hom ≫ Coalgebra.compLiftNatTrans αU θ₂)
    (V : Coalgebra T₁) :
    (((Coalgebra.dualLiftToAlgebraOpSquareIso θ₁ θ₂ βK αU eR w).hom.app V).unop).f =
      (eR.hom.app V.V).unop := rfl

/-- Given two lifted dual equivalences `Algebra.dualEquivCoalgebra e₁ θ₁` and
`Algebra.dualEquivCoalgebra e₂ θ₂`, transport any coalgebra functor
`M : Coalgebra T₁ ⥤ Coalgebra T₂` to its dual algebra functor `Algebra S₁ ⥤ Algebra S₂`. -/
@[expose, implicit_reducible]
def Algebra.dualTransportFunctor (e₁ : C₁ᵒᵖ ≌ D₁) (θ₁ : T₁ ⋙ e₁.inverse ≅ e₁.inverse ⋙ S₁.op)
    (e₂ : C₂ᵒᵖ ≌ D₂) (θ₂ : T₂ ⋙ e₂.inverse ≅ e₂.inverse ⋙ S₂.op)
    (M : Coalgebra T₁ ⥤ Coalgebra T₂) : Algebra S₁ ⥤ Algebra S₂ :=
  ((Algebra.dualEquivCoalgebra e₁ θ₁).functor ⋙ M ⋙
    (Algebra.dualEquivCoalgebra e₂ θ₂).inverse).unop

/-- Unfolding equation for `Algebra.dualTransportFunctor`. -/
theorem Algebra.dualTransportFunctor_def
    (e₁ : C₁ᵒᵖ ≌ D₁) (θ₁ : T₁ ⋙ e₁.inverse ≅ e₁.inverse ⋙ S₁.op)
    (e₂ : C₂ᵒᵖ ≌ D₂) (θ₂ : T₂ ⋙ e₂.inverse ≅ e₂.inverse ⋙ S₂.op)
    (M : Coalgebra T₁ ⥤ Coalgebra T₂) :
    Algebra.dualTransportFunctor e₁ θ₁ e₂ θ₂ M =
      ((Algebra.dualEquivCoalgebra e₁ θ₁).functor ⋙ M ⋙
        (Algebra.dualEquivCoalgebra e₂ θ₂).inverse).unop := rfl

/-- Natural isomorphism `(Algebra.dualEquivCoalgebra e₁ θ₁).inverse ⋙ N.op ≅
M ⋙ (Algebra.dualEquivCoalgebra e₂ θ₂).inverse` for
`N = Algebra.dualTransportFunctor e₁ θ₁ e₂ θ₂ M`. -/
def Algebra.dualTransportFunctorInverseCompIso
    (e₁ : C₁ᵒᵖ ≌ D₁) (θ₁ : T₁ ⋙ e₁.inverse ≅ e₁.inverse ⋙ S₁.op)
    (e₂ : C₂ᵒᵖ ≌ D₂) (θ₂ : T₂ ⋙ e₂.inverse ≅ e₂.inverse ⋙ S₂.op)
    (M : Coalgebra T₁ ⥤ Coalgebra T₂) :
    (Algebra.dualEquivCoalgebra e₁ θ₁).inverse ⋙
        (Algebra.dualTransportFunctor e₁ θ₁ e₂ θ₂ M).op ≅
      M ⋙ (Algebra.dualEquivCoalgebra e₂ θ₂).inverse :=
  Functor.isoWhiskerLeft (Algebra.dualEquivCoalgebra e₁ θ₁).inverse
      (Functor.unopOpIso _) ≪≫
    (Functor.associator (Algebra.dualEquivCoalgebra e₁ θ₁).inverse
      (Algebra.dualEquivCoalgebra e₁ θ₁).functor
      (M ⋙ (Algebra.dualEquivCoalgebra e₂ θ₂).inverse)).symm ≪≫
    Functor.isoWhiskerRight (Algebra.dualEquivCoalgebra e₁ θ₁).counitIso
      (M ⋙ (Algebra.dualEquivCoalgebra e₂ θ₂).inverse) ≪≫
    Functor.leftUnitor (M ⋙ (Algebra.dualEquivCoalgebra e₂ θ₂).inverse)

/-- Natural isomorphism `(Algebra.dualEquivCoalgebra e₁ θ₁).functor ⋙ M ≅
N.op ⋙ (Algebra.dualEquivCoalgebra e₂ θ₂).functor` for
`N = Algebra.dualTransportFunctor e₁ θ₁ e₂ θ₂ M`. -/
def Algebra.dualTransportFunctorCompFunctorIso
    (e₁ : C₁ᵒᵖ ≌ D₁) (θ₁ : T₁ ⋙ e₁.inverse ≅ e₁.inverse ⋙ S₁.op)
    (e₂ : C₂ᵒᵖ ≌ D₂) (θ₂ : T₂ ⋙ e₂.inverse ≅ e₂.inverse ⋙ S₂.op)
    (M : Coalgebra T₁ ⥤ Coalgebra T₂) :
    (Algebra.dualEquivCoalgebra e₁ θ₁).functor ⋙ M ≅
      (Algebra.dualTransportFunctor e₁ θ₁ e₂ θ₂ M).op ⋙
        (Algebra.dualEquivCoalgebra e₂ θ₂).functor :=
  (Functor.rightUnitor ((Algebra.dualEquivCoalgebra e₁ θ₁).functor ⋙ M)).symm ≪≫
    Functor.isoWhiskerLeft ((Algebra.dualEquivCoalgebra e₁ θ₁).functor ⋙ M)
      (Algebra.dualEquivCoalgebra e₂ θ₂).counitIso.symm ≪≫
    (Functor.associator ((Algebra.dualEquivCoalgebra e₁ θ₁).functor ⋙ M)
      (Algebra.dualEquivCoalgebra e₂ θ₂).inverse
      (Algebra.dualEquivCoalgebra e₂ θ₂).functor).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.associator (Algebra.dualEquivCoalgebra e₁ θ₁).functor M
        (Algebra.dualEquivCoalgebra e₂ θ₂).inverse ≪≫
        (Functor.unopOpIso _).symm)
      (Algebra.dualEquivCoalgebra e₂ θ₂).functor

end DualitySquares

/-! ### 6. Domain-Authentic Non-Vacuity Witness on Powerset (Co)Algebras -/

section PowersetWitness

open PaperLib.CategoryTheory (powersetFunctor)

universe u

private noncomputable abbrev trueMemPowersetAlgebra : Algebra powersetFunctor.{u} where
  a := ULift.{u} Bool
  str := ↾fun (S : Set (ULift.{u} Bool)) ↦
    ULift.up (@decide (ULift.up true ∈ S) (Classical.propDecidable _))

private noncomputable abbrev constFalsePowersetAlgebra : Algebra powersetFunctor.{u} where
  a := ULift.{u} Bool
  str := ↾fun _ ↦ ULift.up false

private noncomputable abbrev emptyPowersetCoalgebra : Coalgebra powersetFunctor.{u} where
  V := ULift.{u} Bool
  str := ↾fun _ ↦ (∅ : Set (ULift.{u} Bool))

private noncomputable abbrev univPowersetCoalgebra : Coalgebra powersetFunctor.{u} where
  V := ULift.{u} Bool
  str := ↾fun _ ↦ (Set.univ : Set (ULift.{u} Bool))

private noncomputable abbrev swapEmptyPowersetCoalgebraHom :
    emptyPowersetCoalgebra.{u} ⟶ emptyPowersetCoalgebra.{u} where
  f := ↾fun x ↦ ULift.up (!x.down)
  h := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun _ ↦ by
    change (dsimp% powersetFunctor.{u}.map (↾fun x : ULift.{u} Bool ↦ ULift.up (!x.down))
      (∅ : Set (ULift.{u} Bool))) = (∅ : Set (ULift.{u} Bool))
    rw [Set.image_empty]

private lemma not_nonempty_trueMem_iso_constFalse :
    ¬ Nonempty (trueMemPowersetAlgebra.{u} ≅ constFalsePowersetAlgebra.{u}) := by
  rintro ⟨e⟩
  have h1 := congrArg (fun k ↦ k.hom'.toFun (∅ : Set (ULift.{u} Bool))) e.hom.h
  have h2 := congrArg (fun k ↦ k.hom'.toFun (Set.univ : Set (ULift.{u} Bool))) e.hom.h
  simp only [trueMemPowersetAlgebra, constFalsePowersetAlgebra] at h1 h2
  change ULift.up false =
    e.hom.f.hom'.toFun
      (ULift.up (@decide (ULift.up true ∈ (∅ : Set (ULift.{u} Bool)))
        (Classical.propDecidable _))) at h1
  change ULift.up false =
    e.hom.f.hom'.toFun
      (ULift.up (@decide (ULift.up true ∈ (Set.univ : Set (ULift.{u} Bool)))
        (Classical.propDecidable _))) at h2
  simp only [Set.mem_empty_iff_false, decide_false, Set.mem_univ, decide_true] at h1 h2
  have heq : e.hom.f.hom'.toFun (ULift.up false) = e.hom.f.hom'.toFun (ULift.up true) :=
    h1.symm.trans h2
  have hinv (x : ULift.{u} Bool) : e.inv.f.hom'.toFun (e.hom.f.hom'.toFun x) = x :=
    congrArg (fun k ↦ k.hom'.toFun x) ((Algebra.forget powersetFunctor.{u}).mapIso e).hom_inv_id
  have hinj : (ULift.up false : ULift.{u} Bool) = ULift.up true :=
    (hinv (ULift.up false)).symm.trans
      ((congrArg e.inv.f.hom'.toFun heq).trans (hinv (ULift.up true)))
  exact Bool.noConfusion (ULift.up.inj hinj)

private lemma not_nonempty_empty_iso_univ :
    ¬ Nonempty (emptyPowersetCoalgebra.{u} ≅ univPowersetCoalgebra.{u}) := by
  rintro ⟨e⟩
  have h := types_congr_hom e.hom.h (ULift.up false)
  change (dsimp% powersetFunctor.{u}.map e.hom.f (∅ : Set (ULift.{u} Bool))) =
    (Set.univ : Set (ULift.{u} Bool)) at h
  rw [Set.image_empty] at h
  have hmem : ULift.up false ∈ (∅ : Set (ULift.{u} Bool)) := by
    rw [h]
    exact Set.mem_univ _
  exact hmem

private lemma swapEmptyPowersetCoalgebraHom_ne_id :
    swapEmptyPowersetCoalgebraHom.{u} ≠ 𝟙 emptyPowersetCoalgebra.{u} := by
  intro h
  have hf : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    types_congr_hom (congrArg Coalgebra.Hom.f h) (ULift.up false)
  exact Bool.noConfusion (ULift.up.inj hf)

private def powersetOpOpIntertwinerIso :
    powersetFunctor.{u} ⋙ (opOpEquivalence (Type u)).inverse ≅
      (opOpEquivalence (Type u)).inverse ⋙ powersetFunctor.{u}.op.op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- Domain-authentic non-vacuity witness (standard Lean axioms) on
`PaperLib.CategoryTheory.powersetFunctor.{u}` with two-element carrier `ULift.{u} Bool`:
1. `Algebra.opEquivCoalgebraOp` maps `op trueMemPowersetAlgebra` and `op constFalsePowersetAlgebra`
   to non-isomorphic `powersetFunctor.op`-coalgebras;
2. `Coalgebra.equivOfEquivalence` along `(opOpEquivalence (Type u)).symm` maps
   `emptyPowersetCoalgebra` and `univPowersetCoalgebra` to non-isomorphic coalgebras over
   `(Type u)ᵒᵖᵒᵖ` while preserving `swapEmptyPowersetCoalgebraHom ≠ 𝟙 _`;
3. `Algebra.dualEquivCoalgebra` along `opOpEquivalence (Type u)` maps `emptyPowersetCoalgebra` and
   `univPowersetCoalgebra` to non-isomorphic opposite `powersetFunctor.op`-algebras. -/
private theorem powersetFunctor_duality_and_lift_nonvacuous :
    (¬ Nonempty (((Algebra.opEquivCoalgebraOp powersetFunctor.{u}).functor.obj
        (op trueMemPowersetAlgebra.{u})) ≅
      ((Algebra.opEquivCoalgebraOp powersetFunctor.{u}).functor.obj
        (op constFalsePowersetAlgebra.{u})))) ∧
    (¬ Nonempty (((Coalgebra.equivOfEquivalence (opOpEquivalence (Type u)).symm
        powersetOpOpIntertwinerIso.{u}).functor.obj emptyPowersetCoalgebra.{u}) ≅
      ((Coalgebra.equivOfEquivalence (opOpEquivalence (Type u)).symm
        powersetOpOpIntertwinerIso.{u}).functor.obj univPowersetCoalgebra.{u}))) ∧
    ((Coalgebra.equivOfEquivalence (opOpEquivalence (Type u)).symm
        powersetOpOpIntertwinerIso.{u}).functor.map swapEmptyPowersetCoalgebraHom.{u} ≠
      𝟙 ((Coalgebra.equivOfEquivalence (opOpEquivalence (Type u)).symm
        powersetOpOpIntertwinerIso.{u}).functor.obj emptyPowersetCoalgebra.{u})) ∧
    (¬ Nonempty (((Algebra.dualEquivCoalgebra (opOpEquivalence (Type u))
        powersetOpOpIntertwinerIso.{u}).inverse.obj emptyPowersetCoalgebra.{u}) ≅
      ((Algebra.dualEquivCoalgebra (opOpEquivalence (Type u))
        powersetOpOpIntertwinerIso.{u}).inverse.obj univPowersetCoalgebra.{u}))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨e⟩
    exact not_nonempty_trueMem_iso_constFalse.{u}
      ⟨((Algebra.opEquivCoalgebraOp powersetFunctor.{u}).functor.preimageIso e).unop.symm⟩
  · intro ⟨e⟩
    exact not_nonempty_empty_iso_univ.{u}
      ⟨(Coalgebra.equivOfEquivalence (opOpEquivalence (Type u)).symm
        powersetOpOpIntertwinerIso.{u}).functor.preimageIso e⟩
  · intro h
    apply swapEmptyPowersetCoalgebraHom_ne_id.{u}
    let Fcov := (Coalgebra.equivOfEquivalence (opOpEquivalence (Type u)).symm
      powersetOpOpIntertwinerIso.{u}).functor
    exact Fcov.map_injective (h.trans (Fcov.map_id _).symm)
  · intro ⟨e⟩
    exact not_nonempty_empty_iso_univ.{u}
      ⟨(Algebra.dualEquivCoalgebra (opOpEquivalence (Type u))
        powersetOpOpIntertwinerIso.{u}).inverse.preimageIso e⟩

end PowersetWitness

end PaperLib.CategoryTheory.Endofunctor
