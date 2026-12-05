/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Presentable.StrongGenerator

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The Category of Heterogeneous Binary Relations

We develop `PaperLib.CategoryTheory.BinaryRel.{u}` of pairs `(fst, snd)` in `Type u` equipped with
`rel : SetRel fst snd` (distinct from homogeneous `CategoryTheory.BinRelCat` and morphism-relation
`CategoryTheory.RelCat`), establishing adjunctions with `Type u`, algebraic constructions,
completeness, cocompleteness, local finite presentability under standard Lean axioms, and separation
witnesses.

## Main definitions

- `PaperLib.CategoryTheory.BinaryRel`, `PaperLib.CategoryTheory.BinaryRel.Hom`,
  `PaperLib.CategoryTheory.BinaryRel.instCategory`, `PaperLib.CategoryTheory.BinaryRel.isoMk`:
  category of heterogeneous binary relations and relation-preserving pairs of maps.
- `PaperLib.CategoryTheory.BinaryRel.pi₁`, `PaperLib.CategoryTheory.BinaryRel.pi₂`,
  `PaperLib.CategoryTheory.BinaryRel.left₁`, `PaperLib.CategoryTheory.BinaryRel.right₁`,
  `PaperLib.CategoryTheory.BinaryRel.left₂`, `PaperLib.CategoryTheory.BinaryRel.right₂`,
  `PaperLib.CategoryTheory.BinaryRel.left₁AdjPi₁`,
  `PaperLib.CategoryTheory.BinaryRel.pi₁AdjRight₁`,
  `PaperLib.CategoryTheory.BinaryRel.left₂AdjPi₂`,
  `PaperLib.CategoryTheory.BinaryRel.pi₂AdjRight₂`: carrier projections and their discrete and
  codiscrete adjoints.
- `PaperLib.CategoryTheory.BinaryRel.eqRel`, `PaperLib.CategoryTheory.BinaryRel.eqFunctor`,
  `PaperLib.CategoryTheory.BinaryRel.relFunctor`, `PaperLib.CategoryTheory.BinaryRel.eqAdjunction`,
  `PaperLib.CategoryTheory.BinaryRel.graphRel`, `PaperLib.CategoryTheory.BinaryRel.graphFunctor`:
  equality and graph embeddings from `Type u` and `Arrow (Type u)`.
- `PaperLib.CategoryTheory.BinaryRel.initial`, `PaperLib.CategoryTheory.BinaryRel.terminal`,
  `PaperLib.CategoryTheory.BinaryRel.sum`, `PaperLib.CategoryTheory.BinaryRel.prod`,
  `PaperLib.CategoryTheory.BinaryRel.exp`, `PaperLib.CategoryTheory.BinaryRel.prodExpHomEquiv`:
  extremal objects, coproducts, products, and cartesian closed exponential structure.
- `PaperLib.CategoryTheory.BinaryRel.colimitCocone`, `PaperLib.CategoryTheory.BinaryRel.limitCone`,
  `PaperLib.CategoryTheory.BinaryRel.ptL`, `PaperLib.CategoryTheory.BinaryRel.ptR`,
  `PaperLib.CategoryTheory.BinaryRel.edge`, `PaperLib.CategoryTheory.BinaryRel.generatorProp`:
  explicit colimits, explicit limits, and the three-object strong generator `{ptL, ptR, edge}`.

## Main results

- `PaperLib.CategoryTheory.BinaryRel.isIso_iff_bijective`,
  `PaperLib.CategoryTheory.BinaryRel.mono_iff_injective`,
  `PaperLib.CategoryTheory.BinaryRel.epi_iff_surjective`: characterizations of isomorphisms,
  monomorphisms, and epimorphisms.
- `PaperLib.CategoryTheory.BinaryRel.instFullEqFunctor`,
  `PaperLib.CategoryTheory.BinaryRel.instFaithfulEqFunctor`,
  `PaperLib.CategoryTheory.BinaryRel.instFullGraphFunctor`,
  `PaperLib.CategoryTheory.BinaryRel.instFaithfulGraphFunctor`: full faithfulness of the equality
  and graph embeddings.
- `PaperLib.CategoryTheory.BinaryRel.instHasColimitsOfSize`,
  `PaperLib.CategoryTheory.BinaryRel.instHasLimitsOfSize`,
  `PaperLib.CategoryTheory.BinaryRel.rel_of_isColimit`,
  `PaperLib.CategoryTheory.BinaryRel.rel_of_isLimit`: completeness, cocompleteness, and explicit
  relation characterizations for colimits and limits.
- `PaperLib.CategoryTheory.BinaryRel.isFinitelyPresentable_iff`,
  `PaperLib.CategoryTheory.BinaryRel.isStrongGenerator_generatorProp`,
  `PaperLib.CategoryTheory.BinaryRel.instIsLocallyFinitelyPresentable`: finite presentability of
  objects with finite carriers and local finite presentability of `BinaryRel.{u}`.
- `PaperLib.CategoryTheory.BinaryRel.instNontrivial`,
  `PaperLib.CategoryTheory.BinaryRel.not_isFinitelyPresentable_eqRel_nat`,
  `PaperLib.CategoryTheory.BinaryRel.exists_isFinitelyPresentable_and_not`: nontriviality and
  separation witnesses.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series 189, Cambridge University Press, 1994, ISBN 0-521-42261-2,
  DOI `10.1017/cbo9780511600579`, MR1294136.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer-Verlag, New York, 1971, DOI `10.1007/978-1-4612-9839-7`.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications 50, Cambridge University Press, 1994, ISBN 0-521-44178-1,
  DOI `10.1017/cbo9780511525858`.
-/

public section

universe w' w u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Limits ConcreteCategory

/-- An object of `BinaryRel.{u}`: types `(fst, snd)` with a binary relation `rel`. -/
@[ext] structure BinaryRel : Type (u + 1) where
  /-- Left carrier type. -/ fst : Type u
  /-- Right carrier type. -/ snd : Type u
  /-- Relation between `fst` and `snd`. -/ rel : SetRel fst snd

namespace BinaryRel

section Category

/-- Construct a `BinaryRel` object from two types and a `SetRel`. -/
@[expose] def of (A B : Type u) (R : SetRel A B) : BinaryRel.{u} := ⟨A, B, R⟩

theorem of_def (A B : Type u) (R : SetRel A B) : of A B R = ⟨A, B, R⟩ := rfl

@[simp] theorem of_fst (A B : Type u) (R : SetRel A B) : (of A B R).fst = A := rfl

@[simp] theorem of_snd (A B : Type u) (R : SetRel A B) : (of A B R).snd = B := rfl

@[simp] theorem of_rel (A B : Type u) (R : SetRel A B) : (of A B R).rel = R := rfl

/-- A morphism `R ⟶ S` in `BinaryRel` is a pair `(fst, snd)` preserving `rel`. -/
@[ext] structure Hom (R S : BinaryRel.{u}) : Type u where
  /-- Map on left carriers. -/ fst : R.fst → S.fst
  /-- Map on right carriers. -/ snd : R.snd → S.snd
  /-- Preservation of `rel`. -/ map_rel : ∀ {a b}, (a, b) ∈ R.rel → (fst a, snd b) ∈ S.rel

/-- Category instance on `BinaryRel.{u}`. -/
instance instCategory : Category.{u, u + 1} BinaryRel.{u} where
  Hom := Hom; id _ := ⟨id, id, fun h ↦ h⟩
  comp f g := ⟨g.fst ∘ f.fst, g.snd ∘ f.snd, fun h ↦ g.map_rel (f.map_rel h)⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

/-- Two morphisms in `BinaryRel` are equal iff their `fst` and `snd` components agree. -/
@[ext] theorem hom_ext {R S : BinaryRel.{u}} {f g : R ⟶ S}
    (h₁ : f.fst = g.fst) (h₂ : f.snd = g.snd) : f = g := Hom.ext h₁ h₂

@[simp] theorem id_fst (R : BinaryRel.{u}) : (𝟙 R : R ⟶ R).fst = id := rfl

@[simp] theorem id_snd (R : BinaryRel.{u}) : (𝟙 R : R ⟶ R).snd = id := rfl

@[simp] theorem comp_fst {R S T : BinaryRel.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).fst = g.fst ∘ f.fst := rfl

@[simp] theorem comp_snd {R S T : BinaryRel.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).snd = g.snd ∘ f.snd := rfl

/-- Default inhabitant of `BinaryRel.{u}` given by `PUnit` with universal relation. -/
instance instInhabited : Inhabited BinaryRel.{u} := ⟨of PUnit.{u + 1} PUnit.{u + 1} Set.univ⟩

/-- Construct an isomorphism `R ≅ S` from carrier equivalences respecting `rel`. -/
@[expose] def isoMk {R S : BinaryRel.{u}} (e₁ : R.fst ≃ S.fst) (e₂ : R.snd ≃ S.snd)
    (hrel : ∀ a b, (a, b) ∈ R.rel ↔ (e₁ a, e₂ b) ∈ S.rel) : R ≅ S where
  hom := ⟨e₁, e₂, fun hab ↦ (hrel _ _).mp hab⟩
  inv := ⟨e₁.symm, e₂.symm, fun hab ↦ (hrel _ _).mpr (by simpa using hab)⟩
  hom_inv_id := hom_ext (funext e₁.symm_apply_apply) (funext e₂.symm_apply_apply)
  inv_hom_id := hom_ext (funext e₁.apply_symm_apply) (funext e₂.apply_symm_apply)
section
variable {R S : BinaryRel.{u}} (e₁ : R.fst ≃ S.fst) (e₂ : R.snd ≃ S.snd)
  (hrel : ∀ a b, (a, b) ∈ R.rel ↔ (e₁ a, e₂ b) ∈ S.rel)
@[simp] theorem isoMk_hom_fst : (isoMk e₁ e₂ hrel).hom.fst = e₁ := rfl

@[simp] theorem isoMk_hom_snd : (isoMk e₁ e₂ hrel).hom.snd = e₂ := rfl

@[simp] theorem isoMk_inv_fst : (isoMk e₁ e₂ hrel).inv.fst = e₁.symm := rfl

@[simp] theorem isoMk_inv_snd : (isoMk e₁ e₂ hrel).inv.snd = e₂.symm := rfl
end
/-- Left-carrier equivalence induced by an isomorphism `R ≅ S`. -/
@[expose] def equivFstOfIso {R S : BinaryRel.{u}} (e : R ≅ S) : R.fst ≃ S.fst :=
  ⟨e.hom.fst, e.inv.fst, fun a ↦ congrFun (congrArg Hom.fst e.hom_inv_id) a,
    fun b ↦ congrFun (congrArg Hom.fst e.inv_hom_id) b⟩

@[simp] theorem equivFstOfIso_apply {R S : BinaryRel.{u}} (e : R ≅ S) (a : R.fst) :
    equivFstOfIso e a = e.hom.fst a := rfl

@[simp] theorem equivFstOfIso_symm_apply {R S : BinaryRel.{u}} (e : R ≅ S) (b : S.fst) :
    (equivFstOfIso e).symm b = e.inv.fst b := rfl

/-- Right-carrier equivalence induced by an isomorphism `R ≅ S`. -/
@[expose] def equivSndOfIso {R S : BinaryRel.{u}} (e : R ≅ S) : R.snd ≃ S.snd :=
  ⟨e.hom.snd, e.inv.snd, fun a ↦ congrFun (congrArg Hom.snd e.hom_inv_id) a,
    fun b ↦ congrFun (congrArg Hom.snd e.inv_hom_id) b⟩

@[simp] theorem equivSndOfIso_apply {R S : BinaryRel.{u}} (e : R ≅ S) (a : R.snd) :
    equivSndOfIso e a = e.hom.snd a := rfl

@[simp] theorem equivSndOfIso_symm_apply {R S : BinaryRel.{u}} (e : R ≅ S) (b : S.snd) :
    (equivSndOfIso e).symm b = e.inv.snd b := rfl

/-- A morphism is an isomorphism iff both components are bijective and it respects `rel`. -/
theorem isIso_iff_bijective {R S : BinaryRel.{u}} (f : R ⟶ S) :
    IsIso f ↔ Function.Bijective f.fst ∧ Function.Bijective f.snd ∧
      ∀ a b, (a, b) ∈ R.rel ↔ (f.fst a, f.snd b) ∈ S.rel := by
  refine ⟨fun _ ↦ ?_, fun ⟨h₁, h₂, hrel⟩ ↦ ?_⟩
  · let e := asIso f
    refine ⟨(equivFstOfIso e).bijective, (equivSndOfIso e).bijective,
      fun a b ↦ ⟨f.map_rel, fun hfab ↦ ?_⟩⟩
    have hinv := e.inv.map_rel hfab
    have h₁ : e.inv.fst (f.fst a) = a := (equivFstOfIso e).left_inv a
    have h₂ : e.inv.snd (f.snd b) = b := (equivSndOfIso e).left_inv b
    rwa [h₁, h₂] at hinv
  · have he : (isoMk (Equiv.ofBijective f.fst h₁) (Equiv.ofBijective f.snd h₂) hrel).hom =
        f := hom_ext rfl rfl
    rw [← he]; infer_instance

end Category

section ProjectionsAndFunctors

/-- First projection functor `BinaryRel.{u} ⥤ Type u`. -/
@[expose] def pi₁ : BinaryRel.{u} ⥤ Type u := { obj := BinaryRel.fst, map := fun f ↦ ↾f.fst }

/-- Second projection functor `BinaryRel.{u} ⥤ Type u`. -/
@[expose] def pi₂ : BinaryRel.{u} ⥤ Type u := { obj := BinaryRel.snd, map := fun f ↦ ↾f.snd }

theorem pi₁_def : pi₁.{u} = { obj := BinaryRel.fst, map := fun f ↦ ↾f.fst } := rfl

theorem pi₂_def : pi₂.{u} = { obj := BinaryRel.snd, map := fun f ↦ ↾f.snd } := rfl

@[simp] theorem pi₁_obj (R : BinaryRel.{u}) : pi₁.obj R = R.fst := rfl

@[simp] theorem pi₁_map {R S : BinaryRel.{u}} (f : R ⟶ S) : pi₁.map f = ↾f.fst := rfl

@[simp] theorem pi₂_obj (R : BinaryRel.{u}) : pi₂.obj R = R.snd := rfl

@[simp] theorem pi₂_map {R S : BinaryRel.{u}} (f : R ⟶ S) : pi₂.map f = ↾f.snd := rfl

/-- Discrete left embedding on `fst` (left adjoint to `pi₁`). -/
@[expose] def left₁ : Type u ⥤ BinaryRel.{u} :=
  { obj := fun A ↦ of A PEmpty.{u + 1} ∅
    map := fun f ↦ ⟨f, fun x ↦ PEmpty.elim x, fun {_ _} h ↦ False.elim h⟩
    map_id := fun _ ↦ hom_ext rfl (funext fun x ↦ PEmpty.elim x)
    map_comp := fun _ _ ↦ hom_ext rfl (funext fun x ↦ PEmpty.elim x) }

/-- Codiscrete right embedding on `fst` (right adjoint to `pi₁`). -/
@[expose] def right₁ : Type u ⥤ BinaryRel.{u} :=
  { obj := fun A ↦ of A PUnit.{u + 1} Set.univ, map := fun f ↦ ⟨f, id, fun _ ↦ trivial⟩ }

/-- Discrete left embedding on `snd` (left adjoint to `pi₂`). -/
@[expose] def left₂ : Type u ⥤ BinaryRel.{u} :=
  { obj := fun B ↦ of PEmpty.{u + 1} B ∅
    map := fun f ↦ ⟨fun x ↦ PEmpty.elim x, f, fun {_ _} h ↦ False.elim h⟩
    map_id := fun _ ↦ hom_ext (funext fun x ↦ PEmpty.elim x) rfl
    map_comp := fun _ _ ↦ hom_ext (funext fun x ↦ PEmpty.elim x) rfl }

/-- Codiscrete right embedding on `snd` (right adjoint to `pi₂`). -/
@[expose] def right₂ : Type u ⥤ BinaryRel.{u} :=
  { obj := fun B ↦ of PUnit.{u + 1} B Set.univ, map := fun f ↦ ⟨id, f, fun _ ↦ trivial⟩ }

/-- Adjunction `left₁.{u} ⊣ pi₁.{u}`. -/
@[expose]
def left₁AdjPi₁ : left₁.{u} ⊣ pi₁.{u} := Adjunction.mkOfHomEquiv
  { homEquiv _ _ := ⟨fun f ↦ ↾f.fst, fun g ↦ ⟨fun x ↦ g x, fun x ↦ PEmpty.elim x,
      fun {_ _} h ↦ False.elim h⟩, fun _ ↦ hom_ext rfl (funext fun x ↦ PEmpty.elim x), fun _ ↦ rfl⟩
    homEquiv_naturality_left_symm _ _ := hom_ext rfl (funext fun x ↦ PEmpty.elim x)
    homEquiv_naturality_right _ _ := rfl }

/-- Adjunction `pi₁.{u} ⊣ right₁.{u}`. -/
@[expose]
def pi₁AdjRight₁ : pi₁.{u} ⊣ right₁.{u} := Adjunction.mkOfHomEquiv
  { homEquiv _ _ := ⟨fun f ↦ ⟨fun x ↦ f x, fun _ ↦ PUnit.unit, fun _ ↦ trivial⟩, fun g ↦ ↾g.fst,
      fun _ ↦ rfl, fun _ ↦ hom_ext rfl (funext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _)⟩
    homEquiv_naturality_left_symm _ _ := rfl
    homEquiv_naturality_right _ _ :=
      hom_ext rfl (funext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _) }

/-- Adjunction `left₂.{u} ⊣ pi₂.{u}`. -/
@[expose]
def left₂AdjPi₂ : left₂.{u} ⊣ pi₂.{u} := Adjunction.mkOfHomEquiv
  { homEquiv _ _ := ⟨fun f ↦ ↾f.snd, fun g ↦ ⟨fun x ↦ PEmpty.elim x, fun x ↦ g x,
      fun {_ _} h ↦ False.elim h⟩, fun _ ↦ hom_ext (funext fun x ↦ PEmpty.elim x) rfl, fun _ ↦ rfl⟩
    homEquiv_naturality_left_symm _ _ := hom_ext (funext fun x ↦ PEmpty.elim x) rfl
    homEquiv_naturality_right _ _ := rfl }

/-- Adjunction `pi₂.{u} ⊣ right₂.{u}`. -/
@[expose]
def pi₂AdjRight₂ : pi₂.{u} ⊣ right₂.{u} := Adjunction.mkOfHomEquiv
  { homEquiv _ _ := ⟨fun f ↦ ⟨fun _ ↦ PUnit.unit, fun x ↦ f x, fun _ ↦ trivial⟩, fun g ↦ ↾g.snd,
      fun _ ↦ rfl, fun _ ↦ hom_ext (funext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _) rfl⟩
    homEquiv_naturality_left_symm _ _ := rfl
    homEquiv_naturality_right _ _ :=
      hom_ext (funext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _) rfl }

/-- Equality relation on `A` as an object of `BinaryRel.{u}`. -/
@[expose] def eqRel (A : Type u) : BinaryRel.{u} := of A A SetRel.id

theorem eqRel_def (A : Type u) : eqRel A = of A A SetRel.id := rfl

@[simp] theorem eqRel_fst (A : Type u) : (eqRel A).fst = A := rfl

@[simp] theorem eqRel_snd (A : Type u) : (eqRel A).snd = A := rfl

@[simp] theorem eqRel_rel (A : Type u) : (eqRel A).rel = SetRel.id := rfl

@[grind =] theorem mem_eqRel_iff {A : Type u} (a b : A) :
    (a, b) ∈ (eqRel A).rel ↔ a = b := Iff.rfl

/-- Functor `Type u ⥤ BinaryRel.{u}` sending `A` to `eqRel A`. -/
@[expose] def eqFunctor : Type u ⥤ BinaryRel.{u} :=
  { obj := eqRel, map := fun f ↦ ⟨f, f, fun {a b} (hab : a = b) ↦ congrArg f hab⟩ }

theorem eqFunctor_def : eqFunctor.{u} =
    { obj := eqRel, map := fun f ↦ ⟨f, f, fun {a b} (hab : a = b) ↦ congrArg f hab⟩ } := rfl

@[simp] theorem eqFunctor_obj (A : Type u) : eqFunctor.obj A = eqRel A := rfl

@[simp] theorem eqFunctor_map_fst {A B : Type u} (f : A ⟶ B) : (eqFunctor.map f).fst = f := rfl

@[simp] theorem eqFunctor_map_snd {A B : Type u} (f : A ⟶ B) : (eqFunctor.map f).snd = f := rfl

@[simp] theorem eqFunctor_comp_pi₁ : eqFunctor.{u} ⋙ pi₁ = 𝟭 (Type u) := rfl

@[simp] theorem eqFunctor_comp_pi₂ : eqFunctor.{u} ⋙ pi₂ = 𝟭 (Type u) := rfl

/-- `eqFunctor` is full. -/
instance instFullEqFunctor : eqFunctor.{u}.Full where
  map_surjective φ := ⟨↾φ.fst, hom_ext rfl (funext fun a ↦ φ.map_rel (a := a) (b := a) rfl)⟩

/-- `eqFunctor` is faithful. -/
instance instFaithfulEqFunctor : eqFunctor.{u}.Faithful where
  map_injective h := ConcreteCategory.hom_ext _ _ fun a ↦ congrFun (congrArg Hom.fst h) a

/-- Functor `BinaryRel.{u} ⥤ Type u` sending `R` to the subtype `↥R.rel`. -/
@[expose] def relFunctor : BinaryRel.{u} ⥤ Type u :=
  { obj := fun R ↦ R.rel, map := fun f ↦ ↾fun p ↦ ⟨(f.fst p.1.1, f.snd p.1.2), f.map_rel p.2⟩ }

@[simp] theorem relFunctor_obj (R : BinaryRel.{u}) : relFunctor.obj R = R.rel := rfl

/-- Adjunction `eqFunctor.{u} ⊣ relFunctor.{u}`. -/
@[expose]
def eqAdjunction : eqFunctor.{u} ⊣ relFunctor.{u} := Adjunction.mkOfHomEquiv
  { homEquiv _ _ := ⟨fun f ↦ ↾fun a ↦ ⟨(f.fst a, f.snd a), f.map_rel rfl⟩,
      fun g ↦ ⟨fun a ↦ (g a).1.1, fun a ↦ (g a).1.2,
        fun {a b} (hab : a = b) ↦ by subst hab; exact (g a).2⟩,
      fun _ ↦ hom_ext rfl rfl, fun _ ↦ rfl⟩
    homEquiv_naturality_left_symm _ _ := hom_ext rfl rfl
    homEquiv_naturality_right _ _ := rfl }

/-- Graph of `f : A → B` as an object of `BinaryRel.{u}`. -/
@[expose] def graphRel {A B : Type u} (f : A → B) : BinaryRel.{u} := of A B (Function.graph f)
section
variable {A B : Type u} (f : A → B)
theorem graphRel_def : graphRel f = of A B (Function.graph f) := rfl

@[simp] theorem graphRel_fst : (graphRel f).fst = A := rfl

@[simp] theorem graphRel_snd : (graphRel f).snd = B := rfl

@[simp] theorem graphRel_rel : (graphRel f).rel = Function.graph f := rfl

@[grind =] theorem mem_graphRel_iff (a : A) (b : B) :
    (a, b) ∈ (graphRel f).rel ↔ f a = b := Iff.rfl
end
@[simp] theorem graphRel_id_eq_eqRel (A : Type u) : graphRel (id : A → A) = eqRel A := rfl

/-- Construct `graphRel f ⟶ graphRel g` from a commuting square `g ∘ h = h' ∘ f`. -/
@[expose] def graphRelHom {A B C D : Type u} {f : A → B} {g : C → D} (h : A → C) (h' : B → D)
    (sq : g ∘ h = h' ∘ f) : graphRel f ⟶ graphRel g :=
  ⟨h, h', fun {a b} (hab : f a = b) ↦ (congrFun sq a).trans (congrArg h' hab)⟩
section
variable {A B C D : Type u} {f : A → B} {g : C → D} (h : A → C) (h' : B → D) (sq : g ∘ h = h' ∘ f)
theorem graphRelHom_def : graphRelHom h h' sq =
    ⟨h, h', fun {a b} (hab : f a = b) ↦ (congrFun sq a).trans (congrArg h' hab)⟩ := rfl

@[simp] theorem graphRelHom_fst : (graphRelHom h h' sq).fst = h := rfl

@[simp] theorem graphRelHom_snd : (graphRelHom h h' sq).snd = h' := rfl
end
/-- Graph functor `Arrow (Type u) ⥤ BinaryRel.{u}`. -/
@[expose] def graphFunctor : Arrow (Type u) ⥤ BinaryRel.{u} :=
  { obj := fun f ↦ graphRel f.hom
    map := fun sq ↦ graphRelHom sq.left sq.right (funext fun a ↦ congr_hom sq.w a) }

theorem graphFunctor_def : graphFunctor.{u} =
    { obj := fun f ↦ graphRel f.hom
      map := fun sq ↦ graphRelHom sq.left sq.right (funext fun a ↦ congr_hom sq.w a) } := rfl

@[simp] theorem graphFunctor_obj (f : Arrow (Type u)) : graphFunctor.obj f = graphRel f.hom := rfl

@[simp] theorem graphFunctor_map_fst {f g : Arrow (Type u)} (sq : f ⟶ g) :
    (graphFunctor.map sq).fst = sq.left := rfl

@[simp] theorem graphFunctor_map_snd {f g : Arrow (Type u)} (sq : f ⟶ g) :
    (graphFunctor.map sq).snd = sq.right := rfl

/-- `graphFunctor` is full. -/
instance instFullGraphFunctor : graphFunctor.{u}.Full where
  map_surjective {f g} φ := ⟨Arrow.homMk (↾φ.fst) (↾φ.snd) (ConcreteCategory.hom_ext _ _ fun a ↦
    (mem_graphRel_iff g.hom _ _).mp (φ.map_rel ((mem_graphRel_iff f.hom a (f.hom a)).mpr rfl))),
    hom_ext rfl rfl⟩

/-- `graphFunctor` is faithful. -/
instance instFaithfulGraphFunctor : graphFunctor.{u}.Faithful where
  map_injective h := Arrow.hom_ext _ _
    (ConcreteCategory.hom_ext _ _ fun a ↦ congrFun (congrArg Hom.fst h) a)
    (ConcreteCategory.hom_ext _ _ fun b ↦ congrFun (congrArg Hom.snd h) b)

end ProjectionsAndFunctors

section AlgebraicOperations

/-- Initial object of `BinaryRel.{u}`. -/
@[expose] def initial : BinaryRel.{u} := of PEmpty.{u + 1} PEmpty.{u + 1} ∅

theorem initial_def : initial.{u} = of PEmpty.{u + 1} PEmpty.{u + 1} ∅ := rfl

@[simp] theorem initial_fst : (initial.{u}).fst = PEmpty.{u + 1} := rfl

@[simp] theorem initial_snd : (initial.{u}).snd = PEmpty.{u + 1} := rfl

@[simp] theorem initial_rel : (initial.{u}).rel = ∅ := rfl

@[grind =] theorem mem_initial_rel_iff (p : (initial.{u}).fst × (initial.{u}).snd) :
    p ∈ (initial.{u}).rel ↔ False := Iff.rfl

/-- `initial.{u}` is an initial object in `BinaryRel.{u}`. -/
@[expose]
def isInitialInitial : IsInitial initial.{u} := IsInitial.ofUniqueHom
  (fun _ ↦ ⟨fun x ↦ PEmpty.elim x, fun x ↦ PEmpty.elim x, fun {_ _} h ↦ False.elim h⟩)
  fun _ _ ↦ hom_ext (funext fun x ↦ PEmpty.elim x) (funext fun x ↦ PEmpty.elim x)

/-- Terminal object of `BinaryRel.{u}`. -/
@[expose] def terminal : BinaryRel.{u} := of PUnit.{u + 1} PUnit.{u + 1} Set.univ

theorem terminal_def : terminal.{u} = of PUnit.{u + 1} PUnit.{u + 1} Set.univ := rfl

@[simp] theorem terminal_fst : (terminal.{u}).fst = PUnit.{u + 1} := rfl

@[simp] theorem terminal_snd : (terminal.{u}).snd = PUnit.{u + 1} := rfl

@[simp] theorem terminal_rel : (terminal.{u}).rel = Set.univ := rfl

@[grind =] theorem mem_terminal_rel_iff (p : (terminal.{u}).fst × (terminal.{u}).snd) :
    p ∈ (terminal.{u}).rel ↔ True := Iff.rfl

/-- `terminal.{u}` is a terminal object in `BinaryRel.{u}`. -/
@[expose]
def isTerminalTerminal : IsTerminal terminal.{u} := IsTerminal.ofUniqueHom
  (fun _ ↦ ⟨fun _ ↦ PUnit.unit, fun _ ↦ PUnit.unit, fun _ ↦ trivial⟩)
  fun _ _ ↦ hom_ext (funext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _)
    (funext fun _ ↦ Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- Disjoint sum (coproduct) of two binary relations `R` and `S`. -/
@[expose] def sum (R S : BinaryRel.{u}) : BinaryRel.{u} :=
  of (R.fst ⊕ S.fst) (R.snd ⊕ S.snd) <| Set.ofPred fun p ↦ match p with
    | (Sum.inl a, Sum.inl b) => (a, b) ∈ R.rel
    | (Sum.inr a, Sum.inr b) => (a, b) ∈ S.rel
    | _ => False

theorem sum_def (R S : BinaryRel.{u}) : sum R S = of (R.fst ⊕ S.fst) (R.snd ⊕ S.snd)
    (Set.ofPred fun p ↦ match p with
      | (Sum.inl a, Sum.inl b) => (a, b) ∈ R.rel
      | (Sum.inr a, Sum.inr b) => (a, b) ∈ S.rel | _ => False) := rfl
section
variable {R S : BinaryRel.{u}}
@[simp] theorem sum_fst (R S : BinaryRel.{u}) : (sum R S).fst = (R.fst ⊕ S.fst) := rfl

@[simp] theorem sum_snd (R S : BinaryRel.{u}) : (sum R S).snd = (R.snd ⊕ S.snd) := rfl

@[simp, grind =] theorem mem_sum_rel_inl_inl_iff (a : R.fst) (b : R.snd) :
    (Sum.inl a, Sum.inl b) ∈ (sum R S).rel ↔ (a, b) ∈ R.rel := Iff.rfl

@[simp, grind =] theorem mem_sum_rel_inr_inr_iff (a : S.fst) (b : S.snd) :
    (Sum.inr a, Sum.inr b) ∈ (sum R S).rel ↔ (a, b) ∈ S.rel := Iff.rfl

@[simp, grind =] theorem mem_sum_rel_inl_inr_iff (a : R.fst) (b : S.snd) :
    (Sum.inl a, Sum.inr b) ∈ (sum R S).rel ↔ False := Iff.rfl

@[simp, grind =] theorem mem_sum_rel_inr_inl_iff (a : S.fst) (b : R.snd) :
    (Sum.inr a, Sum.inl b) ∈ (sum R S).rel ↔ False := Iff.rfl
end
theorem mem_sum_rel_iff {R S : BinaryRel.{u}} (p : (R.fst ⊕ S.fst) × (R.snd ⊕ S.snd)) :
    p ∈ (sum R S).rel ↔ (∃ a b, (a, b) ∈ R.rel ∧ p = (Sum.inl a, Sum.inl b)) ∨
      (∃ a b, (a, b) ∈ S.rel ∧ p = (Sum.inr a, Sum.inr b)) := by
  rcases p with ⟨a | a, b | b⟩
  · exact ⟨fun h ↦ Or.inl ⟨a, b, h, rfl⟩,
      fun h ↦ by rcases h with ⟨_, _, h', he⟩ | ⟨_, _, _, he⟩ <;> cases he; exact h'⟩
  · exact ⟨False.elim, fun h ↦ by rcases h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> cases he⟩
  · exact ⟨False.elim, fun h ↦ by rcases h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> cases he⟩
  · exact ⟨fun h ↦ Or.inr ⟨a, b, h, rfl⟩,
      fun h ↦ by rcases h with ⟨_, _, _, he⟩ | ⟨_, _, h', he⟩ <;> cases he; exact h'⟩

/-- Left coproduct injection `R ⟶ sum R S`. -/
@[expose] def sumInl (R S : BinaryRel.{u}) : R ⟶ sum R S := ⟨Sum.inl, Sum.inl, fun h ↦ h⟩

/-- Right coproduct injection `S ⟶ sum R S`. -/
@[expose] def sumInr (R S : BinaryRel.{u}) : S ⟶ sum R S := ⟨Sum.inr, Sum.inr, fun h ↦ h⟩

/-- Functorial action of `sum`. -/
@[expose] def sumMap {R₁ S₁ R₂ S₂ : BinaryRel.{u}} (f : R₁ ⟶ S₁) (g : R₂ ⟶ S₂) :
    sum R₁ R₂ ⟶ sum S₁ S₂ :=
  ⟨Sum.map f.fst g.fst, Sum.map f.snd g.snd, fun {a b} h ↦ by
    rcases a with a | a <;> rcases b with b | b <;>
      first | exact f.map_rel h | exact g.map_rel h | exact h.elim⟩

@[simp] theorem sumMap_fst {R₁ S₁ R₂ S₂ : BinaryRel.{u}} (f : R₁ ⟶ S₁) (g : R₂ ⟶ S₂) :
    (sumMap f g).fst = Sum.map f.fst g.fst := rfl

@[simp] theorem sumMap_snd {R₁ S₁ R₂ S₂ : BinaryRel.{u}} (f : R₁ ⟶ S₁) (g : R₂ ⟶ S₂) :
    (sumMap f g).snd = Sum.map f.snd g.snd := rfl

/-- Coproduct bifunctor `BinaryRel.{u} × BinaryRel.{u} ⥤ BinaryRel.{u}`. -/
@[expose] def sumFunctor : BinaryRel.{u} × BinaryRel.{u} ⥤ BinaryRel.{u} where
  obj X := sum X.1 X.2; map f := sumMap f.1 f.2
  map_id _ := hom_ext (funext fun x ↦ by cases x <;> rfl) (funext fun y ↦ by cases y <;> rfl)
  map_comp _ _ :=
    hom_ext (funext fun x ↦ by cases x <;> rfl) (funext fun y ↦ by cases y <;> rfl)

@[simp] theorem sumFunctor_obj (X : BinaryRel.{u} × BinaryRel.{u}) :
    sumFunctor.obj X = sum X.1 X.2 := rfl

@[simp] theorem sumFunctor_map {X Y : BinaryRel.{u} × BinaryRel.{u}} (f : X ⟶ Y) :
    sumFunctor.map f = sumMap f.1 f.2 := rfl

/-- Cartesian product of two binary relations `R` and `S`. -/
@[expose] def prod (R S : BinaryRel.{u}) : BinaryRel.{u} :=
  of (R.fst × S.fst) (R.snd × S.snd) { p | (p.1.1, p.2.1) ∈ R.rel ∧ (p.1.2, p.2.2) ∈ S.rel }

theorem prod_def (R S : BinaryRel.{u}) : prod R S = of (R.fst × S.fst) (R.snd × S.snd)
    { p | (p.1.1, p.2.1) ∈ R.rel ∧ (p.1.2, p.2.2) ∈ S.rel } := rfl

@[simp] theorem prod_fst (R S : BinaryRel.{u}) : (prod R S).fst = (R.fst × S.fst) := rfl

@[simp] theorem prod_snd (R S : BinaryRel.{u}) : (prod R S).snd = (R.snd × S.snd) := rfl

@[simp, grind =] theorem mem_prod_rel_iff {R S : BinaryRel.{u}} (p : R.fst × S.fst)
    (q : R.snd × S.snd) : (p, q) ∈ (prod R S).rel ↔ (p.1, q.1) ∈ R.rel ∧ (p.2, q.2) ∈ S.rel :=
  Iff.rfl

/-- First product projection `prod R S ⟶ R`. -/
@[expose] def prodFst (R S : BinaryRel.{u}) : prod R S ⟶ R :=
  ⟨_root_.Prod.fst, _root_.Prod.fst, fun h ↦ h.1⟩

/-- Second product projection `prod R S ⟶ S`. -/
@[expose] def prodSnd (R S : BinaryRel.{u}) : prod R S ⟶ S :=
  ⟨_root_.Prod.snd, _root_.Prod.snd, fun h ↦ h.2⟩

/-- Functorial action of `prod`. -/
@[expose] def prodMap {R₁ S₁ R₂ S₂ : BinaryRel.{u}} (f : R₁ ⟶ S₁) (g : R₂ ⟶ S₂) :
    prod R₁ R₂ ⟶ prod S₁ S₂ :=
  ⟨Prod.map f.fst g.fst, Prod.map f.snd g.snd, fun h ↦ ⟨f.map_rel h.1, g.map_rel h.2⟩⟩

@[simp] theorem prodMap_fst {R₁ S₁ R₂ S₂ : BinaryRel.{u}} (f : R₁ ⟶ S₁) (g : R₂ ⟶ S₂) :
    (prodMap f g).fst = Prod.map f.fst g.fst := rfl

@[simp] theorem prodMap_snd {R₁ S₁ R₂ S₂ : BinaryRel.{u}} (f : R₁ ⟶ S₁) (g : R₂ ⟶ S₂) :
    (prodMap f g).snd = Prod.map f.snd g.snd := rfl

/-- Product bifunctor `BinaryRel.{u} × BinaryRel.{u} ⥤ BinaryRel.{u}`. -/
@[expose] def prodFunctor : BinaryRel.{u} × BinaryRel.{u} ⥤ BinaryRel.{u} :=
  { obj := fun X ↦ prod X.1 X.2, map := fun f ↦ prodMap f.1 f.2 }

@[simp] theorem prodFunctor_obj (X : BinaryRel.{u} × BinaryRel.{u}) :
    prodFunctor.obj X = prod X.1 X.2 := rfl

@[simp] theorem prodFunctor_map {X Y : BinaryRel.{u} × BinaryRel.{u}} (f : X ⟶ Y) :
    prodFunctor.map f = prodMap f.1 f.2 := rfl

/-- Internal exponential `exp R S` in `BinaryRel.{u}`. -/
@[expose] def exp (R S : BinaryRel.{u}) : BinaryRel.{u} :=
  of (R.fst → S.fst) (R.snd → S.snd) { fg | ∀ a b, (a, b) ∈ R.rel → (fg.1 a, fg.2 b) ∈ S.rel }

theorem exp_def (R S : BinaryRel.{u}) : exp R S = of (R.fst → S.fst) (R.snd → S.snd)
    { fg | ∀ a b, (a, b) ∈ R.rel → (fg.1 a, fg.2 b) ∈ S.rel } := rfl

@[simp] theorem exp_fst (R S : BinaryRel.{u}) : (exp R S).fst = (R.fst → S.fst) := rfl

@[simp] theorem exp_snd (R S : BinaryRel.{u}) : (exp R S).snd = (R.snd → S.snd) := rfl

@[grind =] theorem mem_exp_rel_iff {R S : BinaryRel.{u}} (f : R.fst → S.fst)
    (g : R.snd → S.snd) :
    (f, g) ∈ (exp R S).rel ↔ ∀ a b, (a, b) ∈ R.rel → (f a, g b) ∈ S.rel := Iff.rfl

/-- Exponential currying equivalence `(prod T R ⟶ S) ≃ (T ⟶ exp R S)`. -/
@[expose] def prodExpHomEquiv (T R S : BinaryRel.{u}) : (prod T R ⟶ S) ≃ (T ⟶ exp R S) :=
  ⟨fun h ↦ ⟨fun t r ↦ h.fst (t, r), fun t r ↦ h.snd (t, r), fun ht _ _ hr ↦ h.map_rel ⟨ht, hr⟩⟩,
   fun h ↦ ⟨fun p ↦ h.fst p.1 p.2, fun p ↦ h.snd p.1 p.2, fun ⟨ht, hr⟩ ↦ h.map_rel ht _ _ hr⟩,
   fun _ ↦ hom_ext rfl rfl, fun _ ↦ hom_ext rfl rfl⟩
section
variable {T R S : BinaryRel.{u}}
@[simp] theorem prodExpHomEquiv_apply_fst (h : prod T R ⟶ S) (t : T.fst) (r : R.fst) :
    (prodExpHomEquiv T R S h).fst t r = h.fst (t, r) := rfl

@[simp] theorem prodExpHomEquiv_apply_snd (h : prod T R ⟶ S) (t : T.snd) (r : R.snd) :
    (prodExpHomEquiv T R S h).snd t r = h.snd (t, r) := rfl

@[simp] theorem prodExpHomEquiv_symm_apply_fst (h : T ⟶ exp R S) (p : T.fst × R.fst) :
    ((prodExpHomEquiv T R S).symm h).fst p = h.fst p.1 p.2 := rfl

@[simp] theorem prodExpHomEquiv_symm_apply_snd (h : T ⟶ exp R S) (p : T.snd × R.snd) :
    ((prodExpHomEquiv T R S).symm h).snd p = h.snd p.1 p.2 := rfl
end
theorem mono_iff_injective {R S : BinaryRel.{u}} (f : R ⟶ S) :
    Mono f ↔ Function.Injective f.fst ∧ Function.Injective f.snd := by
  refine ⟨fun _ ↦ ⟨fun a₁ a₂ ha ↦ ?_, fun b₁ b₂ hb ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun g₁ g₂ hg ↦ ?_⟩⟩
  · have hc : (⟨fun _ ↦ a₁, fun x ↦ PEmpty.elim x, fun {_ _} h ↦ False.elim h⟩ :
        left₁.obj PUnit.{u + 1} ⟶ R) ≫ f = (⟨fun _ ↦ a₂, fun x ↦ PEmpty.elim x,
        fun {_ _} h ↦ False.elim h⟩ : left₁.obj PUnit.{u + 1} ⟶ R) ≫ f :=
      hom_ext (funext fun _ ↦ ha) (funext fun x ↦ PEmpty.elim x)
    exact congrFun (congrArg Hom.fst ((cancel_mono f).mp hc)) PUnit.unit
  · have hc : (⟨fun x ↦ PEmpty.elim x, fun _ ↦ b₁, fun {_ _} h ↦ False.elim h⟩ :
        left₂.obj PUnit.{u + 1} ⟶ R) ≫ f = (⟨fun x ↦ PEmpty.elim x, fun _ ↦ b₂,
        fun {_ _} h ↦ False.elim h⟩ : left₂.obj PUnit.{u + 1} ⟶ R) ≫ f :=
      hom_ext (funext fun x ↦ PEmpty.elim x) (funext fun _ ↦ hb)
    exact congrFun (congrArg Hom.snd ((cancel_mono f).mp hc)) PUnit.unit
  · exact hom_ext (funext fun x ↦ h₁ (congrFun (congrArg Hom.fst hg) x))
      (funext fun y ↦ h₂ (congrFun (congrArg Hom.snd hg) y))

theorem epi_iff_surjective {R S : BinaryRel.{u}} (f : R ⟶ S) :
    Epi f ↔ Function.Surjective f.fst ∧ Function.Surjective f.snd := by
  classical
  refine ⟨fun _ ↦ ⟨fun b ↦ ?_, fun b ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun g₁ g₂ hg ↦ ?_⟩⟩
  · have hc : f ≫ (⟨fun _ ↦ ULift.up true, fun _ ↦ PUnit.unit, fun _ ↦ trivial⟩ :
        S ⟶ right₁.obj (ULift.{u} Bool)) = f ≫ ⟨fun y ↦ ULift.up (decide (∃ a, f.fst a = y)),
        fun _ ↦ PUnit.unit, fun _ ↦ trivial⟩ :=
      hom_ext (funext fun a ↦ congrArg ULift.up (decide_eq_true ⟨a, rfl⟩).symm) rfl
    exact of_decide_eq_true
      (congrArg ULift.down (congrFun (congrArg Hom.fst ((cancel_epi f).mp hc)) b)).symm
  · have hc : f ≫ (⟨fun _ ↦ PUnit.unit, fun _ ↦ ULift.up true, fun _ ↦ trivial⟩ :
        S ⟶ right₂.obj (ULift.{u} Bool)) = f ≫ ⟨fun _ ↦ PUnit.unit,
        fun y ↦ ULift.up (decide (∃ a, f.snd a = y)), fun _ ↦ trivial⟩ :=
      hom_ext rfl (funext fun a ↦ congrArg ULift.up (decide_eq_true ⟨a, rfl⟩).symm)
    exact of_decide_eq_true
      (congrArg ULift.down (congrFun (congrArg Hom.snd ((cancel_epi f).mp hc)) b)).symm
  · exact hom_ext
      (funext fun y ↦ by obtain ⟨x, rfl⟩ := h₁ y; exact congrFun (congrArg Hom.fst hg) x)
      (funext fun y ↦ by obtain ⟨x, rfl⟩ := h₂ y; exact congrFun (congrArg Hom.snd hg) x)

/-- `pi₁` preserves monomorphisms. -/
instance instPreservesMonomorphismsPi₁ : pi₁.{u}.PreservesMonomorphisms :=
  ⟨fun f _ ↦ (_root_.CategoryTheory.mono_iff_injective (pi₁.map f)).mpr
    ((mono_iff_injective f).mp inferInstance).1⟩

/-- `pi₂` preserves monomorphisms. -/
instance instPreservesMonomorphismsPi₂ : pi₂.{u}.PreservesMonomorphisms :=
  ⟨fun f _ ↦ (_root_.CategoryTheory.mono_iff_injective (pi₂.map f)).mpr
    ((mono_iff_injective f).mp inferInstance).2⟩

/-- `pi₁` preserves epimorphisms. -/
instance instPreservesEpimorphismsPi₁ : pi₁.{u}.PreservesEpimorphisms :=
  ⟨fun f _ ↦ (_root_.CategoryTheory.epi_iff_surjective (pi₁.map f)).mpr
    ((epi_iff_surjective f).mp inferInstance).1⟩

/-- `pi₂` preserves epimorphisms. -/
instance instPreservesEpimorphismsPi₂ : pi₂.{u}.PreservesEpimorphisms :=
  ⟨fun f _ ↦ (_root_.CategoryTheory.epi_iff_surjective (pi₂.map f)).mpr
    ((epi_iff_surjective f).mp inferInstance).2⟩

end AlgebraicOperations

section Colimits

variable {J : Type w} [Category.{w'} J] {F : J ⥤ BinaryRel.{u}}

/-- `pi₁` preserves all colimits of size `{w', w}`. -/
instance instPreservesColimitsOfSizePi₁ : PreservesColimitsOfSize.{w', w} pi₁.{u} :=
  Adjunction.leftAdjoint_preservesColimits pi₁AdjRight₁

/-- `pi₂` preserves all colimits of size `{w', w}`. -/
instance instPreservesColimitsOfSizePi₂ : PreservesColimitsOfSize.{w', w} pi₂.{u} :=
  Adjunction.leftAdjoint_preservesColimits pi₂AdjRight₂

/-- `eqFunctor` preserves all colimits of size `{w', w}`. -/
instance instPreservesColimitsOfSizeEqFunctor : PreservesColimitsOfSize.{w', w} eqFunctor.{u} :=
  Adjunction.leftAdjoint_preservesColimits eqAdjunction

/-- Recognize a colimit cocone from colimit witnesses on `pi₁`, `pi₂`, and joint surjectivity. -/
@[expose]
def isColimitOfForget (c : Cocone F) (hc₁ : IsColimit (pi₁.mapCocone c))
    (hc₂ : IsColimit (pi₂.mapCocone c))
    (hrel : ∀ a b, (a, b) ∈ c.pt.rel → ∃ (j : J) (a' : (F.obj j).fst) (b' : (F.obj j).snd),
      (c.ι.app j).fst a' = a ∧ (c.ι.app j).snd b' = b ∧ (a', b') ∈ (F.obj j).rel) :
    IsColimit c where
  desc s := ⟨hc₁.desc (pi₁.mapCocone s), hc₂.desc (pi₂.mapCocone s), fun {a b} hab ↦ by
    obtain ⟨j, a', b', ha', hb', hab'⟩ := hrel a b hab
    have h1 : (hc₁.desc (pi₁.mapCocone s)) a = (s.ι.app j).fst a' := by
      rw [← ha']; exact congr_hom (hc₁.fac (pi₁.mapCocone s) j) a'
    have h2 : (hc₂.desc (pi₂.mapCocone s)) b = (s.ι.app j).snd b' := by
      rw [← hb']; exact congr_hom (hc₂.fac (pi₂.mapCocone s) j) b'
    rw [h1, h2]; exact (s.ι.app j).map_rel hab'⟩
  fac s j := hom_ext (funext fun a ↦ congr_hom (hc₁.fac (pi₁.mapCocone s) j) a)
    (funext fun b ↦ congr_hom (hc₂.fac (pi₂.mapCocone s) j) b)
  uniq s m hm := hom_ext
    (funext fun a ↦ congr_hom (hc₁.uniq (pi₁.mapCocone s) (↾m.fst) fun j ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ congrFun (congrArg Hom.fst (hm j)) x) a)
    (funext fun b ↦ congr_hom (hc₂.uniq (pi₂.mapCocone s) (↾m.snd) fun j ↦
      ConcreteCategory.hom_ext _ _ fun y ↦ congrFun (congrArg Hom.snd (hm j)) y) b)

/-- Lift cocones `c₁` over `F ⋙ pi₁` and `c₂` over `F ⋙ pi₂` to a cocone over `F`. -/
@[expose] def coconeOfCocones (c₁ : Cocone (F ⋙ pi₁)) (c₂ : Cocone (F ⋙ pi₂)) : Cocone F where
  pt := of c₁.pt c₂.pt { p | ∃ (j : J) (a : (F.obj j).fst) (b : (F.obj j).snd),
    c₁.ι.app j a = p.1 ∧ c₂.ι.app j b = p.2 ∧ (a, b) ∈ (F.obj j).rel }
  ι.app j := ⟨c₁.ι.app j, c₂.ι.app j, fun hab ↦ ⟨j, _, _, rfl, rfl, hab⟩⟩
  ι.naturality _ _ φ := hom_ext (funext fun a ↦ congr_hom (c₁.ι.naturality φ) a)
    (funext fun b ↦ congr_hom (c₂.ι.naturality φ) b)
section
variable (c₁ : Cocone (F ⋙ pi₁)) (c₂ : Cocone (F ⋙ pi₂))
theorem coconeOfCocones_pt_fst : (coconeOfCocones c₁ c₂).pt.fst = c₁.pt := rfl

theorem coconeOfCocones_pt_snd : (coconeOfCocones c₁ c₂).pt.snd = c₂.pt := rfl

theorem mem_rel_coconeOfCocones_iff (a : (coconeOfCocones c₁ c₂).pt.fst)
    (b : (coconeOfCocones c₁ c₂).pt.snd) :
    (a, b) ∈ (coconeOfCocones c₁ c₂).pt.rel ↔
      ∃ (j : J) (a' : (F.obj j).fst) (b' : (F.obj j).snd),
        ((coconeOfCocones c₁ c₂).ι.app j).fst a' = a ∧
          ((coconeOfCocones c₁ c₂).ι.app j).snd b' = b ∧ (a', b') ∈ (F.obj j).rel := Iff.rfl
end
/-- If `c₁` and `c₂` are colimiting in `Type u`, then `coconeOfCocones c₁ c₂` is colimiting. -/
@[expose]
def isColimitCoconeOfCocones (c₁ : Cocone (F ⋙ pi₁)) (c₂ : Cocone (F ⋙ pi₂))
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂) : IsColimit (coconeOfCocones c₁ c₂) :=
  isColimitOfForget (coconeOfCocones c₁ c₂)
    (IsColimit.ofIsoColimit hc₁ (Cocone.ext (Iso.refl _) fun _ ↦ rfl))
    (IsColimit.ofIsoColimit hc₂ (Cocone.ext (Iso.refl _) fun _ ↦ rfl))
    fun a b hab ↦ (mem_rel_coconeOfCocones_iff c₁ c₂ a b).mp hab

/-- Explicit colimit cocone on `F : J ⥤ BinaryRel.{u}`. -/
@[expose] noncomputable def colimitCocone (F : J ⥤ BinaryRel.{u})
    [HasColimit (F ⋙ pi₁)] [HasColimit (F ⋙ pi₂)] : Cocone F :=
  coconeOfCocones (colimit.cocone (F ⋙ pi₁)) (colimit.cocone (F ⋙ pi₂))

theorem colimitCocone_def (F : J ⥤ BinaryRel.{u}) [HasColimit (F ⋙ pi₁)] [HasColimit (F ⋙ pi₂)] :
    colimitCocone F = coconeOfCocones (colimit.cocone (F ⋙ pi₁)) (colimit.cocone (F ⋙ pi₂)) :=
  rfl

/-- `BinaryRel.colimitCocone F` is a colimit cocone. -/
@[expose]
noncomputable def isColimitColimitCocone (F : J ⥤ BinaryRel.{u})
    [HasColimit (F ⋙ pi₁)] [HasColimit (F ⋙ pi₂)] : IsColimit (colimitCocone F) :=
  isColimitCoconeOfCocones _ _ (colimit.isColimit _) (colimit.isColimit _)

/-- `BinaryRel.{u}` has all colimits of size `{w', w}` when `UnivLE.{w, u}` holds. -/
instance instHasColimitsOfSize [UnivLE.{w, u}] : HasColimitsOfSize.{w', w} BinaryRel.{u} where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun F ↦ ⟨⟨⟨colimitCocone F, isColimitColimitCocone F⟩⟩⟩ }

theorem rel_of_isColimit {c : Cocone F} (hc : IsColimit c) (a : c.pt.fst) (b : c.pt.snd) :
    (a, b) ∈ c.pt.rel ↔ ∃ (j : J) (a' : (F.obj j).fst) (b' : (F.obj j).snd),
      (c.ι.app j).fst a' = a ∧ (c.ι.app j).snd b' = b ∧ (a', b') ∈ (F.obj j).rel := by
  refine ⟨fun hab ↦ ?_, fun ⟨j, a', b', ha', hb', hab'⟩ ↦ ha' ▸ hb' ▸ (c.ι.app j).map_rel hab'⟩
  let c' := coconeOfCocones (pi₁.mapCocone c) (pi₂.mapCocone c)
  let m : c.pt ⟶ c'.pt := hc.desc c'
  have hm₁ : ↾m.fst = 𝟙 (pi₁.mapCocone c).pt := (isColimitOfPreserves pi₁ hc).hom_ext fun j ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ congrFun (congrArg Hom.fst (hc.fac c' j)) x
  have hm₂ : ↾m.snd = 𝟙 (pi₂.mapCocone c).pt := (isColimitOfPreserves pi₂ hc).hom_ext fun j ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ congrFun (congrArg Hom.snd (hc.fac c' j)) y
  obtain ⟨j, a', b', ha', hb', hab'⟩ :=
    (mem_rel_coconeOfCocones_iff (pi₁.mapCocone c) (pi₂.mapCocone c) (m.fst a) (m.snd b)).mp
      (m.map_rel hab)
  exact ⟨j, a', b', ha'.trans (congr_hom hm₁ a), hb'.trans (congr_hom hm₂ b), hab'⟩

theorem mem_rel_colimit_iff [HasColimit F] (a : (colimit F : BinaryRel.{u}).fst)
    (b : (colimit F : BinaryRel.{u}).snd) :
    (a, b) ∈ (colimit F : BinaryRel.{u}).rel ↔
      ∃ (j : J) (a' : (F.obj j).fst) (b' : (F.obj j).snd),
        (colimit.ι F j).fst a' = a ∧ (colimit.ι F j).snd b' = b ∧ (a', b') ∈ (F.obj j).rel :=
  rel_of_isColimit (colimit.isColimit F) a b

end Colimits

section Limits

variable {J : Type w} [Category.{w'} J] {F : J ⥤ BinaryRel.{u}}

/-- `pi₁` preserves all limits of size `{w', w}`. -/
instance instPreservesLimitsOfSizePi₁ : PreservesLimitsOfSize.{w', w} pi₁.{u} :=
  Adjunction.rightAdjoint_preservesLimits left₁AdjPi₁

/-- `pi₂` preserves all limits of size `{w', w}`. -/
instance instPreservesLimitsOfSizePi₂ : PreservesLimitsOfSize.{w', w} pi₂.{u} :=
  Adjunction.rightAdjoint_preservesLimits left₂AdjPi₂

/-- Recognize a limit cone from limit witnesses on `pi₁`, `pi₂`, and relation reflection. -/
@[expose]
def isLimitOfForget (c : Cone F) (hc₁ : IsLimit (pi₁.mapCone c))
    (hc₂ : IsLimit (pi₂.mapCone c))
    (hrel : ∀ a b, (∀ j : J, ((c.π.app j).fst a, (c.π.app j).snd b) ∈ (F.obj j).rel) →
      (a, b) ∈ c.pt.rel) :
    IsLimit c where
  lift s := ⟨hc₁.lift (pi₁.mapCone s), hc₂.lift (pi₂.mapCone s), fun {a b} hab ↦ hrel _ _ fun j ↦ by
    have h1 : (c.π.app j).fst ((hc₁.lift (pi₁.mapCone s)) a) = (s.π.app j).fst a :=
      congr_hom (hc₁.fac (pi₁.mapCone s) j) a
    have h2 : (c.π.app j).snd ((hc₂.lift (pi₂.mapCone s)) b) = (s.π.app j).snd b :=
      congr_hom (hc₂.fac (pi₂.mapCone s) j) b
    rw [h1, h2]; exact (s.π.app j).map_rel hab⟩
  fac s j := hom_ext (funext fun a ↦ congr_hom (hc₁.fac (pi₁.mapCone s) j) a)
    (funext fun b ↦ congr_hom (hc₂.fac (pi₂.mapCone s) j) b)
  uniq s m hm := hom_ext
    (funext fun a ↦ congr_hom (hc₁.uniq (pi₁.mapCone s) (↾m.fst) fun j ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ congrFun (congrArg Hom.fst (hm j)) x) a)
    (funext fun b ↦ congr_hom (hc₂.uniq (pi₂.mapCone s) (↾m.snd) fun j ↦
      ConcreteCategory.hom_ext _ _ fun y ↦ congrFun (congrArg Hom.snd (hm j)) y) b)

/-- Lift cones `c₁` over `F ⋙ pi₁` and `c₂` over `F ⋙ pi₂` to a cone over `F`. -/
@[expose] def coneOfCones (c₁ : Cone (F ⋙ pi₁)) (c₂ : Cone (F ⋙ pi₂)) : Cone F where
  pt := of c₁.pt c₂.pt { p | ∀ j : J, (c₁.π.app j p.1, c₂.π.app j p.2) ∈ (F.obj j).rel }
  π.app j := ⟨c₁.π.app j, c₂.π.app j, fun h ↦ h j⟩
  π.naturality _ _ φ := hom_ext (funext fun a ↦ congr_hom (c₁.π.naturality φ) a)
    (funext fun b ↦ congr_hom (c₂.π.naturality φ) b)
section
variable (c₁ : Cone (F ⋙ pi₁)) (c₂ : Cone (F ⋙ pi₂))
theorem coneOfCones_pt_fst : (coneOfCones c₁ c₂).pt.fst = c₁.pt := rfl

theorem coneOfCones_pt_snd : (coneOfCones c₁ c₂).pt.snd = c₂.pt := rfl

theorem mem_rel_coneOfCones_iff (a : (coneOfCones c₁ c₂).pt.fst)
    (b : (coneOfCones c₁ c₂).pt.snd) :
    (a, b) ∈ (coneOfCones c₁ c₂).pt.rel ↔
      ∀ j : J, (((coneOfCones c₁ c₂).π.app j).fst a, ((coneOfCones c₁ c₂).π.app j).snd b) ∈
        (F.obj j).rel := Iff.rfl
end
/-- If `c₁` and `c₂` are limiting in `Type u`, then `coneOfCones c₁ c₂` is limiting. -/
@[expose]
def isLimitConeOfCones (c₁ : Cone (F ⋙ pi₁)) (c₂ : Cone (F ⋙ pi₂)) (hc₁ : IsLimit c₁)
    (hc₂ : IsLimit c₂) : IsLimit (coneOfCones c₁ c₂) :=
  isLimitOfForget (coneOfCones c₁ c₂)
    (IsLimit.ofIsoLimit hc₁ (Cone.ext (Iso.refl _) fun _ ↦ rfl))
    (IsLimit.ofIsoLimit hc₂ (Cone.ext (Iso.refl _) fun _ ↦ rfl))
    fun a b hab ↦ (mem_rel_coneOfCones_iff c₁ c₂ a b).mpr hab

/-- Explicit limit cone on `F : J ⥤ BinaryRel.{u}`. -/
@[expose] noncomputable def limitCone (F : J ⥤ BinaryRel.{u})
    [HasLimit (F ⋙ pi₁)] [HasLimit (F ⋙ pi₂)] : Cone F :=
  coneOfCones (limit.cone (F ⋙ pi₁)) (limit.cone (F ⋙ pi₂))

theorem limitCone_def (F : J ⥤ BinaryRel.{u}) [HasLimit (F ⋙ pi₁)] [HasLimit (F ⋙ pi₂)] :
    limitCone F = coneOfCones (limit.cone (F ⋙ pi₁)) (limit.cone (F ⋙ pi₂)) := rfl

/-- `BinaryRel.limitCone F` is a limit cone. -/
@[expose]
noncomputable def isLimitLimitCone (F : J ⥤ BinaryRel.{u})
    [HasLimit (F ⋙ pi₁)] [HasLimit (F ⋙ pi₂)] : IsLimit (limitCone F) :=
  isLimitConeOfCones _ _ (limit.isLimit _) (limit.isLimit _)

/-- `BinaryRel.{u}` has all limits of size `{w', w}` when `UnivLE.{w, u}` holds. -/
instance instHasLimitsOfSize [UnivLE.{w, u}] : HasLimitsOfSize.{w', w} BinaryRel.{u} where
  has_limits_of_shape _ _ :=
    { has_limit := fun F ↦ ⟨⟨⟨limitCone F, isLimitLimitCone F⟩⟩⟩ }

theorem rel_of_isLimit {c : Cone F} (hc : IsLimit c) (a : c.pt.fst) (b : c.pt.snd) :
    (a, b) ∈ c.pt.rel ↔ ∀ j : J, ((c.π.app j).fst a, (c.π.app j).snd b) ∈ (F.obj j).rel := by
  refine ⟨fun hab j ↦ (c.π.app j).map_rel hab, fun hab ↦ ?_⟩
  let c' := coneOfCones (pi₁.mapCone c) (pi₂.mapCone c)
  let m : c'.pt ⟶ c.pt := hc.lift c'
  have hm₁ : ↾m.fst = 𝟙 (pi₁.mapCone c).pt := (isLimitOfPreserves pi₁ hc).hom_ext fun j ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ congrFun (congrArg Hom.fst (hc.fac c' j)) x
  have hm₂ : ↾m.snd = 𝟙 (pi₂.mapCone c).pt := (isLimitOfPreserves pi₂ hc).hom_ext fun j ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ congrFun (congrArg Hom.snd (hc.fac c' j)) y
  have hmem := m.map_rel ((mem_rel_coneOfCones_iff (pi₁.mapCone c) (pi₂.mapCone c) a b).mpr hab)
  have hma : m.fst a = a := congr_hom hm₁ a; have hmb : m.snd b = b := congr_hom hm₂ b
  rwa [hma, hmb] at hmem

theorem mem_rel_limit_iff [HasLimit F] (a : (limit F : BinaryRel.{u}).fst)
    (b : (limit F : BinaryRel.{u}).snd) :
    (a, b) ∈ (limit F : BinaryRel.{u}).rel ↔
      ∀ j : J, ((limit.π F j).fst a, (limit.π F j).snd b) ∈ (F.obj j).rel :=
  rel_of_isLimit (limit.isLimit F) a b

end Limits

section Presentability

/-- Left-point generator `ptL`. -/
@[expose] def ptL : BinaryRel.{u} := of PUnit.{u + 1} PEmpty.{u + 1} ∅

/-- Right-point generator `ptR`. -/
@[expose] def ptR : BinaryRel.{u} := of PEmpty.{u + 1} PUnit.{u + 1} ∅

/-- Single-edge generator `edge`. -/
@[expose] def edge : BinaryRel.{u} := of PUnit.{u + 1} PUnit.{u + 1} Set.univ

theorem ptL_def : ptL.{u} = of PUnit.{u + 1} PEmpty.{u + 1} ∅ := rfl

theorem ptR_def : ptR.{u} = of PEmpty.{u + 1} PUnit.{u + 1} ∅ := rfl

theorem edge_def : edge.{u} = of PUnit.{u + 1} PUnit.{u + 1} Set.univ := rfl

@[simp] theorem ptL_fst : (ptL.{u}).fst = PUnit.{u + 1} := rfl

@[simp] theorem ptL_snd : (ptL.{u}).snd = PEmpty.{u + 1} := rfl

@[simp] theorem ptL_rel : (ptL.{u}).rel = ∅ := rfl

@[simp] theorem ptR_fst : (ptR.{u}).fst = PEmpty.{u + 1} := rfl

@[simp] theorem ptR_snd : (ptR.{u}).snd = PUnit.{u + 1} := rfl

@[simp] theorem ptR_rel : (ptR.{u}).rel = ∅ := rfl

@[simp] theorem edge_fst : (edge.{u}).fst = PUnit.{u + 1} := rfl

@[simp] theorem edge_snd : (edge.{u}).snd = PUnit.{u + 1} := rfl

@[simp] theorem edge_rel : (edge.{u}).rel = Set.univ := rfl

/-- Canonical morphism `ptL ⟶ R` picking out `a : R.fst`. -/
@[expose] def ptLHom {R : BinaryRel.{u}} (a : R.fst) : ptL.{u} ⟶ R :=
  ⟨fun _ ↦ a, fun x ↦ PEmpty.elim x, fun {_ _} h ↦ False.elim h⟩

/-- Canonical morphism `ptR ⟶ R` picking out `b : R.snd`. -/
@[expose] def ptRHom {R : BinaryRel.{u}} (b : R.snd) : ptR.{u} ⟶ R :=
  ⟨fun x ↦ PEmpty.elim x, fun _ ↦ b, fun {_ _} h ↦ False.elim h⟩

/-- Canonical morphism `edge ⟶ R` picking out `(a, b) ∈ R.rel`. -/
@[expose] def edgeHom {R : BinaryRel.{u}} (a : R.fst) (b : R.snd) (hab : (a, b) ∈ R.rel) :
    edge.{u} ⟶ R := ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ hab⟩

/-- Equivalence `(ptL ⟶ R) ≃ R.fst`. -/
@[expose] def ptLHomEquiv (R : BinaryRel.{u}) : (ptL.{u} ⟶ R) ≃ R.fst :=
  ⟨fun f ↦ f.fst PUnit.unit, ptLHom,
    fun _ ↦ hom_ext rfl (funext fun x ↦ PEmpty.elim x), fun _ ↦ rfl⟩

/-- Equivalence `(ptR ⟶ R) ≃ R.snd`. -/
@[expose] def ptRHomEquiv (R : BinaryRel.{u}) : (ptR.{u} ⟶ R) ≃ R.snd :=
  ⟨fun f ↦ f.snd PUnit.unit, ptRHom,
    fun _ ↦ hom_ext (funext fun x ↦ PEmpty.elim x) rfl, fun _ ↦ rfl⟩

/-- Equivalence `(edge ⟶ R) ≃ R.rel`. -/
@[expose] def edgeHomEquiv (R : BinaryRel.{u}) : (edge.{u} ⟶ R) ≃ R.rel :=
  ⟨fun f ↦ ⟨(f.fst PUnit.unit, f.snd PUnit.unit), f.map_rel trivial⟩,
    fun p ↦ edgeHom p.1.1 p.1.2 p.2, fun _ ↦ hom_ext rfl rfl, fun _ ↦ Subtype.ext rfl⟩
section
variable {R : BinaryRel.{u}}
@[simp] theorem ptLHom_fst (a : R.fst) (x : PUnit.{u + 1}) : (ptLHom a).fst x = a := rfl

@[simp] theorem ptRHom_snd (b : R.snd) (y : PUnit.{u + 1}) : (ptRHom b).snd y = b := rfl

@[simp] theorem edgeHom_fst (a : R.fst) (b : R.snd) (hab : (a, b) ∈ R.rel) (x : PUnit.{u + 1}) :
    (edgeHom a b hab).fst x = a := rfl

@[simp] theorem edgeHom_snd (a : R.fst) (b : R.snd) (hab : (a, b) ∈ R.rel) (y : PUnit.{u + 1}) :
    (edgeHom a b hab).snd y = b := rfl

@[simp] theorem ptLHomEquiv_apply (f : ptL.{u} ⟶ R) : ptLHomEquiv R f = f.fst PUnit.unit := rfl

@[simp] theorem ptLHomEquiv_symm_apply (a : R.fst) : (ptLHomEquiv R).symm a = ptLHom a := rfl

@[simp] theorem ptRHomEquiv_apply (f : ptR.{u} ⟶ R) : ptRHomEquiv R f = f.snd PUnit.unit := rfl

@[simp] theorem ptRHomEquiv_symm_apply (b : R.snd) : (ptRHomEquiv R).symm b = ptRHom b := rfl

@[simp] theorem edgeHomEquiv_apply (f : edge.{u} ⟶ R) :
    (edgeHomEquiv R f).1 = (f.fst PUnit.unit, f.snd PUnit.unit) := rfl

@[simp] theorem edgeHomEquiv_symm_apply (p : R.rel) :
    (edgeHomEquiv R).symm p = edgeHom p.1.1 p.1.2 p.2 := rfl
end

private lemma isFiltered_colimit_eq_both {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ BinaryRel.{u}} {c : Cocone F} (hc₁ : IsColimit (pi₁.mapCocone c))
    (hc₂ : IsColimit (pi₂.mapCocone c)) {j₀ j₁ : J} {a₀ : (F.obj j₀).fst}
    {a₁ : (F.obj j₁).fst} {b₀ : (F.obj j₀).snd} {b₁ : (F.obj j₁).snd}
    (ha : (c.ι.app j₀).fst a₀ = (c.ι.app j₁).fst a₁)
    (hb : (c.ι.app j₀).snd b₀ = (c.ι.app j₁).snd b₁) :
    ∃ (k : J) (u : j₀ ⟶ k) (v : j₁ ⟶ k),
      (F.map u).fst a₀ = (F.map v).fst a₁ ∧ (F.map u).snd b₀ = (F.map v).snd b₁ := by
  obtain ⟨k₁, u₁, v₁, huv₁⟩ := (Types.FilteredColimit.isColimit_eq_iff (F ⋙ pi₁) hc₁).mp ha
  obtain ⟨k₂, u₂, v₂, huv₂⟩ := (Types.FilteredColimit.isColimit_eq_iff (F ⋙ pi₂) hc₂).mp hb
  change (F.map u₁).fst a₀ = (F.map v₁).fst a₁ at huv₁
  change (F.map u₂).snd b₀ = (F.map v₂).snd b₁ at huv₂
  let φ₁ := u₁ ≫ IsFiltered.leftToMax k₁ k₂; let φ₂ := u₂ ≫ IsFiltered.rightToMax k₁ k₂
  let ψ₁ := v₁ ≫ IsFiltered.leftToMax k₁ k₂; let ψ₂ := v₂ ≫ IsFiltered.rightToMax k₁ k₂
  let c₁₂ := IsFiltered.coeqHom φ₁ φ₂; let c₂₃ := IsFiltered.coeqHom (ψ₁ ≫ c₁₂) (ψ₂ ≫ c₁₂)
  refine ⟨_, (φ₁ ≫ c₁₂) ≫ c₂₃, (ψ₁ ≫ c₁₂) ≫ c₂₃, ?_, ?_⟩
  · have h1 : (F.map (φ₁ ≫ c₁₂ ≫ c₂₃)).fst a₀ = (F.map (ψ₁ ≫ c₁₂ ≫ c₂₃)).fst a₁ := by
      simp only [Functor.map_comp, comp_fst, Function.comp_apply, φ₁, ψ₁]; rw [huv₁]
    simpa only [Category.assoc] using h1
  · have hU : (φ₁ ≫ c₁₂) ≫ c₂₃ = (φ₂ ≫ c₁₂) ≫ c₂₃ := by rw [IsFiltered.coeq_condition φ₁ φ₂]
    have hV : (ψ₁ ≫ c₁₂) ≫ c₂₃ = (ψ₂ ≫ c₁₂) ≫ c₂₃ :=
      IsFiltered.coeq_condition (ψ₁ ≫ c₁₂) (ψ₂ ≫ c₁₂)
    rw [hU, hV]; simp only [Functor.map_comp, comp_snd, Function.comp_apply, φ₂, ψ₂]; rw [huv₂]

/-- Every `R : BinaryRel.{u}` with finite `R.fst` and finite `R.snd` is finitely presentable. -/
theorem isFinitelyPresentable_of_finite {R : BinaryRel.{u}} (h₁ : Finite R.fst)
    (h₂ : Finite R.snd) : IsFinitelyPresentable.{u} R := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun {J} _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  have _ : IsCardinalFiltered J Cardinal.aleph0.{u} :=
    (isCardinalFiltered_aleph0_iff J).mpr inferInstance
  have hc₁ : IsColimit (pi₁.mapCocone c) := isColimitOfPreserves pi₁ hc
  have hc₂ : IsColimit (pi₂.mapCocone c) := isColimitOfPreserves pi₂ hc
  have _ : IsFinitelyPresentable.{u} R.fst :=
    HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff _).2 h₁)
  have _ : IsFinitelyPresentable.{u} R.snd :=
    HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff _).2 h₂)
  refine Types.FilteredColimit.isColimitOf' _ _ (fun g ↦ ?_) (fun j f₁ f₂ hf ↦ ?_)
  · obtain ⟨j₁, f₁, hf₁⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc₁ (↾g.fst)
    obtain ⟨j₂, f₂, hf₂⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc₂ (↾g.snd)
    let j₀ := IsFiltered.max j₁ j₂
    let f₁' := fun a ↦ (D.map (IsFiltered.leftToMax j₁ j₂)).fst (f₁ a)
    let f₂' := fun b ↦ (D.map (IsFiltered.rightToMax j₁ j₂)).snd (f₂ b)
    have hf₁' (a) : (c.ι.app j₀).fst (f₁' a) = g.fst a :=
      (congrFun (congrArg Hom.fst (c.w (IsFiltered.leftToMax j₁ j₂))) (f₁ a)).trans
        (congr_hom hf₁ a)
    have hf₂' (b) : (c.ι.app j₀).snd (f₂' b) = g.snd b :=
      (congrFun (congrArg Hom.snd (c.w (IsFiltered.rightToMax j₁ j₂))) (f₂ b)).trans
        (congr_hom hf₂ b)
    have hpair (p : R.rel) : ∃ (k : J) (u : j₀ ⟶ k) (v : J) (w : v ⟶ k), ∃ a' b',
        (a', b') ∈ (D.obj v).rel ∧ (D.map u).fst (f₁' p.1.1) = (D.map w).fst a' ∧
          (D.map u).snd (f₂' p.1.2) = (D.map w).snd b' := by
      obtain ⟨j_p, a_p, b_p, ha_p, hb_p, hab_p⟩ :=
        (rel_of_isColimit hc (g.fst p.1.1) (g.snd p.1.2)).mp (g.map_rel p.2)
      obtain ⟨k_p, u_p, w_p, hfst_p, hsnd_p⟩ := isFiltered_colimit_eq_both hc₁ hc₂
        (j₀ := j₀) (j₁ := j_p) ((hf₁' p.1.1).trans ha_p.symm) ((hf₂' p.1.2).trans hb_p.symm)
      exact ⟨k_p, u_p, j_p, w_p, a_p, b_p, hab_p, hfst_p, hsnd_p⟩
    choose k u v w a' b' hab' hfst_eq hsnd_eq using hpair
    have _ : Finite R.rel := inferInstance
    obtain ⟨m, a, b, hab⟩ :=
      IsCardinalFiltered.wideSpan u ((hasCardinalLT_aleph0_iff R.rel).2 inferInstance)
    refine ⟨m, ⟨fun x ↦ (D.map b).fst (f₁' x), fun y ↦ (D.map b).snd (f₂' y), fun {x y} hxy ↦ ?_⟩,
      hom_ext (funext fun x ↦ ((congrFun (congrArg Hom.fst (c.w b)) (f₁' x)).trans (hf₁' x)).symm)
        (funext fun y ↦ ((congrFun (congrArg Hom.snd (c.w b)) (f₂' y)).trans (hf₂' y)).symm)⟩
    let p : R.rel := ⟨(x, y), hxy⟩
    have h1 : (D.map b).fst (f₁' x) = (D.map (w p ≫ a p)).fst (a' p) := by
      rw [← hab p, Functor.map_comp, Functor.map_comp]; exact congrArg _ (hfst_eq p)
    have h2 : (D.map b).snd (f₂' y) = (D.map (w p ≫ a p)).snd (b' p) := by
      rw [← hab p, Functor.map_comp, Functor.map_comp]; exact congrArg _ (hsnd_eq p)
    rw [h1, h2]; exact (D.map (w p ≫ a p)).map_rel (hab' p)
  · obtain ⟨k₁, u₁, hu₁⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u} hc₁
      (↾f₁.fst) (↾f₂.fst) (ConcreteCategory.hom_ext _ _ fun x ↦ congrFun (congrArg Hom.fst hf) x)
    obtain ⟨k₂, u₂, hu₂⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u} hc₂
      (↾f₁.snd) (↾f₂.snd) (ConcreteCategory.hom_ext _ _ fun y ↦ congrFun (congrArg Hom.snd hf) y)
    let φ₁ := u₁ ≫ IsFiltered.leftToMax k₁ k₂; let φ₂ := u₂ ≫ IsFiltered.rightToMax k₁ k₂
    let c₀ := IsFiltered.coeqHom φ₁ φ₂
    refine ⟨_, φ₁ ≫ c₀, hom_ext (funext fun x ↦ ?_) (funext fun y ↦ ?_)⟩
    · have h1 : (D.map u₁).fst (f₁.fst x) = (D.map u₁).fst (f₂.fst x) := congr_hom hu₁ x
      change (D.map (φ₁ ≫ c₀)).fst (f₁.fst x) = (D.map (φ₁ ≫ c₀)).fst (f₂.fst x)
      simp only [Functor.map_comp, comp_fst, Function.comp_apply, φ₁, h1]
    · have h2 : (D.map u₂).snd (f₁.snd y) = (D.map u₂).snd (f₂.snd y) := congr_hom hu₂ y
      change (D.map (φ₁ ≫ c₀)).snd (f₁.snd y) = (D.map (φ₁ ≫ c₀)).snd (f₂.snd y)
      rw [IsFiltered.coeq_condition φ₁ φ₂]
      simp only [Functor.map_comp, comp_snd, Function.comp_apply, φ₂, h2]

/-- `BinaryRel.ptL` is finitely presentable. -/
instance instIsFinitelyPresentablePtL : IsFinitelyPresentable.{u} ptL.{u} :=
  isFinitelyPresentable_of_finite (inferInstanceAs (Finite PUnit.{u + 1}))
    (inferInstanceAs (Finite PEmpty.{u + 1}))

/-- `BinaryRel.ptR` is finitely presentable. -/
instance instIsFinitelyPresentablePtR : IsFinitelyPresentable.{u} ptR.{u} :=
  isFinitelyPresentable_of_finite (inferInstanceAs (Finite PEmpty.{u + 1}))
    (inferInstanceAs (Finite PUnit.{u + 1}))

/-- `BinaryRel.edge` is finitely presentable. -/
instance instIsFinitelyPresentableEdge : IsFinitelyPresentable.{u} edge.{u} :=
  isFinitelyPresentable_of_finite (inferInstanceAs (Finite PUnit.{u + 1}))
    (inferInstanceAs (Finite PUnit.{u + 1}))

theorem finite_fst_of_isFinitelyPresentable {R : BinaryRel.{u}}
    (hfp : IsFinitelyPresentable.{u} R) : Finite R.fst := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let D : HasCardinalLT.Set R.fst Cardinal.aleph0.{u} ⥤ BinaryRel.{u} :=
    { obj := fun S ↦ of S.1 R.snd { p | (p.1.1, p.2) ∈ R.rel },
      map := fun h ↦ ⟨Set.inclusion (leOfHom h), id, fun hx ↦ hx⟩ }
  let c : Cocone D := { pt := R, ι.app _ := ⟨Subtype.val, id, fun hx ↦ hx⟩ }
  have hS (a : R.fst) : HasCardinalLT ({a} : Set R.fst) Cardinal.aleph0.{u} :=
    @hasCardinalLT_of_finite _ (Set.finite_singleton a).to_subtype _ le_rfl
  obtain ⟨S, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (isColimitOfForget c
    (Types.FilteredColimit.isColimitOf' _ _ (fun a ↦ ⟨⟨{a}, hS a⟩, ⟨a, rfl⟩, rfl⟩)
      fun S _ _ h ↦ ⟨S, 𝟙 S, Subtype.ext h⟩)
    (Types.FilteredColimit.isColimitOf' _ _ (fun b ↦ ⟨⟨∅, hasCardinalLT_of_finite _ _ le_rfl⟩,
      b, rfl⟩) fun S _ _ h ↦ ⟨S, 𝟙 S, h⟩)
    fun a b hab ↦ ⟨⟨{a}, hS a⟩, ⟨a, rfl⟩, b, rfl, rfl, hab⟩) (𝟙 R)
  have _ : Finite (D.obj S).fst := (hasCardinalLT_aleph0_iff S.1).mp S.2
  exact Finite.of_injective f.fst fun x₁ x₂ hx ↦ (congrFun (congrArg Hom.fst hf) x₁).symm.trans
    ((congrArg Subtype.val hx).trans (congrFun (congrArg Hom.fst hf) x₂))

theorem finite_snd_of_isFinitelyPresentable {R : BinaryRel.{u}}
    (hfp : IsFinitelyPresentable.{u} R) : Finite R.snd := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let D : HasCardinalLT.Set R.snd Cardinal.aleph0.{u} ⥤ BinaryRel.{u} :=
    { obj := fun T ↦ of R.fst T.1 { p | (p.1, p.2.1) ∈ R.rel },
      map := fun h ↦ ⟨id, Set.inclusion (leOfHom h), fun hx ↦ hx⟩ }
  let c : Cocone D := { pt := R, ι.app _ := ⟨id, Subtype.val, fun hx ↦ hx⟩ }
  have hT (b : R.snd) : HasCardinalLT ({b} : Set R.snd) Cardinal.aleph0.{u} :=
    @hasCardinalLT_of_finite _ (Set.finite_singleton b).to_subtype _ le_rfl
  obtain ⟨T, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (isColimitOfForget c
    (Types.FilteredColimit.isColimitOf' _ _ (fun a ↦ ⟨⟨∅, hasCardinalLT_of_finite _ _ le_rfl⟩,
      a, rfl⟩) fun T _ _ h ↦ ⟨T, 𝟙 T, h⟩)
    (Types.FilteredColimit.isColimitOf' _ _ (fun b ↦ ⟨⟨{b}, hT b⟩, ⟨b, rfl⟩, rfl⟩)
      fun T _ _ h ↦ ⟨T, 𝟙 T, Subtype.ext h⟩)
    fun a b hab ↦ ⟨⟨{b}, hT b⟩, a, ⟨b, rfl⟩, rfl, rfl, hab⟩) (𝟙 R)
  have _ : Finite (D.obj T).snd := (hasCardinalLT_aleph0_iff T.1).mp T.2
  exact Finite.of_injective f.snd fun y₁ y₂ hy ↦ (congrFun (congrArg Hom.snd hf) y₁).symm.trans
    ((congrArg Subtype.val hy).trans (congrFun (congrArg Hom.snd hf) y₂))

/-- Object `R` of `BinaryRel.{u}` is finitely presentable iff `R.fst` and `R.snd` are finite. -/
theorem isFinitelyPresentable_iff (R : BinaryRel.{u}) :
    IsFinitelyPresentable.{u} R ↔ Finite R.fst ∧ Finite R.snd :=
  ⟨fun h ↦ ⟨finite_fst_of_isFinitelyPresentable h, finite_snd_of_isFinitelyPresentable h⟩,
    fun ⟨h₁, h₂⟩ ↦ isFinitelyPresentable_of_finite h₁ h₂⟩

/-- Canonical three-object generator class `{ptL, ptR, edge}` of `BinaryRel.{u}`. -/
@[expose] def generatorProp : ObjectProperty BinaryRel.{u} :=
  ObjectProperty.singleton ptL.{u} ⊔ ObjectProperty.singleton ptR.{u} ⊔
    ObjectProperty.singleton edge.{u}

theorem generatorProp_def : generatorProp.{u} = ObjectProperty.singleton ptL.{u} ⊔
    ObjectProperty.singleton ptR.{u} ⊔ ObjectProperty.singleton edge.{u} := rfl

@[simp] theorem generatorProp_ptL : generatorProp.{u} ptL.{u} :=
  Or.inl (Or.inl ⟨PUnit.unit⟩)

@[simp] theorem generatorProp_ptR : generatorProp.{u} ptR.{u} :=
  Or.inl (Or.inr ⟨PUnit.unit⟩)

@[simp] theorem generatorProp_edge : generatorProp.{u} edge.{u} :=
  Or.inr ⟨PUnit.unit⟩

theorem generatorProp_le_isFinitelyPresentable :
    generatorProp.{u} ≤ ObjectProperty.isFinitelyPresentable.{u} BinaryRel.{u} := by
  rintro _ ((h | h) | h)
  · cases h; exact instIsFinitelyPresentablePtL
  · cases h; exact instIsFinitelyPresentablePtR
  · cases h; exact instIsFinitelyPresentableEdge

theorem isStrongGenerator_generatorProp : generatorProp.{u}.IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun R S f g hfg ↦ hom_ext
      (funext fun a ↦ congrFun (congrArg Hom.fst (hfg _ generatorProp_ptL (ptLHom a))) PUnit.unit)
      (funext fun b ↦ congrFun (congrArg Hom.snd (hfg _ generatorProp_ptR (ptRHom b))) PUnit.unit),
    fun R S i hiMono hiSurj ↦ ?_⟩
  obtain ⟨hi₁, hi₂⟩ := (mono_iff_injective i).mp hiMono
  have hs₁ : Function.Surjective i.fst := fun a ↦ by
    obtain ⟨f, hf⟩ := hiSurj _ generatorProp_ptL (ptLHom a)
    exact ⟨f.fst PUnit.unit, congrFun (congrArg Hom.fst hf) PUnit.unit⟩
  have hs₂ : Function.Surjective i.snd := fun b ↦ by
    obtain ⟨f, hf⟩ := hiSurj _ generatorProp_ptR (ptRHom b)
    exact ⟨f.snd PUnit.unit, congrFun (congrArg Hom.snd hf) PUnit.unit⟩
  have he : (isoMk (Equiv.ofBijective i.fst ⟨hi₁, hs₁⟩) (Equiv.ofBijective i.snd ⟨hi₂, hs₂⟩)
    fun a b ↦ ⟨i.map_rel, fun hfab ↦ by
      obtain ⟨f, hf⟩ := hiSurj _ generatorProp_edge (edgeHom (i.fst a) (i.snd b) hfab)
      rw [← hi₁ (congrFun (congrArg Hom.fst hf) PUnit.unit),
        ← hi₂ (congrFun (congrArg Hom.snd hf) PUnit.unit)]
      exact f.map_rel trivial⟩).hom = i := hom_ext rfl rfl
  rw [← he]; infer_instance

/-- `BinaryRel.generatorProp.{u}` is `u`-small. -/
instance instSmallGeneratorProp : ObjectProperty.Small.{u} generatorProp.{u} := by
  dsimp only [generatorProp]; infer_instance

/-- `BinaryRel.{u}` is locally finitely presentable. -/
instance instIsLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} BinaryRel.{u} := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  exact ⟨generatorProp.{u}, inferInstance, isStrongGenerator_generatorProp,
    generatorProp_le_isFinitelyPresentable⟩

theorem isLocallyFinitelyPresentable : IsLocallyFinitelyPresentable.{u} BinaryRel.{u} :=
  inferInstance

end Presentability

section Witnesses

/-- `BinaryRel.{u}` is nontrivial (`initial ≠ terminal`). -/
instance instNontrivial : Nontrivial BinaryRel.{u} :=
  ⟨⟨initial.{u}, terminal.{u}, fun h ↦ by
    have hfst : PUnit.{u + 1} = PEmpty.{u + 1} := (congrArg BinaryRel.fst h).symm
    exact PEmpty.elim (hfst ▸ PUnit.unit)⟩⟩

theorem isFinitelyPresentable_edge : IsFinitelyPresentable.{u} edge.{u} := inferInstance

theorem not_isFinitelyPresentable_eqRel_nat :
    ¬ IsFinitelyPresentable.{u} (eqRel (ULift.{u} ℕ)) := fun hfp ↦
  have _ : Finite (ULift.{u} ℕ) := ((isFinitelyPresentable_iff _).mp hfp).1
  Infinite.not_finite (Finite.of_injective (ULift.up.{u} : ℕ → ULift.{u} ℕ) ULift.up_injective)

theorem exists_isFinitelyPresentable_and_not :
    ∃ R S : BinaryRel.{u}, IsFinitelyPresentable.{u} R ∧ ¬ IsFinitelyPresentable.{u} S :=
  ⟨edge.{u}, eqRel (ULift.{u} ℕ), isFinitelyPresentable_edge, not_isFinitelyPresentable_eqRel_nat⟩

end Witnesses

end BinaryRel

end PaperLib.CategoryTheory
