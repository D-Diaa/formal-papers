/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.StrongGenerator

import Mathlib.CategoryTheory.Presentable.Type

/-!
# Local Finite Presentability of Relational Structures

Under standard Lean axioms, we develop the category `FirstOrder.Language.RelStructureCat.{u, v} Ω`
of relational structures over the purely relational first-order language
`FirstOrder.Language.relational Ω` (with no function symbols and `n`-ary relations indexed by
`Ω n : Type v`). Using `AlgStructCat` for limits, explicit pushforward-relation colimits over
`colimit (F ⋙ forget _)`, and the adjunction chain `discrete ⊣ forget ⊣ indiscrete`, we establish
limit and colimit preservation for `forget`, characterize monomorphisms, epimorphisms, and strong
epimorphisms, prove local finite presentability via the point and single-tuple generators
`pointObj` and `relGenObj`, characterize finitely presentable relational structures as finite
carriers with finitely many true relation tuples, and provide concrete `[Nontrivial]` witnesses on
directed graphs and unary predicates.

## Main definitions

* `FirstOrder.Language.relational`: purely relational first-order language on `Ω : ℕ → Type v`.
* `FirstOrder.Language.RelStructureCat`: category of relational `Ω`-structures in `Type u`,
  defined as `AlgStructCat.{0, v, u} (relational Ω)` with its `ConcreteCategory` instance.
* `FirstOrder.Language.RelStructureCat.ofRel`, `FirstOrder.Language.RelStructureCat.mkHom`:
  object and morphism constructors for `RelStructureCat`.
* `FirstOrder.Language.RelStructureCat.discrete`, `FirstOrder.Language.RelStructureCat.indiscrete`,
  `FirstOrder.Language.RelStructureCat.discreteAdjunction`,
  `FirstOrder.Language.RelStructureCat.indiscreteAdjunction`: discrete and indiscrete structure
  functors providing left and right adjoints to `forget`.
* `FirstOrder.Language.RelStructureCat.colimitCocone`: explicit pushforward-relation colimit
  cocone built on `colimit (F ⋙ forget _)`.
* `FirstOrder.Language.RelStructureCat.pointObj`,
  `FirstOrder.Language.RelStructureCat.relGenObj`,
  `FirstOrder.Language.RelStructureCat.generatorProp`: singleton and single-tuple generators
  forming the canonical generator class.
* `FirstOrder.Language.RelStructureCat.directedGraphSig`,
  `FirstOrder.Language.RelStructureCat.natUnarySig`,
  `FirstOrder.Language.RelStructureCat.allTrueUnary`: concrete directed-graph and unary-predicate
  signatures and structures.

## Main results

* `FirstOrder.Language.RelStructureCat.instPreservesLimitsOfSizeForget`,
  `FirstOrder.Language.RelStructureCat.instPreservesColimitsOfSizeForget`,
  `FirstOrder.Language.RelStructureCat.preservesFilteredColimitsOfSize_forget`: `forget` preserves
  all small limits, colimits, and filtered colimits.
* `FirstOrder.Language.RelStructureCat.instHasColimitsOfSize`,
  `FirstOrder.Language.RelStructureCat.relMap_of_isColimit`,
  `FirstOrder.Language.RelStructureCat.relMap_colimit_iff`: cocompleteness and pushforward
  characterization of relations in colimits.
* `FirstOrder.Language.RelStructureCat.mono_iff_injective`,
  `FirstOrder.Language.RelStructureCat.epi_iff_surjective`,
  `FirstOrder.Language.RelStructureCat.strongEpi_iff_surjective_and_relMap`: characterizations of
  monomorphisms, epimorphisms, and strong epimorphisms.
* `FirstOrder.Language.RelStructureCat.instIsFinitelyPresentablePointObj`,
  `FirstOrder.Language.RelStructureCat.instIsFinitelyPresentableRelGenObj`,
  `FirstOrder.Language.RelStructureCat.isStrongGenerator_generatorProp`,
  `FirstOrder.Language.RelStructureCat.instIsLocallyFinitelyPresentable`: strong generation and
  local finite presentability of `RelStructureCat.{u, v} Ω`.
* `FirstOrder.Language.RelStructureCat.isFinitelyPresentable_of_finite`,
  `FirstOrder.Language.RelStructureCat.finite_of_isFinitelyPresentable`,
  `FirstOrder.Language.RelStructureCat.finite_relTuples_of_isFinitelyPresentable`,
  `FirstOrder.Language.RelStructureCat.isFinitelyPresentable_iff_finite`: characterization of
  finitely presentable relational structures via finite carrier and finitely many true tuples.
* `FirstOrder.Language.RelStructureCat.instNontrivialDirectedGraph`,
  `FirstOrder.Language.RelStructureCat.edgelessTwoToSingleEdge_mono_epi_not_strongEpi`,
  `FirstOrder.Language.RelStructureCat.foldTwoEdgesToSingle_strongEpi_not_mono`,
  `FirstOrder.Language.RelStructureCat.finite_and_not_isFinitelyPresentable_allTrueUnary`:
  `[Nontrivial]` witness, `Epi` vs. `StrongEpi` separation, and finite non-finitely-presentable
  example.

## References

* [J. Adámek and J. Rosický, *Locally presentable and accessible categories*][Adamek_Rosicky_1994]
  (1994), London Math. Soc. Lecture Note Ser. 189, Cambridge University Press, Cambridge,
  Chapter 1 (Theorem 1.20) and Chapter 5, doi:10.1017/cbo9780511600579, ISBN 0-521-42261-2,
  MR1294136.

## Tags

relational structures, locally finitely presentable category, strong generator, strong epimorphism
-/

public section

universe u v w w'

open CategoryTheory CategoryTheory.Limits Opposite ConcreteCategory

namespace FirstOrder.Language

section Language

/-- Purely relational first-order language with no function symbols and `Ω n` relation symbols. -/
@[expose] def relational (Ω : ℕ → Type v) : FirstOrder.Language.{0, v} where
  Functions _ := PEmpty
  Relations := Ω

/-- Definitional equality for `FirstOrder.Language.relational`. -/
theorem relational_def (Ω : ℕ → Type v) : relational Ω = ⟨fun _ ↦ PEmpty, Ω⟩ := rfl

/-- `FirstOrder.Language.relational Ω` has `PEmpty` as its type of `n`-ary function symbols. -/
@[simp, grind =]
theorem relational_functions (Ω : ℕ → Type v) (n : ℕ) : (relational Ω).Functions n = PEmpty := rfl

/-- `FirstOrder.Language.relational Ω` has `Ω n` as its type of `n`-ary relation symbols. -/
@[simp, grind =]
theorem relational_relations (Ω : ℕ → Type v) (n : ℕ) :
    (relational Ω).Relations n = Ω n := rfl

/-- `FirstOrder.Language.relational Ω` is a relational language. -/
instance instIsRelationalRelational (Ω : ℕ → Type v) : (relational Ω).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

end Language

/-- Category of relational `Ω`-structures in `Type u` with `relational Ω`-homomorphisms. -/
abbrev RelStructureCat (Ω : ℕ → Type v) := AlgStructCat.{0, v, u} (relational Ω)

namespace RelStructureCat

section ConcreteAndAdjoints

/-- `ConcreteCategory` instance on `RelStructureCat.{u, v} Ω`. -/
instance instConcreteCategory (Ω : ℕ → Type v) :
    ConcreteCategory.{u} (RelStructureCat.{u, v} Ω) (fun A B ↦ A →[relational Ω] B) where
  hom f := f.hom
  ofHom f := AlgStructCat.ofHom f
  hom_ofHom _ := rfl
  ofHom_hom _ := AlgStructCat.hom_ext fun _ ↦ rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Construct an object of `RelStructureCat.{u, v} Ω` from carrier `M` and relations `rel`. -/
@[expose] def ofRel (Ω : ℕ → Type v) (M : Type u) (rel : ∀ {n : ℕ}, Ω n → (Fin n → M) → Prop) :
    RelStructureCat.{u, v} Ω :=
  { carrier := M, str := { RelMap := rel } }

/-- Definitional equality for `RelStructureCat.ofRel`. -/
theorem ofRel_def (Ω : ℕ → Type v) (M : Type u) (rel : ∀ {n : ℕ}, Ω n → (Fin n → M) → Prop) :
    ofRel Ω M rel = { carrier := M, str := { RelMap := rel } } := rfl

/-- Underlying carrier type of `RelStructureCat.ofRel`. -/
theorem coe_ofRel (Ω : ℕ → Type v) (M : Type u) (rel : ∀ {n : ℕ}, Ω n → (Fin n → M) → Prop) :
    (ofRel Ω M rel : Type u) = M := rfl

/-- Relation interpretation on `RelStructureCat.ofRel Ω M rel`. -/
@[simp, grind =]
theorem relMap_ofRel (Ω : ℕ → Type v) (M : Type u) (rel : ∀ {n : ℕ}, Ω n → (Fin n → M) → Prop)
    {n : ℕ} (ω : Ω n) (x : Fin n → ofRel Ω M rel) :
    Structure.RelMap (L := relational Ω) ω x ↔ rel ω x := Iff.rfl

/-- Construct a morphism in `RelStructureCat.{u, v} Ω` from a relation-preserving function. -/
@[expose] def mkHom {Ω : ℕ → Type v} {A B : RelStructureCat.{u, v} Ω} (f : A → B)
    (hf : ∀ {n : ℕ} (ω : Ω n) (x : Fin n → A),
      Structure.RelMap (L := relational Ω) ω x → Structure.RelMap (L := relational Ω) ω (f ∘ x)) :
    A ⟶ B :=
  AlgStructCat.ofHom ⟨f, fun {_} g ↦ isEmptyElim g, hf⟩

/-- Definitional equality for `RelStructureCat.mkHom`. -/
theorem mkHom_def {Ω : ℕ → Type v} {A B : RelStructureCat.{u, v} Ω} (f : A → B)
    (hf : ∀ {n : ℕ} (ω : Ω n) (x : Fin n → A),
      Structure.RelMap (L := relational Ω) ω x → Structure.RelMap (L := relational Ω) ω (f ∘ x)) :
    mkHom f hf = AlgStructCat.ofHom ⟨f, fun {_} g ↦ isEmptyElim g, hf⟩ := rfl

/-- Pointwise evaluation of `RelStructureCat.mkHom`. -/
@[simp, grind =]
theorem mkHom_apply {Ω : ℕ → Type v} {A B : RelStructureCat.{u, v} Ω} (f : A → B)
    (hf : ∀ {n : ℕ} (ω : Ω n) (x : Fin n → A),
      Structure.RelMap (L := relational Ω) ω x → Structure.RelMap (L := relational Ω) ω (f ∘ x))
    (a : A) :
    (mkHom f hf).hom a = f a := rfl

/-- Coercion of a morphism in `RelStructureCat` agrees with its underlying homomorphism. -/
@[simp, grind =]
theorem coe_hom_apply {Ω : ℕ → Type v} {A B : RelStructureCat.{u, v} Ω}
    (f : A ⟶ B) (a : A) : f a = f.hom a := rfl

/-- Discrete relational structure functor `Type u ⥤ RelStructureCat.{u, v} Ω` (`False` rels). -/
@[expose] def discrete (Ω : ℕ → Type v) : Type u ⥤ RelStructureCat.{u, v} Ω where
  obj X := ofRel Ω X fun _ _ ↦ False
  map f := mkHom (fun x ↦ f x) fun _ _ h ↦ h.elim
  map_id _ := AlgStructCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := AlgStructCat.hom_ext fun _ ↦ rfl

/-- Object action of `RelStructureCat.discrete`. -/
theorem discrete_obj_def (Ω : ℕ → Type v) (X : Type u) :
    (discrete.{u, v} Ω).obj X = ofRel Ω X fun _ _ ↦ False := rfl

/-- Relation interpretation on `(discrete Ω).obj X` is `False`. -/
@[simp, grind =]
theorem discrete_relMap_iff (Ω : ℕ → Type v) (X : Type u) {n : ℕ} (ω : Ω n)
    (x : Fin n → (discrete.{u, v} Ω).obj X) :
    Structure.RelMap (L := relational Ω) ω x ↔ False := Iff.rfl

/-- Morphism action of `RelStructureCat.discrete`. -/
@[simp, grind =]
theorem discrete_map_apply (Ω : ℕ → Type v) {X Y : Type u} (f : X ⟶ Y) (x : X) :
    ((discrete.{u, v} Ω).map f).hom x = f x := rfl

/-- Indiscrete relational structure functor `Type u ⥤ RelStructureCat.{u, v} Ω` (`True` rels). -/
@[expose] def indiscrete (Ω : ℕ → Type v) : Type u ⥤ RelStructureCat.{u, v} Ω where
  obj X := ofRel Ω X fun _ _ ↦ True
  map f := mkHom (fun x ↦ f x) fun _ _ _ ↦ trivial
  map_id _ := AlgStructCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := AlgStructCat.hom_ext fun _ ↦ rfl

/-- Object action of `RelStructureCat.indiscrete`. -/
theorem indiscrete_obj_def (Ω : ℕ → Type v) (X : Type u) :
    (indiscrete.{u, v} Ω).obj X = ofRel Ω X fun _ _ ↦ True := rfl

/-- Relation interpretation on `(indiscrete Ω).obj X` is `True`. -/
@[simp, grind =]
theorem indiscrete_relMap_iff (Ω : ℕ → Type v) (X : Type u) {n : ℕ} (ω : Ω n)
    (x : Fin n → (indiscrete.{u, v} Ω).obj X) :
    Structure.RelMap (L := relational Ω) ω x ↔ True := Iff.rfl

/-- Morphism action of `RelStructureCat.indiscrete`. -/
@[simp, grind =]
theorem indiscrete_map_apply (Ω : ℕ → Type v) {X Y : Type u} (f : X ⟶ Y) (x : X) :
    ((indiscrete.{u, v} Ω).map f).hom x = f x := rfl

/-- Adjunction `discrete Ω ⊣ forget (RelStructureCat.{u, v} Ω)`. -/
@[expose] def discreteAdjunction (Ω : ℕ → Type v) :
    discrete.{u, v} Ω ⊣ forget (RelStructureCat.{u, v} Ω) :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := TypeCat.ofHom fun x ↦ f.hom x
          invFun g := mkHom (fun x ↦ g x) fun _ _ h ↦ h.elim
          left_inv _ := AlgStructCat.hom_ext fun _ ↦ rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := AlgStructCat.hom_ext fun _ ↦ rfl
      homEquiv_naturality_right _ _ := rfl }

/-- Adjunction `forget (RelStructureCat.{u, v} Ω) ⊣ indiscrete Ω`. -/
@[expose] def indiscreteAdjunction (Ω : ℕ → Type v) :
    forget (RelStructureCat.{u, v} Ω) ⊣ indiscrete.{u, v} Ω :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := mkHom (fun x ↦ f x) fun _ _ _ ↦ trivial
          invFun g := TypeCat.ofHom fun x ↦ g.hom x
          left_inv _ := rfl
          right_inv _ := AlgStructCat.hom_ext fun _ ↦ rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := AlgStructCat.hom_ext fun _ ↦ rfl }

/-- `forget (RelStructureCat.{u, v} Ω)` preserves limits of all sizes (right adjoint). -/
instance instPreservesLimitsOfSizeForget (Ω : ℕ → Type v) :
    PreservesLimitsOfSize.{w', w} (forget (RelStructureCat.{u, v} Ω)) :=
  Adjunction.rightAdjoint_preservesLimits (discreteAdjunction Ω)

/-- `forget (RelStructureCat.{u, v} Ω)` preserves colimits of all sizes (left adjoint). -/
instance instPreservesColimitsOfSizeForget (Ω : ℕ → Type v) :
    PreservesColimitsOfSize.{w', w} (forget (RelStructureCat.{u, v} Ω)) :=
  Adjunction.leftAdjoint_preservesColimits (indiscreteAdjunction Ω)

/-- `forget (RelStructureCat.{u, v} Ω)` preserves all `u`-small filtered colimits. -/
theorem preservesFilteredColimitsOfSize_forget (Ω : ℕ → Type v) :
    PreservesFilteredColimitsOfSize.{u, u} (forget (RelStructureCat.{u, v} Ω)) := inferInstance

end ConcreteAndAdjoints

section Colimits

variable {Ω : ℕ → Type v} {J : Type w} [Category.{w'} J] {F : J ⥤ RelStructureCat.{u, v} Ω}

/-- Construct an `IsColimit c` witness in `RelStructureCat` from `IsColimit` on underlying types
and tuple lifting. -/
@[expose] def isColimitOfForget (c : Cocone F)
    (hc : IsColimit ((forget (RelStructureCat.{u, v} Ω)).mapCocone c))
    (hrel : ∀ {n : ℕ} (ω : Ω n) (x : Fin n → c.pt),
      Structure.RelMap (L := relational Ω) ω x →
        ∃ (j : J) (y : Fin n → F.obj j),
          (∀ k, (c.ι.app j).hom (y k) = x k) ∧ Structure.RelMap (L := relational Ω) ω y) :
    IsColimit c where
  desc s :=
    let d : c.pt → s.pt := fun a ↦ hc.desc ((forget (RelStructureCat.{u, v} Ω)).mapCocone s) a
    mkHom d fun {_} ω x hx ↦ by
      obtain ⟨j, y, hyx, hy⟩ := hrel ω x hx
      have hcomp : d ∘ x = (s.ι.app j).hom ∘ y := funext fun k ↦ by
        simp only [Function.comp_apply, d, ← hyx k]
        exact ConcreteCategory.congr_hom (hc.fac ((forget _).mapCocone s) j) (y k)
      rw [hcomp]
      exact (s.ι.app j).hom.map_rel ω y hy
  fac s j := AlgStructCat.hom_ext fun a ↦
    ConcreteCategory.congr_hom (hc.fac ((forget _).mapCocone s) j) a
  uniq s m hm := AlgStructCat.hom_ext fun a ↦
    ConcreteCategory.congr_hom
      (hc.uniq ((forget _).mapCocone s) (TypeCat.ofHom m.hom) fun j ↦ by
        ext x; exact AlgStructCat.congr_hom (hm j) x) a

/-- Lift a cocone `c : Cocone (F ⋙ forget _)` to `F` using pushforward relations on `c.pt`. -/
@[expose] def coconeOfCoconeForget (c : Cocone (F ⋙ forget (RelStructureCat.{u, v} Ω))) :
    Cocone F where
  pt := ofRel Ω c.pt fun {n} ω x ↦
    ∃ (j : J) (y : Fin n → F.obj j),
      (∀ k, c.ι.app j (y k) = x k) ∧ Structure.RelMap (L := relational Ω) ω y
  ι :=
    { app j := mkHom (fun a ↦ c.ι.app j a) fun {_} _ y hy ↦ ⟨j, y, fun _ ↦ rfl, hy⟩
      naturality _ _ φ := AlgStructCat.hom_ext fun a ↦
        ConcreteCategory.congr_hom (c.ι.naturality φ) a }

/-- Carrier point of `coconeOfCoconeForget c` equals `c.pt`. -/
theorem coe_coconeOfCoconeForget_pt (c : Cocone (F ⋙ forget (RelStructureCat.{u, v} Ω))) :
    ((coconeOfCoconeForget c).pt : Type u) = c.pt := rfl

/-- Relations on `coconeOfCoconeForget c` are pushforwards along `c.ι`. -/
theorem coconeOfCoconeForget_relMap_iff (c : Cocone (F ⋙ forget (RelStructureCat.{u, v} Ω)))
    {n : ℕ} (ω : Ω n) (x : Fin n → (coconeOfCoconeForget c).pt) :
    Structure.RelMap (L := relational Ω) ω x ↔
      ∃ (j : J) (y : Fin n → F.obj j),
        (∀ k, c.ι.app j (y k) = x k) ∧ Structure.RelMap (L := relational Ω) ω y := Iff.rfl

/-- Component map of `coconeOfCoconeForget c` agrees with `c.ι.app j`. -/
@[grind =]
theorem coconeOfCoconeForget_ι_app_apply (c : Cocone (F ⋙ forget (RelStructureCat.{u, v} Ω)))
    (j : J) (a : F.obj j) : ((coconeOfCoconeForget c).ι.app j).hom a = c.ι.app j a := rfl

/-- If `c : Cocone (F ⋙ forget _)` is a colimit cocone in `Type u`, then
`coconeOfCoconeForget c` is a colimit cocone in `RelStructureCat.{u, v} Ω`. -/
@[expose] def isColimitCoconeOfForget (c : Cocone (F ⋙ forget (RelStructureCat.{u, v} Ω)))
    (hc : IsColimit c) : IsColimit (coconeOfCoconeForget c) :=
  isColimitOfForget (coconeOfCoconeForget c)
    (IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) fun _ ↦ rfl))
    fun {_} ω x hx ↦ (coconeOfCoconeForget_relMap_iff c ω x).mp hx

/-- Explicit colimit cocone on `F` built on `colimit (F ⋙ forget _)` with pushforward rels. -/
@[expose] noncomputable def colimitCocone (F : J ⥤ RelStructureCat.{u, v} Ω)
    [HasColimit (F ⋙ forget (RelStructureCat.{u, v} Ω))] : Cocone F :=
  coconeOfCoconeForget (colimit.cocone (F ⋙ forget (RelStructureCat.{u, v} Ω)))

/-- Definitional equality for `RelStructureCat.colimitCocone`. -/
theorem colimitCocone_def (F : J ⥤ RelStructureCat.{u, v} Ω)
    [HasColimit (F ⋙ forget (RelStructureCat.{u, v} Ω))] :
    colimitCocone F =
      coconeOfCoconeForget (colimit.cocone (F ⋙ forget (RelStructureCat.{u, v} Ω))) := rfl

/-- Relations on `(colimitCocone F).pt` are pushforwards along `colimit.ι (F ⋙ forget _)`. -/
theorem relMap_colimitCocone_iff (F : J ⥤ RelStructureCat.{u, v} Ω)
    [HasColimit (F ⋙ forget (RelStructureCat.{u, v} Ω))] {n : ℕ} (ω : Ω n)
    (x : Fin n → (colimitCocone F).pt) :
    Structure.RelMap (L := relational Ω) ω x ↔
      ∃ (j : J) (y : Fin n → F.obj j),
        (∀ k, colimit.ι (F ⋙ forget (RelStructureCat.{u, v} Ω)) j (y k) = x k) ∧
          Structure.RelMap (L := relational Ω) ω y := Iff.rfl

/-- `colimitCocone F` is a colimit cocone in `RelStructureCat.{u, v} Ω`. -/
@[expose] noncomputable def isColimitColimitCocone (F : J ⥤ RelStructureCat.{u, v} Ω)
    [HasColimit (F ⋙ forget (RelStructureCat.{u, v} Ω))] : IsColimit (colimitCocone F) :=
  isColimitCoconeOfForget _ (colimit.isColimit _)

/-- `RelStructureCat.{u, v} Ω` has all colimits of size `{w', w}` whenever `UnivLE.{w, u}`
holds (in particular all `{u, u}`-small and finite colimits). -/
instance instHasColimitsOfSize [UnivLE.{w, u}] :
    HasColimitsOfSize.{w', w} (RelStructureCat.{u, v} Ω) where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun F ↦ ⟨⟨⟨colimitCocone F, isColimitColimitCocone F⟩⟩⟩ }

/-- Characterization of relations on any colimit cocone `c` in `RelStructureCat.{u, v} Ω`. -/
theorem relMap_of_isColimit {c : Cocone F} (hc : IsColimit c) {n : ℕ} (ω : Ω n)
    (x : Fin n → c.pt) :
    Structure.RelMap (L := relational Ω) ω x ↔
      ∃ (j : J) (y : Fin n → F.obj j),
        (∀ k, (c.ι.app j).hom (y k) = x k) ∧ Structure.RelMap (L := relational Ω) ω y := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let c' := coconeOfCoconeForget ((forget (RelStructureCat.{u, v} Ω)).mapCocone c)
    let m : c.pt ⟶ c'.pt := hc.desc c'
    let mEnd : ((forget (RelStructureCat.{u, v} Ω)).mapCocone c).pt ⟶
        ((forget (RelStructureCat.{u, v} Ω)).mapCocone c).pt := TypeCat.ofHom fun a : c.pt ↦ m.hom a
    have hm_id : mEnd = 𝟙 _ := by
      refine (isColimitOfPreserves (forget (RelStructureCat.{u, v} Ω)) hc).hom_ext fun j ↦ ?_
      ext x
      exact AlgStructCat.congr_hom (hc.fac c' j) x
    have hm_apply (a : c.pt) : m.hom a = a := ConcreteCategory.congr_hom hm_id a
    obtain ⟨j, y, hyx, hy⟩ := (coconeOfCoconeForget_relMap_iff _ ω (m.hom ∘ x)).mp
      (m.hom.map_rel ω x hx)
    exact ⟨j, y, fun k ↦ (hyx k).trans (hm_apply (x k)), hy⟩
  · rintro ⟨j, y, hyx, hy⟩
    have hcomp : x = (c.ι.app j).hom ∘ y := funext fun k ↦ (hyx k).symm
    rw [hcomp]
    exact (c.ι.app j).hom.map_rel ω y hy

/-- Characterization of relations on `colimit F` in `RelStructureCat.{u, v} Ω`. -/
theorem relMap_colimit_iff [HasColimit F] {n : ℕ} (ω : Ω n)
    (x : Fin n → (colimit F : RelStructureCat.{u, v} Ω)) :
    Structure.RelMap (L := relational Ω) ω x ↔
      ∃ (j : J) (y : Fin n → F.obj j),
        (∀ k, (colimit.ι F j).hom (y k) = x k) ∧ Structure.RelMap (L := relational Ω) ω y :=
  relMap_of_isColimit (colimit.isColimit F) ω x

end Colimits

section Morphisms

variable {Ω : ℕ → Type v}

/-- A morphism in `RelStructureCat.{u, v} Ω` is a monomorphism iff its map is injective. -/
theorem mono_iff_injective {A B : RelStructureCat.{u, v} Ω} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f.hom :=
  ConcreteCategory.mono_iff_injective_of_preservesPullback f

/-- `forget (RelStructureCat.{u, v} Ω)` preserves monomorphisms. -/
instance instPreservesMonomorphismsForget (Ω : ℕ → Type v) :
    (forget (RelStructureCat.{u, v} Ω)).PreservesMonomorphisms where
  preserves f _ :=
    (ConcreteCategory.mono_iff_injective_of_preservesPullback
      ((forget (RelStructureCat.{u, v} Ω)).map f)).mpr ((mono_iff_injective f).mp inferInstance)

/-- A morphism in `RelStructureCat.{u, v} Ω` is an epimorphism iff its map is surjective. -/
theorem epi_iff_surjective {A B : RelStructureCat.{u, v} Ω} (f : A ⟶ B) :
    Epi f ↔ Function.Surjective f.hom :=
  ConcreteCategory.epi_iff_surjective_of_preservesPushout f

/-- `forget (RelStructureCat.{u, v} Ω)` preserves epimorphisms. -/
instance instPreservesEpimorphismsForget (Ω : ℕ → Type v) :
    (forget (RelStructureCat.{u, v} Ω)).PreservesEpimorphisms where
  preserves f _ :=
    (ConcreteCategory.epi_iff_surjective_of_preservesPushout
      ((forget (RelStructureCat.{u, v} Ω)).map f)).mpr ((epi_iff_surjective f).mp inferInstance)

/-- A morphism `e : A ⟶ B` in `RelStructureCat.{u, v} Ω` is a strong epimorphism iff `e.hom` is
surjective and every related tuple in `B` lifts to a related tuple in `A` along `e.hom`. -/
theorem strongEpi_iff_surjective_and_relMap {A B : RelStructureCat.{u, v} Ω} (e : A ⟶ B) :
    StrongEpi e ↔ Function.Surjective e.hom ∧
      ∀ {n : ℕ} (ω : Ω n) (y : Fin n → B), Structure.RelMap (L := relational Ω) ω y →
        ∃ x : Fin n → A, Structure.RelMap (L := relational Ω) ω x ∧ ∀ k, e.hom (x k) = y k := by
  classical
  refine ⟨fun he ↦ ?_, fun ⟨he_surj, he_rel⟩ ↦ ?_⟩
  · -- Step 1 (`StrongEpi` ⇒ surjective and relation-lifting): factor `𝟙 B` against the image
    -- structure `(B, e_* Ω_A)` via `e ≫ id`.
    have : Epi e := he.epi
    refine ⟨(epi_iff_surjective e).mp inferInstance, fun {n} ω y hy ↦ ?_⟩
    let X : RelStructureCat.{u, v} Ω := ofRel Ω B fun {m} r w ↦
      ∃ x : Fin m → A, Structure.RelMap (L := relational Ω) r x ∧ ∀ k, e.hom (x k) = w k
    let u : A ⟶ X := mkHom (fun a ↦ e.hom a) fun {_} r x hx ↦ ⟨x, hx, fun _ ↦ rfl⟩
    let z : X ⟶ B := mkHom id fun {_} r w ⟨x, hx, hxw⟩ ↦ by
      have hw : (fun k ↦ (id (w k) : B)) = e.hom ∘ x := funext fun k ↦ (hxw k).symm
      change Structure.RelMap (L := relational Ω) r (fun k ↦ (id (w k) : B))
      rw [hw]
      exact e.hom.map_rel r x hx
    have : Mono z := (mono_iff_injective z).mpr Function.injective_id
    have sq : CommSq u e z (𝟙 B) := ⟨AlgStructCat.hom_ext fun _ ↦ rfl⟩
    have hl : (sq.lift ≫ z).hom = (𝟙 B : B ⟶ B).hom := congrArg AlgStructCat.Hom.hom sq.fac_right
    have hl_apply (b : B) : sq.lift.hom b = b := DFunLike.congr_fun hl b
    have hrelX := sq.lift.hom.map_rel ω y hy
    have hcomp : (sq.lift.hom ∘ y) = y := funext fun k ↦ hl_apply (y k)
    rw [hcomp] at hrelX
    exact (relMap_ofRel Ω B _ ω y).mp hrelX
  · -- Step 2 (surjective and relation-lifting ⇒ `StrongEpi`): lift against any `Mono z` via
    -- a right inverse on carriers.
    have : Epi e := (epi_iff_surjective e).mpr he_surj
    refine StrongEpi.mk' fun X Y z hz u v sq ↦ ?_
    have hz_inj : Function.Injective z.hom := (mono_iff_injective z).mp hz
    let lFun : B → X := fun b ↦ u.hom (he_surj b).choose
    have hl_e (a : A) : lFun (e.hom a) = u.hom a := by
      apply hz_inj
      have h1 : z.hom (lFun (e.hom a)) = v.hom (e.hom ((he_surj (e.hom a)).choose)) :=
        AlgStructCat.congr_hom sq.w _
      have h2 : v.hom (e.hom ((he_surj (e.hom a)).choose)) = v.hom (e.hom a) :=
        congrArg v.hom (he_surj (e.hom a)).choose_spec
      exact h1.trans (h2.trans (AlgStructCat.congr_hom sq.w a).symm)
    let l : B ⟶ X := mkHom lFun fun {n} ω y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := he_rel ω y hy
      have hcomp : lFun ∘ y = u.hom ∘ x := funext fun k ↦ by
        simp only [Function.comp_apply, ← hxy k, hl_e]
      change Structure.RelMap (L := relational Ω) ω (lFun ∘ y)
      rw [hcomp]
      exact u.hom.map_rel ω x hx
    exact CommSq.HasLift.mk'
      ⟨l, AlgStructCat.hom_ext fun a ↦ hl_e a,
        AlgStructCat.hom_ext fun b ↦
          (AlgStructCat.congr_hom sq.w _).trans (congrArg v.hom (he_surj b).choose_spec)⟩

end Morphisms

section PresentableAndGenerators

variable {Ω : ℕ → Type v}

/-- Empty-relations singleton generator `pointObj Ω` on `PUnit.{u + 1}`. -/
@[expose] def pointObj (Ω : ℕ → Type v) : RelStructureCat.{u, v} Ω :=
  ofRel Ω PUnit.{u + 1} fun _ _ ↦ False

/-- Definitional equality for `RelStructureCat.pointObj`. -/
theorem pointObj_def (Ω : ℕ → Type v) :
    pointObj.{u, v} Ω = ofRel Ω PUnit.{u + 1} fun _ _ ↦ False := rfl

/-- Underlying carrier type of `RelStructureCat.pointObj Ω` is `PUnit.{u + 1}`. -/
theorem coe_pointObj (Ω : ℕ → Type v) : (pointObj.{u, v} Ω : Type u) = PUnit.{u + 1} := rfl

/-- Every relation on `RelStructureCat.pointObj Ω` is `False`. -/
@[simp, grind =]
theorem pointObj_relMap_iff (Ω : ℕ → Type v) {n : ℕ} (r : Ω n)
    (x : Fin n → pointObj.{u, v} Ω) :
    Structure.RelMap (L := relational Ω) r x ↔ False := Iff.rfl

/-- Canonical morphism `pointObj Ω ⟶ A` picking out an element `a : A`. -/
@[expose] def pointObjHom {A : RelStructureCat.{u, v} Ω} (a : A) : pointObj.{u, v} Ω ⟶ A :=
  mkHom (fun _ ↦ a) fun _ _ h ↦ ((pointObj_relMap_iff Ω _ _).mp h).elim

/-- Definitional equality for `RelStructureCat.pointObjHom`. -/
theorem pointObjHom_def {A : RelStructureCat.{u, v} Ω} (a : A) :
    pointObjHom a =
      mkHom (fun _ ↦ a) (fun _ _ h ↦ ((pointObj_relMap_iff Ω _ _).mp h).elim) := rfl

/-- Evaluation of `RelStructureCat.pointObjHom`. -/
@[simp, grind =]
theorem pointObjHom_apply {A : RelStructureCat.{u, v} Ω} (a : A) (x : PUnit.{u + 1}) :
    (pointObjHom a).hom x = a := rfl

/-- Equivalence `(pointObj Ω ⟶ A) ≃ A`. -/
@[expose] def pointObjHomEquiv (A : RelStructureCat.{u, v} Ω) : (pointObj.{u, v} Ω ⟶ A) ≃ A where
  toFun f := f.hom PUnit.unit
  invFun a := pointObjHom a
  left_inv _ := AlgStructCat.hom_ext fun _ ↦ rfl
  right_inv _ := rfl

/-- Evaluation of `pointObjHomEquiv`. -/
@[simp, grind =]
theorem pointObjHomEquiv_apply {A : RelStructureCat.{u, v} Ω} (f : pointObj.{u, v} Ω ⟶ A) :
    pointObjHomEquiv A f = f.hom PUnit.unit := rfl

/-- Inverse evaluation of `pointObjHomEquiv`. -/
@[simp, grind =]
theorem pointObjHomEquiv_symm_apply {A : RelStructureCat.{u, v} Ω} (a : A) :
    (pointObjHomEquiv A).symm a = pointObjHom a := rfl

/-- Single-tuple atomic generator `relGenObj Ω ω` on `ULift.{u} (Fin n)` with a single true tuple
`(ULift.up 0, ..., ULift.up (n - 1))` for `ω : Ω n`. -/
@[expose] def relGenObj (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) : RelStructureCat.{u, v} Ω :=
  ofRel Ω (ULift.{u} (Fin n)) fun {m} r x ↦
    ∃ h : m = n, h ▸ r = ω ∧ ∀ k : Fin n, x (Fin.cast h.symm k) = ULift.up k

/-- Definitional equality for `RelStructureCat.relGenObj`. -/
theorem relGenObj_def (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) :
    relGenObj.{u, v} Ω ω =
      ofRel Ω (ULift.{u} (Fin n)) fun {m} r x ↦
        ∃ h : m = n, h ▸ r = ω ∧ ∀ k : Fin n, x (Fin.cast h.symm k) = ULift.up k := rfl

/-- Underlying carrier type of `RelStructureCat.relGenObj Ω ω` is `ULift.{u} (Fin n)`. -/
theorem coe_relGenObj (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) :
    (relGenObj.{u, v} Ω ω : Type u) = ULift.{u} (Fin n) := rfl

/-- Relation characterization in `RelStructureCat.relGenObj Ω ω` across arbitrary arity `m`. -/
theorem relGenObj_relMap_iff (Ω : ℕ → Type v) {n m : ℕ} (ω : Ω n) (r : Ω m)
    (x : Fin m → relGenObj.{u, v} Ω ω) :
    Structure.RelMap (L := relational Ω) r x ↔
      ∃ h : m = n, h ▸ r = ω ∧ ∀ k : Fin n, x (Fin.cast h.symm k) = ULift.up k := Iff.rfl

/-- Relation characterization in `RelStructureCat.relGenObj Ω ω` at the matching arity `n`. -/
@[simp, grind =]
theorem relGenObj_relMap_self_iff (Ω : ℕ → Type v) {n : ℕ} (ω r : Ω n)
    (x : Fin n → relGenObj.{u, v} Ω ω) :
    Structure.RelMap (L := relational Ω) r x ↔ r = ω ∧ x = fun k ↦ ULift.up k := by
  constructor
  · rintro ⟨h, hr, hx⟩
    cases h
    exact ⟨hr, funext hx⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Helper lemma: `relGenHom` preserves all relations. -/
theorem relGenHom_map_rel (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) {A : RelStructureCat.{u, v} Ω}
    (y : Fin n → A) (hy : Structure.RelMap (L := relational Ω) ω y) {m : ℕ} (r : Ω m)
    (x : Fin m → relGenObj.{u, v} Ω ω) (hrx : Structure.RelMap (L := relational Ω) r x) :
    Structure.RelMap (L := relational Ω) r ((fun a : ULift.{u} (Fin n) ↦ y a.down) ∘ x) := by
  obtain ⟨h, _, _⟩ := (relGenObj_relMap_iff Ω ω r x).mp hrx
  cases h
  obtain ⟨rfl, hx'⟩ := (relGenObj_relMap_self_iff Ω ω r x).mp hrx
  have hcomp : (fun a ↦ y (x a).down) = y := funext fun k ↦ by
    have hk : (x k : ULift.{u} (Fin n)) = ULift.up k := congrFun hx' k
    rw [hk]
  change Structure.RelMap (L := relational Ω) r (fun a ↦ y (x a).down)
  rw [hcomp]
  exact hy

/-- Canonical morphism `relGenObj Ω ω ⟶ A` corresponding to a related tuple `y : Fin n → A`. -/
@[expose] def relGenHom (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) {A : RelStructureCat.{u, v} Ω}
    (y : Fin n → A) (hy : Structure.RelMap (L := relational Ω) ω y) :
    relGenObj.{u, v} Ω ω ⟶ A :=
  mkHom (fun a : ULift.{u} (Fin n) ↦ y a.down) (relGenHom_map_rel Ω ω y hy)

/-- Definitional equality for `RelStructureCat.relGenHom`. -/
theorem relGenHom_def (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) {A : RelStructureCat.{u, v} Ω}
    (y : Fin n → A) (hy : Structure.RelMap (L := relational Ω) ω y) :
    relGenHom Ω ω y hy =
      mkHom (fun a : ULift.{u} (Fin n) ↦ y a.down) (relGenHom_map_rel Ω ω y hy) := rfl

/-- Pointwise evaluation of `RelStructureCat.relGenHom`. -/
@[simp, grind =]
theorem relGenHom_apply (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) {A : RelStructureCat.{u, v} Ω}
    (y : Fin n → A) (hy : Structure.RelMap (L := relational Ω) ω y) (a : ULift.{u} (Fin n)) :
    (relGenHom Ω ω y hy).hom a = y a.down := rfl

/-- Equivalence `(relGenObj Ω ω ⟶ A) ≃ { y : Fin n → A // Structure.RelMap ω y }`. -/
@[expose] def relGenHomEquiv (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) (A : RelStructureCat.{u, v} Ω) :
    (relGenObj.{u, v} Ω ω ⟶ A) ≃
      { y : Fin n → A // Structure.RelMap (L := relational Ω) ω y } where
  toFun f := ⟨fun k ↦ f.hom (ULift.up k),
    f.hom.map_rel ω (fun k ↦ ULift.up k) ((relGenObj_relMap_self_iff Ω ω ω _).2 ⟨rfl, rfl⟩)⟩
  invFun y := relGenHom Ω ω y.1 y.2
  left_inv _ := AlgStructCat.hom_ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- Evaluation of `relGenHomEquiv`. -/
@[simp, grind =]
theorem relGenHomEquiv_apply (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) (A : RelStructureCat.{u, v} Ω)
    (f : relGenObj.{u, v} Ω ω ⟶ A) (k : Fin n) :
    (relGenHomEquiv Ω ω A f).1 k = f.hom (ULift.up k) := rfl

/-- Inverse evaluation of `relGenHomEquiv`. -/
@[simp, grind =]
theorem relGenHomEquiv_symm_apply (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) (A : RelStructureCat.{u, v} Ω)
    (y : { y : Fin n → A // Structure.RelMap (L := relational Ω) ω y }) :
    (relGenHomEquiv Ω ω A).symm y = relGenHom Ω ω y.1 y.2 := rfl

/-- `RelStructureCat.pointObj Ω` is finitely presentable in `RelStructureCat.{u, v} Ω`. -/
instance instIsFinitelyPresentablePointObj (Ω : ℕ → Type v) :
    IsFinitelyPresentable.{u} (pointObj.{u, v} Ω) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  have hcForget := isColimitOfPreserves (forget (RelStructureCat.{u, v} Ω)) hc
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hcForget (g.hom PUnit.unit)
    exact ⟨j, pointObjHom y, AlgStructCat.hom_ext fun _ ↦ hy⟩
  · obtain ⟨k, a, ha⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcForget
      (f₁.hom PUnit.unit) (f₂.hom PUnit.unit)).1 (AlgStructCat.congr_hom hf PUnit.unit)
    exact ⟨k, a, AlgStructCat.hom_ext fun _ ↦ ha⟩

/-- `RelStructureCat.relGenObj Ω ω` is finitely presentable in `RelStructureCat.{u, v} Ω`. -/
instance instIsFinitelyPresentableRelGenObj (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) :
    IsFinitelyPresentable.{u} (relGenObj.{u, v} Ω ω) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  have hcForget := isColimitOfPreserves (forget (RelStructureCat.{u, v} Ω)) hc
  have _ : IsFinitelyPresentable.{u} (ULift.{u} (Fin n)) :=
    HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · have hg : Structure.RelMap (L := relational Ω) ω (fun k : Fin n ↦ g.hom (ULift.up k)) :=
      g.hom.map_rel ω (fun k ↦ ULift.up k) ((relGenObj_relMap_self_iff Ω ω ω _).2 ⟨rfl, rfl⟩)
    obtain ⟨j, y, hyx, hy⟩ := (relMap_of_isColimit hc ω _).mp hg
    exact ⟨j, relGenHom Ω ω y hy, AlgStructCat.hom_ext fun a ↦ hyx a.down⟩
  · obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u}
      hcForget (TypeCat.ofHom fun a : ULift.{u} (Fin n) ↦ f₁.hom a)
      (TypeCat.ofHom fun a : ULift.{u} (Fin n) ↦ f₂.hom a)
      (by ext a; exact AlgStructCat.congr_hom hf a)
    exact ⟨k, a, AlgStructCat.hom_ext fun a ↦ ConcreteCategory.congr_hom ha a⟩

/-- Canonical generator class of `RelStructureCat.{u, v} Ω` consisting of `pointObj Ω` and all
single-tuple objects `relGenObj Ω ω`. -/
@[expose] def generatorProp (Ω : ℕ → Type v) : ObjectProperty (RelStructureCat.{u, v} Ω) :=
  ObjectProperty.singleton (pointObj.{u, v} Ω) ⊔
    ObjectProperty.ofObj (fun p : Σ n : ℕ, Ω n ↦ relGenObj.{u, v} Ω p.2)

/-- Definitional equality for `RelStructureCat.generatorProp`. -/
theorem generatorProp_def (Ω : ℕ → Type v) :
    generatorProp.{u, v} Ω =
      ObjectProperty.singleton (pointObj.{u, v} Ω) ⊔
        ObjectProperty.ofObj (fun p : Σ n : ℕ, Ω n ↦ relGenObj.{u, v} Ω p.2) := rfl

/-- `pointObj Ω` belongs to `generatorProp Ω`. -/
@[simp] theorem generatorProp_pointObj (Ω : ℕ → Type v) :
    generatorProp.{u, v} Ω (pointObj.{u, v} Ω) :=
  Or.inl ((ObjectProperty.singleton_iff _ _).mpr rfl)

/-- Every `relGenObj Ω ω` belongs to `generatorProp Ω`. -/
@[simp] theorem generatorProp_relGenObj (Ω : ℕ → Type v) {n : ℕ} (ω : Ω n) :
    generatorProp.{u, v} Ω (relGenObj.{u, v} Ω ω) :=
  Or.inr ((ObjectProperty.ofObj_iff _ _).mpr ⟨⟨n, ω⟩, rfl⟩)

/-- Every object satisfying `generatorProp Ω` is finitely presentable. -/
theorem generatorProp_le_isFinitelyPresentable (Ω : ℕ → Type v) :
    generatorProp.{u, v} Ω ≤
      ObjectProperty.isFinitelyPresentable.{u} (RelStructureCat.{u, v} Ω) := by
  rintro _ (h | ⟨⟨n, ω⟩⟩)
  · rw [← (ObjectProperty.singleton_iff _ _).mp h]; exact instIsFinitelyPresentablePointObj Ω
  · exact instIsFinitelyPresentableRelGenObj Ω ω

/-- `generatorProp Ω` is a strong generator of `RelStructureCat.{u, v} Ω`. -/
theorem isStrongGenerator_generatorProp (Ω : ℕ → Type v) :
    (generatorProp.{u, v} Ω).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g hfg ↦ AlgStructCat.hom_ext fun x ↦ ?_, fun X Y i hiMono hiSurj ↦ ?_⟩
  · exact AlgStructCat.congr_hom (hfg _ (generatorProp_pointObj Ω) (pointObjHom x)) PUnit.unit
  · have hi_inj : Function.Injective i.hom := (mono_iff_injective i).mp hiMono
    have hi_surj : Function.Surjective i.hom := fun y ↦ by
      obtain ⟨f, hf⟩ := hiSurj _ (generatorProp_pointObj Ω) (pointObjHom y)
      exact ⟨f.hom PUnit.unit, AlgStructCat.congr_hom hf PUnit.unit⟩
    let e : X ≃[relational Ω] Y :=
      { toEquiv := Equiv.ofBijective i.hom ⟨hi_inj, hi_surj⟩
        map_fun' := i.hom.map_fun
        map_rel' := fun {n} ω x ↦ by
          refine ⟨fun hx ↦ ?_, fun hx ↦ i.hom.map_rel ω x hx⟩
          obtain ⟨f, hf⟩ := hiSurj _ (generatorProp_relGenObj Ω ω) (relGenHom Ω ω (i.hom ∘ x) hx)
          have hfx (k : Fin n) : f.hom (ULift.up k) = x k :=
            hi_inj (AlgStructCat.congr_hom hf (ULift.up k))
          have hcomp : (fun k ↦ f.hom (ULift.up k)) = x := funext hfx
          have hrel := f.hom.map_rel ω (fun k ↦ ULift.up k)
            ((relGenObj_relMap_self_iff Ω ω ω _).2 ⟨rfl, rfl⟩)
          change Structure.RelMap (L := relational Ω) ω (fun k ↦ f.hom (ULift.up k)) at hrel
          rwa [hcomp] at hrel }
    exact ⟨⟨AlgStructCat.ofHom e.symm.toHom,
      AlgStructCat.hom_ext fun x ↦ e.symm_apply_apply x,
      AlgStructCat.hom_ext fun y ↦ e.apply_symm_apply y⟩⟩

/-- When `Σ n, Ω n` is `u`-small, `generatorProp Ω` is `u`-small. -/
instance instSmallGeneratorProp (Ω : ℕ → Type v) [Small.{u} (Σ n, Ω n)] :
    ObjectProperty.Small.{u} (generatorProp.{u, v} Ω) := by
  dsimp only [generatorProp]; infer_instance

/-- When `Σ n, Ω n` is `u`-small (e.g. `Ω : ℕ → Type u` or `Ω : ℕ → Type 0`),
`RelStructureCat.{u, v} Ω` is locally finitely presentable. -/
instance instIsLocallyFinitelyPresentable (Ω : ℕ → Type v) [Small.{u} (Σ n, Ω n)] :
    IsLocallyFinitelyPresentable.{u} (RelStructureCat.{u, v} Ω) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  dsimp only [IsLocallyFinitelyPresentable]
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  exact ⟨generatorProp.{u, v} Ω, inferInstance, isStrongGenerator_generatorProp Ω,
    generatorProp_le_isFinitelyPresentable Ω⟩

end PresentableAndGenerators

section FinitelyPresentableCharacterization

variable {Ω : ℕ → Type v}

/-- Every relational structure with finite carrier and finitely many true relation tuples is
finitely presentable in `RelStructureCat.{u, v} Ω`. -/
theorem isFinitelyPresentable_of_finite {A : RelStructureCat.{u, v} Ω} (hA : Finite A)
    (hRel : Finite
      (Σ (n : ℕ) (ω : Ω n), { x : Fin n → A // Structure.RelMap (L := relational Ω) ω x })) :
    IsFinitelyPresentable.{u} A := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine IsCardinalPresentable.mk fun J _ _ F c hc ↦ ?_
  have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
  have hcForget := isColimitOfPreserves (forget (RelStructureCat.{u, v} Ω)) hc
  have _ : IsFinitelyPresentable.{u} (A : Type u) :=
    HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff _).2 hA)
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · -- Step 1: factor the underlying carrier map `g.hom : A → c.pt` through some stage `j₀`.
    obtain ⟨j₀, f₀, hf₀⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (X := (A : Type u))
      hcForget (TypeCat.ofHom fun a ↦ g.hom a)
    let E := Σ (n : ℕ) (ω : Ω n), { x : Fin n → A // Structure.RelMap (L := relational Ω) ω x }
    have hE_lt : HasCardinalLT E Cardinal.aleph0.{u} := (hasCardinalLT_aleph0_iff E).2 hRel
    -- Step 2: lift each true relation tuple `e : E` and equalize it with `f₀ ∘ e.2.2.1` at `k e`.
    have htuple (e : E) :
        ∃ (k : J) (u : j₀ ⟶ k) (v : J) (w : v ⟶ k) (y : Fin e.1 → F.obj v),
          Structure.RelMap (L := relational Ω) e.2.1 y ∧
            (∀ i, (F.map u).hom (f₀ (e.2.2.1 i)) = (F.map w).hom (y i)) := by
      have hge := g.hom.map_rel e.2.1 e.2.2.1 e.2.2.2
      obtain ⟨j_e, y_e, hy_eq, hy_rel⟩ := (relMap_of_isColimit hc e.2.1 _).mp hge
      have _ : IsFinitelyPresentable.{u} (ULift.{u} (Fin e.1)) :=
        HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff _).2 inferInstance)
      let p₁ : ULift.{u} (Fin e.1) ⟶ (forget (RelStructureCat.{u, v} Ω)).obj (F.obj j₀) :=
        TypeCat.ofHom fun i : ULift.{u} (Fin e.1) ↦ f₀ (e.2.2.1 i.down)
      let p₂ : ULift.{u} (Fin e.1) ⟶ (forget (RelStructureCat.{u, v} Ω)).obj (F.obj j_e) :=
        TypeCat.ofHom fun i : ULift.{u} (Fin e.1) ↦ y_e i.down
      have hp : p₁ ≫ (forget (RelStructureCat.{u, v} Ω)).map (c.ι.app j₀) =
          p₂ ≫ (forget (RelStructureCat.{u, v} Ω)).map (c.ι.app j_e) := by
        ext ⟨i⟩
        exact (ConcreteCategory.congr_hom hf₀ (e.2.2.1 i)).trans (hy_eq i).symm
      obtain ⟨k, u, w, huw⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hcForget p₁ p₂ hp
      exact ⟨k, u, j_e, w, y_e, hy_rel,
        fun i : Fin e.1 ↦ ConcreteCategory.congr_hom (CC := fun X ↦ X) huw (ULift.up i)⟩
    choose k u v w y hy_rel hy_eq using htuple
    -- Step 3: synchronize all `< ℵ₀` morphisms `u e` into a common stage `m` via `wideSpan`.
    obtain ⟨m, a, b, hab⟩ := IsCardinalFiltered.wideSpan u hE_lt
    let fFun : A → F.obj m := fun x ↦ (F.map b).hom (f₀ x)
    refine ⟨m, mkHom fFun fun {n} ω x hx ↦ ?_, AlgStructCat.hom_ext fun x ↦ ?_⟩
    · let e : E := ⟨n, ω, ⟨x, hx⟩⟩
      have hfa : fFun ∘ x = (F.map (a e)).hom ∘ ((F.map (w e)).hom ∘ y e) := funext fun i ↦ by
        calc (F.map b).hom (f₀ (x i))
            = (F.map (u e ≫ a e)).hom (f₀ (x i)) := by rw [hab e]
          _ = (F.map (a e)).hom ((F.map (u e)).hom (f₀ (x i))) := by simp
          _ = (F.map (a e)).hom ((F.map (w e)).hom (y e i)) :=
              congrArg (F.map (a e)).hom (hy_eq e i)
      change Structure.RelMap (L := relational Ω) ω (fFun ∘ x)
      rw [hfa]
      exact (F.map (a e)).hom.map_rel ω _ ((F.map (w e)).hom.map_rel ω (y e) (hy_rel e))
    · change ((c.ι.app m).hom ((F.map b).hom (f₀ x))) = g.hom x
      have hwm := AlgStructCat.congr_hom (c.w b) (f₀ x)
      exact hwm.trans (ConcreteCategory.congr_hom hf₀ x)
  · obtain ⟨k, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{u}
      hcForget (TypeCat.ofHom fun x : A ↦ f₁.hom x) (TypeCat.ofHom fun x : A ↦ f₂.hom x)
      (by ext x; exact AlgStructCat.congr_hom hf x)
    exact ⟨k, a, AlgStructCat.hom_ext fun x ↦ ConcreteCategory.congr_hom ha x⟩

/-- Every finitely presentable object in `RelStructureCat.{u, v} Ω` has a finite carrier. -/
theorem finite_of_isFinitelyPresentable {A : RelStructureCat.{u, v} Ω}
    (hfp : IsFinitelyPresentable.{u} A) : Finite A := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let J := HasCardinalLT.Set (A : Type u) Cardinal.aleph0.{u}
  let D : J ⥤ RelStructureCat.{u, v} Ω :=
    { obj S := ofRel Ω S.1 fun {_} ω x ↦ Structure.RelMap (L := relational Ω) ω (fun k ↦ (x k).1)
      map {S₁ S₂} h := mkHom (Set.inclusion (leOfHom h)) fun {_} _ _ hx ↦ hx
      map_id _ := AlgStructCat.hom_ext fun _ ↦ rfl
      map_comp _ _ := AlgStructCat.hom_ext fun _ ↦ rfl }
  let c : Cocone D :=
    { pt := A
      ι := { app S := mkHom Subtype.val fun {_} _ _ hx ↦ hx
             naturality _ _ _ := AlgStructCat.hom_ext fun _ ↦ rfl } }
  have hcForget : IsColimit ((forget (RelStructureCat.{u, v} Ω)).mapCocone c) :=
    HasCardinalLT.Set.isColimitCocone (A : Type u) Cardinal.aleph0.{u} le_rfl
  have hc := isColimitOfForget c hcForget fun {n} ω y hy ↦
    ⟨⟨Set.range y, hasCardinalLT_of_finite _ _ le_rfl⟩,
      fun k ↦ ⟨y k, Set.mem_range_self k⟩, fun _ ↦ rfl, hy⟩
  obtain ⟨S, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 A)
  have hf_inj : Function.Injective (fun x : A ↦ (f.hom x : S.1)) := fun x₁ x₂ hx ↦ by
    have h1 : (f.hom x₁).1 = x₁ := AlgStructCat.congr_hom hf x₁
    have h2 : (f.hom x₂).1 = x₂ := AlgStructCat.congr_hom hf x₂
    rw [← h1, ← h2, congrArg Subtype.val hx]
  have _ : Finite S.1 := (hasCardinalLT_aleph0_iff S.1).mp S.2
  let g : A → S.1 := fun x ↦ ⟨(f.hom x).1, (f.hom x).2⟩
  exact Finite.of_injective g fun _ _ hx ↦ hf_inj (Subtype.ext (congrArg Subtype.val hx))

/-- Every finitely presentable object in `RelStructureCat.{u, v} Ω` (when `Σ n, Ω n` is
`u`-small) has finitely many true relation tuples across all arities and relation symbols. -/
theorem finite_relTuples_of_isFinitelyPresentable [Small.{u} (Σ n, Ω n)]
    {A : RelStructureCat.{u, v} Ω} (hfp : IsFinitelyPresentable.{u} A) :
    Finite
      (Σ (n : ℕ) (ω : Ω n), { x : Fin n → A // Structure.RelMap (L := relational Ω) ω x }) := by
  let _ : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hA : Finite A := finite_of_isFinitelyPresentable hfp
  let E := Σ (n : ℕ) (ω : Ω n), { x : Fin n → A // Structure.RelMap (L := relational Ω) ω x }
  let _ : Small.{u} (A : Type u) := small_self (A : Type u)
  let _ : Small.{u} E :=
    small_map (⟨fun q ↦ ⟨⟨q.1, q.2.1⟩, q.2.2⟩, fun q ↦ ⟨q.1.1, q.1.2, q.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      E ≃ Σ p : (Σ n : ℕ, Ω n), { x : Fin p.1 → A // Structure.RelMap (L := relational Ω) p.2 x })
  let eqSh := equivShrink.{u} E
  let J := HasCardinalLT.Set (Shrink.{u} E) Cardinal.aleph0.{u}
  let D : J ⥤ RelStructureCat.{u, v} Ω :=
    { obj S := ofRel Ω A fun {n} ω x ↦
        ∃ hx : Structure.RelMap (L := relational Ω) ω x, eqSh ⟨n, ω, ⟨x, hx⟩⟩ ∈ S.1
      map {S₁ S₂} h := mkHom id fun {_} _ _ ⟨hx, hmem⟩ ↦ ⟨hx, leOfHom h hmem⟩
      map_id _ := AlgStructCat.hom_ext fun _ ↦ rfl
      map_comp _ _ := AlgStructCat.hom_ext fun _ ↦ rfl }
  let c : Cocone D :=
    { pt := A
      ι := { app S := mkHom id fun {_} _ _ ⟨hx, _⟩ ↦ hx
             naturality _ _ _ := AlgStructCat.hom_ext fun _ ↦ rfl } }
  have hcForget : IsColimit ((forget (RelStructureCat.{u, v} Ω)).mapCocone c) :=
    Types.FilteredColimit.isColimitOf' _ _
      (fun a ↦ ⟨⟨∅, hasCardinalLT_of_finite _ _ le_rfl⟩, a, rfl⟩) (fun S _ _ h ↦ ⟨S, 𝟙 S, h⟩)
  have hc := isColimitOfForget c hcForget fun {n} ω y hy ↦
    ⟨⟨{eqSh ⟨n, ω, ⟨y, hy⟩⟩}, hasCardinalLT_of_finite _ _ le_rfl⟩, y, fun _ ↦ rfl,
      ⟨hy, Set.mem_singleton _⟩⟩
  obtain ⟨S, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 A)
  have hf_id (a : A) : f.hom a = a := AlgStructCat.congr_hom hf a
  have hmem (e : E) : eqSh e ∈ S.1 := by
    rcases e with ⟨n, ω, ⟨x, hx⟩⟩
    have hrel := f.hom.map_rel ω x hx
    have hcomp : (f.hom ∘ x) = x := funext fun k ↦ hf_id (x k)
    change Structure.RelMap (L := relational Ω) (self := (D.obj S).str) ω (f.hom ∘ x) at hrel
    rw [hcomp] at hrel; exact ((relMap_ofRel Ω A _ ω x).mp hrel).2
  have _ : Finite S.1 := (hasCardinalLT_aleph0_iff S.1).mp S.2
  exact Finite.of_injective (fun e : E ↦ (⟨eqSh e, hmem e⟩ : S.1)) fun _ _ h ↦
    eqSh.injective (congrArg Subtype.val h)

/-- Characterization of finitely presentable objects in `RelStructureCat.{u, v} Ω` (when
`Σ n, Ω n` is `u`-small): `A` is finitely presentable iff `A` is finite and has only finitely many
true relation tuples across all arities and relation symbols. -/
theorem isFinitelyPresentable_iff_finite [Small.{u} (Σ n, Ω n)] (A : RelStructureCat.{u, v} Ω) :
    IsFinitelyPresentable.{u} A ↔ Finite A ∧ Finite
      (Σ (n : ℕ) (ω : Ω n), { x : Fin n → A // Structure.RelMap (L := relational Ω) ω x }) :=
  ⟨fun h ↦ ⟨finite_of_isFinitelyPresentable h, finite_relTuples_of_isFinitelyPresentable h⟩,
    fun ⟨hA, hRel⟩ ↦ isFinitelyPresentable_of_finite hA hRel⟩

end FinitelyPresentableCharacterization

section Witnesses

/-- Signature of directed graphs: `PUnit` at arity `2`, `PEmpty` elsewhere. -/
@[expose] def directedGraphSig : ℕ → Type
  | 2 => PUnit
  | _ => PEmpty

/-- Definitional equality for `directedGraphSig`. -/
theorem directedGraphSig_def :
    directedGraphSig = fun n ↦ match n with | 2 => PUnit | _ => PEmpty := rfl

/-- At arity `2`, `directedGraphSig 2 = PUnit`. -/
@[simp, grind =]
theorem directedGraphSig_two : directedGraphSig 2 = PUnit := rfl

/-- At any arity `n ≠ 2`, `directedGraphSig n` is empty. -/
theorem directedGraphSig_isEmpty {n : ℕ} (hn : n ≠ 2) : IsEmpty (directedGraphSig n) := by
  rcases n with _ | _ | _ | _
  · exact inferInstanceAs (IsEmpty PEmpty.{1})
  · exact inferInstanceAs (IsEmpty PEmpty.{1})
  · exact absurd rfl hn
  · exact inferInstanceAs (IsEmpty PEmpty.{1})

/-- The category of directed graphs `RelStructureCat.{u, 0} directedGraphSig` is nontrivial. -/
instance instNontrivialDirectedGraph : Nontrivial (RelStructureCat.{u, 0} directedGraphSig) :=
  ⟨⟨(discrete directedGraphSig).obj PEmpty.{u + 1}, pointObj.{u} directedGraphSig, fun h ↦ by
    have hcar : PEmpty.{u + 1} = PUnit.{u + 1} := congrArg AlgStructCat.carrier h
    exact PEmpty.elim (hcar.symm ▸ PUnit.unit)⟩⟩

/-- `RelStructureCat.{u, 0} directedGraphSig` is locally finitely presentable. -/
theorem directedGraph_isLocallyFinitelyPresentable :
    IsLocallyFinitelyPresentable.{u} (RelStructureCat.{u, 0} directedGraphSig) := inferInstance

/-- Positive witness: the single directed edge is finitely presentable. -/
theorem isFinitelyPresentable_singleEdge :
    IsFinitelyPresentable.{u}
      (relGenObj.{u} directedGraphSig (n := 2) (PUnit.unit : directedGraphSig 2)) :=
  instIsFinitelyPresentableRelGenObj directedGraphSig (n := 2) (PUnit.unit : directedGraphSig 2)

/-- Negative witness (infinite carrier): discrete graph on `ULift.{u} ℕ` is not f.p. -/
theorem not_isFinitelyPresentable_discrete_uliftNat :
    ¬ IsFinitelyPresentable.{u} ((discrete.{u} directedGraphSig).obj (ULift.{u} ℕ)) := by
  intro hfp
  have hFin : Finite ((discrete.{u} directedGraphSig).obj (ULift.{u} ℕ)) :=
    finite_of_isFinitelyPresentable hfp
  let f : ℕ → ((discrete.{u} directedGraphSig).obj (ULift.{u} ℕ) : Type u) := fun n ↦ ULift.up n
  exact Infinite.not_finite (Finite.of_injective f fun _ _ h ↦ ULift.up_injective h)

/-- Non-strong bimorphism witness: identity from edgeless `Fin 2` graph to single edge. -/
@[expose] def edgelessTwoToSingleEdge :
    (discrete.{u} directedGraphSig).obj (ULift.{u} (Fin 2)) ⟶
      relGenObj.{u} directedGraphSig (n := 2) (PUnit.unit : directedGraphSig 2) :=
  mkHom (fun a ↦ a) fun _ _ h ↦ h.elim

/-- Definitional equality for `edgelessTwoToSingleEdge`. -/
theorem edgelessTwoToSingleEdge_def :
    edgelessTwoToSingleEdge.{u} =
      mkHom (A := (discrete.{u} directedGraphSig).obj (ULift.{u} (Fin 2)))
        (B := relGenObj.{u} directedGraphSig (n := 2) (PUnit.unit : directedGraphSig 2))
        (fun a ↦ a) (fun _ _ h ↦ h.elim) := rfl

/-- `edgelessTwoToSingleEdge` is `Mono` and `Epi`, yet not `StrongEpi`. -/
theorem edgelessTwoToSingleEdge_mono_epi_not_strongEpi :
    Mono edgelessTwoToSingleEdge.{u} ∧ Epi edgelessTwoToSingleEdge.{u} ∧
      ¬ StrongEpi edgelessTwoToSingleEdge.{u} := by
  refine ⟨(mono_iff_injective _).mpr Function.injective_id,
    (epi_iff_surjective _).mpr Function.surjective_id, fun hStrong ↦ ?_⟩
  obtain ⟨_, hrel⟩ := (strongEpi_iff_surjective_and_relMap _).mp hStrong
  obtain ⟨x, hx, _⟩ := hrel (n := 2) (PUnit.unit : directedGraphSig 2)
    (fun k : Fin 2 ↦ ULift.up k)
    ((relGenObj_relMap_self_iff directedGraphSig (n := 2) PUnit.unit PUnit.unit _).2 ⟨rfl, rfl⟩)
  exact (discrete_relMap_iff directedGraphSig (ULift.{u} (Fin 2)) (n := 2) PUnit.unit x).mp hx

/-- Non-monic strong-epi witness: fold parallel edges `0 → 2`, `1 → 2` onto `0 → 1`. -/
@[expose] def foldTwoEdgesToSingle :
    ofRel directedGraphSig (ULift.{u} (Fin 3))
      (fun {n} _ x ↦ ∃ h : n = 2,
        (x (Fin.cast h.symm 0) = ULift.up 0 ∨ x (Fin.cast h.symm 0) = ULift.up 1) ∧
        x (Fin.cast h.symm 1) = ULift.up 2) ⟶
      relGenObj.{u} directedGraphSig (n := 2) (PUnit.unit : directedGraphSig 2) :=
  mkHom (fun a : ULift.{u} (Fin 3) ↦ if a.down = 2 then ULift.up 1 else ULift.up 0)
    fun {n} ω x hx ↦ by
      obtain ⟨h, hx0, hx1⟩ := (relMap_ofRel _ _ _ ω x).mp hx
      subst h
      have : Subsingleton (directedGraphSig 2) :=
        directedGraphSig_two ▸ inferInstanceAs (Subsingleton PUnit)
      refine ⟨rfl, Subsingleton.elim ω (PUnit.unit : directedGraphSig 2), fun k ↦ ?_⟩
      let x' : Fin 2 → ULift.{u} (Fin 3) := x
      fin_cases k
      · have hx0' : x' 0 = ULift.up 0 ∨ x' 0 = ULift.up 1 := hx0
        rcases hx0' with h0 | h0
        · change (if (x' 0).down = 2 then ULift.up 1 else ULift.up 0) = ULift.up 0; rw [h0]; rfl
        · change (if (x' 0).down = 2 then ULift.up 1 else ULift.up 0) = ULift.up 0; rw [h0]; rfl
      · have hx1' : x' 1 = ULift.up 2 := hx1
        change (if (x' 1).down = 2 then ULift.up 1 else ULift.up 0) = ULift.up 1; rw [hx1']; rfl

/-- `foldTwoEdgesToSingle` is a strong epimorphism that is not a monomorphism. -/
theorem foldTwoEdgesToSingle_strongEpi_not_mono :
    StrongEpi foldTwoEdgesToSingle.{u} ∧ ¬ Mono foldTwoEdgesToSingle.{u} := by
  have heval (a : ULift.{u} (Fin 3)) :
      foldTwoEdgesToSingle.{u}.hom a = if a.down = 2 then ULift.up 1 else ULift.up 0 := rfl
  refine ⟨(strongEpi_iff_surjective_and_relMap _).mpr ⟨fun b ↦ ?_, fun {n} ω y hy ↦ ?_⟩, ?_⟩
  · rcases b with ⟨b⟩; fin_cases b
    · exact ⟨ULift.up 0, by rw [heval]; rfl⟩
    · exact ⟨ULift.up 2, by rw [heval]; rfl⟩
  · obtain ⟨h, _, hy⟩ := hy; subst h
    refine ⟨fun k ↦ if k = 0 then ULift.up 0 else ULift.up 2, ⟨rfl, Or.inl rfl, rfl⟩, fun k ↦ ?_⟩
    fin_cases k <;> exact (hy _).symm
  · rw [mono_iff_injective]; intro hinj
    have h01 : (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)) = ULift.up 1 :=
      hinj (by rw [heval, heval]; rfl)
    exact (by decide : (0 : Fin 3) ≠ 1) (ULift.up_injective h01)

/-- Infinitely many unary predicates signature `ℕ → Type u` (`ULift.{u} ℕ` at arity `1`). -/
@[expose] def natUnarySig : ℕ → Type u
  | 1 => ULift.{u} ℕ
  | _ => PEmpty.{u + 1}

/-- Definitional equality for `natUnarySig`. -/
theorem natUnarySig_def :
    natUnarySig.{u} = fun n ↦ match n with | 1 => ULift.{u} ℕ | _ => PEmpty.{u + 1} := rfl

/-- At arity `1`, `natUnarySig 1 = ULift.{u} ℕ`. -/
@[simp, grind =] theorem natUnarySig_one : natUnarySig.{u} 1 = ULift.{u} ℕ := rfl

/-- Singleton structure over `natUnarySig` in which every unary predicate holds on the point. -/
@[expose] def allTrueUnary : RelStructureCat.{u, u} natUnarySig :=
  ofRel natUnarySig PUnit.{u + 1} fun _ _ ↦ True

/-- Definitional equality for `allTrueUnary`. -/
theorem allTrueUnary_def :
    allTrueUnary.{u} = ofRel natUnarySig PUnit.{u + 1} (fun _ _ ↦ True) := rfl

/-- Negative witness: `allTrueUnary` is finite yet NOT finitely presentable. -/
theorem finite_and_not_isFinitelyPresentable_allTrueUnary :
    Finite allTrueUnary.{u} ∧ ¬ IsFinitelyPresentable.{u} allTrueUnary.{u} := by
  refine ⟨inferInstanceAs (Finite PUnit.{u + 1}), fun hfp ↦ ?_⟩
  have hRel := ((isFinitelyPresentable_iff_finite allTrueUnary.{u}).mp hfp).2
  let proj : (Σ (k : ℕ) (ω : natUnarySig.{u} k),
      { x : Fin k → allTrueUnary.{u} // Structure.RelMap (L := relational natUnarySig) ω x }) →
      Σ k : ℕ, natUnarySig.{u} k := fun p ↦ ⟨p.1, p.2.1⟩
  have hNat : Finite ℕ := Finite.of_injective
    (fun n : ℕ ↦ (⟨1, (ULift.up n : natUnarySig.{u} 1), ⟨fun _ ↦ PUnit.unit, trivial⟩⟩ :
      Σ (k : ℕ) (ω : natUnarySig.{u} k),
        { x : Fin k → allTrueUnary.{u} // Structure.RelMap (L := relational natUnarySig) ω x }))
    fun _ _ h ↦ ULift.up_injective (eq_of_heq (Sigma.mk.inj (congrArg proj h)).2)
  exact Infinite.not_finite hNat

end Witnesses

end RelStructureCat

end FirstOrder.Language
