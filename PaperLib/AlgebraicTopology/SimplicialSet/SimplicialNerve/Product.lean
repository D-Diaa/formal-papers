/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.CategoryTheory.Enriched.TensorProduct

import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Terminal and Cartesian product simplicial categories and their simplicial nerves

This file constructs the terminal simplicial category structure on the one-object discrete category
`Discrete PUnit.{v + 1}` and the Cartesian product enrichment on `C × D`, and shows that the
simplicial nerve `CategoryTheory.SimplicialNerve` preserves both terminal objects and binary
products up to canonical isomorphism in `SSet`.

Specifically:
* In `SSet`, binary Cartesian products `X ⊗ Y` and the monoidal unit `𝟙_ SSet` inherit the Kan
  complex property (`PaperLib.SSet.instKanComplexTensorObj`,
  `PaperLib.SSet.instKanComplexTensorUnit`).
* For any Cartesian braided monoidal category `V`, `Discrete PUnit.{v + 1}` carries an
  `EnrichedOrdinaryCategory V` structure with terminal hom-object `𝟙_ V`, admitting a
  unique `V`-enriched functor out of any `V`-category `E`
  (`PaperLib.CategoryTheory.EnrichedFunctor.toDiscretePUnit`,
  `PaperLib.CategoryTheory.EnrichedFunctor.instUniqueDiscretePUnit`). Consequently,
  `SimplicialNerve (Discrete PUnit.{v + 1})` is terminal in `SSet` and canonically isomorphic to
  `𝟙_ SSet` and `Δ[0]`.
* Using `TauCeti.tensorEnrichedCategory`, the product category `C × D` of two `V`-enriched ordinary
  categories over a Cartesian braided monoidal base `V` is again a `V`-enriched ordinary category
  (`PaperLib.CategoryTheory.instEnrichedOrdinaryCategoryProd`), hence a `SimplicialCategory` when
  `V = SSet`, equipped with enriched projections `PaperLib.CategoryTheory.EnrichedFunctor.fst`,
  `PaperLib.CategoryTheory.EnrichedFunctor.snd` and universal pairing
  `PaperLib.CategoryTheory.EnrichedFunctor.prodEquiv`. When `C` and `D` are locally Kan simplicial
  categories, so is `C × D`, and `SimplicialNerve (C × D)` is a quasicategory.
* For small-hom simplicial categories `C, D : Type u`,
  `PaperLib.CategoryTheory.SimplicialNerve.prodIso` identifies `SimplicialNerve (C × D)` with
  `SimplicialNerve C ⊗ SimplicialNerve D`, compatible with projections, enriched functoriality,
  vertices, and the ordinary nerve product isomorphism `PaperLib.CategoryTheory.nerve.tensorIso`
  via `CategoryTheory.SimplicialNerve.fromNerve`.

## Main definitions

* `PaperLib.CategoryTheory.instEnrichedOrdinaryCategoryDiscretePUnit`,
  `PaperLib.CategoryTheory.EnrichedFunctor.toDiscretePUnit`,
  `PaperLib.CategoryTheory.EnrichedFunctor.instUniqueDiscretePUnit`: terminal enriched ordinary
  category on `Discrete PUnit` and universal property for enriched functors into it.
* `PaperLib.CategoryTheory.instEnrichedOrdinaryCategoryProd`,
  `PaperLib.CategoryTheory.EnrichedFunctor.fst`, `PaperLib.CategoryTheory.EnrichedFunctor.snd`,
  `PaperLib.CategoryTheory.EnrichedFunctor.prod`,
  `PaperLib.CategoryTheory.EnrichedFunctor.prodMap`,
  `PaperLib.CategoryTheory.EnrichedFunctor.prodEquiv`: product enriched ordinary category structure
  on `C × D` extending `TauCeti.tensorEnrichedCategory`, projections, and universal pairing.
* `PaperLib.CategoryTheory.nerve.tensorIso`, `PaperLib.CategoryTheory.SimplicialNerve.prodIso`:
  binary product preservation isomorphisms for `nerve` and `SimplicialNerve`.

## Main results

* `PaperLib.SSet.instKanComplexTensorObj`, `PaperLib.SSet.instKanComplexTensorUnit`: Kan complex
  permanence under binary Cartesian products and the monoidal unit in `SSet`.
* `PaperLib.CategoryTheory.eHom_discretePUnit_eq`, `PaperLib.CategoryTheory.eId_discretePUnit_eq`,
  `PaperLib.CategoryTheory.eComp_discretePUnit_eq`,
  `PaperLib.CategoryTheory.eHomEquiv_discretePUnit_apply`: `simp` API for the terminal enriched
  ordinary category on `Discrete PUnit`.
* `PaperLib.CategoryTheory.SimplicialNerve.isTerminalDiscretePUnit`,
  `PaperLib.CategoryTheory.SimplicialNerve.discretePUnitIsoUnit`,
  `PaperLib.CategoryTheory.SimplicialNerve.discretePUnitIsoStdSimplex₀`,
  `PaperLib.CategoryTheory.SimplicialNerve.isTerminalOfUnique`,
  `PaperLib.CategoryTheory.SimplicialNerve.isIso_fromNerve_discretePUnit`: terminality of the
  simplicial nerve of a terminal simplicial category and comparison with the ordinary nerve.
* `PaperLib.CategoryTheory.eHomEquiv_prod_def`,
  `PaperLib.CategoryTheory.SimplicialCategory.homEquiv'_prod_fst`,
  `PaperLib.CategoryTheory.SimplicialCategory.homEquiv'_prod_snd`,
  `PaperLib.CategoryTheory.SimplicialCategory.instKanComplexHomProd`,
  `PaperLib.CategoryTheory.SimplicialNerve.quasicategory_prod`: product hom-equivalence API,
  local Kan permanence on `C × D`, and quasicategory conclusion for `SimplicialNerve (C × D)`.
* `PaperLib.CategoryTheory.SimplicialNerve.prodIso_hom_fst`,
  `PaperLib.CategoryTheory.SimplicialNerve.prodIso_hom_snd`,
  `PaperLib.CategoryTheory.SimplicialNerve.simplicialNerveMap_prodMap_comp_prodIso_hom`,
  `PaperLib.CategoryTheory.SimplicialNerve.fromNerve_comp_prodIso_hom`: projection, naturality,
  and `fromNerve`-compatibility properties for `SimplicialNerve.prodIso`.

## References

* [G. M. Kelly, *Basic concepts of enriched category theory*][kelly2005] (2005), Repr. Theory Appl.
  Categ. 10, vi+137 pp., Ch. 1.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009), Modern
  Birkhäuser Classics, Ch. I, Sections 1--4, doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7,
  MR2840650.
* [J. Lurie, *Higher Topos Theory*][LurieHTT] (2009), Annals of Mathematics Studies, Sections 1.1.5
  and 2.2.5.
* [K. Morrison and D. Penneys, *Monoidal Categories Enriched in Braided Monoidal
  Categories*][morrison-penney-enriched] (2017), International Mathematics Research Notices
  2019(11), 3527--3579, Section 2, doi:10.1093/imrn/rnx217.
* [E. Riehl and D. Verity, *Elements of Infinity-Category Theory*][RiehlVerity2022] (2022),
  Cambridge Studies in Advanced Mathematics, Chapters 1 and 2, doi:10.1017/9781108936880.

## Tags

simplicial set, Kan complex, enriched ordinary category, simplicial category, simplicial nerve,
product
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory BraidedCategory
  Limits Opposite Simplicial

universe v' u' v v₁ v₂ u u₁ u₂ u₃ u₄

namespace PaperLib.SSet

open _root_.SSet

/-- The Cartesian tensor product `X ⊗ Y` of two Kan complexes in `SSet` is a Kan complex. -/
instance instKanComplexTensorObj {X Y : _root_.SSet.{v}} [KanComplex X] [KanComplex Y] :
    KanComplex (X ⊗ Y) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨σ₁, hσ₁⟩ := KanComplex.hornFilling (hf.desc ≫ fst X Y)
  obtain ⟨σ₂, hσ₂⟩ := KanComplex.hornFilling (hf.desc ≫ snd X Y)
  refine ⟨lift σ₁ σ₂, fun j hj ↦ ?_⟩
  have hι : stdSimplex.δ j = horn.ι i j hj ≫ Λ[n + 1, i].ι := (horn.ι_ι i j hj).symm
  rw [hι, Category.assoc]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, lift_fst, ← hσ₁, ← Category.assoc,
      horn.IsCompatible.ι_desc]
  · rw [Category.assoc, Category.assoc, lift_snd, ← hσ₂, ← Category.assoc,
      horn.IsCompatible.ι_desc]

/-- The monoidal unit `𝟙_ SSet` is a Kan complex. -/
instance instKanComplexTensorUnit : KanComplex (𝟙_ _root_.SSet.{v}) :=
  kanComplex_of_isTerminal isTerminalTensorUnit

end PaperLib.SSet

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

section Terminal

/-- Equip the one-object discrete category `Discrete PUnit.{v + 1}` with the terminal `V`-enriched
ordinary category structure whose enriched hom-object between its unique objects is `𝟙_ V`. For
`V = SSet.{v}` this provides `SimplicialCategory (Discrete PUnit.{v + 1})`. -/
@[expose, instance_reducible]
def instEnrichedOrdinaryCategoryDiscretePUnit (V : Type u') [Category.{v'} V]
    [CartesianMonoidalCategory V] :
    EnrichedOrdinaryCategory V (Discrete PUnit.{v + 1}) where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 (𝟙_ V)
  comp _ _ _ := toUnit _
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _
  homEquiv {X Y} :=
    { toFun _ := 𝟙 (𝟙_ V)
      invFun _ := eqToHom (Subsingleton.elim X Y)
      left_inv _ := Subsingleton.elim _ _
      right_inv _ := toUnit_unique _ _ }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := toUnit_unique _ _

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [instance] PaperLib.CategoryTheory.instEnrichedOrdinaryCategoryDiscretePUnit

section
open scoped PaperLib.CategoryTheory.SimplicialNerve

/-- Every enriched hom-object of `Discrete PUnit.{v + 1}` is the monoidal unit `𝟙_ V`. -/
lemma eHom_discretePUnit_eq (V : Type u') [Category.{v'} V] [CartesianMonoidalCategory V]
    (X Y : Discrete PUnit.{v + 1}) :
    (X ⟶[V] Y) = 𝟙_ V :=
  rfl

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.eHom_discretePUnit_eq

/-- The enriched identity on any object of `Discrete PUnit.{v + 1}` is `𝟙 (𝟙_ V)`. -/
lemma eId_discretePUnit_eq (V : Type u') [Category.{v'} V] [CartesianMonoidalCategory V]
    (X : Discrete PUnit.{v + 1}) :
    eId V X = 𝟙 (𝟙_ V) :=
  rfl

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.eId_discretePUnit_eq

/-- Enriched composition in `Discrete PUnit.{v + 1}` is the terminal map
`toUnit (𝟙_ V ⊗ 𝟙_ V)`. -/
lemma eComp_discretePUnit_eq (V : Type u') [Category.{v'} V] [CartesianMonoidalCategory V]
    (X Y Z : Discrete PUnit.{v + 1}) :
    eComp V X Y Z = toUnit (𝟙_ V ⊗ 𝟙_ V) :=
  rfl

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.eComp_discretePUnit_eq

/-- Every morphism in `Discrete PUnit.{v + 1}` corresponds under `eHomEquiv V` to `𝟙 (𝟙_ V)`. -/
lemma eHomEquiv_discretePUnit_apply (V : Type u') [Category.{v'} V] [CartesianMonoidalCategory V]
    {X Y : Discrete PUnit.{v + 1}} (f : X ⟶ Y) :
    dsimp% eHomEquiv V f = 𝟙 (𝟙_ V) :=
  rfl

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.eHomEquiv_discretePUnit_apply

namespace EnrichedFunctor

/-- Canonical `V`-enriched functor from any `V`-category `E` into the terminal enriched category
`Discrete PUnit.{v + 1}`. -/
@[expose]
def toDiscretePUnit (V : Type u') [Category.{v'} V] [CartesianMonoidalCategory V]
    (E : Type u₁) [EnrichedCategory V E] :
    _root_.CategoryTheory.EnrichedFunctor V E (Discrete PUnit.{v + 1}) where
  obj _ := ⟨PUnit.unit⟩
  map X Y := toUnit (X ⟶[V] Y)
  map_id _ := toUnit_unique _ _
  map_comp _ _ _ := toUnit_unique _ _

/-- Explicit structural unfolding of
`PaperLib.CategoryTheory.EnrichedFunctor.toDiscretePUnit`. -/
lemma toDiscretePUnit_def (V : Type u') [Category.{v'} V]
    [CartesianMonoidalCategory V] (E : Type u₁) [EnrichedCategory V E] :
    toDiscretePUnit V E =
      { obj := fun _ ↦ ⟨PUnit.unit⟩
        map := fun X Y ↦ toUnit (X ⟶[V] Y)
        map_id := fun _ ↦ toUnit_unique _ _
        map_comp := fun _ _ _ ↦ toUnit_unique _ _ } :=
  rfl

/-- On objects, `toDiscretePUnit V E` constantly returns `⟨PUnit.unit⟩`. -/
@[simp, grind =]
lemma toDiscretePUnit_obj (V : Type u') [Category.{v'} V]
    [CartesianMonoidalCategory V] (E : Type u₁) [EnrichedCategory V E] (X : E) :
    (toDiscretePUnit V E).obj X = ⟨PUnit.unit⟩ :=
  rfl

/-- On enriched hom-objects, `toDiscretePUnit V E` acts as `toUnit (X ⟶[V] Y)`. -/
@[simp, grind =]
lemma toDiscretePUnit_map (V : Type u') [Category.{v'} V]
    [CartesianMonoidalCategory V] (E : Type u₁) [EnrichedCategory V E] (X Y : E) :
    (toDiscretePUnit V E).map X Y = toUnit (X ⟶[V] Y) :=
  rfl

/-- `Discrete PUnit.{v + 1}` is terminal with respect to `V`-enriched functors out of any
`V`-category `E` when `V` is Cartesian monoidal. -/
@[expose, instance_reducible]
def instUniqueDiscretePUnit (V : Type u') [Category.{v'} V]
    [CartesianMonoidalCategory V] (E : Type u₁) [EnrichedCategory V E] :
    Unique (_root_.CategoryTheory.EnrichedFunctor V E (Discrete PUnit.{v + 1})) where
  default := toDiscretePUnit V E
  uniq _ := _root_.CategoryTheory.EnrichedFunctor.ext V (fun _ ↦ Subsingleton.elim _ _)
    fun _ _ ↦ toUnit_unique _ _

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [instance] PaperLib.CategoryTheory.EnrichedFunctor.instUniqueDiscretePUnit

end EnrichedFunctor

namespace SimplicialNerve

open _root_.CategoryTheory.SimplicialNerve

/-- Every simplex level of `SimplicialNerve (Discrete PUnit.{v + 1})` has a unique element. -/
scoped instance instUniqueObjDiscretePUnit (n : SimplexCategoryᵒᵖ) :
    Unique ((_root_.CategoryTheory.SimplicialNerve (Discrete PUnit.{v + 1})).obj n) :=
  EnrichedFunctor.instUniqueDiscretePUnit _root_.SSet.{v} _

/-- If `T` is a one-object simplicial category whose unique mapping simplicial set is terminal in
`SSet`, then `SimplicialNerve T` is terminal in `SSet`. -/
def isTerminalOfUnique (T : Type u) [Category.{v} T]
    [_root_.CategoryTheory.SimplicialCategory T] [Unique T]
    (hHom : IsTerminal ((default : T) ⟶[_root_.SSet] default)) :
    IsTerminal (_root_.CategoryTheory.SimplicialNerve T) := by
  have hSub (x y : T) : IsTerminal (x ⟶[_root_.SSet] y) := by
    rw [Subsingleton.elim x default, Subsingleton.elim y default]
    exact hHom
  refine IsTerminal.ofUniqueHom
    (fun X ↦
      { app := fun n ↦ ↾fun _ ↦
          { obj := fun _ ↦ default
            map := fun i j ↦ hHom.from (i ⟶[_root_.SSet] j)
            map_id := fun _ ↦ hHom.hom_ext _ _
            map_comp := fun _ _ _ ↦ hHom.hom_ext _ _ }
        naturality := fun _ _ _ ↦ by
          ext x
          exact _root_.CategoryTheory.EnrichedFunctor.ext _root_.SSet
            (fun _ ↦ Subsingleton.elim _ _) fun i j ↦ (hSub _ _).hom_ext _ _ })
    (fun X f ↦ by
      ext n x
      exact _root_.CategoryTheory.EnrichedFunctor.ext _root_.SSet
        (fun _ ↦ Subsingleton.elim _ _) fun i j ↦ (hSub _ _).hom_ext _ _)

/-- The simplicial nerve of `Discrete PUnit.{v + 1}` is terminal in `SSet.{v}`. -/
def isTerminalDiscretePUnit :
    IsTerminal (_root_.CategoryTheory.SimplicialNerve (Discrete PUnit.{v + 1})) :=
  isTerminalOfUnique (Discrete PUnit.{v + 1}) isTerminalTensorUnit

/-- Canonical isomorphism `SimplicialNerve (Discrete PUnit.{v + 1}) ≅ 𝟙_ SSet.{v}`. -/
noncomputable def discretePUnitIsoUnit :
    _root_.CategoryTheory.SimplicialNerve (Discrete PUnit.{v + 1}) ≅ 𝟙_ _root_.SSet.{v} :=
  isTerminalDiscretePUnit.uniqueUpToIso isTerminalTensorUnit

/-- Canonical isomorphism `SimplicialNerve (Discrete PUnit.{v + 1}) ≅ Δ[0]`. -/
noncomputable def discretePUnitIsoStdSimplex₀ :
    _root_.CategoryTheory.SimplicialNerve (Discrete PUnit.{v + 1}) ≅
      (Δ[0] : _root_.SSet.{v}) :=
  isTerminalDiscretePUnit.uniqueUpToIso _root_.SSet.stdSimplex.isTerminalObj₀

/-- The comparison map `fromNerve` on `Discrete PUnit.{v + 1}` is an isomorphism of simplicial
sets. -/
scoped instance isIso_fromNerve_discretePUnit :
    IsIso (fromNerve (Discrete PUnit.{v + 1})) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun x y _ ↦ ?_,
    fun y ↦ ⟨(_root_.CategoryTheory.Functor.const _).obj ⟨PUnit.unit⟩, Subsingleton.elim _ _⟩⟩
  exact _root_.CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

end SimplicialNerve

end

end Terminal

section ProdEnriched

open TauCeti

section CartesianBraided

open scoped PaperLib.CategoryTheory.SimplicialNerve

variable {V : Type u'} [Category.{v'} V] [CartesianMonoidalCategory V] [BraidedCategory V]

/-- The Cartesian product `C × D` of two `V`-enriched ordinary categories over a Cartesian braided
monoidal category `V` is a `V`-enriched ordinary category whose underlying `EnrichedCategory V`
instance is definitionally `TauCeti.tensorEnrichedCategory V C D`. Specializing to `V = SSet.{v}`
equips `C × D` with `SimplicialCategory (C × D)`. -/
@[expose, instance_reducible]
def instEnrichedOrdinaryCategoryProd {C : Type u₁} [Category.{v₁} C]
    [EnrichedOrdinaryCategory V C] {D : Type u₂} [Category.{v₂} D]
    [EnrichedOrdinaryCategory V D] :
    EnrichedOrdinaryCategory V (C × D) where
  toEnrichedCategory := TauCeti.tensorEnrichedCategory V C D
  homEquiv {X Y} :=
    { toFun fg := lift (eHomEquiv V fg.1) (eHomEquiv V fg.2)
      invFun h :=
        ((eHomEquiv V).symm (h ≫ fst (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)),
          (eHomEquiv V).symm (h ≫ snd (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)))
      left_inv fg := Prod.ext
        (by dsimp only; simp only [TauCeti.eHom_prod_eq, lift_fst, Equiv.symm_apply_apply])
        (by dsimp only; simp only [TauCeti.eHom_prod_eq, lift_snd, Equiv.symm_apply_apply])
      right_inv h := CartesianMonoidalCategory.hom_ext _ _
        (by simp only [TauCeti.eHom_prod_eq, lift_fst, Equiv.apply_symm_apply])
        (by simp only [TauCeti.eHom_prod_eq, lift_snd, Equiv.apply_symm_apply]) }
  homEquiv_id X := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [TauCeti.eHom_prod_eq, Equiv.coe_fn_mk, lift_fst]
      change eHomEquiv V (𝟙 X.1) = _
      rw [eHomEquiv_id, TauCeti.eId_tensor_eq, Category.assoc, tensorHom_fst,
        leftUnitor_inv_fst_assoc, toUnit_unit, Category.id_comp]
    · simp only [TauCeti.eHom_prod_eq, Equiv.coe_fn_mk, lift_snd]
      change eHomEquiv V (𝟙 X.2) = _
      rw [eHomEquiv_id, TauCeti.eId_tensor_eq, Category.assoc, tensorHom_snd,
        leftUnitor_inv_snd_assoc]
  homEquiv_comp {X Y Z} fg hk := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [TauCeti.eHom_prod_eq, Equiv.coe_fn_mk, lift_fst, Category.assoc,
        TauCeti.eComp_tensor_eq, tensorHom_fst]
      change eHomEquiv V (fg.1 ≫ hk.1) = _
      rw [eHomEquiv_comp, tensorμ_fst_assoc, tensorHom_comp_tensorHom_assoc, lift_fst, lift_fst]
    · simp only [TauCeti.eHom_prod_eq, Equiv.coe_fn_mk, lift_snd, Category.assoc,
        TauCeti.eComp_tensor_eq, tensorHom_snd]
      change eHomEquiv V (fg.2 ≫ hk.2) = _
      rw [eHomEquiv_comp, tensorμ_snd_assoc, tensorHom_comp_tensorHom_assoc, lift_snd, lift_snd]

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [instance] PaperLib.CategoryTheory.instEnrichedOrdinaryCategoryProd

/-- Explicit formula for `eHomEquiv V` on a morphism `fg : X ⟶ Y` in the product enriched category
`C × D`: it is the Cartesian pairing `lift (eHomEquiv V fg.1) (eHomEquiv V fg.2)`. -/
lemma eHomEquiv_prod_def {C : Type u₁} [Category.{v} C] [EnrichedOrdinaryCategory V C]
    {D : Type u₂} [Category.{v} D] [EnrichedOrdinaryCategory V D]
    {X Y : C × D} (fg : X ⟶ Y) :
    eHomEquiv V fg = lift (eHomEquiv V fg.1) (eHomEquiv V fg.2) :=
  rfl

/-- Composing `eHomEquiv V fg` in `C × D` with the first Cartesian projection recovers
`eHomEquiv V fg.1`. -/
@[reassoc]
lemma eHomEquiv_prod_fst {C : Type u₁} [Category.{v} C] [EnrichedOrdinaryCategory V C]
    {D : Type u₂} [Category.{v} D] [EnrichedOrdinaryCategory V D]
    {X Y : C × D} (fg : X ⟶ Y) :
    dsimp% eHomEquiv V fg ≫ fst (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2) = eHomEquiv V fg.1 :=
  lift_fst _ _

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp] PaperLib.CategoryTheory.eHomEquiv_prod_fst
  PaperLib.CategoryTheory.eHomEquiv_prod_fst_assoc

/-- Composing `eHomEquiv V fg` in `C × D` with the second Cartesian projection recovers
`eHomEquiv V fg.2`. -/
@[reassoc]
lemma eHomEquiv_prod_snd {C : Type u₁} [Category.{v} C] [EnrichedOrdinaryCategory V C]
    {D : Type u₂} [Category.{v} D] [EnrichedOrdinaryCategory V D]
    {X Y : C × D} (fg : X ⟶ Y) :
    dsimp% eHomEquiv V fg ≫ snd (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2) = eHomEquiv V fg.2 :=
  lift_snd _ _

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp] PaperLib.CategoryTheory.eHomEquiv_prod_snd
  PaperLib.CategoryTheory.eHomEquiv_prod_snd_assoc

/-- First component of `(eHomEquiv V).symm h` for a morphism `h : 𝟙_ V ⟶ (X ⟶[V] Y)` in `C × D`. -/
lemma eHomEquiv_prod_symm_fst {C : Type u₁} [Category.{v} C] [EnrichedOrdinaryCategory V C]
    {D : Type u₂} [Category.{v} D] [EnrichedOrdinaryCategory V D]
    {X Y : C × D} (h : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    dsimp% ((eHomEquiv V (X := X) (Y := Y)).symm h).1 =
      (eHomEquiv V).symm (h ≫ fst (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)) :=
  rfl

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.eHomEquiv_prod_symm_fst

/-- Second component of `(eHomEquiv V).symm h` for a morphism `h : 𝟙_ V ⟶ (X ⟶[V] Y)`
in `C × D`. -/
lemma eHomEquiv_prod_symm_snd {C : Type u₁} [Category.{v} C] [EnrichedOrdinaryCategory V C]
    {D : Type u₂} [Category.{v} D] [EnrichedOrdinaryCategory V D]
    {X Y : C × D} (h : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    dsimp% ((eHomEquiv V (X := X) (Y := Y)).symm h).2 =
      (eHomEquiv V).symm (h ≫ snd (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)) :=
  rfl

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.eHomEquiv_prod_symm_snd

namespace EnrichedFunctor

variable (V) in
/-- First enriched projection functor `C × D ⥤ C` over a Cartesian braided monoidal category `V`. -/
@[expose]
def fst (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D] :
    _root_.CategoryTheory.EnrichedFunctor V (C × D) C where
  obj X := X.1
  map X Y := CartesianMonoidalCategory.fst (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)
  map_id X := by
    rw [TauCeti.eId_tensor_eq, Category.assoc, tensorHom_fst, leftUnitor_inv_fst_assoc,
      toUnit_unit, Category.id_comp]
  map_comp X Y Z := by
    rw [TauCeti.eComp_tensor_eq, Category.assoc, tensorHom_fst, tensorμ_fst_assoc]

/-- On objects, the first enriched projection `fst V C D` returns `X.1`. -/
@[simp, grind =]
lemma fst_obj (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D]
    (X : C × D) :
    (fst V C D).obj X = X.1 :=
  rfl

/-- On enriched hom-objects, `fst V C D` acts by the first Cartesian projection in `V`. -/
@[simp, grind =]
lemma fst_map (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D]
    (X Y : C × D) :
    (fst V C D).map X Y = CartesianMonoidalCategory.fst (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2) :=
  rfl

variable (V) in
/-- Second enriched projection functor `C × D ⥤ D` over a Cartesian braided monoidal
category `V`. -/
@[expose]
def snd (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D] :
    _root_.CategoryTheory.EnrichedFunctor V (C × D) D where
  obj X := X.2
  map X Y := CartesianMonoidalCategory.snd (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2)
  map_id X := by
    rw [TauCeti.eId_tensor_eq, Category.assoc, tensorHom_snd, leftUnitor_inv_snd_assoc]
  map_comp X Y Z := by
    rw [TauCeti.eComp_tensor_eq, Category.assoc, tensorHom_snd, tensorμ_snd_assoc]

/-- On objects, the second enriched projection `snd V C D` returns `X.2`. -/
@[simp, grind =]
lemma snd_obj (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D]
    (X : C × D) :
    (snd V C D).obj X = X.2 :=
  rfl

/-- On enriched hom-objects, `snd V C D` acts by the second Cartesian projection in `V`. -/
@[simp, grind =]
lemma snd_map (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D]
    (X Y : C × D) :
    (snd V C D).map X Y = CartesianMonoidalCategory.snd (X.1 ⟶[V] Y.1) (X.2 ⟶[V] Y.2) :=
  rfl

/-- Universal pairing of two `V`-enriched functors `F : E ⥤ C` and `G : E ⥤ D` into an enriched
functor `E ⥤ C × D`. -/
@[expose]
def prod {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    (F : _root_.CategoryTheory.EnrichedFunctor V E C)
    (G : _root_.CategoryTheory.EnrichedFunctor V E D) :
    _root_.CategoryTheory.EnrichedFunctor V E (C × D) where
  obj X := (F.obj X, G.obj X)
  map X Y := lift (F.map X Y) (G.map X Y)
  map_id X := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [TauCeti.eHom_prod_eq, Category.assoc, lift_fst, F.map_id,
        TauCeti.eId_tensor_eq, tensorHom_fst, leftUnitor_inv_fst_assoc, toUnit_unit,
        Category.id_comp]
    · simp only [TauCeti.eHom_prod_eq, Category.assoc, lift_snd, G.map_id,
        TauCeti.eId_tensor_eq, tensorHom_snd, leftUnitor_inv_snd_assoc]
  map_comp X Y Z := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [TauCeti.eHom_prod_eq, Category.assoc, lift_fst, F.map_comp,
        TauCeti.eComp_tensor_eq, tensorHom_fst, tensorμ_fst_assoc,
        tensorHom_comp_tensorHom_assoc]
    · simp only [TauCeti.eHom_prod_eq, Category.assoc, lift_snd, G.map_comp,
        TauCeti.eComp_tensor_eq, tensorHom_snd, tensorμ_snd_assoc,
        tensorHom_comp_tensorHom_assoc]

/-- On objects, the paired enriched functor `prod F G` sends `X` to `(F.obj X, G.obj X)`. -/
@[simp, grind =]
lemma prod_obj {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    (F : _root_.CategoryTheory.EnrichedFunctor V E C)
    (G : _root_.CategoryTheory.EnrichedFunctor V E D) (X : E) :
    (prod F G).obj X = (F.obj X, G.obj X) :=
  rfl

/-- On enriched hom-objects, `prod F G` acts by `lift (F.map X Y) (G.map X Y)`. -/
@[simp, grind =]
lemma prod_map {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    (F : _root_.CategoryTheory.EnrichedFunctor V E C)
    (G : _root_.CategoryTheory.EnrichedFunctor V E D) (X Y : E) :
    (prod F G).map X Y = lift (F.map X Y) (G.map X Y) :=
  rfl

/-- Postcomposing `prod F G` with `fst V C D` recovers `F`. -/
@[simp, grind =]
lemma prod_comp_fst {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    (F : _root_.CategoryTheory.EnrichedFunctor V E C)
    (G : _root_.CategoryTheory.EnrichedFunctor V E D) :
    (prod F G).comp V (fst V C D) = F := by
  refine _root_.CategoryTheory.EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  exact (Category.comp_id _).trans (lift_fst _ _)

/-- Postcomposing `prod F G` with `snd V C D` recovers `G`. -/
@[simp, grind =]
lemma prod_comp_snd {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    (F : _root_.CategoryTheory.EnrichedFunctor V E C)
    (G : _root_.CategoryTheory.EnrichedFunctor V E D) :
    (prod F G).comp V (snd V C D) = G := by
  refine _root_.CategoryTheory.EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  exact (Category.comp_id _).trans (lift_snd _ _)

/-- Pairing the two projections of an enriched functor `H : E ⥤ C × D` recovers `H`. -/
@[simp, grind =]
lemma comp_fst_prod_comp_snd {E : Type u₃} [EnrichedCategory V E]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (H : _root_.CategoryTheory.EnrichedFunctor V E (C × D)) :
    prod (H.comp V (fst V C D)) (H.comp V (snd V C D)) = H := by
  refine _root_.CategoryTheory.EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  refine (Category.comp_id _).trans ?_
  apply CartesianMonoidalCategory.hom_ext
  · exact lift_fst _ _
  · exact lift_snd _ _

/-- Precomposing a paired enriched functor `prod F G` with `K` distributes over `prod`. -/
@[simp, grind =]
lemma comp_prod {E' : Type u₄} [EnrichedCategory V E'] {E : Type u₃} [EnrichedCategory V E]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (K : _root_.CategoryTheory.EnrichedFunctor V E' E)
    (F : _root_.CategoryTheory.EnrichedFunctor V E C)
    (G : _root_.CategoryTheory.EnrichedFunctor V E D) :
    K.comp V (prod F G) = prod (K.comp V F) (K.comp V G) := by
  refine _root_.CategoryTheory.EnrichedFunctor.ext V (fun _ ↦ rfl) fun X Y ↦ ?_
  exact (Category.comp_id _).trans (comp_lift _ _ _)

/-- Extensionality for enriched functors into `C × D`: two enriched functors are equal if their
compositions with `fst V C D` and `snd V C D` agree. -/
lemma prod_ext {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    {H₁ H₂ : _root_.CategoryTheory.EnrichedFunctor V E (C × D)}
    (h₁ : H₁.comp V (fst V C D) = H₂.comp V (fst V C D))
    (h₂ : H₁.comp V (snd V C D) = H₂.comp V (snd V C D)) :
    H₁ = H₂ := by
  rw [← comp_fst_prod_comp_snd H₁, ← comp_fst_prod_comp_snd H₂, h₁, h₂]

/-- Universal property of the product `C × D` of enriched categories: enriched functors into `C × D`
correspond bijectively to pairs of enriched functors into `C` and `D`. -/
@[expose]
def prodEquiv {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D] :
    _root_.CategoryTheory.EnrichedFunctor V E (C × D) ≃
      _root_.CategoryTheory.EnrichedFunctor V E C ×
        _root_.CategoryTheory.EnrichedFunctor V E D where
  toFun H := (H.comp V (fst V C D), H.comp V (snd V C D))
  invFun FG := prod FG.1 FG.2
  left_inv H := comp_fst_prod_comp_snd H
  right_inv FG := Prod.ext (prod_comp_fst FG.1 FG.2) (prod_comp_snd FG.1 FG.2)

/-- Explicit formula for `PaperLib.CategoryTheory.EnrichedFunctor.prodEquiv` applied to `H`. -/
lemma prodEquiv_def {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    (H : _root_.CategoryTheory.EnrichedFunctor V E (C × D)) :
    prodEquiv H = (H.comp V (fst V C D), H.comp V (snd V C D)) :=
  rfl

/-- The first component of `prodEquiv H` is `H.comp V (fst V C D)`. -/
@[simp, grind =]
lemma prodEquiv_apply_fst {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    (H : _root_.CategoryTheory.EnrichedFunctor V E (C × D)) :
    (prodEquiv H).1 = H.comp V (fst V C D) :=
  rfl

/-- The second component of `prodEquiv H` is `H.comp V (snd V C D)`. -/
@[simp, grind =]
lemma prodEquiv_apply_snd {E : Type u₃} [EnrichedCategory V E] {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D]
    (H : _root_.CategoryTheory.EnrichedFunctor V E (C × D)) :
    (prodEquiv H).2 = H.comp V (snd V C D) :=
  rfl

/-- The inverse of `prodEquiv` pairs two enriched functors via `EnrichedFunctor.prod`. -/
@[simp, grind =]
lemma prodEquiv_symm_apply {E : Type u₃} [EnrichedCategory V E]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (FG : _root_.CategoryTheory.EnrichedFunctor V E C ×
      _root_.CategoryTheory.EnrichedFunctor V E D) :
    prodEquiv.symm FG = prod FG.1 FG.2 :=
  rfl

/-- External product `prodMap F G : C × D ⥤ C' × D'` of two `V`-enriched functors `F : C ⥤ C'` and
`G : D ⥤ D'`. -/
@[expose]
def prodMap {C : Type u₁} [EnrichedCategory V C] {C' : Type u₃} [EnrichedCategory V C']
    {D : Type u₂} [EnrichedCategory V D] {D' : Type u₄} [EnrichedCategory V D']
    (F : _root_.CategoryTheory.EnrichedFunctor V C C')
    (G : _root_.CategoryTheory.EnrichedFunctor V D D') :
    _root_.CategoryTheory.EnrichedFunctor V (C × D) (C' × D') :=
  prod ((fst V C D).comp V F) ((snd V C D).comp V G)

/-- Explicit unfolding of `PaperLib.CategoryTheory.EnrichedFunctor.prodMap` as a pairing of
projections composed with `F` and `G`. -/
lemma prodMap_def {C : Type u₁} [EnrichedCategory V C] {C' : Type u₃} [EnrichedCategory V C']
    {D : Type u₂} [EnrichedCategory V D] {D' : Type u₄} [EnrichedCategory V D']
    (F : _root_.CategoryTheory.EnrichedFunctor V C C')
    (G : _root_.CategoryTheory.EnrichedFunctor V D D') :
    prodMap F G = prod ((fst V C D).comp V F) ((snd V C D).comp V G) :=
  rfl

/-- On objects, `prodMap F G` sends `X : C × D` to `(F.obj X.1, G.obj X.2)`. -/
@[simp, grind =]
lemma prodMap_obj {C : Type u₁} [EnrichedCategory V C] {C' : Type u₃} [EnrichedCategory V C']
    {D : Type u₂} [EnrichedCategory V D] {D' : Type u₄} [EnrichedCategory V D']
    (F : _root_.CategoryTheory.EnrichedFunctor V C C')
    (G : _root_.CategoryTheory.EnrichedFunctor V D D') (X : C × D) :
    (prodMap F G).obj X = (F.obj X.1, G.obj X.2) :=
  rfl

/-- Postcomposing `prodMap F G` with `fst V C' D'` equals `(fst V C D).comp V F`. -/
@[simp, grind =]
lemma prodMap_comp_fst {C : Type u₁} [EnrichedCategory V C] {C' : Type u₃} [EnrichedCategory V C']
    {D : Type u₂} [EnrichedCategory V D] {D' : Type u₄} [EnrichedCategory V D']
    (F : _root_.CategoryTheory.EnrichedFunctor V C C')
    (G : _root_.CategoryTheory.EnrichedFunctor V D D') :
    (prodMap F G).comp V (fst V C' D') = (fst V C D).comp V F :=
  prod_comp_fst _ _

/-- Postcomposing `prodMap F G` with `snd V C' D'` equals `(snd V C D).comp V G`. -/
@[simp, grind =]
lemma prodMap_comp_snd {C : Type u₁} [EnrichedCategory V C] {C' : Type u₃} [EnrichedCategory V C']
    {D : Type u₂} [EnrichedCategory V D] {D' : Type u₄} [EnrichedCategory V D']
    (F : _root_.CategoryTheory.EnrichedFunctor V C C')
    (G : _root_.CategoryTheory.EnrichedFunctor V D D') :
    (prodMap F G).comp V (snd V C' D') = (snd V C D).comp V G :=
  prod_comp_snd _ _

/-- Composing a paired enriched functor `prod H₁ H₂` with `prodMap F G` yields
`prod (H₁.comp V F) (H₂.comp V G)`. -/
@[simp, grind =]
lemma prod_comp_prodMap {E : Type*} [EnrichedCategory V E]
    {C : Type u₁} [EnrichedCategory V C] {C' : Type u₃} [EnrichedCategory V C']
    {D : Type u₂} [EnrichedCategory V D] {D' : Type u₄} [EnrichedCategory V D']
    (H₁ : _root_.CategoryTheory.EnrichedFunctor V E C)
    (H₂ : _root_.CategoryTheory.EnrichedFunctor V E D)
    (F : _root_.CategoryTheory.EnrichedFunctor V C C')
    (G : _root_.CategoryTheory.EnrichedFunctor V D D') :
    (prod H₁ H₂).comp V (prodMap F G) = prod (H₁.comp V F) (H₂.comp V G) := by
  apply prod_ext <;> simp [_root_.CategoryTheory.EnrichedFunctor.comp_assoc,
    ← _root_.CategoryTheory.EnrichedFunctor.comp_assoc (prod H₁ H₂)]

/-- The external product of identity enriched functors is the identity enriched functor on
`C × D`. -/
@[simp, grind =]
lemma prodMap_id (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D] :
    prodMap (_root_.CategoryTheory.EnrichedFunctor.id V C)
      (_root_.CategoryTheory.EnrichedFunctor.id V D) =
      _root_.CategoryTheory.EnrichedFunctor.id V (C × D) := by
  apply prod_ext <;> simp

end EnrichedFunctor

end CartesianBraided

end ProdEnriched

section ScopedUsers

open scoped PaperLib.CategoryTheory.SimplicialNerve

namespace SimplicialCategory

open _root_.CategoryTheory.SimplicialCategory

variable {C : Type u₁} [Category.{v} C] [_root_.CategoryTheory.SimplicialCategory C]
  {D : Type u₂} [Category.{v} D] [_root_.CategoryTheory.SimplicialCategory D]

/-- First component of the `0`-simplex `homEquiv' X Y fg` in `sHom X Y` for a morphism `fg` in
`C × D`. -/
lemma homEquiv'_prod_fst (X Y : C × D) (fg : X ⟶ Y) :
    dsimp% (homEquiv' X Y fg).1 = homEquiv' X.1 Y.1 fg.1 :=
  rfl

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.SimplicialCategory.homEquiv'_prod_fst

/-- Second component of the `0`-simplex `homEquiv' X Y fg` in `sHom X Y` for a morphism `fg` in
`C × D`. -/
lemma homEquiv'_prod_snd (X Y : C × D) (fg : X ⟶ Y) :
    dsimp% (homEquiv' X Y fg).2 = homEquiv' X.2 Y.2 fg.2 :=
  rfl

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.SimplicialCategory.homEquiv'_prod_snd

/-- First component of `(homEquiv' X Y).symm xy` for a `0`-simplex `xy` in `sHom X Y` of `C × D`. -/
lemma homEquiv'_prod_symm_fst (X Y : C × D) (xy : sHom X Y _⦋0⦌) :
    dsimp% ((homEquiv' X Y).symm xy).1 = (homEquiv' X.1 Y.1).symm xy.1 := by
  apply (homEquiv' X.1 Y.1).injective
  rw [← homEquiv'_prod_fst X Y ((homEquiv' X Y).symm xy), Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.SimplicialCategory.homEquiv'_prod_symm_fst

/-- Second component of `(homEquiv' X Y).symm xy` for a `0`-simplex `xy` in `sHom X Y` of
`C × D`. -/
lemma homEquiv'_prod_symm_snd (X Y : C × D) (xy : sHom X Y _⦋0⦌) :
    dsimp% ((homEquiv' X Y).symm xy).2 = (homEquiv' X.2 Y.2).symm xy.2 := by
  apply (homEquiv' X.2 Y.2).injective
  rw [← homEquiv'_prod_snd X Y ((homEquiv' X Y).symm xy), Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [simp, grind =] PaperLib.CategoryTheory.SimplicialCategory.homEquiv'_prod_symm_snd

/-- Local Kan permanence: if every mapping simplicial set of `C` and of `D` is a Kan complex, then
every mapping simplicial set of `C × D` is a Kan complex, so `SimplicialNerve (C × D)` is a
quasicategory by `SimplicialNerve.quasicategory`. -/
theorem instKanComplexHomProd
    [∀ a b : C, _root_.SSet.KanComplex (a ⟶[_root_.SSet] b)]
    [∀ a b : D, _root_.SSet.KanComplex (a ⟶[_root_.SSet] b)] (x y : C × D) :
    _root_.SSet.KanComplex (x ⟶[_root_.SSet] y) :=
  inferInstanceAs (_root_.SSet.KanComplex ((x.1 ⟶[_root_.SSet] y.1) ⊗ (x.2 ⟶[_root_.SSet] y.2)))

scoped[PaperLib.CategoryTheory.SimplicialNerve]
attribute [instance] PaperLib.CategoryTheory.SimplicialCategory.instKanComplexHomProd

end SimplicialCategory

namespace nerve

section TensorIso

variable (C D : Type u) [Category.{v} C] [Category.{v} D]

/-- The ordinary nerve preserves binary Cartesian products: `nerve (C × D) ≅ nerve C ⊗ nerve D` in
`SSet`. -/
def tensorIso : _root_.CategoryTheory.nerve (C × D) ≅
    _root_.CategoryTheory.nerve C ⊗ _root_.CategoryTheory.nerve D where
  hom := lift (nerveMap (_root_.CategoryTheory.Prod.fst C D))
    (nerveMap (_root_.CategoryTheory.Prod.snd C D))
  inv :=
    { app := fun _ ↦ ↾fun FG ↦ FG.1.prod' FG.2
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext Δ G
    exact _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Prod.ext
      ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      ext Δ ⟨F, G⟩
      exact _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [Category.assoc, lift_snd, Category.id_comp]
      ext Δ ⟨F, G⟩
      exact _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
        ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Postcomposing `(nerve.tensorIso C D).hom` with the first projection yields
`nerveMap (Prod.fst C D)`. -/
@[reassoc (attr := simp)]
lemma tensorIso_hom_fst :
    (tensorIso C D).hom ≫ fst (_root_.CategoryTheory.nerve C) (_root_.CategoryTheory.nerve D) =
      nerveMap (_root_.CategoryTheory.Prod.fst C D) :=
  lift_fst _ _

/-- Postcomposing `(nerve.tensorIso C D).hom` with the second projection yields
`nerveMap (Prod.snd C D)`. -/
@[reassoc (attr := simp)]
lemma tensorIso_hom_snd :
    (tensorIso C D).hom ≫ snd (_root_.CategoryTheory.nerve C) (_root_.CategoryTheory.nerve D) =
      nerveMap (_root_.CategoryTheory.Prod.snd C D) :=
  lift_snd _ _

/-- On simplices, `(nerve.tensorIso C D).inv` pairs two composable-arrow diagrams via
`Functor.prod'`. -/
@[simp, grind =]
lemma tensorIso_inv_app_apply (Δ : SimplexCategoryᵒᵖ)
    (FG : (_root_.CategoryTheory.nerve C ⊗ _root_.CategoryTheory.nerve D).obj Δ) :
    dsimp% (tensorIso C D).inv.app Δ FG = FG.1.prod' FG.2 := by
  rfl

/-- Naturality of `nerve.tensorIso` with respect to a pair of ordinary functors `(F, G)`. -/
@[reassoc (attr := simp)]
lemma nerveMap_prod_comp_tensorIso_hom {C' D' : Type u} [Category.{v} C'] [Category.{v} D']
    (F : C ⥤ C') (G : D ⥤ D') :
    nerveMap (F.prod G) ≫ (tensorIso C' D').hom =
      (tensorIso C D).hom ≫ (nerveMap F ⊗ₘ nerveMap G) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorIso_hom_fst, Category.assoc, tensorHom_fst,
      ← Category.assoc, tensorIso_hom_fst]
    rfl
  · rw [Category.assoc, tensorIso_hom_snd, Category.assoc, tensorHom_snd,
      ← Category.assoc, tensorIso_hom_snd]
    rfl

end TensorIso

end nerve

namespace SimplicialNerve

open _root_.CategoryTheory.SimplicialNerve

section ProdIso

variable (C D : Type u) [Category.{v} C] [_root_.CategoryTheory.SimplicialCategory C]
  [Category.{v} D] [_root_.CategoryTheory.SimplicialCategory D]

/-- The simplicial nerve preserves binary Cartesian products: for simplicial categories `C` and `D`,
`SimplicialNerve (C × D) ≅ SimplicialNerve C ⊗ SimplicialNerve D` in `SSet`. -/
def prodIso :
    _root_.CategoryTheory.SimplicialNerve (C × D) ≅
      _root_.CategoryTheory.SimplicialNerve C ⊗ _root_.CategoryTheory.SimplicialNerve D where
  hom := lift (simplicialNerveMap (EnrichedFunctor.fst _root_.SSet C D))
    (simplicialNerveMap (EnrichedFunctor.snd _root_.SSet C D))
  inv :=
    { app := fun _ ↦ ↾fun FG ↦ EnrichedFunctor.prod FG.1 FG.2
      naturality := fun _ _ f ↦ by
        ext ⟨F, G⟩
        exact EnrichedFunctor.comp_prod
          (SimplicialThickening.functor f.unop.toOrderHom.uliftMap) F G }
  hom_inv_id := by
    ext Δ H
    change EnrichedFunctor.prod
      ((simplicialNerveMap (EnrichedFunctor.fst _root_.SSet C D)).app Δ H)
      ((simplicialNerveMap (EnrichedFunctor.snd _root_.SSet C D)).app Δ H) = H
    rw [simplicialNerveMap_app, simplicialNerveMap_app]
    exact EnrichedFunctor.comp_fst_prod_comp_snd H
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      ext Δ ⟨F, G⟩
      exact (simplicialNerveMap_app (EnrichedFunctor.fst _root_.SSet C D) Δ
        (EnrichedFunctor.prod (F : _root_.CategoryTheory.EnrichedFunctor _root_.SSet _ C) G)).trans
        (EnrichedFunctor.prod_comp_fst F G)
    · rw [Category.assoc, lift_snd, Category.id_comp]
      ext Δ ⟨F, G⟩
      exact (simplicialNerveMap_app (EnrichedFunctor.snd _root_.SSet C D) Δ
        (EnrichedFunctor.prod (F : _root_.CategoryTheory.EnrichedFunctor _root_.SSet _ C) G)).trans
        (EnrichedFunctor.prod_comp_snd F G)

/-- Postcomposing `(prodIso C D).hom` with the first Cartesian projection equals
`simplicialNerveMap (EnrichedFunctor.fst SSet C D)`. -/
@[reassoc (attr := simp)]
theorem prodIso_hom_fst :
    (prodIso C D).hom ≫
        fst (_root_.CategoryTheory.SimplicialNerve C) (_root_.CategoryTheory.SimplicialNerve D) =
      simplicialNerveMap (EnrichedFunctor.fst _root_.SSet C D) :=
  lift_fst _ _

/-- Postcomposing `(prodIso C D).hom` with the second Cartesian projection equals
`simplicialNerveMap (EnrichedFunctor.snd SSet C D)`. -/
@[reassoc (attr := simp)]
theorem prodIso_hom_snd :
    (prodIso C D).hom ≫
        snd (_root_.CategoryTheory.SimplicialNerve C) (_root_.CategoryTheory.SimplicialNerve D) =
      simplicialNerveMap (EnrichedFunctor.snd _root_.SSet C D) :=
  lift_snd _ _

/-- Composing `(prodIso C D).inv` with `simplicialNerveMap (EnrichedFunctor.fst SSet C D)` recovers
the first Cartesian projection `fst (SimplicialNerve C) (SimplicialNerve D)`. -/
@[reassoc (attr := simp)]
theorem prodIso_inv_simplicialNerveMap_fst :
    (prodIso C D).inv ≫ simplicialNerveMap (EnrichedFunctor.fst _root_.SSet C D) =
      fst (_root_.CategoryTheory.SimplicialNerve C) (_root_.CategoryTheory.SimplicialNerve D) := by
  rw [Iso.inv_comp_eq, prodIso_hom_fst]

/-- Composing `(prodIso C D).inv` with `simplicialNerveMap (EnrichedFunctor.snd SSet C D)` recovers
the second Cartesian projection `snd (SimplicialNerve C) (SimplicialNerve D)`. -/
@[reassoc (attr := simp)]
theorem prodIso_inv_simplicialNerveMap_snd :
    (prodIso C D).inv ≫ simplicialNerveMap (EnrichedFunctor.snd _root_.SSet C D) =
      snd (_root_.CategoryTheory.SimplicialNerve C) (_root_.CategoryTheory.SimplicialNerve D) := by
  rw [Iso.inv_comp_eq, prodIso_hom_snd]

/-- On simplices, the first component of `(prodIso C D).hom.app Δ H` postcomposes `H` with
`EnrichedFunctor.fst SSet C D`. -/
@[simp, grind =]
lemma prodIso_hom_app_fst (Δ : SimplexCategoryᵒᵖ)
    (H : (_root_.CategoryTheory.SimplicialNerve (C × D)).obj Δ) :
    dsimp% ((prodIso C D).hom.app Δ H).1 =
      H.comp _root_.SSet (EnrichedFunctor.fst _root_.SSet C D) := by
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso_hom_fst C D) Δ) H).trans
    (simplicialNerveMap_app _ Δ H)

/-- On simplices, the second component of `(prodIso C D).hom.app Δ H` postcomposes `H` with
`EnrichedFunctor.snd SSet C D`. -/
@[simp, grind =]
lemma prodIso_hom_app_snd (Δ : SimplexCategoryᵒᵖ)
    (H : (_root_.CategoryTheory.SimplicialNerve (C × D)).obj Δ) :
    dsimp% ((prodIso C D).hom.app Δ H).2 =
      H.comp _root_.SSet (EnrichedFunctor.snd _root_.SSet C D) := by
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso_hom_snd C D) Δ) H).trans
    (simplicialNerveMap_app _ Δ H)

/-- On simplices, `(prodIso C D).inv` pairs two simplices via `EnrichedFunctor.prod`. -/
@[simp, grind =]
lemma prodIso_inv_app_apply (Δ : SimplexCategoryᵒᵖ)
    (FG : (_root_.CategoryTheory.SimplicialNerve C ⊗
      _root_.CategoryTheory.SimplicialNerve D).obj Δ) :
    dsimp% (prodIso C D).inv.app Δ FG = EnrichedFunctor.prod FG.1 FG.2 := by
  rfl

variable {C D}

/-- Naturality of `SimplicialNerve.prodIso` with respect to a pair of enriched functors
`(F, G)`. -/
@[reassoc (attr := simp)]
theorem simplicialNerveMap_prodMap_comp_prodIso_hom
    {C' D' : Type u} [Category.{v} C'] [_root_.CategoryTheory.SimplicialCategory C']
    [Category.{v} D'] [_root_.CategoryTheory.SimplicialCategory D']
    (F : _root_.CategoryTheory.EnrichedFunctor _root_.SSet C C')
    (G : _root_.CategoryTheory.EnrichedFunctor _root_.SSet D D') :
    simplicialNerveMap (EnrichedFunctor.prodMap F G) ≫ (prodIso C' D').hom =
      (prodIso C D).hom ≫ (simplicialNerveMap F ⊗ₘ simplicialNerveMap G) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prodIso_hom_fst, ← simplicialNerveMap_comp,
      EnrichedFunctor.prodMap_comp_fst, simplicialNerveMap_comp, Category.assoc,
      tensorHom_fst, ← Category.assoc, prodIso_hom_fst]
  · rw [Category.assoc, prodIso_hom_snd, ← simplicialNerveMap_comp,
      EnrichedFunctor.prodMap_comp_snd, simplicialNerveMap_comp, Category.assoc,
      tensorHom_snd, ← Category.assoc, prodIso_hom_snd]

/-- Under `(prodIso C D).hom`, the simplicial nerve of a paired enriched functor
`EnrichedFunctor.prod F G` corresponds to the Cartesian pairing
`lift (simplicialNerveMap F) (simplicialNerveMap G)`. -/
@[reassoc (attr := simp)]
theorem simplicialNerveMap_prod_comp_prodIso_hom
    {E : Type u} [Category.{v} E] [_root_.CategoryTheory.SimplicialCategory E]
    (F : _root_.CategoryTheory.EnrichedFunctor _root_.SSet E C)
    (G : _root_.CategoryTheory.EnrichedFunctor _root_.SSet E D) :
    simplicialNerveMap (EnrichedFunctor.prod F G) ≫ (prodIso C D).hom =
      lift (simplicialNerveMap F) (simplicialNerveMap G) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prodIso_hom_fst, ← simplicialNerveMap_comp,
      EnrichedFunctor.prod_comp_fst, lift_fst]
  · rw [Category.assoc, prodIso_hom_snd, ← simplicialNerveMap_comp,
      EnrichedFunctor.prod_comp_snd, lift_snd]

variable (C D)

private lemma fromNerve_comp_simplicialNerveMap_of_eq
    {E₁ E₂ : Type u} [Category.{v} E₁] [_root_.CategoryTheory.SimplicialCategory E₁]
    [Category.{v} E₂] [_root_.CategoryTheory.SimplicialCategory E₂]
    (F : _root_.CategoryTheory.EnrichedFunctor _root_.SSet E₁ E₂) (F₀ : E₁ ⥤ E₂)
    (hobj : ∀ x, F.obj x = F₀.obj x)
    (hmap : ∀ {x y : E₁} (f : x ⟶ y),
      eHomEquiv _root_.SSet f ≫ F.map x y ≫ eqToHom (by rw [hobj, hobj]) =
        eHomEquiv _root_.SSet (F₀.map f)) :
    fromNerve E₁ ≫ simplicialNerveMap F = nerveMap F₀ ≫ fromNerve E₂ := by
  ext ⟨m⟩ G
  induction m using SimplexCategory.rec with | _ m
  simp only [TypeCat.Fun.toFun_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    simplicialNerveMap_app]
  refine (congrArg (fun H ↦ H.comp _root_.SSet F)
    (fromNerve_app_apply E₁ (op ⦋m⦌) G)).trans ?_
  refine (?_ : _ = SimplicialThickening.ofFunctor _).trans
    (fromNerve_app_apply E₂ (op ⦋m⦌) ((nerveMap F₀).app (op ⦋m⦌) G)).symm
  refine _root_.CategoryTheory.EnrichedFunctor.ext _root_.SSet
    (fun i ↦ hobj (G.obj i.as.down)) fun i j ↦ ?_
  by_cases h : i.as ≤ j.as
  · change ((SimplicialThickening.ofFunctor _).map i j ≫ F.map _ _) ≫ _ =
      (SimplicialThickening.ofFunctor _).map i j
    rw [SimplicialThickening.ofFunctor_map_eq _ h, SimplicialThickening.ofFunctor_map_eq _ h]
    exact (Category.assoc _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·) (hmap _)))
  · ext k p
    exact absurd (SimplicialThickening.Path.le (p.obj 0)) h

/-- Compatibility of `SimplicialNerve.prodIso` with `SimplicialNerve.fromNerve` and
`PaperLib.CategoryTheory.nerve.tensorIso`. -/
@[reassoc (attr := simp)]
theorem fromNerve_comp_prodIso_hom :
    fromNerve (C × D) ≫ (prodIso C D).hom =
      (nerve.tensorIso C D).hom ≫ (fromNerve C ⊗ₘ fromNerve D) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prodIso_hom_fst, Category.assoc, tensorHom_fst,
      ← Category.assoc, nerve.tensorIso_hom_fst]
    exact fromNerve_comp_simplicialNerveMap_of_eq (EnrichedFunctor.fst _root_.SSet C D)
      (_root_.CategoryTheory.Prod.fst C D) (fun _ ↦ rfl) fun f ↦ by simp
  · rw [Category.assoc, prodIso_hom_snd, Category.assoc, tensorHom_snd,
      ← Category.assoc, nerve.tensorIso_hom_snd]
    exact fromNerve_comp_simplicialNerveMap_of_eq (EnrichedFunctor.snd _root_.SSet C D)
      (_root_.CategoryTheory.Prod.snd C D) (fun _ ↦ rfl) fun f ↦ by simp

/-- Inverse compatibility of `(prodIso C D).inv` with `SimplicialNerve.fromNerve` and
`PaperLib.CategoryTheory.nerve.tensorIso`. -/
@[reassoc (attr := simp)]
theorem tensorHom_fromNerve_comp_prodIso_inv :
    (fromNerve C ⊗ₘ fromNerve D) ≫ (prodIso C D).inv =
      (nerve.tensorIso C D).inv ≫ fromNerve (C × D) := by
  rw [Iso.comp_inv_eq, Category.assoc, fromNerve_comp_prodIso_hom, Iso.inv_hom_id_assoc]

/-- On vertices, `(prodIso C D).hom` maps `(vertexEquiv (C × D)).symm x` to the pair
`((vertexEquiv C).symm x.1, (vertexEquiv D).symm x.2)`. -/
@[simp, grind =]
theorem prodIso_hom_app_vertexEquiv_symm (x : C × D) :
    dsimp% (prodIso C D).hom.app (op ⦋0⦌) ((vertexEquiv (C × D)).symm x) =
      ((vertexEquiv C).symm x.1, (vertexEquiv D).symm x.2) := by
  rw [vertexEquiv_symm_apply, vertexEquiv_symm_apply, vertexEquiv_symm_apply]
  let s : _root_.CategoryTheory.nerve (C × D) _⦋0⦌ := nerveEquiv.symm x
  have h : ((fromNerve (C × D) ≫ (prodIso C D).hom).app (op ⦋0⦌)) s =
      (((nerve.tensorIso C D).hom ≫ (fromNerve C ⊗ₘ fromNerve D)).app (op ⦋0⦌)) s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fromNerve_comp_prodIso_hom C D) (op ⦋0⦌)) s
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h.trans (Prod.ext
    (congrArg ((fromNerve C).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    (congrArg ((fromNerve D).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))

/-- On vertices, `(prodIso C D).inv` maps `((vertexEquiv C).symm x, (vertexEquiv D).symm y)` to
`(vertexEquiv (C × D)).symm (x, y)`. -/
@[simp, grind =]
theorem prodIso_inv_app_vertexEquiv_symm (x : C) (y : D) :
    dsimp% (prodIso C D).inv.app (op ⦋0⦌) ((vertexEquiv C).symm x, (vertexEquiv D).symm y) =
      (vertexEquiv (C × D)).symm (x, y) := by
  exact (congrArg ((prodIso C D).inv.app (op ⦋0⦌))
    (prodIso_hom_app_vertexEquiv_symm C D (x, y)).symm).trans
    (Iso.hom_inv_id_app_apply (prodIso C D) (op ⦋0⦌) _)

section NonVacuity

/-- Non-vacuity witness on the nontrivial product simplicial category
`SimplicialThickening (Fin 2) × SimplicialThickening (Fin 2)`: it has distinct vertices `(⟨0⟩, ⟨0⟩)`
and `(⟨1⟩, ⟨1⟩)`, a diagonal morphism `(⟨0⟩, ⟨0⟩) ⟶ (⟨1⟩, ⟨1⟩)` whose image edge in
`SimplicialNerve (SimplicialThickening (Fin 2) × SimplicialThickening (Fin 2))` projects under
`prodIso` to the pair of non-identity edges on each factor, and no anti-diagonal morphism
`(⟨1⟩, ⟨0⟩) ⟶ (⟨0⟩, ⟨1⟩)`. -/
theorem exists_nontrivial_prodIso_fin_two :
    let T := SimplicialThickening (Fin 2)
    Nontrivial (T × T) ∧
      (∃ (f : ((⟨0⟩, ⟨0⟩) : T × T) ⟶ (⟨1⟩, ⟨1⟩)),
        ((prodIso T T).hom.app (op ⦋1⦌) (edgeMk f).edge).1 = (edgeMk f.1).edge ∧
        ((prodIso T T).hom.app (op ⦋1⦌) (edgeMk f).edge).2 = (edgeMk f.2).edge) ∧
      IsEmpty (((⟨1⟩, ⟨0⟩) : SimplicialThickening (Fin 2) × SimplicialThickening (Fin 2)) ⟶
        (⟨0⟩, ⟨1⟩)) := by
  dsimp only
  refine ⟨⟨⟨(⟨0⟩, ⟨0⟩), (⟨1⟩, ⟨1⟩), fun h ↦ by cases h⟩⟩, ?_, ?_⟩
  · let f₀₁ : (⟨0⟩ : SimplicialThickening (Fin 2)) ⟶ ⟨1⟩ :=
      SimplicialThickening.Path.Icc (Fin.zero_le 1)
    let s : _root_.CategoryTheory.nerve
        (SimplicialThickening (Fin 2) × SimplicialThickening (Fin 2)) _⦋1⦌ :=
      ComposableArrows.mk₁ (_root_.CategoryTheory.Prod.mkHom f₀₁ f₀₁)
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fromNerve_comp_prodIso_hom
        (SimplicialThickening (Fin 2)) (SimplicialThickening (Fin 2))) (op ⦋1⦌)) s
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
      NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    refine ⟨_root_.CategoryTheory.Prod.mkHom f₀₁ f₀₁, ?_, ?_⟩
    · rw [edgeMk_edge, edgeMk_edge]
      refine (congrArg _root_.Prod.fst h).trans ?_
      dsimp only [_root_.SSet.tensorHom_app_apply]
      exact congrArg ((fromNerve (SimplicialThickening (Fin 2))).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    · rw [edgeMk_edge, edgeMk_edge]
      refine (congrArg _root_.Prod.snd h).trans ?_
      dsimp only [_root_.SSet.tensorHom_app_apply]
      exact congrArg ((fromNerve (SimplicialThickening (Fin 2))).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact ⟨fun fg ↦ absurd (SimplicialThickening.Path.le fg.1) (by decide)⟩

end NonVacuity

end ProdIso

/-- If `C` and `D` are locally Kan simplicial categories, then `SimplicialNerve (C × D)` is a
quasicategory. -/
theorem quasicategory_prod {C : Type u₁} [Category.{v} C]
    [_root_.CategoryTheory.SimplicialCategory C]
    {D : Type u₂} [Category.{v} D] [_root_.CategoryTheory.SimplicialCategory D]
    [∀ a b : C, _root_.SSet.KanComplex (a ⟶[_root_.SSet] b)]
    [∀ a b : D, _root_.SSet.KanComplex (a ⟶[_root_.SSet] b)] :
    _root_.SSet.Quasicategory (_root_.CategoryTheory.SimplicialNerve (C × D)) :=
  _root_.CategoryTheory.SimplicialNerve.quasicategory (C × D)

end SimplicialNerve

end ScopedUsers

end PaperLib.CategoryTheory
