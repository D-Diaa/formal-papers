/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.CategoryTheory.Filtered.Comparison

/-!
# Filtered Comparison Isomorphisms, Duality, and Canonical Evaluation

Let `J` be a filtered category, possibly empty, and let `F : J ⥤ C` send every morphism of `J` to
an isomorphism in `C`. Any two objects `i j : J` map to a common object `k` via a cospan
`u : i ⟶ k` and `v : j ⟶ k`, and the composite `F.map u ≫ inv (F.map v)` is independent of the
choice of `k`, `u`, and `v`. This yields canonical comparison isomorphisms
`PaperLib.CategoryTheory.Functor.filteredComparison F i j : F.obj i ≅ F.obj j` dual to
`TauCeti`'s `CategoryTheory.Functor.cofilteredComparison`.

We establish the cocycle, naturality, functoriality, and opposite-category duality API connecting
`filteredComparison` and `cofilteredComparison`, bridge morphism-inverting functors to Mathlib's
`IsEventuallyConstantFrom` and `IsEventuallyConstantTo` infrastructure to obtain canonical colimit
and limit evaluation isomorphisms (`colimitEvalIso` and `limitEvalIso`), and provide explicit
nontrivial examples on `ℕ ⥤ Type` together with a sharpness counterexample on
`WalkingParallelPair ⥤ Type` showing that filteredness and cofilteredness cannot be dropped.

## Main definitions

* `PaperLib.CategoryTheory.Functor.filteredComparison`: canonical comparison isomorphism
  `F.obj i ≅ F.obj j` for a morphism-inverting functor out of a filtered-or-empty category.
* `PaperLib.CategoryTheory.Functor.colimitEvalIso`,
  `PaperLib.CategoryTheory.Functor.limitEvalIso`: canonical colimit and limit evaluation
  isomorphisms for morphism-inverting diagrams over filtered and cofiltered categories.
* `PaperLib.CategoryTheory.natShiftIntFunctor`,
  `PaperLib.CategoryTheory.parallelPairSignFunctor`,
  `PaperLib.CategoryTheory.parallelPairSignCocone`,
  `PaperLib.CategoryTheory.isColimitParallelPairSignCocone`: concrete nontrivial functor examples
  and a non-filtered, non-cofiltered sharpness counterexample on `WalkingParallelPair ⥤ Type`.

## Main results

* `PaperLib.CategoryTheory.Functor.filteredComparison_hom_eq`,
  `PaperLib.CategoryTheory.Functor.filteredComparison_hom_eq_map`,
  `PaperLib.CategoryTheory.Functor.filteredComparison_inv_eq_map`,
  `PaperLib.CategoryTheory.Functor.cofilteredComparison_inv_eq_map`: cospan-independence and
  agreement with `F.map` on morphisms.
* `PaperLib.CategoryTheory.Functor.filteredComparison_refl`,
  `PaperLib.CategoryTheory.Functor.filteredComparison_trans`,
  `PaperLib.CategoryTheory.Functor.filteredComparison_symm`,
  `PaperLib.CategoryTheory.Functor.filteredComparison_comp`,
  `PaperLib.CategoryTheory.Functor.filteredComparison_hom_comp_app`: groupoid cocycle laws,
  functoriality, and compatibility with natural transformations along functors between
  filtered-or-empty categories.
* `PaperLib.CategoryTheory.Functor.isIso_op_map`,
  `PaperLib.CategoryTheory.Functor.op_filteredComparison_unop`,
  `PaperLib.CategoryTheory.Functor.op_cofilteredComparison_unop`: opposite-category duality between
  `filteredComparison` and `cofilteredComparison`.
* `PaperLib.CategoryTheory.Functor.isEventuallyConstantFrom_of_isIso`,
  `PaperLib.CategoryTheory.IsFiltered.isEventuallyConstant_of_isIso`,
  `PaperLib.CategoryTheory.Functor.isEventuallyConstantTo_of_isIso`,
  `PaperLib.CategoryTheory.IsCofiltered.isEventuallyConstant_of_isIso`: bridges to eventually
  constant functors.
* `PaperLib.CategoryTheory.Functor.hasColimit_of_isFiltered_of_isIso`,
  `PaperLib.CategoryTheory.Functor.isIso_ι_app_of_isColimit`,
  `PaperLib.CategoryTheory.Functor.colimitEvalIso_trans_symm`,
  `PaperLib.CategoryTheory.Functor.hasLimit_of_isCofiltered_of_isIso`,
  `PaperLib.CategoryTheory.Functor.isIso_π_app_of_isLimit`,
  `PaperLib.CategoryTheory.Functor.symm_trans_limitEvalIso`: existence of colimits and limits,
  invertibility of cone/cocone legs, and factorization of comparison isomorphisms.
* `PaperLib.CategoryTheory.natShiftIntFunctor_filteredComparison_hom_apply`,
  `PaperLib.CategoryTheory.exists_ne_parallelPairSignFunctor_span`,
  `PaperLib.CategoryTheory.not_isIso_parallelPairSignFunctor_ι_app_one`: explicit nontrivial
  evaluations and non-cofiltered/non-filtered sharpness obstructions.

## Implementation notes

The instance `PaperLib.CategoryTheory.Functor.isIso_op_map` and the `@[simp]` attributes on lemmas
whose left-hand side consists solely of upstream `Mathlib` or `TauCeti` symbols
(`PaperLib.CategoryTheory.Functor.op_cofilteredComparison_unop`,
`PaperLib.CategoryTheory.Functor.op_cofilteredComparison_hom_unop`,
`PaperLib.CategoryTheory.Functor.π_app_comp_cofilteredComparison_hom`, and
`PaperLib.CategoryTheory.Functor.π_app_comp_cofilteredComparison_hom_assoc`) are scoped to
`PaperLib.CategoryTheory.Limits.Filtered` (activate with
`open scoped PaperLib.CategoryTheory.Limits.Filtered`).

## References

* [M. Artin, A. Grothendieck, and J. L. Verdier (eds.), *Théorie des topos et cohomologie étale
  des schémas (SGA 4), Tome 1*][sga-4-tome-1] (1972), Lecture Notes in Mathematics 269, Springer,
  Exposé I, doi:10.1007/BFb0081551, Zbl 0234.00007.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapter 3, doi:10.1007/3-540-27950-4.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, Chapter IX, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2, MR1712872.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, Chapter 3,
  ISBN 048680903X.

## Tags

filtered category, cofiltered category, comparison isomorphism, eventually constant functor,
colimit, limit
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace PaperLib.CategoryTheory

section General

variable {J C : Type*} [Category* J] [Category* C]

namespace Functor

/-- The opposite functor `F.op` sends a morphism `f` to an isomorphism whenever `F` sends `f.unop`
to an isomorphism. -/
theorem isIso_op_map (F : J ⥤ C) {X Y : Jᵒᵖ} (f : X ⟶ Y) [IsIso (F.map f.unop)] :
    IsIso (F.op.map f) :=
  inferInstanceAs (IsIso (F.map f.unop).op)

scoped[PaperLib.CategoryTheory.Limits.Filtered] attribute [instance]
  PaperLib.CategoryTheory.Functor.isIso_op_map

open scoped PaperLib.CategoryTheory.Limits.Filtered

section FilteredComparison

open _root_.CategoryTheory.IsFiltered

variable [IsFilteredOrEmpty J] (F : J ⥤ C) [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)]

/-- The canonical comparison isomorphism `F.obj i ≅ F.obj j` for a functor out of a
filtered-or-empty category sending every morphism to an isomorphism, computed through the canonical
cospan `IsFiltered.leftToMax i j` and `IsFiltered.rightToMax i j`. By
`filteredComparison_hom_eq`, any other cospan out of `i` and `j` computes the same isomorphism. -/
@[expose]
noncomputable def filteredComparison (i j : J) : F.obj i ≅ F.obj j :=
  asIso (F.map (leftToMax i j)) ≪≫ (asIso (F.map (rightToMax i j))).symm

/-- Definitional expansion of `PaperLib.CategoryTheory.Functor.filteredComparison` in terms of
`IsFiltered.leftToMax` and `IsFiltered.rightToMax`. -/
theorem filteredComparison_def (i j : J) :
    filteredComparison F i j =
      asIso (F.map (leftToMax i j)) ≪≫ (asIso (F.map (rightToMax i j))).symm :=
  rfl

/-- The filtered comparison isomorphism is computed by `F.map u ≫ inv (F.map v)` for any cospan
`u : i ⟶ k` and `v : j ⟶ k` in `J`. -/
theorem filteredComparison_hom_eq {i j k : J} (u : i ⟶ k) (v : j ⟶ k) :
    (filteredComparison F i j).hom = F.map u ≫ _root_.CategoryTheory.inv (F.map v) := by
  have : IsFiltered J := { nonempty := ⟨j⟩ }
  have h : F.IsEventuallyConstantFrom j := fun _ _ ↦ inferInstance
  have inv_eq {l : J} (β : j ⟶ l) :
      (h.isoMap β ⟨𝟙 j⟩).inv = _root_.CategoryTheory.inv (F.map β) :=
    IsIso.eq_inv_of_hom_inv_id (h.isoMap_hom_inv_id β _)
  have h₁ := h.coconeιApp_eq i _ (leftToMax i j) (rightToMax i j)
  have h₂ := h.coconeιApp_eq i k u v
  rw [inv_eq] at h₁ h₂
  simpa [filteredComparison, ← h₁] using h₂

/-- On any morphism `u : i ⟶ j` of `J`, the forward morphism of `filteredComparison F i j` agrees
with `F.map u`. -/
theorem filteredComparison_hom_eq_map {i j : J} (u : i ⟶ j) :
    (filteredComparison F i j).hom = F.map u := by
  simpa only [F.map_id, IsIso.inv_id, Category.comp_id] using
    filteredComparison_hom_eq F u (𝟙 j)

/-- Reflexivity of `filteredComparison` at an object `i : J`. -/
@[simp, grind =]
theorem filteredComparison_refl (i : J) : filteredComparison F i i = Iso.refl _ := by
  ext
  simpa only [Iso.refl_hom, F.map_id] using filteredComparison_hom_eq_map F (𝟙 i)

/-- The cocycle law for filtered comparison isomorphisms across three objects of `J`. -/
@[simp, grind =]
theorem filteredComparison_trans (i j k : J) :
    filteredComparison F i j ≪≫ filteredComparison F j k = filteredComparison F i k := by
  let w : max i j ⟶ max (max i j) k := leftToMax _ _
  ext
  simp only [Iso.trans_hom,
    filteredComparison_hom_eq F (leftToMax i j ≫ w) (rightToMax i j ≫ w),
    filteredComparison_hom_eq F (rightToMax i j ≫ w) (rightToMax (max i j) k),
    filteredComparison_hom_eq F (leftToMax i j ≫ w) (rightToMax (max i j) k),
    Category.assoc, IsIso.inv_hom_id_assoc]

/-- Composition of forward morphisms of `filteredComparison` follows the cocycle law. -/
@[reassoc (attr := simp)]
theorem filteredComparison_hom_comp_hom (i j k : J) :
    (filteredComparison F i j).hom ≫ (filteredComparison F j k).hom =
      (filteredComparison F i k).hom :=
  congr_arg Iso.hom (filteredComparison_trans F i j k)

/-- Precomposing `(filteredComparison F j k).hom` with `F.map u` yields
`(filteredComparison F i k).hom`. -/
@[reassoc (attr := simp)]
theorem map_comp_filteredComparison_hom {i j : J} (u : i ⟶ j) (k : J) :
    F.map u ≫ (filteredComparison F j k).hom = (filteredComparison F i k).hom := by
  rw [← filteredComparison_hom_eq_map F u, filteredComparison_hom_comp_hom]

/-- Postcomposing `(filteredComparison F i j).hom` with `F.map v` yields
`(filteredComparison F i k).hom`. -/
@[reassoc (attr := simp)]
theorem filteredComparison_hom_comp_map (i : J) {j k : J} (v : j ⟶ k) :
    (filteredComparison F i j).hom ≫ F.map v = (filteredComparison F i k).hom := by
  rw [← filteredComparison_hom_eq_map F v, filteredComparison_hom_comp_hom]

/-- The inverse morphism of `filteredComparison F i j` equals
`(filteredComparison F j i).hom`. -/
@[simp, grind =]
theorem filteredComparison_inv (i j : J) :
    (filteredComparison F i j).inv = (filteredComparison F j i).hom :=
  Iso.inv_ext
    (by simp only [filteredComparison_hom_comp_hom, filteredComparison_refl, Iso.refl_hom])

/-- Symmetry of `filteredComparison`: inverting exchanges `i` and `j`. -/
@[simp, grind =]
theorem filteredComparison_symm (i j : J) :
    (filteredComparison F i j).symm = filteredComparison F j i := by
  ext
  simp only [Iso.symm_hom, filteredComparison_inv]

/-- On any morphism `v : j ⟶ i` of `J`, the inverse morphism of `filteredComparison F i j` agrees
with `F.map v`. -/
theorem filteredComparison_inv_eq_map {i j : J} (v : j ⟶ i) :
    (filteredComparison F i j).inv = F.map v := by
  rw [filteredComparison_inv, filteredComparison_hom_eq_map F v]

/-- Postcomposing `F` with any functor `H : C ⥤ D` carries filtered comparison isomorphisms to
filtered comparison isomorphisms. -/
@[simp]
theorem filteredComparison_comp {D : Type*} [Category* D] (H : C ⥤ D) (i j : J) :
    filteredComparison (F ⋙ H) i j = H.mapIso (filteredComparison F i j) := by
  ext
  simp only [filteredComparison_hom_eq _ (leftToMax i j) (rightToMax i j),
    _root_.CategoryTheory.Functor.comp_map, Functor.mapIso_hom, Functor.map_comp,
    Functor.map_inv]

/-- Filtered comparison isomorphisms commute with any natural transformation `τ : F ⟶ G ⋙ F'`
along a functor `G : J ⥤ J'` between filtered-or-empty categories. -/
@[reassoc]
theorem filteredComparison_hom_comp_app {J' : Type*} [Category* J'] [IsFilteredOrEmpty J']
    (G : J ⥤ J') (F' : J' ⥤ C) [∀ (i j : J') (f : i ⟶ j), IsIso (F'.map f)]
    (τ : F ⟶ G ⋙ F') (i j : J) :
    (filteredComparison F i j).hom ≫ τ.app j =
      τ.app i ≫ (filteredComparison F' (G.obj i) (G.obj j)).hom := by
  have hu := τ.naturality (leftToMax i j)
  have hv := τ.naturality (rightToMax i j)
  dsimp at hu hv
  have hv' :
      _root_.CategoryTheory.inv (F.map (rightToMax i j)) ≫ τ.app j =
        τ.app (max i j) ≫ _root_.CategoryTheory.inv (F'.map (G.map (rightToMax i j))) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hv, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [filteredComparison_hom_eq F (leftToMax i j) (rightToMax i j),
    filteredComparison_hom_eq F' (G.map (leftToMax i j)) (G.map (rightToMax i j)),
    Category.assoc, hv', ← Category.assoc, hu, Category.assoc]

end FilteredComparison

section CofilteredComplement

variable [IsCofilteredOrEmpty J] (F : J ⥤ C) [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)]

/-- On any morphism `v : j ⟶ i` of a cofiltered-or-empty category `J`, the inverse morphism of
`F.cofilteredComparison i j` agrees with `F.map v`. -/
theorem cofilteredComparison_inv_eq_map {i j : J} (v : j ⟶ i) :
    (F.cofilteredComparison i j).inv = F.map v := by
  rw [F.cofilteredComparison_inv, F.cofilteredComparison_hom_eq_map v]

end CofilteredComplement

section OppositeDuality

open scoped PaperLib.CategoryTheory.Limits.Filtered

/-- Duality between `filteredComparison` on `F.op` and `cofilteredComparison` on `F` when `J` is
cofiltered or empty: unopposing `filteredComparison F.op (op j) (op i)` recovers
`F.cofilteredComparison i j`. -/
@[simp]
theorem op_filteredComparison_unop [IsCofilteredOrEmpty J] (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] (i j : J) :
    (filteredComparison F.op (op j) (op i)).unop = F.cofilteredComparison i j := by
  let u := _root_.CategoryTheory.IsCofiltered.minToLeft i j
  let v := _root_.CategoryTheory.IsCofiltered.minToRight i j
  ext
  rw [Iso.unop_hom, filteredComparison_hom_eq F.op v.op u.op, F.cofilteredComparison_hom_eq u v]
  simp only [unop_comp, _root_.CategoryTheory.Functor.op_map, Quiver.Hom.unop_op, unop_inv]

/-- Forward-morphism version of `op_filteredComparison_unop`. -/
@[simp]
theorem op_filteredComparison_hom_unop [IsCofilteredOrEmpty J] (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] (i j : J) :
    (filteredComparison F.op (op j) (op i)).hom.unop = (F.cofilteredComparison i j).hom :=
  congr_arg Iso.hom (op_filteredComparison_unop F i j)

/-- Duality between `cofilteredComparison` on `F.op` and `filteredComparison` on `F` when `J` is
filtered or empty: unopposing `F.op.cofilteredComparison (op j) (op i)` recovers
`filteredComparison F i j`. -/
theorem op_cofilteredComparison_unop [IsFilteredOrEmpty J] (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] (i j : J) :
    (F.op.cofilteredComparison (op j) (op i)).unop = filteredComparison F i j := by
  let u := _root_.CategoryTheory.IsFiltered.leftToMax i j
  let v := _root_.CategoryTheory.IsFiltered.rightToMax i j
  ext
  rw [Iso.unop_hom, F.op.cofilteredComparison_hom_eq v.op u.op, filteredComparison_hom_eq F u v]
  simp only [unop_comp, _root_.CategoryTheory.Functor.op_map, Quiver.Hom.unop_op, unop_inv]

scoped[PaperLib.CategoryTheory.Limits.Filtered] attribute [simp]
  PaperLib.CategoryTheory.Functor.op_cofilteredComparison_unop

/-- Forward-morphism version of `op_cofilteredComparison_unop`. -/
theorem op_cofilteredComparison_hom_unop [IsFilteredOrEmpty J] (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] (i j : J) :
    (F.op.cofilteredComparison (op j) (op i)).hom.unop = (filteredComparison F i j).hom :=
  congr_arg Iso.hom (op_cofilteredComparison_unop F i j)

scoped[PaperLib.CategoryTheory.Limits.Filtered] attribute [simp]
  PaperLib.CategoryTheory.Functor.op_cofilteredComparison_hom_unop

end OppositeDuality

section EventuallyConstant

/-- A functor sending every morphism of `J` to an isomorphism is eventually constant from every
object `i : J`. -/
theorem isEventuallyConstantFrom_of_isIso (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] (i : J) :
    F.IsEventuallyConstantFrom i :=
  fun _ _ ↦ inferInstance

/-- A functor sending every morphism of `J` to an isomorphism is eventually constant to every
object `i : J`. -/
theorem isEventuallyConstantTo_of_isIso (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] (i : J) :
    F.IsEventuallyConstantTo i :=
  fun _ _ ↦ inferInstance

end EventuallyConstant

end Functor

/-- A morphism-inverting functor out of a nonempty category satisfies
`IsFiltered.IsEventuallyConstant`. -/
theorem IsFiltered.isEventuallyConstant_of_isIso [Nonempty J] (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] :
    _root_.CategoryTheory.IsFiltered.IsEventuallyConstant F :=
  let ⟨i⟩ := ‹Nonempty J›
  ⟨⟨i, Functor.isEventuallyConstantFrom_of_isIso F i⟩⟩

/-- A morphism-inverting functor out of a nonempty category satisfies
`IsCofiltered.IsEventuallyConstant`. -/
theorem IsCofiltered.isEventuallyConstant_of_isIso [Nonempty J] (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] :
    _root_.CategoryTheory.IsCofiltered.IsEventuallyConstant F :=
  let ⟨i⟩ := ‹Nonempty J›
  ⟨⟨i, Functor.isEventuallyConstantTo_of_isIso F i⟩⟩

namespace Functor

section ColimitEvaluation

/-- Every cocone over a morphism-inverting functor on a filtered-or-empty category is compatible
with `filteredComparison`. -/
@[reassoc (attr := simp)]
theorem filteredComparison_hom_comp_ι_app [IsFilteredOrEmpty J] (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] (c : Cocone F) (i j : J) :
    (filteredComparison F i j).hom ≫ c.ι.app j = c.ι.app i := by
  let u := _root_.CategoryTheory.IsFiltered.leftToMax i j
  let v := _root_.CategoryTheory.IsFiltered.rightToMax i j
  have hv : _root_.CategoryTheory.inv (F.map v) ≫ c.ι.app j =
      c.ι.app (_root_.CategoryTheory.IsFiltered.max i j) := by
    rw [IsIso.inv_comp_eq, c.w v]
  rw [filteredComparison_hom_eq F u v, Category.assoc, hv, c.w u]

variable [_root_.CategoryTheory.IsFiltered J] (F : J ⥤ C)
  [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)]

/-- Any functor out of a filtered category sending every morphism to an isomorphism admits a
colimit. -/
theorem hasColimit_of_isFiltered_of_isIso : HasColimit F :=
  let ⟨i⟩ := _root_.CategoryTheory.IsFiltered.nonempty (C := J)
  (isEventuallyConstantFrom_of_isIso F i).hasColimit

/-- For any colimit cocone `c` of a morphism-inverting functor `F` on a filtered category `J`,
every coprojection `c.ι.app i` is an isomorphism. -/
theorem isIso_ι_app_of_isColimit {c : Cocone F} (hc : IsColimit c) (i : J) :
    IsIso (c.ι.app i) :=
  (isEventuallyConstantFrom_of_isIso F i).isIso_ι_of_isColimit hc

/-- The canonical evaluation isomorphism `F.obj i ≅ c.pt` for a colimit cocone `c` of a
morphism-inverting functor out of a filtered category. -/
@[expose]
noncomputable def colimitEvalIso {c : Cocone F} (hc : IsColimit c) (i : J) :
    F.obj i ≅ c.pt :=
  have := isIso_ι_app_of_isColimit F hc i
  asIso (c.ι.app i)

/-- Definitional expansion of `PaperLib.CategoryTheory.Functor.colimitEvalIso` as
`asIso (c.ι.app i)`. -/
theorem colimitEvalIso_def {c : Cocone F} (hc : IsColimit c) (i : J) :
    colimitEvalIso F hc i =
      @asIso _ _ _ _ (c.ι.app i) (isIso_ι_app_of_isColimit F hc i) :=
  rfl

/-- The forward morphism of `colimitEvalIso F hc i` is the coprojection `c.ι.app i`. -/
@[simp, grind =]
theorem colimitEvalIso_hom {c : Cocone F} (hc : IsColimit c) (i : J) :
    (colimitEvalIso F hc i).hom = c.ι.app i :=
  rfl

/-- The inverse morphism of `colimitEvalIso F hc i` is the inverse of `c.ι.app i`. -/
@[simp, grind =]
theorem colimitEvalIso_inv {c : Cocone F} (hc : IsColimit c) (i : J) :
    (colimitEvalIso F hc i).inv =
      @_root_.CategoryTheory.inv _ _ _ _ (c.ι.app i) (isIso_ι_app_of_isColimit F hc i) :=
  rfl

/-- Composing the colimit evaluation isomorphism at `i` with the inverse colimit evaluation
isomorphism at `j` recovers `filteredComparison F i j`. -/
theorem colimitEvalIso_trans_symm {c : Cocone F} (hc : IsColimit c) (i j : J) :
    colimitEvalIso F hc i ≪≫ (colimitEvalIso F hc j).symm = filteredComparison F i j := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.comp_inv_eq, colimitEvalIso_hom, colimitEvalIso_hom,
    filteredComparison_hom_comp_ι_app F c i j]

end ColimitEvaluation

section LimitEvaluation

/-- Every cone over a morphism-inverting functor on a cofiltered-or-empty category is compatible
with `cofilteredComparison`. -/
@[reassoc]
theorem π_app_comp_cofilteredComparison_hom [IsCofilteredOrEmpty J] (F : J ⥤ C)
    [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)] (c : Cone F) (i j : J) :
    c.π.app i ≫ (F.cofilteredComparison i j).hom = c.π.app j := by
  let u := _root_.CategoryTheory.IsCofiltered.minToLeft i j
  let v := _root_.CategoryTheory.IsCofiltered.minToRight i j
  have hu : c.π.app i ≫ _root_.CategoryTheory.inv (F.map u) =
      c.π.app (_root_.CategoryTheory.IsCofiltered.min i j) := by
    rw [IsIso.comp_inv_eq, c.w u]
  rw [F.cofilteredComparison_hom_eq u v, ← Category.assoc, hu, c.w v]

scoped[PaperLib.CategoryTheory.Limits.Filtered] attribute [simp]
  PaperLib.CategoryTheory.Functor.π_app_comp_cofilteredComparison_hom
  PaperLib.CategoryTheory.Functor.π_app_comp_cofilteredComparison_hom_assoc

variable [_root_.CategoryTheory.IsCofiltered J] (F : J ⥤ C)
  [∀ (i j : J) (f : i ⟶ j), IsIso (F.map f)]

/-- Any functor out of a cofiltered category sending every morphism to an isomorphism admits a
limit. -/
theorem hasLimit_of_isCofiltered_of_isIso : HasLimit F :=
  let ⟨i⟩ := _root_.CategoryTheory.IsCofiltered.nonempty (C := J)
  (isEventuallyConstantTo_of_isIso F i).hasLimit

/-- For any limit cone `c` of a morphism-inverting functor `F` on a cofiltered category `J`,
every projection `c.π.app i` is an isomorphism. -/
theorem isIso_π_app_of_isLimit {c : Cone F} (hc : IsLimit c) (i : J) :
    IsIso (c.π.app i) :=
  (isEventuallyConstantTo_of_isIso F i).isIso_π_of_isLimit hc

/-- The canonical evaluation isomorphism `c.pt ≅ F.obj i` for a limit cone `c` of a
morphism-inverting functor out of a cofiltered category. -/
@[expose]
noncomputable def limitEvalIso {c : Cone F} (hc : IsLimit c) (i : J) :
    c.pt ≅ F.obj i :=
  have := isIso_π_app_of_isLimit F hc i
  asIso (c.π.app i)

/-- Definitional expansion of `PaperLib.CategoryTheory.Functor.limitEvalIso` as
`asIso (c.π.app i)`. -/
theorem limitEvalIso_def {c : Cone F} (hc : IsLimit c) (i : J) :
    limitEvalIso F hc i =
      @asIso _ _ _ _ (c.π.app i) (isIso_π_app_of_isLimit F hc i) :=
  rfl

/-- The forward morphism of `limitEvalIso F hc i` is the projection `c.π.app i`. -/
@[simp, grind =]
theorem limitEvalIso_hom {c : Cone F} (hc : IsLimit c) (i : J) :
    (limitEvalIso F hc i).hom = c.π.app i :=
  rfl

/-- The inverse morphism of `limitEvalIso F hc i` is the inverse of `c.π.app i`. -/
@[simp, grind =]
theorem limitEvalIso_inv {c : Cone F} (hc : IsLimit c) (i : J) :
    (limitEvalIso F hc i).inv =
      @_root_.CategoryTheory.inv _ _ _ _ (c.π.app i) (isIso_π_app_of_isLimit F hc i) :=
  rfl

/-- Composing the inverse limit evaluation isomorphism at `i` with the limit evaluation
isomorphism at `j` recovers `F.cofilteredComparison i j`. -/
theorem symm_trans_limitEvalIso {c : Cone F} (hc : IsLimit c) (i j : J) :
    (limitEvalIso F hc i).symm ≪≫ limitEvalIso F hc j = F.cofilteredComparison i j := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, limitEvalIso_hom, limitEvalIso_hom,
    π_app_comp_cofilteredComparison_hom F c i j]

end LimitEvaluation

end Functor

end General

section Witnesses

/-- Explicit morphism-inverting functor `ℕ ⥤ Type` sending every natural number to `ℤ` and each
inequality `m ≤ n` to integer translation `x ↦ x + ((n : ℤ) - (m : ℤ))`. -/
@[expose]
def natShiftIntFunctor : ℕ ⥤ Type where
  obj _ := ℤ
  map {m n} _ := TypeCat.ofHom fun x : ℤ ↦ x + ((n : ℤ) - (m : ℤ))
  map_id _ := by
    ext x
    dsimp
    omega
  map_comp {l m n} _ _ := by
    ext x
    dsimp
    omega

/-- Definitional expansion of `natShiftIntFunctor`. -/
theorem natShiftIntFunctor_def :
    natShiftIntFunctor =
      { obj := fun _ ↦ ℤ
        map := fun {m n} _ ↦ TypeCat.ofHom fun x : ℤ ↦ x + ((n : ℤ) - (m : ℤ))
        map_id := natShiftIntFunctor.map_id
        map_comp := natShiftIntFunctor.map_comp } :=
  rfl

/-- Object value of `natShiftIntFunctor` at any natural number `n`. -/
@[simp, grind =]
theorem natShiftIntFunctor_obj (n : ℕ) : natShiftIntFunctor.obj n = ℤ :=
  rfl

/-- Morphism action of `natShiftIntFunctor` on `f : m ⟶ n`. -/
@[simp, grind =]
theorem natShiftIntFunctor_map {m n : ℕ} (f : m ⟶ n) :
    natShiftIntFunctor.map f = TypeCat.ofHom fun x : ℤ ↦ x + ((n : ℤ) - (m : ℤ)) :=
  rfl

/-- Pointwise evaluation of `natShiftIntFunctor.map f` at `x : ℤ`. -/
@[grind =]
theorem natShiftIntFunctor_map_apply {m n : ℕ} (f : m ⟶ n) (x : ℤ) :
    natShiftIntFunctor.map f x = x + ((n : ℤ) - (m : ℤ)) :=
  rfl

/-- Every morphism in `ℕ` is mapped by `natShiftIntFunctor` to an isomorphism in `Type`. -/
instance isIso_natShiftIntFunctor_map (m n : ℕ) (f : m ⟶ n) :
    IsIso (natShiftIntFunctor.map f) :=
  ⟨⟨TypeCat.ofHom fun x : ℤ ↦ x + ((m : ℤ) - (n : ℤ)),
    by
      ext (x : ℤ)
      change (x + ((n : ℤ) - (m : ℤ))) + ((m : ℤ) - (n : ℤ)) = x
      omega,
    by
      ext (x : ℤ)
      change (x + ((m : ℤ) - (n : ℤ))) + ((n : ℤ) - (m : ℤ)) = x
      omega⟩⟩

/-- On `natShiftIntFunctor`, the filtered comparison isomorphism from `m` to `n` acts on `x : ℤ`
by adding `(n : ℤ) - (m : ℤ)`, providing a non-identity filtered comparison isomorphism whenever
`m ≠ n`. -/
@[grind =]
theorem natShiftIntFunctor_filteredComparison_hom_apply (m n : ℕ) (x : ℤ) :
    (Functor.filteredComparison natShiftIntFunctor m n).hom x = x + ((n : ℤ) - (m : ℤ)) := by
  rcases le_total m n with hmn | hnm
  · rw [Functor.filteredComparison_hom_eq_map natShiftIntFunctor (homOfLE hmn)]
    rfl
  · have hinv :
        (Functor.filteredComparison natShiftIntFunctor n m).hom ≫
            (Functor.filteredComparison natShiftIntFunctor m n).hom = 𝟙 _ := by
      rw [Functor.filteredComparison_hom_comp_hom, Functor.filteredComparison_refl, Iso.refl_hom]
    have eval_eq := ConcreteCategory.congr_hom hinv (x + ((n : ℤ) - (m : ℤ)))
    change (Functor.filteredComparison natShiftIntFunctor m n).hom
        ((Functor.filteredComparison natShiftIntFunctor n m).hom (x + ((n : ℤ) - (m : ℤ)))) =
      x + ((n : ℤ) - (m : ℤ)) at eval_eq
    rw [Functor.filteredComparison_hom_eq_map natShiftIntFunctor (homOfLE hnm),
      natShiftIntFunctor_map_apply] at eval_eq
    have hadd : x + ((n : ℤ) - (m : ℤ)) + ((m : ℤ) - (n : ℤ)) = x := by omega
    rwa [hadd] at eval_eq

/-- Explicit morphism formula for `(Functor.filteredComparison natShiftIntFunctor m n).hom`. -/
@[simp, grind =]
theorem natShiftIntFunctor_filteredComparison_hom (m n : ℕ) :
    (Functor.filteredComparison natShiftIntFunctor m n).hom =
      TypeCat.ofHom fun x : ℤ ↦ x + ((n : ℤ) - (m : ℤ)) := by
  ext (x : ℤ)
  exact natShiftIntFunctor_filteredComparison_hom_apply m n x

/-- Non-filtered diagram `WalkingParallelPair ⥤ Type` sending both objects to `ℤ`,
`WalkingParallelPairHom.left` to `id`, and `WalkingParallelPairHom.right` to negation `x ↦ -x`. -/
@[expose]
def parallelPairSignFunctor : WalkingParallelPair ⥤ Type :=
  parallelPair (TypeCat.ofHom (id : ℤ → ℤ)) (TypeCat.ofHom (Neg.neg : ℤ → ℤ))

/-- Definitional expansion of `parallelPairSignFunctor` as a `parallelPair` diagram. -/
theorem parallelPairSignFunctor_def :
    parallelPairSignFunctor =
      parallelPair (TypeCat.ofHom (id : ℤ → ℤ)) (TypeCat.ofHom (Neg.neg : ℤ → ℤ)) :=
  rfl

/-- Object value of `parallelPairSignFunctor` at `WalkingParallelPair.zero`. -/
@[simp, grind =]
theorem parallelPairSignFunctor_obj_zero : parallelPairSignFunctor.obj .zero = ℤ :=
  rfl

/-- Object value of `parallelPairSignFunctor` at `WalkingParallelPair.one`. -/
@[simp, grind =]
theorem parallelPairSignFunctor_obj_one : parallelPairSignFunctor.obj .one = ℤ :=
  rfl

/-- Action of `parallelPairSignFunctor` on `WalkingParallelPairHom.left`. -/
@[simp, grind =]
theorem parallelPairSignFunctor_map_left :
    parallelPairSignFunctor.map WalkingParallelPairHom.left = TypeCat.ofHom (id : ℤ → ℤ) :=
  rfl

/-- Action of `parallelPairSignFunctor` on `WalkingParallelPairHom.right`. -/
@[simp, grind =]
theorem parallelPairSignFunctor_map_right :
    parallelPairSignFunctor.map WalkingParallelPairHom.right = TypeCat.ofHom (Neg.neg : ℤ → ℤ) :=
  rfl

/-- Every arrow of `WalkingParallelPair` is mapped to an isomorphism by
`parallelPairSignFunctor`. -/
instance isIso_parallelPairSignFunctor_map (i j : WalkingParallelPair) (f : i ⟶ j) :
    IsIso (parallelPairSignFunctor.map f) := by
  cases f with
  | left =>
    dsimp [parallelPairSignFunctor]
    exact ⟨⟨TypeCat.ofHom id, rfl, rfl⟩⟩
  | right =>
    dsimp [parallelPairSignFunctor]
    exact ⟨⟨TypeCat.ofHom Neg.neg, by ext x; exact neg_neg x, by ext x; exact neg_neg x⟩⟩
  | id _ =>
    rw [walkingParallelPairHom_id, _root_.CategoryTheory.Functor.map_id]
    infer_instance

/-- Without cofilteredness, the two spans between `WalkingParallelPair.one` and itself through
`WalkingParallelPair.zero` induce distinct automorphisms of `ℤ`, showing that cofilteredness cannot
be dropped from span-independence of `cofilteredComparison`. -/
theorem exists_ne_parallelPairSignFunctor_span :
    ∃ x : parallelPairSignFunctor.obj .one,
      (_root_.CategoryTheory.inv (parallelPairSignFunctor.map WalkingParallelPairHom.left) ≫
          parallelPairSignFunctor.map WalkingParallelPairHom.right) x ≠
        (_root_.CategoryTheory.inv (parallelPairSignFunctor.map WalkingParallelPairHom.left) ≫
          parallelPairSignFunctor.map WalkingParallelPairHom.left) x := by
  refine ⟨(1 : ℤ), ?_⟩
  have hinv :
      _root_.CategoryTheory.inv (parallelPairSignFunctor.map WalkingParallelPairHom.left) =
        parallelPairSignFunctor.map WalkingParallelPairHom.left :=
    IsIso.inv_eq_of_hom_inv_id rfl
  rw [hinv]
  change (-1 : ℤ) ≠ 1
  decide

/-- For any cocone `c` over `parallelPairSignFunctor`, the leg at `WalkingParallelPair.one` is not
an isomorphism, demonstrating sharpness of the `[IsFiltered J]` hypothesis in
`PaperLib.CategoryTheory.Functor.isIso_ι_app_of_isColimit`. -/
theorem not_isIso_parallelPairSignFunctor_ι_app_one (c : Cocone parallelPairSignFunctor) :
    ¬ IsIso (c.ι.app WalkingParallelPair.one) := by
  intro hIso
  have hEq :
      parallelPairSignFunctor.map WalkingParallelPairHom.left ≫ c.ι.app .one =
        parallelPairSignFunctor.map WalkingParallelPairHom.right ≫ c.ι.app .one := by
    rw [c.w WalkingParallelPairHom.left, c.w WalkingParallelPairHom.right]
  rw [cancel_mono (c.ι.app .one)] at hEq
  have h1 :
      parallelPairSignFunctor.map WalkingParallelPairHom.left (1 : ℤ) =
        parallelPairSignFunctor.map WalkingParallelPairHom.right (1 : ℤ) :=
    ConcreteCategory.congr_hom hEq (1 : ℤ)
  change (1 : ℤ) = -1 at h1
  omega

/-- Explicit colimit cocone for `parallelPairSignFunctor` with vertex `ℕ` and coprojection
`Int.natAbs : ℤ → ℕ`. -/
@[expose]
def parallelPairSignCocone : Cocone parallelPairSignFunctor where
  pt := ℕ
  ι :=
    { app := fun j ↦ match j with
        | .zero => TypeCat.ofHom Int.natAbs
        | .one => TypeCat.ofHom Int.natAbs
      naturality := by
        intro i j f
        cases f with
        | left =>
          ext (x : ℤ)
          rfl
        | right =>
          ext (x : ℤ)
          exact Int.natAbs_neg x
        | id _ =>
          cases i <;> simp only [walkingParallelPairHom_id, _root_.CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id] }

/-- Definitional expansion of `parallelPairSignCocone`. -/
theorem parallelPairSignCocone_def :
    parallelPairSignCocone =
      { pt := ℕ
        ι :=
          { app := fun j ↦ match j with
              | .zero => TypeCat.ofHom Int.natAbs
              | .one => TypeCat.ofHom Int.natAbs
            naturality := parallelPairSignCocone.ι.naturality } } :=
  rfl

/-- Vertex of `parallelPairSignCocone`. -/
@[simp, grind =]
theorem parallelPairSignCocone_pt : parallelPairSignCocone.pt = ℕ :=
  rfl

/-- Coprojection of `parallelPairSignCocone` at `WalkingParallelPair.zero`. -/
@[simp, grind =]
theorem parallelPairSignCocone_ι_app_zero :
    parallelPairSignCocone.ι.app .zero = TypeCat.ofHom Int.natAbs :=
  rfl

/-- Coprojection of `parallelPairSignCocone` at `WalkingParallelPair.one`. -/
@[simp, grind =]
theorem parallelPairSignCocone_ι_app_one :
    parallelPairSignCocone.ι.app .one = TypeCat.ofHom Int.natAbs :=
  rfl

/-- `parallelPairSignCocone` is a genuine colimit cocone for `parallelPairSignFunctor` whose
coprojection at `WalkingParallelPair.one` is not an isomorphism. -/
@[expose]
def isColimitParallelPairSignCocone : IsColimit parallelPairSignCocone where
  desc s := TypeCat.ofHom fun n : ℕ ↦ s.ι.app .one (n : ℤ)
  fac s j := by
    have hone :
        ∀ x : ℤ, s.ι.app .one (Int.natAbs x : ℤ) = s.ι.app .one x := fun x ↦ by
      rcases le_or_gt 0 x with hx | hx
      · rw [Int.natAbs_of_nonneg hx]
      · have hneg : (Int.natAbs x : ℤ) = -x := by omega
        have hw :
            (parallelPairSignFunctor.map WalkingParallelPairHom.right ≫ s.ι.app .one) x =
              (parallelPairSignFunctor.map WalkingParallelPairHom.left ≫ s.ι.app .one) x := by
          rw [s.w WalkingParallelPairHom.right, s.w WalkingParallelPairHom.left]
        change s.ι.app .one (-x) = s.ι.app .one x at hw
        rw [hneg]
        exact hw
    cases j with
    | one =>
      ext (x : ℤ)
      exact hone x
    | zero =>
      rw [← s.w WalkingParallelPairHom.left]
      ext (x : ℤ)
      exact hone x
  uniq s m hm := by
    ext (n : ℕ)
    have hm1 := ConcreteCategory.congr_hom (hm .one) (n : ℤ)
    change m (Int.natAbs (n : ℤ)) = s.ι.app .one (n : ℤ) at hm1
    rw [Int.natAbs_natCast] at hm1
    exact hm1

/-- Definitional expansion of `isColimitParallelPairSignCocone`. -/
theorem isColimitParallelPairSignCocone_def :
    isColimitParallelPairSignCocone =
      { desc := fun s ↦ TypeCat.ofHom fun n : ℕ ↦ s.ι.app .one (n : ℤ)
        fac := isColimitParallelPairSignCocone.fac
        uniq := isColimitParallelPairSignCocone.uniq } :=
  rfl

/-- Explicit mediating morphism of `isColimitParallelPairSignCocone` for a cocone `s`. -/
@[simp, grind =]
theorem isColimitParallelPairSignCocone_desc (s : Cocone parallelPairSignFunctor) :
    isColimitParallelPairSignCocone.desc s = TypeCat.ofHom fun n : ℕ ↦ s.ι.app .one (n : ℤ) :=
  rfl

/-- Pointwise evaluation of `isColimitParallelPairSignCocone.desc s` at `n : ℕ`. -/
@[grind =]
theorem isColimitParallelPairSignCocone_desc_apply
    (s : Cocone parallelPairSignFunctor) (n : ℕ) :
    isColimitParallelPairSignCocone.desc s n = s.ι.app .one (n : ℤ) :=
  rfl

end Witnesses

end PaperLib.CategoryTheory
