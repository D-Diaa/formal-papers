/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.DecoratedSpan.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Hypergraph Functors on Decorated Spans

This module establishes the functoriality of the decorated span construction with respect to
monoidal natural transformations `α : F ⟶ G` between lax monoidal (and lax braided) functors
`Cᵒᵖ ⥤ Type w`, realizing the contravariant dual of Fong's pushforward hypergraph functor theorem.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.DecoratedSpan.PreHom.map`: pushforward of decorated pre-morphisms along a natural
  transformation `α : F ⟶ G`.
* `CategoryTheory.DecoratedSpan.map`: pushforward functor `DecoratedSpan C F ⥤ DecoratedSpan C G`
  induced by a monoidal natural transformation `α : F ⟶ G`.
* `CategoryTheory.DecoratedSpan.mapIdIso`, `CategoryTheory.DecoratedSpan.mapCompIso`: canonical
  natural isomorphisms witnessing functoriality of `DecoratedSpan.map` in `α`.
* `CategoryTheory.DecoratedSpan.instMonoidalMap`, `CategoryTheory.DecoratedSpan.instBraidedMap`,
  `CategoryTheory.DecoratedSpan.instIsHypergraphMap`: strict monoidal, braided, and hypergraph
  functor structures on `DecoratedSpan.map α`.
* `CategoryTheory.DecoratedSpan.addDecFunctor`, `CategoryTheory.DecoratedSpan.doubleDecTrans`:
  universe-polymorphic additive-monoid decoration functor and doubling monoidal natural
  transformation over `Type u`.

## Main results

* `CategoryTheory.DecoratedSpan.PreHom.map_equiv`: pushforward preserves span-isomorphism
  equivalence.
* `CategoryTheory.DecoratedSpan.map_pureMap`, `CategoryTheory.DecoratedSpan.map_pureMapOp`:
  `DecoratedSpan.map α` preserves both pure-leg embeddings.
* `CategoryTheory.DecoratedSpan.map_id`, `CategoryTheory.DecoratedSpan.map_comp`: strict
  functoriality of `DecoratedSpan.map` in monoidal natural transformations.
* `CategoryTheory.DecoratedSpan.map_frobComulPow`, `CategoryTheory.DecoratedSpan.map_frobMulPow`:
  strict preservation of `n`-ary Frobenius spider morphisms.
* `CategoryTheory.DecoratedSpan.exists_distinct_hom_addDec`,
  `CategoryTheory.DecoratedSpan.not_isIso_frobOne_bool`,
  `CategoryTheory.DecoratedSpan.map_doubleDecTrans_preserves_distinct`,
  `CategoryTheory.DecoratedSpan.not_nonempty_iso_id_doubleDecTrans`: universe-polymorphic
  nontriviality witnesses for decorated span categories and their pushforward hypergraph functors.

## References

* Brendan Fong, *Decorated cospans*, Theory and Applications of Categories 30 (2015), 1096–1120,
  `doi:10.70930/tac/8cw8rvm2`.
* Brendan Fong and David I. Spivak, *Hypergraph categories*, Journal of Pure and Applied Algebra
  223 (2019), no. 10, 4639–4660, `doi:10.1016/j.jpaa.2019.02.014`.
* Brendan Fong and David I. Spivak, *An Invitation to Applied Category Theory: Seven Sketches in
  Compositionality*, Cambridge University Press, 2019.
* John C. Baez, Kenny Courser, and Christina Vasilakopoulou, *Structured versus decorated
  cospans*, Compositionality 4 (2022), no. 3, `doi:10.32408/compositionality-4-3`.
* Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics,
  Springer-Verlag, 1971, `doi:10.1007/978-1-4612-9839-7`.
-/

public section

universe v u w

namespace CategoryTheory

open MonoidalCategory BraidedCategory CartesianMonoidalCategory Opposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace DecoratedSpan

section Map

variable {C : Type u} [Category.{v} C]
variable {F G H : Cᵒᵖ ⥤ Type w}

private theorem app_map_apply (α : F ⟶ G) {A B : C} (f : A ⟶ B) (d : F.obj (op B)) :
    α.app (op A) (F.map f.op d) = G.map f.op (α.app (op B) d) :=
  congrArg (fun k ↦ k d) (α.naturality f.op)

/-- Push a decorated pre-morphism along a natural transformation `α : F ⟶ G` by applying
`α.app (op S.apex)` to `S.dec`. -/
@[expose]
def PreHom.map (α : F ⟶ G) {X Y : C} (S : PreHom F X Y) : PreHom G X Y where
  apex := S.apex
  l := S.l
  r := S.r
  dec := α.app (op S.apex) S.dec

@[simp]
theorem PreHom.map_apex (α : F ⟶ G) {X Y : C} (S : PreHom F X Y) :
    (PreHom.map α S).apex = S.apex := rfl

@[simp]
theorem PreHom.map_l (α : F ⟶ G) {X Y : C} (S : PreHom F X Y) :
    (PreHom.map α S).l = S.l := rfl

@[simp]
theorem PreHom.map_r (α : F ⟶ G) {X Y : C} (S : PreHom F X Y) :
    (PreHom.map α S).r = S.r := rfl

@[simp]
theorem PreHom.map_dec (α : F ⟶ G) {X Y : C} (S : PreHom F X Y) :
    (PreHom.map α S).dec = α.app (op S.apex) S.dec := rfl

/-- Pushing decorated pre-morphisms along any natural transformation `α : F ⟶ G` respects
span-isomorphism equivalence. -/
theorem PreHom.map_equiv (α : F ⟶ G) {X Y : C} {S₁ S₂ : PreHom F X Y}
    (h : PreHom.Equiv S₁ S₂) :
    PreHom.Equiv (PreHom.map α S₁) (PreHom.map α S₂) := by
  obtain ⟨e, hl, hr, hd⟩ := h
  exact ⟨e, hl, hr, (app_map_apply α e.hom S₂.dec).symm.trans (congrArg (α.app (op S₁.apex)) hd)⟩

variable [CartesianMonoidalCategory C] [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]

private theorem app_μ_apply (α : F ⟶ G) [NatTrans.IsMonoidal α] (A B : C)
    (d₁ : F.obj (op A)) (d₂ : F.obj (op B)) :
    α.app (op (A ⊗ B)) (μ F (op A) (op B) (d₁, d₂)) =
      μ G (op A) (op B) (α.app (op A) d₁, α.app (op B) d₂) :=
  congrArg (fun k ↦ k (d₁, d₂)) (NatTrans.IsMonoidal.tensor (τ := α) (op A) (op B))

private theorem map_emptyDec_nat (α : F ⟶ G) [NatTrans.IsMonoidal α] (A : C) :
    α.app (op A) (emptyDec F A) = emptyDec G A := by
  rw [emptyDec_def, emptyDec_def, app_map_apply]
  have hunit : α.app (op (𝟙_ C)) (ε F PUnit.unit) = ε G PUnit.unit :=
    congrArg (fun k ↦ k PUnit.unit) (NatTrans.IsMonoidal.unit (τ := α))
  rw [hunit]

private theorem preHom_map_id (α : F ⟶ G) [NatTrans.IsMonoidal α] (X : C) :
    PreHom.Equiv (PreHom.map α (PreHom.id X)) (PreHom.id X) := by
  refine ⟨Iso.refl X, by simp, by simp, ?_⟩
  change G.map (Iso.refl X).hom.op (emptyDec G X) = α.app (op X) (emptyDec F X)
  rw [Iso.refl_hom, op_id, G.map_id, types_id_apply, map_emptyDec_nat]

variable [Limits.HasPullbacks C]

private theorem preHom_map_comp (α : F ⟶ G) [NatTrans.IsMonoidal α] {X Y Z : C}
    (S₁ : PreHom F X Y) (S₂ : PreHom F Y Z) :
    PreHom.Equiv (PreHom.map α (PreHom.comp S₁ S₂))
      (PreHom.comp (PreHom.map α S₁) (PreHom.map α S₂)) := by
  refine ⟨Iso.refl _, by simp, by simp, ?_⟩
  change G.map (𝟙 _).op
      (G.map (lift (Limits.pullback.fst S₁.r S₂.l) (Limits.pullback.snd S₁.r S₂.l)).op
        (μ G (op S₁.apex) (op S₂.apex) (α.app (op S₁.apex) S₁.dec, α.app (op S₂.apex) S₂.dec))) =
    α.app (op (Limits.pullback S₁.r S₂.l))
      (F.map (lift (Limits.pullback.fst S₁.r S₂.l) (Limits.pullback.snd S₁.r S₂.l)).op
        (μ F (op S₁.apex) (op S₂.apex) (S₁.dec, S₂.dec)))
  rw [op_id, G.map_id, types_id_apply, app_map_apply, app_μ_apply]

/-- The pushforward functor `DecoratedSpan C F ⥤ DecoratedSpan C G` induced by a monoidal
natural transformation `α : F ⟶ G`, acting as the identity on underlying objects and span legs
and transforming decorations via `α`. -/
@[expose]
noncomputable def map (α : F ⟶ G) [NatTrans.IsMonoidal α] :
    DecoratedSpan C F ⥤ DecoratedSpan C G where
  obj X := ⟨X.of⟩
  map f := liftHom (fun S ↦ homMk (PreHom.map α S))
    (fun _ _ h ↦ (homMk_eq_iff _ _).mpr (PreHom.map_equiv α h)) f
  map_id X := private by
    rw [id_eq_homMk, id_eq_homMk, liftHom_homMk]
    exact (homMk_eq_iff _ _).mpr (preHom_map_id α X.of)
  map_comp f g := private by
    induction f using induction_on with | _ S₁ =>
    induction g using induction_on with | _ S₂ =>
    rw [homMk_comp, liftHom_homMk, liftHom_homMk, liftHom_homMk, homMk_comp]
    exact (homMk_eq_iff _ _).mpr (preHom_map_comp α S₁ S₂)

@[simp]
theorem map_obj_of (α : F ⟶ G) [NatTrans.IsMonoidal α] (X : DecoratedSpan C F) :
    ((map (C := C) α).obj X).of = X.of := rfl

@[simp]
theorem map_obj_mk (α : F ⟶ G) [NatTrans.IsMonoidal α] (X : C) :
    (map (C := C) α).obj (DecoratedSpan.mk X) = DecoratedSpan.mk X := rfl

@[simp]
theorem map_homMk (α : F ⟶ G) [NatTrans.IsMonoidal α]
    {X Y : DecoratedSpan C F} (S : PreHom F X.of Y.of) :
    (map (C := C) α).map (homMk S) = homMk (PreHom.map α S) :=
  liftHom_homMk _ _ S

/-- Action of `DecoratedSpan.map α` on an explicitly specified decorated span `ofSpanDec`. -/
theorem map_ofSpanDec (α : F ⟶ G) [NatTrans.IsMonoidal α]
    {X Y : DecoratedSpan C F} (A : C) (l : A ⟶ X.of) (r : A ⟶ Y.of) (d : F.obj (op A)) :
    (map (C := C) α).map (ofSpanDec (X := X) (Y := Y) A l r d) =
      ofSpanDec (X := (map (C := C) α).obj X) (Y := (map (C := C) α).obj Y)
        A l r (α.app (op A) d) :=
  (congrArg (map (C := C) α).map (ofSpanDec_eq_homMk A l r d)).trans
    ((map_homMk α ⟨A, l, r, d⟩).trans
      (ofSpanDec_eq_homMk (X := (map (C := C) α).obj X) (Y := (map (C := C) α).obj Y)
        A l r (α.app (op A) d)).symm)

/-- `DecoratedSpan.map α` preserves the covariant pure-leg embedding `pureMap`. -/
@[simp]
theorem map_pureMap (α : F ⟶ G) [NatTrans.IsMonoidal α] {X Y : C} (f : X ⟶ Y) :
    (map (C := C) α).map (pureMap (F := F) f) = pureMap (F := G) f := by
  rw [pureMap_eq_homMk, pureMap_eq_homMk, map_homMk]
  change homMk ⟨X, 𝟙 X, f, α.app (op X) (emptyDec F X)⟩ = homMk ⟨X, 𝟙 X, f, emptyDec G X⟩
  rw [map_emptyDec_nat]

/-- `DecoratedSpan.map α` preserves the contravariant pure-leg embedding `pureMapOp`. -/
@[simp]
theorem map_pureMapOp (α : F ⟶ G) [NatTrans.IsMonoidal α] {X Y : C} (f : Y ⟶ X) :
    (map (C := C) α).map (pureMapOp (F := F) f) = pureMapOp (F := G) f := by
  rw [pureMapOp_eq_homMk, pureMapOp_eq_homMk, map_homMk]
  change homMk ⟨Y, f, 𝟙 Y, α.app (op Y) (emptyDec F Y)⟩ = homMk ⟨Y, f, 𝟙 Y, emptyDec G Y⟩
  rw [map_emptyDec_nat]

/-- `DecoratedSpan.map (𝟙 F)` acts as the identity on every morphism. -/
theorem map_id_map {X Y : DecoratedSpan C F} (f : X ⟶ Y) :
    (map (C := C) (𝟙 F)).map f = f := by
  induction f using induction_on with | _ S =>
  rw [map_homMk]
  rfl

/-- Functoriality of `DecoratedSpan.map` on identity natural transformations. -/
theorem map_id :
    map (C := C) (𝟙 F) = 𝟭 (DecoratedSpan C F) := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  rw [map_id_map]
  change f = eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y)
  simp

/-- The canonical natural isomorphism `DecoratedSpan.map (𝟙 F) ≅ 𝟭 (DecoratedSpan C F)`. -/
@[expose]
noncomputable def mapIdIso :
    map (C := C) (𝟙 F) ≅ 𝟭 (DecoratedSpan C F) :=
  eqToIso map_id

/-- `DecoratedSpan.map (α ≫ β)` agrees on morphisms with `map α ⋙ map β`. -/
theorem map_comp_map (α : F ⟶ G) (β : G ⟶ H) [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    {X Y : DecoratedSpan C F} (f : X ⟶ Y) :
    (map (C := C) (α ≫ β)).map f = (map (C := C) α ⋙ map (C := C) β).map f := by
  induction f using induction_on with | _ S =>
  rw [Functor.comp_map, map_homMk, map_homMk, map_homMk]
  rfl

/-- Functoriality of `DecoratedSpan.map` on composite monoidal natural transformations. -/
theorem map_comp (α : F ⟶ G) (β : G ⟶ H) [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β] :
    map (C := C) (α ≫ β) = map (C := C) α ⋙ map (C := C) β := by
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  rw [map_comp_map]
  change (map (C := C) α ⋙ map (C := C) β).map f =
    eqToHom (rfl : (map (C := C) α ⋙ map (C := C) β).obj X = _) ≫
      (map (C := C) α ⋙ map (C := C) β).map f ≫
      eqToHom (rfl : (map (C := C) α ⋙ map (C := C) β).obj Y = _)
  simp

/-- The canonical natural isomorphism
`DecoratedSpan.map (α ≫ β) ≅ DecoratedSpan.map α ⋙ DecoratedSpan.map β`. -/
@[expose]
noncomputable def mapCompIso (α : F ⟶ G) (β : G ⟶ H)
    [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β] :
    map (C := C) (α ≫ β) ≅ map (C := C) α ⋙ map (C := C) β :=
  eqToIso (map_comp α β)

end Map

section HypergraphMap

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable [Limits.HasPullbacks C]
variable {F G : Cᵒᵖ ⥤ Type w}
variable [F.LaxBraided] [G.LaxBraided]

/-- Strict preservation of the monoidal unit under `DecoratedSpan.map α`. -/
theorem map_tensorUnit (α : F ⟶ G) [NatTrans.IsMonoidal α] :
    (map (C := C) α).obj (𝟙_ (DecoratedSpan C F)) = 𝟙_ (DecoratedSpan C G) := rfl

/-- Strict preservation of binary tensor products under `DecoratedSpan.map α`. -/
theorem map_tensorObj (α : F ⟶ G) [NatTrans.IsMonoidal α] (X Y : DecoratedSpan C F) :
    (map (C := C) α).obj (X ⊗ Y) = (map (C := C) α).obj X ⊗ (map (C := C) α).obj Y := rfl

/-- Strong (in fact strict) monoidal structure on `DecoratedSpan.map α`. -/
noncomputable instance instMonoidalMap (α : F ⟶ G) [NatTrans.IsMonoidal α] :
    (map (C := C) α).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (map_tensorUnit α).symm
      μIso := fun X Y ↦ eqToIso (map_tensorObj α X Y).symm
      μIso_hom_natural_left := private fun f Z ↦ by
        induction f using induction_on with | _ S =>
        rw [whiskerRight_homMk, map_homMk, map_homMk, whiskerRight_homMk]
        change homMk ⟨S.apex ⊗ Z.of, S.l ⊗ₘ 𝟙 Z.of, S.r ⊗ₘ 𝟙 Z.of,
              μ G (op S.apex) (op Z.of) (α.app (op S.apex) S.dec, emptyDec G Z.of)⟩ ≫ 𝟙 _ =
            𝟙 _ ≫ homMk ⟨S.apex ⊗ Z.of, S.l ⊗ₘ 𝟙 Z.of, S.r ⊗ₘ 𝟙 Z.of,
              α.app (op (S.apex ⊗ Z.of)) (μ F (op S.apex) (op Z.of) (S.dec, emptyDec F Z.of))⟩
        rw [Category.comp_id, Category.id_comp, app_μ_apply, map_emptyDec_nat]
      μIso_hom_natural_right := private fun X f ↦ by
        induction f using induction_on with | _ S =>
        rw [whiskerLeft_homMk, map_homMk, map_homMk, whiskerLeft_homMk]
        change homMk ⟨X.of ⊗ S.apex, 𝟙 X.of ⊗ₘ S.l, 𝟙 X.of ⊗ₘ S.r,
              μ G (op X.of) (op S.apex) (emptyDec G X.of, α.app (op S.apex) S.dec)⟩ ≫ 𝟙 _ =
            𝟙 _ ≫ homMk ⟨X.of ⊗ S.apex, 𝟙 X.of ⊗ₘ S.l, 𝟙 X.of ⊗ₘ S.r,
              α.app (op (X.of ⊗ S.apex)) (μ F (op X.of) (op S.apex) (emptyDec F X.of, S.dec))⟩
        rw [Category.comp_id, Category.id_comp, app_μ_apply, map_emptyDec_nat]
      associativity := private fun X Y Z ↦ by
        simp only [associator_hom_eq, map_pureMap]
        change (𝟙 (DecoratedSpan.mk (F := G) (X.of ⊗ Y.of)) ▷ DecoratedSpan.mk Z.of) ≫
            𝟙 (DecoratedSpan.mk (F := G) ((X.of ⊗ Y.of) ⊗ Z.of)) ≫
              pureMap (F := G) (α_ X.of Y.of Z.of).hom =
          pureMap (F := G) (α_ X.of Y.of Z.of).hom ≫
            (DecoratedSpan.mk X.of ◁ 𝟙 (DecoratedSpan.mk (F := G) (Y.of ⊗ Z.of))) ≫
              𝟙 (DecoratedSpan.mk (F := G) (X.of ⊗ Y.of ⊗ Z.of))
        rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        change 𝟙 _ ≫ 𝟙 _ ≫ pureMap (F := G) (α_ X.of Y.of Z.of).hom =
          pureMap (F := G) (α_ X.of Y.of Z.of).hom ≫ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := private fun X ↦ by
        simp only [leftUnitor_hom_eq, map_pureMap]
        change pureMap (F := G) (λ_ X.of).hom =
          (𝟙 (DecoratedSpan.mk (F := G) (𝟙_ C)) ▷ DecoratedSpan.mk X.of) ≫
            𝟙 _ ≫ pureMap (F := G) (λ_ X.of).hom
        simp
      right_unitality := private fun X ↦ by
        simp only [rightUnitor_hom_eq, map_pureMap]
        change pureMap (F := G) (ρ_ X.of).hom =
          (DecoratedSpan.mk X.of ◁ 𝟙 (DecoratedSpan.mk (F := G) (𝟙_ C))) ≫
            𝟙 _ ≫ pureMap (F := G) (ρ_ X.of).hom
        simp }

/-- The lax unit coherence morphism `ε (DecoratedSpan.map α)` is the canonical equality
transport. -/
theorem map_ε (α : F ⟶ G) [NatTrans.IsMonoidal α] :
    ε (map (C := C) α) = eqToHom (map_tensorUnit α).symm := rfl

/-- The oplax counit coherence morphism `η (DecoratedSpan.map α)` is the canonical equality
transport. -/
theorem map_η (α : F ⟶ G) [NatTrans.IsMonoidal α] :
    η (map (C := C) α) = eqToHom (map_tensorUnit α) := rfl

/-- The lax tensor coherence morphism `μ (DecoratedSpan.map α)` is the canonical equality
transport. -/
theorem map_μ (α : F ⟶ G) [NatTrans.IsMonoidal α] (X Y : DecoratedSpan C F) :
    μ (map (C := C) α) X Y = eqToHom (map_tensorObj α X Y).symm := rfl

/-- The oplax cotensor coherence morphism `δ (DecoratedSpan.map α)` is the canonical equality
transport. -/
theorem map_δ (α : F ⟶ G) [NatTrans.IsMonoidal α] (X Y : DecoratedSpan C F) :
    δ (map (C := C) α) X Y = eqToHom (map_tensorObj α X Y) := rfl

/-- Braided monoidal structure on `DecoratedSpan.map α`. -/
noncomputable instance instBraidedMap (α : F ⟶ G) [NatTrans.IsMonoidal α] :
    (map (C := C) α).Braided where
  braided X Y := by
    rw [map_μ, map_μ, braiding_hom_eq, braiding_hom_eq, map_pureMap]
    change 𝟙 _ ≫ pureMap (β_ X.of Y.of).hom = pureMap (β_ X.of Y.of).hom ≫ 𝟙 _
    simp

/-- Every monoidal natural transformation `α : F ⟶ G` between lax braided functors induces a
hypergraph functor `DecoratedSpan.map α : DecoratedSpan C F ⥤ DecoratedSpan C G` (Fong 2015,
Thm 4.1). -/
noncomputable instance instIsHypergraphMap (α : F ⟶ G) [NatTrans.IsMonoidal α] :
    (map (C := C) α).IsHypergraph where
  map_frobOne X := by
    rw [map_ε, frobOne_eq_pureMapOp, frobOne_eq_pureMapOp, map_pureMapOp]
    exact Category.id_comp _
  map_frobMul X := by
    rw [map_μ, frobMul_eq_pureMapOp, frobMul_eq_pureMapOp, map_pureMapOp]
    exact Category.id_comp _
  map_frobCounit X := by
    rw [map_η, frobCounit_eq_pureMap, frobCounit_eq_pureMap, map_pureMap]
    exact Category.comp_id _
  map_frobComul X := by
    rw [map_δ, frobComul_eq_pureMap, frobComul_eq_pureMap, map_pureMap]
    exact Category.comp_id _

/-- Strict equality of tensor powers under `DecoratedSpan.map α`. -/
theorem map_tensorPow_eq (α : F ⟶ G) [NatTrans.IsMonoidal α]
    (X : DecoratedSpan C F) (n : ℕ) :
    HypergraphCategory.tensorPow ((map (C := C) α).obj X) n =
      (map (C := C) α).obj (HypergraphCategory.tensorPow X n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [HypergraphCategory.tensorPow_succ, HypergraphCategory.tensorPow_succ, ih]
    rfl

/-- The forward tensor-power coherence morphism of `DecoratedSpan.map α` is `eqToHom`. -/
theorem map_tensorPowIso_hom (α : F ⟶ G) [NatTrans.IsMonoidal α]
    (X : DecoratedSpan C F) (n : ℕ) :
    (Functor.tensorPowIso (map (C := C) α) X n).hom =
      eqToHom (map_tensorPow_eq α X n) := by
  induction n with
  | zero =>
    rw [Functor.tensorPowIso_zero_hom, map_ε]; rfl
  | succ n ih =>
    rw [Functor.tensorPowIso_succ_hom, ih, map_μ, MonoidalCategory.whiskerLeft_eqToHom,
      eqToHom_trans]
    rfl

/-- The inverse tensor-power coherence morphism of `DecoratedSpan.map α` is `eqToHom`. -/
theorem map_tensorPowIso_inv (α : F ⟶ G) [NatTrans.IsMonoidal α]
    (X : DecoratedSpan C F) (n : ℕ) :
    (Functor.tensorPowIso (map (C := C) α) X n).inv =
      eqToHom (map_tensorPow_eq α X n).symm := by
  induction n with
  | zero =>
    rw [Functor.tensorPowIso_zero_inv, map_η]; rfl
  | succ n ih =>
    rw [Functor.tensorPowIso_succ_inv, ih, map_δ, MonoidalCategory.whiskerLeft_eqToHom,
      eqToHom_trans]
    rfl

/-- `DecoratedSpan.map α` strictly commutes with `n`-ary Frobenius comultiplication spiders. -/
theorem map_frobComulPow (α : F ⟶ G) [NatTrans.IsMonoidal α]
    (X : DecoratedSpan C F) (n : ℕ) :
    (map (C := C) α).map (HypergraphCategory.frobComulPow X n) ≫
        eqToHom (map_tensorPow_eq α X n).symm =
      HypergraphCategory.frobComulPow ((map (C := C) α).obj X) n := by
  rw [← map_tensorPowIso_inv]
  exact Functor.IsHypergraph.map_frobComulPow (map (C := C) α) X n

/-- `DecoratedSpan.map α` strictly commutes with `n`-ary Frobenius multiplication spiders. -/
theorem map_frobMulPow (α : F ⟶ G) [NatTrans.IsMonoidal α]
    (X : DecoratedSpan C F) (n : ℕ) :
    eqToHom (map_tensorPow_eq α X n) ≫
        (map (C := C) α).map (HypergraphCategory.frobMulPow X n) =
      HypergraphCategory.frobMulPow ((map (C := C) α).obj X) n := by
  rw [← map_tensorPowIso_hom]
  exact Functor.IsHypergraph.map_frobMulPow (map (C := C) α) X n

end HypergraphMap

section Witnesses

/-- Contravariant additive-monoid decoration functor `(Type u)ᵒᵖ ⥤ Type u`, assigning to each
type `X` the type of functions `X → ULift ℕ`. -/
@[expose]
noncomputable def addDecFunctor : (Type u)ᵒᵖ ⥤ Type u where
  obj X := unop X → ULift.{u} ℕ
  map f := ↾fun d y ↦ d (f.unop y)

/-- Lax braided monoidal structure on `addDecFunctor` given by zero decorations and pointwise
addition across product coordinates. -/
noncomputable instance instLaxBraidedAddDecFunctor : addDecFunctor.{u}.LaxBraided where
  ε := ↾fun _ _ ↦ ULift.up 0
  μ _ _ := ↾fun p x ↦ ULift.up ((p.1 x.1).down + (p.2 x.2).down)
  μ_natural_left _ _ := by ext p; rfl
  μ_natural_right _ _ := by ext p; rfl
  associativity _ _ _ := by
    ext p; funext x
    change ULift.up ((((p.1).1 x.1).down + ((p.1).2 x.2.1).down) + (p.2 x.2.2).down) =
      ULift.up ((p.1.1 x.1).down + ((p.1.2 x.2.1).down + (p.2 x.2.2).down))
    exact congrArg ULift.up (Nat.add_assoc _ _ _)
  left_unitality _ := by
    ext p; funext x
    change p.2 x = ULift.up (0 + (p.2 x).down)
    simp
  right_unitality _ := by
    ext p; funext x
    change p.1 x = ULift.up ((p.1 x).down + 0)
    simp
  braided _ _ := by
    ext p; funext x
    change ULift.up ((p.1 x.2).down + (p.2 x.1).down) =
      ULift.up ((p.2 x.1).down + (p.1 x.2).down)
    exact congrArg ULift.up (Nat.add_comm _ _)

/-- Monoidal natural transformation `addDecFunctor ⟶ addDecFunctor` doubling every decoration
value pointwise. -/
@[expose]
noncomputable def doubleDecTrans : addDecFunctor.{u} ⟶ addDecFunctor.{u} where
  app _ := ↾fun d x ↦ ULift.up (2 * (d x).down)

instance instIsMonoidalDoubleDecTrans : NatTrans.IsMonoidal doubleDecTrans.{u} where
  unit := by
    ext _; funext _
    change ULift.up (2 * 0) = ULift.up 0
    rfl
  tensor _ _ := by
    ext p; funext x
    change ULift.up (2 * ((p.1 x.1).down + (p.2 x.2).down)) =
      ULift.up (2 * (p.1 x.1).down + 2 * (p.2 x.2).down)
    rw [Nat.mul_add]

/-- Positive nontriviality witness: `DecoratedSpan (Type u) addDecFunctor` has distinct
endomorphisms on `PUnit`. -/
theorem exists_distinct_hom_addDec :
    homMk (X := DecoratedSpan.mk (F := addDecFunctor.{u}) PUnit.{u + 1})
        (Y := DecoratedSpan.mk PUnit.{u + 1})
        ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 0⟩ ≠
      homMk ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 1⟩ := by
  intro heq
  obtain ⟨_, -, -, hdec⟩ := (homMk_eq_iff _ _).mp heq
  have hval : 1 = 0 := congrArg (fun d ↦ (d PUnit.unit).down) hdec
  omega

/-- Positive nontriviality witness: `frobOne` on `ULift Bool` in
`DecoratedSpan (Type u) addDecFunctor` is not an isomorphism. -/
theorem not_isIso_frobOne_bool :
    ¬ IsIso (HypergraphCategory.frobOne
      (⟨ULift.{u} Bool⟩ : DecoratedSpan (Type u) addDecFunctor.{u})) := by
  intro hiso
  let B : DecoratedSpan (Type u) addDecFunctor.{u} := ⟨ULift.{u} Bool⟩
  have hcomp_right : HypergraphCategory.frobOne B ≫ inv (HypergraphCategory.frobOne B) = 𝟙 _ :=
    IsIso.hom_inv_id _
  have hcomp_left : inv (HypergraphCategory.frobOne B) ≫ HypergraphCategory.frobOne B = 𝟙 B :=
    IsIso.inv_hom_id _
  generalize inv (HypergraphCategory.frobOne B) = g at hcomp_right hcomp_left
  induction g using induction_on with | _ S =>
  -- Step 1: `frobOne B ≫ homMk S = 𝟙 _` forces `S.apex ≅ PUnit`, so `S.apex` is a subsingleton.
  change HypergraphCategory.frobOne B ≫ homMk S = 𝟙 (DecoratedSpan.mk PUnit.{u + 1}) at hcomp_right
  rw [frobOne_eq_homMk,
    homMk_comp_eq_of_isPullback _ _ S.l (𝟙 S.apex) IsPullback.of_id_snd,
    ofSpanDec_eq_homMk, ← pureMap_id, pureMap_eq_homMk, homMk_eq_iff] at hcomp_right
  obtain ⟨eApex, -, -, -⟩ := hcomp_right
  -- Step 2: `homMk S ≫ frobOne B = 𝟙 B` makes `S.l` surjective onto `ULift Bool`.
  rw [frobOne_eq_homMk, homMk_comp, ← pureMap_id, pureMap_eq_homMk, homMk_eq_iff] at hcomp_left
  obtain ⟨ePb, hleft, -, -⟩ := hcomp_left
  rw [Category.comp_id] at hleft
  have hfst_eq :
      Limits.pullback.fst S.r (toUnit B.of) (ePb.inv (ULift.up true)) =
        Limits.pullback.fst S.r (toUnit B.of) (ePb.inv (ULift.up false)) :=
    (Iso.toEquiv eApex).injective (Subsingleton.elim _ _)
  have htrue :
      S.l (Limits.pullback.fst S.r (toUnit B.of) (ePb.inv (ULift.up true))) = ULift.up true :=
    (congrArg (fun f ↦ f (ePb.inv (ULift.up true))) hleft).symm.trans
      (congrArg (fun k ↦ k (ULift.up true)) ePb.inv_hom_id)
  have hfalse :
      S.l (Limits.pullback.fst S.r (toUnit B.of) (ePb.inv (ULift.up false))) = ULift.up false :=
    (congrArg (fun f ↦ f (ePb.inv (ULift.up false))) hleft).symm.trans
      (congrArg (fun k ↦ k (ULift.up false)) ePb.inv_hom_id)
  rw [hfst_eq] at htrue
  exact Bool.noConfusion (congrArg ULift.down (htrue.symm.trans hfalse))

/-- `DecoratedSpan.map doubleDecTrans` is a hypergraph functor mapping distinct decorations `1`
and `2` on `PUnit` to distinct decorations `2` and `4`. -/
theorem map_doubleDecTrans_preserves_distinct :
    (map (C := Type u) doubleDecTrans.{u}).IsHypergraph ∧
      (map (C := Type u) doubleDecTrans.{u}).map
          (homMk (X := DecoratedSpan.mk (F := addDecFunctor.{u}) PUnit.{u + 1})
            (Y := DecoratedSpan.mk PUnit.{u + 1})
            ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 1⟩) ≠
        (map (C := Type u) doubleDecTrans.{u}).map
          (homMk ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 2⟩) := by
  refine ⟨inferInstance, fun heq ↦ ?_⟩
  simp only [map_homMk] at heq
  obtain ⟨_, -, -, hdec⟩ := (homMk_eq_iff _ _).mp heq
  have hval : 2 * 2 = 2 * 1 := congrArg (fun d ↦ (d PUnit.unit).down) hdec
  omega

private theorem nonempty_and_subsingleton_apex_of_comp_eq_id
    {T U : PreHom addDecFunctor.{u} PUnit.{u + 1} PUnit.{u + 1}}
    (hcomp : homMk (X := DecoratedSpan.mk (F := addDecFunctor.{u}) PUnit.{u + 1})
      (Y := DecoratedSpan.mk PUnit.{u + 1}) T ≫ homMk U = 𝟙 _) :
    Nonempty T.apex ∧ Subsingleton T.apex := by
  rw [homMk_comp, ← pureMap_id, pureMap_eq_homMk, homMk_eq_iff] at hcomp
  obtain ⟨ePb, -, -, -⟩ := hcomp
  have hpb : IsPullback (Limits.pullback.fst T.r U.l)
      (Limits.pullback.snd T.r U.l) T.r U.l :=
    IsPullback.of_hasPullback T.r U.l
  have hp₀ : Limits.pullback T.r U.l := ePb.inv PUnit.unit
  refine ⟨⟨Limits.pullback.fst T.r U.l hp₀⟩, ⟨fun a b ↦ ?_⟩⟩
  let u₀ : U.apex := Limits.pullback.snd T.r U.l hp₀
  obtain ⟨pa, ha, -⟩ := Limits.Types.exists_of_isPullback hpb a u₀ (Subsingleton.elim _ _)
  obtain ⟨pb, hb, -⟩ := Limits.Types.exists_of_isPullback hpb b u₀ (Subsingleton.elim _ _)
  have hpab : pa = pb := (Iso.toEquiv ePb).injective (Subsingleton.elim _ _)
  rw [← ha, ← hb, hpab]

private theorem not_commute_doubleDec_of_right_inv
    (h k : DecoratedSpan.mk (F := addDecFunctor.{u}) PUnit.{u + 1} ⟶
      DecoratedSpan.mk PUnit.{u + 1})
    (hcomp : h ≫ k = 𝟙 _)
    (hcomm :
      (map (C := Type u) doubleDecTrans.{u}).map
          (homMk (X := DecoratedSpan.mk (F := addDecFunctor.{u}) PUnit.{u + 1})
            (Y := DecoratedSpan.mk PUnit.{u + 1})
            ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 1⟩) ≫ h =
        h ≫ homMk ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 1⟩) :
    False := by
  induction h using induction_on with | _ T =>
  induction k using induction_on with | _ U =>
  -- Step 1: Invertibility of `homMk T` forces `T.apex` to be a nonempty subsingleton.
  obtain ⟨⟨t₀⟩, hsub⟩ := nonempty_and_subsingleton_apex_of_comp_eq_id hcomp
  -- Step 2: Comparing decorations at `t₀` gives `d_T(t₀) + 1 = 2 + d_T(t₀)`, contradiction.
  rw [map_homMk] at hcomm
  change homMk (PreHom.map doubleDecTrans.{u}
        ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 1⟩) ≫ homMk T =
      homMk T ≫ homMk ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 1⟩ at hcomm
  rw [homMk_comp_eq_of_isPullback _ _ T.l (𝟙 T.apex) IsPullback.of_id_snd,
    homMk_comp_eq_of_isPullback _ _ (𝟙 T.apex) T.r IsPullback.of_id_fst,
    ofSpanDec_eq_homMk, ofSpanDec_eq_homMk, homMk_eq_iff] at hcomm
  obtain ⟨φ, -, -, hdec⟩ := hcomm
  have hval := congrArg (fun d ↦ (d t₀).down) hdec
  change ((addDecFunctor.{u}.map (lift (𝟙 T.apex) T.r).op
      (μ addDecFunctor.{u} (op T.apex) (op PUnit.{u + 1}) (T.dec, fun _ ↦ ULift.up 1)))
        (φ.hom t₀)).down =
    ((addDecFunctor.{u}.map (lift T.l (𝟙 T.apex)).op
      (μ addDecFunctor.{u} (op PUnit.{u + 1}) (op T.apex)
        (doubleDecTrans.{u}.app (op PUnit.{u + 1}) (fun _ ↦ ULift.up 1), T.dec))) t₀).down
    at hval
  rw [hsub.elim (φ.hom t₀) t₀] at hval
  change (T.dec t₀).down + 1 = 2 * 1 + (T.dec t₀).down at hval
  omega

/-- Negative nontriviality witness: `DecoratedSpan.map doubleDecTrans` is not naturally isomorphic
to the identity functor on `DecoratedSpan (Type u) addDecFunctor`. -/
theorem not_nonempty_iso_id_doubleDecTrans :
    ¬ Nonempty (map (C := Type u) doubleDecTrans.{u} ≅
      𝟭 (DecoratedSpan (Type u) addDecFunctor.{u})) := by
  rintro ⟨η⟩
  let X : DecoratedSpan (Type u) addDecFunctor.{u} := ⟨PUnit.{u + 1}⟩
  let f : X ⟶ X := homMk ⟨PUnit.{u + 1}, 𝟙 _, 𝟙 _, fun _ ↦ ULift.up 1⟩
  exact not_commute_doubleDec_of_right_inv (η.hom.app X) (η.inv.app X)
    (Iso.hom_inv_id_app η X) (η.hom.naturality f)

end Witnesses

end DecoratedSpan

end CategoryTheory
