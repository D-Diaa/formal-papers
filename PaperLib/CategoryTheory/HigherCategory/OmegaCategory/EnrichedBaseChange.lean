/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.OmegaCategory.Products
public import TauCeti.CategoryTheory.Enriched.EnrichedCat

/-!
# Change-of-Enrichment Inclusions for Single-Sorted Higher Categories

This module constructs the full and faithful change-of-enrichment inclusion functors from
$\omega\text{-}\mathbf{Cat}$-enriched and $n\text{-}\mathbf{Cat}$-enriched categories into
$\omega^+\text{-}\mathbf{Cat}$-enriched categories along
`CategoryTheory.OmegaCat.forgetToOmegaPlusCat` and `CategoryTheory.StrictNCat.forgetToOmegaPlusCat`,
together with the canonical dimension-reindexing equivalence
`StrictNCat (1 + n) ≌ StrictNCat (n + 1)`. All results are proved under standard Lean axioms:

1. **Change of Enrichment Along `OmegaCat ⥤ OmegaPlusCat`**:
   The object wrapper `PaperLib.CategoryTheory.EnrichOmegaToPlus`, its induced
   `OmegaPlusCat`-enriched category instance
   `PaperLib.CategoryTheory.instEnrichedCategoryEnrichOmegaToPlus`, functor promotion
   `PaperLib.CategoryTheory.EnrichOmegaToPlus.mapFunctor`, morphism extraction
   `PaperLib.CategoryTheory.EnrichOmegaToPlus.unmapHom`, and the full and faithful
   change-of-enrichment inclusion `PaperLib.CategoryTheory.enrichedOmegaCatForgetToOmegaPlus`.
2. **Change of Enrichment Along `StrictNCat n ⥤ OmegaPlusCat`**:
   The object wrapper `PaperLib.CategoryTheory.EnrichStrictNCatToPlus`, its induced
   `OmegaPlusCat`-enriched category instance
   `PaperLib.CategoryTheory.instEnrichedCategoryEnrichStrictNCatToPlus`, functor promotion
   `PaperLib.CategoryTheory.EnrichStrictNCatToPlus.mapFunctor`, morphism extraction
   `PaperLib.CategoryTheory.EnrichStrictNCatToPlus.unmapHom`, and the full and faithful
   change-of-enrichment inclusion `PaperLib.CategoryTheory.enrichedStrictNCatForgetToOmegaPlus`.
3. **Dimension Reindexing Equivalence**:
   The canonical equivalence `PaperLib.CategoryTheory.strictOneAddEquivAddOne` between
   `StrictNCat (1 + n)` and `StrictNCat (n + 1)` induced by `1 + n = n + 1`.

## Main definitions

- `PaperLib.CategoryTheory.EnrichOmegaToPlus`,
  `PaperLib.CategoryTheory.instEnrichedCategoryEnrichOmegaToPlus`,
  `PaperLib.CategoryTheory.EnrichOmegaToPlus.mapFunctor`,
  `PaperLib.CategoryTheory.EnrichOmegaToPlus.unmapHom`,
  `PaperLib.CategoryTheory.enrichedOmegaCatForgetToOmegaPlus`,
  `PaperLib.CategoryTheory.fullyFaithfulEnrichedOmegaCatForgetToOmegaPlus`
- `PaperLib.CategoryTheory.EnrichStrictNCatToPlus`,
  `PaperLib.CategoryTheory.instEnrichedCategoryEnrichStrictNCatToPlus`,
  `PaperLib.CategoryTheory.EnrichStrictNCatToPlus.mapFunctor`,
  `PaperLib.CategoryTheory.EnrichStrictNCatToPlus.unmapHom`,
  `PaperLib.CategoryTheory.enrichedStrictNCatForgetToOmegaPlus`,
  `PaperLib.CategoryTheory.fullyFaithfulEnrichedStrictNCatForgetToOmegaPlus`
- `PaperLib.CategoryTheory.strictOneAddEquivAddOne`

## Main results

- `PaperLib.CategoryTheory.EnrichOmegaToPlus.unmapHom_forget_map`,
  `PaperLib.CategoryTheory.EnrichOmegaToPlus.forget_map_unmapHom`,
  `PaperLib.CategoryTheory.instFullEnrichedOmegaCatForgetToOmegaPlus`,
  `PaperLib.CategoryTheory.instFaithfulEnrichedOmegaCatForgetToOmegaPlus`:
  round-trip identities and full faithfulness of `enrichedOmegaCatForgetToOmegaPlus`.
- `PaperLib.CategoryTheory.EnrichStrictNCatToPlus.unmapHom_forget_map`,
  `PaperLib.CategoryTheory.EnrichStrictNCatToPlus.forget_map_unmapHom`,
  `PaperLib.CategoryTheory.instFullEnrichedStrictNCatForgetToOmegaPlus`,
  `PaperLib.CategoryTheory.instFaithfulEnrichedStrictNCatForgetToOmegaPlus`:
  round-trip identities and full faithfulness of `enrichedStrictNCatForgetToOmegaPlus`.
- `PaperLib.CategoryTheory.strictOneAddEquivAddOne_functor_obj_carrier`,
  `PaperLib.CategoryTheory.strictOneAddEquivAddOne_functor_obj_str`,
  `PaperLib.CategoryTheory.strictOneAddEquivAddOne_functor_map`,
  `PaperLib.CategoryTheory.strictOneAddEquivAddOne_inverse_obj_carrier`,
  `PaperLib.CategoryTheory.strictOneAddEquivAddOne_inverse_obj_str`,
  `PaperLib.CategoryTheory.strictOneAddEquivAddOne_inverse_map`:
  componentwise preservation laws for `strictOneAddEquivAddOne`.

## References

- [G. M. Kelly, *Basic concepts of enriched category theory*][kelly2005], Repr. Theory Appl.
  Categ. **10** (2005), 1–137, Sections 1.2–1.3.
- [K. Morrison and D. Penneys, *Monoidal Categories Enriched in Braided Monoidal Categories*]
  [morrison-penney-enriched], Internat. Math. Res. Notices **2019** (2017), no. 11, 3527–3579,
  doi:10.1093/imrn/rnx217.
- [E. Riehl, *Category theory in context*][riehl2017], Dover Publications (2017), Chapter 1,
  ISBN 048680903X.
- [E. Riehl and D. Verity, *Elements of $\infty$-Category Theory*][RiehlVerity2022], Cambridge
  Studies in Advanced Mathematics, Cambridge University Press (2022),
  doi:10.1017/9781108936880.
- R. Street, *The algebra of oriented simplexes*, J. Pure Appl. Algebra **49** (1987), 283–335.

## Tags

omega-category, strict n-category, enriched category, change of enrichment, base change
-/

public section

open CategoryTheory MonoidalCategory

namespace PaperLib.CategoryTheory

universe u

section OmegaToPlus

/-- Object wrapper equipping an `OmegaCat.{u}`-enriched category `C` with its induced
`OmegaPlusCat.{u}`-enriched category structure along `OmegaCat.forgetToOmegaPlusCat`. -/
@[ext]
structure EnrichOmegaToPlus (C : Type u) : Type u where
  /-- Underlying object of `C`. -/
  val : C

namespace EnrichOmegaToPlus

/-- Underlying object projection of `EnrichOmegaToPlus.mk`. -/
@[simp]
lemma mk_val {C : Type u} (u : C) : (EnrichOmegaToPlus.mk u).val = u := rfl

/-- `EnrichOmegaToPlus C` inherits `Inhabited` from `C`. -/
instance instInhabited (C : Type u) [Inhabited C] : Inhabited (EnrichOmegaToPlus C) :=
  ⟨⟨default⟩⟩

/-- `EnrichOmegaToPlus C` inherits `Nonempty` from `C`. -/
instance instNonempty (C : Type u) [Nonempty C] : Nonempty (EnrichOmegaToPlus C) :=
  Nonempty.elim ‹_› fun x ↦ ⟨⟨x⟩⟩

/-- `EnrichOmegaToPlus C` inherits nontriviality from `C`. -/
instance instNontrivial (C : Type u) [Nontrivial C] : Nontrivial (EnrichOmegaToPlus C) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne C
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg EnrichOmegaToPlus.val h)⟩⟩

end EnrichOmegaToPlus

/-- Induced `OmegaPlusCat.{u}`-enriched category structure on `EnrichOmegaToPlus C` obtained from
an `OmegaCat.{u}`-enriched category `C` along `OmegaCat.{u} ⥤ OmegaPlusCat.{u}`. -/
instance instEnrichedCategoryEnrichOmegaToPlus (C : Type u) [EnrichedCategory OmegaCat.{u} C] :
    EnrichedCategory OmegaPlusCat.{u} (EnrichOmegaToPlus C) where
  Hom u v := (u.val ⟶[OmegaCat.{u}] v.val).toOmegaPlusCat
  id u := eId OmegaCat.{u} u.val
  comp u v w := eComp OmegaCat.{u} u.val v.val w.val
  id_comp u v := e_id_comp OmegaCat.{u} u.val v.val
  comp_id u v := e_comp_id OmegaCat.{u} u.val v.val
  assoc t u v w := e_assoc OmegaCat.{u} t.val u.val v.val w.val

namespace EnrichOmegaToPlus

/-- Hom-objects in `EnrichOmegaToPlus C` are the underlying $\omega^+$-categories of the
hom-objects in `C`. -/
lemma hom_eq {C : Type u} [EnrichedCategory OmegaCat.{u} C] (u v : EnrichOmegaToPlus C) :
    (u ⟶[OmegaPlusCat.{u}] v) = (u.val ⟶[OmegaCat.{u}] v.val).toOmegaPlusCat :=
  rfl

/-- Enriched identity morphisms in `EnrichOmegaToPlus C` agree with those of `C`. -/
lemma eId_eq {C : Type u} [EnrichedCategory OmegaCat.{u} C] (u : EnrichOmegaToPlus C) :
    eId OmegaPlusCat.{u} u = eId OmegaCat.{u} u.val :=
  rfl

/-- Enriched composition in `EnrichOmegaToPlus C` agrees with composition in `C`. -/
lemma eComp_eq {C : Type u} [EnrichedCategory OmegaCat.{u} C] (u v w : EnrichOmegaToPlus C) :
    eComp OmegaPlusCat.{u} u v w = eComp OmegaCat.{u} u.val v.val w.val :=
  rfl

/-- Promote an `OmegaCat.{u}`-enriched functor `F` to an `OmegaPlusCat.{u}`-enriched functor
`EnrichOmegaToPlus C ⟶ EnrichOmegaToPlus D`. -/
@[expose, simps obj_val, simps -isSimp map]
def mapFunctor {C D : Type u} [EnrichedCategory OmegaCat.{u} C] [EnrichedCategory OmegaCat.{u} D]
    (F : EnrichedFunctor OmegaCat.{u} C D) :
    EnrichedFunctor OmegaPlusCat.{u} (EnrichOmegaToPlus C) (EnrichOmegaToPlus D) where
  obj u := ⟨F.obj u.val⟩
  map u v := F.map u.val v.val
  map_id u := F.map_id u.val
  map_comp u v w := F.map_comp u.val v.val w.val

/-- Promoting the identity `OmegaCat`-enriched functor yields the identity
`OmegaPlusCat`-enriched functor. -/
@[simp, grind =]
lemma mapFunctor_id (C : Type u) [EnrichedCategory OmegaCat.{u} C] :
    mapFunctor (EnrichedFunctor.id OmegaCat.{u} C) =
      EnrichedFunctor.id OmegaPlusCat.{u} (EnrichOmegaToPlus C) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Promoting a composite of `OmegaCat`-enriched functors yields the composite of promoted
functors. -/
@[simp, grind =]
lemma mapFunctor_comp {C D E : Type u} [EnrichedCategory OmegaCat.{u} C]
    [EnrichedCategory OmegaCat.{u} D] [EnrichedCategory OmegaCat.{u} E]
    (F : EnrichedFunctor OmegaCat.{u} C D) (G : EnrichedFunctor OmegaCat.{u} D E) :
    mapFunctor (F.comp OmegaCat.{u} G) =
      (mapFunctor F).comp OmegaPlusCat.{u} (mapFunctor G) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

end EnrichOmegaToPlus

/-- Full and faithful change-of-enrichment inclusion functor
$(\omega\text{-}\mathbf{Cat})\text{-}\mathbf{Cat} \hookrightarrow
(\omega^+\text{-}\mathbf{Cat})\text{-}\mathbf{Cat}$ induced by `OmegaCat.forgetToOmegaPlusCat`. -/
@[expose]
def enrichedOmegaCatForgetToOmegaPlus :
    EnrichedCat.{u, u + 1, u} OmegaCat.{u} ⥤ EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u} where
  obj A := EnrichedCat.of OmegaPlusCat.{u} (EnrichOmegaToPlus A)
  map f := EnrichOmegaToPlus.mapFunctor f
  map_id _ := EnrichOmegaToPlus.mapFunctor_id _
  map_comp _ _ := EnrichOmegaToPlus.mapFunctor_comp _ _

/-- Object action of `PaperLib.CategoryTheory.enrichedOmegaCatForgetToOmegaPlus`. -/
@[grind =]
lemma enrichedOmegaCatForgetToOmegaPlus_obj (A : EnrichedCat.{u, u + 1, u} OmegaCat.{u}) :
    enrichedOmegaCatForgetToOmegaPlus.obj A =
      EnrichedCat.of OmegaPlusCat.{u} (EnrichOmegaToPlus A) := rfl

/-- Morphism action of `PaperLib.CategoryTheory.enrichedOmegaCatForgetToOmegaPlus`. -/
@[grind =]
lemma enrichedOmegaCatForgetToOmegaPlus_map {A B : EnrichedCat.{u, u + 1, u} OmegaCat.{u}}
    (f : A ⟶ B) :
    enrichedOmegaCatForgetToOmegaPlus.map f = EnrichOmegaToPlus.mapFunctor f := rfl

namespace EnrichOmegaToPlus

/-- Extract a morphism `A ⟶ B` in `EnrichedCat OmegaCat` from a morphism between their images in
`EnrichedCat OmegaPlusCat`. -/
@[expose, simps obj, simps -isSimp map]
def unmapHom {A B : EnrichedCat.{u, u + 1, u} OmegaCat.{u}}
    (F : enrichedOmegaCatForgetToOmegaPlus.obj A ⟶ enrichedOmegaCatForgetToOmegaPlus.obj B) :
    A ⟶ B where
  obj u := (F.obj ⟨u⟩).val
  map u v := F.map ⟨u⟩ ⟨v⟩
  map_id u := F.map_id ⟨u⟩
  map_comp u v w := F.map_comp ⟨u⟩ ⟨v⟩ ⟨w⟩

/-- Extracting along `unmapHom` preserves identity morphisms. -/
lemma unmapHom_id (A : EnrichedCat.{u, u + 1, u} OmegaCat.{u}) :
    unmapHom (𝟙 (enrichedOmegaCatForgetToOmegaPlus.obj A)) = 𝟙 A :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Extracting along `unmapHom` preserves composition of morphisms. -/
lemma unmapHom_comp {A B C : EnrichedCat.{u, u + 1, u} OmegaCat.{u}}
    (F : enrichedOmegaCatForgetToOmegaPlus.obj A ⟶ enrichedOmegaCatForgetToOmegaPlus.obj B)
    (G : enrichedOmegaCatForgetToOmegaPlus.obj B ⟶ enrichedOmegaCatForgetToOmegaPlus.obj C) :
    unmapHom (F ≫ G) = unmapHom F ≫ unmapHom G :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Extracting the underlying `OmegaCat`-functor from `EnrichOmegaToPlus.mapFunctor f` recovers
`f`. -/
@[simp, grind =]
theorem unmapHom_mapFunctor {A B : EnrichedCat.{u, u + 1, u} OmegaCat.{u}} (f : A ⟶ B) :
    unmapHom (mapFunctor f) = f :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Promoting `EnrichOmegaToPlus.unmapHom F` via `EnrichOmegaToPlus.mapFunctor` recovers `F`. -/
@[grind =]
theorem mapFunctor_unmapHom {A B : EnrichedCat.{u, u + 1, u} OmegaCat.{u}}
    (F : enrichedOmegaCatForgetToOmegaPlus.obj A ⟶ enrichedOmegaCatForgetToOmegaPlus.obj B) :
    mapFunctor (unmapHom F) = F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Extracting the underlying `OmegaCat`-functor from `enrichedOmegaCatForgetToOmegaPlus.map f`
recovers `f`. -/
theorem unmapHom_forget_map {A B : EnrichedCat.{u, u + 1, u} OmegaCat.{u}} (f : A ⟶ B) :
    unmapHom (enrichedOmegaCatForgetToOmegaPlus.map f) = f :=
  unmapHom_mapFunctor f

/-- Promoting `EnrichOmegaToPlus.unmapHom F` along `enrichedOmegaCatForgetToOmegaPlus` recovers
`F`. -/
theorem forget_map_unmapHom {A B : EnrichedCat.{u, u + 1, u} OmegaCat.{u}}
    (F : enrichedOmegaCatForgetToOmegaPlus.obj A ⟶ enrichedOmegaCatForgetToOmegaPlus.obj B) :
    enrichedOmegaCatForgetToOmegaPlus.map (unmapHom F) = F :=
  mapFunctor_unmapHom F

end EnrichOmegaToPlus

/-- Explicit `Functor.FullyFaithful` witness for `enrichedOmegaCatForgetToOmegaPlus`. -/
@[expose]
def fullyFaithfulEnrichedOmegaCatForgetToOmegaPlus :
    enrichedOmegaCatForgetToOmegaPlus.{u}.FullyFaithful where
  preimage F := EnrichOmegaToPlus.unmapHom F
  map_preimage F := EnrichOmegaToPlus.forget_map_unmapHom F
  preimage_map f := EnrichOmegaToPlus.unmapHom_forget_map f

/-- The change-of-enrichment functor `enrichedOmegaCatForgetToOmegaPlus` is full. -/
instance instFullEnrichedOmegaCatForgetToOmegaPlus :
    enrichedOmegaCatForgetToOmegaPlus.{u}.Full :=
  fullyFaithfulEnrichedOmegaCatForgetToOmegaPlus.full

/-- The change-of-enrichment functor `enrichedOmegaCatForgetToOmegaPlus` is faithful. -/
instance instFaithfulEnrichedOmegaCatForgetToOmegaPlus :
    enrichedOmegaCatForgetToOmegaPlus.{u}.Faithful :=
  fullyFaithfulEnrichedOmegaCatForgetToOmegaPlus.faithful

end OmegaToPlus

section StrictNCatToPlus

/-- Object wrapper equipping a `StrictNCat.{u} n`-enriched category `C` with its induced
`OmegaPlusCat.{u}`-enriched category structure along `StrictNCat.forgetToOmegaPlusCat n`. -/
@[ext]
structure EnrichStrictNCatToPlus (n : ℕ) (C : Type u) : Type u where
  /-- Underlying object of `C`. -/
  val : C

namespace EnrichStrictNCatToPlus

/-- Underlying object projection of `EnrichStrictNCatToPlus.mk`. -/
@[simp]
lemma mk_val {n : ℕ} {C : Type u} (u : C) :
    (EnrichStrictNCatToPlus.mk (n := n) u).val = u := rfl

/-- `EnrichStrictNCatToPlus n C` inherits `Inhabited` from `C`. -/
instance instInhabited (n : ℕ) (C : Type u) [Inhabited C] :
    Inhabited (EnrichStrictNCatToPlus n C) :=
  ⟨⟨default⟩⟩

/-- `EnrichStrictNCatToPlus n C` inherits `Nonempty` from `C`. -/
instance instNonempty (n : ℕ) (C : Type u) [Nonempty C] :
    Nonempty (EnrichStrictNCatToPlus n C) :=
  Nonempty.elim ‹_› fun x ↦ ⟨⟨x⟩⟩

/-- `EnrichStrictNCatToPlus n C` inherits nontriviality from `C`. -/
instance instNontrivial (n : ℕ) (C : Type u) [Nontrivial C] :
    Nontrivial (EnrichStrictNCatToPlus n C) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne C
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg EnrichStrictNCatToPlus.val h)⟩⟩

end EnrichStrictNCatToPlus

/-- Induced `OmegaPlusCat.{u}`-enriched category structure on `EnrichStrictNCatToPlus n C`
obtained from a `StrictNCat.{u} n`-enriched category `C` along
`StrictNCat.{u} n ⥤ OmegaPlusCat.{u}`. -/
instance instEnrichedCategoryEnrichStrictNCatToPlus (n : ℕ) (C : Type u)
    [EnrichedCategory (StrictNCat.{u} n) C] :
    EnrichedCategory OmegaPlusCat.{u} (EnrichStrictNCatToPlus n C) where
  Hom u v := (u.val ⟶[StrictNCat.{u} n] v.val).toOmegaPlusCat
  id u := eId (StrictNCat.{u} n) u.val
  comp u v w := eComp (StrictNCat.{u} n) u.val v.val w.val
  id_comp u v := e_id_comp (StrictNCat.{u} n) u.val v.val
  comp_id u v := e_comp_id (StrictNCat.{u} n) u.val v.val
  assoc t u v w := e_assoc (StrictNCat.{u} n) t.val u.val v.val w.val

namespace EnrichStrictNCatToPlus

/-- Hom-objects in `EnrichStrictNCatToPlus n C` are the underlying $\omega^+$-categories of the
hom-objects in `C`. -/
lemma hom_eq {n : ℕ} {C : Type u} [EnrichedCategory (StrictNCat.{u} n) C]
    (u v : EnrichStrictNCatToPlus n C) :
    (u ⟶[OmegaPlusCat.{u}] v) = (u.val ⟶[StrictNCat.{u} n] v.val).toOmegaPlusCat :=
  rfl

/-- Enriched identity morphisms in `EnrichStrictNCatToPlus n C` agree with those of `C`. -/
lemma eId_eq {n : ℕ} {C : Type u} [EnrichedCategory (StrictNCat.{u} n) C]
    (u : EnrichStrictNCatToPlus n C) :
    eId OmegaPlusCat.{u} u = eId (StrictNCat.{u} n) u.val :=
  rfl

/-- Enriched composition in `EnrichStrictNCatToPlus n C` agrees with composition in `C`. -/
lemma eComp_eq {n : ℕ} {C : Type u} [EnrichedCategory (StrictNCat.{u} n) C]
    (u v w : EnrichStrictNCatToPlus n C) :
    eComp OmegaPlusCat.{u} u v w = eComp (StrictNCat.{u} n) u.val v.val w.val :=
  rfl

/-- Promote a `StrictNCat.{u} n`-enriched functor `F` to an `OmegaPlusCat.{u}`-enriched functor
`EnrichStrictNCatToPlus n C ⟶ EnrichStrictNCatToPlus n D`. -/
@[expose, simps obj_val, simps -isSimp map]
def mapFunctor {n : ℕ} {C D : Type u}
    [EnrichedCategory (StrictNCat.{u} n) C] [EnrichedCategory (StrictNCat.{u} n) D]
    (F : EnrichedFunctor (StrictNCat.{u} n) C D) :
    EnrichedFunctor OmegaPlusCat.{u}
      (EnrichStrictNCatToPlus n C) (EnrichStrictNCatToPlus n D) where
  obj u := ⟨F.obj u.val⟩
  map u v := F.map u.val v.val
  map_id u := F.map_id u.val
  map_comp u v w := F.map_comp u.val v.val w.val

/-- Promoting the identity `StrictNCat n`-enriched functor yields the identity
`OmegaPlusCat`-enriched functor. -/
@[simp, grind =]
lemma mapFunctor_id (n : ℕ) (C : Type u) [EnrichedCategory (StrictNCat.{u} n) C] :
    mapFunctor (EnrichedFunctor.id (StrictNCat.{u} n) C) =
      EnrichedFunctor.id OmegaPlusCat.{u} (EnrichStrictNCatToPlus n C) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Promoting a composite of `StrictNCat n`-enriched functors yields the composite of promoted
functors. -/
@[simp, grind =]
lemma mapFunctor_comp {n : ℕ} {C D E : Type u} [EnrichedCategory (StrictNCat.{u} n) C]
    [EnrichedCategory (StrictNCat.{u} n) D] [EnrichedCategory (StrictNCat.{u} n) E]
    (F : EnrichedFunctor (StrictNCat.{u} n) C D) (G : EnrichedFunctor (StrictNCat.{u} n) D E) :
    mapFunctor (F.comp (StrictNCat.{u} n) G) =
      (mapFunctor F).comp OmegaPlusCat.{u} (mapFunctor G) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

end EnrichStrictNCatToPlus

/-- Full and faithful change-of-enrichment inclusion functor
$(n\text{-}\mathbf{Cat})\text{-}\mathbf{Cat} \hookrightarrow
(\omega^+\text{-}\mathbf{Cat})\text{-}\mathbf{Cat}$ induced by
`StrictNCat.forgetToOmegaPlusCat n`. -/
@[expose]
def enrichedStrictNCatForgetToOmegaPlus (n : ℕ) :
    EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n) ⥤ EnrichedCat.{u, u + 1, u} OmegaPlusCat.{u} where
  obj A := EnrichedCat.of OmegaPlusCat.{u} (EnrichStrictNCatToPlus n A)
  map f := EnrichStrictNCatToPlus.mapFunctor f
  map_id _ := EnrichStrictNCatToPlus.mapFunctor_id n _
  map_comp _ _ := EnrichStrictNCatToPlus.mapFunctor_comp _ _

/-- Object action of `PaperLib.CategoryTheory.enrichedStrictNCatForgetToOmegaPlus n`. -/
@[grind =]
lemma enrichedStrictNCatForgetToOmegaPlus_obj (n : ℕ)
    (A : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)) :
    (enrichedStrictNCatForgetToOmegaPlus n).obj A =
      EnrichedCat.of OmegaPlusCat.{u} (EnrichStrictNCatToPlus n A) := rfl

/-- Morphism action of `PaperLib.CategoryTheory.enrichedStrictNCatForgetToOmegaPlus n`. -/
@[grind =]
lemma enrichedStrictNCatForgetToOmegaPlus_map (n : ℕ)
    {A B : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)} (f : A ⟶ B) :
    (enrichedStrictNCatForgetToOmegaPlus n).map f = EnrichStrictNCatToPlus.mapFunctor f := rfl

namespace EnrichStrictNCatToPlus

/-- Extract a morphism `A ⟶ B` in `EnrichedCat (StrictNCat n)` from a morphism between their images
in `EnrichedCat OmegaPlusCat`. -/
@[expose, simps obj, simps -isSimp map]
def unmapHom {n : ℕ} {A B : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)}
    (F : (enrichedStrictNCatForgetToOmegaPlus n).obj A ⟶
      (enrichedStrictNCatForgetToOmegaPlus n).obj B) :
    A ⟶ B where
  obj u := (F.obj ⟨u⟩).val
  map u v := F.map ⟨u⟩ ⟨v⟩
  map_id u := F.map_id ⟨u⟩
  map_comp u v w := F.map_comp ⟨u⟩ ⟨v⟩ ⟨w⟩

/-- Extracting along `EnrichStrictNCatToPlus.unmapHom` preserves identity morphisms. -/
lemma unmapHom_id (n : ℕ) (A : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)) :
    unmapHom (𝟙 ((enrichedStrictNCatForgetToOmegaPlus n).obj A)) = 𝟙 A :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Extracting along `EnrichStrictNCatToPlus.unmapHom` preserves composition of morphisms. -/
lemma unmapHom_comp {n : ℕ} {A B C : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)}
    (F : (enrichedStrictNCatForgetToOmegaPlus n).obj A ⟶
      (enrichedStrictNCatForgetToOmegaPlus n).obj B)
    (G : (enrichedStrictNCatForgetToOmegaPlus n).obj B ⟶
      (enrichedStrictNCatForgetToOmegaPlus n).obj C) :
    unmapHom (F ≫ G) = unmapHom F ≫ unmapHom G :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Extracting the underlying `StrictNCat n`-functor from `EnrichStrictNCatToPlus.mapFunctor f`
recovers `f`. -/
@[simp, grind =]
theorem unmapHom_mapFunctor {n : ℕ} {A B : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)}
    (f : A ⟶ B) :
    unmapHom (mapFunctor f) = f :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Promoting `EnrichStrictNCatToPlus.unmapHom F` via `EnrichStrictNCatToPlus.mapFunctor` recovers
`F`. -/
@[grind =]
theorem mapFunctor_unmapHom {n : ℕ} {A B : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)}
    (F : (enrichedStrictNCatForgetToOmegaPlus n).obj A ⟶
      (enrichedStrictNCatForgetToOmegaPlus n).obj B) :
    mapFunctor (unmapHom F) = F :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- Extracting the underlying `StrictNCat n`-functor from
`(enrichedStrictNCatForgetToOmegaPlus n).map f` recovers `f`. -/
theorem unmapHom_forget_map (n : ℕ)
    {A B : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)} (f : A ⟶ B) :
    unmapHom ((enrichedStrictNCatForgetToOmegaPlus n).map f) = f :=
  unmapHom_mapFunctor f

/-- Promoting `EnrichStrictNCatToPlus.unmapHom F` along `enrichedStrictNCatForgetToOmegaPlus n`
recovers `F`. -/
theorem forget_map_unmapHom (n : ℕ)
    {A B : EnrichedCat.{u, u + 1, u} (StrictNCat.{u} n)}
    (F : (enrichedStrictNCatForgetToOmegaPlus n).obj A ⟶
      (enrichedStrictNCatForgetToOmegaPlus n).obj B) :
    (enrichedStrictNCatForgetToOmegaPlus n).map (unmapHom F) = F :=
  mapFunctor_unmapHom F

end EnrichStrictNCatToPlus

/-- Explicit `Functor.FullyFaithful` witness for `enrichedStrictNCatForgetToOmegaPlus n`. -/
@[expose]
def fullyFaithfulEnrichedStrictNCatForgetToOmegaPlus (n : ℕ) :
    (enrichedStrictNCatForgetToOmegaPlus.{u} n).FullyFaithful where
  preimage F := EnrichStrictNCatToPlus.unmapHom F
  map_preimage F := EnrichStrictNCatToPlus.forget_map_unmapHom n F
  preimage_map f := EnrichStrictNCatToPlus.unmapHom_forget_map n f

/-- The change-of-enrichment functor `enrichedStrictNCatForgetToOmegaPlus n` is full. -/
instance instFullEnrichedStrictNCatForgetToOmegaPlus (n : ℕ) :
    (enrichedStrictNCatForgetToOmegaPlus.{u} n).Full :=
  (fullyFaithfulEnrichedStrictNCatForgetToOmegaPlus n).full

/-- The change-of-enrichment functor `enrichedStrictNCatForgetToOmegaPlus n` is faithful. -/
instance instFaithfulEnrichedStrictNCatForgetToOmegaPlus (n : ℕ) :
    (enrichedStrictNCatForgetToOmegaPlus.{u} n).Faithful :=
  (fullyFaithfulEnrichedStrictNCatForgetToOmegaPlus n).faithful

end StrictNCatToPlus

section DimensionReindexing

/-- Canonical equivalence `StrictNCat (1 + n) ≌ StrictNCat (n + 1)` induced by `1 + n = n + 1`. -/
@[expose]
def strictOneAddEquivAddOne (n : ℕ) :
    StrictNCat.{u} (1 + n) ≌ StrictNCat.{u} (n + 1) where
  functor :=
    { obj X := @StrictNCat.of.{u} (n + 1) X X.str (Nat.add_comm 1 n ▸ X.isStrictNCat)
      map F := F }
  inverse :=
    { obj X := @StrictNCat.of.{u} (1 + n) X X.str (Nat.add_comm n 1 ▸ X.isStrictNCat)
      map F := F }
  unitIso := NatIso.ofComponents
    (fun X ↦ { hom := 𝟙 X.toOmegaCat, inv := 𝟙 X.toOmegaCat,
               hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
  counitIso := NatIso.ofComponents
    (fun X ↦ { hom := 𝟙 X.toOmegaCat, inv := 𝟙 X.toOmegaCat,
               hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ ↦ OmegaPlusCat.Hom.ext_fn rfl)
  functor_unitIso_comp _ := OmegaPlusCat.Hom.ext_fn rfl

/-- Carrier type of `(strictOneAddEquivAddOne n).functor.obj X`. -/
@[simp, grind =]
lemma strictOneAddEquivAddOne_functor_obj_carrier (n : ℕ) (X : StrictNCat.{u} (1 + n)) :
    ((strictOneAddEquivAddOne n).functor.obj X).Carrier = X.Carrier := rfl

/-- Underlying $\omega^+$-category structure of `(strictOneAddEquivAddOne n).functor.obj X`. -/
@[simp, grind =]
lemma strictOneAddEquivAddOne_functor_obj_str (n : ℕ) (X : StrictNCat.{u} (1 + n)) :
    ((strictOneAddEquivAddOne n).functor.obj X).str = X.str := rfl

/-- Morphism action of `(strictOneAddEquivAddOne n).functor`. -/
@[grind =]
lemma strictOneAddEquivAddOne_functor_map (n : ℕ) {X Y : StrictNCat.{u} (1 + n)} (F : X ⟶ Y) :
    (strictOneAddEquivAddOne n).functor.map F = F := rfl

/-- Carrier type of `(strictOneAddEquivAddOne n).inverse.obj X`. -/
@[simp, grind =]
lemma strictOneAddEquivAddOne_inverse_obj_carrier (n : ℕ) (X : StrictNCat.{u} (n + 1)) :
    ((strictOneAddEquivAddOne n).inverse.obj X).Carrier = X.Carrier := rfl

/-- Underlying $\omega^+$-category structure of `(strictOneAddEquivAddOne n).inverse.obj X`. -/
@[simp, grind =]
lemma strictOneAddEquivAddOne_inverse_obj_str (n : ℕ) (X : StrictNCat.{u} (n + 1)) :
    ((strictOneAddEquivAddOne n).inverse.obj X).str = X.str := rfl

/-- Morphism action of `(strictOneAddEquivAddOne n).inverse`. -/
@[grind =]
lemma strictOneAddEquivAddOne_inverse_map (n : ℕ) {X Y : StrictNCat.{u} (n + 1)} (F : X ⟶ Y) :
    (strictOneAddEquivAddOne n).inverse.map F = F := rfl

/-- Cell action of the forward unit component `(strictOneAddEquivAddOne n).unitIso.hom.app X`. -/
@[simp, grind =]
lemma strictOneAddEquivAddOne_unitIso_hom_app_fn (n : ℕ) (X : StrictNCat.{u} (1 + n)) (x : X) :
    ((strictOneAddEquivAddOne n).unitIso.hom.app X).fn x = x := rfl

/-- Cell action of the inverse unit component `(strictOneAddEquivAddOne n).unitIso.inv.app X`. -/
@[simp, grind =]
lemma strictOneAddEquivAddOne_unitIso_inv_app_fn (n : ℕ) (X : StrictNCat.{u} (1 + n)) (x : X) :
    ((strictOneAddEquivAddOne n).unitIso.inv.app X).fn x = x := rfl

/-- Cell action of the forward counit component
`(strictOneAddEquivAddOne n).counitIso.hom.app X`. -/
@[simp, grind =]
lemma strictOneAddEquivAddOne_counitIso_hom_app_fn (n : ℕ) (X : StrictNCat.{u} (n + 1)) (x : X) :
    ((strictOneAddEquivAddOne n).counitIso.hom.app X).fn x = x := rfl

/-- Cell action of the inverse counit component
`(strictOneAddEquivAddOne n).counitIso.inv.app X`. -/
@[simp, grind =]
lemma strictOneAddEquivAddOne_counitIso_inv_app_fn (n : ℕ) (X : StrictNCat.{u} (n + 1)) (x : X) :
    ((strictOneAddEquivAddOne n).counitIso.inv.app X).fn x = x := rfl

end DimensionReindexing

section Witnesses

private structure NatEnrichWitness where
  val : ℕ

private abbrev natDiscOmega : OmegaCat.{0} :=
  OmegaCat.of ℕ (StreetOmegaPlusCat.discrete ℕ)

private abbrev natDiscStrictN (n : ℕ) : StrictNCat.{0} n :=
  @StrictNCat.of.{0} n ℕ (StreetOmegaPlusCat.discrete ℕ)
    (IsStrictNCat.mono (Nat.zero_le n) inferInstance)

private abbrev natDiscZero : OmegaPlusCat.chosenTerminal.{0} ⟶ natDiscOmega.toOmegaPlusCat :=
  OmegaPlusCat.Hom.mk' (fun _ ↦ (0 : ℕ)) (IsOmegaPlusFunctor.of_discrete _)

private abbrev natDiscAdd :
    OmegaPlusCat.prodObj natDiscOmega.toOmegaPlusCat natDiscOmega.toOmegaPlusCat ⟶
      natDiscOmega.toOmegaPlusCat :=
  OmegaPlusCat.Hom.mk' (fun p : ℕ × ℕ ↦ p.1 + p.2) (IsOmegaPlusFunctor.of_discrete _)

private abbrev natDiscDouble : natDiscOmega.toOmegaPlusCat ⟶ natDiscOmega.toOmegaPlusCat :=
  OmegaPlusCat.Hom.mk' (fun k : ℕ ↦ 2 * k) (IsOmegaPlusFunctor.of_discrete _)

private instance instEnrichedCategoryOmegaNatEnrichWitness :
    EnrichedCategory OmegaCat.{0} NatEnrichWitness where
  Hom _ _ := natDiscOmega
  id _ := natDiscZero
  comp _ _ _ := natDiscAdd
  id_comp _ _ := OmegaPlusCat.Hom.ext_fn (funext fun k ↦ Nat.zero_add k)
  comp_id _ _ := OmegaPlusCat.Hom.ext_fn (funext fun k ↦ Nat.add_zero k)
  assoc _ _ _ _ := OmegaPlusCat.Hom.ext_fn (funext fun p ↦ Nat.add_assoc p.1 p.2.1 p.2.2)

private instance instEnrichedCategoryStrictNNatEnrichWitness (n : ℕ) :
    EnrichedCategory (StrictNCat.{0} n) NatEnrichWitness where
  Hom _ _ := natDiscStrictN n
  id _ := natDiscZero
  comp _ _ _ := natDiscAdd
  id_comp _ _ := OmegaPlusCat.Hom.ext_fn (funext fun k ↦ Nat.zero_add k)
  comp_id _ _ := OmegaPlusCat.Hom.ext_fn (funext fun k ↦ Nat.add_zero k)
  assoc _ _ _ _ := OmegaPlusCat.Hom.ext_fn (funext fun p ↦ Nat.add_assoc p.1 p.2.1 p.2.2)

private def shiftDoubleOmegaFunctor :
    EnrichedFunctor OmegaCat.{0} NatEnrichWitness NatEnrichWitness where
  obj u := ⟨u.val + 1⟩
  map _ _ := natDiscDouble
  map_id _ := OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl)
  map_comp _ _ _ := OmegaPlusCat.Hom.ext_fn (funext fun p ↦ Nat.mul_add 2 p.1 p.2)

private def shiftDoubleStrictNFunctor (n : ℕ) :
    EnrichedFunctor (StrictNCat.{0} n) NatEnrichWitness NatEnrichWitness where
  obj u := ⟨u.val + 1⟩
  map _ _ := natDiscDouble
  map_id _ := OmegaPlusCat.Hom.ext_fn (funext fun _ ↦ rfl)
  map_comp _ _ _ := OmegaPlusCat.Hom.ext_fn (funext fun p ↦ Nat.mul_add 2 p.1 p.2)

-- Non-vacuity witness for `enrichedOmegaCatForgetToOmegaPlus`,
-- `enrichedStrictNCatForgetToOmegaPlus`, and `strictOneAddEquivAddOne`.
private theorem exists_nontrivial_enrichedBaseChange (n : ℕ) :
    ∃ (A : EnrichedCat.{0, 1, 0} OmegaCat.{0}) (f : A ⟶ A)
      (B : EnrichedCat.{0, 1, 0} (StrictNCat.{0} n)) (g : B ⟶ B)
      (X : StrictNCat.{0} (1 + n)) (h : X ⟶ X),
      Nontrivial A ∧ (∀ u v : A, Nontrivial (u ⟶[OmegaCat.{0}] v)) ∧
      enrichedOmegaCatForgetToOmegaPlus.map f ≠ 𝟙 (enrichedOmegaCatForgetToOmegaPlus.obj A) ∧
      Nontrivial B ∧ (∀ u v : B, Nontrivial (u ⟶[StrictNCat.{0} n] v)) ∧
      (enrichedStrictNCatForgetToOmegaPlus n).map g ≠
        𝟙 ((enrichedStrictNCatForgetToOmegaPlus n).obj B) ∧
      Nontrivial X ∧ ¬ IsStrictNCat 0 X.str ∧
      (strictOneAddEquivAddOne n).functor.map h ≠
        𝟙 ((strictOneAddEquivAddOne n).functor.obj X) := by
  let A : EnrichedCat.{0, 1, 0} OmegaCat.{0} := EnrichedCat.of OmegaCat.{0} NatEnrichWitness
  let B : EnrichedCat.{0, 1, 0} (StrictNCat.{0} n) :=
    EnrichedCat.of (StrictNCat.{0} n) NatEnrichWitness
  have hNontrivWitness : Nontrivial NatEnrichWitness :=
    ⟨⟨⟨0⟩, ⟨1⟩, fun hEq ↦ Nat.zero_ne_one (congrArg NatEnrichWitness.val hEq)⟩⟩
  have hNontrivNatOmega : Nontrivial natDiscOmega :=
    ⟨⟨(0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩⟩
  have hNontrivNatStrict : Nontrivial (natDiscStrictN n) :=
    ⟨⟨(0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩⟩
  let X : StrictNCat.{0} (1 + n) :=
    @StrictNCat.of.{0} (1 + n) (Arrow ℕ) (StreetOmegaPlusCat.ofArrow ℕ)
      (IsStrictNCat.mono (Nat.le_add_right 1 n) inferInstance)
  let succFunctor : ℕ ⥤ ℕ := Monotone.functor fun _ _ hle ↦ Nat.succ_le_succ hle
  let h : X ⟶ X := ⟨StreetOmegaPlusFunctor.ofFunctor succFunctor⟩
  have hNotDisc : ¬ IsStrictNCat 0 X.str := fun h0 ↦ by
    have hcell : X.str.src 0 StreetOmegaPlusCat.natArrow01 = StreetOmegaPlusCat.natArrow01 :=
      h0.isNCell StreetOmegaPlusCat.natArrow01
    exact Nat.zero_ne_one (congrArg Arrow.right hcell)
  refine ⟨A, shiftDoubleOmegaFunctor, B, shiftDoubleStrictNFunctor n, X, h,
    hNontrivWitness, fun _ _ ↦ hNontrivNatOmega, fun hf ↦ ?_,
    hNontrivWitness, fun _ _ ↦ hNontrivNatStrict, fun hg ↦ ?_,
    StreetOmegaPlusCat.nontrivial_arrow_nat, hNotDisc, fun hh ↦ ?_⟩
  · have hobj := congrArg (fun F : enrichedOmegaCatForgetToOmegaPlus.obj A ⟶
        enrichedOmegaCatForgetToOmegaPlus.obj A ↦ (F.obj ⟨⟨0⟩⟩).val.val) hf
    exact Nat.one_ne_zero hobj
  · have hobj := congrArg (fun F : (enrichedStrictNCatForgetToOmegaPlus n).obj B ⟶
        (enrichedStrictNCatForgetToOmegaPlus n).obj B ↦ (F.obj ⟨⟨0⟩⟩).val.val) hg
    exact Nat.one_ne_zero hobj
  · have hfn := congrArg (fun F : (strictOneAddEquivAddOne n).functor.obj X ⟶
        (strictOneAddEquivAddOne n).functor.obj X ↦ (F.fn (Arrow.mk (𝟙 (0 : ℕ)))).left) hh
    exact Nat.one_ne_zero hfn

end Witnesses

end PaperLib.CategoryTheory
