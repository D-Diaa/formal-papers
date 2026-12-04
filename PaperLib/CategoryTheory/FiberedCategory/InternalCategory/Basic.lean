module

public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration

/-!
# The Category of Internal Categories, Degeneracies, Adjunctions, and Base Change

This module organizes internal categories and internal functors in an ambient category `C` into a
category `InternalCategory C`, develops the functorial action on composable pairs and the
`2`-truncated simplicial degeneracy structure, characterizes categorical isomorphisms in
`InternalCategory C`, establishes the discrete--object adjunction, constructs pushforward functors
along pullback-preserving functors, and separates non-discrete internal categories from discrete
ones.

## Main definitions

- `PaperLib.CategoryTheory.InternalCategory.instCategory`: category instance on
  `InternalCategory C` with `InternalFunctor` morphisms.
- `PaperLib.CategoryTheory.InternalFunctor.map₂`: induced composable-pair morphism
  `E.compDom ⟶ B.compDom`.
- `PaperLib.CategoryTheory.InternalCategory.degenZero`,
  `PaperLib.CategoryTheory.InternalCategory.degenOne`: degree-`1` simplicial degeneracies
  $s^1_0, s^1_1 : E_1 \to E_2$.
- `PaperLib.CategoryTheory.InternalCategory.isoMk`,
  `PaperLib.CategoryTheory.InternalCategory.isoOfComponents`: constructors for categorical
  isomorphisms in `InternalCategory C`.
- `PaperLib.CategoryTheory.InternalCategory.objFunctor`,
  `PaperLib.CategoryTheory.InternalCategory.morFunctor`,
  `PaperLib.CategoryTheory.InternalCategory.compDomFunctor`,
  `PaperLib.CategoryTheory.InternalCategory.discreteFunctor`,
  `PaperLib.CategoryTheory.InternalCategory.discreteFunctorFullyFaithful`,
  `PaperLib.CategoryTheory.InternalCategory.discreteObjAdj`: forgetful functors, full and faithful
  discrete embedding, and the adjunction `discreteFunctor C ⊣ objFunctor C`.
- `PaperLib.CategoryTheory.Functor.mapInternalCategoryObj`,
  `PaperLib.CategoryTheory.Functor.mapInternalFunctor`,
  `PaperLib.CategoryTheory.Functor.mapInternalCategory`: pushforward of internal categories and
  internal functors along pullback-preserving functors.

## Main results

- `PaperLib.CategoryTheory.InternalCategory.hom_ext`,
  `PaperLib.CategoryTheory.InternalFunctor.map₂_compMor`,
  `PaperLib.CategoryTheory.InternalFunctor.map₂_id`,
  `PaperLib.CategoryTheory.InternalFunctor.map₂_comp`: extensionality and functoriality on
  composable pairs.
- `PaperLib.CategoryTheory.InternalCategory.degenZero_compMor`,
  `PaperLib.CategoryTheory.InternalCategory.degenOne_compMor`,
  `PaperLib.CategoryTheory.InternalCategory.idMor_degenZero_eq_idMor_degenOne`,
  `PaperLib.CategoryTheory.InternalCategory.map_degenZero`,
  `PaperLib.CategoryTheory.InternalCategory.map_degenOne`: `2`-truncated simplicial identities and
  naturality of degree-`1` degeneracies.
- `PaperLib.CategoryTheory.InternalCategory.isIso_iff`,
  `PaperLib.CategoryTheory.InternalCategory.instIsIsoObj`,
  `PaperLib.CategoryTheory.InternalCategory.instIsIsoMap`,
  `PaperLib.CategoryTheory.InternalCategory.instIsIsoMap₂`: componentwise characterization of
  categorical isomorphisms in `InternalCategory C`.
- `PaperLib.CategoryTheory.InternalCategory.instFullDiscreteFunctor`,
  `PaperLib.CategoryTheory.InternalCategory.instFaithfulDiscreteFunctor`,
  `PaperLib.CategoryTheory.Functor.instFaithfulMapInternalCategory`: fullness and faithfulness
  results.
- `PaperLib.CategoryTheory.InternalCategory.src_eq_tgt_of_iso_discrete`,
  `PaperLib.CategoryTheory.exists_nontrivial_nonDiscrete_internalCategory_type`: separation of
  non-discrete internal categories from discrete ones.

## References

- P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford Logic Guides,
  vol. 43, Oxford University Press, 2002, `doi:10.1093/oso/9780198515982.001.0001`.
- F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications, vol. 50, Cambridge University Press, 1994,
  `doi:10.1017/cbo9780511525858`.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, 1998, `doi:10.1007/978-1-4757-4721-8`.
- R. Street, "Cosmoi of Internal Categories", *Transactions of the American Mathematical Society*
  **258** (1980), 271–318, `doi:10.1090/s0002-9947-1980-0558176-3`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

section CategoryAndSimplicial

universe v u

/-! ### 1. Category Structure on `InternalCategory C` -/

/-- Category structure on `InternalCategory C` with internal functors as morphisms, componentwise
identities, and componentwise composition. -/
instance InternalCategory.instCategory (C : Type u) [Category.{v} C] :
    Category (InternalCategory C) where
  Hom := InternalFunctor
  id := InternalFunctor.id
  comp := InternalFunctor.comp
  id_comp := InternalFunctor.id_comp
  comp_id := InternalFunctor.comp_id
  assoc := InternalFunctor.comp_assoc

namespace InternalCategory

variable {C : Type u} [Category.{v} C]

/-- Explicit unfolding of categorical identity in `InternalCategory C`. -/
lemma id_def (E : InternalCategory C) : (𝟙 E : E ⟶ E) = InternalFunctor.id E := rfl

/-- Explicit unfolding of categorical composition in `InternalCategory C`. -/
lemma comp_def {E B D : InternalCategory C} (f : E ⟶ B) (g : B ⟶ D) :
    f ≫ g = f.comp g := rfl

/-- Object component of the identity morphism in `InternalCategory C`. -/
@[simp, grind =]
lemma id_obj (E : InternalCategory C) : (𝟙 E : E ⟶ E).obj = 𝟙 E.obj := rfl

/-- Morphism component of the identity morphism in `InternalCategory C`. -/
@[simp, grind =]
lemma id_map (E : InternalCategory C) : (𝟙 E : E ⟶ E).map = 𝟙 E.mor := rfl

/-- Object component of a composite morphism in `InternalCategory C`. -/
@[reassoc, simp, grind =]
lemma comp_obj {E B D : InternalCategory C} (f : E ⟶ B) (g : B ⟶ D) :
    (f ≫ g).obj = f.obj ≫ g.obj := rfl

/-- Morphism component of a composite morphism in `InternalCategory C`. -/
@[reassoc, simp, grind =]
lemma comp_map {E B D : InternalCategory C} (f : E ⟶ B) (g : B ⟶ D) :
    (f ≫ g).map = f.map ≫ g.map := rfl

/-- Two morphisms in `InternalCategory C` are equal if and only if their object and morphism
components coincide. -/
@[ext]
lemma hom_ext {E B : InternalCategory C} {f g : E ⟶ B}
    (hobj : f.obj = g.obj) (hmap : f.map = g.map) : f = g :=
  InternalFunctor.ext hobj hmap

end InternalCategory

/-! ### 2. Induced Morphism on Composable Pairs -/

namespace InternalFunctor

variable {C : Type u} [Category.{v} C]

/-- The morphism `E.compDom ⟶ B.compDom` on composable-pair pullbacks induced by an internal
functor `f : E ⟶ B`. -/
@[expose]
noncomputable def map₂ {E B : InternalCategory C} (f : E ⟶ B) : E.compDom ⟶ B.compDom :=
  B.isPullback.lift (E.fst ≫ f.map) (E.snd ≫ f.map)
    (by rw [Category.assoc, f.map_tgt, ← Category.assoc, E.isPullback.w,
      Category.assoc, ← f.map_src, ← Category.assoc])

/-- Explicit unfolding of `InternalFunctor.map₂`. -/
lemma map₂_def {E B : InternalCategory C} (f : E ⟶ B) :
    map₂ f = B.isPullback.lift (E.fst ≫ f.map) (E.snd ≫ f.map)
      (by rw [Category.assoc, f.map_tgt, ← Category.assoc, E.isPullback.w,
        Category.assoc, ← f.map_src, ← Category.assoc]) := rfl

/-- First projection compatibility of `InternalFunctor.map₂`. -/
@[reassoc (attr := simp), grind =]
lemma map₂_fst {E B : InternalCategory C} (f : E ⟶ B) :
    map₂ f ≫ B.fst = E.fst ≫ f.map :=
  B.isPullback.lift_fst _ _ _

/-- Second projection compatibility of `InternalFunctor.map₂`. -/
@[reassoc (attr := simp), grind =]
lemma map₂_snd {E B : InternalCategory C} (f : E ⟶ B) :
    map₂ f ≫ B.snd = E.snd ≫ f.map :=
  B.isPullback.lift_snd _ _ _

/-- Compatibility of `InternalFunctor.map₂` with internal composition `compMor`. -/
@[reassoc (attr := simp), grind =]
lemma map₂_compMor {E B : InternalCategory C} (f : E ⟶ B) :
    map₂ f ≫ B.compMor = E.compMor ≫ f.map :=
  f.compMor_map.symm

/-- Functoriality of `InternalFunctor.map₂` on identity internal functors. -/
@[simp, grind =]
lemma map₂_id (E : InternalCategory C) : map₂ (𝟙 E : E ⟶ E) = 𝟙 E.compDom :=
  E.isPullback.hom_ext (by simp) (by simp)

/-- Functoriality of `InternalFunctor.map₂` on composite internal functors. -/
@[reassoc, simp, grind =]
lemma map₂_comp {E B D : InternalCategory C} (f : E ⟶ B) (g : B ⟶ D) :
    map₂ (f ≫ g) = map₂ f ≫ map₂ g :=
  D.isPullback.hom_ext (by simp) (by simp)

end InternalFunctor

/-! ### 3. Degree-1 Simplicial Degeneracies and 2-Truncated Simplicial Identities -/

namespace InternalCategory

variable {C : Type u} [Category.{v} C]

/-- Degree-`1` simplicial degeneracy $s^1_0 : E_1 \to E_2$ sending a morphism $a$ to the
composable pair $(a, e(t(a)))$. -/
@[expose]
noncomputable def degenZero (E : InternalCategory C) : E.mor ⟶ E.compDom :=
  E.isPullback.lift (𝟙 E.mor) (E.tgt ≫ E.idMor)
    (by rw [Category.id_comp, Category.assoc, E.id_src, Category.comp_id])

/-- Explicit unfolding of `InternalCategory.degenZero`. -/
lemma degenZero_def (E : InternalCategory C) :
    degenZero E = E.isPullback.lift (𝟙 E.mor) (E.tgt ≫ E.idMor)
      (by rw [Category.id_comp, Category.assoc, E.id_src, Category.comp_id]) := rfl

/-- Degree-`1` simplicial degeneracy $s^1_1 : E_1 \to E_2$ sending a morphism $a$ to the
composable pair $(e(s(a)), a)$. -/
@[expose]
noncomputable def degenOne (E : InternalCategory C) : E.mor ⟶ E.compDom :=
  E.isPullback.lift (E.src ≫ E.idMor) (𝟙 E.mor)
    (by rw [Category.assoc, E.id_tgt, Category.comp_id, Category.id_comp])

/-- Explicit unfolding of `InternalCategory.degenOne`. -/
lemma degenOne_def (E : InternalCategory C) :
    degenOne E = E.isPullback.lift (E.src ≫ E.idMor) (𝟙 E.mor)
      (by rw [Category.assoc, E.id_tgt, Category.comp_id, Category.id_comp]) := rfl

/-- Simplicial face-degeneracy identity $\pi_1 \circ s^1_0 = \mathrm{id}_{E_1}$. -/
@[reassoc (attr := simp), grind =]
lemma degenZero_fst (E : InternalCategory C) :
    degenZero E ≫ E.fst = 𝟙 E.mor :=
  E.isPullback.lift_fst _ _ _

/-- Simplicial face-degeneracy identity $\pi_2 \circ s^1_0 = e \circ t$. -/
@[reassoc (attr := simp), grind =]
lemma degenZero_snd (E : InternalCategory C) :
    degenZero E ≫ E.snd = E.tgt ≫ E.idMor :=
  E.isPullback.lift_snd _ _ _

/-- Simplicial face-degeneracy identity $m \circ s^1_0 = \mathrm{id}_{E_1}$. -/
@[reassoc (attr := simp), grind =]
lemma degenZero_compMor (E : InternalCategory C) :
    degenZero E ≫ E.compMor = 𝟙 E.mor :=
  E.comp_id_mor

/-- Simplicial face-degeneracy identity $\pi_1 \circ s^1_1 = e \circ s$. -/
@[reassoc (attr := simp), grind =]
lemma degenOne_fst (E : InternalCategory C) :
    degenOne E ≫ E.fst = E.src ≫ E.idMor :=
  E.isPullback.lift_fst _ _ _

/-- Simplicial face-degeneracy identity $\pi_2 \circ s^1_1 = \mathrm{id}_{E_1}$. -/
@[reassoc (attr := simp), grind =]
lemma degenOne_snd (E : InternalCategory C) :
    degenOne E ≫ E.snd = 𝟙 E.mor :=
  E.isPullback.lift_snd _ _ _

/-- Simplicial face-degeneracy identity $m \circ s^1_1 = \mathrm{id}_{E_1}$. -/
@[reassoc (attr := simp), grind =]
lemma degenOne_compMor (E : InternalCategory C) :
    degenOne E ≫ E.compMor = 𝟙 E.mor :=
  E.id_comp_mor

/-- The `2`-truncated simplicial degeneracy identity $s^1_0 \circ s^0_0 = s^1_1 \circ s^0_0$. -/
@[reassoc]
theorem idMor_degenZero_eq_idMor_degenOne (E : InternalCategory C) :
    E.idMor ≫ degenZero E = E.idMor ≫ degenOne E :=
  E.isPullback.hom_ext (by simp) (by simp)

/-- Naturality of `InternalCategory.degenZero` with respect to an internal functor `f : E ⟶ B`. -/
@[reassoc]
theorem map_degenZero {E B : InternalCategory C} (f : E ⟶ B) :
    f.map ≫ degenZero B = degenZero E ≫ InternalFunctor.map₂ f :=
  B.isPullback.hom_ext (by simp) (by simp)

/-- Naturality of `InternalCategory.degenOne` with respect to an internal functor `f : E ⟶ B`. -/
@[reassoc]
theorem map_degenOne {E B : InternalCategory C} (f : E ⟶ B) :
    f.map ≫ degenOne B = degenOne E ≫ InternalFunctor.map₂ f :=
  B.isPullback.hom_ext (by simp) (by simp)

/-! ### 4. Categorical Isomorphisms in `InternalCategory C` -/

/-- Construct an isomorphism `E ≅ B` in `InternalCategory C` from component isomorphisms
`objIso : E.obj ≅ B.obj` and `morIso : E.mor ≅ B.mor` whose forward morphisms satisfy the internal
functor axioms. -/
@[expose]
noncomputable def isoMk {E B : InternalCategory C}
    (objIso : E.obj ≅ B.obj) (morIso : E.mor ≅ B.mor)
    (hsrc : morIso.hom ≫ B.src = E.src ≫ objIso.hom)
    (htgt : morIso.hom ≫ B.tgt = E.tgt ≫ objIso.hom)
    (hid : E.idMor ≫ morIso.hom = objIso.hom ≫ B.idMor)
    (hcomp : E.compMor ≫ morIso.hom =
      B.isPullback.lift (E.fst ≫ morIso.hom) (E.snd ≫ morIso.hom)
        (by rw [Category.assoc, htgt, ← Category.assoc, E.isPullback.w,
          Category.assoc, ← hsrc, ← Category.assoc]) ≫ B.compMor) :
    E ≅ B where
  hom :=
    { obj := objIso.hom
      map := morIso.hom
      map_src := hsrc
      map_tgt := htgt
      idMor_map := hid
      compMor_map := hcomp }
  inv :=
    have hinv_src : morIso.inv ≫ E.src = B.src ≫ objIso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hsrc, Category.assoc, objIso.hom_inv_id,
        Category.comp_id]
    have hinv_tgt : morIso.inv ≫ E.tgt = B.tgt ≫ objIso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, htgt, Category.assoc, objIso.hom_inv_id,
        Category.comp_id]
    have hinv_id : B.idMor ≫ morIso.inv = objIso.inv ≫ E.idMor := by
      rw [Iso.comp_inv_eq, Category.assoc, hid, ← Category.assoc, objIso.inv_hom_id,
        Category.id_comp]
    { obj := objIso.inv
      map := morIso.inv
      map_src := hinv_src
      map_tgt := hinv_tgt
      idMor_map := hinv_id
      compMor_map := by
        let homFun : E ⟶ B :=
          { obj := objIso.hom, map := morIso.hom, map_src := hsrc, map_tgt := htgt,
            idMor_map := hid, compMor_map := hcomp }
        let invMap₂ : B.compDom ⟶ E.compDom :=
          E.isPullback.lift (B.fst ≫ morIso.inv) (B.snd ≫ morIso.inv)
            (by rw [Category.assoc, hinv_tgt, ← Category.assoc, B.isPullback.w,
              Category.assoc, ← hinv_src, ← Category.assoc])
        have hinv_map₂ : invMap₂ ≫ InternalFunctor.map₂ homFun = 𝟙 B.compDom :=
          B.isPullback.hom_ext
            (by simp [invMap₂, homFun])
            (by simp [invMap₂, homFun])
        change B.compMor ≫ morIso.inv = invMap₂ ≫ E.compMor
        rw [Iso.comp_inv_eq, Category.assoc]
        change B.compMor = invMap₂ ≫ (E.compMor ≫ homFun.map)
        rw [← InternalFunctor.map₂_compMor homFun, ← Category.assoc, hinv_map₂, Category.id_comp] }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

/-- Forward object component of `InternalCategory.isoMk`. -/
@[simp, grind =]
lemma isoMk_hom_obj {E B : InternalCategory C}
    (objIso : E.obj ≅ B.obj) (morIso : E.mor ≅ B.mor)
    (hsrc : morIso.hom ≫ B.src = E.src ≫ objIso.hom)
    (htgt : morIso.hom ≫ B.tgt = E.tgt ≫ objIso.hom)
    (hid : E.idMor ≫ morIso.hom = objIso.hom ≫ B.idMor)
    (hcomp : E.compMor ≫ morIso.hom =
      B.isPullback.lift (E.fst ≫ morIso.hom) (E.snd ≫ morIso.hom)
        (by rw [Category.assoc, htgt, ← Category.assoc, E.isPullback.w,
          Category.assoc, ← hsrc, ← Category.assoc]) ≫ B.compMor) :
    (isoMk objIso morIso hsrc htgt hid hcomp).hom.obj = objIso.hom := rfl

/-- Forward morphism component of `InternalCategory.isoMk`. -/
@[simp, grind =]
lemma isoMk_hom_map {E B : InternalCategory C}
    (objIso : E.obj ≅ B.obj) (morIso : E.mor ≅ B.mor)
    (hsrc : morIso.hom ≫ B.src = E.src ≫ objIso.hom)
    (htgt : morIso.hom ≫ B.tgt = E.tgt ≫ objIso.hom)
    (hid : E.idMor ≫ morIso.hom = objIso.hom ≫ B.idMor)
    (hcomp : E.compMor ≫ morIso.hom =
      B.isPullback.lift (E.fst ≫ morIso.hom) (E.snd ≫ morIso.hom)
        (by rw [Category.assoc, htgt, ← Category.assoc, E.isPullback.w,
          Category.assoc, ← hsrc, ← Category.assoc]) ≫ B.compMor) :
    (isoMk objIso morIso hsrc htgt hid hcomp).hom.map = morIso.hom := rfl

/-- Inverse object component of `InternalCategory.isoMk`. -/
@[simp, grind =]
lemma isoMk_inv_obj {E B : InternalCategory C}
    (objIso : E.obj ≅ B.obj) (morIso : E.mor ≅ B.mor)
    (hsrc : morIso.hom ≫ B.src = E.src ≫ objIso.hom)
    (htgt : morIso.hom ≫ B.tgt = E.tgt ≫ objIso.hom)
    (hid : E.idMor ≫ morIso.hom = objIso.hom ≫ B.idMor)
    (hcomp : E.compMor ≫ morIso.hom =
      B.isPullback.lift (E.fst ≫ morIso.hom) (E.snd ≫ morIso.hom)
        (by rw [Category.assoc, htgt, ← Category.assoc, E.isPullback.w,
          Category.assoc, ← hsrc, ← Category.assoc]) ≫ B.compMor) :
    (isoMk objIso morIso hsrc htgt hid hcomp).inv.obj = objIso.inv := rfl

/-- Inverse morphism component of `InternalCategory.isoMk`. -/
@[simp, grind =]
lemma isoMk_inv_map {E B : InternalCategory C}
    (objIso : E.obj ≅ B.obj) (morIso : E.mor ≅ B.mor)
    (hsrc : morIso.hom ≫ B.src = E.src ≫ objIso.hom)
    (htgt : morIso.hom ≫ B.tgt = E.tgt ≫ objIso.hom)
    (hid : E.idMor ≫ morIso.hom = objIso.hom ≫ B.idMor)
    (hcomp : E.compMor ≫ morIso.hom =
      B.isPullback.lift (E.fst ≫ morIso.hom) (E.snd ≫ morIso.hom)
        (by rw [Category.assoc, htgt, ← Category.assoc, E.isPullback.w,
          Category.assoc, ← hsrc, ← Category.assoc]) ≫ B.compMor) :
    (isoMk objIso morIso hsrc htgt hid hcomp).inv.map = morIso.inv := rfl

/-- Upgrade an internal functor `f : E ⟶ B` whose object and morphism components are isomorphisms
in `C` to an isomorphism `E ≅ B` in `InternalCategory C`. -/
@[expose]
noncomputable def isoOfComponents {E B : InternalCategory C} (f : E ⟶ B)
    [IsIso f.obj] [IsIso f.map] : E ≅ B :=
  isoMk (asIso f.obj) (asIso f.map) f.map_src f.map_tgt f.idMor_map f.compMor_map

/-- Forward morphism of `InternalCategory.isoOfComponents`. -/
@[simp]
lemma isoOfComponents_hom {E B : InternalCategory C} (f : E ⟶ B)
    [IsIso f.obj] [IsIso f.map] : (isoOfComponents f).hom = f := by
  ext <;> simp [isoOfComponents]

/-- Inverse object component of `InternalCategory.isoOfComponents`. -/
@[simp]
lemma isoOfComponents_inv_obj {E B : InternalCategory C} (f : E ⟶ B)
    [IsIso f.obj] [IsIso f.map] : (isoOfComponents f).inv.obj = inv f.obj := by
  simp [isoOfComponents]

/-- Inverse morphism component of `InternalCategory.isoOfComponents`. -/
@[simp]
lemma isoOfComponents_inv_map {E B : InternalCategory C} (f : E ⟶ B)
    [IsIso f.obj] [IsIso f.map] : (isoOfComponents f).inv.map = inv f.map := by
  simp [isoOfComponents]

/-- The object component `f.obj` of an isomorphism `f : E ⟶ B` in `InternalCategory C` is an
isomorphism in `C`. -/
instance instIsIsoObj {E B : InternalCategory C} (f : E ⟶ B) [IsIso f] : IsIso f.obj :=
  ⟨(inv f).obj,
    by rw [← comp_obj, IsIso.hom_inv_id, id_obj],
    by rw [← comp_obj, IsIso.inv_hom_id, id_obj]⟩

/-- The morphism component `f.map` of an isomorphism `f : E ⟶ B` in `InternalCategory C` is an
isomorphism in `C`. -/
instance instIsIsoMap {E B : InternalCategory C} (f : E ⟶ B) [IsIso f] : IsIso f.map :=
  ⟨(inv f).map,
    by rw [← comp_map, IsIso.hom_inv_id, id_map],
    by rw [← comp_map, IsIso.inv_hom_id, id_map]⟩

/-- The composable-pair morphism `f.map₂` of an isomorphism `f : E ⟶ B` in `InternalCategory C` is
an isomorphism in `C`. -/
instance instIsIsoMap₂ {E B : InternalCategory C} (f : E ⟶ B) [IsIso f] :
    IsIso (InternalFunctor.map₂ f) :=
  ⟨InternalFunctor.map₂ (inv f),
    by rw [← InternalFunctor.map₂_comp, IsIso.hom_inv_id, InternalFunctor.map₂_id],
    by rw [← InternalFunctor.map₂_comp, IsIso.inv_hom_id, InternalFunctor.map₂_id]⟩

/-- A morphism `f : E ⟶ B` in `InternalCategory C` is an isomorphism if and only if both `f.obj`
and `f.map` are isomorphisms in `C`. -/
theorem isIso_iff {E B : InternalCategory C} (f : E ⟶ B) :
    IsIso f ↔ IsIso f.obj ∧ IsIso f.map := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  rw [← isoOfComponents_hom f]
  infer_instance

/-- Object component of the categorical inverse of an isomorphism in `InternalCategory C`. -/
@[simp]
lemma inv_obj {E B : InternalCategory C} (f : E ⟶ B) [IsIso f] :
    (inv f).obj = inv f.obj := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← comp_obj, IsIso.hom_inv_id, id_obj]

/-- Morphism component of the categorical inverse of an isomorphism in `InternalCategory C`. -/
@[simp]
lemma inv_map {E B : InternalCategory C} (f : E ⟶ B) [IsIso f] :
    (inv f).map = inv f.map := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← comp_map, IsIso.hom_inv_id, id_map]

/-- Composable-pair morphism of the categorical inverse of an isomorphism in
`InternalCategory C`. -/
@[simp]
lemma inv_map₂ {E B : InternalCategory C} (f : E ⟶ B) [IsIso f] :
    InternalFunctor.map₂ (inv f) = inv (InternalFunctor.map₂ f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← InternalFunctor.map₂_comp, IsIso.hom_inv_id, InternalFunctor.map₂_id]

end InternalCategory

end CategoryAndSimplicial

/-! ### 5. Forgetful Functors, the Discrete Embedding, and the Discrete--Object Adjunction -/

section ForgetfulAndDiscrete

universe v u

namespace InternalCategory

open _root_.CategoryTheory.InternalCategory

/-- Object forgetful functor `(-)_0 : InternalCategory C ⥤ C` sending `E` to `E.obj` and `f` to
`f.obj`. -/
@[expose, simps]
def objFunctor (C : Type u) [Category.{v} C] : InternalCategory C ⥤ C where
  obj E := E.obj
  map f := f.obj

/-- Explicit unfolding of `InternalCategory.objFunctor`. -/
lemma objFunctor_def (C : Type u) [Category.{v} C] :
    objFunctor C = { obj := fun E ↦ E.obj, map := fun f ↦ f.obj } := rfl

/-- Morphism forgetful functor `(-)_1 : InternalCategory C ⥤ C` sending `E` to `E.mor` and `f` to
`f.map`. -/
@[expose, simps]
def morFunctor (C : Type u) [Category.{v} C] : InternalCategory C ⥤ C where
  obj E := E.mor
  map f := f.map

/-- Explicit unfolding of `InternalCategory.morFunctor`. -/
lemma morFunctor_def (C : Type u) [Category.{v} C] :
    morFunctor C = { obj := fun E ↦ E.mor, map := fun f ↦ f.map } := rfl

/-- Composable-pair forgetful functor `(-)_2 : InternalCategory C ⥤ C` sending `E` to `E.compDom`
and `f` to `f.map₂`. -/
@[expose, simps]
noncomputable def compDomFunctor (C : Type u) [Category.{v} C] : InternalCategory C ⥤ C where
  obj E := E.compDom
  map f := InternalFunctor.map₂ f

/-- Explicit unfolding of `InternalCategory.compDomFunctor`. -/
lemma compDomFunctor_def (C : Type u) [Category.{v} C] :
    compDomFunctor C =
      { obj := fun E ↦ E.compDom
        map := fun f ↦ InternalFunctor.map₂ f
        map_id := (compDomFunctor C).map_id
        map_comp := (compDomFunctor C).map_comp } := rfl

/-- The discrete internal-category functor `C ⥤ InternalCategory C` sending an object `X` to
`InternalCategory.discrete X` and a morphism `f : X ⟶ Y` to `(f, f)`. -/
@[expose, simps]
def discreteFunctor (C : Type u) [Category.{v} C] : C ⥤ InternalCategory C where
  obj X := discrete X
  map {X Y} f :=
    { obj := f
      map := f
      map_src := by
        change f ≫ 𝟙 Y = 𝟙 X ≫ f
        rw [Category.comp_id, Category.id_comp]
      map_tgt := by
        change f ≫ 𝟙 Y = 𝟙 X ≫ f
        rw [Category.comp_id, Category.id_comp]
      idMor_map := by
        change 𝟙 X ≫ f = f ≫ 𝟙 Y
        rw [Category.id_comp, Category.comp_id]
      compMor_map := by
        have hlift :
            (discrete Y).isPullback.lift
              ((discrete X).fst ≫ (f : (discrete X).mor ⟶ (discrete Y).mor))
              ((discrete X).snd ≫ (f : (discrete X).mor ⟶ (discrete Y).mor))
              (by
                change (𝟙 X ≫ f) ≫ 𝟙 Y = (𝟙 X ≫ f) ≫ 𝟙 Y
                rfl) ≫ (discrete Y).fst =
            (discrete X).fst ≫ (f : (discrete X).mor ⟶ (discrete Y).mor) :=
          (discrete Y).isPullback.lift_fst _ _ _
        exact hlift.symm }
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Explicit unfolding of `InternalCategory.discreteFunctor`. -/
lemma discreteFunctor_def (C : Type u) [Category.{v} C] :
    discreteFunctor C =
      { obj := fun X ↦ discrete X
        map := fun f ↦ (discreteFunctor C).map f
        map_id := (discreteFunctor C).map_id
        map_comp := (discreteFunctor C).map_comp } := rfl

/-- `InternalCategory.discreteFunctor C` is fully faithful, with preimage sending `φ` to `φ.obj`. -/
@[expose]
def discreteFunctorFullyFaithful (C : Type u) [Category.{v} C] :
    (discreteFunctor C).FullyFaithful where
  preimage {X Y} φ := (φ.obj : X ⟶ Y)
  map_preimage {X Y} φ := by
    ext
    · rfl
    · let m : X ⟶ Y := φ.map
      let o : X ⟶ Y := φ.obj
      have hsrc : m ≫ 𝟙 Y = 𝟙 X ≫ o := φ.map_src
      rw [Category.comp_id, Category.id_comp] at hsrc
      exact hsrc.symm
  preimage_map _ := rfl

/-- Fullness of `InternalCategory.discreteFunctor C`. -/
instance instFullDiscreteFunctor (C : Type u) [Category.{v} C] :
    (discreteFunctor C).Full :=
  (discreteFunctorFullyFaithful C).full

/-- Faithfulness of `InternalCategory.discreteFunctor C`. -/
instance instFaithfulDiscreteFunctor (C : Type u) [Category.{v} C] :
    (discreteFunctor C).Faithful :=
  (discreteFunctorFullyFaithful C).faithful

/-- The adjunction `discreteFunctor C ⊣ objFunctor C` between discrete internal categories and the
underlying object functor, with unit `𝟙 X` and counit `(𝟙 E.obj, E.idMor)`. -/
@[expose]
def discreteObjAdj (C : Type u) [Category.{v} C] :
    discreteFunctor C ⊣ objFunctor C where
  unit :=
    { app := fun X ↦ (𝟙 X : X ⟶ X)
      naturality := fun {X Y} f ↦ by
        change f ≫ 𝟙 Y = 𝟙 X ≫ f
        rw [Category.comp_id, Category.id_comp] }
  counit :=
    { app := fun E ↦
        { obj := (𝟙 E.obj : E.obj ⟶ E.obj)
          map := (E.idMor : E.obj ⟶ E.mor)
          map_src := by
            change E.idMor ≫ E.src = 𝟙 E.obj ≫ 𝟙 E.obj
            rw [E.id_src, Category.id_comp]
          map_tgt := by
            change E.idMor ≫ E.tgt = 𝟙 E.obj ≫ 𝟙 E.obj
            rw [E.id_tgt, Category.id_comp]
          idMor_map := rfl
          compMor_map := by
            let u : E.obj ⟶ E.mor := 𝟙 E.obj ≫ E.idMor
            have hu_comm : u ≫ E.tgt = u ≫ E.src := by
              simp only [u, Category.id_comp, E.id_tgt, E.id_src]
            have hlift : E.isPullback.lift u u hu_comm = E.idMor ≫ degenZero E :=
              E.isPullback.hom_ext
                (by simp only [u, IsPullback.lift_fst, Category.id_comp,
                  Category.assoc, degenZero_fst, Category.comp_id])
                (by simp only [u, IsPullback.lift_snd, Category.id_comp,
                  Category.assoc, degenZero_snd, E.id_tgt_assoc])
            have hcomp : E.isPullback.lift u u hu_comm ≫ E.compMor = u := by
              rw [hlift, Category.assoc, degenZero_compMor, Category.comp_id]
              exact (Category.id_comp E.idMor).symm
            exact hcomp.symm }
      naturality := fun {E B} f ↦ by
        ext
        · change f.obj ≫ 𝟙 B.obj = 𝟙 E.obj ≫ f.obj
          rw [Category.comp_id, Category.id_comp]
        · change f.obj ≫ B.idMor = E.idMor ≫ f.map
          exact f.idMor_map.symm }
  left_triangle_components X := by
    ext
    · exact Category.comp_id (𝟙 X)
    · exact Category.comp_id (𝟙 X)
  right_triangle_components E := Category.comp_id (𝟙 E.obj)

/-- Unit component of `InternalCategory.discreteObjAdj`. -/
@[simp]
lemma discreteObjAdj_unit_app {C : Type u} [Category.{v} C] (X : C) :
    (discreteObjAdj C).unit.app X = (𝟙 X : X ⟶ X) := rfl

/-- Counit object component of `InternalCategory.discreteObjAdj`. -/
@[simp]
lemma discreteObjAdj_counit_app_obj {C : Type u} [Category.{v} C] (E : InternalCategory C) :
    ((discreteObjAdj C).counit.app E).obj = (𝟙 E.obj : E.obj ⟶ E.obj) := rfl

/-- Counit morphism component of `InternalCategory.discreteObjAdj`. -/
@[simp]
lemma discreteObjAdj_counit_app_map {C : Type u} [Category.{v} C] (E : InternalCategory C) :
    ((discreteObjAdj C).counit.app E).map = (E.idMor : E.obj ⟶ E.mor) := rfl

end InternalCategory

end ForgetfulAndDiscrete

/-! ### 6. Base Change Along Pullback-Preserving Functors -/

section BaseChange

universe v v' u u'

namespace Functor

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {D : Type u'} [Category.{v'} D] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F]

/-- Pushforward of an internal category `E : InternalCategory C` along a pullback-preserving
functor `F : C ⥤ D` out of a category `C` with pullbacks. -/
@[expose, simps, implicit_reducible]
noncomputable def mapInternalCategoryObj (E : InternalCategory C) : InternalCategory D where
  obj := F.obj E.obj
  mor := F.obj E.mor
  compDom := F.obj E.compDom
  src := F.map E.src
  tgt := F.map E.tgt
  idMor := F.map E.idMor
  fst := F.map E.fst
  snd := F.map E.snd
  isPullback := E.isPullback.map F
  compMor := F.map E.compMor
  id_src := by rw [← F.map_comp, E.id_src, F.map_id]
  id_tgt := by rw [← F.map_comp, E.id_tgt, F.map_id]
  comp_src := by rw [← F.map_comp, E.comp_src, F.map_comp]
  comp_tgt := by rw [← F.map_comp, E.comp_tgt, F.map_comp]
  id_comp_mor := by
    have hlift :
        (E.isPullback.map F).lift (F.map E.src ≫ F.map E.idMor) (𝟙 (F.obj E.mor))
          (by rw [Category.assoc, ← F.map_comp, E.id_tgt, F.map_id,
            Category.comp_id, Category.id_comp]) =
        F.map (InternalCategory.degenOne E) :=
      (E.isPullback.map F).hom_ext
        (by rw [(E.isPullback.map F).lift_fst, ← F.map_comp, ← InternalCategory.degenOne_fst E,
          F.map_comp])
        (by rw [(E.isPullback.map F).lift_snd, ← F.map_id (E.mor),
          ← InternalCategory.degenOne_snd E, F.map_comp])
    rw [hlift, ← F.map_comp, InternalCategory.degenOne_compMor E, F.map_id]
  comp_id_mor := by
    have hlift :
        (E.isPullback.map F).lift (𝟙 (F.obj E.mor)) (F.map E.tgt ≫ F.map E.idMor)
          (by rw [Category.id_comp, Category.assoc, ← F.map_comp, E.id_src,
            F.map_id, Category.comp_id]) =
        F.map (InternalCategory.degenZero E) :=
      (E.isPullback.map F).hom_ext
        (by rw [(E.isPullback.map F).lift_fst, ← F.map_id (E.mor),
          ← InternalCategory.degenZero_fst E, F.map_comp])
        (by rw [(E.isPullback.map F).lift_snd, ← F.map_comp, ← InternalCategory.degenZero_snd E,
          F.map_comp])
    rw [hlift, ← F.map_comp, InternalCategory.degenZero_compMor E, F.map_id]
  assoc_mor := fun {W} a b c hab hbc ↦ by
    let p₁₂ : pullback (E.snd ≫ E.tgt) E.src ⟶ E.compDom := pullback.fst (E.snd ≫ E.tgt) E.src
    let p₃ : pullback (E.snd ≫ E.tgt) E.src ⟶ E.mor := pullback.snd (E.snd ≫ E.tgt) E.src
    let pb₃ : IsPullback p₁₂ p₃ (E.snd ≫ E.tgt) E.src :=
      IsPullback.of_hasPullback (E.snd ≫ E.tgt) E.src
    let a₀ : pullback (E.snd ≫ E.tgt) E.src ⟶ E.mor := p₁₂ ≫ E.fst
    let b₀ : pullback (E.snd ≫ E.tgt) E.src ⟶ E.mor := p₁₂ ≫ E.snd
    let c₀ : pullback (E.snd ≫ E.tgt) E.src ⟶ E.mor := p₃
    have hab₀ : a₀ ≫ E.tgt = b₀ ≫ E.src := by
      simp only [a₀, b₀, Category.assoc, E.isPullback.w]
    have hbc₀ : b₀ ≫ E.tgt = c₀ ≫ E.src := by
      simpa only [b₀, c₀, Category.assoc] using pb₃.w
    have hassoc₀ := E.assoc_mor a₀ b₀ c₀ hab₀ hbc₀
    let pb₂F := E.isPullback.map F
    let pb₃F := pb₃.map F
    let u₁₂ : W ⟶ F.obj E.compDom := pb₂F.lift a b hab
    have hu₁₂ : u₁₂ ≫ F.map (E.snd ≫ E.tgt) = c ≫ F.map E.src := by
      rw [F.map_comp, ← Category.assoc, pb₂F.lift_snd, hbc]
    let u₁₂₃ : W ⟶ F.obj (pullback (E.snd ≫ E.tgt) E.src) := pb₃F.lift u₁₂ c hu₁₂
    have h_ab : u₁₂₃ ≫ F.map (E.isPullback.lift a₀ b₀ hab₀) = pb₂F.lift a b hab := by
      refine pb₂F.hom_ext ?_ ?_
      · calc (u₁₂₃ ≫ F.map (E.isPullback.lift a₀ b₀ hab₀)) ≫ F.map E.fst
            = u₁₂₃ ≫ F.map (p₁₂ ≫ E.fst) := by
                rw [Category.assoc, ← F.map_comp, E.isPullback.lift_fst]
          _ = (u₁₂₃ ≫ F.map p₁₂) ≫ F.map E.fst := by rw [F.map_comp, Category.assoc]
          _ = u₁₂ ≫ F.map E.fst := by rw [pb₃F.lift_fst]
          _ = a := pb₂F.lift_fst a b hab
          _ = pb₂F.lift a b hab ≫ F.map E.fst := (pb₂F.lift_fst a b hab).symm
      · calc (u₁₂₃ ≫ F.map (E.isPullback.lift a₀ b₀ hab₀)) ≫ F.map E.snd
            = u₁₂₃ ≫ F.map (p₁₂ ≫ E.snd) := by
                rw [Category.assoc, ← F.map_comp, E.isPullback.lift_snd]
          _ = (u₁₂₃ ≫ F.map p₁₂) ≫ F.map E.snd := by rw [F.map_comp, Category.assoc]
          _ = u₁₂ ≫ F.map E.snd := by rw [pb₃F.lift_fst]
          _ = b := pb₂F.lift_snd a b hab
          _ = pb₂F.lift a b hab ≫ F.map E.snd := (pb₂F.lift_snd a b hab).symm
    have h_bc : u₁₂₃ ≫ F.map (E.isPullback.lift b₀ c₀ hbc₀) = pb₂F.lift b c hbc := by
      refine pb₂F.hom_ext ?_ ?_
      · calc (u₁₂₃ ≫ F.map (E.isPullback.lift b₀ c₀ hbc₀)) ≫ F.map E.fst
            = u₁₂₃ ≫ F.map (p₁₂ ≫ E.snd) := by
                rw [Category.assoc, ← F.map_comp, E.isPullback.lift_fst]
          _ = (u₁₂₃ ≫ F.map p₁₂) ≫ F.map E.snd := by rw [F.map_comp, Category.assoc]
          _ = u₁₂ ≫ F.map E.snd := by rw [pb₃F.lift_fst]
          _ = b := pb₂F.lift_snd a b hab
          _ = pb₂F.lift b c hbc ≫ F.map E.fst := (pb₂F.lift_fst b c hbc).symm
      · calc (u₁₂₃ ≫ F.map (E.isPullback.lift b₀ c₀ hbc₀)) ≫ F.map E.snd
            = u₁₂₃ ≫ F.map p₃ := by
                rw [Category.assoc, ← F.map_comp, E.isPullback.lift_snd]
          _ = c := pb₃F.lift_snd u₁₂ c hu₁₂
          _ = pb₂F.lift b c hbc ≫ F.map E.snd := (pb₂F.lift_snd b c hbc).symm
    have h_lhs :
        u₁₂₃ ≫ F.map (E.isPullback.lift (E.isPullback.lift a₀ b₀ hab₀ ≫ E.compMor) c₀
          (by rw [Category.assoc, E.comp_tgt, ← Category.assoc, E.isPullback.lift_snd, hbc₀])) =
        pb₂F.lift (pb₂F.lift a b hab ≫ F.map E.compMor) c
          (by rw [Category.assoc, ← F.map_comp, E.comp_tgt, F.map_comp, ← Category.assoc,
            pb₂F.lift_snd, hbc]) := by
      refine pb₂F.hom_ext ?_ ?_
      · rw [pb₂F.lift_fst, Category.assoc, ← F.map_comp, E.isPullback.lift_fst, F.map_comp,
          ← Category.assoc, h_ab]
      · rw [pb₂F.lift_snd, Category.assoc, ← F.map_comp, E.isPullback.lift_snd,
          pb₃F.lift_snd u₁₂ c hu₁₂]
    have h_rhs :
        u₁₂₃ ≫ F.map (E.isPullback.lift a₀ (E.isPullback.lift b₀ c₀ hbc₀ ≫ E.compMor)
          (by change a₀ ≫ E.tgt = (E.compGeneralized b₀ c₀ hbc₀) ≫ E.src
              rw [E.compGeneralized_src, hab₀])) =
        pb₂F.lift a (pb₂F.lift b c hbc ≫ F.map E.compMor)
          (by rw [Category.assoc, ← F.map_comp, E.comp_src, F.map_comp, ← Category.assoc,
            pb₂F.lift_fst, hab]) := by
      refine pb₂F.hom_ext ?_ ?_
      · rw [pb₂F.lift_fst, Category.assoc, ← F.map_comp, E.isPullback.lift_fst,
          F.map_comp, ← Category.assoc, pb₃F.lift_fst u₁₂ c hu₁₂, pb₂F.lift_fst a b hab]
      · rw [pb₂F.lift_snd, Category.assoc, ← F.map_comp, E.isPullback.lift_snd, F.map_comp,
          ← Category.assoc, h_bc]
    calc pb₂F.lift (pb₂F.lift a b hab ≫ F.map E.compMor) c _ ≫ F.map E.compMor
        = u₁₂₃ ≫ F.map (E.isPullback.lift (E.isPullback.lift a₀ b₀ hab₀ ≫ E.compMor) c₀ _ ≫
            E.compMor) := by rw [F.map_comp _ E.compMor, ← Category.assoc, h_lhs]
      _ = u₁₂₃ ≫ F.map (E.isPullback.lift a₀ (E.isPullback.lift b₀ c₀ hbc₀ ≫ E.compMor) _ ≫
            E.compMor) := by rw [hassoc₀]
      _ = pb₂F.lift a (pb₂F.lift b c hbc ≫ F.map E.compMor) _ ≫ F.map E.compMor := by
            rw [F.map_comp _ E.compMor, ← Category.assoc, h_rhs]

/-- Explicit unfolding of `Functor.mapInternalCategoryObj`. -/
lemma mapInternalCategoryObj_def (E : InternalCategory C) :
    mapInternalCategoryObj F E =
      { obj := F.obj E.obj
        mor := F.obj E.mor
        compDom := F.obj E.compDom
        src := F.map E.src
        tgt := F.map E.tgt
        idMor := F.map E.idMor
        fst := F.map E.fst
        snd := F.map E.snd
        isPullback := E.isPullback.map F
        compMor := F.map E.compMor
        id_src := (mapInternalCategoryObj F E).id_src
        id_tgt := (mapInternalCategoryObj F E).id_tgt
        comp_src := (mapInternalCategoryObj F E).comp_src
        comp_tgt := (mapInternalCategoryObj F E).comp_tgt
        id_comp_mor := (mapInternalCategoryObj F E).id_comp_mor
        comp_id_mor := (mapInternalCategoryObj F E).comp_id_mor
        assoc_mor := (mapInternalCategoryObj F E).assoc_mor } := rfl

/-- Pushforward of an internal functor `f : E ⟶ B` along a pullback-preserving functor
`F : C ⥤ D`. -/
@[expose, simps]
noncomputable def mapInternalFunctor {E B : InternalCategory C} (f : E ⟶ B) :
    mapInternalCategoryObj F E ⟶ mapInternalCategoryObj F B where
  obj := F.map f.obj
  map := F.map f.map
  map_src := by dsimp; rw [← F.map_comp, f.map_src, F.map_comp]
  map_tgt := by dsimp; rw [← F.map_comp, f.map_tgt, F.map_comp]
  idMor_map := by dsimp; rw [← F.map_comp, f.idMor_map, F.map_comp]
  compMor_map := by
    dsimp
    have hlift :
        (B.isPullback.map F).lift (F.map E.fst ≫ F.map f.map) (F.map E.snd ≫ F.map f.map)
          (by rw [Category.assoc, ← F.map_comp, f.map_tgt, F.map_comp, ← Category.assoc,
            ← F.map_comp, E.isPullback.w, F.map_comp, Category.assoc, ← F.map_comp,
            ← f.map_src, F.map_comp, ← Category.assoc]) =
        F.map (InternalFunctor.map₂ f) :=
      (B.isPullback.map F).hom_ext
        (by rw [(B.isPullback.map F).lift_fst, ← F.map_comp, ← InternalFunctor.map₂_fst f,
          F.map_comp])
        (by rw [(B.isPullback.map F).lift_snd, ← F.map_comp, ← InternalFunctor.map₂_snd f,
          F.map_comp])
    rw [hlift, ← F.map_comp, ← InternalFunctor.map₂_compMor f, F.map_comp]

/-- Explicit unfolding of `Functor.mapInternalFunctor`. -/
lemma mapInternalFunctor_def {E B : InternalCategory C} (f : E ⟶ B) :
    mapInternalFunctor F f =
      { obj := F.map f.obj
        map := F.map f.map
        map_src := (mapInternalFunctor F f).map_src
        map_tgt := (mapInternalFunctor F f).map_tgt
        idMor_map := (mapInternalFunctor F f).idMor_map
        compMor_map := (mapInternalFunctor F f).compMor_map } := rfl

/-- Induced composable-pair morphism of `Functor.mapInternalFunctor`. -/
@[simp]
lemma mapInternalFunctor_map₂ {E B : InternalCategory C} (f : E ⟶ B) :
    InternalFunctor.map₂ (mapInternalFunctor F f) = F.map (InternalFunctor.map₂ f) :=
  (B.isPullback.map F).hom_ext
    (by
      rw [← mapInternalCategoryObj_fst F B, InternalFunctor.map₂_fst (mapInternalFunctor F f),
        mapInternalCategoryObj_fst, mapInternalFunctor_map, ← F.map_comp,
        ← InternalFunctor.map₂_fst f, F.map_comp, mapInternalCategoryObj_fst])
    (by
      rw [← mapInternalCategoryObj_snd F B, InternalFunctor.map₂_snd (mapInternalFunctor F f),
        mapInternalCategoryObj_snd, mapInternalFunctor_map, ← F.map_comp,
        ← InternalFunctor.map₂_snd f, F.map_comp, mapInternalCategoryObj_snd])

/-- Pushforward functor `InternalCategory C ⥤ InternalCategory D` induced by a pullback-preserving
functor `F : C ⥤ D` out of a category `C` with pullbacks. -/
@[expose, simps]
noncomputable def mapInternalCategory : InternalCategory C ⥤ InternalCategory D where
  obj := mapInternalCategoryObj F
  map := mapInternalFunctor F
  map_id E := by
    ext
    · simp only [mapInternalFunctor_obj, InternalCategory.id_obj, F.map_id,
        mapInternalCategoryObj_obj]
    · simp only [mapInternalFunctor_map, InternalCategory.id_map, F.map_id,
        mapInternalCategoryObj_mor]
  map_comp f g := by
    ext
    · simp only [mapInternalFunctor_obj, InternalCategory.comp_obj, F.map_comp]
    · simp only [mapInternalFunctor_map, InternalCategory.comp_map, F.map_comp]

/-- Explicit unfolding of `Functor.mapInternalCategory`. -/
lemma mapInternalCategory_def :
    mapInternalCategory F =
      { obj := mapInternalCategoryObj F
        map := mapInternalFunctor F
        map_id := (mapInternalCategory F).map_id
        map_comp := (mapInternalCategory F).map_comp } := rfl

/-- If `F : C ⥤ D` is faithful and preserves pullbacks, then `F.mapInternalCategory` is faithful. -/
instance instFaithfulMapInternalCategory [F.Faithful] : (mapInternalCategory F).Faithful where
  map_injective {E B f g} h := by
    have h' : mapInternalFunctor F f = mapInternalFunctor F g := h
    have hobj : F.map f.obj = F.map g.obj := congrArg InternalFunctor.obj h'
    have hmap : F.map f.map = F.map g.map := congrArg InternalFunctor.map h'
    ext
    · exact F.map_injective hobj
    · exact F.map_injective hmap

end Functor

end BaseChange

/-! ### 7. Non-Vacuity and Non-Discrete Separation Witness -/

section SeparationWitness

/-- Any internal category `E` in `C` isomorphic in `InternalCategory C` to a discrete internal
category `InternalCategory.discrete X` satisfies `E.src = E.tgt`. -/
theorem InternalCategory.src_eq_tgt_of_iso_discrete {C : Type*} [Category* C]
    {E : InternalCategory C} {X : C} (e : E ≅ _root_.CategoryTheory.InternalCategory.discrete X) :
    E.src = E.tgt := by
  let m : E.mor ⟶ X := e.hom.map
  let o : E.obj ⟶ X := e.hom.obj
  have hsrc : m ≫ 𝟙 X = E.src ≫ o := e.hom.map_src
  have htgt : m ≫ 𝟙 X = E.tgt ≫ o := e.hom.map_tgt
  have heq : E.src ≫ e.hom.obj = E.tgt ≫ e.hom.obj := hsrc.symm.trans htgt
  rwa [cancel_mono e.hom.obj] at heq

/-- There exists an internal category in `Type` with nontrivial object and morphism types that is
not isomorphic in `InternalCategory Type` to `InternalCategory.discrete X` for any type `X`. -/
theorem exists_nontrivial_nonDiscrete_internalCategory_type :
    ∃ E : InternalCategory Type, Nontrivial E.obj ∧ Nontrivial E.mor ∧
      ¬ ∃ X : Type, Nonempty (E ≅ _root_.CategoryTheory.InternalCategory.discrete X) := by
  refine ⟨_root_.CategoryTheory.InternalCategory.ofSmallCategory ℤ,
    ⟨(0 : ℤ), (1 : ℤ), Int.zero_ne_one⟩,
    ⟨Arrow.mk (𝟙 (0 : ℤ)), Arrow.mk (𝟙 (1 : ℤ)), fun h ↦ by cases h⟩, ?_⟩
  rintro ⟨X, ⟨e⟩⟩
  have hst := InternalCategory.src_eq_tgt_of_iso_discrete e
  let φ : Arrow ℤ := Arrow.mk (homOfLE (by omega : (0 : ℤ) ≤ 1))
  have h01 : (0 : ℤ) = 1 := ConcreteCategory.congr_hom hst φ
  omega

end SeparationWitness

end PaperLib.CategoryTheory
