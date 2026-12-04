module

public import PaperLib.CategoryTheory.FiberedCategory.InternalCategory.Basic
import Mathlib.Order.Fin.Basic

/-!
# Internal Retrofunctors, Core Equivalence, Base Change, and Small-Category Realization

This module develops internal retrofunctors (also called internal cofunctors) between internal
categories in an ambient category `C` with pullbacks, organizes internal categories and internal
retrofunctors into `InternalRetroCat C`, proves that the isomorphism core of `InternalRetroCat C`
is canonically equivalent to the isomorphism core of `InternalCategory C`, establishes pushforward
along pullback-preserving functors and the full and faithful discrete embedding, and bridges
small-category retrofunctors with internal retrofunctors in `Type u` under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.InternalRetrofunctor`,
  `PaperLib.CategoryTheory.InternalRetrofunctor.liftGeneralized`,
  `PaperLib.CategoryTheory.InternalRetrofunctor.mkOfIsPullback`: internal retrofunctors,
  generalized-element backward lifting, and custom-pullback constructor.
- `PaperLib.CategoryTheory.InternalRetrofunctor.id`,
  `PaperLib.CategoryTheory.InternalRetrofunctor.comp`,
  `PaperLib.CategoryTheory.InternalRetroCat`,
  `PaperLib.CategoryTheory.InternalRetroCat.instCategory`: identity, composition, and the category
  of internal categories with internal retrofunctors as morphisms.
- `PaperLib.CategoryTheory.InternalRetrofunctor.toInternalFunctorOfIsIso`,
  `PaperLib.CategoryTheory.InternalRetroCat.isoOfInternalCategoryIso`,
  `PaperLib.CategoryTheory.InternalRetroCat.internalCategoryIsoOfIso`,
  `PaperLib.CategoryTheory.InternalRetroCat.isoEquivInternalCategoryIso`: bidirectional
  translation between retrofunctorial and functorial isomorphisms.
- `PaperLib.CategoryTheory.Functor.mapInternalCategoryObjOfPreservesLimit`,
  `PaperLib.CategoryTheory.InternalRetrofunctor.mapOfPreservesLimit`,
  `PaperLib.CategoryTheory.InternalRetrofunctor.map`,
  `PaperLib.CategoryTheory.Functor.mapInternalRetroCat`,
  `PaperLib.CategoryTheory.InternalRetroCat.objFunctor`,
  `PaperLib.CategoryTheory.InternalRetroCat.discreteFunctor`,
  `PaperLib.CategoryTheory.InternalRetroCat.discreteFunctorFullyFaithful`: base change along
  pullback-preserving functors, object forgetful functor, and discrete embedding.
- `PaperLib.CategoryTheory.Retrofunctor`,
  `PaperLib.CategoryTheory.Retrofunctor.toInternalRetrofunctor`,
  `PaperLib.CategoryTheory.InternalRetrofunctor.toRetrofunctor`,
  `PaperLib.CategoryTheory.Retrofunctor.equivInternalRetrofunctor`: small-category retrofunctors
  and their equivalence with internal retrofunctors in `Type u`.

## Main results

- `PaperLib.CategoryTheory.InternalRetrofunctor.ext`,
  `PaperLib.CategoryTheory.InternalRetrofunctor.comp_lift_iff_pullback_diagram`: extensionality and
  pullback-diagram characterization of retrofunctorial composition.
- `PaperLib.CategoryTheory.InternalRetroCat.nonempty_iso_iff`,
  `PaperLib.CategoryTheory.InternalRetroCat.isIso_iff`: isomorphism core equivalence and
  componentwise characterization of isomorphisms in `InternalRetroCat C`.
- `PaperLib.CategoryTheory.InternalRetroCat.instFullDiscreteFunctor`,
  `PaperLib.CategoryTheory.InternalRetroCat.instFaithfulDiscreteFunctor`: fullness and faithfulness
  of the discrete internal-category embedding.
- `PaperLib.CategoryTheory.exists_internalRetrofunctor_not_underlying_internalFunctor`,
  `PaperLib.CategoryTheory.exists_internalFunctor_not_underlying_internalRetrofunctor`: separation
  witnesses showing internal retrofunctors and internal functors are non-dual.

## References

- B. Clarke, "Internal lenses as functors and cofunctors", *Electronic Proceedings in Theoretical
  Computer Science* **323** (2020), 183–195, `doi:10.4204/eptcs.323.13`.
- D. Ahman and T. Uustalu, "Directed Containers as Categories", *Electronic Proceedings in
  Theoretical Computer Science* **207** (2016), 89–98, `doi:10.4204/eptcs.207.5`.
- P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford Logic Guides,
  vol. 43, Oxford University Press, 2002, `doi:10.1093/oso/9780198515982.001.0001`.
- F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications, vol. 50, Cambridge University Press, 1994,
  `doi:10.1017/cbo9780511525858`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.ConcreteCategory
  _root_.CategoryTheory.Limits

/-! ### 1. Internal Retrofunctors and Generalized Lifting Calculus -/

section InternalRetrofunctor

universe v u

/-- An *internal retrofunctor* (or *internal cofunctor*) from an internal category `E` to an
internal category `D` in a category `C` with pullbacks consists of a forward object arrow
`obj : E.obj ⟶ D.obj` and a backward morphism lift `lift : pullback obj D.src ⟶ E.mor` preserving
sources, targets over `obj`, identities, and diagrammatic internal composition. -/
structure InternalRetrofunctor {C : Type u} [Category.{v} C] [HasPullbacks C]
    (E D : InternalCategory C) where
  /-- Forward morphism on objects $F_0 : E_0 \to D_0$. -/
  obj : E.obj ⟶ D.obj
  /-- Backward morphism lift $\varphi : E_0 \times_{F_0, D_0, s_D} D_1 \to E_1$. -/
  lift : pullback obj D.src ⟶ E.mor
  /-- The source of a lifted morphism equals the given source object in $E_0$. -/
  lift_src : lift ≫ E.src = pullback.fst obj D.src
  /-- Applying `obj` to the target of a lifted morphism recovers the target in $D_0$. -/
  lift_tgt : lift ≫ E.tgt ≫ obj = pullback.snd obj D.src ≫ D.tgt
  /-- Lifting the identity morphism on `obj x` at `x` yields the identity morphism on `x`. -/
  id_lift : pullback.lift (𝟙 E.obj) (obj ≫ D.idMor) (by simp) ≫ lift = E.idMor
  /-- Generalized-element composition law for backward morphism lifting. -/
  comp_lift :
    ∀ ⦃W : C⦄ (c : W ⟶ E.obj) (f g : W ⟶ D.mor)
      (hc : c ≫ obj = f ≫ D.src) (hfg : f ≫ D.tgt = g ≫ D.src),
      pullback.lift c (D.compGeneralized f g hfg) (by simp [hc]) ≫ lift =
        E.compGeneralized (pullback.lift c f hc ≫ lift)
          (pullback.lift ((pullback.lift c f hc ≫ lift) ≫ E.tgt) g
            (by rw [Category.assoc, Category.assoc, lift_tgt, pullback.lift_snd_assoc, hfg]) ≫
            lift)
          (by refine ((Category.assoc _ lift E.src).trans ?_).symm
              rw [lift_src, pullback.lift_fst])

attribute [reassoc (attr := simp)]
  InternalRetrofunctor.lift_src InternalRetrofunctor.lift_tgt InternalRetrofunctor.id_lift

namespace InternalRetrofunctor

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {E B D : InternalCategory C}

/-- Generalized-element backward lift along `F : InternalRetrofunctor E D`. -/
@[expose]
noncomputable def liftGeneralized (F : InternalRetrofunctor E D) {W : C}
    (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ F.obj = f ≫ D.src) : W ⟶ E.mor :=
  pullback.lift c f hc ≫ F.lift

lemma liftGeneralized_def (F : InternalRetrofunctor E D) {W : C}
    (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ F.obj = f ≫ D.src) :
    F.liftGeneralized c f hc = pullback.lift c f hc ≫ F.lift := rfl

lemma liftGeneralized_congr (F : InternalRetrofunctor E D) {W : C}
    {c₁ c₂ : W ⟶ E.obj} {f₁ f₂ : W ⟶ D.mor}
    {h₁ : c₁ ≫ F.obj = f₁ ≫ D.src} {h₂ : c₂ ≫ F.obj = f₂ ≫ D.src}
    (hc : c₁ = c₂) (hf : f₁ = f₂) :
    F.liftGeneralized c₁ f₁ h₁ = F.liftGeneralized c₂ f₂ h₂ := by subst hc hf; rfl

@[reassoc (attr := simp), grind =]
lemma liftGeneralized_src (F : InternalRetrofunctor E D) {W : C}
    (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ F.obj = f ≫ D.src) :
    F.liftGeneralized c f hc ≫ E.src = c := by
  rw [liftGeneralized_def, Category.assoc, F.lift_src, pullback.lift_fst]

@[reassoc (attr := simp), grind =]
lemma liftGeneralized_tgt_obj (F : InternalRetrofunctor E D) {W : C}
    (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ F.obj = f ≫ D.src) :
    F.liftGeneralized c f hc ≫ E.tgt ≫ F.obj = f ≫ D.tgt := by
  rw [liftGeneralized_def, Category.assoc, F.lift_tgt, pullback.lift_snd_assoc]

@[simp, grind =]
lemma precomp_liftGeneralized (F : InternalRetrofunctor E D) {W' W : C} (h : W' ⟶ W)
    (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ F.obj = f ≫ D.src) :
    h ≫ F.liftGeneralized c f hc =
      F.liftGeneralized (h ≫ c) (h ≫ f) (by rw [Category.assoc, hc, Category.assoc]) := by
  rw [liftGeneralized_def, liftGeneralized_def, ← Category.assoc]
  congr 1; apply pullback.hom_ext <;> simp

@[simp, grind =]
lemma liftGeneralized_idMor (F : InternalRetrofunctor E D) {W : C} (c : W ⟶ E.obj)
    (hc : c ≫ F.obj = (c ≫ F.obj ≫ D.idMor) ≫ D.src) :
    F.liftGeneralized c (c ≫ F.obj ≫ D.idMor) hc = c ≫ E.idMor := by
  rw [liftGeneralized_def, show pullback.lift c (c ≫ F.obj ≫ D.idMor) hc =
    c ≫ pullback.lift (f := F.obj) (g := D.src) (𝟙 E.obj) (F.obj ≫ D.idMor) (by simp)
    by apply pullback.hom_ext <;> simp, Category.assoc, F.id_lift]

@[simp]
lemma liftGeneralized_id_idMor (F : InternalRetrofunctor E D)
    (hc : 𝟙 E.obj ≫ F.obj = (F.obj ≫ D.idMor) ≫ D.src) :
    F.liftGeneralized (𝟙 E.obj) (F.obj ≫ D.idMor) hc = E.idMor := by
  rw [liftGeneralized_def, F.id_lift]

@[simp, grind =]
lemma liftGeneralized_compGeneralized (F : InternalRetrofunctor E D) {W : C}
    (c : W ⟶ E.obj) (f g : W ⟶ D.mor) (hfg : f ≫ D.tgt = g ≫ D.src)
    (hc : c ≫ F.obj = D.compGeneralized f g hfg ≫ D.src) :
    F.liftGeneralized c (D.compGeneralized f g hfg) hc =
      E.compGeneralized (F.liftGeneralized c f (by simpa using hc))
        (F.liftGeneralized (F.liftGeneralized c f (by simpa using hc) ≫ E.tgt) g
          (by rw [Category.assoc, liftGeneralized_tgt_obj, hfg]))
        (by rw [liftGeneralized_src]) :=
  F.comp_lift c f g (by simpa using hc) hfg

lemma liftGeneralized_fst_snd (F : InternalRetrofunctor E D) :
    F.liftGeneralized (pullback.fst F.obj D.src) (pullback.snd F.obj D.src)
      pullback.condition = F.lift := by
  rw [liftGeneralized_def, show pullback.lift (pullback.fst F.obj D.src)
    (pullback.snd F.obj D.src) pullback.condition = 𝟙 _ by apply pullback.hom_ext <;> simp,
    Category.id_comp]

/-- Two internal retrofunctors are equal iff they share the same object morphism and agree on all
generalized lifts (tested at `W = pullback F.obj D.src`). -/
@[ext (iff := false)]
lemma ext {F G : InternalRetrofunctor E D} (hobj : F.obj = G.obj)
    (hlift : ∀ ⦃W : C⦄ (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ F.obj = f ≫ D.src),
      F.liftGeneralized c f hc =
        G.liftGeneralized c f ((congrArg (c ≫ ·) hobj.symm).trans hc)) : F = G := by
  have h := hlift (pullback.fst F.obj D.src) (pullback.snd F.obj D.src) pullback.condition
  rcases F with ⟨fObj, fLift, _, _, _, _⟩; rcases G with ⟨gObj, gLift, _, _, _, _⟩
  dsimp at hobj; subst hobj; congr
  have hid : pullback.lift (pullback.fst fObj D.src) (pullback.snd fObj D.src)
      pullback.condition = 𝟙 (pullback fObj D.src) := by apply pullback.hom_ext <;> simp
  simpa only [liftGeneralized_def, hid, Category.id_comp] using h

section MkOfIsPullback

variable (obj : E.obj ⟶ D.obj) {P : C} (fst : P ⟶ E.obj) (snd : P ⟶ D.mor)
  (hP : IsPullback fst snd obj D.src) (liftP : P ⟶ E.mor)
  (hlift_src : liftP ≫ E.src = fst) (hlift_tgt : liftP ≫ E.tgt ≫ obj = snd ≫ D.tgt)
  (hid : hP.lift (𝟙 E.obj) (obj ≫ D.idMor) (by simp) ≫ liftP = E.idMor)
  (hcomp : ∀ ⦃W : C⦄ (c : W ⟶ E.obj) (f g : W ⟶ D.mor)
    (hc : c ≫ obj = f ≫ D.src) (hfg : f ≫ D.tgt = g ≫ D.src),
    hP.lift c (D.compGeneralized f g hfg) (by simp [hc]) ≫ liftP =
      E.compGeneralized (hP.lift c f hc ≫ liftP)
        (hP.lift ((hP.lift c f hc ≫ liftP) ≫ E.tgt) g
          (by rw [Category.assoc, Category.assoc, hlift_tgt, hP.lift_snd_assoc, hfg]) ≫ liftP)
        (by refine ((Category.assoc _ liftP E.src).trans ?_).symm; rw [hlift_src, hP.lift_fst]))

/-- Construct an `InternalRetrofunctor E D` from any custom pullback cone `(P, fst, snd)` of `obj`
and `D.src` equipped with a lifting morphism `liftP : P ⟶ E.mor`. -/
@[expose, implicit_reducible]
noncomputable def mkOfIsPullback : InternalRetrofunctor E D where
  obj := obj
  lift := hP.lift (pullback.fst obj D.src) (pullback.snd obj D.src) pullback.condition ≫ liftP
  lift_src := by rw [Category.assoc, hlift_src, hP.lift_fst]
  lift_tgt := by rw [Category.assoc, hlift_tgt, hP.lift_snd_assoc]
  id_lift := by
    rw [← Category.assoc, show pullback.lift (𝟙 E.obj) (obj ≫ D.idMor) (by simp) ≫
      hP.lift (pullback.fst obj D.src) (pullback.snd obj D.src) pullback.condition =
      hP.lift (𝟙 E.obj) (obj ≫ D.idMor) (by simp) from hP.hom_ext (by simp) (by simp), hid]
  comp_lift := fun {W} c f g hc hfg ↦ by
    have hpb : ∀ (x : W ⟶ E.obj) (y : W ⟶ D.mor) (hxy : x ≫ obj = y ≫ D.src),
        pullback.lift x y hxy ≫
          hP.lift (pullback.fst obj D.src) (pullback.snd obj D.src) pullback.condition =
        hP.lift x y hxy := fun _ _ _ ↦ hP.hom_ext (by simp) (by simp)
    simp only [← Category.assoc, hpb]; exact hcomp c f g hc hfg

@[simp, grind =]
lemma mkOfIsPullback_obj :
    (mkOfIsPullback obj fst snd hP liftP hlift_src hlift_tgt hid hcomp).obj = obj := rfl

@[simp, grind =]
lemma liftGeneralized_mkOfIsPullback {W : C} (c : W ⟶ E.obj) (f : W ⟶ D.mor)
    (hc : c ≫ obj = f ≫ D.src) :
    (mkOfIsPullback obj fst snd hP liftP hlift_src hlift_tgt hid hcomp).liftGeneralized c f hc =
      hP.lift c f hc ≫ liftP := by
  rw [liftGeneralized_def]; dsimp [mkOfIsPullback]; rw [← Category.assoc]
  congr 1; exact hP.hom_ext (by simp) (by simp)

end MkOfIsPullback

/-- Equivalence between the generalized-element composition law for `(obj, lift)` and equality of
the two composite morphisms out of `Λ₂ = pullback (pullback.snd obj D.src) D.fst` (Clarke 2020). -/
theorem comp_lift_iff_pullback_diagram (obj : E.obj ⟶ D.obj) (lift : pullback obj D.src ⟶ E.mor)
    (hlift_src : lift ≫ E.src = pullback.fst obj D.src)
    (hlift_tgt : lift ≫ E.tgt ≫ obj = pullback.snd obj D.src ≫ D.tgt) :
    (∀ ⦃W : C⦄ (c : W ⟶ E.obj) (f g : W ⟶ D.mor)
      (hc : c ≫ obj = f ≫ D.src) (hfg : f ≫ D.tgt = g ≫ D.src),
      pullback.lift c (D.compGeneralized f g hfg) (by simp [hc]) ≫ lift =
        E.compGeneralized (pullback.lift c f hc ≫ lift)
          (pullback.lift ((pullback.lift c f hc ≫ lift) ≫ E.tgt) g
            (by rw [Category.assoc, Category.assoc, hlift_tgt, pullback.lift_snd_assoc, hfg]) ≫
            lift)
          (by refine ((Category.assoc _ lift E.src).trans ?_).symm
              rw [hlift_src, pullback.lift_fst])) ↔
      (pullback.lift (pullback.fst (pullback.snd obj D.src) D.fst ≫ pullback.fst obj D.src)
          (pullback.snd (pullback.snd obj D.src) D.fst ≫ D.compMor)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc, Category.assoc, D.comp_src]) ≫ lift =
        E.isPullback.lift (pullback.fst (pullback.snd obj D.src) D.fst ≫ lift)
          (pullback.lift ((pullback.fst (pullback.snd obj D.src) D.fst ≫ lift) ≫ E.tgt)
            (pullback.snd (pullback.snd obj D.src) D.fst ≫ D.snd)
            (by rw [Category.assoc, Category.assoc, hlift_tgt, ← Category.assoc,
              pullback.condition, Category.assoc, D.isPullback.w, Category.assoc]) ≫ lift)
          (by refine ((Category.assoc _ lift E.src).trans ?_).symm
              rw [hlift_src, pullback.lift_fst]) ≫ E.compMor) := by
  let p₁ := pullback.fst (pullback.snd obj D.src) D.fst
  let p₂ := pullback.snd (pullback.snd obj D.src) D.fst
  constructor
  · intro hgen
    have hw₁ : (p₁ ≫ pullback.fst obj D.src) ≫ obj = (p₂ ≫ D.fst) ≫ D.src := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← pullback.condition,
        Category.assoc]
    have hw₂ : (p₂ ≫ D.fst) ≫ D.tgt = (p₂ ≫ D.snd) ≫ D.src := by
      rw [Category.assoc, D.isPullback.w, Category.assoc]
    have h := hgen (p₁ ≫ pullback.fst obj D.src) (p₂ ≫ D.fst) (p₂ ≫ D.snd) hw₁ hw₂
    have hcompD : D.compGeneralized (p₂ ≫ D.fst) (p₂ ≫ D.snd) hw₂ = p₂ ≫ D.compMor := by
      rw [_root_.CategoryTheory.InternalCategory.compGeneralized_def,
        D.isPullback.hom_ext (D.isPullback.lift_fst _ _ _) (D.isPullback.lift_snd _ _ _)]
    have hp₁ : pullback.lift (p₁ ≫ pullback.fst obj D.src) (p₂ ≫ D.fst) hw₁ = p₁ := by
      apply pullback.hom_ext; · simp
      · simp only [pullback.lift_snd]; exact pullback.condition.symm
    rw [show pullback.lift (p₁ ≫ pullback.fst obj D.src)
        (D.compGeneralized (p₂ ≫ D.fst) (p₂ ≫ D.snd) hw₂)
        (by rw [D.compGeneralized_src]; exact hw₁) =
        pullback.lift (p₁ ≫ pullback.fst obj D.src) (p₂ ≫ D.compMor)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc,
            pullback.condition, Category.assoc, Category.assoc, D.comp_src]) by
          apply pullback.hom_ext <;> simp [hcompD]] at h
    rw [h, _root_.CategoryTheory.InternalCategory.compGeneralized_def]; congr 1
    refine E.isPullback.hom_ext (by rw [E.isPullback.lift_fst, E.isPullback.lift_fst, hp₁]) ?_
    rw [E.isPullback.lift_snd, E.isPullback.lift_snd]; congr 1
    apply pullback.hom_ext <;> simp [hp₁, p₁, p₂]
  · intro hdiag W c f g hc hfg
    let u₁ : W ⟶ pullback obj D.src := pullback.lift c f hc
    let u₂ : W ⟶ D.compDom := D.isPullback.lift f g hfg
    let u : W ⟶ pullback (pullback.snd obj D.src) D.fst :=
      pullback.lift u₁ u₂ (by rw [pullback.lift_snd, D.isPullback.lift_fst])
    have hpre := u ≫= hdiag
    rw [← Category.assoc, show u ≫ pullback.lift (p₁ ≫ pullback.fst obj D.src) (p₂ ≫ D.compMor)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc,
            pullback.condition, Category.assoc, Category.assoc, D.comp_src]) =
        pullback.lift c (D.compGeneralized f g hfg) (by rw [D.compGeneralized_src, hc]) by
          apply pullback.hom_ext <;>
            simp [u, p₁, p₂, u₁, u₂, _root_.CategoryTheory.InternalCategory.compGeneralized_def]]
      at hpre
    rw [hpre, ← Category.assoc, show u ≫ E.isPullback.lift (p₁ ≫ lift)
        (pullback.lift ((p₁ ≫ lift) ≫ E.tgt) (p₂ ≫ D.snd)
          (by rw [Category.assoc, Category.assoc, hlift_tgt, ← Category.assoc,
            pullback.condition, Category.assoc, D.isPullback.w, Category.assoc]) ≫ lift)
        (by refine ((Category.assoc _ lift E.src).trans ?_).symm
            rw [hlift_src, pullback.lift_fst]) =
        E.isPullback.lift (u₁ ≫ lift)
          (pullback.lift ((u₁ ≫ lift) ≫ E.tgt) g
            (by rw [Category.assoc, Category.assoc, hlift_tgt, pullback.lift_snd_assoc, hfg]) ≫
            lift)
          (by refine ((Category.assoc _ lift E.src).trans ?_).symm
              rw [hlift_src, pullback.lift_fst]) by
        refine E.isPullback.hom_ext
          (by rw [Category.assoc, E.isPullback.lift_fst, E.isPullback.lift_fst]; simp [u, p₁, u₁])
          ?_
        rw [Category.assoc, E.isPullback.lift_snd, E.isPullback.lift_snd, ← Category.assoc]
        congr 1; apply pullback.hom_ext <;> simp [u, p₁, p₂, u₁, u₂, D.isPullback.lift_snd],
      ← _root_.CategoryTheory.InternalCategory.compGeneralized_def]

/-! ### 2. Identity, Composition, and the Category `InternalRetroCat C` -/

/-- Identity internal retrofunctor on an internal category `E`. -/
@[expose, implicit_reducible]
noncomputable def id (E : InternalCategory C) : InternalRetrofunctor E E where
  obj := 𝟙 E.obj
  lift := pullback.snd (𝟙 E.obj) E.src
  lift_src := by rw [← pullback.condition, Category.comp_id]
  lift_tgt := by rw [Category.comp_id]
  id_lift := by simp
  comp_lift := fun {_} _ _ _ _ _ ↦ by simp only [pullback.lift_snd]

@[simp, grind =]
lemma id_obj_eq (E : InternalCategory C) : (id E).obj = 𝟙 E.obj := rfl

@[simp, grind =]
lemma id_liftGeneralized (E : InternalCategory C) {W : C}
    (c : W ⟶ E.obj) (f : W ⟶ E.mor) (hc : c ≫ (id E).obj = f ≫ E.src) :
    (id E).liftGeneralized c f hc = f := by simp [liftGeneralized_def, id]

/-- Composition of internal retrofunctors `F : InternalRetrofunctor E B` and
`G : InternalRetrofunctor B D`. -/
@[expose, implicit_reducible]
noncomputable def comp (F : InternalRetrofunctor E B) (G : InternalRetrofunctor B D) :
    InternalRetrofunctor E D where
  obj := F.obj ≫ G.obj
  lift := F.liftGeneralized (pullback.fst (F.obj ≫ G.obj) D.src)
    (G.liftGeneralized (pullback.fst (F.obj ≫ G.obj) D.src ≫ F.obj)
      (pullback.snd (F.obj ≫ G.obj) D.src) (by rw [Category.assoc, pullback.condition])) (by simp)
  lift_src := by simp
  lift_tgt := by rw [liftGeneralized_tgt_obj_assoc, liftGeneralized_tgt_obj]
  id_lift := by simp
  comp_lift := fun {_} c f g hc hfg ↦ by
    simp only [precomp_liftGeneralized, pullback.lift_fst, pullback.lift_fst_assoc,
      pullback.lift_snd]
    refine (F.liftGeneralized_congr (c₂ := c) (h₂ := by simp) rfl
      (G.liftGeneralized_compGeneralized (c ≫ F.obj) f g hfg (by simpa using hc))).trans ?_
    rw [F.liftGeneralized_compGeneralized]
    congr 1; exact F.liftGeneralized_congr rfl (G.liftGeneralized_congr (by simp) rfl)

@[simp, grind =]
lemma comp_obj_eq (F : InternalRetrofunctor E B) (G : InternalRetrofunctor B D) :
    (F.comp G).obj = F.obj ≫ G.obj := rfl

@[simp, grind =]
lemma comp_liftGeneralized (F : InternalRetrofunctor E B) (G : InternalRetrofunctor B D) {W : C}
    (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ (F.comp G).obj = f ≫ D.src) :
    (F.comp G).liftGeneralized c f hc =
      F.liftGeneralized c
        (G.liftGeneralized (c ≫ F.obj) f (by simpa [comp_obj_eq] using hc)) (by simp) := by
  rw [liftGeneralized_def]; dsimp [comp]
  simp only [precomp_liftGeneralized, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]

/-- Left unitality for internal retrofunctor composition. -/
@[simp]
lemma id_comp (F : InternalRetrofunctor E D) : (id E).comp F = F := by ext <;> simp

/-- Right unitality for internal retrofunctor composition. -/
@[simp]
lemma comp_id (F : InternalRetrofunctor E D) : F.comp (id D) = F := by ext <;> simp

/-- Associativity of internal retrofunctor composition. -/
lemma comp_assoc {A : InternalCategory C} (F : InternalRetrofunctor E B)
    (G : InternalRetrofunctor B D) (H : InternalRetrofunctor D A) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  ext W c f hc; · simp
  · simp only [comp_liftGeneralized]
    exact F.liftGeneralized_congr rfl
      (G.liftGeneralized_congr rfl (H.liftGeneralized_congr (by simp) rfl))

end InternalRetrofunctor

/-- Wrapper type equipping internal categories in `C` with internal retrofunctors as morphisms. -/
@[ext]
structure InternalRetroCat (C : Type u) [Category.{v} C] where
  /-- Underlying internal category in `C`. -/
  toInternalCategory : InternalCategory C

namespace InternalRetroCat

variable {C : Type u} [Category.{v} C]

/-- Package an `InternalCategory C` as an object of `InternalRetroCat C`. -/
@[expose, implicit_reducible]
def of (E : InternalCategory C) : InternalRetroCat C := ⟨E⟩

@[simp, grind =]
lemma toInternalCategory_of (E : InternalCategory C) : (of E).toInternalCategory = E := rfl

@[simp, grind =]
lemma of_toInternalCategory (E : InternalRetroCat C) : of E.toInternalCategory = E := rfl

/-- Category structure on `InternalRetroCat C` when `C` has pullbacks. -/
noncomputable instance instCategory [HasPullbacks C] : Category (InternalRetroCat C) where
  Hom E D := InternalRetrofunctor E.toInternalCategory D.toInternalCategory
  id E := InternalRetrofunctor.id E.toInternalCategory
  comp F G := F.comp G
  id_comp := InternalRetrofunctor.id_comp
  comp_id := InternalRetrofunctor.comp_id
  assoc := InternalRetrofunctor.comp_assoc

section HasPullbacks

variable [HasPullbacks C]

@[simp, grind =]
lemma id_obj (E : InternalRetroCat C) : (𝟙 E : E ⟶ E).obj = 𝟙 E.toInternalCategory.obj := rfl

@[reassoc, simp, grind =]
lemma comp_obj {E B D : InternalRetroCat C} (F : E ⟶ B) (G : B ⟶ D) :
    (F ≫ G).obj = F.obj ≫ G.obj := rfl

@[simp, grind =]
lemma id_liftGeneralized (E : InternalRetroCat C) {W : C}
    (c : W ⟶ E.toInternalCategory.obj) (f : W ⟶ E.toInternalCategory.mor)
    (hc : c ≫ (𝟙 E : E ⟶ E).obj = f ≫ E.toInternalCategory.src) :
    InternalRetrofunctor.liftGeneralized (𝟙 E : E ⟶ E) c f hc = f :=
  InternalRetrofunctor.id_liftGeneralized E.toInternalCategory c f hc

@[simp, grind =]
lemma comp_liftGeneralized {E B D : InternalRetroCat C} (F : E ⟶ B) (G : B ⟶ D) {W : C}
    (c : W ⟶ E.toInternalCategory.obj) (f : W ⟶ D.toInternalCategory.mor)
    (hc : c ≫ (F ≫ G).obj = f ≫ D.toInternalCategory.src) :
    InternalRetrofunctor.liftGeneralized (F ≫ G) c f hc =
      F.liftGeneralized c (G.liftGeneralized (c ≫ F.obj) f (by simpa using hc)) (by simp) :=
  InternalRetrofunctor.comp_liftGeneralized F G c f hc

@[ext (iff := false)]
lemma hom_ext {E D : InternalRetroCat C} {F G : E ⟶ D} (hobj : F.obj = G.obj)
    (hlift : ∀ ⦃W : C⦄ (c : W ⟶ E.toInternalCategory.obj) (f : W ⟶ D.toInternalCategory.mor)
      (hc : c ≫ F.obj = f ≫ D.toInternalCategory.src),
      F.liftGeneralized c f hc =
        G.liftGeneralized c f ((congrArg (c ≫ ·) hobj.symm).trans hc)) : F = G :=
  InternalRetrofunctor.ext hobj hlift

end HasPullbacks

end InternalRetroCat

end InternalRetrofunctor

/-! ### 3. Retrofunctorial vs. Functorial Isomorphisms -/

section CoreEquivalence

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

omit [HasPullbacks C] in
private lemma compGeneralized_map {E D : InternalCategory C} (φ : E ⟶ D) {W : C}
    (f g : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) :
    E.compGeneralized f g hfg ≫ φ.map =
      D.compGeneralized (f ≫ φ.map) (g ≫ φ.map)
        (by rw [Category.assoc, φ.map_tgt, ← Category.assoc, hfg,
          Category.assoc, ← φ.map_src, ← Category.assoc]) := by
  rw [_root_.CategoryTheory.InternalCategory.compGeneralized_def,
    _root_.CategoryTheory.InternalCategory.compGeneralized_def,
    Category.assoc, ← InternalFunctor.map₂_compMor φ, ← Category.assoc]; congr 1
  exact D.isPullback.hom_ext
    (by rw [Category.assoc, InternalFunctor.map₂_fst φ, ← Category.assoc, E.isPullback.lift_fst,
      D.isPullback.lift_fst])
    (by rw [Category.assoc, InternalFunctor.map₂_snd φ, ← Category.assoc, E.isPullback.lift_snd,
      D.isPullback.lift_snd])

/-- Every internal retrofunctor `K : InternalRetrofunctor D E` whose object morphism `K.obj` is an
isomorphism in `C` induces an internal functor `E ⟶ D` in the opposite direction. -/
@[expose, simps]
noncomputable def InternalRetrofunctor.toInternalFunctorOfIsIso {E D : InternalCategory C}
    (K : InternalRetrofunctor D E) [IsIso K.obj] : E ⟶ D where
  obj := inv K.obj
  map := K.liftGeneralized (E.src ≫ inv K.obj) (𝟙 E.mor) (by simp)
  map_src := by simp
  map_tgt := by rw [← cancel_mono K.obj]; simp
  idMor_map := by
    rw [K.precomp_liftGeneralized]
    exact (K.liftGeneralized_congr (by simp) (by simp)).trans
      (K.liftGeneralized_idMor (inv K.obj) (by simp))
  compMor_map := by
    rw [K.precomp_liftGeneralized]
    have hcomp : E.compMor ≫ 𝟙 E.mor = E.compGeneralized E.fst E.snd E.isPullback.w := by
      rw [Category.comp_id, _root_.CategoryTheory.InternalCategory.compGeneralized_def,
        show E.isPullback.lift E.fst E.snd E.isPullback.w = 𝟙 E.compDom from
          E.isPullback.hom_ext (by simp [E.isPullback.lift_fst]) (by simp [E.isPullback.lift_snd]),
        Category.id_comp]
    refine (K.liftGeneralized_congr (c₂ := E.fst ≫ E.src ≫ inv K.obj)
      (f₂ := E.compGeneralized E.fst E.snd E.isPullback.w) (h₂ := by simp)
      (E.comp_src_assoc (inv K.obj)) hcomp).trans ?_
    rw [K.liftGeneralized_compGeneralized,
      _root_.CategoryTheory.InternalCategory.compGeneralized_def]; congr 1
    exact D.isPullback.hom_ext
      (by rw [D.isPullback.lift_fst, D.isPullback.lift_fst, K.precomp_liftGeneralized]
          exact K.liftGeneralized_congr rfl (Category.comp_id E.fst).symm)
      (by rw [D.isPullback.lift_snd, D.isPullback.lift_snd, K.precomp_liftGeneralized]
          exact K.liftGeneralized_congr
            (by rw [← cancel_mono K.obj, Category.assoc, K.liftGeneralized_tgt_obj,
              E.isPullback.w, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
            (Category.comp_id E.snd).symm)

namespace InternalRetroCat

/-- Turn an isomorphism `e : E ≅ D` in `InternalCategory C` into an isomorphism
`InternalRetroCat.of E ≅ InternalRetroCat.of D`. -/
@[expose, implicit_reducible]
noncomputable def isoOfInternalCategoryIso {E D : InternalCategory C} (e : E ≅ D) :
    of E ≅ of D :=
  let mkHom : ∀ {A B : InternalCategory C}, (A ≅ B) → InternalRetrofunctor A B := fun {_ B} u ↦
    { obj := u.hom.obj
      lift := pullback.snd u.hom.obj B.src ≫ u.inv.map
      lift_src := by
        rw [Category.assoc, u.inv.map_src, ← pullback.condition_assoc,
          ← InternalCategory.comp_obj, u.hom_inv_id, InternalCategory.id_obj, Category.comp_id]
      lift_tgt := by
        rw [Category.assoc, u.inv.map_tgt_assoc, ← InternalCategory.comp_obj,
          u.inv_hom_id, InternalCategory.id_obj, Category.comp_id]
      id_lift := by
        rw [← Category.assoc, pullback.lift_snd, Category.assoc, u.inv.idMor_map,
          ← Category.assoc, ← InternalCategory.comp_obj, u.hom_inv_id,
          InternalCategory.id_obj, Category.id_comp]
      comp_lift := fun {_} _ f g _ hfg ↦ by
        simp only [← Category.assoc, pullback.lift_snd]; exact compGeneralized_map u.inv f g hfg }
  have hcomp : ∀ {A B : InternalCategory C} (u : A ≅ B),
      (mkHom u : of A ⟶ of B) ≫ mkHom u.symm = 𝟙 (of A) := fun {A _} u ↦
    hom_ext (by simp [mkHom, ← InternalCategory.comp_obj]) fun _ _ f _ ↦ by
      change ((mkHom u).comp (mkHom u.symm)).liftGeneralized _ f _ = _
      rw [InternalRetrofunctor.comp_liftGeneralized, id_liftGeneralized]; dsimp [mkHom]
      simp only [InternalRetrofunctor.liftGeneralized_def, ← Category.assoc, pullback.lift_snd]
      rw [Category.assoc, ← InternalCategory.comp_map, u.hom_inv_id,
        InternalCategory.id_map, Category.comp_id]
  { hom := mkHom e, inv := mkHom e.symm, hom_inv_id := hcomp e, inv_hom_id := hcomp e.symm }

@[simp, grind =]
lemma isoOfInternalCategoryIso_hom_obj {E D : InternalCategory C} (e : E ≅ D) :
    (isoOfInternalCategoryIso e).hom.obj = e.hom.obj := rfl

@[simp, grind =]
lemma isoOfInternalCategoryIso_hom_lift {E D : InternalCategory C} (e : E ≅ D) :
    (isoOfInternalCategoryIso e).hom.lift = pullback.snd e.hom.obj D.src ≫ e.inv.map := rfl

@[simp, grind =]
lemma isoOfInternalCategoryIso_inv_obj {E D : InternalCategory C} (e : E ≅ D) :
    (isoOfInternalCategoryIso e).inv.obj = e.inv.obj := rfl

@[simp, grind =]
lemma isoOfInternalCategoryIso_hom_liftGeneralized {E D : InternalCategory C} (e : E ≅ D)
    {W : C} (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ e.hom.obj = f ≫ D.src) :
    (isoOfInternalCategoryIso e).hom.liftGeneralized c f hc = f ≫ e.inv.map := by
  simp [InternalRetrofunctor.liftGeneralized_def, isoOfInternalCategoryIso]

/-- The object component `F.obj` of an isomorphism `F : E ⟶ D` in `InternalRetroCat C` is an
isomorphism in `C`. -/
instance instIsIsoObj {E D : InternalRetroCat C} (F : E ⟶ D) [IsIso F] : IsIso F.obj :=
  ⟨(inv F).obj, by rw [← comp_obj, IsIso.hom_inv_id, id_obj],
    by rw [← comp_obj, IsIso.inv_hom_id, id_obj]⟩

@[simp]
lemma inv_obj {E D : InternalRetroCat C} (F : E ⟶ D) [IsIso F] : (inv F).obj = inv F.obj :=
  IsIso.eq_inv_of_hom_inv_id (by rw [← comp_obj, IsIso.hom_inv_id, id_obj])

/-- Turn a retrofunctorial isomorphism `G : InternalRetroCat.of E ≅ InternalRetroCat.of D` into an
isomorphism `E ≅ D` in `InternalCategory C`. -/
@[expose, simps! hom_obj hom_map inv_obj inv_map]
noncomputable def internalCategoryIsoOfIso {E D : InternalCategory C} (G : of E ≅ of D) : E ≅ D :=
  let mkFun : ∀ {A B : InternalCategory C}, (of A ≅ of B) → (A ⟶ B) := fun {A _} H ↦
    have hinv : inv H.inv.obj = H.hom.obj :=
      IsIso.inv_eq_of_hom_inv_id (by rw [← comp_obj, H.inv_hom_id, id_obj])
    { obj := H.hom.obj
      map := H.inv.liftGeneralized (A.src ≫ H.hom.obj) (𝟙 A.mor)
        (by rw [Category.assoc, ← comp_obj, H.hom_inv_id, id_obj]; dsimp
            rw [Category.comp_id, Category.id_comp])
      map_src := by simp
      map_tgt := by simpa [hinv] using H.inv.toInternalFunctorOfIsIso.map_tgt
      idMor_map := by simpa [hinv] using H.inv.toInternalFunctorOfIsIso.idMor_map
      compMor_map := by simpa [hinv] using H.inv.toInternalFunctorOfIsIso.compMor_map }
  have hcomp : ∀ {A B : InternalCategory C} (H : of A ≅ of B), mkFun H ≫ mkFun H.symm = 𝟙 A :=
    fun {A B} H ↦ InternalCategory.hom_ext (by simp [mkFun, ← comp_obj]) (by
      rw [InternalCategory.comp_map, InternalCategory.id_map]
      dsimp [mkFun]; rw [InternalRetrofunctor.precomp_liftGeneralized]
      have hsrc : H.inv.liftGeneralized (A.src ≫ H.hom.obj) (𝟙 A.mor)
          (by rw [Category.assoc, ← comp_obj, H.hom_inv_id, id_obj]; dsimp
              rw [Category.comp_id, Category.id_comp]) ≫ B.src ≫ H.inv.obj = A.src := by
        change _ ≫ (of B).toInternalCategory.src ≫ _ = _
        rw [InternalRetrofunctor.liftGeneralized_src_assoc, Category.assoc, ← comp_obj,
          H.hom_inv_id, id_obj]
        dsimp; rw [Category.comp_id]
      have hid := H.hom_inv_id
      have heval : InternalRetrofunctor.liftGeneralized (H.hom ≫ H.inv) A.src (𝟙 A.mor)
          (by rw [hid, id_obj]; dsimp; rw [Category.comp_id, Category.id_comp]) =
          InternalRetrofunctor.liftGeneralized (𝟙 (of A)) A.src (𝟙 A.mor) (by dsimp; simp) := by
        congr 1
      rw [comp_liftGeneralized, id_liftGeneralized] at heval
      exact (H.hom.liftGeneralized_congr hsrc (Category.comp_id _)).trans heval)
  { hom := mkFun G, inv := mkFun G.symm, hom_inv_id := hcomp G, inv_hom_id := hcomp G.symm }

/-- Canonical equivalence `(InternalRetroCat.of E ≅ InternalRetroCat.of D) ≃ (E ≅ D)`. -/
noncomputable def isoEquivInternalCategoryIso {E D : InternalCategory C} :
    (of E ≅ of D) ≃ (E ≅ D) where
  toFun := internalCategoryIsoOfIso
  invFun := isoOfInternalCategoryIso
  left_inv G := by
    ext : 1; refine hom_ext rfl fun W c f hc ↦ ?_
    simp only [isoOfInternalCategoryIso_hom_liftGeneralized, internalCategoryIsoOfIso_inv_map,
      InternalRetrofunctor.precomp_liftGeneralized, Category.comp_id]
    exact G.hom.liftGeneralized_congr
      (by have hc' : c ≫ G.hom.obj = f ≫ D.src := hc
          rw [← Category.assoc, ← hc', Category.assoc, ← comp_obj, G.hom_inv_id, id_obj]
          dsimp; rw [Category.comp_id]) rfl
  right_inv e := by
    ext : 1; refine InternalCategory.hom_ext rfl ?_
    simp [internalCategoryIsoOfIso_hom_map, isoOfInternalCategoryIso,
      InternalRetrofunctor.liftGeneralized_def]

/-- Two internal categories in `C` are isomorphic in `InternalRetroCat C` iff they are isomorphic
in `InternalCategory C`. -/
theorem nonempty_iso_iff {E D : InternalCategory C} :
    Nonempty (of E ≅ of D) ↔ Nonempty (E ≅ D) :=
  isoEquivInternalCategoryIso.nonempty_congr

/-- For an isomorphism `F : E ⟶ D` in `InternalRetroCat C`, `F.lift` is an isomorphism in `C`. -/
instance instIsIsoLift {E D : InternalRetroCat C} (F : E ⟶ D) [IsIso F] : IsIso F.lift := by
  rcases E with ⟨E⟩; rcases D with ⟨D⟩
  let G : of E ≅ of D := asIso F; let e : E ≅ D := internalCategoryIsoOfIso G
  have hF : F = (isoOfInternalCategoryIso e).hom :=
    congrArg Iso.hom (isoEquivInternalCategoryIso.left_inv G).symm
  rw [hF, isoOfInternalCategoryIso_hom_lift]
  have : IsIso e.hom.obj :=
    ⟨e.inv.obj, by rw [← InternalCategory.comp_obj, e.hom_inv_id, InternalCategory.id_obj],
      by rw [← InternalCategory.comp_obj, e.inv_hom_id, InternalCategory.id_obj]⟩
  have : IsIso (pullback.snd e.hom.obj D.src) :=
    ⟨pullback.lift (D.src ≫ inv e.hom.obj) (𝟙 D.mor) (by simp),
      by apply pullback.hom_ext <;> simp [← pullback.condition_assoc], by simp⟩
  have : IsIso e.inv.map :=
    ⟨e.hom.map, by rw [← InternalCategory.comp_map, e.inv_hom_id, InternalCategory.id_map],
      by rw [← InternalCategory.comp_map, e.hom_inv_id, InternalCategory.id_map]⟩
  exact IsIso.comp_isIso

/-- `F : InternalRetroCat.of E ⟶ InternalRetroCat.of D` is an isomorphism in `InternalRetroCat C`
if and only if both `F.obj` and `F.lift` are isomorphisms in `C`. -/
theorem isIso_iff {E D : InternalCategory C} (F : of E ⟶ of D) :
    IsIso F ↔ IsIso F.obj ∧ IsIso F.lift := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  let s : D.mor ⟶ pullback F.obj D.src := pullback.lift (D.src ≫ inv F.obj) (𝟙 D.mor) (by simp)
  have : IsIso s := ⟨pullback.snd F.obj D.src, by simp [s],
    by apply pullback.hom_ext <;> simp [s, ← pullback.condition_assoc]⟩
  let φ : D ⟶ E := F.toInternalFunctorOfIsIso
  have : IsIso φ.obj := by change IsIso (inv F.obj); infer_instance
  have : IsIso φ.map := by change IsIso (s ≫ F.lift); exact IsIso.comp_isIso
  let e : E ≅ D := (InternalCategory.isoOfComponents φ).symm
  rw [show F = (isoOfInternalCategoryIso e).hom from hom_ext (by dsimp [e, φ]; simp) fun W c f hc ↦
    by simp only [isoOfInternalCategoryIso_hom_liftGeneralized, e, Iso.symm_inv,
         InternalCategory.isoOfComponents_hom, φ, InternalRetrofunctor.toInternalFunctorOfIsIso_map,
         InternalRetrofunctor.precomp_liftGeneralized, Category.comp_id]
       exact F.liftGeneralized_congr
         (by have hc' : c ≫ F.obj = f ≫ D.src := hc
             rw [← Category.assoc, ← hc', Category.assoc, IsIso.hom_inv_id, Category.comp_id]) rfl]
  infer_instance

end InternalRetroCat

end CoreEquivalence

/-! ### 4. Pushforward Along Pullback-Preserving Functors and Discrete Full Embedding -/

section BaseChangeAndDiscrete

universe v v' u u'

section MapOfPreservesLimit

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {C' : Type u'} [Category.{v'} C']

omit [HasPullbacks C] in
private lemma comp_map_isPullback_lift {Φ : C ⥤ C'} {P X Y Z Q : C}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (pb : IsPullback fst snd f g)
    [PreservesLimit (cospan f g) Φ] {W : C'} (u : W ⟶ Φ.obj Q)
    (a : Q ⟶ X) (b : Q ⟶ Y) (hab : a ≫ f = b ≫ g)
    (a' : W ⟶ Φ.obj X) (b' : W ⟶ Φ.obj Y) (hab' : a' ≫ Φ.map f = b' ≫ Φ.map g)
    (ha : u ≫ Φ.map a = a') (hb : u ≫ Φ.map b = b') :
    u ≫ Φ.map (pb.lift a b hab) = (pb.map Φ).lift a' b' hab' :=
  (pb.map Φ).hom_ext
    (by rw [Category.assoc, ← Φ.map_comp, pb.lift_fst, ha, (pb.map Φ).lift_fst])
    (by rw [Category.assoc, ← Φ.map_comp, pb.lift_snd, hb, (pb.map Φ).lift_snd])

private lemma comp_map_pullback_lift {Φ : C ⥤ C'} {X Y Z Q : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [PreservesLimit (cospan f g) Φ] {W : C'} (u : W ⟶ Φ.obj Q)
    (a : Q ⟶ X) (b : Q ⟶ Y) (hab : a ≫ f = b ≫ g)
    (a' : W ⟶ Φ.obj X) (b' : W ⟶ Φ.obj Y) (hab' : a' ≫ Φ.map f = b' ≫ Φ.map g)
    (ha : u ≫ Φ.map a = a') (hb : u ≫ Φ.map b = b') :
    u ≫ Φ.map (pullback.lift a b hab) = ((IsPullback.of_hasPullback f g).map Φ).lift a' b' hab' :=
  ((IsPullback.of_hasPullback f g).map Φ).hom_ext
    (by rw [Category.assoc, ← Φ.map_comp, pullback.lift_fst, ha, IsPullback.lift_fst])
    (by rw [Category.assoc, ← Φ.map_comp, pullback.lift_snd, hb, IsPullback.lift_snd])

/-- Pushforward of an internal category `E : InternalCategory C` along a functor `Φ : C ⥤ C'`
preserving the composable-pair and composable-triple source pullbacks of `E`. -/
@[expose, simps, implicit_reducible]
noncomputable def Functor.mapInternalCategoryObjOfPreservesLimit (Φ : C ⥤ C')
    (E : InternalCategory C) [PreservesLimit (cospan E.tgt E.src) Φ]
    [PreservesLimit (cospan (E.snd ≫ E.tgt) E.src) Φ] : InternalCategory C' where
  obj := Φ.obj E.obj
  mor := Φ.obj E.mor
  compDom := Φ.obj E.compDom
  src := Φ.map E.src
  tgt := Φ.map E.tgt
  idMor := Φ.map E.idMor
  fst := Φ.map E.fst
  snd := Φ.map E.snd
  isPullback := E.isPullback.map Φ
  compMor := Φ.map E.compMor
  id_src := by rw [← Φ.map_comp, E.id_src, Φ.map_id]
  id_tgt := by rw [← Φ.map_comp, E.id_tgt, Φ.map_id]
  comp_src := by rw [← Φ.map_comp, E.comp_src, Φ.map_comp]
  comp_tgt := by rw [← Φ.map_comp, E.comp_tgt, Φ.map_comp]
  id_comp_mor := by
    rw [show (E.isPullback.map Φ).lift (Φ.map E.src ≫ Φ.map E.idMor) (𝟙 (Φ.obj E.mor)) _ =
        Φ.map (InternalCategory.degenOne E) from (E.isPullback.map Φ).hom_ext
          (by rw [IsPullback.lift_fst, ← Φ.map_comp, ← InternalCategory.degenOne_fst E,
            Φ.map_comp])
          (by rw [IsPullback.lift_snd, ← Φ.map_id E.mor, ← InternalCategory.degenOne_snd E,
            Φ.map_comp]),
      ← Φ.map_comp, InternalCategory.degenOne_compMor E, Φ.map_id]
  comp_id_mor := by
    rw [show (E.isPullback.map Φ).lift (𝟙 (Φ.obj E.mor)) (Φ.map E.tgt ≫ Φ.map E.idMor) _ =
        Φ.map (InternalCategory.degenZero E) from (E.isPullback.map Φ).hom_ext
          (by rw [IsPullback.lift_fst, ← Φ.map_id E.mor, ← InternalCategory.degenZero_fst E,
            Φ.map_comp])
          (by rw [IsPullback.lift_snd, ← Φ.map_comp, ← InternalCategory.degenZero_snd E,
            Φ.map_comp]),
      ← Φ.map_comp, InternalCategory.degenZero_compMor E, Φ.map_id]
  assoc_mor := fun {W} a b c hab hbc ↦ by
    let p₁₂ := pullback.fst (E.snd ≫ E.tgt) E.src; let p₃ := pullback.snd (E.snd ≫ E.tgt) E.src
    let pb₃ := (IsPullback.of_hasPullback (E.snd ≫ E.tgt) E.src).map Φ
    let pb₂ := E.isPullback.map Φ; let a₀ := p₁₂ ≫ E.fst; let b₀ := p₁₂ ≫ E.snd
    have hab₀ : a₀ ≫ E.tgt = b₀ ≫ E.src := by simp [a₀, b₀, E.isPullback.w]
    have hbc₀ : b₀ ≫ E.tgt = p₃ ≫ E.src := by
      simpa [b₀, p₁₂, p₃] using (IsPullback.of_hasPullback (E.snd ≫ E.tgt) E.src).w
    let u₁₂₃ := pb₃.lift (pb₂.lift a b hab) c
      (by rw [Φ.map_comp, ← Category.assoc, pb₂.lift_snd, hbc])
    have h_ab := comp_map_isPullback_lift E.isPullback u₁₂₃ a₀ b₀ hab₀ a b hab
      (by rw [Φ.map_comp, ← Category.assoc, pb₃.lift_fst, pb₂.lift_fst])
      (by rw [Φ.map_comp, ← Category.assoc, pb₃.lift_fst, pb₂.lift_snd])
    have h_bc := comp_map_isPullback_lift E.isPullback u₁₂₃ b₀ p₃ hbc₀ b c hbc
      (by rw [Φ.map_comp, ← Category.assoc, pb₃.lift_fst, pb₂.lift_snd]) (pb₃.lift_snd _ _ _)
    have h_lhs := comp_map_isPullback_lift E.isPullback u₁₂₃
      (E.isPullback.lift a₀ b₀ hab₀ ≫ E.compMor) p₃
      (by change E.compGeneralized a₀ b₀ hab₀ ≫ E.tgt = _; rw [E.compGeneralized_tgt, hbc₀])
      (pb₂.lift a b hab ≫ Φ.map E.compMor) c
      (by rw [Category.assoc, ← Φ.map_comp, E.comp_tgt, Φ.map_comp, ← Category.assoc,
            pb₂.lift_snd, hbc])
      (by rw [Φ.map_comp, ← Category.assoc, h_ab]) (pb₃.lift_snd _ _ _)
    have h_rhs := comp_map_isPullback_lift E.isPullback u₁₂₃ a₀
      (E.isPullback.lift b₀ p₃ hbc₀ ≫ E.compMor)
      (by change a₀ ≫ E.tgt = E.compGeneralized b₀ p₃ hbc₀ ≫ E.src
          rw [E.compGeneralized_src, hab₀])
      a (pb₂.lift b c hbc ≫ Φ.map E.compMor)
      (by rw [Category.assoc, ← Φ.map_comp, E.comp_src, Φ.map_comp, ← Category.assoc,
            pb₂.lift_fst, hab])
      (by rw [Φ.map_comp, ← Category.assoc, pb₃.lift_fst, pb₂.lift_fst])
      (by rw [Φ.map_comp, ← Category.assoc, h_bc])
    rw [← h_lhs, Category.assoc, ← Φ.map_comp, E.assoc_mor a₀ b₀ p₃ hab₀ hbc₀,
      Φ.map_comp, ← Category.assoc, h_rhs]

@[simp]
lemma Functor.mapInternalCategoryObjOfPreservesLimit_eq_mapInternalCategoryObj
    (Φ : C ⥤ C') [PreservesLimitsOfShape WalkingCospan Φ] (E : InternalCategory C) :
    Functor.mapInternalCategoryObjOfPreservesLimit Φ E = Functor.mapInternalCategoryObj Φ E := rfl

section RetroMap

variable [HasPullbacks C'] (Φ : C ⥤ C') {E D : InternalCategory C}
  [PreservesLimit (cospan E.tgt E.src) Φ] [PreservesLimit (cospan (E.snd ≫ E.tgt) E.src) Φ]
  [PreservesLimit (cospan D.tgt D.src) Φ] [PreservesLimit (cospan (D.snd ≫ D.tgt) D.src) Φ]
  (F : InternalRetrofunctor E D) [PreservesLimit (cospan F.obj D.src) Φ]
  [PreservesLimit (cospan (pullback.snd F.obj D.src ≫ D.tgt) D.src) Φ]

/-- Pushforward of an internal retrofunctor `F : InternalRetrofunctor E D` along a functor
`Φ : C ⥤ C'` preserving the relevant source pullbacks of `E`, `D`, and `F`. -/
@[expose, implicit_reducible]
noncomputable def InternalRetrofunctor.mapOfPreservesLimit :
    InternalRetrofunctor (Functor.mapInternalCategoryObjOfPreservesLimit Φ E)
      (Functor.mapInternalCategoryObjOfPreservesLimit Φ D) :=
  let hP := (IsPullback.of_hasPullback F.obj D.src).map Φ
  InternalRetrofunctor.mkOfIsPullback (Φ.map F.obj)
    (Φ.map (pullback.fst F.obj D.src)) (Φ.map (pullback.snd F.obj D.src)) hP (Φ.map F.lift)
    (by change Φ.map F.lift ≫ Φ.map E.src = _; rw [← Φ.map_comp, F.lift_src])
    (by change Φ.map F.lift ≫ Φ.map E.tgt ≫ Φ.map F.obj = _ ≫ Φ.map D.tgt
        rw [← Φ.map_comp, ← Φ.map_comp, F.lift_tgt, Φ.map_comp])
    (by
      dsimp
      rw [show hP.lift (𝟙 (Φ.obj E.obj)) (Φ.map F.obj ≫ Φ.map D.idMor) _ =
          Φ.map (pullback.lift (f := F.obj) (g := D.src) (𝟙 E.obj) (F.obj ≫ D.idMor) (by simp))
          from hP.hom_ext (by rw [hP.lift_fst, ← Φ.map_comp, pullback.lift_fst, Φ.map_id])
            (by rw [hP.lift_snd, ← Φ.map_comp (pullback.lift _ _ _), pullback.lift_snd,
              Φ.map_comp]),
        ← Φ.map_comp, F.id_lift])
    (fun {W} c f g hc hfg ↦ by
      dsimp at c f g hc hfg
      let π₁ := pullback.fst F.obj D.src; let π₂ := pullback.snd F.obj D.src
      let q₁ := pullback.fst (π₂ ≫ D.tgt) D.src; let q₂ := pullback.snd (π₂ ≫ D.tgt) D.src
      let hQ := (IsPullback.of_hasPullback (π₂ ≫ D.tgt) D.src).map Φ
      let c₀ := q₁ ≫ π₁; let f₀ := q₁ ≫ π₂
      have hc₀ : c₀ ≫ F.obj = f₀ ≫ D.src := by simp [c₀, f₀, π₁, π₂, pullback.condition]
      have hfg₀ : f₀ ≫ D.tgt = q₂ ≫ D.src := by
        simpa [f₀, q₁, q₂] using (IsPullback.of_hasPullback (π₂ ≫ D.tgt) D.src).w
      let u₁₂ := hQ.lift (hP.lift c f hc) g
        (by rw [Φ.map_comp, ← Category.assoc, hP.lift_snd]; exact hfg)
      have hu_cf := comp_map_pullback_lift F.obj D.src u₁₂ c₀ f₀ hc₀ c f hc
        (by rw [Φ.map_comp, ← Category.assoc, hQ.lift_fst, hP.lift_fst])
        (by rw [Φ.map_comp, ← Category.assoc, hQ.lift_fst, hP.lift_snd])
      have hu_fgD : u₁₂ ≫ Φ.map (D.compGeneralized f₀ q₂ hfg₀) =
          (Functor.mapInternalCategoryObjOfPreservesLimit Φ D).compGeneralized f g hfg := by
        rw [_root_.CategoryTheory.InternalCategory.compGeneralized_def,
          _root_.CategoryTheory.InternalCategory.compGeneralized_def,
          Φ.map_comp, ← Category.assoc]; congr 1
        exact comp_map_isPullback_lift D.isPullback u₁₂ f₀ q₂ hfg₀ f g hfg
          (by rw [Φ.map_comp, ← Category.assoc, hQ.lift_fst, hP.lift_snd]) (hQ.lift_snd _ _ _)
      have hu_lhs := comp_map_pullback_lift F.obj D.src u₁₂ c₀ (D.compGeneralized f₀ q₂ hfg₀)
        (by simp [hc₀]) c
        ((Functor.mapInternalCategoryObjOfPreservesLimit Φ D).compGeneralized f g hfg)
        (by change _ = _ ≫ (Functor.mapInternalCategoryObjOfPreservesLimit Φ D).src
            rw [_root_.CategoryTheory.InternalCategory.compGeneralized_src]; exact hc)
        (by rw [Φ.map_comp, ← Category.assoc, hQ.lift_fst, hP.lift_fst]) hu_fgD
      let e₁₀ := pullback.lift c₀ f₀ hc₀ ≫ F.lift
      let e₂₀ := pullback.lift (e₁₀ ≫ E.tgt) q₂
        (by rw [Category.assoc, Category.assoc, F.lift_tgt, pullback.lift_snd_assoc, hfg₀]) ≫ F.lift
      have hu_e₁ : u₁₂ ≫ Φ.map e₁₀ = hP.lift c f hc ≫ Φ.map F.lift := by
        rw [Φ.map_comp, ← Category.assoc, hu_cf]
      have hg_src : ((hP.lift c f hc ≫ Φ.map F.lift) ≫
          (Functor.mapInternalCategoryObjOfPreservesLimit Φ E).tgt) ≫ Φ.map F.obj =
            g ≫ Φ.map D.src := by
        dsimp
        rw [Category.assoc, Category.assoc, ← Φ.map_comp E.tgt, ← Φ.map_comp F.lift,
          F.lift_tgt, Φ.map_comp, ← Category.assoc, hP.lift_snd]
        exact hfg
      have hu_e₂ : u₁₂ ≫ Φ.map e₂₀ =
          hP.lift ((hP.lift c f hc ≫ Φ.map F.lift) ≫
            (Functor.mapInternalCategoryObjOfPreservesLimit Φ E).tgt) g hg_src ≫ Φ.map F.lift := by
        rw [Φ.map_comp, ← Category.assoc]; congr 1
        exact comp_map_pullback_lift F.obj D.src u₁₂ (e₁₀ ≫ E.tgt) q₂ _ _ g hg_src
          (by rw [Φ.map_comp, ← Category.assoc, hu_e₁]; rfl) (hQ.lift_snd _ _ _)
      have he₁₂_src : (hP.lift c f hc ≫ Φ.map F.lift) ≫
          (Functor.mapInternalCategoryObjOfPreservesLimit Φ E).tgt =
          (hP.lift ((hP.lift c f hc ≫ Φ.map F.lift) ≫
            (Functor.mapInternalCategoryObjOfPreservesLimit Φ E).tgt) g hg_src ≫ Φ.map F.lift) ≫
          (Functor.mapInternalCategoryObjOfPreservesLimit Φ E).src := by
        symm; dsimp; rw [Category.assoc, ← Φ.map_comp, F.lift_src, hP.lift_fst]
      have hu_rhs : u₁₂ ≫ Φ.map (E.compGeneralized e₁₀ e₂₀ (by simp [e₁₀, e₂₀])) =
          (Functor.mapInternalCategoryObjOfPreservesLimit Φ E).compGeneralized
            (hP.lift c f hc ≫ Φ.map F.lift)
            (hP.lift ((hP.lift c f hc ≫ Φ.map F.lift) ≫
              (Functor.mapInternalCategoryObjOfPreservesLimit Φ E).tgt) g hg_src ≫ Φ.map F.lift)
            he₁₂_src := by
        rw [_root_.CategoryTheory.InternalCategory.compGeneralized_def,
          _root_.CategoryTheory.InternalCategory.compGeneralized_def,
          Φ.map_comp, ← Category.assoc]; congr 1
        exact comp_map_isPullback_lift E.isPullback u₁₂ e₁₀ e₂₀ (by simp [e₁₀, e₂₀]) _ _ he₁₂_src
          hu_e₁ hu_e₂
      rw [← hu_lhs, Category.assoc, ← Φ.map_comp, F.comp_lift c₀ f₀ q₂ hc₀ hfg₀, hu_rhs])

@[simp, grind =]
lemma InternalRetrofunctor.mapOfPreservesLimit_obj :
    (F.mapOfPreservesLimit Φ).obj = Φ.map F.obj := rfl

@[simp]
lemma InternalRetrofunctor.mapOfPreservesLimit_liftGeneralized
    {W : C'} (c : W ⟶ Φ.obj E.obj) (f : W ⟶ Φ.obj D.mor)
    (hc : c ≫ (F.mapOfPreservesLimit Φ).obj = f ≫ Φ.map D.src) :
    (F.mapOfPreservesLimit Φ).liftGeneralized c f hc =
      ((IsPullback.of_hasPullback F.obj D.src).map Φ).lift c f hc ≫ Φ.map F.lift := by
  simp [InternalRetrofunctor.mapOfPreservesLimit]

lemma InternalRetrofunctor.mapOfPreservesLimit_liftGeneralized_map
    {W : C} (c : W ⟶ E.obj) (f : W ⟶ D.mor) (hc : c ≫ F.obj = f ≫ D.src) :
    (F.mapOfPreservesLimit Φ).liftGeneralized (Φ.map c) (Φ.map f)
      (by change Φ.map c ≫ Φ.map F.obj = Φ.map f ≫ Φ.map D.src
          rw [← Φ.map_comp, hc, Φ.map_comp]) =
      Φ.map (F.liftGeneralized c f hc) := by
  rw [InternalRetrofunctor.mapOfPreservesLimit_liftGeneralized,
    ← comp_map_pullback_lift F.obj D.src (𝟙 (Φ.obj W)) c f hc (Φ.map c) (Φ.map f) _
      (Category.id_comp _) (Category.id_comp _),
    Category.id_comp, ← Φ.map_comp, InternalRetrofunctor.liftGeneralized_def]

end RetroMap

end MapOfPreservesLimit

section PullbackPreservingFunctor

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {C' : Type u'} [Category.{v'} C'] [HasPullbacks C']
  (Φ : C ⥤ C') [PreservesLimitsOfShape WalkingCospan Φ]

/-- Pushforward of an internal retrofunctor along a pullback-preserving functor `Φ : C ⥤ C'`. -/
@[expose, implicit_reducible]
noncomputable def InternalRetrofunctor.map {E D : InternalCategory C}
    (F : InternalRetrofunctor E D) :
    InternalRetrofunctor (Functor.mapInternalCategoryObj Φ E)
      (Functor.mapInternalCategoryObj Φ D) :=
  F.mapOfPreservesLimit Φ

@[simp, grind =]
lemma InternalRetrofunctor.map_obj {E D : InternalCategory C} (F : InternalRetrofunctor E D) :
    (F.map Φ).obj = Φ.map F.obj := rfl

@[simp]
lemma InternalRetrofunctor.map_liftGeneralized {E D : InternalCategory C}
    (F : InternalRetrofunctor E D) {W : C'} (c : W ⟶ Φ.obj E.obj) (f : W ⟶ Φ.obj D.mor)
    (hc : c ≫ (F.map Φ).obj = f ≫ Φ.map D.src) :
    (F.map Φ).liftGeneralized c f hc =
      ((IsPullback.of_hasPullback F.obj D.src).map Φ).lift c f hc ≫ Φ.map F.lift :=
  F.mapOfPreservesLimit_liftGeneralized Φ c f hc

/-- Functor `InternalRetroCat C ⥤ InternalRetroCat C'` induced by a pullback-preserving functor
`Φ : C ⥤ C'` between categories with pullbacks. -/
@[expose, simps]
noncomputable def Functor.mapInternalRetroCat : InternalRetroCat C ⥤ InternalRetroCat C' where
  obj E := InternalRetroCat.of (Functor.mapInternalCategoryObj Φ E.toInternalCategory)
  map F := F.map Φ
  map_id E := InternalRetroCat.hom_ext (by simp) fun W c f hc ↦ by
    simp only [InternalRetrofunctor.map_liftGeneralized, InternalRetroCat.id_liftGeneralized]
    exact ((IsPullback.of_hasPullback (𝟙 E.toInternalCategory.obj)
      E.toInternalCategory.src).map Φ).lift_snd c f hc
  map_comp {E B D} F G := InternalRetroCat.hom_ext (by simp) fun W c f hc ↦ by
    let π₁ := pullback.fst (F.obj ≫ G.obj) D.toInternalCategory.src
    let π₂ := pullback.snd (F.obj ≫ G.obj) D.toInternalCategory.src
    let g₀ := G.liftGeneralized (π₁ ≫ F.obj) π₂ (by rw [Category.assoc, pullback.condition])
    let pbFG := (IsPullback.of_hasPullback (F.obj ≫ G.obj) D.toInternalCategory.src).map Φ
    let u := pbFG.lift c f hc
    have hG := comp_map_pullback_lift G.obj D.toInternalCategory.src u (π₁ ≫ F.obj) π₂
      (by rw [Category.assoc, pullback.condition]) (c ≫ (F.map Φ).obj) f (by simpa using hc)
      (by rw [Φ.map_comp, ← Category.assoc, pbFG.lift_fst]; rfl) (pbFG.lift_snd c f hc)
    have hg₀ : u ≫ Φ.map g₀ =
        (G.map Φ).liftGeneralized (c ≫ (F.map Φ).obj) f (by simpa using hc) := by
      rw [InternalRetrofunctor.map_liftGeneralized, ← hG, Category.assoc, ← Φ.map_comp]; rfl
    have hF := comp_map_pullback_lift F.obj B.toInternalCategory.src u π₁ g₀ (by simp [g₀]) c
      ((G.map Φ).liftGeneralized (c ≫ (F.map Φ).obj) f (by simpa using hc))
      (by change c ≫ (F.map Φ).obj =
            _ ≫ (Functor.mapInternalCategoryObj Φ B.toInternalCategory).src
          rw [InternalRetrofunctor.liftGeneralized_src])
      (pbFG.lift_fst c f hc) hg₀
    rw [InternalRetrofunctor.map_liftGeneralized Φ (F ≫ G), InternalRetroCat.comp_liftGeneralized,
      F.map_liftGeneralized Φ, ← hF, Category.assoc, ← Φ.map_comp]; rfl

end PullbackPreservingFunctor

namespace InternalRetroCat

variable (C : Type u) [Category.{v} C] [HasPullbacks C]

/-- Object forgetful functor `InternalRetroCat C ⥤ C`. -/
@[expose, simps]
def objFunctor : InternalRetroCat C ⥤ C where
  obj E := E.toInternalCategory.obj
  map F := F.obj

omit [HasPullbacks C] in
private lemma discrete_compGeneralized {X W : C}
    (u v : W ⟶ (_root_.CategoryTheory.InternalCategory.discrete X).mor)
    (huv : u ≫ (_root_.CategoryTheory.InternalCategory.discrete X).tgt =
      v ≫ (_root_.CategoryTheory.InternalCategory.discrete X).src) :
    (_root_.CategoryTheory.InternalCategory.discrete X).compGeneralized u v huv = u := by
  rw [_root_.CategoryTheory.InternalCategory.compGeneralized_def]
  exact (IsPullback.id_horiz (𝟙 X)).lift_fst u v huv

/-- Discrete internal-category embedding `C ⥤ InternalRetroCat C`. -/
@[expose, simps! obj map_obj]
noncomputable def discreteFunctor : C ⥤ InternalRetroCat C :=
  let mkMap : ∀ {X Y : C}, (X ⟶ Y) →
      InternalRetrofunctor (_root_.CategoryTheory.InternalCategory.discrete X)
        (_root_.CategoryTheory.InternalCategory.discrete Y) :=
    fun {X Y} f ↦
      { obj := (f : (_root_.CategoryTheory.InternalCategory.discrete X).obj ⟶
          (_root_.CategoryTheory.InternalCategory.discrete Y).obj)
        lift := pullback.fst
          (f : (_root_.CategoryTheory.InternalCategory.discrete X).obj ⟶
            (_root_.CategoryTheory.InternalCategory.discrete Y).obj)
          (_root_.CategoryTheory.InternalCategory.discrete Y).src
        lift_src := Category.comp_id _
        lift_tgt := by
          change pullback.fst _ _ ≫ 𝟙 X ≫ f = pullback.snd _ _ ≫ 𝟙 Y
          rw [Category.id_comp]; exact pullback.condition
        id_lift := pullback.lift_fst _ _ _
        comp_lift := fun {_} _ _ _ _ _ ↦ by
          exact (pullback.lift_fst _ _ _).trans ((pullback.lift_fst _ _ _).symm.trans
            (discrete_compGeneralized (C := C) (X := X) _ _ _).symm) }
  { obj := fun X ↦ of (_root_.CategoryTheory.InternalCategory.discrete X)
    map := fun f ↦ mkMap f
    map_id := fun X ↦ hom_ext rfl fun W c g hc ↦ by
      refine (pullback.lift_fst c g hc).trans ?_
      have hc' : (c : W ⟶ X) ≫ 𝟙 X = (g : W ⟶ X) ≫ 𝟙 X := hc
      rw [Category.comp_id, Category.comp_id] at hc'
      exact hc'.trans (id_liftGeneralized _ c g _).symm
    map_comp := fun f g ↦ hom_ext rfl fun _ c h hc ↦
      (pullback.lift_fst c h hc).trans
        (((mkMap f).comp_liftGeneralized (mkMap g) c h hc).trans (pullback.lift_fst c _ _)).symm }

/-- `InternalRetroCat.discreteFunctor C` is full and faithful, with preimage `φ ↦ φ.obj`. -/
noncomputable def discreteFunctorFullyFaithful : (discreteFunctor C).FullyFaithful where
  preimage φ := φ.obj
  map_preimage {X _} φ := hom_ext rfl fun W c g hc ↦
    (pullback.lift_fst c g hc).trans
      ((Category.comp_id (φ.liftGeneralized c g hc : W ⟶ X)).symm.trans
        (φ.liftGeneralized_src c g hc)).symm
  preimage_map _ := rfl

/-- Fullness of `InternalRetroCat.discreteFunctor C`. -/
instance instFullDiscreteFunctor : (discreteFunctor C).Full :=
  (discreteFunctorFullyFaithful C).full

/-- Faithfulness of `InternalRetroCat.discreteFunctor C`. -/
instance instFaithfulDiscreteFunctor : (discreteFunctor C).Faithful :=
  (discreteFunctorFullyFaithful C).faithful

end InternalRetroCat

end BaseChangeAndDiscrete

/-! ### 5. Small-Category Retrofunctors and Non-Vacuity Separation Witnesses -/

section SmallCategoriesAndWitnesses

universe v₁ v₂ v₃ u₁ u₂ u₃ u

private lemma typeHom_congr {X Y : Type u} {f g : X ⟶ Y} (h : f = g) (x : X) : f x = g x := by
  subst h; rfl

private lemma eq_of_arrow_mk_eq {C : Type u₁} [Category.{v₁} C] {x y : C} {u v : x ⟶ y}
    (h : Arrow.mk u = Arrow.mk v) : u = v :=
  eq_of_heq (by rw [h] : HEq (Arrow.mk u).hom (Arrow.mk v).hom)

private lemma arrow_mk_eqToHom_comp {C : Type u₁} [Category.{v₁} C] {a : Arrow C} {x : C}
    (h : a.left = x) : Arrow.mk (eqToHom h.symm ≫ a.hom) = a := by
  obtain ⟨l, _, _, rfl⟩ := Arrow.mk_surjective a; change l = x at h; subst h; simp

private lemma arrow_mk_comp_congr_right {C : Type u₁} [Category.{v₁} C] {w x y₁ y₂ : C}
    (v : w ⟶ x) {u₁ : x ⟶ y₁} {u₂ : x ⟶ y₂} (h : Arrow.mk u₁ = Arrow.mk u₂) :
    Arrow.mk (v ≫ u₁) = Arrow.mk (v ≫ u₂) := by
  have hy : y₁ = y₂ := congrArg Comma.right h; subst hy; rw [eq_of_arrow_mk_eq h]

/-- A *retrofunctor* (or *cofunctor*) between categories `C` and `D` consists of an object function
`obj : C → D` together with backward lifting operations `liftObj` and `liftHom` preserving targets,
identities, and diagrammatic composition. -/
structure Retrofunctor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] where
  /-- Forward function on objects. -/
  obj : C → D
  /-- Backward lifted target object in `C` for `c : C` and `f : obj c ⟶ d`. -/
  liftObj : ∀ (c : C) {d : D}, (obj c ⟶ d) → C
  /-- Backward lifted morphism `c ⟶ liftObj c f` in `C`. -/
  liftHom : ∀ (c : C) {d : D} (f : obj c ⟶ d), c ⟶ liftObj c f
  /-- Applying `obj` to the lifted target object recovers `d`. -/
  liftObj_eq : ∀ (c : C) {d : D} (f : obj c ⟶ d), obj (liftObj c f) = d
  /-- Lifting `𝟙 (obj c)` at `c` yields `𝟙 c` in `Arrow C`. -/
  lift_id : ∀ (c : C), Arrow.mk (liftHom c (𝟙 (obj c))) = Arrow.mk (𝟙 c)
  /-- Lifting `f ≫ g` agrees with lifting `f` followed by lifting `g` at `liftObj c f`. -/
  lift_comp : ∀ (c : C) {d d' : D} (f : obj c ⟶ d) (g : d ⟶ d'),
    Arrow.mk (liftHom c (f ≫ g)) =
      Arrow.mk (liftHom c f ≫ liftHom (liftObj c f) (eqToHom (liftObj_eq c f) ≫ g))

attribute [simp] Retrofunctor.liftObj_eq Retrofunctor.lift_id Retrofunctor.lift_comp

namespace Retrofunctor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

@[simp]
lemma liftObj_id (R : Retrofunctor C D) (c : C) : R.liftObj c (𝟙 (R.obj c)) = c :=
  congrArg Comma.right (R.lift_id c)

lemma liftObj_comp (R : Retrofunctor C D) (c : C) {d d' : D} (f : R.obj c ⟶ d) (g : d ⟶ d') :
    R.liftObj c (f ≫ g) = R.liftObj (R.liftObj c f) (eqToHom (R.liftObj_eq c f) ≫ g) :=
  congrArg Comma.right (R.lift_comp c f g)

@[ext (iff := false)]
lemma ext {R₁ R₂ : Retrofunctor C D} (hobj : R₁.obj = R₂.obj)
    (hlift : ∀ (c : C) {d : D} (f : R₁.obj c ⟶ d),
      Arrow.mk (R₁.liftHom c f) =
        Arrow.mk (R₂.liftHom c (eqToHom (congrFun hobj c).symm ≫ f))) : R₁ = R₂ := by
  rcases R₁ with ⟨o₁, lo₁, lh₁, _, _, _⟩; rcases R₂ with ⟨o₂, lo₂, lh₂, _, _, _⟩
  dsimp at hobj; subst hobj
  have hlift' : ∀ (c : C) {d : D} (f : o₁ c ⟶ d),
      Arrow.mk (lh₁ c f) = Arrow.mk (lh₂ c f) := fun c {_} f ↦ by
    have h := hlift c f; dsimp at h
    generalize h_id : 𝟙 (o₁ c) ≫ f = f' at h; rw [Category.id_comp] at h_id; subst h_id; exact h
  have hlo : @lo₁ = @lo₂ := by funext c d f; exact congrArg Comma.right (hlift' c f)
  subst hlo; congr; funext c d f; exact eq_of_arrow_mk_eq (hlift' c f)

/-- Identity retrofunctor on a category `C`. -/
def id (C : Type u₁) [Category.{v₁} C] : Retrofunctor C C where
  obj c := c
  liftObj _ {d} _ := d
  liftHom _ {_} f := f
  liftObj_eq _ {_} _ := rfl
  lift_id _ := rfl
  lift_comp _ {_ _} _ _ := by simp

private lemma liftHom_congr_arrow (R : Retrofunctor C D) (c : C) {x y : D}
    (u : R.obj c ⟶ x) (v : R.obj c ⟶ y) (h : Arrow.mk u = Arrow.mk v) :
    Arrow.mk (R.liftHom c u) = Arrow.mk (R.liftHom c v) := by
  have hxy : x = y := congrArg Comma.right h; subst hxy; rw [eq_of_arrow_mk_eq h]

private lemma eqToHom_comp_liftHom (S : Retrofunctor D E) {d₁ d₂ : D} (hd : d₁ = d₂)
    {e : E} (k : S.obj d₂ ⟶ e) :
    Arrow.mk (eqToHom hd ≫ S.liftHom d₂ k) =
      Arrow.mk (S.liftHom d₁ (eqToHom (congrArg S.obj hd) ≫ k)) := by
  subst hd; simp only [eqToHom_refl, Category.id_comp]
  exact liftHom_congr_arrow S d₁ k (𝟙 (S.obj d₁) ≫ k) (by simp)

/-- Composition of retrofunctors `R : Retrofunctor C D` and `S : Retrofunctor D E`. -/
def comp (R : Retrofunctor C D) (S : Retrofunctor D E) : Retrofunctor C E where
  obj c := S.obj (R.obj c)
  liftObj c {_} f := R.liftObj c (S.liftHom (R.obj c) f)
  liftHom c {_} f := R.liftHom c (S.liftHom (R.obj c) f)
  liftObj_eq c {_} f := by rw [R.liftObj_eq, S.liftObj_eq]
  lift_id c := by exact (liftHom_congr_arrow R c _ _ (S.lift_id (R.obj c))).trans (R.lift_id c)
  lift_comp c {_ _} f g := by
    let b₁ := S.liftHom (R.obj c) f
    let b₂ := S.liftHom (S.liftObj (R.obj c) f) (eqToHom (S.liftObj_eq (R.obj c) f) ≫ g)
    rw [liftHom_congr_arrow R c _ (b₁ ≫ b₂) (S.lift_comp (R.obj c) f g), R.lift_comp c b₁ b₂]
    exact arrow_mk_comp_congr_right _ (liftHom_congr_arrow R (R.liftObj c b₁) _ _
      ((eqToHom_comp_liftHom S (R.liftObj_eq c b₁) _).trans
        (liftHom_congr_arrow S _ _ _ (by simp))))

end Retrofunctor

private lemma typesPullbackObj_isPullback {X Y Z : Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (↾fun q : Types.PullbackObj f g ↦ q.1.1) (↾fun q ↦ q.1.2) f g where
  w := (Types.pullbackCone f g).condition
  isLimit' := ⟨(Types.pullbackLimitCone f g).isLimit⟩

private lemma typesPullbackObj_lift_fst_apply {W X Y Z : Type u} {f : X ⟶ Z} {g : Y ⟶ Z}
    (pb : IsPullback (↾fun q : Types.PullbackObj f g ↦ q.1.1) (↾fun q ↦ q.1.2) f g)
    (a : W ⟶ X) (b : W ⟶ Y) (hab : a ≫ f = b ≫ g) (w : W) : (pb.lift a b hab w).1.1 = a w := by
  have h := typeHom_congr (pb.lift_fst a b hab) w; rwa [types_comp_apply, TypeCat.ofHom_apply] at h

private lemma typesPullbackObj_lift_snd_apply {W X Y Z : Type u} {f : X ⟶ Z} {g : Y ⟶ Z}
    (pb : IsPullback (↾fun q : Types.PullbackObj f g ↦ q.1.1) (↾fun q ↦ q.1.2) f g)
    (a : W ⟶ X) (b : W ⟶ Y) (hab : a ≫ f = b ≫ g) (w : W) : (pb.lift a b hab w).1.2 = b w := by
  have h := typeHom_congr (pb.lift_snd a b hab) w; rwa [types_comp_apply, TypeCat.ofHom_apply] at h

private lemma ofSmallCategory_compGeneralized_apply {D W : Type u} [SmallCategory D]
    (u v : W ⟶ Arrow D)
    (huv : u ≫ (InternalCategory.ofSmallCategory D).tgt =
      v ≫ (InternalCategory.ofSmallCategory D).src)
    (w : W) {x y z : D} (φ : x ⟶ y) (ψ : y ⟶ z)
    (hu : u w = Arrow.mk φ) (hv : v w = Arrow.mk ψ) :
    (InternalCategory.ofSmallCategory D).compGeneralized u v huv w = Arrow.mk (φ ≫ ψ) := by
  rw [InternalCategory.compGeneralized_def, types_comp_apply]
  let q := (InternalCategory.ofSmallCategory D).isPullback.lift u v huv w
  have hq1 : q.1.1 = Arrow.mk φ :=
    (typesPullbackObj_lift_fst_apply (InternalCategory.ofSmallCategory D).isPullback
      u v huv w).trans hu
  have hq2 : q.1.2 = Arrow.mk ψ :=
    (typesPullbackObj_lift_snd_apply (InternalCategory.ofSmallCategory D).isPullback
      u v huv w).trans hv
  change Arrow.mk (q.1.1.hom ≫ eqToHom q.2 ≫ q.1.2.hom) = Arrow.mk (φ ≫ ψ)
  rcases q with ⟨⟨a₁, a₂⟩, hq⟩; dsimp at hq1 hq2 hq ⊢; subst hq1 hq2; simp

private lemma retroLift_apply {C D W : Type u} [SmallCategory C] [SmallCategory D]
    (R : Retrofunctor C D)
    (pb : IsPullback
      (↾fun q : Types.PullbackObj (↾R.obj : C ⟶ D) (InternalCategory.ofSmallCategory D).src ↦ q.1.1)
      (↾fun q ↦ q.1.2) (↾R.obj) (InternalCategory.ofSmallCategory D).src)
    (c : W ⟶ C) (f : W ⟶ Arrow D) (hc : c ≫ ↾R.obj = f ≫ (InternalCategory.ofSmallCategory D).src)
    (w : W) {x y : D} (φ : x ⟶ y) (hf : f w = Arrow.mk φ) (hcw : R.obj (c w) = x) :
    (pb.lift c f hc ≫ ↾fun q ↦ Arrow.mk (R.liftHom q.1.1 (eqToHom q.2 ≫ q.1.2.hom))) w =
      Arrow.mk (R.liftHom (c w) (eqToHom hcw ≫ φ)) := by
  simp only [types_comp_apply, TypeCat.ofHom_apply]
  let q := pb.lift c f hc w
  have hq1 : q.1.1 = c w := typesPullbackObj_lift_fst_apply pb c f hc w
  have hq2 : q.1.2 = Arrow.mk φ := (typesPullbackObj_lift_snd_apply pb c f hc w).trans hf
  change Arrow.mk (R.liftHom q.1.1 (eqToHom q.2 ≫ q.1.2.hom)) = _
  rcases q with ⟨⟨c', a⟩, hq⟩; dsimp at hq1 hq2 hq ⊢; subst hq1 hq2; rfl

/-- Canonical realization of a `Retrofunctor C D` between small categories in `Type u` as an
`InternalRetrofunctor` between `InternalCategory.ofSmallCategory C` and
`InternalCategory.ofSmallCategory D`. -/
@[expose, implicit_reducible]
noncomputable def Retrofunctor.toInternalRetrofunctor {C D : Type u}
    [SmallCategory C] [SmallCategory D] (R : Retrofunctor C D) :
    InternalRetrofunctor (InternalCategory.ofSmallCategory C)
      (InternalCategory.ofSmallCategory D) :=
  let liftP : Types.PullbackObj (↾R.obj : C ⟶ D) (InternalCategory.ofSmallCategory D).src ⟶
      Arrow C := ↾fun q ↦ Arrow.mk (R.liftHom q.1.1 (eqToHom q.2 ≫ q.1.2.hom))
  InternalRetrofunctor.mkOfIsPullback (↾R.obj)
    (↾fun q : Types.PullbackObj (↾R.obj : C ⟶ D) (InternalCategory.ofSmallCategory D).src ↦ q.1.1)
    (↾fun q ↦ q.1.2) (by exact typesPullbackObj_isPullback _ _) liftP rfl
    (by ext q; exact R.liftObj_eq _ _)
    (by
      let pb := typesPullbackObj_isPullback
        (↾R.obj : C ⟶ D) (InternalCategory.ofSmallCategory D).src
      have hid_w : (𝟙 C : C ⟶ C) ≫ ↾R.obj =
          (↾R.obj ≫ (InternalCategory.ofSmallCategory D).idMor) ≫
            (InternalCategory.ofSmallCategory D).src := by
        rw [Category.id_comp, Category.assoc, InternalCategory.id_src]
        exact (Category.comp_id (↾R.obj : C ⟶ D)).symm
      ext (c : C)
      change ((pb.lift (𝟙 C) (↾R.obj ≫ (InternalCategory.ofSmallCategory D).idMor) hid_w ≫ liftP) :
        C ⟶ Arrow C) c = Arrow.mk (𝟙 c)
      exact (retroLift_apply R pb (𝟙 C) (↾R.obj ≫ (InternalCategory.ofSmallCategory D).idMor)
        hid_w c (𝟙 (R.obj c)) rfl rfl).trans
        ((Retrofunctor.liftHom_congr_arrow R c _ (𝟙 (R.obj c)) (by simp)).trans (R.lift_id c)))
    (fun {W} (c : W ⟶ C) (f g : W ⟶ Arrow D) hc hfg ↦ by
      let pb := typesPullbackObj_isPullback
        (↾R.obj : C ⟶ D) (InternalCategory.ofSmallCategory D).src
      ext w; simp only [TypeCat.Fun.toFun_apply]
      obtain ⟨x₁, y₁, φ, hf⟩ := Arrow.mk_surjective (f w)
      obtain ⟨x₂, y₂, ψ, hg⟩ := Arrow.mk_surjective (g w)
      have hc_w : R.obj (c w) = x₁ := by simpa [hf] using typeHom_congr hc w
      have hfg_w : y₁ = x₂ := by simpa [hf, hg] using typeHom_congr hfg w
      subst hfg_w
      have hcompD := ofSmallCategory_compGeneralized_apply f g hfg w φ ψ hf hg
      have hlhs := retroLift_apply R pb c ((InternalCategory.ofSmallCategory D).compGeneralized
        f g hfg) (by rw [InternalCategory.compGeneralized_src, hc]) w (φ ≫ ψ) hcompD hc_w
      have he₁ := retroLift_apply R pb c f hc w φ hf hc_w
      let e₁Map := pb.lift c f hc ≫ liftP
      have he₁_tgt : (e₁Map ≫ (InternalCategory.ofSmallCategory C).tgt) ≫ ↾R.obj =
          g ≫ (InternalCategory.ofSmallCategory D).src := by
        rw [Category.assoc, Category.assoc, show liftP ≫ (InternalCategory.ofSmallCategory C).tgt ≫
          ↾R.obj = (↾fun q ↦ q.1.2) ≫ (InternalCategory.ofSmallCategory D).tgt by
            ext q; exact R.liftObj_eq _ _, pb.lift_snd_assoc, hfg]
      have hcw_tgt : (e₁Map ≫ (InternalCategory.ofSmallCategory C).tgt) w =
          R.liftObj (c w) (eqToHom hc_w ≫ φ) := by change (e₁Map w).right = _; rw [he₁]; rfl
      have he₂ := retroLift_apply R pb (e₁Map ≫ (InternalCategory.ofSmallCategory C).tgt) g he₁_tgt
        w ψ hg (by rw [hcw_tgt]; exact R.liftObj_eq (c w) (eqToHom hc_w ≫ φ))
      let e₂Map := pb.lift (e₁Map ≫ (InternalCategory.ofSmallCategory C).tgt) g he₁_tgt ≫ liftP
      have he₂' : e₂Map w = Arrow.mk (R.liftHom (R.liftObj (c w) (eqToHom hc_w ≫ φ))
          (eqToHom (R.liftObj_eq (c w) (eqToHom hc_w ≫ φ)) ≫ ψ)) := by
        refine he₂.trans ?_
        generalize hcw_eq : (e₁Map ≫ (InternalCategory.ofSmallCategory C).tgt) w = c' at hcw_tgt ⊢
        subst hcw_tgt; rfl
      have he₁₂ : e₁Map ≫ (InternalCategory.ofSmallCategory C).tgt =
          e₂Map ≫ (InternalCategory.ofSmallCategory C).src := by
        symm; rw [Category.assoc, show liftP ≫ (InternalCategory.ofSmallCategory C).src =
          ↾fun q ↦ q.1.1 from rfl, pb.lift_fst]
      have hrhs := ofSmallCategory_compGeneralized_apply e₁Map e₂Map he₁₂ w _ _ he₁ he₂'
      have hmid : Arrow.mk (R.liftHom (c w) (eqToHom hc_w ≫ (φ ≫ ψ))) =
          Arrow.mk (R.liftHom (c w) (eqToHom hc_w ≫ φ) ≫
            R.liftHom (R.liftObj (c w) (eqToHom hc_w ≫ φ))
              (eqToHom (R.liftObj_eq (c w) (eqToHom hc_w ≫ φ)) ≫ ψ)) := by
        rw [← Category.assoc]; exact R.lift_comp (c w) (eqToHom hc_w ≫ φ) ψ
      exact hlhs.trans (hmid.trans hrhs.symm))

@[simp]
lemma Retrofunctor.toInternalRetrofunctor_obj {C D : Type u}
    [SmallCategory C] [SmallCategory D] (R : Retrofunctor C D) :
    R.toInternalRetrofunctor.obj = ↾R.obj := rfl

private lemma arrow_mk_eqToHom_comp_hom {D : Type u} [SmallCategory D] {x y z : D}
    (h : x = y) (g : y ⟶ z) : Arrow.mk (eqToHom h ≫ g) = Arrow.mk g := by subst h; simp

private lemma smallLift_left {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : InternalRetrofunctor (InternalCategory.ofSmallCategory C)
      (InternalCategory.ofSmallCategory D)) (c : C) {d : D} (f : (fun x : D ↦ x) (F.obj c) ⟶ d) :
    ((F.liftGeneralized (↾fun _ : PUnit.{u + 1} ↦ c) (↾fun _ ↦ Arrow.mk f) rfl :
      PUnit.{u + 1} ⟶ Arrow C) PUnit.unit).left = c :=
  typeHom_congr (F.liftGeneralized_src (↾fun _ : PUnit.{u + 1} ↦ c)
    (↾fun _ ↦ Arrow.mk f) rfl) PUnit.unit

private lemma smallLift_right_obj {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : InternalRetrofunctor (InternalCategory.ofSmallCategory C)
      (InternalCategory.ofSmallCategory D)) (c : C) {d : D} (f : (fun x : D ↦ x) (F.obj c) ⟶ d) :
    (fun x : D ↦ x) (F.obj ((F.liftGeneralized (↾fun _ : PUnit.{u + 1} ↦ c)
      (↾fun _ ↦ Arrow.mk f) rfl : PUnit.{u + 1} ⟶ Arrow C) PUnit.unit).right) = d :=
  typeHom_congr (F.liftGeneralized_tgt_obj (↾fun _ : PUnit.{u + 1} ↦ c)
    (↾fun _ ↦ Arrow.mk f) rfl) PUnit.unit

/-- Extract a small-category `Retrofunctor C D` from an `InternalRetrofunctor` between
`InternalCategory.ofSmallCategory C` and `InternalCategory.ofSmallCategory D` in `Type u`. -/
@[expose, implicit_reducible]
noncomputable def InternalRetrofunctor.toRetrofunctor {C D : Type u}
    [SmallCategory C] [SmallCategory D]
    (F : InternalRetrofunctor (InternalCategory.ofSmallCategory C)
      (InternalCategory.ofSmallCategory D)) : Retrofunctor C D where
  obj c := (fun x : D ↦ x) (F.obj c)
  liftObj c {_} f := ((F.liftGeneralized (↾fun _ : PUnit.{u + 1} ↦ c) (↾fun _ ↦ Arrow.mk f) rfl :
    PUnit.{u + 1} ⟶ Arrow C) PUnit.unit).right
  liftHom c {_} f := eqToHom (by exact (smallLift_left F c f).symm) ≫
    ((F.liftGeneralized (↾fun _ : PUnit.{u + 1} ↦ c) (↾fun _ ↦ Arrow.mk f) rfl :
      PUnit.{u + 1} ⟶ Arrow C) PUnit.unit).hom
  liftObj_eq c {_} f := by exact smallLift_right_obj F c f
  lift_id c := by
    exact (arrow_mk_eqToHom_comp (smallLift_left F c (𝟙 _))).trans
      (typeHom_congr (F.liftGeneralized_idMor (↾fun _ : PUnit.{u + 1} ↦ c) rfl) PUnit.unit)
  lift_comp c {_ _} f g := by
    let cMap : PUnit.{u + 1} ⟶ C := ↾fun _ ↦ c
    let fMap : PUnit.{u + 1} ⟶ Arrow D := ↾fun _ ↦ Arrow.mk f
    let gMap : PUnit.{u + 1} ⟶ Arrow D := ↾fun _ ↦ Arrow.mk g
    have hcompD : (InternalCategory.ofSmallCategory D).compGeneralized fMap gMap rfl =
        ↾fun _ : PUnit.{u + 1} ↦ Arrow.mk (f ≫ g) := by
      ext ⟨⟩; exact ofSmallCategory_compGeneralized_apply fMap gMap rfl PUnit.unit f g rfl rfl
    have hc_comp : cMap ≫ F.obj =
        (InternalCategory.ofSmallCategory D).compGeneralized fMap gMap rfl ≫
          (InternalCategory.ofSmallCategory D).src := by
      rw [InternalCategory.compGeneralized_src]; rfl
    have hF :=
      typeHom_congr (F.liftGeneralized_compGeneralized cMap fMap gMap rfl hc_comp) PUnit.unit
    have hlhs : (F.liftGeneralized cMap (↾fun _ ↦ Arrow.mk (f ≫ g)) rfl :
          PUnit.{u + 1} ⟶ Arrow C) PUnit.unit =
        (F.liftGeneralized cMap ((InternalCategory.ofSmallCategory D).compGeneralized fMap gMap rfl)
          hc_comp : PUnit.{u + 1} ⟶ Arrow C) PUnit.unit :=
      typeHom_congr (F.liftGeneralized_congr rfl hcompD.symm) PUnit.unit
    let e₁ : Arrow C := (F.liftGeneralized cMap fMap rfl : PUnit.{u + 1} ⟶ Arrow C) PUnit.unit
    let g' := eqToHom (smallLift_right_obj F c f) ≫ g
    let e₂ : Arrow C := (F.liftGeneralized (↾fun _ : PUnit.{u + 1} ↦ e₁.right)
      (↾fun _ ↦ Arrow.mk g') rfl : PUnit.{u + 1} ⟶ Arrow C) PUnit.unit
    have he₂_eq : (F.liftGeneralized
        (F.liftGeneralized cMap fMap rfl ≫ (InternalCategory.ofSmallCategory C).tgt) gMap
        (by rw [Category.assoc, F.liftGeneralized_tgt_obj]; rfl) : PUnit.{u + 1} ⟶ Arrow C)
        PUnit.unit = e₂ :=
      typeHom_congr (F.liftGeneralized_congr rfl (by
        ext ⟨⟩; exact (arrow_mk_eqToHom_comp_hom (smallLift_right_obj F c f) g).symm)) PUnit.unit
    exact (arrow_mk_eqToHom_comp (smallLift_left F c (f ≫ g))).trans (hlhs.trans (hF.trans
      (ofSmallCategory_compGeneralized_apply _ _ (by rw [F.liftGeneralized_src]) PUnit.unit
        (eqToHom (smallLift_left F c f).symm ≫ e₁.hom)
        (eqToHom (smallLift_left F e₁.right g').symm ≫ e₂.hom)
        (arrow_mk_eqToHom_comp (smallLift_left F c f)).symm
        (he₂_eq.trans (arrow_mk_eqToHom_comp (smallLift_left F e₁.right g')).symm))))

@[simp]
lemma InternalRetrofunctor.toRetrofunctor_obj {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : InternalRetrofunctor (InternalCategory.ofSmallCategory C)
      (InternalCategory.ofSmallCategory D)) (c : C) : F.toRetrofunctor.obj c = F.obj c := rfl

/-- Equivalence between `Retrofunctor C D` and
`InternalRetrofunctor (InternalCategory.ofSmallCategory C) (InternalCategory.ofSmallCategory D)`
for small categories `C, D : Type u`. -/
noncomputable def Retrofunctor.equivInternalRetrofunctor (C D : Type u)
    [SmallCategory C] [SmallCategory D] :
    Retrofunctor C D ≃
      InternalRetrofunctor (InternalCategory.ofSmallCategory C)
        (InternalCategory.ofSmallCategory D) where
  toFun := Retrofunctor.toInternalRetrofunctor
  invFun := InternalRetrofunctor.toRetrofunctor
  left_inv R := Retrofunctor.ext rfl fun c {_} f ↦ by
    let pb := typesPullbackObj_isPullback
      (↾R.obj : C ⟶ D) (InternalCategory.ofSmallCategory D).src
    have heval : (R.toInternalRetrofunctor.liftGeneralized (↾fun _ : PUnit.{u + 1} ↦ c)
          (↾fun _ ↦ Arrow.mk f) rfl : PUnit.{u + 1} ⟶ Arrow C) PUnit.unit =
        Arrow.mk (R.liftHom c f) := by
      dsimp [Retrofunctor.toInternalRetrofunctor]
      rw [InternalRetrofunctor.liftGeneralized_mkOfIsPullback]
      exact (retroLift_apply R pb (↾fun _ : PUnit.{u + 1} ↦ c) (↾fun _ ↦ Arrow.mk f) rfl
        PUnit.unit f rfl rfl).trans (Retrofunctor.liftHom_congr_arrow R c _ f (by simp))
    exact ((arrow_mk_eqToHom_comp (smallLift_left R.toInternalRetrofunctor c f)).trans heval).trans
      (Retrofunctor.liftHom_congr_arrow R c f _ (by simp))
  right_inv F := InternalRetrofunctor.ext rfl fun W (c : W ⟶ C) (g : W ⟶ Arrow D) hc ↦ by
    ext w; simp only [TypeCat.Fun.toFun_apply]
    let pb := typesPullbackObj_isPullback (F.obj : C ⟶ D) (InternalCategory.ofSmallCategory D).src
    obtain ⟨x, y, f, hg⟩ := Arrow.mk_surjective (g w)
    have hcw : F.toRetrofunctor.obj (c w) = x := by simpa [hg] using typeHom_congr hc w
    subst hcw; dsimp [Retrofunctor.toInternalRetrofunctor]
    rw [InternalRetrofunctor.liftGeneralized_mkOfIsPullback]
    refine ((retroLift_apply F.toRetrofunctor pb c g hc w f hg rfl).trans
      (Retrofunctor.liftHom_congr_arrow F.toRetrofunctor (c w) _ f (by simp))).trans
      ((arrow_mk_eqToHom_comp (smallLift_left F (c w) f)).trans ?_)
    exact (typeHom_congr (F.liftGeneralized_congr rfl (by ext ⟨⟩; exact hg.symm)) PUnit.unit).trans
      (typeHom_congr
        (F.precomp_liftGeneralized (↾fun _ : PUnit.{u + 1} ↦ w) c g hc) PUnit.unit).symm

/-- Positive separation witness in `Type`: on `Fin 2` and `Discrete (Fin 2)`, `i ↦ Discrete.mk i`
underlies an internal retrofunctor whose object map is an isomorphism, whereas no internal functor
in that direction has the same object map. -/
theorem exists_internalRetrofunctor_not_underlying_internalFunctor :
    ∃ (E D : InternalCategory Type) (_ : Nontrivial E.obj) (_ : Nontrivial D.obj)
      (F : InternalRetrofunctor E D),
      IsIso F.obj ∧ ¬ ∃ P : InternalFunctor E D, P.obj = F.obj := by
  let R : Retrofunctor (Fin 2) (Discrete (Fin 2)) :=
    { obj := Discrete.mk, liftObj := fun c {_} _ ↦ c, liftHom := fun c {_} _ ↦ 𝟙 c
      liftObj_eq := fun _ ⟨_⟩ f ↦ congrArg Discrete.mk (Discrete.eq_of_hom f)
      lift_id := fun _ ↦ rfl, lift_comp := fun _ {_ _} _ _ ↦ by simp }
  have hiso : IsIso R.toInternalRetrofunctor.obj := by
    rw [R.toInternalRetrofunctor_obj]
    exact ⟨↾fun d : Discrete (Fin 2) ↦ d.as, rfl, by ext ⟨_⟩; rfl⟩
  refine ⟨InternalCategory.ofSmallCategory (Fin 2),
    InternalCategory.ofSmallCategory (Discrete (Fin 2)),
    ⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one⟩,
    ⟨Discrete.mk (0 : Fin 2), Discrete.mk (1 : Fin 2),
      fun h ↦ Fin.zero_ne_one (Discrete.ext_iff.mp h)⟩,
    R.toInternalRetrofunctor, hiso, fun ⟨P, hPobj⟩ ↦ ?_⟩
  let φ : Arrow (Fin 2) := Arrow.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  let ψ : Arrow (Discrete (Fin 2)) := (P.map : Arrow (Fin 2) ⟶ Arrow (Discrete (Fin 2))) φ
  have hsrc : ψ.left = Discrete.mk 0 := by
    have h := typeHom_congr P.map_src φ; rwa [hPobj, R.toInternalRetrofunctor_obj] at h
  have htgt : ψ.right = Discrete.mk 1 := by
    have h := typeHom_congr P.map_tgt φ; rwa [hPobj, R.toInternalRetrofunctor_obj] at h
  exact Fin.zero_ne_one
    (Discrete.ext_iff.mp (hsrc.symm.trans ((Discrete.ext (Discrete.eq_of_hom ψ.hom)).trans htgt)))

/-- Dual negative witness in `Type`: `Discrete.functor (fun x ↦ x) : Discrete (Fin 2) ⥤ Fin 2`
induces an internal functor whose object map is an isomorphism that does not underlie any internal
retrofunctor. -/
theorem exists_internalFunctor_not_underlying_internalRetrofunctor :
    ∃ (E D : InternalCategory Type) (_ : Nontrivial E.obj) (_ : Nontrivial D.obj)
      (P : InternalFunctor E D),
      IsIso P.obj ∧ ¬ ∃ F : InternalRetrofunctor E D, F.obj = P.obj := by
  let J : Discrete (Fin 2) ⥤ Fin 2 := Discrete.functor fun x ↦ x
  have hiso : IsIso (InternalFunctor.ofFunctor J).obj :=
    ⟨(↾Discrete.mk : Fin 2 ⟶ Discrete (Fin 2)), by ext ⟨_⟩; rfl, rfl⟩
  refine ⟨InternalCategory.ofSmallCategory (Discrete (Fin 2)),
    InternalCategory.ofSmallCategory (Fin 2),
    ⟨Discrete.mk (0 : Fin 2), Discrete.mk (1 : Fin 2),
      fun h ↦ Fin.zero_ne_one (Discrete.ext_iff.mp h)⟩,
    ⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one⟩, InternalFunctor.ofFunctor J, hiso,
    fun ⟨F, hFobj⟩ ↦ ?_⟩
  let R := F.toRetrofunctor
  have hR0 : R.obj (Discrete.mk 0) = 0 := by
    simpa [R, J] using typeHom_congr hFobj (Discrete.mk (0 : Fin 2))
  let f : R.obj (Discrete.mk 0) ⟶ (1 : Fin 2) :=
    eqToHom hR0 ≫ homOfLE (by decide : (0 : Fin 2) ≤ 1)
  have hc' : Discrete.mk 0 = R.liftObj (Discrete.mk 0) f :=
    Discrete.ext (Discrete.eq_of_hom (R.liftHom (Discrete.mk 0) f))
  exact Fin.zero_ne_one (hR0.symm.trans ((congrArg R.obj hc').trans (R.liftObj_eq _ f)))

end SmallCategoriesAndWitnesses

end PaperLib.CategoryTheory
