module

public import Mathlib.CategoryTheory.Limits.Types.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Monoidal Optics, Coend Universal Property, Context Plugging, and Duality

Given a monoidal category `M` acting on the left on categories `C` and `D`, a *monoidal optic*
`Optic M S T A B` with outer boundary `(S, T) ∈ C × D` and inner focus `(A, B) ∈ C × D` consists of
a residual context object `m : M`, a forward decomposition morphism `l : S ⟶ m ⊙ₗ A` in `C`, and a
backward reconstruction morphism `r : m ⊙ₗ B ⟶ T` in `D`, modulo the sliding equivalence relation
identifying `(m', l ≫ f ⊵ₗ A, r')` with `(m, l, f ⊵ₗ B ≫ r')` along every residual morphism
`f : m ⟶ m'` in `M`.

This module develops the foundational categorical calculus of monoidal optics at full universe
generality:

1. **Concrete representatives and sliding quotient**: `OpticRep`, `OpticSlide`, `Optic`, the
   constructor `Optic.mk`, the sliding law `Optic.slide`, isomorphism congruence `Optic.congr_iso`,
   induction principles `Optic.ind` and `Optic.ind₂`, and the universal eliminator `Optic.lift`.
2. **Coend realization and universal cowedge**: the hom-product bifunctor `opticDiagram`, the
   universal cowedge `opticCowedge` with colimit witness `opticCowedgeIsColimit`, and the explicit
   equivalence `opticEquivCoend` with `Limits.Types.coend`.
3. **Category of optics, adapter-focus factorization, and context plugging**: identity and
   sequential composition (`Optic.id`, `Optic.comp`), the category `OpticCat M C D`, pure boundary
   reindexing (`Optic.adapter`, `OpticCat.adapterFunctor`) and pure context focusing
   (`Optic.focus`), the canonical factorization `mk m l r = comp (adapter M l r) (focus m A B)` with
   unital and monoidal focus laws, and homogeneous hole evaluation `Optic.plug` turning optics into
   hom-set transformers `plug (comp p q) h = plug p (plug q h)`.
4. **Linear functoriality, change of acting base, and opposite duality**: functoriality along
   oplax/lax left-linear pairs (`Optic.mapLinear`, `OpticCat.mapLinearFunctor`), pullback of left
   actions along strong monoidal functors (`MonoidalLeftAction.comapLeftAction`) and residual base
   change (`Optic.mapBase`, `OpticCat.mapBaseFunctor`), and opposite-category optic duality
   (`Optic.dualEquiv`, `OpticCat.dualEquivalence`).

## Main declarations

- `PaperLib.CategoryTheory.OpticRep`, `PaperLib.CategoryTheory.OpticSlide`,
  `PaperLib.CategoryTheory.Optic`, `PaperLib.CategoryTheory.Optic.mk`,
  `PaperLib.CategoryTheory.Optic.slide`, `PaperLib.CategoryTheory.Optic.lift`:
  concrete optic representatives, sliding relation, quotient carrier, and universal eliminator.
- `PaperLib.CategoryTheory.opticDiagram`, `PaperLib.CategoryTheory.opticCowedge`,
  `PaperLib.CategoryTheory.opticCowedgeIsColimit`, `PaperLib.CategoryTheory.opticEquivCoend`:
  universal coend realization of `Optic M S T A B` in `Type (max (max v₁ v₂) uₘ)`.
- `PaperLib.CategoryTheory.Optic.id`, `PaperLib.CategoryTheory.Optic.comp`,
  `PaperLib.CategoryTheory.OpticCat`, `PaperLib.CategoryTheory.Optic.adapter`,
  `PaperLib.CategoryTheory.OpticCat.adapterFunctor`, `PaperLib.CategoryTheory.Optic.focus`,
  `PaperLib.CategoryTheory.Optic.mk_eq_adapter_comp_focus`,
  `PaperLib.CategoryTheory.Optic.plug`:
  category of optics, canonical adapter-focus factorization, and homogeneous hole evaluation.
- `PaperLib.CategoryTheory.Optic.mapLinear`,
  `PaperLib.CategoryTheory.OpticCat.mapLinearFunctor`,
  `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction.comapLeftAction`,
  `PaperLib.CategoryTheory.Optic.mapBase`, `PaperLib.CategoryTheory.OpticCat.mapBaseFunctor`,
  `PaperLib.CategoryTheory.Optic.dualEquiv`,
  `PaperLib.CategoryTheory.OpticCat.dualEquivalence`:
  oplax/lax linear functoriality, monoidal base change, and opposite-category duality.

## References

- M. Riley, *Categories of Optics*, 2018, `doi:10.48550/arxiv.1809.00738`.
- B. Clarke, D. Elkins, J. Gibbons, F. Loregian, B. Milewski, E. Pillmore, and M. Román,
  *Profunctor Optics, a Categorical Update*, Compositionality 6 (2024),
  `doi:10.32408/compositionality-6-1`.
- C. Pastro and R. Street, *Doubles for monoidal categories*, Theory Appl. Categ. (2008),
  `doi:10.70930/tac/87sl7nfs`.
- S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  `doi:10.1007/978-1-4612-9839-7`.
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, `ISBN 0-486-80903-X`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe vₘ uₘ vₙ uₙ v₁ u₁ v₂ u₂ v₁' u₁' v₂' u₂'

/-! ### Concrete Optic Representatives and Sliding Quotient -/

/-- A concrete representative of a monoidal optic for a monoidal category `M` acting on the left on
categories `C` and `D`, consisting of a residual object `residual : M`, a forward decomposition
morphism `left : S ⟶ residual ⊙ₗ A` in `C`, and a backward reconstruction morphism
`right : residual ⊙ₗ B ⟶ T` in `D`. -/
structure OpticRep (M : Type uₘ) {C : Type u₁} {D : Type u₂}
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalLeftAction M C] [MonoidalLeftAction M D]
    (S : C) (T : D) (A : C) (B : D) : Type (max uₘ v₁ v₂) where
  /-- The residual context object in `M`. -/
  residual : M
  /-- The forward decomposition leg `S ⟶ residual ⊙ₗ A` in `C`. -/
  left : S ⟶ residual ⊙ₗ A
  /-- The backward reconstruction leg `residual ⊙ₗ B ⟶ T` in `D`. -/
  right : residual ⊙ₗ B ⟶ T

/-- The elementary sliding relation on concrete optic representatives `OpticRep M S T A B`,
identifying `⟨m', l ≫ f ⊵ₗ A, r'⟩` with `⟨m, l, f ⊵ₗ B ≫ r'⟩` along any morphism `f : m ⟶ m'` in
`M`. -/
inductive OpticSlide {M : Type uₘ} {C : Type u₁} {D : Type u₂}
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalLeftAction M C] [MonoidalLeftAction M D]
    {S A : C} {T B : D} : OpticRep M S T A B → OpticRep M S T A B → Prop where
  /-- Slide a residual morphism `f : m ⟶ m'` from the forward leg to the backward leg. -/
  | slide {m m' : M} (f : m ⟶ m') (l : S ⟶ m ⊙ₗ A) (r' : m' ⊙ₗ B ⟶ T) :
      OpticSlide ⟨m', l ≫ f ⊵ₗ A, r'⟩ ⟨m, l, f ⊵ₗ B ≫ r'⟩

/-- A monoidal optic `Optic M S T A B` with outer boundary `(S, T) ∈ C × D` and inner focus
`(A, B) ∈ C × D` for left `M`-actions on `C` and `D`, defined as the quotient of
`OpticRep M S T A B` by the sliding relation `OpticSlide`. -/
@[expose] def Optic (M : Type uₘ) {C : Type u₁} {D : Type u₂}
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalLeftAction M C] [MonoidalLeftAction M D]
    (S : C) (T : D) (A : C) (B : D) : Type (max uₘ v₁ v₂) :=
  Quot (OpticSlide (M := M) (S := S) (T := T) (A := A) (B := B))

/-- Definitional unfolding of `Optic M S T A B` as the quotient by `OpticSlide`. -/
lemma Optic_def (M : Type uₘ) {C : Type u₁} {D : Type u₂}
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalLeftAction M C] [MonoidalLeftAction M D]
    (S : C) (T : D) (A : C) (B : D) :
    Optic M S T A B = Quot (OpticSlide (M := M) (S := S) (T := T) (A := A) (B := B)) :=
  rfl

section OpticQuotient

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

/-- Construct a monoidal optic in `Optic M S T A B` from a residual object `m : M`, a forward leg
`l : S ⟶ m ⊙ₗ A`, and a backward leg `r : m ⊙ₗ B ⟶ T`. -/
@[expose] def Optic.mk {S A : C} {T B : D} (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    Optic M S T A B :=
  Quot.mk _ ⟨m, l, r⟩

/-- Definitional unfolding of `Optic.mk m l r`. -/
lemma Optic.mk_def {S A : C} {T B : D} (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    Optic.mk m l r = Quot.mk (OpticSlide (M := M) (S := S) (T := T) (A := A) (B := B))
      ⟨m, l, r⟩ :=
  rfl

/-- The fundamental sliding equation in `Optic M S T A B`: a residual morphism `f : m ⟶ m'` slides
from the forward leg `l ≫ f ⊵ₗ A` across the coend to `f ⊵ₗ B ≫ r'`. -/
lemma Optic.slide {S A : C} {T B : D} {m m' : M} (f : m ⟶ m')
    (l : S ⟶ m ⊙ₗ A) (r' : m' ⊙ₗ B ⟶ T) :
    Optic.mk m' (l ≫ f ⊵ₗ A) r' = Optic.mk m l (f ⊵ₗ B ≫ r') :=
  Quot.sound (OpticSlide.slide f l r')

/-- Reindexing the residual object of `Optic.mk m l r` along an isomorphism `e : m ≅ m'` in `M`
produces the same monoidal optic. -/
lemma Optic.congr_iso {S A : C} {T B : D} {m m' : M} (e : m ≅ m')
    (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    Optic.mk m l r = Optic.mk m' (l ≫ e.hom ⊵ₗ A) (e.inv ⊵ₗ B ≫ r) := by
  simpa using (Optic.slide e.hom l (e.inv ⊵ₗ B ≫ r)).symm

/-- Quotient induction principle for `Optic M S T A B`. -/
@[elab_as_elim]
theorem Optic.ind {S A : C} {T B : D} {P : Optic M S T A B → Prop}
    (h : ∀ (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T), P (Optic.mk m l r))
    (p : Optic M S T A B) : P p := by
  rcases p with ⟨⟨m, l, r⟩⟩
  exact h m l r

/-- Simultaneous quotient induction principle for two composable or parallel monoidal optics. -/
@[elab_as_elim]
theorem Optic.ind₂ {S₁ A₁ : C} {T₁ B₁ : D} {S₂ A₂ : C} {T₂ B₂ : D}
    {P : Optic M S₁ T₁ A₁ B₁ → Optic M S₂ T₂ A₂ B₂ → Prop}
    (h : ∀ (m₁ : M) (l₁ : S₁ ⟶ m₁ ⊙ₗ A₁) (r₁ : m₁ ⊙ₗ B₁ ⟶ T₁)
      (m₂ : M) (l₂ : S₂ ⟶ m₂ ⊙ₗ A₂) (r₂ : m₂ ⊙ₗ B₂ ⟶ T₂),
      P (Optic.mk m₁ l₁ r₁) (Optic.mk m₂ l₂ r₂))
    (p : Optic M S₁ T₁ A₁ B₁) (q : Optic M S₂ T₂ A₂ B₂) : P p q := by
  induction p using Optic.ind with | _ m₁ l₁ r₁ =>
  induction q using Optic.ind with | _ m₂ l₂ r₂ =>
  exact h m₁ l₁ r₁ m₂ l₂ r₂

/-- Universal eliminator out of `Optic M S T A B`: a family of operations
`F m : (S ⟶ m ⊙ₗ A) → (m ⊙ₗ B ⟶ T) → α` invariant under sliding descends uniquely to
`Optic M S T A B → α`. -/
@[expose] def Optic.lift {S A : C} {T B : D} {α : Sort*}
    (F : ∀ m : M, (S ⟶ m ⊙ₗ A) → (m ⊙ₗ B ⟶ T) → α)
    (hF : ∀ {m m' : M} (f : m ⟶ m') (l : S ⟶ m ⊙ₗ A) (r' : m' ⊙ₗ B ⟶ T),
      F m' (l ≫ f ⊵ₗ A) r' = F m l (f ⊵ₗ B ≫ r')) :
    Optic M S T A B → α :=
  Quot.lift (fun rep ↦ F rep.residual rep.left rep.right) fun _ _ h ↦ by
    cases h with
    | slide f l r' => exact hF f l r'

/-- Definitional unfolding of `Optic.lift F hF`. -/
lemma Optic.lift_def {S A : C} {T B : D} {α : Sort*}
    (F : ∀ m : M, (S ⟶ m ⊙ₗ A) → (m ⊙ₗ B ⟶ T) → α)
    (hF : ∀ {m m' : M} (f : m ⟶ m') (l : S ⟶ m ⊙ₗ A) (r' : m' ⊙ₗ B ⟶ T),
      F m' (l ≫ f ⊵ₗ A) r' = F m l (f ⊵ₗ B ≫ r'))
    (p : Optic M S T A B) :
    Optic.lift F hF p =
      Quot.lift (fun rep : OpticRep M S T A B ↦ F rep.residual rep.left rep.right)
        (fun _ _ h ↦ by cases h with | slide f l r' => exact hF f l r') p :=
  rfl

/-- Computation rule for `Optic.lift` on a representative `Optic.mk m l r`. -/
@[simp, grind =]
lemma Optic.lift_mk {S A : C} {T B : D} {α : Sort*}
    (F : ∀ m : M, (S ⟶ m ⊙ₗ A) → (m ⊙ₗ B ⟶ T) → α)
    (hF : ∀ {m m' : M} (f : m ⟶ m') (l : S ⟶ m ⊙ₗ A) (r' : m' ⊙ₗ B ⟶ T),
      F m' (l ≫ f ⊵ₗ A) r' = F m l (f ⊵ₗ B ≫ r'))
    (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    Optic.lift F hF (Optic.mk m l r) = F m l r :=
  rfl

/-- Functions out of `Optic M S T A B` are uniquely determined by their values on representatives
`Optic.mk m l r`. -/
lemma Optic.hom_ext {S A : C} {T B : D} {α : Sort*}
    {g₁ g₂ : Optic M S T A B → α}
    (h : ∀ (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T),
      g₁ (Optic.mk m l r) = g₂ (Optic.mk m l r)) :
    g₁ = g₂ := by
  funext p
  induction p using Optic.ind with
  | _ m l r => exact h m l r

end OpticQuotient

/-! ### Coend Realization and Universal Cowedge -/

section CoendRealization

variable (M : Type uₘ) {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

/-- The hom-product bifunctor `Mᵒᵖ ⥤ M ⥤ Type (max (max v₁ v₂) uₘ)` sending `(op m₁, m₂)` to
`ULift.{uₘ} ((S ⟶ m₂ ⊙ₗ A) × (m₁ ⊙ₗ B ⟶ T))`, whose coend realizes `Optic M S T A B`. -/
@[expose] def opticDiagram (S : C) (T : D) (A : C) (B : D) :
    Mᵒᵖ ⥤ M ⥤ Type (max (max v₁ v₂) uₘ) where
  obj m₁ :=
    { obj m₂ := ULift.{uₘ} ((S ⟶ m₂ ⊙ₗ A) × (unop m₁ ⊙ₗ B ⟶ T))
      map {m₂ m₂'} f := TypeCat.ofHom fun x ↦ ⟨(x.down.1 ≫ f ⊵ₗ A, x.down.2)⟩
      map_id m₂ := by ext x <;> simp
      map_comp {m₂ m₂' m₂''} f g := by ext x <;> simp }
  map {m₁ m₁'} f :=
    { app m₂ := TypeCat.ofHom fun x ↦ ⟨(x.down.1, f.unop ⊵ₗ B ≫ x.down.2)⟩
      naturality {m₂ m₂'} g := by ext x <;> simp }
  map_id m₁ := by ext m₂ x <;> simp
  map_comp {m₁ m₁' m₁''} f g := by ext m₂ x <;> simp

/-- Definitional unfolding of `opticDiagram M S T A B`. -/
lemma opticDiagram_def (S : C) (T : D) (A : C) (B : D) :
    opticDiagram M S T A B =
      { obj m₁ :=
          { obj m₂ := ULift.{uₘ} ((S ⟶ m₂ ⊙ₗ A) × (unop m₁ ⊙ₗ B ⟶ T))
            map {m₂ m₂'} f := TypeCat.ofHom fun x ↦ ⟨(x.down.1 ≫ f ⊵ₗ A, x.down.2)⟩
            map_id m₂ := by ext x <;> simp
            map_comp {m₂ m₂' m₂''} f g := by ext x <;> simp }
        map {m₁ m₁'} f :=
          { app m₂ := TypeCat.ofHom fun x ↦ ⟨(x.down.1, f.unop ⊵ₗ B ≫ x.down.2)⟩
            naturality {m₂ m₂'} g := by ext x <;> simp }
        map_id m₁ := by ext m₂ x <;> simp
        map_comp {m₁ m₁' m₁''} f g := by ext m₂ x <;> simp } :=
  rfl

/-- Object evaluation of `opticDiagram M S T A B` at `(m₁, m₂)`. -/
@[simp, grind =]
lemma opticDiagram_obj_obj (S : C) (T : D) (A : C) (B : D) (m₁ : Mᵒᵖ) (m₂ : M) :
    ((opticDiagram M S T A B).obj m₁).obj m₂ =
      ULift.{uₘ, max v₁ v₂} ((S ⟶ m₂ ⊙ₗ A) × (unop m₁ ⊙ₗ B ⟶ T)) :=
  rfl

/-- Covariant morphism action of `opticDiagram M S T A B` in the second residual variable. -/
@[simp, grind =]
lemma opticDiagram_obj_map (S : C) (T : D) (A : C) (B : D) (m₁ : Mᵒᵖ)
    {m₂ m₂' : M} (f : m₂ ⟶ m₂') :
    ((opticDiagram M S T A B).obj m₁).map f =
      TypeCat.ofHom (fun x : ULift.{uₘ} ((S ⟶ m₂ ⊙ₗ A) × (unop m₁ ⊙ₗ B ⟶ T)) ↦
        (⟨(x.down.1 ≫ f ⊵ₗ A, x.down.2)⟩ :
          ULift.{uₘ} ((S ⟶ m₂' ⊙ₗ A) × (unop m₁ ⊙ₗ B ⟶ T)))) :=
  rfl

/-- Contravariant morphism action of `opticDiagram M S T A B` in the first residual variable. -/
@[simp, grind =]
lemma opticDiagram_map_app (S : C) (T : D) (A : C) (B : D)
    {m₁ m₁' : Mᵒᵖ} (f : m₁ ⟶ m₁') (m₂ : M) :
    ((opticDiagram M S T A B).map f).app m₂ =
      TypeCat.ofHom (fun x : ULift.{uₘ} ((S ⟶ m₂ ⊙ₗ A) × (unop m₁ ⊙ₗ B ⟶ T)) ↦
        (⟨(x.down.1, f.unop ⊵ₗ B ≫ x.down.2)⟩ :
          ULift.{uₘ} ((S ⟶ m₂ ⊙ₗ A) × (unop m₁' ⊙ₗ B ⟶ T)))) :=
  rfl

/-- The canonical cowedge on `opticDiagram M S T A B` with point `Optic M S T A B`, sending
`⟨(l, r)⟩` at `m : M` to `Optic.mk m l r`. -/
@[expose] def opticCowedge (S : C) (T : D) (A : C) (B : D) :
    Limits.Cowedge (opticDiagram.{vₘ, uₘ, v₁, u₁, v₂, u₂} M S T A B) :=
  Limits.Cowedge.mk (Optic M S T A B)
    (fun m ↦ TypeCat.ofHom
      (fun x : ULift.{uₘ} ((S ⟶ m ⊙ₗ A) × (m ⊙ₗ B ⟶ T)) ↦
        Optic.mk m x.down.1 x.down.2))
    (fun {m m'} f ↦ by
      ext (x : ULift.{uₘ} ((S ⟶ m ⊙ₗ A) × (m' ⊙ₗ B ⟶ T)))
      exact (Optic.slide f x.down.1 x.down.2).symm)

/-- Definitional unfolding of `opticCowedge M S T A B`. -/
lemma opticCowedge_def (S : C) (T : D) (A : C) (B : D) :
    opticCowedge M S T A B =
      Limits.Cowedge.mk (Optic M S T A B)
        (fun m ↦ TypeCat.ofHom
          (fun x : ULift.{uₘ} ((S ⟶ m ⊙ₗ A) × (m ⊙ₗ B ⟶ T)) ↦
            Optic.mk m x.down.1 x.down.2))
        (fun {m m'} f ↦ by
          ext (x : ULift.{uₘ} ((S ⟶ m ⊙ₗ A) × (m' ⊙ₗ B ⟶ T)))
          exact (Optic.slide f x.down.1 x.down.2).symm) :=
  rfl

/-- The point of `opticCowedge M S T A B` is `Optic M S T A B`. -/
@[simp, grind =]
lemma opticCowedge_pt (S : C) (T : D) (A : C) (B : D) :
    (opticCowedge.{vₘ, uₘ, v₁, u₁, v₂, u₂} M S T A B).pt = Optic M S T A B :=
  rfl

/-- The `m`-component projection of `opticCowedge M S T A B` sends `⟨(l, r)⟩` to
`Optic.mk m l r`. -/
@[simp, grind =]
lemma opticCowedge_π (S : C) (T : D) (A : C) (B : D) (m : M) :
    (opticCowedge.{vₘ, uₘ, v₁, u₁, v₂, u₂} M S T A B).π m =
      TypeCat.ofHom
        (fun x : ULift.{uₘ} ((S ⟶ m ⊙ₗ A) × (m ⊙ₗ B ⟶ T)) ↦
          Optic.mk m x.down.1 x.down.2) :=
  rfl

/-- `opticCowedge M S T A B` exhibits `Optic M S T A B` as a colimiting cowedge (coend) of
`opticDiagram M S T A B`. -/
@[expose] def opticCowedgeIsColimit (S : C) (T : D) (A : C) (B : D) :
    Limits.IsColimit (opticCowedge M S T A B) where
  desc s := TypeCat.ofHom <| Optic.lift
    (fun m l r ↦ Limits.Multicofork.π s m (ULift.up (l, r)))
    (fun f l r' ↦ by
      symm
      let x : ((opticDiagram M S T A B).obj (op _)).obj _ := ULift.up (l, r')
      exact congr($(Limits.Cowedge.condition s f) x))
  fac s := by rintro (_ | _) <;> cat_disch
  uniq s m h := by
    ext (p : Optic M S T A B)
    induction p using Optic.ind with
    | _ res l r =>
      let x : ((opticDiagram M S T A B).obj (op res)).obj res := ULift.up (l, r)
      exact congr($(h (.right res)) x)

/-- Explicit equivalence between `Optic M S T A B` and the explicit `Type`-valued coend
`Limits.Types.coend (opticDiagram M S T A B)`. -/
@[expose, simps]
def opticEquivCoend (S : C) (T : D) (A : C) (B : D) :
    Optic M S T A B ≃
      Limits.Types.coend.{max v₁ v₂, vₘ, uₘ}
        (opticDiagram.{vₘ, uₘ, v₁, u₁, v₂, u₂} M S T A B) where
  toFun := Optic.lift
    (fun m l r ↦ Quot.mk _ ⟨m, ULift.up (l, r)⟩)
    (fun f l r' ↦
      (Quot.sound (Limits.Types.coendRel.mk
        (F := opticDiagram M S T A B) f (ULift.up (l, r')))).symm)
  invFun := Quot.lift
    (fun p ↦ Optic.mk p.1 p.2.down.1 p.2.down.2)
    (fun _ _ h ↦ by
      cases h with
      | mk f x => exact (Optic.slide f x.down.1 x.down.2).symm)
  left_inv p := by induction p using Optic.ind with | _ m l r => rfl
  right_inv q := by rcases q with ⟨⟨m, ⟨l, r⟩⟩⟩; rfl

/-- Evaluation of `opticEquivCoend M S T A B` on a representative `Optic.mk m l r`. -/
@[simp, grind =]
lemma opticEquivCoend_mk (S : C) (T : D) (A : C) (B : D)
    (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    opticEquivCoend.{vₘ, uₘ, v₁, u₁, v₂, u₂} M S T A B (Optic.mk m l r) =
      Quot.mk (Limits.Types.coendRel (opticDiagram M S T A B)) ⟨m, ULift.up (l, r)⟩ :=
  rfl

end CoendRealization

/-! ### Category `OpticCat`, Adapter-Focus Factorization, and Hole Plugging -/

section CompositionAndFactorization

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

variable (M) in
/-- The identity optic in `Optic M A B A B`, with residual `𝟙_ M` and unitor legs `(λₗ A).inv` and
`(λₗ B).hom`. -/
@[expose] def Optic.id (A : C) (B : D) : Optic M A B A B :=
  Optic.mk (𝟙_ M) (λₗ A).inv (λₗ B).hom

variable (M) in
/-- Definitional unfolding of `Optic.id M A B`. -/
lemma Optic.id_def (A : C) (B : D) :
    Optic.id M A B = Optic.mk (𝟙_ M) (λₗ A).inv (λₗ B).hom :=
  rfl

/-- Sequential composition of monoidal optics `p : Optic M S T X Y` and `q : Optic M X Y A B`,
tensoring residuals `m ⊗ n` and nesting the decomposition and reconstruction legs via the action
associators `(αₗ m n A).inv` and `(αₗ m n B).hom`. -/
@[expose] def Optic.comp {S X A : C} {T Y B : D}
    (p : Optic M S T X Y) (q : Optic M X Y A B) : Optic M S T A B :=
  Optic.lift
    (fun m l₁ r₁ ↦ Optic.lift
      (fun n l₂ r₂ ↦
        Optic.mk (m ⊗ n) (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv) ((αₗ m n B).hom ≫ (m ⊴ₗ r₂) ≫ r₁))
      (fun {n n'} g l₂ r₂' ↦ by
        have hslide := Optic.slide (m ◁ g) (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv)
          ((αₗ m n' B).hom ≫ (m ⊴ₗ r₂') ≫ r₁)
        have hl : (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv) ≫ (m ◁ g) ⊵ₗ A =
            l₁ ≫ (m ⊴ₗ (l₂ ≫ g ⊵ₗ A)) ≫ (αₗ m n' A).inv := by simp
        have hr : (m ◁ g) ⊵ₗ B ≫ (αₗ m n' B).hom ≫ (m ⊴ₗ r₂') ≫ r₁ =
            (αₗ m n B).hom ≫ (m ⊴ₗ (g ⊵ₗ B ≫ r₂')) ≫ r₁ := by simp
        rw [hl, hr] at hslide
        exact hslide)
      q)
    (fun {m m'} f l₁ r₁' ↦ by
      induction q using Optic.ind with
      | _ n l₂ r₂ =>
        dsimp only [Optic.lift_mk]
        have hslide := Optic.slide (f ▷ n) (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv)
          ((αₗ m' n B).hom ≫ (m' ⊴ₗ r₂) ≫ r₁')
        have hl : (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv) ≫ (f ▷ n) ⊵ₗ A =
            (l₁ ≫ f ⊵ₗ X) ≫ (m' ⊴ₗ l₂) ≫ (αₗ m' n A).inv := by
          simp only [Category.assoc, whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
          rw [action_exchange_assoc]
        have hr : (f ▷ n) ⊵ₗ B ≫ (αₗ m' n B).hom ≫ (m' ⊴ₗ r₂) ≫ r₁' =
            (αₗ m n B).hom ≫ (m ⊴ₗ r₂) ≫ (f ⊵ₗ Y ≫ r₁') := by
          rw [whiskerRight_actionHomLeft]
          simp only [Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc]
        rw [hl, hr] at hslide
        exact hslide)
    p

/-- Definitional unfolding of `Optic.comp p q` on arbitrary optics via `Optic.lift`. -/
lemma Optic.comp_def {S X A : C} {T Y B : D}
    (p : Optic M S T X Y) (q : Optic M X Y A B) :
    Optic.comp p q =
      Optic.lift
        (fun m l₁ r₁ ↦ Optic.lift
          (fun n l₂ r₂ ↦
            Optic.mk (m ⊗ n) (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv)
              ((αₗ m n B).hom ≫ (m ⊴ₗ r₂) ≫ r₁))
          (fun {n n'} g l₂ r₂' ↦ by
            have hslide := Optic.slide (m ◁ g) (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv)
              ((αₗ m n' B).hom ≫ (m ⊴ₗ r₂') ≫ r₁)
            have hl : (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv) ≫ (m ◁ g) ⊵ₗ A =
                l₁ ≫ (m ⊴ₗ (l₂ ≫ g ⊵ₗ A)) ≫ (αₗ m n' A).inv := by simp
            have hr : (m ◁ g) ⊵ₗ B ≫ (αₗ m n' B).hom ≫ (m ⊴ₗ r₂') ≫ r₁ =
                (αₗ m n B).hom ≫ (m ⊴ₗ (g ⊵ₗ B ≫ r₂')) ≫ r₁ := by simp
            rw [hl, hr] at hslide
            exact hslide)
          q)
        (fun {m m'} f l₁ r₁' ↦ by
          induction q using Optic.ind with
          | _ n l₂ r₂ =>
            dsimp only [Optic.lift_mk]
            have hslide := Optic.slide (f ▷ n) (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv)
              ((αₗ m' n B).hom ≫ (m' ⊴ₗ r₂) ≫ r₁')
            have hl : (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv) ≫ (f ▷ n) ⊵ₗ A =
                (l₁ ≫ f ⊵ₗ X) ≫ (m' ⊴ₗ l₂) ≫ (αₗ m' n A).inv := by
              simp only [Category.assoc, whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
              rw [action_exchange_assoc]
            have hr : (f ▷ n) ⊵ₗ B ≫ (αₗ m' n B).hom ≫ (m' ⊴ₗ r₂) ≫ r₁' =
                (αₗ m n B).hom ≫ (m ⊴ₗ r₂) ≫ (f ⊵ₗ Y ≫ r₁') := by
              rw [whiskerRight_actionHomLeft]
              simp only [Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc]
            rw [hl, hr] at hslide
            exact hslide)
        p :=
  rfl

/-- Sequential composition of two concrete optic representatives. -/
@[simp, grind =]
lemma Optic.comp_mk {S X A : C} {T Y B : D}
    (m : M) (l₁ : S ⟶ m ⊙ₗ X) (r₁ : m ⊙ₗ Y ⟶ T)
    (n : M) (l₂ : X ⟶ n ⊙ₗ A) (r₂ : n ⊙ₗ B ⟶ Y) :
    Optic.comp (Optic.mk m l₁ r₁) (Optic.mk n l₂ r₂) =
      Optic.mk (m ⊗ n) (l₁ ≫ (m ⊴ₗ l₂) ≫ (αₗ m n A).inv)
        ((αₗ m n B).hom ≫ (m ⊴ₗ r₂) ≫ r₁) :=
  rfl

private lemma leftUnitor_inv_comp_actionAssocIso_hom (m : M) (B : D) :
    (λ_ m).inv ⊵ₗ B ≫ (αₗ (𝟙_ M) m B).hom = (λₗ (m ⊙ₗ B)).inv := by
  rw [← cancel_epi ((λ_ m).hom ⊵ₗ B), hom_inv_actionHomLeft_assoc,
    leftUnitor_actionHom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Left unitality of sequential optic composition. -/
@[simp]
lemma Optic.id_comp {S A : C} {T B : D} (p : Optic M S T A B) :
    Optic.comp (Optic.id M S T) p = p := by
  induction p using Optic.ind with
  | _ m l r =>
    simp only [Optic.id, Optic.comp_mk]
    rw [Optic.congr_iso (λ_ m) ((λₗ S).inv ≫ (𝟙_ M ⊴ₗ l) ≫ (αₗ (𝟙_ M) m A).inv)
      ((αₗ (𝟙_ M) m B).hom ≫ (𝟙_ M ⊴ₗ r) ≫ (λₗ T).hom)]
    congr 1
    · simp
    · simp [reassoc_of% leftUnitor_inv_comp_actionAssocIso_hom m B]

/-- Right unitality of sequential optic composition. -/
@[simp]
lemma Optic.comp_id {S A : C} {T B : D} (p : Optic M S T A B) :
    Optic.comp p (Optic.id M A B) = p := by
  induction p using Optic.ind with
  | _ m l r =>
    simp only [Optic.id, Optic.comp_mk]
    rw [Optic.congr_iso (ρ_ m) (l ≫ (m ⊴ₗ (λₗ A).inv) ≫ (αₗ m (𝟙_ M) A).inv)
      ((αₗ m (𝟙_ M) B).hom ≫ (m ⊴ₗ (λₗ B).hom) ≫ r)]
    congr 1
    · simp
    · have hinv : (ρ_ m).inv ⊵ₗ B ≫ (αₗ m (𝟙_ M) B).hom ≫ m ⊴ₗ (λₗ B).hom = 𝟙 (m ⊙ₗ B) := by
        rw [← cancel_epi ((ρ_ m).hom ⊵ₗ B), hom_inv_actionHomLeft_assoc,
          rightUnitor_actionHom, Category.comp_id]
      simp [reassoc_of% hinv]

/-- Associativity of sequential optic composition. -/
lemma Optic.comp_assoc {S X U A : C} {T Y V B : D}
    (p : Optic M S T X Y) (q : Optic M X Y U V) (w : Optic M U V A B) :
    Optic.comp (Optic.comp p q) w = Optic.comp p (Optic.comp q w) := by
  induction p using Optic.ind with | _ m₁ l₁ r₁ =>
  induction q using Optic.ind with | _ m₂ l₂ r₂ =>
  induction w using Optic.ind with | _ m₃ l₃ r₃ =>
  simp only [Optic.comp_mk]
  rw [Optic.congr_iso (α_ m₁ m₂ m₃)
    ((l₁ ≫ m₁ ⊴ₗ l₂ ≫ (αₗ m₁ m₂ U).inv) ≫ (m₁ ⊗ m₂) ⊴ₗ l₃ ≫ (αₗ (m₁ ⊗ m₂) m₃ A).inv)
    ((αₗ (m₁ ⊗ m₂) m₃ B).hom ≫ (m₁ ⊗ m₂) ⊴ₗ r₃ ≫ (αₗ m₁ m₂ V).hom ≫ m₁ ⊴ₗ r₂ ≫ r₁)]
  congr 1
  · have hassoc : (αₗ (m₁ ⊗ m₂) m₃ A).inv ≫ (α_ m₁ m₂ m₃).hom ⊵ₗ A =
        (αₗ m₁ m₂ (m₃ ⊙ₗ A)).hom ≫ m₁ ⊴ₗ (αₗ m₂ m₃ A).inv ≫ (αₗ m₁ (m₂ ⊗ m₃) A).inv := by
      rw [← cancel_epi (αₗ (m₁ ⊗ m₂) m₃ A).hom, Iso.hom_inv_id_assoc]
      rw [← cancel_mono (αₗ m₁ (m₂ ⊗ m₃) A).hom, Category.assoc, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rw [← cancel_mono (m₁ ⊴ₗ (αₗ m₂ m₃ A).hom), Category.assoc, Category.assoc, Category.assoc,
        actionHomRight_inv_hom, Category.comp_id]
      exact associator_actionHom m₁ m₂ m₃ A
    simp [hassoc]
  · have hassoc' : (α_ m₁ m₂ m₃).inv ⊵ₗ B ≫ (αₗ (m₁ ⊗ m₂) m₃ B).hom =
        (αₗ m₁ (m₂ ⊗ m₃) B).hom ≫ m₁ ⊴ₗ (αₗ m₂ m₃ B).hom ≫ (αₗ m₁ m₂ (m₃ ⊙ₗ B)).inv := by
      rw [← cancel_epi ((α_ m₁ m₂ m₃).hom ⊵ₗ B), hom_inv_actionHomLeft_assoc,
        associator_actionHom_assoc, Iso.hom_inv_id, Category.comp_id]
    simp [reassoc_of% hassoc']

variable (M) in
/-- Pure boundary reindexing optic (adapter) induced by a forward morphism `f : S ⟶ A` in `C` and a
backward morphism `g : B ⟶ T` in `D`, with trivial unit residual `𝟙_ M`. -/
@[expose] def Optic.adapter {S A : C} {T B : D} (f : S ⟶ A) (g : B ⟶ T) : Optic M S T A B :=
  Optic.mk (𝟙_ M) (f ≫ (λₗ A).inv) ((λₗ B).hom ≫ g)

variable (M) in
/-- Definitional unfolding of `Optic.adapter M f g`. -/
lemma Optic.adapter_def {S A : C} {T B : D} (f : S ⟶ A) (g : B ⟶ T) :
    Optic.adapter M f g = Optic.mk (𝟙_ M) (f ≫ (λₗ A).inv) ((λₗ B).hom ≫ g) :=
  rfl

/-- The adapter of identity morphisms is the identity optic. -/
@[simp]
lemma Optic.adapter_id (A : C) (B : D) :
    Optic.adapter M (𝟙 A) (𝟙 B) = Optic.id M A B := by
  simp [Optic.adapter, Optic.id]

/-- Composition of adapters is covariant in the forward morphism and contravariant in the backward
morphism. -/
lemma Optic.adapter_comp {S X A : C} {T Y B : D}
    (f₁ : S ⟶ X) (g₁ : Y ⟶ T) (f₂ : X ⟶ A) (g₂ : B ⟶ Y) :
    Optic.comp (Optic.adapter M f₁ g₁) (Optic.adapter M f₂ g₂) =
      Optic.adapter M (f₁ ≫ f₂) (g₂ ≫ g₁) := by
  simp only [Optic.adapter, Optic.comp_mk]
  rw [Optic.congr_iso (λ_ (𝟙_ M))
    ((f₁ ≫ (λₗ X).inv) ≫ 𝟙_ M ⊴ₗ (f₂ ≫ (λₗ A).inv) ≫ (αₗ (𝟙_ M) (𝟙_ M) A).inv)
    ((αₗ (𝟙_ M) (𝟙_ M) B).hom ≫ 𝟙_ M ⊴ₗ ((λₗ B).hom ≫ g₂) ≫ (λₗ Y).hom ≫ g₁)]
  congr 1
  · simp
  · simp [reassoc_of% leftUnitor_inv_comp_actionAssocIso_hom (𝟙_ M) B]

/-- Pure context focusing optic `Optic M (m ⊙ₗ A) (m ⊙ₗ B) A B` isolating the focus `(A, B)` inside
a residual context `m : M` via identity boundary morphisms. -/
@[expose] def Optic.focus (m : M) (A : C) (B : D) : Optic M (m ⊙ₗ A) (m ⊙ₗ B) A B :=
  Optic.mk m (𝟙 (m ⊙ₗ A)) (𝟙 (m ⊙ₗ B))

/-- Definitional unfolding of `Optic.focus m A B`. -/
lemma Optic.focus_def (m : M) (A : C) (B : D) :
    Optic.focus m A B = Optic.mk m (𝟙 (m ⊙ₗ A)) (𝟙 (m ⊙ₗ B)) :=
  rfl

/-- Canonical adapter-focus factorization: every optic representative `Optic.mk m l r` factors as
the pure boundary adapter `Optic.adapter M l r` followed by the pure context focus
`Optic.focus m A B`. -/
theorem Optic.mk_eq_adapter_comp_focus {S A : C} {T B : D}
    (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    Optic.mk m l r = Optic.comp (Optic.adapter M l r) (Optic.focus m A B) := by
  simp only [Optic.adapter, Optic.focus, Optic.comp_mk]
  symm
  rw [Optic.congr_iso (λ_ m)
    ((l ≫ (λₗ (m ⊙ₗ A)).inv) ≫ 𝟙_ M ⊴ₗ 𝟙 (m ⊙ₗ A) ≫ (αₗ (𝟙_ M) m A).inv)
    ((αₗ (𝟙_ M) m B).hom ≫ 𝟙_ M ⊴ₗ 𝟙 (m ⊙ₗ B) ≫ (λₗ (m ⊙ₗ B)).hom ≫ r)]
  congr 1
  · simp
  · simp [reassoc_of% leftUnitor_inv_comp_actionAssocIso_hom m B]

/-- Focusing by the monoidal unit `𝟙_ M` coincides with the unitor adapter. -/
theorem Optic.focus_unit (A : C) (B : D) :
    Optic.focus (𝟙_ M) A B = Optic.adapter M (λₗ A).hom (λₗ B).inv := by
  simp [Optic.focus, Optic.adapter]

/-- Sequential composition of pure context focuses corresponds to focusing by `m ⊗ n` preceded by
the action-associator adapter. -/
theorem Optic.focus_comp_focus (m n : M) (A : C) (B : D) :
    Optic.comp (Optic.focus m (n ⊙ₗ A) (n ⊙ₗ B)) (Optic.focus n A B) =
      Optic.comp (Optic.adapter M (αₗ m n A).inv (αₗ m n B).hom)
        (Optic.focus (m ⊗ n) A B) := by
  rw [← Optic.mk_eq_adapter_comp_focus]
  simp [Optic.focus]

/-- Homogeneous hole evaluation (context plugging): when both boundaries lie in a single category
`C` with a left `M`-action, plugging a focus morphism `h : A ⟶ B` into an optic
`p : Optic M S T A B` evaluates `l ≫ (m ⊴ₗ h) ≫ r : S ⟶ T`. -/
@[expose] def Optic.plug {S T A B : C} (p : Optic M S T A B) (h : A ⟶ B) : S ⟶ T :=
  Optic.lift (fun m l r ↦ l ≫ (m ⊴ₗ h) ≫ r)
    (fun {_ _} f l r' ↦ by simp [action_exchange_assoc]) p

/-- Definitional unfolding of `Optic.plug p h`. -/
lemma Optic.plug_def {S T A B : C} (p : Optic M S T A B) (h : A ⟶ B) :
    Optic.plug p h =
      Optic.lift (fun m l r ↦ l ≫ (m ⊴ₗ h) ≫ r)
        (fun {_ _} f l r' ↦ by simp [action_exchange_assoc]) p :=
  rfl

/-- Evaluation of `Optic.plug` on a representative `Optic.mk m l r`. -/
@[simp, grind =]
lemma Optic.plug_mk {S T A B : C} (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) (h : A ⟶ B) :
    Optic.plug (Optic.mk m l r) h = l ≫ (m ⊴ₗ h) ≫ r :=
  rfl

/-- Plugging a morphism `h : A ⟶ B` into the identity optic returns `h`. -/
@[simp]
lemma Optic.plug_id {A B : C} (h : A ⟶ B) :
    Optic.plug (Optic.id M A B) h = h := by
  simp [Optic.id]

/-- Functoriality of context plugging: plugging `h` into `Optic.comp p q` equals plugging
`Optic.plug q h` into `p`. -/
@[simp]
lemma Optic.plug_comp {S T X Y A B : C}
    (p : Optic M S T X Y) (q : Optic M X Y A B) (h : A ⟶ B) :
    Optic.plug (Optic.comp p q) h = Optic.plug p (Optic.plug q h) := by
  induction p, q using Optic.ind₂ with
  | _ m l₁ r₁ n l₂ r₂ => simp

/-- Plugging `h : A ⟶ B` into `Optic.adapter M f g` yields `f ≫ h ≫ g`. -/
@[simp]
lemma Optic.plug_adapter {S T A B : C} (f : S ⟶ A) (g : B ⟶ T) (h : A ⟶ B) :
    Optic.plug (Optic.adapter M f g) h = f ≫ h ≫ g := by
  simp [Optic.adapter]

/-- Plugging `h : A ⟶ B` into `Optic.focus m A B` yields `m ⊴ₗ h`. -/
@[simp]
lemma Optic.plug_focus (m : M) {A B : C} (h : A ⟶ B) :
    Optic.plug (Optic.focus m A B) h = m ⊴ₗ h := by
  simp [Optic.focus]

end CompositionAndFactorization

/-- Object carrier of the category of monoidal optics for `M` acting on `C` and `D`: pairs
`⟨fst, snd⟩` with `fst : C` and `snd : D`. -/
@[ext]
structure OpticCat (M : Type uₘ) (C : Type u₁) (D : Type u₂) : Type (max u₁ u₂) where
  /-- The forward boundary object in `C`. -/
  fst : C
  /-- The backward boundary object in `D`. -/
  snd : D

section OpticCategory

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

/-- Category structure on `OpticCat M C D` with morphisms `Optic M X.fst X.snd Y.fst Y.snd`,
identities `Optic.id`, and composition `Optic.comp`. -/
instance instCategoryOpticCat : Category (OpticCat M C D) where
  Hom X Y := Optic M X.fst X.snd Y.fst Y.snd
  id X := Optic.id M X.fst X.snd
  comp f g := Optic.comp f g
  id_comp f := Optic.id_comp f
  comp_id f := Optic.comp_id f
  assoc f g h := Optic.comp_assoc f g h

/-- Identity morphisms in `OpticCat M C D` are given by `Optic.id`. -/
@[simp]
lemma OpticCat.id_eq (X : OpticCat M C D) :
    𝟙 X = Optic.id M X.fst X.snd :=
  rfl

/-- Composition of morphisms in `OpticCat M C D` is given by `Optic.comp`. -/
@[simp]
lemma OpticCat.comp_eq {X Y Z : OpticCat M C D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g) = Optic.comp f g :=
  rfl

variable (M C D) in
/-- Canonical identity-on-objects adapter functor `C × Dᵒᵖ ⥤ OpticCat M C D` sending a pair of
morphisms `(f, g.op)` to `Optic.adapter M f g`. -/
@[expose, simps]
def OpticCat.adapterFunctor : C × Dᵒᵖ ⥤ OpticCat M C D where
  obj X := ⟨X.1, unop X.2⟩
  map f := Optic.adapter M f.1 f.2.unop
  map_id X := Optic.adapter_id X.1 (unop X.2)
  map_comp f g := (Optic.adapter_comp f.1 f.2.unop g.1 g.2.unop).symm

variable (M C D) in
/-- Definitional unfolding of `OpticCat.adapterFunctor M C D`. -/
lemma OpticCat.adapterFunctor_def :
    OpticCat.adapterFunctor M C D =
      { obj X := ⟨X.1, unop X.2⟩
        map f := Optic.adapter M f.1 f.2.unop
        map_id X := Optic.adapter_id X.1 (unop X.2)
        map_comp f g := (Optic.adapter_comp f.1 f.2.unop g.1 g.2.unop).symm } :=
  rfl

end OpticCategory

/-! ### Linear Functoriality, Base Change, and Opposite Duality -/

section LinearFunctoriality

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂} {C' : Type u₁'} {D' : Type u₂'}
  [Category.{vₘ} M] [MonoidalCategory M]
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₁'} C'] [Category.{v₂'} D']
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]
  [MonoidalLeftAction M C'] [MonoidalLeftAction M D']

/-- Transport a monoidal optic along an oplax left `M`-linear functor `G₁ : C ⥤ C'` on the forward
leg and a lax left `M`-linear functor `G₂ : D ⥤ D'` on the backward leg. -/
@[expose] def Optic.mapLinear (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] {S A : C} {T B : D} :
    Optic M S T A B → Optic M (G₁.obj S) (G₂.obj T) (G₁.obj A) (G₂.obj B) :=
  Optic.lift
    (fun m l r ↦
      Optic.mk m (G₁.map l ≫ Functor.OplaxLeftLinear.δₗ G₁ m A)
        (Functor.LaxLeftLinear.μₗ G₂ m B ≫ G₂.map r))
    (fun {m _} f l r' ↦ by
      simpa using Optic.slide f (G₁.map l ≫ Functor.OplaxLeftLinear.δₗ G₁ m A)
        (Functor.LaxLeftLinear.μₗ G₂ _ B ≫ G₂.map r'))

/-- Definitional unfolding of `Optic.mapLinear G₁ G₂`. -/
lemma Optic.mapLinear_def (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] {S A : C} {T B : D}
    (p : Optic M S T A B) :
    Optic.mapLinear G₁ G₂ p =
      Optic.lift
        (fun m l r ↦
          Optic.mk m (G₁.map l ≫ Functor.OplaxLeftLinear.δₗ G₁ m A)
            (Functor.LaxLeftLinear.μₗ G₂ m B ≫ G₂.map r))
        (fun {m _} f l r' ↦ by
          simpa using Optic.slide f (G₁.map l ≫ Functor.OplaxLeftLinear.δₗ G₁ m A)
            (Functor.LaxLeftLinear.μₗ G₂ _ B ≫ G₂.map r'))
        p :=
  rfl

/-- Evaluation of `Optic.mapLinear G₁ G₂` on a representative `Optic.mk m l r`. -/
@[simp, grind =]
lemma Optic.mapLinear_mk (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] {S A : C} {T B : D}
    (m : M) (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    Optic.mapLinear G₁ G₂ (Optic.mk m l r) =
      Optic.mk m (G₁.map l ≫ Functor.OplaxLeftLinear.δₗ G₁ m A)
        (Functor.LaxLeftLinear.μₗ G₂ m B ≫ G₂.map r) :=
  rfl

/-- `Optic.mapLinear G₁ G₂` preserves identity optics. -/
@[simp]
lemma Optic.mapLinear_id (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] (A : C) (B : D) :
    Optic.mapLinear G₁ G₂ (Optic.id M A B) = Optic.id M (G₁.obj A) (G₂.obj B) := by
  simp [Optic.id]

/-- `Optic.mapLinear G₁ G₂` preserves sequential composition of optics. -/
@[simp]
lemma Optic.mapLinear_comp (G₁ : C ⥤ C') (G₂ : D ⥤ D')
    [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M]
    {S X A : C} {T Y B : D} (p : Optic M S T X Y) (q : Optic M X Y A B) :
    Optic.mapLinear G₁ G₂ (Optic.comp p q) =
      Optic.comp (Optic.mapLinear G₁ G₂ p) (Optic.mapLinear G₁ G₂ q) := by
  induction p, q using Optic.ind₂ with
  | _ m l₁ r₁ n l₂ r₂ =>
    simp only [Optic.comp_mk, Optic.mapLinear_mk]
    congr 1
    · simp [← Functor.OplaxLeftLinear.δₗ_associativity_inv]
    · simp

variable (M) in
/-- Functor `OpticCat M C D ⥤ OpticCat M C' D'` induced by an oplax left `M`-linear functor
`G₁ : C ⥤ C'` and a lax left `M`-linear functor `G₂ : D ⥤ D'`. -/
@[expose, simps]
def OpticCat.mapLinearFunctor
    (G₁ : C ⥤ C') (G₂ : D ⥤ D') [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] :
    OpticCat M C D ⥤ OpticCat M C' D' where
  obj X := ⟨G₁.obj X.fst, G₂.obj X.snd⟩
  map f := Optic.mapLinear G₁ G₂ f
  map_id X := Optic.mapLinear_id G₁ G₂ X.fst X.snd
  map_comp f g := Optic.mapLinear_comp G₁ G₂ f g

variable (M) in
/-- Definitional unfolding of `OpticCat.mapLinearFunctor M G₁ G₂`. -/
lemma OpticCat.mapLinearFunctor_def
    (G₁ : C ⥤ C') (G₂ : D ⥤ D') [G₁.OplaxLeftLinear M] [G₂.LaxLeftLinear M] :
    OpticCat.mapLinearFunctor M G₁ G₂ =
      { obj X := ⟨G₁.obj X.fst, G₂.obj X.snd⟩
        map f := Optic.mapLinear G₁ G₂ f
        map_id X := Optic.mapLinear_id G₁ G₂ X.fst X.snd
        map_comp f g := Optic.mapLinear_comp G₁ G₂ f g } :=
  rfl

end LinearFunctoriality

/-- Pull back a left monoidal action of `N` on `C` along a strong monoidal functor `F : M ⥤ N`,
acting on objects by `m ⊙ₗ x := F.obj m ⊙ₗ x`. Not registered as a global instance so as to avoid
instance search loops; activate locally when changing the acting monoidal base. -/
@[expose, instance_reducible, simps -isSimp]
def MonoidalCategory.MonoidalLeftAction.comapLeftAction {M : Type uₘ} {N : Type uₙ}
    [Category.{vₘ} M] [MonoidalCategory M] [Category.{vₙ} N] [MonoidalCategory N]
    (F : M ⥤ N) [F.Monoidal] (C : Type u₁) [Category.{v₁} C] [MonoidalLeftAction N C] :
    MonoidalLeftAction M C where
  actionObj m x := F.obj m ⊙ₗ x
  actionHomLeft f x := F.map f ⊵ₗ x
  actionHomRight m _ _ g := F.obj m ⊴ₗ g
  actionHom f g := F.map f ⊙ₗₘ g
  actionAssocIso m₁ m₂ x :=
    { hom := Functor.OplaxMonoidal.δ F m₁ m₂ ⊵ₗ x ≫ (αₗ (F.obj m₁) (F.obj m₂) x).hom
      inv := (αₗ (F.obj m₁) (F.obj m₂) x).inv ≫ Functor.LaxMonoidal.μ F m₁ m₂ ⊵ₗ x
      hom_inv_id := by simp [← comp_actionHomLeft]
      inv_hom_id := by simp [← comp_actionHomLeft_assoc] }
  actionUnitIso x :=
    { hom := Functor.OplaxMonoidal.η F ⊵ₗ x ≫ (λₗ[N] x).hom
      inv := (λₗ[N] x).inv ≫ Functor.LaxMonoidal.ε F ⊵ₗ x
      hom_inv_id := by simp [← comp_actionHomLeft]
      inv_hom_id := by simp [← comp_actionHomLeft_assoc] }
  actionHom_def f g := MonoidalLeftAction.actionHom_def (F.map f) g
  actionHomRight_id m x := MonoidalLeftAction.actionHomRight_id (F.obj m) x
  id_actionHomLeft m x := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄} {d₁ d₂} f g h := by
    dsimp
    rw [Functor.Monoidal.map_tensor]
    simp only [MonoidalLeftAction.actionHom_def, comp_actionHomLeft, Category.assoc]
    rw [action_exchange_assoc (Functor.OplaxMonoidal.δ F c₂ c₄) h,
      ← comp_actionHomLeft_assoc (Functor.LaxMonoidal.μ F c₂ c₄) (Functor.OplaxMonoidal.δ F c₂ c₄),
      Functor.Monoidal.μ_δ, id_actionHomLeft, Category.id_comp]
    have hnat := MonoidalLeftAction.actionAssocIso_hom_naturality (F.map f) (F.map g) h
    simp only [MonoidalLeftAction.actionHom_def, Category.assoc] at hnat
    rw [hnat]
  actionUnitIso_hom_naturality f := by
    dsimp
    rw [Category.assoc, actionUnitIso_hom_naturality, ← action_exchange_assoc]
  whiskerLeft_actionHomLeft m {m' m''} f x := by
    dsimp
    rw [Functor.Monoidal.map_whiskerLeft]
    simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc]
  whiskerRight_actionHomLeft {m m'} m'' f x := by
    dsimp
    rw [Functor.Monoidal.map_whiskerRight]
    simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc]
  associator_actionHom m₁ m₂ m₃ x := by
    dsimp
    rw [Functor.Monoidal.map_associator]
    simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
      Category.assoc]
    rw [← comp_actionHomLeft_assoc (Functor.LaxMonoidal.μ F m₁ (m₂ ⊗ m₃))
      (Functor.OplaxMonoidal.δ F m₁ (m₂ ⊗ m₃)), Functor.Monoidal.μ_δ, id_actionHomLeft,
      Category.id_comp, Iso.inv_hom_id_assoc]
    simp only [actionHomRight_comp]
    rw [← actionHomRight_comp_assoc, ← comp_actionHomLeft, Functor.Monoidal.μ_δ,
      id_actionHomLeft, actionHomRight_id, Category.id_comp,
      associator_actionHom, Iso.inv_hom_id_assoc]
  leftUnitor_actionHom m x := by
    dsimp
    rw [Functor.Monoidal.map_leftUnitor]
    simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc,
      Iso.inv_hom_id_assoc, leftUnitor_actionHom]
  rightUnitor_actionHom m x := by
    dsimp
    rw [Functor.Monoidal.map_rightUnitor]
    simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, rightUnitor_actionHom,
      Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_comp]

section BaseChange

variable {M : Type uₘ} {N : Type uₙ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{vₙ} N] [MonoidalCategory N]
  [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction N C] [MonoidalLeftAction N D]

/-- Push forward a monoidal optic for the pulled-back `M`-actions along a strong monoidal functor
`F : M ⥤ N`, sending residual `m : M` to `F.obj m : N` with unchanged decomposition and
reconstruction morphisms. -/
@[expose] def Optic.mapBase (F : M ⥤ N) [F.Monoidal] {S A : C} {T B : D} :
    @Optic M C D _ _ _ _ (MonoidalCategory.MonoidalLeftAction.comapLeftAction F C)
      (MonoidalCategory.MonoidalLeftAction.comapLeftAction F D) S T A B → Optic N S T A B :=
  let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F C
  let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F D
  Optic.lift (fun m l r ↦ Optic.mk (F.obj m) l r)
    (fun f l r' ↦ Optic.slide (F.map f) l r')

/-- Definitional unfolding of `Optic.mapBase F`. -/
lemma Optic.mapBase_def (F : M ⥤ N) [F.Monoidal] {S A : C} {T B : D}
    (p : @Optic M C D _ _ _ _ (MonoidalCategory.MonoidalLeftAction.comapLeftAction F C)
      (MonoidalCategory.MonoidalLeftAction.comapLeftAction F D) S T A B) :
    Optic.mapBase F p =
      (let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F C
       let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F D
       Optic.lift (fun m l r ↦ Optic.mk (F.obj m) l r)
         (fun f l r' ↦ Optic.slide (F.map f) l r') p) :=
  rfl

/-- Evaluation of `Optic.mapBase F` on a representative `Optic.mk m l r`. -/
@[simp, grind =]
lemma Optic.mapBase_mk (F : M ⥤ N) [F.Monoidal] {S A : C} {T B : D} (m : M)
    (l : S ⟶ F.obj m ⊙ₗ A) (r : F.obj m ⊙ₗ B ⟶ T) :
    Optic.mapBase F (@Optic.mk M C D _ _ _ _
      (MonoidalCategory.MonoidalLeftAction.comapLeftAction F C)
        (MonoidalCategory.MonoidalLeftAction.comapLeftAction F D)
      S A T B m l r) = Optic.mk (F.obj m) l r :=
  rfl

/-- `Optic.mapBase F` preserves identity optics. -/
@[simp]
lemma Optic.mapBase_id (F : M ⥤ N) [F.Monoidal] (A : C) (B : D) :
    Optic.mapBase F (@Optic.id M C D _ _ _ _
      (MonoidalCategory.MonoidalLeftAction.comapLeftAction F C)
        (MonoidalCategory.MonoidalLeftAction.comapLeftAction F D) A B) =
      Optic.id N A B := by
  let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F C
  let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F D
  dsimp only [Optic.id, Optic.mapBase_mk]
  symm
  rw [Optic.congr_iso (Functor.Monoidal.εIso F) (λₗ[N] A).inv (λₗ[N] B).hom]
  rfl

/-- `Optic.mapBase F` preserves sequential composition of optics. -/
@[simp]
lemma Optic.mapBase_comp (F : M ⥤ N) [F.Monoidal] {S X A : C} {T Y B : D}
    (p : @Optic M C D _ _ _ _ (MonoidalCategory.MonoidalLeftAction.comapLeftAction F C)
      (MonoidalCategory.MonoidalLeftAction.comapLeftAction F D) S T X Y)
    (q : @Optic M C D _ _ _ _ (MonoidalCategory.MonoidalLeftAction.comapLeftAction F C)
      (MonoidalCategory.MonoidalLeftAction.comapLeftAction F D) X Y A B) :
    Optic.mapBase F (@Optic.comp M C D _ _ _ _
      (MonoidalCategory.MonoidalLeftAction.comapLeftAction F C)
        (MonoidalCategory.MonoidalLeftAction.comapLeftAction F D)
      S X A T Y B p q) =
      Optic.comp (Optic.mapBase F p) (Optic.mapBase F q) := by
  let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F C
  let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F D
  induction p, q using Optic.ind₂ with
  | _ m l₁ r₁ n l₂ r₂ =>
    change Optic.mk (F.obj (m ⊗ n))
        (l₁ ≫ F.obj m ⊴ₗ l₂ ≫
          ((αₗ (F.obj m) (F.obj n) A).inv ≫ Functor.LaxMonoidal.μ F m n ⊵ₗ A))
        ((Functor.OplaxMonoidal.δ F m n ⊵ₗ B ≫ (αₗ (F.obj m) (F.obj n) B).hom) ≫
          F.obj m ⊴ₗ r₂ ≫ r₁) =
      Optic.mk (F.obj m ⊗ F.obj n)
        (l₁ ≫ F.obj m ⊴ₗ l₂ ≫ (αₗ (F.obj m) (F.obj n) A).inv)
        ((αₗ (F.obj m) (F.obj n) B).hom ≫ F.obj m ⊴ₗ r₂ ≫ r₁)
    symm
    rw [Optic.congr_iso (Functor.Monoidal.μIso F m n)
      (l₁ ≫ F.obj m ⊴ₗ l₂ ≫ (αₗ (F.obj m) (F.obj n) A).inv)
      ((αₗ (F.obj m) (F.obj n) B).hom ≫ F.obj m ⊴ₗ r₂ ≫ r₁)]
    congr 1 <;> simp [Category.assoc]

end BaseChange

section BaseChangeFunctor

variable {M : Type uₘ} {N : Type uₙ}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{vₙ} N] [MonoidalCategory N]

/-- Identity-on-objects base-change functor `OpticCat M C D ⥤ OpticCat N C D` induced by a strong
monoidal functor `F : M ⥤ N`, where `OpticCat M C D` carries the pulled-back actions
`MonoidalCategory.MonoidalLeftAction.comapLeftAction F`. -/
@[expose, simps]
def OpticCat.mapBaseFunctor (F : M ⥤ N) [F.Monoidal] (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] [MonoidalLeftAction N C] [MonoidalLeftAction N D] :
    @Functor (OpticCat M C D)
      (@instCategoryOpticCat M C D _ _ _ _
        (MonoidalCategory.MonoidalLeftAction.comapLeftAction F C)
          (MonoidalCategory.MonoidalLeftAction.comapLeftAction F D))
      (OpticCat N C D) _ :=
  let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F C
  let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F D
  { obj X := ⟨X.fst, X.snd⟩
    map f := Optic.mapBase F f
    map_id X := Optic.mapBase_id F X.fst X.snd
    map_comp f g := Optic.mapBase_comp F f g }

/-- Definitional unfolding of `OpticCat.mapBaseFunctor F C D`. -/
lemma OpticCat.mapBaseFunctor_def (F : M ⥤ N) [F.Monoidal] (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] [MonoidalLeftAction N C] [MonoidalLeftAction N D] :
    OpticCat.mapBaseFunctor F C D =
      (let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F C
       let _ := MonoidalCategory.MonoidalLeftAction.comapLeftAction F D
       { obj X := ⟨X.fst, X.snd⟩
         map f := Optic.mapBase F f
         map_id X := Optic.mapBase_id F X.fst X.snd
         map_comp f g := Optic.mapBase_comp F f g }) :=
  rfl

end BaseChangeFunctor

section OppositeDuality

variable {M : Type uₘ} {C : Type u₁} {D : Type u₂}
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

attribute [local instance] MonoidalLeftAction.oppositeLeftAction

/-- Opposite-category optic duality: an `Mᵒᵖ`-optic from `(op T, op S)` to `(op B, op A)` in
`(Dᵒᵖ, Cᵒᵖ)` corresponds bijectively to an `M`-optic from `(S, T)` to `(A, B)` in `(C, D)` by
unop-ing the residual and swapping the forward and backward legs. -/
@[expose] def Optic.dualEquiv {S A : C} {T B : D} :
    Optic Mᵒᵖ (op T) (op S) (op B) (op A) ≃ Optic M S T A B where
  toFun := Optic.lift
    (fun m l r ↦ Optic.mk (unop m) r.unop l.unop)
    (fun f l r' ↦ (Optic.slide f.unop r'.unop l.unop).symm)
  invFun := Optic.lift
    (fun m l r ↦ Optic.mk (op m) r.op l.op)
    (fun f l r' ↦ (Optic.slide f.op r'.op l.op).symm)
  left_inv p := by induction p using Optic.ind with | _ m l r => rfl
  right_inv p := by induction p using Optic.ind with | _ m l r => rfl

/-- Definitional unfolding of `Optic.dualEquiv` on an arbitrary optic via `Optic.lift`. -/
lemma Optic.dualEquiv_apply {S A : C} {T B : D}
    (p : Optic Mᵒᵖ (op T) (op S) (op B) (op A)) :
    Optic.dualEquiv p =
      Optic.lift
        (fun m l r ↦ Optic.mk (unop m) r.unop l.unop)
        (fun f l r' ↦ (Optic.slide f.unop r'.unop l.unop).symm) p :=
  rfl

/-- Definitional unfolding of `Optic.dualEquiv.symm` on an arbitrary optic via `Optic.lift`. -/
lemma Optic.dualEquiv_symm_apply {S A : C} {T B : D}
    (p : Optic M S T A B) :
    Optic.dualEquiv.symm p =
      Optic.lift
        (fun m l r ↦ Optic.mk (op m) r.op l.op)
        (fun f l r' ↦ (Optic.slide f.op r'.op l.op).symm) p :=
  rfl

/-- Evaluation of `Optic.dualEquiv` on a representative `Optic.mk m l r`. -/
@[simp, grind =]
lemma Optic.dualEquiv_mk {S A : C} {T B : D} (m : Mᵒᵖ)
    (l : op T ⟶ m ⊙ₗ op B) (r : m ⊙ₗ op A ⟶ op S) :
    Optic.dualEquiv (Optic.mk m l r) = Optic.mk (unop m) r.unop l.unop :=
  rfl

/-- Evaluation of `Optic.dualEquiv.symm` on a representative `Optic.mk m l r`. -/
@[simp, grind =]
lemma Optic.dualEquiv_symm_mk {S A : C} {T B : D} (m : M)
    (l : S ⟶ m ⊙ₗ A) (r : m ⊙ₗ B ⟶ T) :
    Optic.dualEquiv.symm (Optic.mk m l r) = Optic.mk (op m) r.op l.op :=
  rfl

/-- `Optic.dualEquiv` sends the opposite identity optic to `Optic.id M A B`. -/
@[simp]
lemma Optic.dualEquiv_id (A : C) (B : D) :
    Optic.dualEquiv (Optic.id Mᵒᵖ (op B) (op A)) = Optic.id M A B :=
  rfl

/-- `Optic.dualEquiv` preserves sequential composition of optics. -/
@[simp]
lemma Optic.dualEquiv_comp {S X A : C} {T Y B : D}
    (p : Optic Mᵒᵖ (op T) (op S) (op Y) (op X))
    (q : Optic Mᵒᵖ (op Y) (op X) (op B) (op A)) :
    Optic.dualEquiv (Optic.comp p q) =
      Optic.comp (Optic.dualEquiv p) (Optic.dualEquiv q) := by
  induction p, q using Optic.ind₂ with
  | _ m l₁ r₁ n l₂ r₂ =>
    simp only [Optic.comp_mk, Optic.dualEquiv_mk]
    congr 1
    · change (r₁.unop ≫ unop m ⊴ₗ r₂.unop) ≫ (αₗ (unop m) (unop n) A).inv =
        r₁.unop ≫ unop m ⊴ₗ r₂.unop ≫ (αₗ (unop m) (unop n) A).inv
      exact Category.assoc _ _ _
    · change ((αₗ (unop m) (unop n) B).hom ≫ unop m ⊴ₗ l₂.unop) ≫ l₁.unop =
        (αₗ (unop m) (unop n) B).hom ≫ unop m ⊴ₗ l₂.unop ≫ l₁.unop
      exact Category.assoc _ _ _

/-- `Optic.dualEquiv.symm` sends `Optic.id M A B` to the opposite identity optic. -/
@[simp]
lemma Optic.dualEquiv_symm_id (A : C) (B : D) :
    Optic.dualEquiv.symm (Optic.id M A B) = Optic.id Mᵒᵖ (op B) (op A) :=
  rfl

/-- `Optic.dualEquiv.symm` preserves sequential composition of optics. -/
@[simp]
lemma Optic.dualEquiv_symm_comp {S X A : C} {T Y B : D}
    (p : Optic M S T X Y) (q : Optic M X Y A B) :
    Optic.dualEquiv.symm (Optic.comp p q) =
      Optic.comp (Optic.dualEquiv.symm p) (Optic.dualEquiv.symm q) := by
  apply (Optic.dualEquiv (M := M) (C := C) (D := D) (S := S) (A := A) (T := T) (B := B)).injective
  rw [Equiv.apply_symm_apply, Optic.dualEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end OppositeDuality

section OppositeEquivalence

variable (M : Type uₘ) (C : Type u₁) (D : Type u₂)
  [Category.{vₘ} M] [MonoidalCategory M] [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalLeftAction M C] [MonoidalLeftAction M D]

attribute [local instance] MonoidalLeftAction.oppositeLeftAction

/-- Forward functor `OpticCat Mᵒᵖ Dᵒᵖ Cᵒᵖ ⥤ OpticCat M C D` of opposite-category optic duality,
swapping and unop-ing boundary objects and applying `Optic.dualEquiv` on morphisms. -/
@[expose, simps]
def OpticCat.dualFunctor : OpticCat Mᵒᵖ Dᵒᵖ Cᵒᵖ ⥤ OpticCat M C D where
  obj X := ⟨unop X.snd, unop X.fst⟩
  map f := Optic.dualEquiv f
  map_id X := Optic.dualEquiv_id (unop X.snd) (unop X.fst)
  map_comp f g := Optic.dualEquiv_comp f g

/-- Inverse functor `OpticCat M C D ⥤ OpticCat Mᵒᵖ Dᵒᵖ Cᵒᵖ` of opposite-category optic duality,
swapping and op-ing boundary objects and applying `Optic.dualEquiv.symm` on morphisms. -/
@[expose, simps]
def OpticCat.dualInverse : OpticCat M C D ⥤ OpticCat Mᵒᵖ Dᵒᵖ Cᵒᵖ where
  obj X := ⟨op X.snd, op X.fst⟩
  map f := Optic.dualEquiv.symm f
  map_id X := Optic.dualEquiv_symm_id X.fst X.snd
  map_comp f g := Optic.dualEquiv_symm_comp f g

/-- Equivalence of categories `OpticCat Mᵒᵖ Dᵒᵖ Cᵒᵖ ≌ OpticCat M C D` expressing opposite-category
duality of monoidal optics (exchanging lenses and prisms when specialized to cartesian/cocartesian
actions). -/
@[expose, simps]
def OpticCat.dualEquivalence : OpticCat Mᵒᵖ Dᵒᵖ Cᵒᵖ ≌ OpticCat M C D where
  functor := OpticCat.dualFunctor M C D
  inverse := OpticCat.dualInverse M C D
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := Optic.id Mᵒᵖ X.fst X.snd
        inv := Optic.id Mᵒᵖ X.fst X.snd
        hom_inv_id := Optic.id_comp _
        inv_hom_id := Optic.id_comp _ })
    (fun {X Y} f ↦ by
      change Optic.comp f (Optic.id Mᵒᵖ Y.fst Y.snd) =
        Optic.comp (Optic.id Mᵒᵖ X.fst X.snd)
          ((Optic.dualEquiv (M := M) (C := C) (D := D)).symm (Optic.dualEquiv f))
      rw [Equiv.symm_apply_apply, Optic.comp_id, Optic.id_comp])
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := Optic.id M X.fst X.snd
        inv := Optic.id M X.fst X.snd
        hom_inv_id := Optic.id_comp _
        inv_hom_id := Optic.id_comp _ })
    (fun {X Y} f ↦ by
      change Optic.comp
        ((Optic.dualEquiv (M := M) (C := C) (D := D)) (Optic.dualEquiv.symm f))
        (Optic.id M Y.fst Y.snd) = Optic.comp (Optic.id M X.fst X.snd) f
      rw [Equiv.apply_symm_apply, Optic.comp_id, Optic.id_comp])
  functor_unitIso_comp X := by
    change Optic.comp
      ((Optic.dualEquiv (M := M) (C := C) (D := D)
        (S := unop X.snd) (A := unop X.snd) (T := unop X.fst) (B := unop X.fst))
        (Optic.id Mᵒᵖ (op (unop X.fst)) (op (unop X.snd))))
      (Optic.id M (unop X.snd) (unop X.fst)) =
      Optic.id M (unop X.snd) (unop X.fst)
    rw [Optic.dualEquiv_id, Optic.id_comp]

end OppositeEquivalence

end PaperLib.CategoryTheory
