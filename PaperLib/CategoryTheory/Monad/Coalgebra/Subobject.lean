module

public import PaperLib.CategoryTheory.Limits.Coimage
public import PaperLib.CategoryTheory.RegularCategory.ProperFactorization
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Subobject.Types
public import Mathlib.Order.Setoid.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Wide Pullback Stability, Subobject Posets, and Wellpoweredness

This module develops wide pullback stability of the right class `W₂` and wide pushout stability of
the left class `W₁` in an orthogonal factorization system `(W₁, W₂)`, constructs the poset
`SubobjectPoset W₂ X` of `W₂`-subobjects of an object `X` together with its opposite-category order
isomorphism to `QuotientPoset W₂.op (Opposite.op X)`, introduces `W₂`-subobject well-poweredness
(`IsSubobjectWellPowered`) and `W₁`-quotient cowellpoweredness (`IsQuotientCowellpowered`), and
verifies them on `Type u` alongside finite and large separation witnesses.

## Main definitions

- `PaperLib.CategoryTheory.MorphismProperty.WSubobjectRep`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.mk`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.orderEmbeddingOfLE`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.orderIsoQuotientPosetOp`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.orderIsoSubobjectPosetOp`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.orderIsoSubobject`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.orderIsoQuotientObject`:
  the poset of `W₂`-subobjects of an object `X` with top element `mk (𝟙 X)`, functorial embeddings
  along `W₂ ≤ W₂'`, and opposite-category duality with `QuotientPoset` (note that `QuotientPoset`
  already uses the coarsening order with `𝟙 X` as `⊤`, so passing to `Cᵒᵖ` yields a covariant order
  isomorphism `SubobjectPoset W₂ X ≃o QuotientPoset W₂.op (Opposite.op X)`).
- `PaperLib.CategoryTheory.MorphismProperty.IsSubobjectWellPowered`,
  `PaperLib.CategoryTheory.MorphismProperty.IsQuotientCowellpowered`,
  `PaperLib.CategoryTheory.MorphismProperty.Types.subobjectPosetEquivSet`,
  `PaperLib.CategoryTheory.MorphismProperty.Types.quotientPosetEquivSetoidOp`:
  `W₂`-subobject well-poweredness and `W₁`-quotient cowellpoweredness, together with canonical
  order isomorphisms on `Type u`.

## Main results

- `PaperLib.CategoryTheory.MorphismProperty.IsOrthogonalFactorization`
  (`mem_right_of_isLimit_wideCospan`, `mem_right_widePullback_π`,
  `mem_right_of_isLimit_wideCospan_none`, `mem_right_widePullback_base`,
  `mem_left_of_isColimit_wideSpan`, `mem_left_widePushout_ι`,
  `mem_left_of_isColimit_wideSpan_none`, `mem_left_widePushout_head`):
  stability of `W₂` under wide pullbacks (for individual projections whenever all other legs lie
  in `W₂`, and for the base cone leg whenever all legs lie in `W₂`) and dual stability of `W₁`
  under wide pushouts.
- `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.mk_le_mk_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.mk_eq_mk_iff_of_le_monomorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.mk_eq_mk_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.mk_id`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.mk_eq_top_iff_of_le_monomorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset.mk_lt_top_iff_of_le_monomorphisms`:
  characterizations of order, isomorphism classes when `W₂ ≤ monomorphisms C`, and strictness in
  `SubobjectPoset W₂ X`.
- In `PaperLib.CategoryTheory.MorphismProperty`: `isSubobjectWellPowered_iff`,
  `isQuotientCowellpowered_iff`, `IsSubobjectWellPowered.of_le`, `IsQuotientCowellpowered.of_le`,
  `isSubobjectWellPowered_op_iff`, `isQuotientCowellpowered_op_iff`,
  `isSubobjectWellPowered_monomorphisms_iff_wellPowered`,
  `instIsSubobjectWellPoweredMonomorphismsType`, `instIsQuotientCowellpoweredEpimorphismsType`,
  `natCard_subobjectPoset_uliftFin3`, `natCard_quotientPoset_uliftFin3`,
  `natCard_subobjectPoset_fin3`, `natCard_quotientPoset_fin3`,
  `exists_not_orderIso_orderDual_quotientPosetOp`,
  `exists_isProperFactorization_not_isSubobjectWellPowered`, and
  `exists_isProperFactorization_not_isQuotientCowellpowered`:
  downward transfer, opposite duality, equivalence with `WellPowered` for `monomorphisms C`,
  canonical instances on `Type u`, and separation witnesses on `ULift.{u} (Fin 3)`, `Fin 3`,
  `WalkingCospan`, and a large thin cospan category.

## References

- P. J. Freyd and G. M. Kelly, *Categories of continuous functors, I*, J. Pure Appl. Algebra 2
  (1972), no. 3, 169–191, DOI `10.1016/0022-4049(72)90001-1`.
- J. Adámek, H. Herrlich, and G. E. Strecker, *Abstract and Concrete Categories: The Joy of
  Cats*, John Wiley & Sons, New York, 1990, ISBN `0-471-60922-6`.
- F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications 50, Cambridge University Press, 1994, ISBN `0-521-44178-1`,
  DOI `10.1017/cbo9780511525858`.
- J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series 189, Cambridge University Press, 1994, ISBN `0-521-42261-2`,
  DOI `10.1017/cbo9780511600579`.
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits Opposite
open _root_.CategoryTheory.MorphismProperty

namespace PaperLib.CategoryTheory

namespace MorphismProperty

section WidePullbackAndWidePushoutStability

namespace IsOrthogonalFactorization

open _root_.CategoryTheory.MorphismProperty.IsOrthogonalFactorization

/-- In an orthogonal factorization system `(W₁, W₂)`, for any limit cone `c` over a wide cospan
`WidePullbackShape.wideCospan B objs arrows` and any index `j : J`, if `arrows i ∈ W₂` for all
`i ≠ j`, then the projection `c.π.app (some j)` also belongs to `W₂`. -/
theorem mem_right_of_isLimit_wideCospan.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {J : Type w} {B : C} {objs : J → C} {arrows : ∀ j, objs j ⟶ B}
    {c : Cone (WidePullbackShape.wideCospan B objs arrows)}
    (hc : IsLimit c) (j : J) (h : ∀ i, i ≠ j → W₂ (arrows i)) :
    W₂ (c.π.app (some j)) := by
  classical
  refine (mem_right_iff_forall (W₁ := W₁) (c.π.app (some j))).mpr fun A B' f hf ↦ ?_
  refine (hasUniqueLiftingProperty_iff f (c.π.app (some j))).mpr fun {u v} hsq ↦ ?_
  let leg : ∀ k : J, B' ⟶ objs k := fun k ↦
    if hk : k = j then v ≫ eqToHom (congrArg objs hk.symm)
    else
      have : HasUniqueLiftingProperty f (arrows k) :=
        hasUniqueLiftingProperty_of_mem f (arrows k) hf (h k hk)
      CommSq.lift ⟨by
        have hwk := c.w (WidePullbackShape.Hom.term k)
        have hwj := c.w (WidePullbackShape.Hom.term j)
        dsimp at hwk hwj
        rw [assoc, hwk, ← hwj, reassoc_of% hsq]⟩
  have hleg_arrow : ∀ k : J, leg k ≫ arrows k = v ≫ arrows j := fun k ↦ by
    by_cases hk : k = j
    · subst hk
      simp [leg]
    · simp [leg, hk]
  have hleg_comp : ∀ k : J, f ≫ leg k = u ≫ c.π.app (some k) := fun k ↦ by
    by_cases hk : k = j
    · subst hk
      simp [leg, hsq]
    · simp [leg, hk]
  let s : Cone (WidePullbackShape.wideCospan B objs arrows) :=
    WidePullbackShape.mkCone (v ≫ arrows j) leg hleg_arrow
  refine ⟨hc.lift s, ⟨hc.hom_ext fun x ↦ ?_, ?_⟩, fun l' ⟨hl'₁, hl'₂⟩ ↦ hc.hom_ext fun x ↦ ?_⟩
  · rcases x with _ | k
    · have hwj := c.w (WidePullbackShape.Hom.term j)
      dsimp at hwj
      rw [assoc, hc.fac s none]
      dsimp [s]
      rw [← hwj, reassoc_of% hsq]
    · rw [assoc, hc.fac s (some k)]
      dsimp [s]
      exact hleg_comp k
  · rw [hc.fac s (some j)]
    dsimp [s]
    simp [leg]
  · rcases x with _ | k
    · have hwj := c.w (WidePullbackShape.Hom.term j)
      dsimp at hwj
      rw [hc.fac s none]
      dsimp [s]
      rw [← hwj, reassoc_of% hl'₂]
    · rw [hc.fac s (some k)]
      dsimp [s]
      by_cases hk : k = j
      · subst hk
        simpa [leg] using hl'₂
      · have : HasUniqueLiftingProperty f (arrows k) :=
          hasUniqueLiftingProperty_of_mem f (arrows k) hf (h k hk)
        have hwk := c.w (WidePullbackShape.Hom.term k)
        have hwj := c.w (WidePullbackShape.Hom.term j)
        dsimp at hwk hwj
        have hsqk : (u ≫ c.π.app (some k)) ≫ arrows k = f ≫ (v ≫ arrows j) := by
          rw [assoc, hwk, ← hwj, reassoc_of% hsq]
        refine HasUniqueLiftingProperty.lift_eq_of_fac ⟨hsqk⟩
          (l' ≫ c.π.app (some k)) (leg k) ?_ ?_ (by simp [leg, hk]) (by simp [leg, hk])
        · rw [reassoc_of% hl'₁]
        · rw [assoc, hwk, ← hwj, reassoc_of% hl'₂]

/-- In an orthogonal factorization system `(W₁, W₂)`, if `arrows i ∈ W₂` for all `i ≠ j`, then
the wide pullback projection `WidePullback.π arrows j` belongs to `W₂`. -/
theorem mem_right_widePullback_π.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {J : Type w} {B : C} {objs : J → C} (arrows : ∀ j, objs j ⟶ B)
    [HasWidePullback B objs arrows] (j : J) (h : ∀ i, i ≠ j → W₂ (arrows i)) :
    W₂ (WidePullback.π arrows j) :=
  mem_right_of_isLimit_wideCospan (W₁ := W₁) (W₂ := W₂) (limit.isLimit _) j h

/-- In an orthogonal factorization system `(W₁, W₂)`, for any limit cone `c` over a wide cospan
`WidePullbackShape.wideCospan B objs arrows`, if `arrows i ∈ W₂` for every `i : J`, then the base
cone projection `c.π.app none` belongs to `W₂`. -/
theorem mem_right_of_isLimit_wideCospan_none.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {J : Type w} {B : C} {objs : J → C} {arrows : ∀ j, objs j ⟶ B}
    {c : Cone (WidePullbackShape.wideCospan B objs arrows)}
    (hc : IsLimit c) (h : ∀ i, W₂ (arrows i)) :
    W₂ (c.π.app none) := by
  rcases isEmpty_or_nonempty J with hempty | ⟨⟨j⟩⟩
  · let s : Cone (WidePullbackShape.wideCospan B objs arrows) :=
      WidePullbackShape.mkCone (𝟙 B) (fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j)
    have hiso : IsIso (c.π.app none) := by
      refine ⟨hc.lift s, hc.hom_ext fun x ↦ ?_, hc.fac s none⟩
      rcases x with _ | j
      · have hfac : hc.lift s ≫ c.π.app none = 𝟙 B := hc.fac s none
        dsimp
        rw [assoc, hfac, comp_id, id_comp]
      · exact isEmptyElim j
    exact isomorphisms_le_right W₁ W₂ _ hiso
  · have hwj := c.w (WidePullbackShape.Hom.term j)
    dsimp at hwj
    rw [← hwj]
    have := isMultiplicative_right W₁ W₂
    exact W₂.comp_mem _ _
      (mem_right_of_isLimit_wideCospan (W₁ := W₁) (W₂ := W₂) hc j fun i _ ↦ h i) (h j)

/-- In an orthogonal factorization system `(W₁, W₂)`, if `arrows i ∈ W₂` for every `i : J`, then
the wide pullback base morphism `WidePullback.base arrows` belongs to `W₂`. -/
theorem mem_right_widePullback_base.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {J : Type w} {B : C} {objs : J → C} (arrows : ∀ j, objs j ⟶ B)
    [HasWidePullback B objs arrows] (h : ∀ i, W₂ (arrows i)) :
    W₂ (WidePullback.base arrows) :=
  mem_right_of_isLimit_wideCospan_none (W₁ := W₁) (W₂ := W₂) (limit.isLimit _) h

/-- Dual wide pushout stability in an orthogonal factorization system `(W₁, W₂)`: for any colimit
cocone `c` over `WidePushoutShape.wideSpan A objs arrows` and any index `j : J`, if
`arrows i ∈ W₁` for all `i ≠ j`, then the coprojection `c.ι.app (some j)` belongs to `W₁`. -/
theorem mem_left_of_isColimit_wideSpan.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {J : Type w} {A : C} {objs : J → C} {arrows : ∀ j, A ⟶ objs j}
    {c : Cocone (WidePushoutShape.wideSpan A objs arrows)}
    (hc : IsColimit c) (j : J) (h : ∀ i, i ≠ j → W₁ (arrows i)) :
    W₁ (c.ι.app (some j)) := by
  let F := WidePushoutShape.wideSpan A objs arrows
  let E := WidePullbackShape.wideCospan (Opposite.op A) (fun k ↦ Opposite.op (objs k))
    (fun k ↦ (arrows k).op)
  let α : (widePushoutShapeOpEquiv J).symm.functor ⋙ F.op ≅ E :=
    NatIso.ofComponents
      (fun x ↦ match x with
        | none => Iso.refl _
        | some _ => Iso.refl _)
      (fun f ↦ by
        rcases f with (_ | _) | k
        · rfl
        · rfl
        · dsimp [F, E, widePushoutShapeOpEquiv, widePullbackShapeOp, widePullbackShapeOpMap]
          simp)
  let c' : Cone E :=
    (Cone.postcompose α.hom).obj (c.op.whisker (widePushoutShapeOpEquiv J).symm.functor)
  let hc' : IsLimit c' :=
    (IsLimit.postcomposeHomEquiv α _).symm
      (hc.op.whiskerEquivalence (widePushoutShapeOpEquiv J).symm)
  have hmem := mem_right_of_isLimit_wideCospan (W₁ := W₂.op) (W₂ := W₁.op) hc' j h
  have hπ : c'.π.app (some j) = (c.ι.app (some j)).op :=
    Category.comp_id _
  rwa [hπ] at hmem

/-- In an orthogonal factorization system `(W₁, W₂)`, if `arrows i ∈ W₁` for all `i ≠ j`, then the
wide pushout coprojection `WidePushout.ι arrows j` belongs to `W₁`. -/
theorem mem_left_widePushout_ι.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {J : Type w} {A : C} {objs : J → C} (arrows : ∀ j, A ⟶ objs j)
    [HasWidePushout A objs arrows] (j : J) (h : ∀ i, i ≠ j → W₁ (arrows i)) :
    W₁ (WidePushout.ι arrows j) :=
  mem_left_of_isColimit_wideSpan (W₁ := W₁) (W₂ := W₂) (colimit.isColimit _) j h

/-- In an orthogonal factorization system `(W₁, W₂)`, for any colimit cocone `c` over a wide span
`WidePushoutShape.wideSpan A objs arrows`, if `arrows i ∈ W₁` for every `i : J`, then the head
cocone morphism `c.ι.app none` belongs to `W₁`. -/
theorem mem_left_of_isColimit_wideSpan_none.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {J : Type w} {A : C} {objs : J → C} {arrows : ∀ j, A ⟶ objs j}
    {c : Cocone (WidePushoutShape.wideSpan A objs arrows)}
    (hc : IsColimit c) (h : ∀ i, W₁ (arrows i)) :
    W₁ (c.ι.app none) := by
  let F := WidePushoutShape.wideSpan A objs arrows
  let E := WidePullbackShape.wideCospan (Opposite.op A) (fun k ↦ Opposite.op (objs k))
    (fun k ↦ (arrows k).op)
  let α : (widePushoutShapeOpEquiv J).symm.functor ⋙ F.op ≅ E :=
    NatIso.ofComponents
      (fun x ↦ match x with
        | none => Iso.refl _
        | some _ => Iso.refl _)
      (fun f ↦ by
        rcases f with (_ | _) | k
        · rfl
        · rfl
        · dsimp [F, E, widePushoutShapeOpEquiv, widePullbackShapeOp, widePullbackShapeOpMap]
          simp)
  let c' : Cone E :=
    (Cone.postcompose α.hom).obj (c.op.whisker (widePushoutShapeOpEquiv J).symm.functor)
  let hc' : IsLimit c' :=
    (IsLimit.postcomposeHomEquiv α _).symm
      (hc.op.whiskerEquivalence (widePushoutShapeOpEquiv J).symm)
  have hmem := mem_right_of_isLimit_wideCospan_none (W₁ := W₂.op) (W₂ := W₁.op) hc' h
  have hπ : c'.π.app none = (c.ι.app none).op :=
    Category.comp_id _
  rwa [hπ] at hmem

/-- In an orthogonal factorization system `(W₁, W₂)`, if `arrows i ∈ W₁` for every `i : J`, then
the wide pushout head morphism `WidePushout.head arrows` belongs to `W₁`. -/
theorem mem_left_widePushout_head.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    {J : Type w} {A : C} {objs : J → C} (arrows : ∀ j, A ⟶ objs j)
    [HasWidePushout A objs arrows] (h : ∀ i, W₁ (arrows i)) :
    W₁ (WidePushout.head arrows) :=
  mem_left_of_isColimit_wideSpan_none (W₁ := W₁) (W₂ := W₂) (colimit.isColimit _) h

end IsOrthogonalFactorization

end WidePullbackAndWidePushoutStability

section SubobjectPosetAndDuality

universe v u

variable {C : Type u} [Category.{v} C]

/-- Type of `W₂`-subobject representatives into `X : C`, wrapping `{ d : Over X // W₂ d.hom }`
with the slice factorization preorder where the identity `𝟙 X` is largest. -/
@[ext]
structure WSubobjectRep (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C) :
    Type (max u v) where
  /-- Underlying slice object in `Over X`. -/
  val : Over X
  /-- Witness that `val.hom` belongs to `W₂`. -/
  property : W₂ val.hom

namespace WSubobjectRep

/-- Equivalence between `WSubobjectRep W₂ X` and the subtype `{ d : Over X // W₂ d.hom }`. -/
@[expose, simps]
def equivSubtype (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C) :
    WSubobjectRep W₂ X ≃ { d : Over X // W₂ d.hom } where
  toFun d := ⟨d.1, d.2⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Preorder on `WSubobjectRep W₂ X` defined by `d ≤ d' ↔ ∃ h, h ≫ d'.1.hom = d.1.hom`, so that
smaller subobjects are smaller and `𝟙 X` is largest. -/
instance instPreorder (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C) :
    Preorder (WSubobjectRep W₂ X) where
  le d d' := ∃ h : d.1.left ⟶ d'.1.left, h ≫ d'.1.hom = d.1.hom
  le_refl d := ⟨𝟙 d.1.left, id_comp d.1.hom⟩
  le_trans _ _ _ := fun ⟨h₁₂, hh₁₂⟩ ⟨h₂₃, hh₂₃⟩ ↦ ⟨h₁₂ ≫ h₂₃, by rw [assoc, hh₂₃, hh₁₂]⟩

/-- Characterization of `≤` in `WSubobjectRep W₂ X`. -/
@[grind =]
theorem le_iff {W₂ : _root_.CategoryTheory.MorphismProperty C} {X : C}
    (d d' : WSubobjectRep W₂ X) :
    d ≤ d' ↔ ∃ h : d.1.left ⟶ d'.1.left, h ≫ d'.1.hom = d.1.hom := Iff.rfl

end WSubobjectRep

/-- Poset of `W₂`-subobjects of `X : C`, defined as the antisymmetrization of `WSubobjectRep W₂ X`
under mutual slice factorization. -/
@[expose]
def SubobjectPoset (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C) : Type (max u v) :=
  Antisymmetrization (WSubobjectRep W₂ X) (· ≤ ·)

/-- Definitional unfolding of `PaperLib.CategoryTheory.MorphismProperty.SubobjectPoset`. -/
lemma subobjectPoset_def (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C) :
    SubobjectPoset W₂ X = Antisymmetrization (WSubobjectRep W₂ X) (· ≤ ·) := rfl

namespace SubobjectPoset

/-- Partial order on `SubobjectPoset W₂ X` induced by `Antisymmetrization`. -/
instance instPartialOrder (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C) :
    PartialOrder (SubobjectPoset W₂ X) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (WSubobjectRep W₂ X) (· ≤ ·)))

/-- Equivalence class in `SubobjectPoset W₂ X` of a morphism `m : A ⟶ X` satisfying `W₂ m`. -/
@[expose]
def mk {W₂ : _root_.CategoryTheory.MorphismProperty C} {A X : C} (m : A ⟶ X) (hm : W₂ m) :
    SubobjectPoset W₂ X :=
  toAntisymmetrization (· ≤ ·) (⟨Over.mk m, hm⟩ : WSubobjectRep W₂ X)

/-- Definitional unfolding of `SubobjectPoset.mk`. -/
lemma mk_def {W₂ : _root_.CategoryTheory.MorphismProperty C} {A X : C} (m : A ⟶ X) (hm : W₂ m) :
    mk m hm = toAntisymmetrization (· ≤ ·) (⟨Over.mk m, hm⟩ : WSubobjectRep W₂ X) := rfl

/-- Induction principle for predicates on `SubobjectPoset W₂ X`. -/
@[elab_as_elim]
theorem ind {W₂ : _root_.CategoryTheory.MorphismProperty C} {X : C}
    {motive : SubobjectPoset W₂ X → Prop}
    (h : ∀ ⦃A : C⦄ (m : A ⟶ X) (hm : W₂ m), motive (mk m hm))
    (x : SubobjectPoset W₂ X) : motive x :=
  Antisymmetrization.ind (· ≤ ·) (fun r ↦ by
    have hr : mk r.1.hom r.2 = toAntisymmetrization (· ≤ ·) r :=
      Quotient.sound ⟨⟨𝟙 r.1.left, id_comp _⟩, ⟨𝟙 r.1.left, id_comp _⟩⟩
    exact hr ▸ h r.1.hom r.2) x

/-- Binary induction principle for predicates on `SubobjectPoset W₂ X`. -/
@[elab_as_elim]
theorem ind₂ {W₂ : _root_.CategoryTheory.MorphismProperty C} {X : C}
    {motive : SubobjectPoset W₂ X → SubobjectPoset W₂ X → Prop}
    (h : ∀ ⦃A₁ A₂ : C⦄ (m₁ : A₁ ⟶ X) (hm₁ : W₂ m₁) (m₂ : A₂ ⟶ X) (hm₂ : W₂ m₂),
      motive (mk m₁ hm₁) (mk m₂ hm₂))
    (x y : SubobjectPoset W₂ X) : motive x y :=
  ind (fun _ m₁ hm₁ ↦ ind (fun _ m₂ hm₂ ↦ h m₁ hm₁ m₂ hm₂) y) x

/-- In `SubobjectPoset W₂ X`, `mk m hm ≤ mk m' hm'` holds if and only if `m` factors through `m'`
via some morphism `h : A ⟶ A'` with `h ≫ m' = m`. -/
@[grind =]
theorem mk_le_mk_iff {W₂ : _root_.CategoryTheory.MorphismProperty C} {A A' X : C}
    {m : A ⟶ X} {m' : A' ⟶ X} {hm : W₂ m} {hm' : W₂ m'} :
    mk m hm ≤ mk m' hm' ↔ ∃ h : A ⟶ A', h ≫ m' = m := Iff.rfl

/-- When `W₂ ≤ monomorphisms C`, two `W₂`-subobjects `m : A ⟶ X` and `m' : A' ⟶ X` represent the
same element of `SubobjectPoset W₂ X` if and only if there is an isomorphism `e : A ≅ A'` with
`e.hom ≫ m' = m`. -/
theorem mk_eq_mk_iff_of_le_monomorphisms {W₂ : _root_.CategoryTheory.MorphismProperty C}
    (hW₂ : W₂ ≤ monomorphisms C) {A A' X : C} {m : A ⟶ X} {hm : W₂ m}
    {m' : A' ⟶ X} {hm' : W₂ m'} :
    mk m hm = mk m' hm' ↔ ∃ e : A ≅ A', e.hom ≫ m' = m := by
  rw [le_antisymm_iff, mk_le_mk_iff, mk_le_mk_iff]
  refine ⟨fun ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ ?_,
    fun ⟨e, he⟩ ↦ ⟨⟨e.hom, he⟩, ⟨e.inv, by rw [← he, Iso.inv_hom_id_assoc]⟩⟩⟩
  have : Mono m := hW₂ m hm
  have : Mono m' := hW₂ m' hm'
  exact ⟨⟨h₁, h₂,
    (cancel_mono m).mp (by rw [assoc, hh₂, hh₁, id_comp]),
    (cancel_mono m').mp (by rw [assoc, hh₁, hh₂, id_comp])⟩, hh₁⟩

/-- In any proper factorization system `(W₁, W₂)`, `mk m hm = mk m' hm'` holds if and only if there
is an isomorphism `e : A ≅ A'` commuting with `m` and `m'`. -/
theorem mk_eq_mk_iff {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [IsProperFactorization W₁ W₂] {A A' X : C} {m : A ⟶ X} {hm : W₂ m}
    {m' : A' ⟶ X} {hm' : W₂ m'} :
    mk m hm = mk m' hm' ↔ ∃ e : A ≅ A', e.hom ≫ m' = m :=
  mk_eq_mk_iff_of_le_monomorphisms (IsProperFactorization.le_monomorphisms (W₁ := W₁))

/-- When `W₂` contains identities, `SubobjectPoset W₂ X` has top element
`mk (𝟙 X) (W₂.id_mem X)`. -/
instance instOrderTop {W₂ : _root_.CategoryTheory.MorphismProperty C} [W₂.ContainsIdentities]
    (X : C) : OrderTop (SubobjectPoset W₂ X) where
  top := mk (𝟙 X) (W₂.id_mem X)
  le_top := ind fun _ m _ ↦ mk_le_mk_iff.mpr ⟨m, comp_id m⟩

/-- Definitional unfolding of `⊤` in `SubobjectPoset W₂ X`. -/
lemma top_def {W₂ : _root_.CategoryTheory.MorphismProperty C} [W₂.ContainsIdentities] (X : C) :
    (⊤ : SubobjectPoset W₂ X) = mk (𝟙 X) (W₂.id_mem X) := rfl

/-- The identity morphism `𝟙 X` represents the top element `⊤` of `SubobjectPoset W₂ X`. -/
@[simp, grind =]
theorem mk_id {W₂ : _root_.CategoryTheory.MorphismProperty C} [W₂.ContainsIdentities] {X : C}
    (h : W₂ (𝟙 X)) : mk (𝟙 X) h = ⊤ := rfl

/-- When `W₂` contains identities and `W₂ ≤ monomorphisms C`, a `W₂`-subobject `m : A ⟶ X` equals
`⊤` in `SubobjectPoset W₂ X` if and only if `m` is an isomorphism. -/
theorem mk_eq_top_iff_of_le_monomorphisms {W₂ : _root_.CategoryTheory.MorphismProperty C}
    [W₂.ContainsIdentities] (hW₂ : W₂ ≤ monomorphisms C) {A X : C} {m : A ⟶ X} {hm : W₂ m} :
    mk m hm = ⊤ ↔ IsIso m := by
  rw [top_def, mk_eq_mk_iff_of_le_monomorphisms hW₂]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun _ ↦ ⟨asIso m, comp_id m⟩⟩
  have hm_eq : m = e.hom := by rw [← he, comp_id]
  rw [hm_eq]
  infer_instance

/-- When `W₂` contains identities and `W₂ ≤ monomorphisms C`, a `W₂`-subobject `m : A ⟶ X` is
strictly smaller than `⊤` in `SubobjectPoset W₂ X` if and only if `m` is not an isomorphism. -/
theorem mk_lt_top_iff_of_le_monomorphisms {W₂ : _root_.CategoryTheory.MorphismProperty C}
    [W₂.ContainsIdentities] (hW₂ : W₂ ≤ monomorphisms C) {A X : C} {m : A ⟶ X} {hm : W₂ m} :
    mk m hm < ⊤ ↔ ¬ IsIso m := by
  rw [lt_top_iff_ne_top, not_iff_not, mk_eq_top_iff_of_le_monomorphisms hW₂]

/-- Order embedding `SubobjectPoset W₂ X ↪o SubobjectPoset W₂' X` induced by an inclusion
`W₂ ≤ W₂'`. -/
@[expose]
def orderEmbeddingOfLE {W₂ W₂' : _root_.CategoryTheory.MorphismProperty C} (h : W₂ ≤ W₂')
    (X : C) : SubobjectPoset W₂ X ↪o SubobjectPoset W₂' X where
  toFun := Quotient.lift
    (fun r : WSubobjectRep W₂ X ↦
      toAntisymmetrization (· ≤ ·) (⟨r.1, h r.1.hom r.2⟩ : WSubobjectRep W₂' X))
    fun _ _ ⟨h₁, h₂⟩ ↦ Quotient.sound ⟨h₁, h₂⟩
  inj' a b heq := by
    induction a using ind with | _ m₁ hm₁ =>
    induction b using ind with | _ m₂ hm₂ =>
    exact le_antisymm (mk_le_mk_iff.mp heq.le) (mk_le_mk_iff.mp heq.ge)
  map_rel_iff' {a b} := by
    induction a using ind with | _ m₁ hm₁ =>
    induction b using ind with | _ m₂ hm₂ =>
    exact Iff.rfl

/-- `orderEmbeddingOfLE` maps `mk m hm` to `mk m (h m hm)`. -/
@[simp, grind =]
theorem orderEmbeddingOfLE_mk {W₂ W₂' : _root_.CategoryTheory.MorphismProperty C} (h : W₂ ≤ W₂')
    {A X : C} (m : A ⟶ X) (hm : W₂ m) :
    orderEmbeddingOfLE h X (mk m hm) = mk m (h m hm) := rfl

/-- Every isomorphism into `X` represents the same subobject class as `𝟙 X`, so
`SubobjectPoset (isomorphisms C) X` is a subsingleton. -/
@[expose]
instance instSubsingletonIsomorphisms (X : C) :
    Subsingleton (SubobjectPoset (isomorphisms C) X) :=
  ⟨ind fun _ m (_ : IsIso m) ↦ ind fun _ m' (_ : IsIso m') ↦
    le_antisymm
      (mk_le_mk_iff.mpr ⟨m ≫ inv m', by rw [assoc, IsIso.inv_hom_id, comp_id]⟩)
      (mk_le_mk_iff.mpr ⟨m' ≫ inv m, by rw [assoc, IsIso.inv_hom_id, comp_id]⟩)⟩

/-- Order isomorphism identifying `SubobjectPoset W₂ X` with
`QuotientPoset W₂.op (Opposite.op X)`, sending `[m : A ⟶ X]` to `[m.op : op X ⟶ op A]`. -/
@[expose]
def orderIsoQuotientPosetOp (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C) :
    SubobjectPoset W₂ X ≃o QuotientPoset W₂.op (Opposite.op X) where
  toFun := Quotient.lift
    (fun d : WSubobjectRep W₂ X ↦ QuotientPoset.mk d.1.hom.op d.2)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (QuotientPoset.mk_le_mk_iff.mpr ⟨h₁.op, by rw [← op_comp, hh₁]⟩)
      (QuotientPoset.mk_le_mk_iff.mpr ⟨h₂.op, by rw [← op_comp, hh₂]⟩)
  invFun := Quotient.lift
    (fun r : WQuotientRep W₂.op (Opposite.op X) ↦ mk r.1.hom.unop r.2)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (mk_le_mk_iff.mpr ⟨h₁.unop, by rw [← unop_comp, hh₁]⟩)
      (mk_le_mk_iff.mpr ⟨h₂.unop, by rw [← unop_comp, hh₂]⟩)
  left_inv x := by
    induction x using ind with | _ _ _ => rfl
  right_inv y := by
    induction y using QuotientPoset.ind with | _ _ _ => rfl
  map_rel_iff' {x y} := by
    induction x, y using ind₂ with
    | _ m₁ hm₁ m₂ hm₂ =>
      have hm₁' : W₂.op m₁.op := hm₁
      have hm₂' : W₂.op m₂.op := hm₂
      change QuotientPoset.mk m₁.op hm₁' ≤ QuotientPoset.mk m₂.op hm₂' ↔
        mk m₁ hm₁ ≤ mk m₂ hm₂
      rw [QuotientPoset.mk_le_mk_iff, mk_le_mk_iff]
      exact ⟨fun ⟨h, hh⟩ ↦ ⟨h.unop, Quiver.Hom.op_inj (by simpa using hh)⟩,
        fun ⟨h, hh⟩ ↦ ⟨h.op, by rw [← op_comp, hh]⟩⟩

/-- `orderIsoQuotientPosetOp W₂ X` sends `SubobjectPoset.mk m hm` to
`QuotientPoset.mk m.op hm`. -/
@[simp, grind =]
theorem orderIsoQuotientPosetOp_apply (W₂ : _root_.CategoryTheory.MorphismProperty C) {A X : C}
    (m : A ⟶ X) (hm : W₂ m) :
    orderIsoQuotientPosetOp W₂ X (mk m hm) = QuotientPoset.mk m.op hm := rfl

/-- `(orderIsoQuotientPosetOp W₂ X).symm` sends `QuotientPoset.mk q hq` to
`SubobjectPoset.mk q.unop hq`. -/
@[simp, grind =]
theorem orderIsoQuotientPosetOp_symm_apply (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C)
    {Q : Cᵒᵖ} (q : Opposite.op X ⟶ Q) (hq : W₂.op q) :
    (orderIsoQuotientPosetOp W₂ X).symm (QuotientPoset.mk q hq) = mk q.unop hq := rfl

/-- Order isomorphism identifying `SubobjectPoset (monomorphisms C) X` with `Subobject X`. -/
@[expose]
noncomputable def orderIsoSubobject (X : C) :
    SubobjectPoset (monomorphisms C) X ≃o Subobject X where
  toFun := Quotient.lift
    (fun d : WSubobjectRep (monomorphisms C) X ↦
      have : Mono d.1.hom := d.2
      Subobject.mk d.1.hom)
    fun d₁ d₂ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ by
      have : Mono d₁.1.hom := d₁.2
      have : Mono d₂.1.hom := d₂.2
      exact le_antisymm
        (Subobject.mk_le_mk_of_comm h₁ hh₁)
        (Subobject.mk_le_mk_of_comm h₂ hh₂)
  invFun := Subobject.lift
    (fun ⦃A : C⦄ (m : A ⟶ X) [hm : Mono m] ↦ mk m hm)
    fun _ _ f g _ _ i hi ↦ (mk_eq_mk_iff_of_le_monomorphisms le_rfl).mpr ⟨i, hi⟩
  left_inv x := by
    induction x using ind with | _ _ _ => rfl
  right_inv s := by
    induction s using Subobject.ind with | _ _ => rfl
  map_rel_iff' {x y} := by
    induction x, y using ind₂ with
    | _ m₁ hm₁ m₂ hm₂ =>
      have : Mono m₁ := hm₁
      have : Mono m₂ := hm₂
      change Subobject.mk m₁ ≤ Subobject.mk m₂ ↔ mk m₁ hm₁ ≤ mk m₂ hm₂
      rw [mk_le_mk_iff]
      exact ⟨fun h ↦ ⟨Subobject.ofMkLEMk m₁ m₂ h, Subobject.ofMkLEMk_comp h⟩,
        fun ⟨h, hh⟩ ↦ Subobject.mk_le_mk_of_comm h hh⟩

/-- `orderIsoSubobject X` sends `SubobjectPoset.mk m (monomorphisms.infer_property m)` to
`Subobject.mk m`. -/
@[simp, grind =]
theorem orderIsoSubobject_apply {A X : C} (m : A ⟶ X) [Mono m] :
    orderIsoSubobject X (mk m (monomorphisms.infer_property m)) = Subobject.mk m := rfl

/-- `(orderIsoSubobject X).symm` sends `Subobject.mk m` to
`SubobjectPoset.mk m (monomorphisms.infer_property m)`. -/
@[simp, grind =]
theorem orderIsoSubobject_symm_apply {A X : C} (m : A ⟶ X) [Mono m] :
    (orderIsoSubobject X).symm (Subobject.mk m) =
      mk m (monomorphisms.infer_property m) := rfl

end SubobjectPoset

namespace QuotientPoset

open PaperLib.CategoryTheory (EpiUnder QuotientObject)
open PaperLib.CategoryTheory.MorphismProperty.QuotientPoset

/-- Order isomorphism identifying `QuotientPoset W₁ X` with
`SubobjectPoset W₁.op (Opposite.op X)`, sending `[q : X ⟶ Q]` to `[q.op : op Q ⟶ op X]`. -/
@[expose]
def orderIsoSubobjectPosetOp (W₁ : _root_.CategoryTheory.MorphismProperty C) (X : C) :
    QuotientPoset W₁ X ≃o SubobjectPoset W₁.op (Opposite.op X) where
  toFun := Quotient.lift
    (fun r : WQuotientRep W₁ X ↦ SubobjectPoset.mk r.1.hom.op r.2)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (SubobjectPoset.mk_le_mk_iff.mpr ⟨h₁.op, by rw [← op_comp, hh₁]⟩)
      (SubobjectPoset.mk_le_mk_iff.mpr ⟨h₂.op, by rw [← op_comp, hh₂]⟩)
  invFun := Quotient.lift
    (fun d : WSubobjectRep W₁.op (Opposite.op X) ↦ mk d.1.hom.unop d.2)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (mk_le_mk_iff.mpr ⟨h₁.unop, by rw [← unop_comp, hh₁]⟩)
      (mk_le_mk_iff.mpr ⟨h₂.unop, by rw [← unop_comp, hh₂]⟩)
  left_inv x := by
    induction x using ind with | _ _ _ => rfl
  right_inv y := by
    induction y using SubobjectPoset.ind with | _ _ _ => rfl
  map_rel_iff' {x y} := by
    induction x, y using ind₂ with
    | _ q₁ hq₁ q₂ hq₂ =>
      have hq₁' : W₁.op q₁.op := hq₁
      have hq₂' : W₁.op q₂.op := hq₂
      change SubobjectPoset.mk q₁.op hq₁' ≤ SubobjectPoset.mk q₂.op hq₂' ↔
        mk q₁ hq₁ ≤ mk q₂ hq₂
      rw [SubobjectPoset.mk_le_mk_iff, mk_le_mk_iff]
      exact ⟨fun ⟨h, hh⟩ ↦ ⟨h.unop, Quiver.Hom.op_inj (by simpa using hh)⟩,
        fun ⟨h, hh⟩ ↦ ⟨h.op, by rw [← op_comp, hh]⟩⟩

/-- `orderIsoSubobjectPosetOp W₁ X` sends `QuotientPoset.mk q hq` to
`SubobjectPoset.mk q.op hq`. -/
@[simp, grind =]
theorem orderIsoSubobjectPosetOp_apply (W₁ : _root_.CategoryTheory.MorphismProperty C) {X Q : C}
    (q : X ⟶ Q) (hq : W₁ q) :
    orderIsoSubobjectPosetOp W₁ X (mk q hq) = SubobjectPoset.mk q.op hq := rfl

/-- `(orderIsoSubobjectPosetOp W₁ X).symm` sends `SubobjectPoset.mk m hm` to
`QuotientPoset.mk m.unop hm`. -/
@[simp, grind =]
theorem orderIsoSubobjectPosetOp_symm_apply (W₁ : _root_.CategoryTheory.MorphismProperty C) (X : C)
    {A : Cᵒᵖ} (m : A ⟶ Opposite.op X) (hm : W₁.op m) :
    (orderIsoSubobjectPosetOp W₁ X).symm (SubobjectPoset.mk m hm) = mk m.unop hm := rfl

/-- Order isomorphism identifying `QuotientPoset (epimorphisms C) X` with `QuotientObject X`. -/
@[expose]
noncomputable def orderIsoQuotientObject (X : C) :
    QuotientPoset (epimorphisms C) X ≃o QuotientObject X where
  toFun := Quotient.lift
    (fun r : WQuotientRep (epimorphisms C) X ↦
      have : Epi r.1.hom := r.2
      QuotientObject.mk r.1.hom)
    fun r₁ r₂ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ by
      have : Epi r₁.1.hom := r₁.2
      have : Epi r₂.1.hom := r₂.2
      exact le_antisymm
        (QuotientObject.mk_le_mk_of_comm h₁ hh₁)
        (QuotientObject.mk_le_mk_of_comm h₂ hh₂)
  invFun := Quotient.lift
    (fun d : EpiUnder X ↦ mk d.hom d.epi_hom)
    fun _ _ ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩ ↦ le_antisymm
      (mk_le_mk_iff.mpr ⟨h₁, hh₁⟩)
      (mk_le_mk_iff.mpr ⟨h₂, hh₂⟩)
  left_inv x := by
    induction x using ind with | _ _ _ => rfl
  right_inv y := by
    induction y using QuotientObject.ind with | _ _ => rfl
  map_rel_iff' {x y} := by
    induction x, y using ind₂ with
    | _ q₁ hq₁ q₂ hq₂ =>
      have : Epi q₁ := hq₁
      have : Epi q₂ := hq₂
      change QuotientObject.mk q₁ ≤ QuotientObject.mk q₂ ↔ mk q₁ hq₁ ≤ mk q₂ hq₂
      rw [QuotientObject.mk_le_mk_iff, mk_le_mk_iff]

/-- `orderIsoQuotientObject X` sends `QuotientPoset.mk q (epimorphisms.infer_property q)` to
`QuotientObject.mk q`. -/
@[simp, grind =]
theorem orderIsoQuotientObject_apply {X Q : C} (q : X ⟶ Q) [Epi q] :
    orderIsoQuotientObject X (mk q (epimorphisms.infer_property q)) = QuotientObject.mk q := rfl

/-- `(orderIsoQuotientObject X).symm` sends `QuotientObject.mk q` to
`QuotientPoset.mk q (epimorphisms.infer_property q)`. -/
@[simp, grind =]
theorem orderIsoQuotientObject_symm_apply {X Q : C} (q : X ⟶ Q) [Epi q] :
    (orderIsoQuotientObject X).symm (QuotientObject.mk q) =
      mk q (epimorphisms.infer_property q) := rfl

end QuotientPoset

end SubobjectPosetAndDuality

section WellPoweredAndCowellpowered

/-- A morphism property `W₂` on `C` is `w`-subobject-well-powered if for every object `X : C`, the
`W₂`-subobject poset `SubobjectPoset W₂ X` is `w`-small. -/
@[pp_with_univ]
class IsSubobjectWellPowered.{w, v, u} {C : Type u} [Category.{v} C]
    (W₂ : _root_.CategoryTheory.MorphismProperty C) : Prop where
  /-- For every object `X : C`, `SubobjectPoset W₂ X` is `w`-small. -/
  small_subobjectPoset : ∀ X : C, Small.{w} (SubobjectPoset W₂ X)

attribute [instance] IsSubobjectWellPowered.small_subobjectPoset

/-- Definitional characterization of `IsSubobjectWellPowered W₂`. -/
@[grind =]
theorem isSubobjectWellPowered_iff.{w, v, u} {C : Type u} [Category.{v} C]
    (W₂ : _root_.CategoryTheory.MorphismProperty C) :
    IsSubobjectWellPowered.{w} W₂ ↔ ∀ X : C, Small.{w} (SubobjectPoset W₂ X) :=
  ⟨fun h ↦ h.small_subobjectPoset, fun h ↦ { small_subobjectPoset := h }⟩

/-- Subobject well-poweredness transfers downward along inclusions `W₂ ≤ W₂'`. -/
theorem IsSubobjectWellPowered.of_le.{w, v, u} {C : Type u} [Category.{v} C]
    {W₂ W₂' : _root_.CategoryTheory.MorphismProperty C} (h : W₂ ≤ W₂')
    [IsSubobjectWellPowered.{w} W₂'] :
    IsSubobjectWellPowered.{w} W₂ where
  small_subobjectPoset X := small_of_injective (SubobjectPoset.orderEmbeddingOfLE h X).injective

/-- The class `isomorphisms C` is unconditionally `w`-subobject-well-powered on every category
`C`. -/
instance instIsSubobjectWellPoweredIsomorphisms.{w, v, u} {C : Type u} [Category.{v} C] :
    IsSubobjectWellPowered.{w} (isomorphisms C) where
  small_subobjectPoset _ := inferInstance

/-- Every morphism property on a small category `C : Type u` is `u`-subobject-well-powered. -/
instance instIsSubobjectWellPoweredOfSmallCategory.{u} {C : Type u}
    [SmallCategory C] (W₂ : _root_.CategoryTheory.MorphismProperty C) :
    IsSubobjectWellPowered.{u} W₂ where
  small_subobjectPoset _ := inferInstance

/-- A morphism property `W₁` on `C` is `w`-quotient-cowellpowered if for every object `X : C`, the
`W₁`-quotient poset `QuotientPoset W₁ X` is `w`-small. -/
@[pp_with_univ]
class IsQuotientCowellpowered.{w, v, u} {C : Type u} [Category.{v} C]
    (W₁ : _root_.CategoryTheory.MorphismProperty C) : Prop where
  /-- For every object `X : C`, `QuotientPoset W₁ X` is `w`-small. -/
  small_quotientPoset : ∀ X : C, Small.{w} (QuotientPoset W₁ X)

attribute [instance] IsQuotientCowellpowered.small_quotientPoset

/-- Definitional characterization of `IsQuotientCowellpowered W₁`. -/
@[grind =]
theorem isQuotientCowellpowered_iff.{w, v, u} {C : Type u} [Category.{v} C]
    (W₁ : _root_.CategoryTheory.MorphismProperty C) :
    IsQuotientCowellpowered.{w} W₁ ↔ ∀ X : C, Small.{w} (QuotientPoset W₁ X) :=
  ⟨fun h ↦ h.small_quotientPoset, fun h ↦ { small_quotientPoset := h }⟩

/-- Quotient cowellpoweredness transfers downward along inclusions `W₁ ≤ W₁'`. -/
theorem IsQuotientCowellpowered.of_le.{w, v, u} {C : Type u} [Category.{v} C]
    {W₁ W₁' : _root_.CategoryTheory.MorphismProperty C} (h : W₁ ≤ W₁')
    [IsQuotientCowellpowered.{w} W₁'] :
    IsQuotientCowellpowered.{w} W₁ where
  small_quotientPoset X := small_of_injective (QuotientPoset.orderEmbeddingOfLE h X).injective

/-- The class `isomorphisms C` is unconditionally `w`-quotient-cowellpowered on every category
`C`. -/
instance instIsQuotientCowellpoweredIsomorphisms.{w, v, u} {C : Type u} [Category.{v} C] :
    IsQuotientCowellpowered.{w} (isomorphisms C) where
  small_quotientPoset _ := inferInstance

/-- Every morphism property on a small category `C : Type u` is `u`-quotient-cowellpowered. -/
instance instIsQuotientCowellpoweredOfSmallCategory.{u} {C : Type u}
    [SmallCategory C] (W₁ : _root_.CategoryTheory.MorphismProperty C) :
    IsQuotientCowellpowered.{u} W₁ where
  small_quotientPoset _ := inferInstance

/-- `W₂.op` is `w`-subobject-well-powered on `Cᵒᵖ` if and only if `W₂` is
`w`-quotient-cowellpowered on `C`. -/
theorem isSubobjectWellPowered_op_iff.{w, v, u} {C : Type u} [Category.{v} C]
    (W₂ : _root_.CategoryTheory.MorphismProperty C) :
    IsSubobjectWellPowered.{w} W₂.op ↔ IsQuotientCowellpowered.{w} W₂ := by
  rw [isSubobjectWellPowered_iff, isQuotientCowellpowered_iff]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · exact (small_congr (QuotientPoset.orderIsoSubobjectPosetOp W₂ X).toEquiv).mpr
      (h (Opposite.op X))
  · exact (small_congr (QuotientPoset.orderIsoSubobjectPosetOp W₂ X.unop).toEquiv).mp
      (h X.unop)

/-- `W₁.op` is `w`-quotient-cowellpowered on `Cᵒᵖ` if and only if `W₁` is
`w`-subobject-well-powered on `C`. -/
theorem isQuotientCowellpowered_op_iff.{w, v, u} {C : Type u} [Category.{v} C]
    (W₁ : _root_.CategoryTheory.MorphismProperty C) :
    IsQuotientCowellpowered.{w} W₁.op ↔ IsSubobjectWellPowered.{w} W₁ := by
  rw [isQuotientCowellpowered_iff, isSubobjectWellPowered_iff]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · exact (small_congr (SubobjectPoset.orderIsoQuotientPosetOp W₁ X).toEquiv).mpr
      (h (Opposite.op X))
  · exact (small_congr (SubobjectPoset.orderIsoQuotientPosetOp W₁ X.unop).toEquiv).mp
      (h X.unop)

/-- `W₂.unop` is `w`-subobject-well-powered on `C` if and only if `W₂` is
`w`-quotient-cowellpowered on `Cᵒᵖ`. -/
theorem isSubobjectWellPowered_unop_iff.{w, v, u} {C : Type u} [Category.{v} C]
    (W₂ : _root_.CategoryTheory.MorphismProperty Cᵒᵖ) :
    IsSubobjectWellPowered.{w} W₂.unop ↔ IsQuotientCowellpowered.{w} W₂ :=
  (isQuotientCowellpowered_op_iff.{w} W₂.unop).symm

/-- `W₁.unop` is `w`-quotient-cowellpowered on `C` if and only if `W₁` is
`w`-subobject-well-powered on `Cᵒᵖ`. -/
theorem isQuotientCowellpowered_unop_iff.{w, v, u} {C : Type u} [Category.{v} C]
    (W₁ : _root_.CategoryTheory.MorphismProperty Cᵒᵖ) :
    IsQuotientCowellpowered.{w} W₁.unop ↔ IsSubobjectWellPowered.{w} W₁ :=
  (isSubobjectWellPowered_op_iff.{w} W₁.unop).symm

/-- For a locally `w`-small category `C`, `monomorphisms C` is `w`-subobject-well-powered if and
only if `C` is `WellPowered.{w} C`. -/
theorem isSubobjectWellPowered_monomorphisms_iff_wellPowered.{w, v, u}
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C] :
    IsSubobjectWellPowered.{w} (monomorphisms C) ↔ WellPowered.{w} C := by
  rw [isSubobjectWellPowered_iff]
  refine ⟨fun h ↦ ⟨fun X ↦ ?_⟩, fun h X ↦ ?_⟩
  · exact (small_congr (SubobjectPoset.orderIsoSubobject X).toEquiv).mp (h X)
  · exact (small_congr (SubobjectPoset.orderIsoSubobject X).toEquiv).mpr
      (WellPowered.subobject_small X)

end WellPoweredAndCowellpowered

section TypeAndFiniteExamples

universe u

/-- Order isomorphism identifying `SubobjectPoset (monomorphisms (Type u)) X` with `Set X`. -/
@[expose]
noncomputable def Types.subobjectPosetEquivSet (X : Type u) :
    SubobjectPoset (monomorphisms (Type u)) X ≃o Set X :=
  (SubobjectPoset.orderIsoSubobject X).trans (Types.subobjectEquivSet X)

/-- `monomorphisms (Type u)` is `u`-subobject-well-powered. -/
instance instIsSubobjectWellPoweredMonomorphismsType :
    IsSubobjectWellPowered.{u} (monomorphisms (Type u)) :=
  (isSubobjectWellPowered_monomorphisms_iff_wellPowered.{u} (C := Type u)).mpr inferInstance

/-- Order isomorphism identifying `QuotientPoset (epimorphisms (Type u)) X` with
`OrderDual (Setoid X)` via kernel equivalence relations. -/
@[expose]
noncomputable def Types.quotientPosetEquivSetoidOp (X : Type u) :
    QuotientPoset (epimorphisms (Type u)) X ≃o OrderDual (Setoid X) := by
  have hwd : ∀ d' d : WQuotientRep (epimorphisms (Type u)) X, d' ≤ d → d ≤ d' →
      OrderDual.toDual (Setoid.ker d'.1.hom) = OrderDual.toDual (Setoid.ker d.1.hom) :=
    fun d' d ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ OrderDual.ofDual_inj.mp (Setoid.ext fun a b ↦
      ⟨fun hab ↦ by
        change d.1.hom a = d.1.hom b
        rw [← hh₂]
        exact congrArg h₂ hab,
       fun hab ↦ by
        change d'.1.hom a = d'.1.hom b
        rw [← hh₁]
        exact congrArg h₁ hab⟩)
  have hepi : ∀ s : Setoid X, epimorphisms (Type u) (TypeCat.ofHom (Quotient.mk s)) :=
    fun s ↦ (epi_iff_surjective _).mpr Quotient.mk_surjective
  let e : QuotientPoset (epimorphisms (Type u)) X ≃ OrderDual (Setoid X) :=
    { toFun := Quotient.lift
        (fun r : WQuotientRep (epimorphisms (Type u)) X ↦ OrderDual.toDual (Setoid.ker r.1.hom))
        fun d' d h ↦ hwd d' d h.1 h.2
      invFun := fun s ↦ QuotientPoset.mk (TypeCat.ofHom (Quotient.mk s.ofDual)) (hepi s.ofDual)
      left_inv := fun x ↦ by
        induction x using QuotientPoset.ind with
        | _ q hq =>
          have hsurj : Function.Surjective q := (epi_iff_surjective _).mp hq
          apply le_antisymm
          · rw [QuotientPoset.mk_le_mk_iff]
            refine ⟨TypeCat.ofHom fun y ↦
              Quotient.mk (Setoid.ker q) (Function.surjInv hsurj y), ?_⟩
            ext a
            exact Quotient.sound (Function.surjInv_eq hsurj (q a))
          · rw [QuotientPoset.mk_le_mk_iff]
            refine ⟨TypeCat.ofHom (Quotient.lift q fun _ _ hxy ↦ hxy), ?_⟩
            ext a
            rfl
      right_inv := fun s ↦ congrArg OrderDual.toDual (Setoid.ker_mk_eq s.ofDual) }
  exact
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        rcases Quotient.exists_rep x with ⟨⟨⟨_, Q₁, q₁⟩, hq₁⟩, rfl⟩
        rcases Quotient.exists_rep y with ⟨⟨⟨_, Q₂, q₂⟩, hq₂⟩, rfl⟩
        change OrderDual.toDual (Setoid.ker q₁) ≤ OrderDual.toDual (Setoid.ker q₂) ↔
          QuotientPoset.mk q₁ hq₁ ≤ QuotientPoset.mk q₂ hq₂
        rw [OrderDual.toDual_le_toDual, QuotientPoset.mk_le_mk_iff]
        refine ⟨fun hker ↦ ?_, fun ⟨h, hh⟩ {a b} hab ↦ ?_⟩
        · have hsurj₂ : Function.Surjective q₂ := (epi_iff_surjective _).mp hq₂
          refine ⟨TypeCat.ofHom fun z ↦ q₁ (Function.surjInv hsurj₂ z), ?_⟩
          ext a
          exact hker (Function.surjInv_eq hsurj₂ (q₂ a))
        · change q₁ a = q₁ b
          rw [← hh]
          exact congrArg h hab }

/-- `epimorphisms (Type u)` is `u`-quotient-cowellpowered. -/
instance instIsQuotientCowellpoweredEpimorphismsType :
    IsQuotientCowellpowered.{u} (epimorphisms (Type u)) where
  small_quotientPoset X :=
    (small_congr (Types.quotientPosetEquivSetoidOp X).toEquiv).mpr inferInstance

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x :=
  match x with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

@[elab_as_elim]
private lemma fin5_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (x : Fin 5) : P x :=
  match x with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

private noncomputable def setoidFin3EquivFin5 : Setoid (Fin 3) ≃ Fin 5 := by
  classical
  let toFun : Setoid (Fin 3) → Fin 5 := fun s ↦
    if s.r 0 1 then (if s.r 0 2 then 4 else 1)
    else (if s.r 0 2 then 2 else if s.r 1 2 then 3 else 0)
  let invFun : Fin 5 → Setoid (Fin 3)
    | 0 => ⊥
    | 1 => Setoid.ker (fun x : Fin 3 ↦ decide (x = 2))
    | 2 => Setoid.ker (fun x : Fin 3 ↦ decide (x = 1))
    | 3 => Setoid.ker (fun x : Fin 3 ↦ decide (x = 0))
    | 4 => ⊤
  refine ⟨toFun, invFun, fun s ↦ ?_, fun k ↦ ?_⟩
  · by_cases h01 : s.r 0 1 <;> by_cases h02 : s.r 0 2 <;> by_cases h12 : s.r 1 2
    · have hinv : invFun (toFun s) = ⊤ := by simp [toFun, invFun, h01, h02]
      have h10 : s.r 1 0 := s.symm h01
      have h20 : s.r 2 0 := s.symm h02
      have h21 : s.r 2 1 := s.symm h12
      rw [hinv]
      ext a b
      induction a using fin3_cases <;> induction b using fin3_cases <;>
        simp_all [Setoid.top_def]
    · exact False.elim (h12 (s.trans (s.symm h01) h02))
    · exact False.elim (h02 (s.trans h01 h12))
    · have hinv : invFun (toFun s) = Setoid.ker (fun x : Fin 3 ↦ decide (x = 2)) := by
        simp [toFun, invFun, h01, h02]
      have h10 : s.r 1 0 := s.symm h01
      have h20 : ¬ s.r 2 0 := fun h ↦ h02 (s.symm h)
      have h21 : ¬ s.r 2 1 := fun h ↦ h12 (s.symm h)
      rw [hinv]
      ext a b
      induction a using fin3_cases <;> induction b using fin3_cases <;>
        simp_all [Setoid.ker_def]
    · exact False.elim (h01 (s.trans h02 (s.symm h12)))
    · have hinv : invFun (toFun s) = Setoid.ker (fun x : Fin 3 ↦ decide (x = 1)) := by
        simp [toFun, invFun, h01, h02]
      have h10 : ¬ s.r 1 0 := fun h ↦ h01 (s.symm h)
      have h20 : s.r 2 0 := s.symm h02
      have h21 : ¬ s.r 2 1 := fun h ↦ h12 (s.symm h)
      rw [hinv]
      ext a b
      induction a using fin3_cases <;> induction b using fin3_cases <;>
        simp_all [Setoid.ker_def]
    · have hinv : invFun (toFun s) = Setoid.ker (fun x : Fin 3 ↦ decide (x = 0)) := by
        simp [toFun, invFun, h01, h02, h12]
      have h10 : ¬ s.r 1 0 := fun h ↦ h01 (s.symm h)
      have h20 : ¬ s.r 2 0 := fun h ↦ h02 (s.symm h)
      have h21 : s.r 2 1 := s.symm h12
      rw [hinv]
      ext a b
      induction a using fin3_cases <;> induction b using fin3_cases <;>
        simp_all [Setoid.ker_def]
    · have hinv : invFun (toFun s) = ⊥ := by
        simp [toFun, invFun, h01, h02, h12]
      have h10 : ¬ s.r 1 0 := fun h ↦ h01 (s.symm h)
      have h20 : ¬ s.r 2 0 := fun h ↦ h02 (s.symm h)
      have h21 : ¬ s.r 2 1 := fun h ↦ h12 (s.symm h)
      rw [hinv]
      ext a b
      induction a using fin3_cases <;> induction b using fin3_cases <;>
        simp_all
  · induction k using fin5_cases
    · exact Fin.ext (by simp [toFun, invFun])
    · exact Fin.ext (by simp [toFun, invFun, Setoid.ker_def])
    · exact Fin.ext (by simp [toFun, invFun, Setoid.ker_def])
    · exact Fin.ext (by simp [toFun, invFun, Setoid.ker_def])
    · exact Fin.ext (by simp [toFun, invFun, Setoid.top_def])

/-- On `ULift.{u} (Fin 3)` in `Type u`, the monomorphism subobject poset has cardinality `8`. -/
theorem natCard_subobjectPoset_uliftFin3 :
    Nat.card (SubobjectPoset (monomorphisms (Type u)) (ULift.{u} (Fin 3))) = 8 := by
  rw [Nat.card_congr (Types.subobjectPosetEquivSet (ULift.{u} (Fin 3))).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_ulift, Fintype.card_fin]
  decide

/-- On `ULift.{u} (Fin 3)` in `Type u`, the epimorphism quotient poset has cardinality `5` (the
third Bell number), separating it from the `8`-element subobject poset. -/
theorem natCard_quotientPoset_uliftFin3 :
    Nat.card (QuotientPoset (epimorphisms (Type u)) (ULift.{u} (Fin 3))) = 5 := by
  let eSetoid : Setoid (ULift.{u} (Fin 3)) ≃ Setoid (Fin 3) :=
    { toFun := fun s ↦
        ⟨fun a b ↦ s.r (ULift.up a) (ULift.up b),
          ⟨fun _ ↦ s.refl _, fun h ↦ s.symm h, fun h₁ h₂ ↦ s.trans h₁ h₂⟩⟩
      invFun := fun s ↦
        ⟨fun a b ↦ s.r a.down b.down,
          ⟨fun _ ↦ s.refl _, fun h ↦ s.symm h, fun h₁ h₂ ↦ s.trans h₁ h₂⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : QuotientPoset (epimorphisms (Type u)) (ULift.{u} (Fin 3)) ≃ Fin 5 :=
    ((Types.quotientPosetEquivSetoidOp (ULift.{u} (Fin 3))).toEquiv.trans
      OrderDual.ofDual).trans (eSetoid.trans setoidFin3EquivFin5)
  rw [Nat.card_congr e, Nat.card_fin]

private def injFinToUliftFin3 (k : ℕ) : ULift.{u} (Fin k) ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up ⟨x.down.val % 3, Nat.mod_lt _ (by decide)⟩

private lemma mono_injFinToUliftFin3_zero :
    monomorphisms (Type u) (injFinToUliftFin3.{u} 0) :=
  (mono_iff_injective _).mpr fun x ↦ Fin.elim0 x.down

private lemma mono_injFinToUliftFin3_one :
    monomorphisms (Type u) (injFinToUliftFin3.{u} 1) :=
  (mono_iff_injective _).mpr fun x y _ ↦ by
    ext
    exact congrArg Fin.val (Subsingleton.elim x.down y.down)

private lemma mono_injFinToUliftFin3_two :
    monomorphisms (Type u) (injFinToUliftFin3.{u} 2) :=
  (mono_iff_injective _).mpr fun x y h ↦ by
    have hx : x.down.val < 2 := x.down.isLt
    have hy : y.down.val < 2 := y.down.isLt
    have hval := congrArg Fin.val (ULift.up.inj h)
    dsimp [injFinToUliftFin3] at hval
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    ext
    exact hval

/-- Strict `4`-element chain `s₀ < s₁ < s₂ < s₃` in
`SubobjectPoset (monomorphisms (Type u)) (ULift.{u} (Fin 3))`. -/
theorem exists_strictChain_subobjectPoset_uliftFin3 :
    ∃ s₀ s₁ s₂ s₃ : SubobjectPoset (monomorphisms (Type u)) (ULift.{u} (Fin 3)),
      s₀ < s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ := by
  let s₀ := SubobjectPoset.mk (injFinToUliftFin3.{u} 0) mono_injFinToUliftFin3_zero
  let s₁ := SubobjectPoset.mk (injFinToUliftFin3.{u} 1) mono_injFinToUliftFin3_one
  let s₂ := SubobjectPoset.mk (injFinToUliftFin3.{u} 2) mono_injFinToUliftFin3_two
  let s₃ : SubobjectPoset (monomorphisms (Type u)) (ULift.{u} (Fin 3)) := ⊤
  refine ⟨s₀, s₁, s₂, s₃, ?_, ?_, ?_⟩
  · rw [lt_iff_le_not_ge, SubobjectPoset.mk_le_mk_iff, SubobjectPoset.mk_le_mk_iff]
    refine ⟨⟨TypeCat.ofHom fun x ↦ Fin.elim0 x.down, ?_⟩, ?_⟩
    · ext x
      exact Fin.elim0 x.down
    · rintro ⟨h, _⟩
      exact Fin.elim0 (h (ULift.up 0)).down
  · rw [lt_iff_le_not_ge, SubobjectPoset.mk_le_mk_iff, SubobjectPoset.mk_le_mk_iff]
    refine ⟨⟨TypeCat.ofHom fun x ↦ ULift.up ⟨x.down.val, by omega⟩, rfl⟩, ?_⟩
    rintro ⟨h, hh⟩
    have hval := congrArg (fun f ↦ (f (ULift.up 1)).down.val) hh
    change (h (ULift.up 1)).down.val % 3 = 1 % 3 at hval
    have : (h (ULift.up 1)).down.val < 1 := (h (ULift.up 1)).down.isLt
    omega
  · rw [SubobjectPoset.mk_lt_top_iff_of_le_monomorphisms le_rfl]
    intro hiso
    obtain ⟨x, hx⟩ := ((isIso_iff_bijective _).mp hiso).2 (ULift.up 2)
    have hxlt : x.down.val < 2 := x.down.isLt
    have hval := congrArg (fun z : ULift.{u} (Fin 3) ↦ z.down.val) hx
    change x.down.val % 3 = 2 at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega

private def surjFin3ToUliftUnit : ULift.{u} (Fin 3) ⟶ ULift.{u} PUnit :=
  TypeCat.ofHom fun _ ↦ ULift.up PUnit.unit

private def surjFin3ToUliftBool : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)

private lemma epi_surjFin3ToUliftUnit :
    epimorphisms (Type u) surjFin3ToUliftUnit.{u} :=
  (epi_iff_surjective _).mpr fun ⟨_⟩ ↦ ⟨ULift.up 0, rfl⟩

private lemma epi_surjFin3ToUliftBool :
    epimorphisms (Type u) surjFin3ToUliftBool.{u} :=
  (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by
    cases b
    · exact ⟨ULift.up 1, rfl⟩
    · exact ⟨ULift.up 0, rfl⟩

/-- Strict `3`-element chain `q₀ < q₁ < q₂` in
`QuotientPoset (epimorphisms (Type u)) (ULift.{u} (Fin 3))`. -/
theorem exists_strictChain_quotientPoset_uliftFin3 :
    ∃ q₀ q₁ q₂ : QuotientPoset (epimorphisms (Type u)) (ULift.{u} (Fin 3)),
      q₀ < q₁ ∧ q₁ < q₂ := by
  let q₀ := QuotientPoset.mk surjFin3ToUliftUnit.{u} epi_surjFin3ToUliftUnit
  let q₁ := QuotientPoset.mk surjFin3ToUliftBool.{u} epi_surjFin3ToUliftBool
  let q₂ : QuotientPoset (epimorphisms (Type u)) (ULift.{u} (Fin 3)) := ⊤
  refine ⟨q₀, q₁, q₂, ?_, ?_⟩
  · rw [lt_iff_le_not_ge, QuotientPoset.mk_le_mk_iff, QuotientPoset.mk_le_mk_iff]
    refine ⟨⟨TypeCat.ofHom fun _ ↦ ULift.up PUnit.unit, rfl⟩, ?_⟩
    rintro ⟨h, hh⟩
    have h0 := congrArg (fun f ↦ (f (ULift.up 0)).down) hh
    have h1 := congrArg (fun f ↦ (f (ULift.up 1)).down) hh
    change (h (ULift.up PUnit.unit)).down = true at h0
    change (h (ULift.up PUnit.unit)).down = false at h1
    exact absurd (h0.symm.trans h1) (by decide)
  · rw [QuotientPoset.mk_lt_top_iff_of_le_epimorphisms le_rfl]
    intro hiso
    have heq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
      ((isIso_iff_bijective _).mp hiso).1 rfl
    exact absurd (congrArg Fin.val (ULift.up.inj heq)) (by decide)

/-- Strict `3`-element chain in `SubobjectPoset (monomorphisms (Fin 3)) (2 : Fin 3)` on the
thin `3`-object category `Fin 3`, separating `monomorphisms (Fin 3)` from the subsingleton
`SubobjectPoset (isomorphisms (Fin 3)) (2 : Fin 3)`. -/
theorem exists_strictChain_subobjectPoset_fin3 :
    ∃ s₀ s₁ s₂ : SubobjectPoset (monomorphisms (Fin 3)) (2 : Fin 3),
      s₀ < s₁ ∧ s₁ < s₂ := by
  let f₀₂ : (0 : Fin 3) ⟶ 2 := homOfLE (by decide)
  let f₁₂ : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
  let s₀ := SubobjectPoset.mk f₀₂ (monomorphisms.infer_property f₀₂)
  let s₁ := SubobjectPoset.mk f₁₂ (monomorphisms.infer_property f₁₂)
  let s₂ : SubobjectPoset (monomorphisms (Fin 3)) (2 : Fin 3) := ⊤
  refine ⟨s₀, s₁, s₂, ?_, ?_⟩
  · rw [lt_iff_le_not_ge, SubobjectPoset.mk_le_mk_iff, SubobjectPoset.mk_le_mk_iff]
    refine ⟨⟨homOfLE (by decide), rfl⟩, ?_⟩
    rintro ⟨h, _⟩
    exact absurd (leOfHom h) (by decide)
  · rw [SubobjectPoset.mk_lt_top_iff_of_le_monomorphisms le_rfl]
    intro hiso
    exact absurd (leOfHom (inv f₁₂)) (by decide)

/-- Strict `3`-element chain in `QuotientPoset (epimorphisms (Fin 3)) (0 : Fin 3)` on the
thin `3`-object category `Fin 3`, separating `epimorphisms (Fin 3)` from the subsingleton
`QuotientPoset (isomorphisms (Fin 3)) (0 : Fin 3)`. -/
theorem exists_strictChain_quotientPoset_fin3 :
    ∃ q₀ q₁ q₂ : QuotientPoset (epimorphisms (Fin 3)) (0 : Fin 3),
      q₀ < q₁ ∧ q₁ < q₂ := by
  let f₀₂ : (0 : Fin 3) ⟶ 2 := homOfLE (by decide)
  let f₀₁ : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
  let q₀ := QuotientPoset.mk f₀₂ (epimorphisms.infer_property f₀₂)
  let q₁ := QuotientPoset.mk f₀₁ (epimorphisms.infer_property f₀₁)
  let q₂ : QuotientPoset (epimorphisms (Fin 3)) (0 : Fin 3) := ⊤
  refine ⟨q₀, q₁, q₂, ?_, ?_⟩
  · rw [lt_iff_le_not_ge, QuotientPoset.mk_le_mk_iff, QuotientPoset.mk_le_mk_iff]
    refine ⟨⟨homOfLE (by decide), rfl⟩, ?_⟩
    rintro ⟨h, _⟩
    exact absurd (leOfHom h) (by decide)
  · rw [QuotientPoset.mk_lt_top_iff_of_le_epimorphisms le_rfl]
    intro hiso
    exact absurd (leOfHom (inv f₀₁)) (by decide)

/-- On the thin `3`-object category `Fin 3`, the monomorphism subobject poset of `2` has
cardinality `3`, whereas the isomorphism subobject poset of `2` has cardinality `1`. -/
theorem natCard_subobjectPoset_fin3 :
    Nat.card (SubobjectPoset (monomorphisms (Fin 3)) (2 : Fin 3)) = 3 ∧
      Nat.card (SubobjectPoset (isomorphisms (Fin 3)) (2 : Fin 3)) = 1 := by
  let e : SubobjectPoset (monomorphisms (Fin 3)) (2 : Fin 3) ≃ Fin 3 :=
    { toFun := Quotient.lift (fun d ↦ d.1.left)
        fun _ _ ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ ↦ le_antisymm (leOfHom h₁) (leOfHom h₂)
      invFun := fun a ↦
        SubobjectPoset.mk (homOfLE (Fin.le_last a)) (monomorphisms.infer_property _)
      left_inv := fun x ↦ by
        induction x using SubobjectPoset.ind with
        | _ m hm =>
          exact le_antisymm
            (SubobjectPoset.mk_le_mk_iff.mpr ⟨𝟙 _, Subsingleton.elim _ _⟩)
            (SubobjectPoset.mk_le_mk_iff.mpr ⟨𝟙 _, Subsingleton.elim _ _⟩)
      right_inv := fun _ ↦ rfl }
  have : Nonempty (SubobjectPoset (isomorphisms (Fin 3)) (2 : Fin 3)) := ⟨⊤⟩
  exact ⟨by rw [Nat.card_congr e, Nat.card_fin], Nat.card_unique⟩

/-- On the thin `3`-object category `Fin 3`, the epimorphism quotient poset of `0` has
cardinality `3`, whereas the isomorphism quotient poset of `0` has cardinality `1`. -/
theorem natCard_quotientPoset_fin3 :
    Nat.card (QuotientPoset (epimorphisms (Fin 3)) (0 : Fin 3)) = 3 ∧
      Nat.card (QuotientPoset (isomorphisms (Fin 3)) (0 : Fin 3)) = 1 := by
  let e : QuotientPoset (epimorphisms (Fin 3)) (0 : Fin 3) ≃ Fin 3 :=
    { toFun := Quotient.lift (fun r ↦ r.1.right)
        fun _ _ ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩ ↦ le_antisymm (leOfHom h₂) (leOfHom h₁)
      invFun := fun a ↦
        QuotientPoset.mk (homOfLE (Fin.zero_le a)) (epimorphisms.infer_property _)
      left_inv := fun x ↦ by
        induction x using QuotientPoset.ind with
        | _ q hq =>
          exact le_antisymm
            (QuotientPoset.mk_le_mk_iff.mpr ⟨𝟙 _, Subsingleton.elim _ _⟩)
            (QuotientPoset.mk_le_mk_iff.mpr ⟨𝟙 _, Subsingleton.elim _ _⟩)
      right_inv := fun _ ↦ rfl }
  have : Nonempty (QuotientPoset (isomorphisms (Fin 3)) (0 : Fin 3)) := ⟨⊤⟩
  exact ⟨by rw [Nat.card_congr e, Nat.card_fin], Nat.card_unique⟩

/-- Counterexample showing that `SubobjectPoset W₂ X` is not in general order-isomorphic to
`OrderDual (QuotientPoset W₂.op (Opposite.op X))`: on `WalkingCospan` with
`W₂ = monomorphisms WalkingCospan` and `X = WalkingCospan.none`, `OrderDual (QuotientPoset ...)`
has a least element `OrderDual.toDual ⊤`, whereas `SubobjectPoset W₂ X` has two incomparable
proper subobjects (`inl` and `inr`) and no least element. -/
theorem exists_not_orderIso_orderDual_quotientPosetOp :
    ∃ (C : Type) (_ : Category.{0} C) (W₂ : _root_.CategoryTheory.MorphismProperty C) (X : C),
      IsEmpty (SubobjectPoset W₂ X ≃o OrderDual (QuotientPoset W₂.op (Opposite.op X))) := by
  refine ⟨WalkingCospan, inferInstance, monomorphisms WalkingCospan, (none : WalkingCospan),
    ⟨fun φ ↦ ?_⟩⟩
  let bot : SubobjectPoset (monomorphisms WalkingCospan) (none : WalkingCospan) :=
    φ.symm (OrderDual.toDual (⊤ : QuotientPoset (monomorphisms WalkingCospan).op
      (Opposite.op (none : WalkingCospan))))
  have hbot :
      ∀ y : SubobjectPoset (monomorphisms WalkingCospan) (none : WalkingCospan), bot ≤ y :=
    fun y ↦ by
      rw [← φ.le_iff_le]
      simp only [bot, OrderIso.apply_symm_apply]
      exact OrderDual.toDual_le_toDual.mpr le_top
  rcases Quotient.exists_rep bot with ⟨⟨⟨Y, _, m⟩, hm⟩, hrep⟩
  have hbot_eq : bot = SubobjectPoset.mk m hm := hrep.symm
  have hleL := hbot (SubobjectPoset.mk (WidePullbackShape.Hom.term WalkingPair.left)
    (monomorphisms.infer_property _))
  have hleR := hbot (SubobjectPoset.mk (WidePullbackShape.Hom.term WalkingPair.right)
    (monomorphisms.infer_property _))
  rw [hbot_eq, SubobjectPoset.mk_le_mk_iff] at hleL hleR
  obtain ⟨hL, _⟩ := hleL
  obtain ⟨hR, _⟩ := hleR
  rcases Y with _ | p
  · cases hL
  · cases p
    · cases hR
    · cases hL

private inductive LargeCospanObj : Type (u + 1)
  | base : LargeCospanObj
  | branch : Type u → LargeCospanObj

private def largeCospanRel : LargeCospanObj.{u} → LargeCospanObj.{u} → Prop
  | .base, .base => True
  | .branch _, .base => True
  | .branch A, .branch B => A = B
  | .base, .branch _ => False

private lemma largeCospanRel_refl : (X : LargeCospanObj.{u}) → largeCospanRel X X
  | .base => trivial
  | .branch _ => rfl

private lemma largeCospanRel_trans :
    ∀ {X Y Z : LargeCospanObj.{u}},
      largeCospanRel X Y → largeCospanRel Y Z → largeCospanRel X Z
  | .base, .base, .base, _, _ => trivial
  | .branch _, .base, .base, _, _ => trivial
  | .branch _, .branch _, .base, _, _ => trivial
  | .branch _, .branch _, .branch _, h₁, h₂ => h₁.trans h₂
  | .base, .branch _, _, h, _ => False.elim h
  | .branch _, .base, .branch _, _, h => False.elim h

private instance instCategoryLargeCospanObj : Category.{0} LargeCospanObj.{u} where
  Hom X Y := PLift (largeCospanRel X Y)
  id X := ⟨largeCospanRel_refl X⟩
  comp f g := ⟨largeCospanRel_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private instance instIsThinLargeCospanObj : Quiver.IsThin LargeCospanObj.{u} := fun X Y ↦
  inferInstanceAs (Subsingleton (PLift (largeCospanRel X Y)))

/-- Existence of a proper factorization system `(W₁, W₂)` on a locally small category `C` where
`W₁` is `u`-subobject-well-powered (`IsSubobjectWellPowered.{u} W₁`) while `W₂` fails to be
`u`-subobject-well-powered (`¬ IsSubobjectWellPowered.{u} W₂`). -/
theorem exists_isProperFactorization_not_isSubobjectWellPowered :
    ∃ (C : Type (u + 1)) (_ : Category.{0} C)
      (W₁ W₂ : _root_.CategoryTheory.MorphismProperty C),
      IsProperFactorization W₁ W₂ ∧
        IsSubobjectWellPowered.{u} W₁ ∧ ¬ IsSubobjectWellPowered.{u} W₂ := by
  refine ⟨LargeCospanObj.{u}, inferInstance,
    isomorphisms LargeCospanObj.{u}, monomorphisms LargeCospanObj.{u},
    isProperFactorization_isomorphisms_monomorphisms_of_isThin, inferInstance, fun hwp ↦ ?_⟩
  have hsmall :
      Small.{u} (SubobjectPoset (monomorphisms LargeCospanObj.{u}) LargeCospanObj.base) :=
    hwp.small_subobjectPoset LargeCospanObj.base
  let emb : Type u → SubobjectPoset (monomorphisms LargeCospanObj.{u}) LargeCospanObj.base :=
    fun A ↦ SubobjectPoset.mk (⟨trivial⟩ : LargeCospanObj.branch A ⟶ LargeCospanObj.base)
      (monomorphisms.infer_property _)
  have hinj : Function.Injective emb := fun A B hab ↦ by
    have hle : emb A ≤ emb B := hab.le
    rw [SubobjectPoset.mk_le_mk_iff] at hle
    obtain ⟨h, _⟩ := hle
    exact h.down
  exact not_small_type.{u, u} (small_of_injective hinj)

/-- Existence of a proper factorization system `(W₁, W₂)` on a locally small category `C` where
`W₂` is `u`-quotient-cowellpowered (`IsQuotientCowellpowered.{u} W₂`) while `W₁` fails to be
`u`-quotient-cowellpowered (`¬ IsQuotientCowellpowered.{u} W₁`). -/
theorem exists_isProperFactorization_not_isQuotientCowellpowered :
    ∃ (C : Type (u + 1)) (_ : Category.{0} C)
      (W₁ W₂ : _root_.CategoryTheory.MorphismProperty C),
      IsProperFactorization W₁ W₂ ∧
        IsQuotientCowellpowered.{u} W₂ ∧ ¬ IsQuotientCowellpowered.{u} W₁ := by
  refine ⟨LargeCospanObj.{u}ᵒᵖ, inferInstance,
    epimorphisms LargeCospanObj.{u}ᵒᵖ, isomorphisms LargeCospanObj.{u}ᵒᵖ,
    isProperFactorization_epimorphisms_isomorphisms_of_isThin, inferInstance, fun hcwp ↦ ?_⟩
  have hsmall :
      Small.{u} (QuotientPoset (epimorphisms LargeCospanObj.{u}ᵒᵖ)
        (Opposite.op (LargeCospanObj.base : LargeCospanObj.{u}))) :=
    hcwp.small_quotientPoset (Opposite.op LargeCospanObj.base)
  let emb : Type u → QuotientPoset (epimorphisms LargeCospanObj.{u}ᵒᵖ)
      (Opposite.op (LargeCospanObj.base : LargeCospanObj.{u})) :=
    fun A ↦ QuotientPoset.mk
      (Quiver.Hom.op (⟨trivial⟩ : LargeCospanObj.branch A ⟶ LargeCospanObj.base))
      (epimorphisms.infer_property _)
  have hinj : Function.Injective emb := fun A B hab ↦ by
    have hle : emb B ≤ emb A := hab.ge
    rw [QuotientPoset.mk_le_mk_iff] at hle
    obtain ⟨h, _⟩ := hle
    exact h.unop.down.symm
  exact not_small_type.{u, u} (small_of_injective hinj)

end TypeAndFiniteExamples

end MorphismProperty

end PaperLib.CategoryTheory
