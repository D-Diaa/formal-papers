module

public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Unique Diagonal Lifting and Unique Lifting Classes

This module develops the unique diagonal lifting property
(`CategoryTheory.HasUniqueLiftingProperty`) for pairs of morphisms in an arbitrary category,
together with the induced unique left and right
lifting operators (`CategoryTheory.MorphismProperty.ullp` and
`CategoryTheory.MorphismProperty.urlp`) on morphism properties.

## Main declarations
- `CategoryTheory.HasUniqueLiftingProperty`, `CategoryTheory.hasUniqueLiftingProperty_iff`,
  `CategoryTheory.Arrow.hasUniqueLiftingProperty_iff`: unique diagonal lifting property for a pair
  of morphisms, characterized both by unique fillers of commutative squares and by unique lift
  structures in the arrow category.
- `HasUniqueLiftingProperty.of_epi`, `HasUniqueLiftingProperty.of_mono`,
  `HasUniqueLiftingProperty.of_left_iso`, `HasUniqueLiftingProperty.of_right_iso`,
  `HasUniqueLiftingProperty.of_comp_left`, `HasUniqueLiftingProperty.of_comp_right`,
  `HasUniqueLiftingProperty.of_precomp`, `HasUniqueLiftingProperty.of_postcomp`,
  `HasUniqueLiftingProperty.op`, `HasUniqueLiftingProperty.unop`,
  `HasUniqueLiftingProperty.of_retract`, `CategoryTheory.IsPushout.hasUniqueLiftingProperty`,
  `CategoryTheory.IsPullback.hasUniqueLiftingProperty`,
  `CategoryTheory.Adjunction.hasUniqueLiftingProperty_iff`,
  `CategoryTheory.Functor.hasUniqueLiftingProperty_iff_of_isEquivalence`,
  `CategoryTheory.hasUniqueLiftingProperty_self_iff`: closure of unique diagonal lifting under
  epimorphisms/monomorphisms, isomorphisms, composition, cancellation, opposite categories, arrow
  retracts, pushouts/pullbacks, coproducts/products, adjunctions, equivalences, and
  self-orthogonality.
- `MorphismProperty.ullp`, `MorphismProperty.urlp`, `MorphismProperty.le_ullp_iff_le_urlp`,
  `MorphismProperty.gc_ullp_urlp`, `MorphismProperty.ullp_eq_llp_of_le_monomorphisms`,
  `MorphismProperty.urlp_eq_rlp_of_le_epimorphisms`, `MorphismProperty.ullp_hasOfPrecompProperty`,
  `MorphismProperty.urlp_hasOfPostcompProperty`, `CategoryTheory.Adjunction.urlp_strictMap`,
  `CategoryTheory.Adjunction.ullp_strictMap`, `CategoryTheory.Adjunction.urlp_map`,
  `CategoryTheory.Adjunction.ullp_map`: unique left and right lifting morphism properties, their
  Galois connection, stability under retracts, composition, (co)base change, (co)products, and
  one-sided cancellation, self-intersection with isomorphisms, and transfer along adjunctions and
  equivalences.
-/

@[expose] public section

universe w v v' u u'

namespace CategoryTheory

open Category Limits

section UniqueLifting

variable {C : Type*} [Category* C]

/-- Unique diagonal lifting property for `i : A ⟶ B` against `p : X ⟶ Y`: every commutative
square with left map `i` and right map `p` admits a unique diagonal filler. -/
class HasUniqueLiftingProperty {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    Prop extends HasLiftingProperty i p where
  /-- Uniqueness of diagonal lifts for any commutative square from `i` to `p`. -/
  subsingleton_liftStruct {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f i p g) :
    Subsingleton sq.LiftStruct

/-- Characterization of `HasUniqueLiftingProperty` via unique existence of a diagonal filler in
every commutative square. -/
@[simp, grind =]
theorem hasUniqueLiftingProperty_iff {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty i p ↔
      ∀ {f : A ⟶ X} {g : B ⟶ Y}, f ≫ p = i ≫ g →
        ∃! l : B ⟶ X, i ≫ l = f ∧ l ≫ p = g := by
  refine ⟨fun h {f g} hfg ↦ ?_, fun h ↦ ?_⟩
  · let sq : CommSq f i p g := ⟨hfg⟩
    have : HasLiftingProperty i p := h.toHasLiftingProperty
    have hsub : Subsingleton sq.LiftStruct := h.subsingleton_liftStruct sq
    refine ⟨sq.lift, ⟨sq.fac_left, sq.fac_right⟩, fun l ⟨hl₁, hl₂⟩ ↦ ?_⟩
    exact congrArg CommSq.LiftStruct.l
      (@Subsingleton.elim _ hsub ⟨l, hl₁, hl₂⟩ ⟨sq.lift, sq.fac_left, sq.fac_right⟩)
  · refine
      { toHasLiftingProperty := ⟨fun sq ↦ ?_⟩
        subsingleton_liftStruct := fun sq ↦ ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext ?_⟩ }
    · obtain ⟨l, ⟨hl₁, hl₂⟩, _⟩ := h sq.w
      exact ⟨⟨⟨l, hl₁, hl₂⟩⟩⟩
    · obtain ⟨_, _, huniq⟩ := h sq.w
      exact (huniq l₁.l ⟨l₁.fac_left, l₁.fac_right⟩).trans
        (huniq l₂.l ⟨l₂.fac_left, l₂.fac_right⟩).symm

namespace HasUniqueLiftingProperty

/-- Every commutative square between morphisms satisfying `HasUniqueLiftingProperty` has at most
one diagonal lift structure. -/
instance instSubsingletonLiftStruct {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y}
    [h : HasUniqueLiftingProperty i p] {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f i p g) :
    Subsingleton sq.LiftStruct :=
  h.subsingleton_liftStruct sq

/-- Two diagonal fillers of the same commutative square from `i` to `p` are equal whenever
`HasUniqueLiftingProperty i p` holds. -/
lemma lift_eq_of_fac {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y} [HasUniqueLiftingProperty i p]
    {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f i p g) (l₁ l₂ : B ⟶ X)
    (hl₁_left : i ≫ l₁ = f) (hl₁_right : l₁ ≫ p = g)
    (hl₂_left : i ≫ l₂ = f) (hl₂_right : l₂ ≫ p = g) : l₁ = l₂ :=
  congrArg CommSq.LiftStruct.l
    (Subsingleton.elim (⟨l₁, hl₁_left, hl₁_right⟩ : sq.LiftStruct) ⟨l₂, hl₂_left, hl₂_right⟩)

/-- An epimorphism `i` with the left lifting property against `p` automatically has the unique left
lifting property against `p`. -/
theorem of_epi {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) [HasLiftingProperty i p] [Epi i] :
    HasUniqueLiftingProperty i p where
  subsingleton_liftStruct _ :=
    ⟨fun l₁ l₂ ↦
      CommSq.LiftStruct.ext <| (cancel_epi i).mp (l₁.fac_left.trans l₂.fac_left.symm)⟩

/-- If `p` is a monomorphism and `i` has the left lifting property against `p`, then `i` has the
unique left lifting property against `p`. -/
theorem of_mono {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) [HasLiftingProperty i p] [Mono p] :
    HasUniqueLiftingProperty i p where
  subsingleton_liftStruct _ :=
    ⟨fun l₁ l₂ ↦
      CommSq.LiftStruct.ext <| (cancel_mono p).mp (l₁.fac_right.trans l₂.fac_right.symm)⟩

/-- Isomorphisms on the left satisfy `HasUniqueLiftingProperty` against every morphism. -/
instance (priority := 100) of_left_iso {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) [IsIso i] :
    HasUniqueLiftingProperty i p :=
  of_epi i p

/-- Isomorphisms on the right satisfy `HasUniqueLiftingProperty` against every morphism. -/
instance (priority := 100) of_right_iso {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) [IsIso p] :
    HasUniqueLiftingProperty i p :=
  of_mono i p

/-- Dualizes `HasUniqueLiftingProperty i p` in `C` to `HasUniqueLiftingProperty p.op i.op` in
`Cᵒᵖ`. -/
theorem op {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y} (h : HasUniqueLiftingProperty i p) :
    HasUniqueLiftingProperty p.op i.op where
  toHasLiftingProperty := h.toHasLiftingProperty.op
  subsingleton_liftStruct sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| Quiver.Hom.unop_inj <| by
    have : HasUniqueLiftingProperty i.op.unop p.op.unop := h
    exact lift_eq_of_fac sq.unop l₁.l.unop l₂.l.unop
      (congrArg Quiver.Hom.unop l₁.fac_right) (congrArg Quiver.Hom.unop l₁.fac_left)
      (congrArg Quiver.Hom.unop l₂.fac_right) (congrArg Quiver.Hom.unop l₂.fac_left)⟩

/-- Dualizes `HasUniqueLiftingProperty i p` in `Cᵒᵖ` to `HasUniqueLiftingProperty p.unop i.unop`
in `C`. -/
theorem unop {A B X Y : Cᵒᵖ} {i : A ⟶ B} {p : X ⟶ Y} (h : HasUniqueLiftingProperty i p) :
    HasUniqueLiftingProperty p.unop i.unop where
  toHasLiftingProperty := h.toHasLiftingProperty.unop
  subsingleton_liftStruct sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| Quiver.Hom.op_inj <| by
    have : HasUniqueLiftingProperty i.unop.op p.unop.op := h
    exact lift_eq_of_fac sq.op l₁.l.op l₂.l.op
      (congrArg Quiver.Hom.op l₁.fac_right) (congrArg Quiver.Hom.op l₁.fac_left)
      (congrArg Quiver.Hom.op l₂.fac_right) (congrArg Quiver.Hom.op l₂.fac_left)⟩

/-- Equivalence between `HasUniqueLiftingProperty i p` in `C` and
`HasUniqueLiftingProperty p.op i.op` in `Cᵒᵖ`. -/
theorem iff_op {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty i p ↔ HasUniqueLiftingProperty p.op i.op :=
  ⟨op, unop⟩

/-- Equivalence between `HasUniqueLiftingProperty i p` in `Cᵒᵖ` and
`HasUniqueLiftingProperty p.unop i.unop` in `C`. -/
theorem iff_unop {A B X Y : Cᵒᵖ} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty i p ↔ HasUniqueLiftingProperty p.unop i.unop :=
  ⟨unop, op⟩

/-- Unique left lifting against `p` is closed under composition on the left. -/
instance of_comp_left {A B B' X Y : C} (i : A ⟶ B) (i' : B ⟶ B') (p : X ⟶ Y)
    [HasUniqueLiftingProperty i p] [HasUniqueLiftingProperty i' p] :
    HasUniqueLiftingProperty (i ≫ i') p where
  subsingleton_liftStruct {f g} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| by
    have sq₁ : CommSq f i p (i' ≫ g) := ⟨by rw [sq.w, assoc]⟩
    have hm : i' ≫ l₁.l = i' ≫ l₂.l :=
      lift_eq_of_fac sq₁ (i' ≫ l₁.l) (i' ≫ l₂.l)
        (by rw [← assoc, l₁.fac_left]) (by rw [assoc, l₁.fac_right])
        (by rw [← assoc, l₂.fac_left]) (by rw [assoc, l₂.fac_right])
    have sq₂ : CommSq (i' ≫ l₁.l) i' p g := ⟨by rw [assoc, l₁.fac_right]⟩
    exact lift_eq_of_fac sq₂ l₁.l l₂.l rfl l₁.fac_right hm.symm l₂.fac_right⟩

/-- Unique right lifting against `i` is closed under composition on the right. -/
instance of_comp_right {A B X Y Y' : C} (i : A ⟶ B) (p : X ⟶ Y) (p' : Y ⟶ Y')
    [hp : HasUniqueLiftingProperty i p] [hp' : HasUniqueLiftingProperty i p'] :
    HasUniqueLiftingProperty i (p ≫ p') := by
  have := hp.op
  have := hp'.op
  exact (of_comp_left p'.op p.op i.op).unop

/-- Unique left lifting is invariant under isomorphism of the left arrow. -/
theorem of_arrow_iso_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    (e : Arrow.mk i ≅ Arrow.mk i') (p : X ⟶ Y) [HasUniqueLiftingProperty i p] :
    HasUniqueLiftingProperty i' p := by
  rw [Arrow.iso_w' e]
  infer_instance

/-- Unique right lifting is invariant under isomorphism of the right arrow. -/
theorem of_arrow_iso_right {A B X Y X' Y' : C} (i : A ⟶ B) {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (e : Arrow.mk p ≅ Arrow.mk p') [HasUniqueLiftingProperty i p] :
    HasUniqueLiftingProperty i p' := by
  rw [Arrow.iso_w' e]
  infer_instance

/-- Equivalence of `HasUniqueLiftingProperty` along an isomorphism of left arrows. -/
theorem iff_of_arrow_iso_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    (e : Arrow.mk i ≅ Arrow.mk i') (p : X ⟶ Y) :
    HasUniqueLiftingProperty i p ↔ HasUniqueLiftingProperty i' p :=
  ⟨fun _ ↦ of_arrow_iso_left e p, fun _ ↦ of_arrow_iso_left e.symm p⟩

/-- Equivalence of `HasUniqueLiftingProperty` along an isomorphism of right arrows. -/
theorem iff_of_arrow_iso_right {A B X Y X' Y' : C} (i : A ⟶ B) {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (e : Arrow.mk p ≅ Arrow.mk p') :
    HasUniqueLiftingProperty i p ↔ HasUniqueLiftingProperty i p' :=
  ⟨fun _ ↦ of_arrow_iso_right i e, fun _ ↦ of_arrow_iso_right i e.symm⟩

/-- Right cancellation on the left of `HasUniqueLiftingProperty`: if `i` and `i ≫ i'` both have
the unique left lifting property against `p`, then so does `i'`. -/
theorem of_precomp {A B B' X Y : C} (i : A ⟶ B) (i' : B ⟶ B') (p : X ⟶ Y)
    [HasUniqueLiftingProperty i p] [HasUniqueLiftingProperty (i ≫ i') p] :
    HasUniqueLiftingProperty i' p where
  toHasLiftingProperty := ⟨fun {u v} sq ↦ by
    have sq₀ : CommSq (i ≫ u) (i ≫ i') p v := ⟨by rw [assoc, sq.w, assoc]⟩
    have sq₁ : CommSq (i ≫ u) i p (i' ≫ v) := ⟨by rw [assoc, sq.w]⟩
    refine ⟨⟨{ l := sq₀.lift, fac_left := ?_, fac_right := sq₀.fac_right }⟩⟩
    exact lift_eq_of_fac sq₁ (i' ≫ sq₀.lift) u
      (by rw [← assoc, sq₀.fac_left]) (by rw [assoc, sq₀.fac_right])
      rfl sq.w⟩
  subsingleton_liftStruct {u v} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| by
    have sq₀ : CommSq (i ≫ u) (i ≫ i') p v := ⟨by rw [assoc, sq.w, assoc]⟩
    exact lift_eq_of_fac sq₀ l₁.l l₂.l
      (by rw [assoc, l₁.fac_left]) l₁.fac_right
      (by rw [assoc, l₂.fac_left]) l₂.fac_right⟩

/-- Left cancellation on the right of `HasUniqueLiftingProperty`: if `p'` and `p ≫ p'` both have
the unique right lifting property against `i`, then so does `p`. -/
theorem of_postcomp {A B X Y Y' : C} (i : A ⟶ B) (p : X ⟶ Y) (p' : Y ⟶ Y')
    [hp' : HasUniqueLiftingProperty i p'] [hpp' : HasUniqueLiftingProperty i (p ≫ p')] :
    HasUniqueLiftingProperty i p := by
  have := hp'.op
  have : HasUniqueLiftingProperty (p'.op ≫ p.op) i.op := hpp'.op
  exact (of_precomp p'.op p.op i.op).unop

/-- `HasUniqueLiftingProperty` transfers along arrow retracts on both the left and the right. -/
theorem of_retract {A B C' D' X Y Z W : C} {i : A ⟶ B} {j : C' ⟶ D'} {p : X ⟶ Y} {q : Z ⟶ W}
    (hi : RetractArrow i j) (hp : RetractArrow p q) [HasUniqueLiftingProperty j q] :
    HasUniqueLiftingProperty i p where
  toHasLiftingProperty := by
    have : HasLiftingProperty i q := hi.leftLiftingProperty q
    exact hp.rightLiftingProperty i
  subsingleton_liftStruct {f g} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| by
    have sq' : CommSq (hi.r.left ≫ f ≫ hp.i.left) j q (hi.r.right ≫ g ≫ hp.i.right) :=
      ⟨by rw [assoc, assoc, hp.i_w, ← assoc f, sq.w, assoc i, hi.r_w_assoc]⟩
    have hfac_l (l : sq.LiftStruct) :
        j ≫ hi.r.right ≫ l.l ≫ hp.i.left = hi.r.left ≫ f ≫ hp.i.left := by
      rw [← hi.r_w_assoc, ← assoc i, l.fac_left]
    have hfac_r (l : sq.LiftStruct) :
        (hi.r.right ≫ l.l ≫ hp.i.left) ≫ q = hi.r.right ≫ g ≫ hp.i.right := by
      rw [assoc, assoc, hp.i_w, ← assoc l.l, l.fac_right]
    have hl_eq : hi.r.right ≫ l₁.l ≫ hp.i.left = hi.r.right ≫ l₂.l ≫ hp.i.left :=
      lift_eq_of_fac sq' _ _ (hfac_l l₁) (hfac_r l₁) (hfac_l l₂) (hfac_r l₂)
    calc
      l₁.l = 𝟙 B ≫ l₁.l ≫ 𝟙 X := by simp
      _ = (hi.i.right ≫ hi.r.right) ≫ l₁.l ≫ (hp.i.left ≫ hp.r.left) := by
        rw [hi.retract_right, hp.retract_left]
      _ = hi.i.right ≫ (hi.r.right ≫ l₁.l ≫ hp.i.left) ≫ hp.r.left := by simp [assoc]
      _ = hi.i.right ≫ (hi.r.right ≫ l₂.l ≫ hp.i.left) ≫ hp.r.left := by rw [hl_eq]
      _ = (hi.i.right ≫ hi.r.right) ≫ l₂.l ≫ (hp.i.left ≫ hp.r.left) := by simp [assoc]
      _ = l₂.l := by rw [hi.retract_right, hp.retract_left]; simp⟩

end HasUniqueLiftingProperty

/-- Unique left lifting is stable under retracts of the left arrow. -/
theorem RetractArrow.leftUniqueLiftingProperty {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    (h : RetractArrow i' i) (p : X ⟶ Y) [HasUniqueLiftingProperty i p] :
    HasUniqueLiftingProperty i' p :=
  HasUniqueLiftingProperty.of_retract h (Retract.refl _)

/-- Unique right lifting is stable under retracts of the right arrow. -/
theorem RetractArrow.rightUniqueLiftingProperty {X Y X' Y' A B : C} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (h : RetractArrow p' p) (i : A ⟶ B) [HasUniqueLiftingProperty i p] :
    HasUniqueLiftingProperty i p' :=
  HasUniqueLiftingProperty.of_retract (Retract.refl _) h

/-- Characterization of `HasUniqueLiftingProperty i p` via existence of a unique lift structure on
every morphism `Arrow.mk i ⟶ Arrow.mk p` in `Arrow C`. -/
theorem Arrow.hasUniqueLiftingProperty_iff {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty i p ↔
      ∀ (φ : Arrow.mk i ⟶ Arrow.mk p), Nonempty (Unique (Arrow.LiftStruct φ)) := by
  constructor
  · intro h φ
    let sq : CommSq φ.left i p φ.right := CommSq.mk φ.w
    have : Subsingleton (LiftStruct φ) := h.subsingleton_liftStruct sq
    exact ⟨{ default := { l := sq.lift }, uniq := fun a ↦ Subsingleton.elim a _ }⟩
  · intro h
    refine
      { toHasLiftingProperty := ⟨fun {f g} sq ↦ ?_⟩
        subsingleton_liftStruct := fun {f g} sq ↦ ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext ?_⟩ }
    · obtain ⟨u⟩ := h (Arrow.homMk f g sq.w)
      exact ⟨⟨⟨u.default.l, u.default.fac_left, u.default.fac_right⟩⟩⟩
    · obtain ⟨u⟩ := h (Arrow.homMk f g sq.w)
      exact congrArg CommSq.LiftStruct.l
        ((u.uniq ⟨l₁.l, l₁.fac_left, l₁.fac_right⟩).trans
          (u.uniq ⟨l₂.l, l₂.fac_left, l₂.fac_right⟩).symm)

/-- A morphism has the unique lifting property against itself if and only if it is an
isomorphism. -/
theorem hasUniqueLiftingProperty_self_iff {X Y : C} (f : X ⟶ Y) :
    HasUniqueLiftingProperty f f ↔ IsIso f := by
  constructor
  · intro _
    have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro _
    infer_instance

section Limits

variable {X Y Z W : C} {f : X ⟶ Y} {s : X ⟶ Z} {g : Z ⟶ W} {t : Y ⟶ W}

/-- Unique left lifting is stable under cobase change along pushout squares. -/
theorem IsPushout.hasUniqueLiftingProperty (h : IsPushout s f g t)
    {Z' W' : C} (p : Z' ⟶ W') [HasUniqueLiftingProperty f p] :
    HasUniqueLiftingProperty g p where
  toHasLiftingProperty := h.hasLiftingProperty p
  subsingleton_liftStruct {u v} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| by
    have sq' : CommSq (s ≫ u) f p (t ≫ v) :=
      ⟨by rw [assoc, sq.w, ← assoc, h.w, assoc]⟩
    refine h.hom_ext (l₁.fac_left.trans l₂.fac_left.symm) ?_
    exact HasUniqueLiftingProperty.lift_eq_of_fac sq' (t ≫ l₁.l) (t ≫ l₂.l)
      (by rw [← assoc, ← h.w, assoc, l₁.fac_left]) (by rw [assoc, l₁.fac_right])
      (by rw [← assoc, ← h.w, assoc, l₂.fac_left]) (by rw [assoc, l₂.fac_right])⟩

/-- Unique right lifting is stable under base change along pullback squares. -/
theorem IsPullback.hasUniqueLiftingProperty (h : IsPullback s f g t)
    {X' Y' : C} (i : X' ⟶ Y') [HasUniqueLiftingProperty i g] :
    HasUniqueLiftingProperty i f where
  toHasLiftingProperty := h.hasLiftingProperty i
  subsingleton_liftStruct {u v} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| by
    have sq' : CommSq (u ≫ s) i g (v ≫ t) :=
      ⟨by rw [assoc, h.w, ← assoc, sq.w, assoc]⟩
    refine h.hom_ext ?_ (l₁.fac_right.trans l₂.fac_right.symm)
    exact HasUniqueLiftingProperty.lift_eq_of_fac sq' (l₁.l ≫ s) (l₂.l ≫ s)
      (by rw [← assoc, l₁.fac_left]) (by rw [assoc, h.w, ← assoc, l₁.fac_right])
      (by rw [← assoc, l₂.fac_left]) (by rw [assoc, h.w, ← assoc, l₂.fac_right])⟩

/-- Unique left lifting transfers to `pushout.inl s f` when `f` has `HasUniqueLiftingProperty`
against `p`. -/
instance instHasUniqueLiftingPropertyPushoutInl [HasPushout s f] {T₁ T₂ : C} (p : T₁ ⟶ T₂)
    [HasUniqueLiftingProperty f p] : HasUniqueLiftingProperty (pushout.inl s f) p :=
  (IsPushout.of_hasPushout s f).hasUniqueLiftingProperty p

/-- Unique left lifting transfers to `pushout.inr s f` when `s` has `HasUniqueLiftingProperty`
against `p`. -/
instance instHasUniqueLiftingPropertyPushoutInr [HasPushout s f] {T₁ T₂ : C} (p : T₁ ⟶ T₂)
    [HasUniqueLiftingProperty s p] : HasUniqueLiftingProperty (pushout.inr s f) p :=
  (IsPushout.of_hasPushout s f).flip.hasUniqueLiftingProperty p

/-- Unique right lifting transfers to `pullback.snd g t` when `g` has `HasUniqueLiftingProperty`
against `i`. -/
instance instHasUniqueLiftingPropertyPullbackSnd [HasPullback g t] {T₁ T₂ : C} (i : T₁ ⟶ T₂)
    [HasUniqueLiftingProperty i g] : HasUniqueLiftingProperty i (pullback.snd g t) :=
  (IsPullback.of_hasPullback g t).hasUniqueLiftingProperty i

/-- Unique right lifting transfers to `pullback.fst g t` when `t` has `HasUniqueLiftingProperty`
against `i`. -/
instance instHasUniqueLiftingPropertyPullbackFst [HasPullback g t] {T₁ T₂ : C} (i : T₁ ⟶ T₂)
    [HasUniqueLiftingProperty i t] : HasUniqueLiftingProperty i (pullback.fst g t) :=
  (IsPullback.of_hasPullback g t).flip.hasUniqueLiftingProperty i

/-- Unique right lifting against `i` is closed under arbitrary products of morphisms. -/
instance instHasUniqueLiftingPropertyPiMap {J : Type*} {A B : J → C} [HasProduct A] [HasProduct B]
    (f : (j : J) → A j ⟶ B j) {X Y : C} (i : X ⟶ Y)
    [∀ j, HasUniqueLiftingProperty i (f j)] :
    HasUniqueLiftingProperty i (Limits.Pi.map f) where
  subsingleton_liftStruct {u v} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| Limits.Pi.hom_ext _ _
    fun j ↦ by
      have sq' : CommSq (u ≫ Pi.π A j) i (f j) (v ≫ Pi.π B j) :=
        ⟨by rw [← assoc, ← sq.w]; simp⟩
      exact HasUniqueLiftingProperty.lift_eq_of_fac sq' (l₁.l ≫ Pi.π A j) (l₂.l ≫ Pi.π A j)
        (by rw [← assoc, l₁.fac_left]) (by simp [← l₁.fac_right])
        (by rw [← assoc, l₂.fac_left]) (by simp [← l₂.fac_right])⟩

/-- Unique left lifting against `p` is closed under arbitrary coproducts of morphisms. -/
instance instHasUniqueLiftingPropertySigmaMap {J : Type*} {A B : J → C}
    [HasCoproduct A] [HasCoproduct B] (f : (j : J) → A j ⟶ B j) {X Y : C} (p : X ⟶ Y)
    [∀ j, HasUniqueLiftingProperty (f j) p] :
    HasUniqueLiftingProperty (Limits.Sigma.map f) p where
  subsingleton_liftStruct {u v} sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <|
    Limits.Sigma.hom_ext _ _ fun j ↦ by
      have sq' : CommSq (Sigma.ι A j ≫ u) (f j) p (Sigma.ι B j ≫ v) := ⟨by simp [sq.w]⟩
      exact HasUniqueLiftingProperty.lift_eq_of_fac sq' (Sigma.ι B j ≫ l₁.l) (Sigma.ι B j ≫ l₂.l)
        (by simp [← l₁.fac_left]) (by rw [assoc, l₁.fac_right])
        (by simp [← l₂.fac_left]) (by rw [assoc, l₂.fac_right])⟩

end Limits

/-- Under an adjunction `F ⊣ G`, `F.map i` has the unique left lifting property against `p` if and
only if `i` has the unique left lifting property against `G.map p`. -/
theorem Adjunction.hasUniqueLiftingProperty_iff {D : Type*} [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {A B : C} {X Y : D} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty (F.map i) p ↔ HasUniqueLiftingProperty i (G.map p) := by
  constructor
  · intro _
    exact
      { toHasLiftingProperty := (adj.hasLiftingProperty_iff i p).mp inferInstance
        subsingleton_liftStruct := fun sq ↦ (sq.leftAdjointLiftStructEquiv adj).subsingleton }
  · intro _
    exact
      { toHasLiftingProperty := (adj.hasLiftingProperty_iff i p).mpr inferInstance
        subsingleton_liftStruct := fun sq ↦ (sq.rightAdjointLiftStructEquiv adj).subsingleton }

/-- An equivalence of categories preserves and reflects `HasUniqueLiftingProperty`. -/
theorem Functor.hasUniqueLiftingProperty_iff_of_isEquivalence {D : Type*} [Category* D]
    (G : C ⥤ D) [G.IsEquivalence] {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :
    HasUniqueLiftingProperty (G.map i) (G.map p) ↔ HasUniqueLiftingProperty i p := by
  change HasUniqueLiftingProperty (G.asEquivalence.functor.map i)
    (G.asEquivalence.functor.map p) ↔ _
  rw [G.asEquivalence.toAdjunction.hasUniqueLiftingProperty_iff]
  exact HasUniqueLiftingProperty.iff_of_arrow_iso_right i
    (Arrow.isoMk (G.asEquivalence.unitIso.symm.app X) (G.asEquivalence.unitIso.symm.app Y)
      (G.asEquivalence.unitIso.inv.naturality p).symm)

end UniqueLifting

section MorphismProperty

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace MorphismProperty

/-- Given `T : MorphismProperty C`, `T.ullp` is the class of morphisms having the unique left
lifting property with respect to every morphism in `T`. -/
def ullp (T : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f ↦ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), T g → HasUniqueLiftingProperty f g

/-- Given `T : MorphismProperty C`, `T.urlp` is the class of morphisms having the unique right
lifting property with respect to every morphism in `T`. -/
def urlp (T : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f ↦ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), T g → HasUniqueLiftingProperty g f

/-- Definitional unfolding of `MorphismProperty.ullp`. -/
lemma ullp_def (T : MorphismProperty C) :
    T.ullp = fun _ _ f ↦ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), T g → HasUniqueLiftingProperty f g := rfl

/-- Definitional unfolding of `MorphismProperty.urlp`. -/
lemma urlp_def (T : MorphismProperty C) :
    T.urlp = fun _ _ f ↦ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), T g → HasUniqueLiftingProperty g f := rfl

/-- Membership criterion for `T.ullp`: `f` belongs to `T.ullp` if and only if `f` has the unique
left lifting property against every morphism in `T`. -/
@[grind =]
lemma mem_ullp_iff {T : MorphismProperty C} {A B : C} {f : A ⟶ B} :
    T.ullp f ↔ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), T g → HasUniqueLiftingProperty f g := Iff.rfl

/-- Membership criterion for `T.urlp`: `f` belongs to `T.urlp` if and only if `f` has the unique
right lifting property against every morphism in `T`. -/
@[grind =]
lemma mem_urlp_iff {T : MorphismProperty C} {X Y : C} {f : X ⟶ Y} :
    T.urlp f ↔ ∀ ⦃A B : C⦄ (g : A ⟶ B), T g → HasUniqueLiftingProperty g f := Iff.rfl

/-- Every morphism in the unique left lifting class `T.ullp` lies in the ordinary left lifting
class `T.llp`. -/
theorem ullp_le_llp (T : MorphismProperty C) : T.ullp ≤ T.llp :=
  fun _ _ _ hf _ _ g hg ↦ (hf g hg).toHasLiftingProperty

/-- Every morphism in the unique right lifting class `T.urlp` lies in the ordinary right lifting
class `T.rlp`. -/
theorem urlp_le_rlp (T : MorphismProperty C) : T.urlp ≤ T.rlp :=
  fun _ _ _ hf _ _ g hg ↦ (hf g hg).toHasLiftingProperty

/-- When every morphism in `T` is a monomorphism, unique left lifting against `T` coincides with
ordinary left lifting against `T`. -/
theorem ullp_eq_llp_of_le_monomorphisms {T : MorphismProperty C} (hT : T ≤ monomorphisms C) :
    T.ullp = T.llp := by
  apply le_antisymm T.ullp_le_llp
  intro A B f hf X Y g hg
  have : HasLiftingProperty f g := hf g hg
  have : Mono g := hT g hg
  exact HasUniqueLiftingProperty.of_mono f g

/-- When every morphism in `T` is an epimorphism, unique right lifting against `T` coincides with
ordinary right lifting against `T`. -/
theorem urlp_eq_rlp_of_le_epimorphisms {T : MorphismProperty C} (hT : T ≤ epimorphisms C) :
    T.urlp = T.rlp := by
  apply le_antisymm T.urlp_le_rlp
  intro X Y p hp A B g hg
  have : HasLiftingProperty g p := hp g hg
  have : Epi g := hT g hg
  exact HasUniqueLiftingProperty.of_epi g p

/-- Every isomorphism lies in `T.ullp`. -/
lemma ullp_of_isIso (T : MorphismProperty C) {A B : C} (i : A ⟶ B) [IsIso i] : T.ullp i :=
  fun _ _ _ _ ↦ inferInstance

/-- Every isomorphism lies in `T.urlp`. -/
lemma urlp_of_isIso (T : MorphismProperty C) {X Y : C} (p : X ⟶ Y) [IsIso p] : T.urlp p :=
  fun _ _ _ _ ↦ inferInstance

/-- `T.ullp` contains all isomorphisms in `C`. -/
lemma isomorphisms_le_ullp (T : MorphismProperty C) : isomorphisms C ≤ T.ullp :=
  fun _ _ i (_ : IsIso i) ↦ T.ullp_of_isIso i

/-- `T.urlp` contains all isomorphisms in `C`. -/
lemma isomorphisms_le_urlp (T : MorphismProperty C) : isomorphisms C ≤ T.urlp :=
  fun _ _ p (_ : IsIso p) ↦ T.urlp_of_isIso p

/-- `T.ullp` is closed under retracts in the arrow category. -/
instance ullp_isStableUnderRetracts (T : MorphismProperty C) : T.ullp.IsStableUnderRetracts where
  of_retract h hg _ _ p hp := by
    have := hg p hp
    exact h.leftUniqueLiftingProperty p

/-- `T.urlp` is closed under retracts in the arrow category. -/
instance urlp_isStableUnderRetracts (T : MorphismProperty C) : T.urlp.IsStableUnderRetracts where
  of_retract h hf _ _ i hi := by
    have := hf i hi
    exact h.rightUniqueLiftingProperty i

/-- `T.ullp` contains identities and is closed under composition. -/
instance ullp_isMultiplicative (T : MorphismProperty C) : T.ullp.IsMultiplicative where
  id_mem _ _ _ _ _ := inferInstance
  comp_mem _ _ hi hj _ _ p hp := by
    have := hi p hp
    have := hj p hp
    infer_instance

/-- `T.urlp` contains identities and is closed under composition. -/
instance urlp_isMultiplicative (T : MorphismProperty C) : T.urlp.IsMultiplicative where
  id_mem _ _ _ _ _ := inferInstance
  comp_mem _ _ hp hq _ _ i hi := by
    have := hp i hi
    have := hq i hi
    infer_instance

/-- `T.ullp` is stable under cobase change along pushouts. -/
instance ullp_isStableUnderCobaseChange (T : MorphismProperty C) :
    T.ullp.IsStableUnderCobaseChange where
  of_isPushout h hf _ _ p hp := by
    have := hf p hp
    exact h.hasUniqueLiftingProperty p

/-- `T.urlp` is stable under base change along pullbacks. -/
instance urlp_isStableUnderBaseChange (T : MorphismProperty C) :
    T.urlp.IsStableUnderBaseChange where
  of_isPullback h hf _ _ i hi := by
    have := hf i hi
    exact h.hasUniqueLiftingProperty i

/-- `T.ullp` is stable under coproducts indexed by `J`. -/
instance ullp_isStableUnderCoproductsOfShape (T : MorphismProperty C) (J : Type*) :
    T.ullp.IsStableUnderCoproductsOfShape J := by
  apply IsStableUnderCoproductsOfShape.mk
  intro A B _ _ f hf X Y p hp
  have := fun j ↦ hf j p hp
  infer_instance

/-- `T.ullp` is stable under arbitrary coproducts in universe `w`. -/
instance instIsStableUnderCoproductsUllp (T : MorphismProperty C) :
    IsStableUnderCoproducts.{w} T.ullp where

/-- `T.urlp` is stable under products indexed by `J`. -/
instance urlp_isStableUnderProductsOfShape (T : MorphismProperty C) (J : Type*) :
    T.urlp.IsStableUnderProductsOfShape J := by
  apply IsStableUnderProductsOfShape.mk
  intro A B _ _ f hf X Y i hi
  have := fun j ↦ hf j i hi
  infer_instance

/-- Right cancellation for `T.ullp`: if `f ∈ T.ullp` and `f ≫ g ∈ T.ullp`, then `g ∈ T.ullp`. -/
instance ullp_hasOfPrecompProperty (T : MorphismProperty C) :
    T.ullp.HasOfPrecompProperty T.ullp where
  of_precomp f g hf hfg _ _ p hp := by
    have := hf p hp
    have := hfg p hp
    exact HasUniqueLiftingProperty.of_precomp f g p

/-- Left cancellation for `T.urlp`: if `g ∈ T.urlp` and `f ≫ g ∈ T.urlp`, then `f ∈ T.urlp`. -/
instance urlp_hasOfPostcompProperty (T : MorphismProperty C) :
    T.urlp.HasOfPostcompProperty T.urlp where
  of_postcomp f g hg hfg _ _ i hi := by
    have := hg i hi
    have := hfg i hi
    exact HasUniqueLiftingProperty.of_postcomp i f g

/-- Symmetry of unique orthogonality between morphism properties: `S ≤ T.ullp` if and only if
`T ≤ S.urlp`. -/
theorem le_ullp_iff_le_urlp {S T : MorphismProperty C} :
    S ≤ T.ullp ↔ T ≤ S.urlp :=
  ⟨fun h _ _ p hp _ _ i hi ↦ h i hi p hp, fun h _ _ i hi _ _ p hp ↦ h p hp i hi⟩

/-- `ullp` and `urlp` form an antitone Galois connection on `MorphismProperty C`. -/
theorem gc_ullp_urlp :
    GaloisConnection (OrderDual.toDual (α := MorphismProperty C) ∘ ullp)
      (urlp ∘ OrderDual.ofDual) :=
  fun _ _ ↦ le_ullp_iff_le_urlp

/-- Unit inequality `T ≤ T.urlp.ullp` of the unique lifting Galois connection. -/
lemma le_ullp_urlp (T : MorphismProperty C) : T ≤ T.urlp.ullp :=
  le_ullp_iff_le_urlp.mpr le_rfl

/-- Dual unit inequality `S ≤ S.ullp.urlp` of the unique lifting Galois connection. -/
lemma le_urlp_ullp (S : MorphismProperty C) : S ≤ S.ullp.urlp :=
  le_ullp_iff_le_urlp.mp le_rfl

/-- Applying `ullp` and `urlp` to `T.urlp` returns `T.urlp`. -/
@[simp, grind =]
lemma urlp_ullp_urlp (T : MorphismProperty C) : T.urlp.ullp.urlp = T.urlp :=
  gc_ullp_urlp.u_l_u_eq_u T

/-- Applying `urlp` and `ullp` to `T.ullp` returns `T.ullp`. -/
@[simp, grind =]
lemma ullp_urlp_ullp (T : MorphismProperty C) : T.ullp.urlp.ullp = T.ullp :=
  gc_ullp_urlp.l_u_l_eq_l T

/-- `urlp` reverses inclusion of morphism properties. -/
lemma antitone_urlp : Antitone (urlp (C := C)) :=
  fun _ _ h ↦ gc_ullp_urlp.monotone_u h

/-- `ullp` reverses inclusion of morphism properties. -/
lemma antitone_ullp : Antitone (ullp (C := C)) :=
  fun _ _ h ↦ gc_ullp_urlp.monotone_l h

/-- Every morphism has the unique left lifting property against the empty morphism property `⊥`. -/
@[simp, grind =]
lemma ullp_bot : (⊥ : MorphismProperty C).ullp = ⊤ :=
  (gc_ullp_urlp (C := C)).l_bot

/-- Every morphism has the unique right lifting property against the empty morphism property `⊥`. -/
@[simp, grind =]
lemma urlp_bot : (⊥ : MorphismProperty C).urlp = ⊤ :=
  (gc_ullp_urlp (C := C)).u_top

/-- A morphism has the unique left lifting property against all morphisms if and only if it is an
isomorphism. -/
@[simp, grind =]
lemma ullp_top : (⊤ : MorphismProperty C).ullp = isomorphisms C :=
  le_antisymm (fun _ _ f hf ↦ (hasUniqueLiftingProperty_self_iff f).mp (hf f trivial))
    (isomorphisms_le_ullp ⊤)

/-- A morphism has the unique right lifting property against all morphisms if and only if it is an
isomorphism. -/
@[simp, grind =]
lemma urlp_top : (⊤ : MorphismProperty C).urlp = isomorphisms C :=
  le_antisymm (fun _ _ f hf ↦ (hasUniqueLiftingProperty_self_iff f).mp (hf f trivial))
    (isomorphisms_le_urlp ⊤)

/-- Every morphism has the unique left lifting property against all isomorphisms. -/
@[simp, grind =]
lemma ullp_isomorphisms : (isomorphisms C).ullp = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ _ _ (_ : IsIso _) ↦ inferInstance

/-- Every morphism has the unique right lifting property against all isomorphisms. -/
@[simp, grind =]
lemma urlp_isomorphisms : (isomorphisms C).urlp = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ _ _ (_ : IsIso _) ↦ inferInstance

/-- `urlp` sends indexed suprema of morphism properties to indexed infima. -/
@[simp, grind =]
lemma urlp_iSup {ι : Sort*} (T : ι → MorphismProperty C) : (⨆ i, T i).urlp = ⨅ i, (T i).urlp :=
  gc_ullp_urlp.u_iInf

/-- `ullp` sends indexed suprema of morphism properties to indexed infima. -/
@[simp, grind =]
lemma ullp_iSup {ι : Sort*} (T : ι → MorphismProperty C) : (⨆ i, T i).ullp = ⨅ i, (T i).ullp :=
  gc_ullp_urlp.l_iSup

/-- `urlp` sends binary suprema of morphism properties to binary infima. -/
@[simp, grind =]
lemma urlp_sup (S T : MorphismProperty C) : (S ⊔ T).urlp = S.urlp ⊓ T.urlp :=
  gc_ullp_urlp.u_inf

/-- `ullp` sends binary suprema of morphism properties to binary infima. -/
@[simp, grind =]
lemma ullp_sup (S T : MorphismProperty C) : (S ⊔ T).ullp = S.ullp ⊓ T.ullp :=
  gc_ullp_urlp.l_sup

/-- Closing `T` under arrow isomorphisms does not change `T.urlp`. -/
@[simp, grind =]
lemma urlp_isoClosure (T : MorphismProperty C) : T.isoClosure.urlp = T.urlp :=
  le_antisymm (antitone_urlp (le_isoClosure T))
    (le_ullp_iff_le_urlp.mp ((isoClosure_le_iff T T.urlp.ullp).mpr T.le_ullp_urlp))

/-- Closing `T` under arrow isomorphisms does not change `T.ullp`. -/
@[simp, grind =]
lemma ullp_isoClosure (T : MorphismProperty C) : T.isoClosure.ullp = T.ullp :=
  le_antisymm (antitone_ullp (le_isoClosure T))
    (le_ullp_iff_le_urlp.mpr ((isoClosure_le_iff T T.ullp.urlp).mpr T.le_urlp_ullp))

/-- Closing `T` under arrow retracts does not change `T.urlp`. -/
@[simp, grind =]
lemma urlp_retracts (T : MorphismProperty C) : T.retracts.urlp = T.urlp :=
  le_antisymm (antitone_urlp T.le_retracts)
    (le_ullp_iff_le_urlp.mp (retracts_le_iff.mpr T.le_ullp_urlp))

/-- Closing `T` under arrow retracts does not change `T.ullp`. -/
@[simp, grind =]
lemma ullp_retracts (T : MorphismProperty C) : T.retracts.ullp = T.ullp :=
  le_antisymm (antitone_ullp T.le_retracts)
    (le_ullp_iff_le_urlp.mpr (retracts_le_iff.mpr T.le_urlp_ullp))

/-- Closing `T` under pushouts does not change `T.urlp`. -/
@[simp, grind =]
lemma urlp_pushouts (T : MorphismProperty C) : T.pushouts.urlp = T.urlp :=
  le_antisymm (antitone_urlp T.le_pushouts)
    (le_ullp_iff_le_urlp.mp (pushouts_le_iff.mpr T.le_ullp_urlp))

/-- Closing `T` under pullbacks does not change `T.ullp`. -/
@[simp, grind =]
lemma ullp_pullbacks (T : MorphismProperty C) : T.pullbacks.ullp = T.ullp :=
  le_antisymm (antitone_ullp T.le_pullbacks)
    (le_ullp_iff_le_urlp.mpr ((pullbacks_monotone T.le_urlp_ullp).trans T.ullp.urlp.pullbacks_le))

/-- Closing `T` under coproducts does not change `T.urlp`. -/
@[simp, grind =]
lemma urlp_coproducts (T : MorphismProperty C) : (coproducts.{w} T).urlp = T.urlp :=
  le_antisymm (antitone_urlp T.le_coproducts)
    (le_ullp_iff_le_urlp.mp (coproducts_le_iff.mpr T.le_ullp_urlp))

/-- Opposite-category duality for unique left lifting: `T.op.ullp = T.urlp.op`. -/
@[simp, grind =]
lemma ullp_op (T : MorphismProperty C) : T.op.ullp = T.urlp.op := by
  ext A B f
  simp only [op, mem_ullp_iff, mem_urlp_iff]
  exact ⟨fun h X Y g hg ↦ (h g.op hg).unop, fun h X Y g hg ↦ (h g.unop hg).op⟩

/-- Opposite-category duality for unique right lifting: `T.op.urlp = T.ullp.op`. -/
@[simp, grind =]
lemma urlp_op (T : MorphismProperty C) : T.op.urlp = T.ullp.op := by
  ext A B f
  simp only [op, mem_ullp_iff, mem_urlp_iff]
  exact ⟨fun h X Y g hg ↦ (h g.op hg).unop, fun h X Y g hg ↦ (h g.unop hg).op⟩

/-- Opposite-category duality for `unop` and unique left lifting: `T.unop.ullp = T.urlp.unop`. -/
@[simp, grind =]
lemma ullp_unop (T : MorphismProperty Cᵒᵖ) : T.unop.ullp = T.urlp.unop := by
  ext A B f
  simp only [unop, mem_ullp_iff, mem_urlp_iff]
  exact ⟨fun h X Y g hg ↦ (h g.unop hg).op, fun h X Y g hg ↦ (h g.op hg).unop⟩

/-- Opposite-category duality for `unop` and unique right lifting: `T.unop.urlp = T.ullp.unop`. -/
@[simp, grind =]
lemma urlp_unop (T : MorphismProperty Cᵒᵖ) : T.unop.urlp = T.ullp.unop := by
  ext A B f
  simp only [unop, mem_ullp_iff, mem_urlp_iff]
  exact ⟨fun h X Y g hg ↦ (h g.unop hg).op, fun h X Y g hg ↦ (h g.op hg).unop⟩

/-- Any morphism lying in both `S` and `S.urlp` is an isomorphism. -/
lemma inf_urlp_le_isomorphisms (S : MorphismProperty C) : S ⊓ S.urlp ≤ isomorphisms C :=
  fun _ _ f ⟨hf₁, hf₂⟩ ↦ (hasUniqueLiftingProperty_self_iff f).mp (hf₂ f hf₁)

/-- Any morphism lying in both `T.ullp` and `T` is an isomorphism. -/
lemma ullp_inf_le_isomorphisms (T : MorphismProperty C) : T.ullp ⊓ T ≤ isomorphisms C :=
  fun _ _ f ⟨hf₁, hf₂⟩ ↦ (hasUniqueLiftingProperty_self_iff f).mp (hf₁ f hf₂)

/-- The intersection of `T.ullp` and `T.ullp.urlp` is precisely `isomorphisms C`. -/
@[simp, grind =]
lemma ullp_inf_urlp_ullp (T : MorphismProperty C) : T.ullp ⊓ T.ullp.urlp = isomorphisms C :=
  le_antisymm (inf_urlp_le_isomorphisms T.ullp)
    (le_inf (isomorphisms_le_ullp T) (isomorphisms_le_urlp T.ullp))

/-- The intersection of `T.urlp.ullp` and `T.urlp` is precisely `isomorphisms C`. -/
@[simp, grind =]
lemma urlp_ullp_inf_urlp (T : MorphismProperty C) : T.urlp.ullp ⊓ T.urlp = isomorphisms C :=
  le_antisymm (ullp_inf_le_isomorphisms T.urlp)
    (le_inf (isomorphisms_le_ullp T.urlp) (isomorphisms_le_urlp T))

end MorphismProperty

namespace Adjunction

open MorphismProperty

variable {F : C ⥤ D} {G : D ⥤ C}

/-- Under an adjunction `F ⊣ G`, a morphism has the unique right lifting property against
`T.strictMap F` if and only if its image under `G` has the unique right lifting property against
`T`. -/
theorem urlp_strictMap (adj : F ⊣ G) (T : MorphismProperty C) :
    (T.strictMap F).urlp = T.urlp.inverseImage G := by
  ext X Y p
  constructor
  · intro hp A B i hi
    exact (adj.hasUniqueLiftingProperty_iff i p).mp (hp _ ⟨hi⟩)
  · rintro hp _ _ _ ⟨hi⟩
    exact (adj.hasUniqueLiftingProperty_iff _ p).mpr (hp _ hi)

/-- Under an adjunction `F ⊣ G`, a morphism has the unique left lifting property against
`T.strictMap G` if and only if its image under `F` has the unique left lifting property against
`T`. -/
theorem ullp_strictMap (adj : F ⊣ G) (T : MorphismProperty D) :
    (T.strictMap G).ullp = T.ullp.inverseImage F := by
  ext A B i
  constructor
  · intro hi X Y p hp
    exact (adj.hasUniqueLiftingProperty_iff i p).mpr (hi _ ⟨hp⟩)
  · rintro hi _ _ _ ⟨hp⟩
    exact (adj.hasUniqueLiftingProperty_iff i _).mp (hi _ hp)

/-- Under an adjunction `F ⊣ G`, the unique right lifting class against the isomorphism-closed
image `T.map F` is `T.urlp.inverseImage G`. -/
theorem urlp_map (adj : F ⊣ G) (T : MorphismProperty C) :
    (T.map F).urlp = T.urlp.inverseImage G := by
  rw [map_eq_isoClosure, urlp_isoClosure, adj.urlp_strictMap]

/-- Under an adjunction `F ⊣ G`, the unique left lifting class against the isomorphism-closed
image `T.map G` is `T.ullp.inverseImage F`. -/
theorem ullp_map (adj : F ⊣ G) (T : MorphismProperty D) :
    (T.map G).ullp = T.ullp.inverseImage F := by
  rw [map_eq_isoClosure, ullp_isoClosure, adj.ullp_strictMap]

end Adjunction

/-- Equivalence of categories commutes with `ullp` via `MorphismProperty.map`. -/
theorem MorphismProperty.ullp_map_of_isEquivalence (G : C ⥤ D) [G.IsEquivalence]
    (T : MorphismProperty C) : (T.map G).ullp = T.ullp.map G := by
  change (T.map G.asEquivalence.symm.inverse).ullp = T.ullp.map G.asEquivalence.functor
  rw [G.asEquivalence.symm.toAdjunction.ullp_map]
  exact T.ullp.inverseImage_equivalence_functor_eq_map_inverse G.asEquivalence

/-- Equivalence of categories commutes with `urlp` via `MorphismProperty.map`. -/
theorem MorphismProperty.urlp_map_of_isEquivalence (G : C ⥤ D) [G.IsEquivalence]
    (T : MorphismProperty C) : (T.map G).urlp = T.urlp.map G := by
  change (T.map G.asEquivalence.functor).urlp = T.urlp.map G.asEquivalence.functor
  rw [G.asEquivalence.toAdjunction.urlp_map,
    T.urlp.inverseImage_equivalence_functor_eq_map_inverse G.asEquivalence]

end MorphismProperty

section TypeWitnesses

/-- Surjective morphisms (epimorphisms) in `Type u` have the unique left lifting property against
injective morphisms (monomorphisms). -/
theorem hasUniqueLiftingProperty_of_epi_of_mono_type {A B X Y : Type u}
    (i : A ⟶ B) (p : X ⟶ Y) [Epi i] [Mono p] :
    HasUniqueLiftingProperty i p := by
  have hi : Function.Surjective i := surjective_of_epi i
  have hp : Function.Injective p := injective_of_mono p
  rw [hasUniqueLiftingProperty_iff]
  intro f g hfg
  have hfg_pt : ∀ a : A, p (f a) = g (i a) := fun a ↦ ConcreteCategory.congr_hom hfg a
  have hex : ∀ b : B, ∃ x : X, p x = g b := fun b ↦ by
    obtain ⟨a, rfl⟩ := hi b
    exact ⟨f a, hfg_pt a⟩
  refine ⟨TypeCat.ofHom fun b ↦ (hex b).choose, ⟨?_, ?_⟩, fun l ⟨hl₁, _⟩ ↦ ?_⟩
  · ext a
    exact hp (((hex (i a)).choose_spec).trans (hfg_pt a).symm)
  · ext b
    exact (hex b).choose_spec
  · ext b
    obtain ⟨a, rfl⟩ := hi b
    apply hp
    have hl_pt : l (i a) = f a := ConcreteCategory.congr_hom hl₁ a
    exact (congrArg p hl_pt).trans ((hfg_pt a).trans ((hex (i a)).choose_spec).symm)

private theorem nontrivial_ulift_fin3 : Nontrivial (ULift.{u} (Fin 3)) :=
  ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩

private theorem nontrivial_ulift_bool : Nontrivial (ULift.{u} Bool) :=
  ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩

private def uliftFin3ToBool : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)

private def uliftBoolToFin3 : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)

private instance : Epi uliftFin3ToBool.{u} :=
  (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by
    cases b
    · exact ⟨ULift.up 1, rfl⟩
    · exact ⟨ULift.up 0, rfl⟩

private instance : Mono uliftBoolToFin3.{u} :=
  (mono_iff_injective _).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
    have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
    cases x₁ <;> cases x₂
    · rfl
    · exact absurd (congrArg Fin.val hval) (by decide)
    · exact absurd (congrArg Fin.val hval) (by decide)
    · rfl

private lemma not_isIso_uliftFin3ToBool : ¬ IsIso uliftFin3ToBool.{u} := fun h ↦ by
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
    ((isIso_iff_bijective _).mp h).1 rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

private lemma not_isIso_uliftBoolToFin3 : ¬ IsIso uliftBoolToFin3.{u} := fun h ↦ by
  obtain ⟨⟨x⟩, hx⟩ := ((isIso_iff_bijective _).mp h).2 (ULift.up 2)
  have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
  cases x <;> exact absurd (congrArg Fin.val hval) (by decide)

private lemma not_hasUniqueLiftingProperty_uliftBoolToFin3_uliftFin3ToBool :
    ¬ HasUniqueLiftingProperty uliftBoolToFin3.{u} uliftFin3ToBool.{u} := fun h ↦ by
  have sq : CommSq uliftBoolToFin3.{u} uliftBoolToFin3.{u} uliftFin3ToBool.{u}
      uliftFin3ToBool.{u} := ⟨by ext ⟨x⟩; cases x <;> rfl⟩
  let l₁ : ULift.{u} (Fin 3) ⟶ ULift.{u} (Fin 3) := 𝟙 _
  let l₂ : ULift.{u} (Fin 3) ⟶ ULift.{u} (Fin 3) := TypeCat.ofHom fun x ↦
    ULift.up (if x.down.val == 2 then 1 else x.down)
  have hl_right : l₂ ≫ uliftFin3ToBool.{u} = uliftFin3ToBool.{u} := by
    ext ⟨⟨x, hx⟩⟩
    match x, hx with | 0, _ | 1, _ | 2, _ => rfl
  have heq : l₁ = l₂ :=
    HasUniqueLiftingProperty.lift_eq_of_fac sq l₁ l₂
      (comp_id _) (id_comp _)
      (by ext ⟨x⟩; cases x <;> rfl) hl_right
  have hval : l₁ (ULift.up 2) = l₂ (ULift.up 2) := congrArg (fun k ↦ k (ULift.up 2)) heq
  exact absurd (congrArg Fin.val (ULift.up.inj hval)) (by decide)

/-- Non-isomorphism `[Nontrivial]` satisfiability witness for `HasUniqueLiftingProperty` in
`Type u`: a non-injective surjection `ULift (Fin 3) ⟶ ULift Bool` has the unique left lifting
property against a non-surjective injection `ULift Bool ⟶ ULift (Fin 3)`. -/
theorem exists_nontrivial_hasUniqueLiftingProperty :
    ∃ (A B X Y : Type u) (i : A ⟶ B) (p : X ⟶ Y),
      Nontrivial A ∧ Nontrivial B ∧ Nontrivial X ∧ Nontrivial Y ∧
        ¬ IsIso i ∧ ¬ IsIso p ∧ HasUniqueLiftingProperty i p :=
  ⟨ULift.{u} (Fin 3), ULift.{u} Bool, ULift.{u} Bool, ULift.{u} (Fin 3),
    uliftFin3ToBool, uliftBoolToFin3, nontrivial_ulift_fin3, nontrivial_ulift_bool,
    nontrivial_ulift_bool, nontrivial_ulift_fin3, not_isIso_uliftFin3ToBool,
    not_isIso_uliftBoolToFin3, hasUniqueLiftingProperty_of_epi_of_mono_type _ _⟩

/-- Non-degeneracy `[Nontrivial]` witness for `HasUniqueLiftingProperty` in `Type u`: a
non-surjective injection `ULift Bool ⟶ ULift (Fin 3)` does not have the unique left lifting
property against a non-injective surjection `ULift (Fin 3) ⟶ ULift Bool`. -/
theorem exists_not_hasUniqueLiftingProperty :
    ∃ (A B X Y : Type u) (i : A ⟶ B) (p : X ⟶ Y),
      Nontrivial A ∧ Nontrivial B ∧ Nontrivial X ∧ Nontrivial Y ∧
        ¬ HasUniqueLiftingProperty i p :=
  ⟨ULift.{u} Bool, ULift.{u} (Fin 3), ULift.{u} (Fin 3), ULift.{u} Bool,
    uliftBoolToFin3, uliftFin3ToBool, nontrivial_ulift_bool, nontrivial_ulift_fin3,
    nontrivial_ulift_fin3, nontrivial_ulift_bool,
    not_hasUniqueLiftingProperty_uliftBoolToFin3_uliftFin3ToBool⟩

/-- Non-isomorphism `[Nontrivial]` satisfiability witness for `MorphismProperty.ullp` in
`Type u`. -/
theorem MorphismProperty.exists_nontrivial_mem_ullp :
    ∃ (A B : Type u) (i : A ⟶ B),
      Nontrivial A ∧ Nontrivial B ∧ ¬ IsIso i ∧ (monomorphisms (Type u)).ullp i :=
  ⟨ULift.{u} (Fin 3), ULift.{u} Bool, uliftFin3ToBool, nontrivial_ulift_fin3,
    nontrivial_ulift_bool, not_isIso_uliftFin3ToBool,
    fun _ _ p (_ : Mono p) ↦ hasUniqueLiftingProperty_of_epi_of_mono_type _ p⟩

/-- Non-degeneracy `[Nontrivial]` witness for `MorphismProperty.ullp` in `Type u`. -/
theorem MorphismProperty.exists_not_mem_ullp :
    ∃ (A B : Type u) (i : A ⟶ B),
      Nontrivial A ∧ Nontrivial B ∧ ¬ (epimorphisms (Type u)).ullp i :=
  ⟨ULift.{u} Bool, ULift.{u} (Fin 3), uliftBoolToFin3, nontrivial_ulift_bool,
    nontrivial_ulift_fin3, fun h ↦
      not_hasUniqueLiftingProperty_uliftBoolToFin3_uliftFin3ToBool
        (h uliftFin3ToBool inferInstance)⟩

/-- Non-isomorphism `[Nontrivial]` satisfiability witness for `MorphismProperty.urlp` in
`Type u`. -/
theorem MorphismProperty.exists_nontrivial_mem_urlp :
    ∃ (X Y : Type u) (p : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ IsIso p ∧ (epimorphisms (Type u)).urlp p :=
  ⟨ULift.{u} Bool, ULift.{u} (Fin 3), uliftBoolToFin3, nontrivial_ulift_bool,
    nontrivial_ulift_fin3, not_isIso_uliftBoolToFin3,
    fun _ _ i (_ : Epi i) ↦ hasUniqueLiftingProperty_of_epi_of_mono_type i _⟩

/-- Non-degeneracy `[Nontrivial]` witness for `MorphismProperty.urlp` in `Type u`. -/
theorem MorphismProperty.exists_not_mem_urlp :
    ∃ (X Y : Type u) (p : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ (monomorphisms (Type u)).urlp p :=
  ⟨ULift.{u} (Fin 3), ULift.{u} Bool, uliftFin3ToBool, nontrivial_ulift_fin3,
    nontrivial_ulift_bool, fun h ↦
      not_hasUniqueLiftingProperty_uliftBoolToFin3_uliftFin3ToBool
        (h uliftBoolToFin3 inferInstance)⟩

end TypeWitnesses

end CategoryTheory
