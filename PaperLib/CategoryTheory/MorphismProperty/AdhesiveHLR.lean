module

public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.MorphismProperty.Limits

import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Adhesive High-Level Replacement Categories and Weak Van Kampen Squares

This module develops the categorical hierarchy of high-level replacement (HLR) morphism classes,
weak Van Kampen pushout squares relative to a morphism property `M`, and adhesive HLR categories
under standard Lean axioms:

1. **Relative weak Van Kampen pushout squares (`IsPushout.IsVerticalVanKampen`,
   `IsPushout.IsHorizontalVanKampen`)**: cube stability of pushout squares restricted either to
   commutative cubes whose four vertical morphisms belong to `M` (vertical or `M`-Van Kampen
   squares) or to commutative cubes whose eight horizontal morphisms belong to `M` (horizontal
   weak Van Kampen squares), together with symmetry under `.flip`, half-cube filling, and joint
   epimorphic extensionality.
2. **High-level replacement classes and the adhesive HLR hierarchy (`MorphismProperty.IsHLRClass`,
   `MorphismProperty.AdhesiveHLR`, `MorphismProperty.HorizontalWeakAdhesiveHLR`,
   `MorphismProperty.VerticalWeakAdhesiveHLR`, `MorphismProperty.MAdhesive`,
   `MorphismProperty.WeakAdhesiveHLR`)**: subclasses of monomorphisms containing all isomorphisms
   and closed under composition, base change, and cobase change, equipped with pullbacks and
   pushouts along `M` and the corresponding full, horizontal weak, vertical weak (`M`-adhesive),
   or combined weak Van Kampen axiom.
3. **Structural theorems for HLR categories**:
   - in any `VerticalWeakAdhesiveHLR` (`MAdhesive`) category, pushouts along `M` are pullbacks
     (`VerticalWeakAdhesiveHLR.isPullback_of_isPushout_left`,
     `VerticalWeakAdhesiveHLR.isPullback_of_isPushout_right`);
   - the `M`-pushout-pullback decomposition theorem
     (`VerticalWeakAdhesiveHLR.isPushout_and_isPullback_of_decomposition`);
   - inheritance of `M` and uniqueness up to unique compatible isomorphism for pushout complements
     along `M` (`VerticalWeakAdhesiveHLR.pushoutComplement_unique`);
   - the monic subobject-union morphism theorem in `HorizontalWeakAdhesiveHLR` categories
     (`HorizontalWeakAdhesiveHLR.mono_desc_of_isPushout_of_isPullback`).
4. **Canonical instances and finite sets (`FintypeCat.adhesive`, `FintypeCat.instAdhesiveHLR`)**:
   every adhesive category induces `AdhesiveHLR (monomorphisms C)`, every category carries
   `AdhesiveHLR (isomorphisms C)`, and the category `FintypeCat.{u}` of finite types has pullbacks
   and pushouts, is adhesive, and carries a non-degenerate `AdhesiveHLR` structure on monomorphisms.

## Main declarations

* `CategoryTheory.IsPushout.IsVerticalVanKampen`,
  `CategoryTheory.IsPushout.IsHorizontalVanKampen`: vertical and horizontal weak `M`-Van Kampen
  predicates on pushout squares, with `_def`, `_iff`, `.flip`, and `exists_cube_filling`.
* `CategoryTheory.MorphismProperty.IsHLRClass`,
  `CategoryTheory.MorphismProperty.AdhesiveHLR`,
  `CategoryTheory.MorphismProperty.HorizontalWeakAdhesiveHLR`,
  `CategoryTheory.MorphismProperty.VerticalWeakAdhesiveHLR`,
  `CategoryTheory.MorphismProperty.MAdhesive`,
  `CategoryTheory.MorphismProperty.WeakAdhesiveHLR`: HLR morphism classes and adhesive HLR
  category classes.
* `CategoryTheory.MorphismProperty.VerticalWeakAdhesiveHLR.isPullback_of_isPushout_left`,
  `CategoryTheory.MorphismProperty.VerticalWeakAdhesiveHLR.isPullback_of_isPushout_right`,
  `CategoryTheory.MorphismProperty.VerticalWeakAdhesiveHLR.pushoutComplement_unique`, and
`CategoryTheory.MorphismProperty.VerticalWeakAdhesiveHLR.isPushout_and_isPullback_of_decomposition`:
  bicartesianness of `M`-pushouts, `M`-pushout-pullback decomposition, and pushout-complement
  uniqueness in `MAdhesive` categories.
* `CategoryTheory.MorphismProperty.HorizontalWeakAdhesiveHLR.mono_desc_of_isPushout_of_isPullback`,
  `CategoryTheory.MorphismProperty.HorizontalWeakAdhesiveHLR.mono_pushout_desc_of_mem`:
  monomorphicity of the union morphism from the pushout of a pullback of two `M`-morphisms.
* `FintypeCat.hasPullbacks`, `FintypeCat.hasPushouts`, `FintypeCat.adhesive`,
  `FintypeCat.instAdhesiveHLR`, `FintypeCat.monomorphisms_ne_isomorphisms`: adhesiveness and
  non-degenerate `AdhesiveHLR` structure on `FintypeCat.{u}`.
-/

public section

universe v u

namespace CategoryTheory

open Limits

section WeakVanKampen

variable {C : Type u} [Category.{v} C]
variable {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}

/-- A pushout square `H : IsPushout f g h i` is *vertically weak `M`-Van Kampen* (or
*`M`-Van Kampen*) if for every commutative cube over `(f, g, h, i)` whose back faces are pullbacks
and whose four vertical morphisms `αW, αX, αY, αZ` satisfy `M`, the top face is a pushout if and
only if both front faces are pullbacks. -/
@[nolint unusedArguments]
def IsPushout.IsVerticalVanKampen (M : MorphismProperty C) (_ : IsPushout f g h i) : Prop :=
  ∀ ⦃W' X' Y' Z' : C⦄ (f' : W' ⟶ X') (g' : W' ⟶ Y') (h' : X' ⟶ Z') (i' : Y' ⟶ Z')
    (αW : W' ⟶ W) (αX : X' ⟶ X) (αY : Y' ⟶ Y) (αZ : Z' ⟶ Z),
    M αW → M αX → M αY → M αZ →
    IsPullback f' αW αX f → IsPullback g' αW αY g →
    CommSq h' αX αZ h → CommSq i' αY αZ i → CommSq f' g' h' i' →
    (IsPushout f' g' h' i' ↔ IsPullback h' αX αZ h ∧ IsPullback i' αY αZ i)

/-- Definitional unfolding of `IsPushout.IsVerticalVanKampen`. -/
theorem IsPushout.isVerticalVanKampen_def (M : MorphismProperty C) (H : IsPushout f g h i) :
    H.IsVerticalVanKampen M =
      ∀ ⦃W' X' Y' Z' : C⦄ (f' : W' ⟶ X') (g' : W' ⟶ Y') (h' : X' ⟶ Z') (i' : Y' ⟶ Z')
        (αW : W' ⟶ W) (αX : X' ⟶ X) (αY : Y' ⟶ Y) (αZ : Z' ⟶ Z),
        M αW → M αX → M αY → M αZ →
        IsPullback f' αW αX f → IsPullback g' αW αY g →
        CommSq h' αX αZ h → CommSq i' αY αZ i → CommSq f' g' h' i' →
        (IsPushout f' g' h' i' ↔ IsPullback h' αX αZ h ∧ IsPullback i' αY αZ i) := by
  rfl

@[simp, grind =]
theorem IsPushout.isVerticalVanKampen_iff (M : MorphismProperty C) (H : IsPushout f g h i) :
    H.IsVerticalVanKampen M ↔
      ∀ ⦃W' X' Y' Z' : C⦄ (f' : W' ⟶ X') (g' : W' ⟶ Y') (h' : X' ⟶ Z') (i' : Y' ⟶ Z')
        (αW : W' ⟶ W) (αX : X' ⟶ X) (αY : Y' ⟶ Y) (αZ : Z' ⟶ Z),
        M αW → M αX → M αY → M αZ →
        IsPullback f' αW αX f → IsPullback g' αW αY g →
        CommSq h' αX αZ h → CommSq i' αY αZ i → CommSq f' g' h' i' →
        (IsPushout f' g' h' i' ↔ IsPullback h' αX αZ h ∧ IsPullback i' αY αZ i) := by
  rfl

/-- A pushout square `H : IsPushout f g h i` is *horizontally weak `M`-Van Kampen* if for every
commutative cube over `(f, g, h, i)` whose back faces are pullbacks and whose eight horizontal
morphisms `f, g, h, i, f', g', h', i'` satisfy `M`, the top face is a pushout if and only if both
front faces are pullbacks. -/
@[nolint unusedArguments]
def IsPushout.IsHorizontalVanKampen (M : MorphismProperty C) (_ : IsPushout f g h i) : Prop :=
  ∀ ⦃W' X' Y' Z' : C⦄ (f' : W' ⟶ X') (g' : W' ⟶ Y') (h' : X' ⟶ Z') (i' : Y' ⟶ Z')
    (αW : W' ⟶ W) (αX : X' ⟶ X) (αY : Y' ⟶ Y) (αZ : Z' ⟶ Z),
    M f → M g → M h → M i → M f' → M g' → M h' → M i' →
    IsPullback f' αW αX f → IsPullback g' αW αY g →
    CommSq h' αX αZ h → CommSq i' αY αZ i → CommSq f' g' h' i' →
    (IsPushout f' g' h' i' ↔ IsPullback h' αX αZ h ∧ IsPullback i' αY αZ i)

/-- Definitional unfolding of `IsPushout.IsHorizontalVanKampen`. -/
theorem IsPushout.isHorizontalVanKampen_def (M : MorphismProperty C) (H : IsPushout f g h i) :
    H.IsHorizontalVanKampen M =
      ∀ ⦃W' X' Y' Z' : C⦄ (f' : W' ⟶ X') (g' : W' ⟶ Y') (h' : X' ⟶ Z') (i' : Y' ⟶ Z')
        (αW : W' ⟶ W) (αX : X' ⟶ X) (αY : Y' ⟶ Y) (αZ : Z' ⟶ Z),
        M f → M g → M h → M i → M f' → M g' → M h' → M i' →
        IsPullback f' αW αX f → IsPullback g' αW αY g →
        CommSq h' αX αZ h → CommSq i' αY αZ i → CommSq f' g' h' i' →
        (IsPushout f' g' h' i' ↔ IsPullback h' αX αZ h ∧ IsPullback i' αY αZ i) := by
  rfl

@[simp, grind =]
theorem IsPushout.isHorizontalVanKampen_iff (M : MorphismProperty C) (H : IsPushout f g h i) :
    H.IsHorizontalVanKampen M ↔
      ∀ ⦃W' X' Y' Z' : C⦄ (f' : W' ⟶ X') (g' : W' ⟶ Y') (h' : X' ⟶ Z') (i' : Y' ⟶ Z')
        (αW : W' ⟶ W) (αX : X' ⟶ X) (αY : Y' ⟶ Y) (αZ : Z' ⟶ Z),
        M f → M g → M h → M i → M f' → M g' → M h' → M i' →
        IsPullback f' αW αX f → IsPullback g' αW αY g →
        CommSq h' αX αZ h → CommSq i' αY αZ i → CommSq f' g' h' i' →
        (IsPushout f' g' h' i' ↔ IsPullback h' αX αZ h ∧ IsPullback i' αY αZ i) := by
  rfl

/-- Every full Van Kampen pushout square is vertically weak `M`-Van Kampen for any `M`. -/
theorem IsPushout.IsVanKampen.isVerticalVanKampen {H : IsPushout f g h i}
    (H' : H.IsVanKampen) (M : MorphismProperty C) : H.IsVerticalVanKampen M := by
  intro W' X' Y' Z' f' g' h' i' αW αX αY αZ _ _ _ _ hf hg hh hi w
  exact H' f' g' h' i' αW αX αY αZ hf hg hh hi w

/-- Every full Van Kampen pushout square is horizontally weak `M`-Van Kampen for any `M`. -/
theorem IsPushout.IsVanKampen.isHorizontalVanKampen {H : IsPushout f g h i}
    (H' : H.IsVanKampen) (M : MorphismProperty C) : H.IsHorizontalVanKampen M := by
  intro W' X' Y' Z' f' g' h' i' αW αX αY αZ _ _ _ _ _ _ _ _ hf hg hh hi w
  exact H' f' g' h' i' αW αX αY αZ hf hg hh hi w

/-- Symmetry of vertically weak `M`-Van Kampen pushout squares under `.flip`. -/
theorem IsPushout.IsVerticalVanKampen.flip {M : MorphismProperty C} {H : IsPushout f g h i}
    (H' : H.IsVerticalVanKampen M) : H.flip.IsVerticalVanKampen M := by
  intro W' X' Y' Z' f' g' h' i' αW αX αY αZ hW hX hY hZ hf hg hh hi w
  simpa only [IsPushout.flip_iff, IsPullback.flip_iff, and_comm] using
    H' g' f' i' h' αW αY αX αZ hW hY hX hZ hg hf hi hh w.flip

/-- Symmetry of horizontally weak `M`-Van Kampen pushout squares under `.flip`. -/
theorem IsPushout.IsHorizontalVanKampen.flip {M : MorphismProperty C} {H : IsPushout f g h i}
    (H' : H.IsHorizontalVanKampen M) : H.flip.IsHorizontalVanKampen M := by
  intro W' X' Y' Z' f' g' h' i' αW αX αY αZ hg hf hi hh hf' hg' hh' hi' pb_f pb_g sq_h sq_i w
  simpa only [IsPushout.flip_iff, IsPullback.flip_iff, and_comm] using
    H' g' f' i' h' αW αY αX αZ hf hg hh hi hg' hf' hi' hh' pb_g pb_f sq_i sq_h w.flip

/-- Half-cube filling for a vertically weak `M`-Van Kampen pushout square: when `M` is stable
under base change and the front faces are pullbacks along `αZ ∈ M`, pulling back along `f`
completes the cube with pullback back faces and a pushout top face. -/
theorem IsPushout.IsVerticalVanKampen.exists_cube_filling {M : MorphismProperty C}
    [M.IsStableUnderBaseChange] {H : IsPushout f g h i} (H' : H.IsVerticalVanKampen M)
    {X' Y' Z' : C} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'} {αX : X' ⟶ X} {αY : Y' ⟶ Y} {αZ : Z' ⟶ Z}
    [HasPullback αX f] (hαZ : M αZ) (hh : IsPullback h' αX αZ h) (hi : IsPullback i' αY αZ i) :
    ∃ (W' : C) (f' : W' ⟶ X') (g' : W' ⟶ Y') (αW : W' ⟶ W),
      IsPullback f' αW αX f ∧ IsPullback g' αW αY g ∧ IsPushout f' g' h' i' := by
  let l := hi.lift (pullback.fst αX f ≫ h') (pullback.snd αX f ≫ g)
    (by simp only [Category.assoc, hh.toCommSq.w, pullback.condition_assoc, ← H.w])
  have hf_pb : IsPullback (pullback.fst αX f) (pullback.snd αX f) αX f :=
    IsPullback.of_hasPullback αX f
  have hg_pb : IsPullback l (pullback.snd αX f) αY g := by
    refine IsPullback.of_right' ?_ hi
    rw [← H.w]
    exact hf_pb.paste_horiz hh
  have hαX : M αX := M.of_isPullback hh hαZ
  have hαY : M αY := M.of_isPullback hi hαZ
  have hαW : M (pullback.snd αX f) := M.of_isPullback hf_pb hαX
  refine ⟨pullback αX f, pullback.fst αX f, l, pullback.snd αX f, hf_pb, hg_pb, ?_⟩
  exact (H' (pullback.fst αX f) l h' i' (pullback.snd αX f) αX αY αZ
    hαW hαX hαY hαZ hf_pb hg_pb hh.toCommSq hi.toCommSq
    ⟨by simp only [IsPullback.lift_fst, l]⟩).mpr ⟨hh, hi⟩

/-- Joint epimorphic extensionality for pullbacks over a vertically weak `M`-Van Kampen pushout
along `αZ ∈ M`. -/
theorem IsPushout.IsVerticalVanKampen.isPullback_isPullback_hom_ext {M : MorphismProperty C}
    [M.IsStableUnderBaseChange] {H : IsPushout f g h i} (H' : H.IsVerticalVanKampen M)
    {X' Y' Z' : C} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'}
    {αX : X' ⟶ X} [HasPullback αX f] {αY : Y' ⟶ Y} {αZ : Z' ⟶ Z}
    {T : C} {φ₁ φ₂ : Z' ⟶ T} (hαZ : M αZ)
    (hh : IsPullback h' αX αZ h) (hi : IsPullback i' αY αZ i)
    (hh_w : h' ≫ φ₁ = h' ≫ φ₂) (hi_w : i' ≫ φ₁ = i' ≫ φ₂) : φ₁ = φ₂ := by
  obtain ⟨_, _, _, _, _, _, hpo⟩ := H'.exists_cube_filling hαZ hh hi
  exact hpo.hom_ext hh_w hi_w

/-- Half-cube filling for a horizontally weak `M`-Van Kampen pushout square whose bottom morphisms
`f, g, h, i` belong to `M`, when `M` is stable under base change. -/
theorem IsPushout.IsHorizontalVanKampen.exists_cube_filling {M : MorphismProperty C}
    [M.IsStableUnderBaseChange] {H : IsPushout f g h i} (H' : H.IsHorizontalVanKampen M)
    (hf : M f) (hg : M g) (hh_mem : M h) (hi_mem : M i)
    {X' Y' Z' : C} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'} {αX : X' ⟶ X} {αY : Y' ⟶ Y} {αZ : Z' ⟶ Z}
    [HasPullback αX f] (hh : IsPullback h' αX αZ h) (hi : IsPullback i' αY αZ i) :
    ∃ (W' : C) (f' : W' ⟶ X') (g' : W' ⟶ Y') (αW : W' ⟶ W),
      IsPullback f' αW αX f ∧ IsPullback g' αW αY g ∧ IsPushout f' g' h' i' := by
  let l := hi.lift (pullback.fst αX f ≫ h') (pullback.snd αX f ≫ g)
    (by simp only [Category.assoc, hh.toCommSq.w, pullback.condition_assoc, ← H.w])
  have hf_pb : IsPullback (pullback.fst αX f) (pullback.snd αX f) αX f :=
    IsPullback.of_hasPullback αX f
  have hg_pb : IsPullback l (pullback.snd αX f) αY g := by
    refine IsPullback.of_right' ?_ hi
    rw [← H.w]
    exact hf_pb.paste_horiz hh
  have hf' : M (pullback.fst αX f) := M.of_isPullback hf_pb.flip hf
  have hg' : M l := M.of_isPullback hg_pb.flip hg
  have hh' : M h' := M.of_isPullback hh.flip hh_mem
  have hi' : M i' := M.of_isPullback hi.flip hi_mem
  refine ⟨pullback αX f, pullback.fst αX f, l, pullback.snd αX f, hf_pb, hg_pb, ?_⟩
  exact (H' (pullback.fst αX f) l h' i' (pullback.snd αX f) αX αY αZ
    hf hg hh_mem hi_mem hf' hg' hh' hi' hf_pb hg_pb hh.toCommSq hi.toCommSq
    ⟨by simp only [IsPullback.lift_fst, l]⟩).mpr ⟨hh, hi⟩

/-- Joint epimorphic extensionality for pullbacks over a horizontally weak `M`-Van Kampen pushout
whose bottom morphisms belong to `M`. -/
theorem IsPushout.IsHorizontalVanKampen.isPullback_isPullback_hom_ext {M : MorphismProperty C}
    [M.IsStableUnderBaseChange] {H : IsPushout f g h i} (H' : H.IsHorizontalVanKampen M)
    (hf : M f) (hg : M g) (hh_mem : M h) (hi_mem : M i)
    {X' Y' Z' : C} {h' : X' ⟶ Z'} {i' : Y' ⟶ Z'}
    {αX : X' ⟶ X} [HasPullback αX f] {αY : Y' ⟶ Y} {αZ : Z' ⟶ Z}
    {T : C} {φ₁ φ₂ : Z' ⟶ T}
    (hh : IsPullback h' αX αZ h) (hi : IsPullback i' αY αZ i)
    (hh_w : h' ≫ φ₁ = h' ≫ φ₂) (hi_w : i' ≫ φ₁ = i' ≫ φ₂) : φ₁ = φ₂ := by
  obtain ⟨_, _, _, _, _, _, hpo⟩ := H'.exists_cube_filling hf hg hh_mem hi_mem hh hi
  exact hpo.hom_ext hh_w hi_w

end WeakVanKampen

namespace MorphismProperty

section HLRHierarchy

variable {C : Type u} [Category.{v} C]

/-- A morphism property `M` is a *high-level replacement (HLR) class* if every morphism in `M` is
a monomorphism, `M` contains all isomorphisms, and `M` is multiplicative and stable under both
base change (pullbacks) and cobase change (pushouts). -/
class IsHLRClass (M : MorphismProperty C) : Prop extends
    M.IsMultiplicative, M.IsStableUnderBaseChange, M.IsStableUnderCobaseChange where
  /-- Every morphism in `M` is a monomorphism. -/
  le_monomorphisms : M ≤ monomorphisms C
  /-- Every isomorphism in `C` belongs to `M`. -/
  isomorphisms_le : isomorphisms C ≤ M := isomorphisms_le_of_containsIdentities M

/-- Every morphism satisfying an HLR class `M` is a monomorphism. -/
theorem mono_of (M : MorphismProperty C) [IsHLRClass M] {X Y : C} {f : X ⟶ Y} (hf : M f) :
    Mono f :=
  (monomorphisms.iff (f := f)).mp (IsHLRClass.le_monomorphisms f hf)

/-- In any adhesive category, the class of all monomorphisms forms an HLR morphism class. -/
instance instIsHLRClassMonomorphisms [Adhesive C] : IsHLRClass (monomorphisms C) where
  le_monomorphisms := le_rfl
  toIsStableUnderCobaseChange :=
    ⟨fun sq hf => by
      rw [monomorphisms.iff] at hf ⊢
      exact Adhesive.mono_of_isPushout_of_mono_right sq⟩

/-- On any category `C`, the class of all isomorphisms forms an HLR morphism class. -/
instance instIsHLRClassIsomorphisms : IsHLRClass (isomorphisms C) where
  le_monomorphisms _ _ f hf := by
    rw [isomorphisms.iff] at hf
    rw [monomorphisms.iff]
    infer_instance
  isomorphisms_le := le_rfl

/-- `(C, M)` is an *adhesive HLR category* if `M` is an HLR morphism class, `C` has pullbacks and
pushouts along `M`-morphisms, and pushouts along `M`-morphisms are (full) Van Kampen squares. -/
class AdhesiveHLR (M : MorphismProperty C) : Prop extends IsHLRClass M where
  /-- Pullbacks along a left leg in `M` exist. -/
  hasPullback_of_mem_left : ∀ {X Y S : C} (f : X ⟶ S) (g : Y ⟶ S), M f → HasPullback f g
  /-- Pushouts along a left leg in `M` exist. -/
  hasPushout_of_mem_left : ∀ {X Y S : C} (f : S ⟶ X) (g : S ⟶ Y), M f → HasPushout f g
  /-- Pushout squares with top-left leg in `M` are Van Kampen pushouts. -/
  van_kampen : ∀ {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z},
    M f → (H : IsPushout f g h i) → H.IsVanKampen

/-- `(C, M)` is a *horizontally weak adhesive HLR category* if `M` is an HLR morphism class, `C`
has pullbacks and pushouts along `M`-morphisms, and pushouts along `M`-morphisms satisfy the weak
Van Kampen property for cubes whose eight horizontal morphisms lie in `M`. -/
class HorizontalWeakAdhesiveHLR (M : MorphismProperty C) : Prop extends IsHLRClass M where
  /-- Pullbacks along a left leg in `M` exist. -/
  hasPullback_of_mem_left : ∀ {X Y S : C} (f : X ⟶ S) (g : Y ⟶ S), M f → HasPullback f g
  /-- Pushouts along a left leg in `M` exist. -/
  hasPushout_of_mem_left : ∀ {X Y S : C} (f : S ⟶ X) (g : S ⟶ Y), M f → HasPushout f g
  /-- Pushout squares with top-left leg in `M` are horizontally weak `M`-Van Kampen. -/
  horizontal_van_kampen : ∀ {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z},
    M f → (H : IsPushout f g h i) → H.IsHorizontalVanKampen M

/-- `(C, M)` is a *vertically weak adhesive HLR category* (equivalently, an *`M`-adhesive
category*) if `M` is an HLR morphism class, `C` has pullbacks and pushouts along `M`-morphisms,
and pushouts along `M`-morphisms satisfy the weak Van Kampen property for cubes whose four
vertical morphisms lie in `M`. -/
class VerticalWeakAdhesiveHLR (M : MorphismProperty C) : Prop extends IsHLRClass M where
  /-- Pullbacks along a left leg in `M` exist. -/
  hasPullback_of_mem_left : ∀ {X Y S : C} (f : X ⟶ S) (g : Y ⟶ S), M f → HasPullback f g
  /-- Pushouts along a left leg in `M` exist. -/
  hasPushout_of_mem_left : ∀ {X Y S : C} (f : S ⟶ X) (g : S ⟶ Y), M f → HasPushout f g
  /-- Pushout squares with top-left leg in `M` are vertically weak `M`-Van Kampen. -/
  vertical_van_kampen : ∀ {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z},
    M f → (H : IsPushout f g h i) → H.IsVerticalVanKampen M

/-- `M`-adhesive categories coincide with vertically weak adhesive HLR categories. -/
abbrev MAdhesive (M : MorphismProperty C) : Prop := VerticalWeakAdhesiveHLR M

/-- `(C, M)` is a *weak adhesive HLR category* if it satisfies both the horizontal and vertical
weak `M`-Van Kampen axioms for pushouts along `M`-morphisms. -/
class WeakAdhesiveHLR (M : MorphismProperty C) : Prop extends
    HorizontalWeakAdhesiveHLR M, VerticalWeakAdhesiveHLR M

/-- Every adhesive category `C` forms an adhesive HLR category with respect to `monomorphisms C`. -/
instance instAdhesiveHLRMonomorphisms [Adhesive C] : AdhesiveHLR (monomorphisms C) where
  hasPullback_of_mem_left f g hf := by
    rw [monomorphisms.iff] at hf
    infer_instance
  hasPushout_of_mem_left f g hf := by
    rw [monomorphisms.iff] at hf
    infer_instance
  van_kampen hf H := by
    rw [monomorphisms.iff] at hf
    exact Adhesive.van_kampen H

/-- Every category `C` forms an adhesive HLR category with respect to `isomorphisms C`. -/
instance instAdhesiveHLRIsomorphisms : AdhesiveHLR (isomorphisms C) where
  hasPullback_of_mem_left f g hf := by
    rw [isomorphisms.iff] at hf
    exact (IsPullback.of_vert_isIso (fst := g ≫ inv f) (snd := 𝟙 _) ⟨by simp⟩).hasPullback
  hasPushout_of_mem_left f g hf := by
    rw [isomorphisms.iff] at hf
    exact (IsPushout.of_horiz_isIso (inl := inv f ≫ g) (inr := 𝟙 _) ⟨by simp⟩).hasPushout
  van_kampen {W X Y Z f g h i} hf H := by
    rw [isomorphisms.iff] at hf
    have hi_iso : IsIso i := H.flip.isIso_inl_of_isIso
    intro W' X' Y' Z' f' g' h' i' αW αX αY αZ pb_f pb_g sq_h sq_i sq_top
    have hf'_iso : IsIso f' := pb_f.flip.isIso_snd_of_isIso
    constructor
    · intro hpo'
      have hi'_iso : IsIso i' := hpo'.flip.isIso_inl_of_isIso
      have hi_pb : IsPullback i' αY αZ i := IsPullback.of_horiz_isIso sq_i
      refine ⟨?_, hi_pb⟩
      have h_paste : IsPullback (f' ≫ h') αW αZ (f ≫ h) := by
        rw [sq_top.w, H.w]
        exact pb_g.paste_horiz hi_pb
      exact h_paste.of_iso (asIso f') (Iso.refl _) (asIso f) (Iso.refl _)
        (by simp) pb_f.w.symm (by simp) (by simp)
    · rintro ⟨_, hi_pb⟩
      have hi'_iso : IsIso i' := hi_pb.flip.isIso_snd_of_isIso
      exact IsPushout.of_horiz_isIso sq_top

/-- Every `AdhesiveHLR` category is a `WeakAdhesiveHLR` category (and hence both horizontally and
vertically weak adhesive HLR). -/
instance AdhesiveHLR.instWeakAdhesiveHLR {M : MorphismProperty C} [AdhesiveHLR M] :
    WeakAdhesiveHLR M where
  hasPullback_of_mem_left := AdhesiveHLR.hasPullback_of_mem_left
  hasPushout_of_mem_left := AdhesiveHLR.hasPushout_of_mem_left
  horizontal_van_kampen hf H := (AdhesiveHLR.van_kampen hf H).isHorizontalVanKampen M
  vertical_van_kampen hf H := (AdhesiveHLR.van_kampen hf H).isVerticalVanKampen M

/-- Pullbacks along a right leg in `M` exist in an `AdhesiveHLR` category. -/
theorem AdhesiveHLR.hasPullback_of_mem_right {M : MorphismProperty C} [AdhesiveHLR M]
    {X Y S : C} (f : X ⟶ S) (g : Y ⟶ S) (hg : M g) : HasPullback f g :=
  have := AdhesiveHLR.hasPullback_of_mem_left g f hg
  hasPullback_symmetry g f

/-- Pushouts along a right leg in `M` exist in an `AdhesiveHLR` category. -/
theorem AdhesiveHLR.hasPushout_of_mem_right {M : MorphismProperty C} [AdhesiveHLR M]
    {X Y S : C} (f : S ⟶ X) (g : S ⟶ Y) (hg : M g) : HasPushout f g :=
  have := AdhesiveHLR.hasPushout_of_mem_left g f hg
  hasPushout_symmetry g f

/-- Pushouts along a right leg in `M` are Van Kampen in an `AdhesiveHLR` category. -/
theorem AdhesiveHLR.van_kampen_of_right {M : MorphismProperty C} [AdhesiveHLR M]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hg : M g) (H : IsPushout f g h i) : H.IsVanKampen :=
  (AdhesiveHLR.van_kampen hg H.flip).flip

/-- Pullbacks along a right leg in `M` exist in a `HorizontalWeakAdhesiveHLR` category. -/
theorem HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right {M : MorphismProperty C}
    [HorizontalWeakAdhesiveHLR M] {X Y S : C} (f : X ⟶ S) (g : Y ⟶ S) (hg : M g) :
    HasPullback f g :=
  have := HorizontalWeakAdhesiveHLR.hasPullback_of_mem_left g f hg
  hasPullback_symmetry g f

/-- Pushouts along a right leg in `M` exist in a `HorizontalWeakAdhesiveHLR` category. -/
theorem HorizontalWeakAdhesiveHLR.hasPushout_of_mem_right {M : MorphismProperty C}
    [HorizontalWeakAdhesiveHLR M] {X Y S : C} (f : S ⟶ X) (g : S ⟶ Y) (hg : M g) :
    HasPushout f g :=
  have := HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left g f hg
  hasPushout_symmetry g f

/-- Pushouts along a right leg in `M` are horizontally weak `M`-Van Kampen. -/
theorem HorizontalWeakAdhesiveHLR.horizontal_van_kampen_of_right {M : MorphismProperty C}
    [HorizontalWeakAdhesiveHLR M] {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hg : M g) (H : IsPushout f g h i) : H.IsHorizontalVanKampen M :=
  (HorizontalWeakAdhesiveHLR.horizontal_van_kampen hg H.flip).flip

/-- Pullbacks along a right leg in `M` exist in a `VerticalWeakAdhesiveHLR` (`MAdhesive`)
category. -/
theorem VerticalWeakAdhesiveHLR.hasPullback_of_mem_right {M : MorphismProperty C}
    [VerticalWeakAdhesiveHLR M] {X Y S : C} (f : X ⟶ S) (g : Y ⟶ S) (hg : M g) :
    HasPullback f g :=
  have := VerticalWeakAdhesiveHLR.hasPullback_of_mem_left g f hg
  hasPullback_symmetry g f

/-- Pushouts along a right leg in `M` exist in a `VerticalWeakAdhesiveHLR` (`MAdhesive`)
category. -/
theorem VerticalWeakAdhesiveHLR.hasPushout_of_mem_right {M : MorphismProperty C}
    [VerticalWeakAdhesiveHLR M] {X Y S : C} (f : S ⟶ X) (g : S ⟶ Y) (hg : M g) :
    HasPushout f g :=
  have := VerticalWeakAdhesiveHLR.hasPushout_of_mem_left g f hg
  hasPushout_symmetry g f

/-- Pushouts along a right leg in `M` are vertically weak `M`-Van Kampen. -/
theorem VerticalWeakAdhesiveHLR.vertical_van_kampen_of_right {M : MorphismProperty C}
    [VerticalWeakAdhesiveHLR M] {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hg : M g) (H : IsPushout f g h i) : H.IsVerticalVanKampen M :=
  (VerticalWeakAdhesiveHLR.vertical_van_kampen hg H.flip).flip

end HLRHierarchy

section VerticalTheorems

variable {C : Type u} [Category.{v} C] {M : MorphismProperty C}

/-- In a `VerticalWeakAdhesiveHLR` (`MAdhesive`) category, every pushout square along a left-top
morphism `f` in `M` is also a pullback square. -/
theorem VerticalWeakAdhesiveHLR.isPullback_of_isPushout_left [VerticalWeakAdhesiveHLR M]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hf : M f) (H : IsPushout f g h i) : IsPullback f g h i := by
  have : Mono f := M.mono_of hf
  have hi : M i := M.of_isPushout H.flip hf
  exact ((VerticalWeakAdhesiveHLR.vertical_van_kampen hf H
    (𝟙 W) g g (𝟙 Y) (𝟙 W) f (𝟙 Y) i
    (M.id_mem W) hf (M.id_mem Y) hi
    (IsKernelPair.id_of_mono f) (IsPullback.of_vert_isIso ⟨by simp⟩)
    H.1.flip ⟨rfl⟩ ⟨by simp⟩).mp (IsPushout.of_horiz_isIso ⟨by simp⟩)).1.flip

/-- In a `VerticalWeakAdhesiveHLR` (`MAdhesive`) category, every pushout square along a left-side
morphism `g` in `M` is also a pullback square. -/
theorem VerticalWeakAdhesiveHLR.isPullback_of_isPushout_right [VerticalWeakAdhesiveHLR M]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hg : M g) (H : IsPushout f g h i) : IsPullback f g h i :=
  (isPullback_of_isPushout_left hg H.flip).flip

/-- In a `HorizontalWeakAdhesiveHLR` category, every pushout square whose two span legs `f` and `g`
both lie in `M` is also a pullback square. -/
theorem HorizontalWeakAdhesiveHLR.isPullback_of_isPushout [HorizontalWeakAdhesiveHLR M]
    {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hf : M f) (hg : M g) (H : IsPushout f g h i) : IsPullback f g h i := by
  have : Mono f := M.mono_of hf
  have hh : M h := M.of_isPushout H hg
  have hi : M i := M.of_isPushout H.flip hf
  exact ((HorizontalWeakAdhesiveHLR.horizontal_van_kampen hf H
    (𝟙 W) g g (𝟙 Y) (𝟙 W) f (𝟙 Y) i
    hf hg hh hi (M.id_mem W) hg hg (M.id_mem Y)
    (IsKernelPair.id_of_mono f) (IsPullback.of_vert_isIso ⟨by simp⟩)
    H.1.flip ⟨rfl⟩ ⟨by simp⟩).mp (IsPushout.of_horiz_isIso ⟨by simp⟩)).1.flip

/-- **`M`-Pushout-Pullback Decomposition**: in a `VerticalWeakAdhesiveHLR` (`MAdhesive`) category,
given horizontally composable squares with left square `CommSq b c a d`, right pullback square
`IsPullback e a g f`, exterior pushout square `IsPushout (b ≫ e) c g (d ≫ f)`, `M f`, and
`M b ∨ M c`, both inner squares are pushouts and the left square is also a pullback. -/
theorem VerticalWeakAdhesiveHLR.isPushout_and_isPullback_of_decomposition
    [VerticalWeakAdhesiveHLR M]
    {A B C₀ D E F : C} {b : A ⟶ B} {e : B ⟶ E} {c : A ⟶ C₀} {a : B ⟶ D} {g : E ⟶ F}
    {d : C₀ ⟶ D} {f : D ⟶ F}
    (sq_left : CommSq b c a d) (pb_right : IsPullback e a g f)
    (po_ext : IsPushout (b ≫ e) c g (d ≫ f)) (hf : M f) (hbc : M b ∨ M c) :
    IsPushout b c a d ∧ IsPushout e a g f ∧ IsPullback b c a d := by
  have he : M e := M.of_isPullback pb_right.flip hf
  have : Mono e := M.mono_of he
  have : Mono f := M.mono_of hf
  have hvk : po_ext.IsVerticalVanKampen M := by
    rcases hbc with hb | hc
    · exact VerticalWeakAdhesiveHLR.vertical_van_kampen (M.comp_mem b e hb he) po_ext
    · exact VerticalWeakAdhesiveHLR.vertical_van_kampen_of_right hc po_ext
  have pb_back_left : IsPullback b (𝟙 A) e (b ≫ e) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have pb_back_right : IsPullback c (𝟙 A) (𝟙 C₀) c :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  have pb_front_right : IsPullback d (𝟙 C₀) f (d ≫ f) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have po_left : IsPushout b c a d :=
    (hvk b c a d (𝟙 A) e (𝟙 C₀) f
      (M.id_mem A) he (M.id_mem C₀) hf
      pb_back_left pb_back_right pb_right.flip.toCommSq pb_front_right.toCommSq sq_left).mpr
      ⟨pb_right.flip, pb_front_right⟩
  have po_right : IsPushout e a g f := po_ext.of_left pb_right.w po_left
  have pb_left : IsPullback b c a d := by
    rcases hbc with hb | hc
    · exact isPullback_of_isPushout_left hb po_left
    · exact isPullback_of_isPushout_right hc po_left
  exact ⟨po_left, po_right, pb_left⟩

/-- In a `VerticalWeakAdhesiveHLR` (`MAdhesive`) category, if `(b, a)` is a pushout complement of
`i : A ⟶ C₀` and `m : C₀ ⟶ D` with `M i` and `M m`, then `M b` holds. -/
theorem VerticalWeakAdhesiveHLR.mem_of_pushoutComplement [VerticalWeakAdhesiveHLR M]
    {A B C₀ D : C} {i : A ⟶ C₀} {b : A ⟶ B} {m : C₀ ⟶ D} {a : B ⟶ D}
    (hi : M i) (hm : M m) (H : IsPushout i b m a) : M b :=
  M.of_isPullback (isPullback_of_isPushout_left hi H) hm

/-- Auxiliary directed morphism between any two pushout complements along `i ∈ M`, constructed by
pulling back the second pushout square along the cobase-changed `M`-morphism of the first. -/
private theorem exists_hom_of_pushoutComplement [VerticalWeakAdhesiveHLR M]
    {A B₁ B₂ C₀ D : C} {i : A ⟶ C₀} {m : C₀ ⟶ D} {b₁ : A ⟶ B₁} {a₁ : B₁ ⟶ D}
    {b₂ : A ⟶ B₂} {a₂ : B₂ ⟶ D}
    (hi : M i) (H₁ : IsPushout i b₁ m a₁) (H₂ : IsPushout i b₂ m a₂) :
    ∃ φ : B₂ ⟶ B₁, b₂ ≫ φ = b₁ ∧ φ ≫ a₁ = a₂ := by
  have ha₁ : M a₁ := M.of_isPushout H₁.flip hi
  have ha₂ : M a₂ := M.of_isPushout H₂.flip hi
  have : Mono i := M.mono_of hi
  have : Mono a₂ := M.mono_of ha₂
  have : HasPullback a₁ a₂ := VerticalWeakAdhesiveHLR.hasPullback_of_mem_left a₁ a₂ ha₁
  let p₁ : pullback a₁ a₂ ⟶ B₁ := pullback.fst a₁ a₂
  let p₂ : pullback a₁ a₂ ⟶ B₂ := pullback.snd a₁ a₂
  have pb_P : IsPullback p₂ p₁ a₂ a₁ := (IsPullback.of_hasPullback a₁ a₂).flip
  have hp₁ : M p₁ := M.of_isPullback pb_P ha₂
  let u : A ⟶ pullback a₁ a₂ := pullback.lift b₁ b₂ (H₁.w.symm.trans H₂.w)
  have hu₁ : u ≫ p₁ = b₁ := pullback.lift_fst _ _ _
  have hu₂ : u ≫ p₂ = b₂ := pullback.lift_snd _ _ _
  have pb₂ : IsPullback i b₂ m a₂ := VerticalWeakAdhesiveHLR.isPullback_of_isPushout_left hi H₂
  have pb_u : IsPullback u (𝟙 A) p₁ b₁ := by
    refine IsPullback.of_right ?_ (by simp [hu₁]) pb_P
    rw [hu₂]
    exact IsPullback.of_vert_isIso_mono ⟨by simp [← H₁.w, H₂.w]⟩
  have hpo_top : IsPushout (𝟙 A) u b₂ p₂ :=
    (VerticalWeakAdhesiveHLR.vertical_van_kampen hi H₁
      (𝟙 A) u b₂ p₂ (𝟙 A) i p₁ a₂
      (M.id_mem A) hi hp₁ ha₂
      (IsKernelPair.id_of_mono i) pb_u pb₂.flip.toCommSq pb_P.toCommSq
      ⟨by simp [hu₂]⟩).mpr ⟨pb₂.flip, pb_P⟩
  have : IsIso p₂ := hpo_top.flip.isIso_inl_of_isIso
  refine ⟨inv p₂ ≫ p₁, ?_, ?_⟩
  · rw [← hu₂, Category.assoc, IsIso.hom_inv_id_assoc, hu₁]
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

/-- Pushout complements along an `M`-morphism `i` in a `VerticalWeakAdhesiveHLR` (`MAdhesive`)
category are unique up to a unique compatible isomorphism. -/
theorem VerticalWeakAdhesiveHLR.existsUnique_pushoutComplement_iso [VerticalWeakAdhesiveHLR M]
    {A B₁ B₂ C₀ D : C} {i : A ⟶ C₀} {m : C₀ ⟶ D}
    {b₁ : A ⟶ B₁} {a₁ : B₁ ⟶ D} {b₂ : A ⟶ B₂} {a₂ : B₂ ⟶ D}
    (hi : M i) (H₁ : IsPushout i b₁ m a₁) (H₂ : IsPushout i b₂ m a₂) :
    ∃! e : B₁ ≅ B₂, b₁ ≫ e.hom = b₂ ∧ e.hom ≫ a₂ = a₁ := by
  have ha₁ : M a₁ := M.of_isPushout H₁.flip hi
  have ha₂ : M a₂ := M.of_isPushout H₂.flip hi
  have : Mono a₁ := M.mono_of ha₁
  have : Mono a₂ := M.mono_of ha₂
  obtain ⟨f₁₂, hf₁₂_b, hf₁₂_a⟩ := exists_hom_of_pushoutComplement hi H₂ H₁
  obtain ⟨f₂₁, _, hf₂₁_a⟩ := exists_hom_of_pushoutComplement hi H₁ H₂
  let e : B₁ ≅ B₂ :=
    { hom := f₁₂
      inv := f₂₁
      hom_inv_id := by
        rw [← cancel_mono a₁, Category.assoc, hf₂₁_a, hf₁₂_a, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono a₂, Category.assoc, hf₁₂_a, hf₂₁_a, Category.id_comp] }
  refine ⟨e, ⟨hf₁₂_b, hf₁₂_a⟩, ?_⟩
  rintro e' ⟨_, he'_a⟩
  ext
  rw [← cancel_mono a₂]
  exact he'_a.trans hf₁₂_a.symm

/-- **Uniqueness and `M`-Inheritance of Pushout Complements**: in a `VerticalWeakAdhesiveHLR`
(`MAdhesive`) category, for any `i : A ⟶ C₀` in `M`, any `m : C₀ ⟶ D`, and any two pushout
complements `H₁ : IsPushout i b₁ m a₁` and `H₂ : IsPushout i b₂ m a₂`, the morphisms `a₁` and `a₂`
belong to `M`, `M m` implies `M b₁ ∧ M b₂`, and there exists a unique isomorphism `e : B₁ ≅ B₂`
satisfying `b₁ ≫ e.hom = b₂` and `e.hom ≫ a₂ = a₁`. -/
theorem VerticalWeakAdhesiveHLR.pushoutComplement_unique [VerticalWeakAdhesiveHLR M]
    {A B₁ B₂ C₀ D : C} {i : A ⟶ C₀} {m : C₀ ⟶ D}
    {b₁ : A ⟶ B₁} {a₁ : B₁ ⟶ D} {b₂ : A ⟶ B₂} {a₂ : B₂ ⟶ D}
    (hi : M i) (H₁ : IsPushout i b₁ m a₁) (H₂ : IsPushout i b₂ m a₂) :
    M a₁ ∧ M a₂ ∧ (M m → M b₁ ∧ M b₂) ∧
      (∃! e : B₁ ≅ B₂, b₁ ≫ e.hom = b₂ ∧ e.hom ≫ a₂ = a₁) :=
  ⟨M.of_isPushout H₁.flip hi, M.of_isPushout H₂.flip hi,
    fun hm => ⟨mem_of_pushoutComplement hi hm H₁, mem_of_pushoutComplement hi hm H₂⟩,
    existsUnique_pushoutComplement_iso hi H₁ H₂⟩

end VerticalTheorems

section HorizontalUnionTheorem

variable {C : Type u} [Category.{v} C] {M : MorphismProperty C}

/-- Half-cancellation step for `HorizontalWeakAdhesiveHLR.mono_desc_of_isPushout_of_isPullback`:
given `f ≫ u = g ≫ u` for the union morphism `u : D ⟶ E`, pulling `g` back along `c₁ : B₁ ⟶ D`
equalizes `f` and `g`. -/
private theorem mono_desc_half [HorizontalWeakAdhesiveHLR M]
    {A B₁ B₂ D E K : C} {b₁ : A ⟶ B₁} {b₂ : A ⟶ B₂}
    {c₁ : B₁ ⟶ D} {c₂ : B₂ ⟶ D} {d₁ : B₁ ⟶ E} {d₂ : B₂ ⟶ E}
    (hd₁ : M d₁) (hd₂ : M d₂)
    (hpo : IsPushout b₁ b₂ c₁ c₂) (hpb : IsPullback b₁ b₂ d₁ d₂)
    {u : D ⟶ E} (hu₁ : c₁ ≫ u = d₁) (hu₂ : c₂ ≫ u = d₂)
    {f g : K ⟶ D} (w : f ≫ u = g ≫ u)
    [HasPullback g c₁] :
    pullback.fst g c₁ ≫ f = pullback.fst g c₁ ≫ g := by
  have hb₂ : M b₂ := M.of_isPullback hpb hd₁
  have hb₁ : M b₁ := M.of_isPullback hpb.flip hd₂
  have hc₁ : M c₁ := M.of_isPushout hpo hb₂
  have hc₂ : M c₂ := M.of_isPushout hpo.flip hb₁
  have : Mono d₁ := M.mono_of hd₁
  have : HasPullback f c₁ := HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right f c₁ hc₁
  have : HasPullback f c₂ := HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right f c₂ hc₂
  let l₁ := pullback.fst f c₁
  let f₁ := pullback.snd f c₁
  let l₂ := pullback.fst f c₂
  let f₂ := pullback.snd f c₂
  let m₁ := pullback.fst g c₁
  let g₁ := pullback.snd g c₁
  have sq_f_1 : IsPullback l₁ f₁ f c₁ := IsPullback.of_hasPullback f c₁
  have sq_f_2 : IsPullback l₂ f₂ f c₂ := IsPullback.of_hasPullback f c₂
  have sq_g_1 : IsPullback m₁ g₁ g c₁ := IsPullback.of_hasPullback g c₁
  have hl₁ : M l₁ := M.of_isPullback sq_f_1.flip hc₁
  have hl₂ : M l₂ := M.of_isPullback sq_f_2.flip hc₂
  have : HasPullback f₁ b₁ := HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right f₁ b₁ hb₁
  have hvk₀ : hpo.IsHorizontalVanKampen M :=
    HorizontalWeakAdhesiveHLR.horizontal_van_kampen hb₁ hpo
  obtain ⟨_, b₁', b₂', _, p₁, p₂, hpo'⟩ :=
    hvk₀.exists_cube_filling hb₁ hb₂ hc₁ hc₂ sq_f_1 sq_f_2
  have hb₁' : M b₁' := M.of_isPullback p₁.flip hb₁
  have hb₂' : M b₂' := M.of_isPullback p₂.flip hb₂
  have hvk₁ : hpo'.IsHorizontalVanKampen M :=
    HorizontalWeakAdhesiveHLR.horizontal_van_kampen hb₁' hpo'
  have : HasPullback m₁ l₁ := HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right m₁ l₁ hl₁
  have : HasPullback m₁ l₂ := HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right m₁ l₂ hl₂
  let sq₁₁ : IsPullback (pullback.fst m₁ l₁) (pullback.snd m₁ l₁) m₁ l₁ :=
    IsPullback.of_hasPullback m₁ l₁
  let sq₁₂ : IsPullback (pullback.fst m₁ l₂) (pullback.snd m₁ l₂) m₁ l₂ :=
    IsPullback.of_hasPullback m₁ l₂
  have : HasPullback (pullback.snd m₁ l₁) b₁' :=
    HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right _ b₁' hb₁'
  apply hvk₁.isPullback_isPullback_hom_ext hb₁' hb₂' hl₁ hl₂ sq₁₁ sq₁₂
  · rw [pullback.condition_assoc, sq_f_1.w, sq_g_1.w, ← Category.assoc, ← Category.assoc]
    refine ?_ =≫ c₁
    rw [← cancel_mono d₁, ← hu₁]
    calc
      (pullback.snd m₁ l₁ ≫ f₁) ≫ c₁ ≫ u
          = pullback.snd m₁ l₁ ≫ f₁ ≫ c₁ ≫ u := by rw [Category.assoc]
      _ = pullback.snd m₁ l₁ ≫ l₁ ≫ f ≫ u := by rw [← sq_f_1.w_assoc]
      _ = pullback.fst m₁ l₁ ≫ m₁ ≫ g ≫ u := by rw [← pullback.condition_assoc, w]
      _ = pullback.fst m₁ l₁ ≫ g₁ ≫ c₁ ≫ u := by rw [sq_g_1.w_assoc]
      _ = (pullback.fst m₁ l₁ ≫ g₁) ≫ c₁ ≫ u := by rw [Category.assoc]
  · have h_eq : (pullback.fst m₁ l₂ ≫ g₁) ≫ d₁ = (pullback.snd m₁ l₂ ≫ f₂) ≫ d₂ := by
      rw [← hu₁, ← hu₂, Category.assoc, ← sq_g_1.w_assoc, sq₁₂.w_assoc, ← w,
        Category.assoc, ← sq_f_2.w_assoc]
    let v : pullback m₁ l₂ ⟶ A := hpb.lift (pullback.fst m₁ l₂ ≫ g₁) (pullback.snd m₁ l₂ ≫ f₂) h_eq
    have hv₁ : v ≫ b₁ = pullback.fst m₁ l₂ ≫ g₁ := hpb.lift_fst _ _ _
    have hv₂ : v ≫ b₂ = pullback.snd m₁ l₂ ≫ f₂ := hpb.lift_snd _ _ _
    rw [sq₁₂.w_assoc, sq_f_2.w, ← Category.assoc, ← hv₂, Category.assoc, ← hpo.w,
      ← Category.assoc, hv₁, Category.assoc, ← sq_g_1.w]

/-- **Monic Union Morphism Theorem (`HorizontalWeakAdhesiveHLR`)**: if `d₁ : B₁ ⟶ E` and
`d₂ : B₂ ⟶ E` belong to `M`, `hpb : IsPullback b₁ b₂ d₁ d₂` is their pullback, and
`hpo : IsPushout b₁ b₂ c₁ c₂` is the pushout of `(b₁, b₂)`, then the induced mediating morphism
`hpo.desc d₁ d₂ hpb.w : D ⟶ E` is a monomorphism. -/
theorem HorizontalWeakAdhesiveHLR.mono_desc_of_isPushout_of_isPullback
    [HorizontalWeakAdhesiveHLR M]
    {A B₁ B₂ D E : C} {b₁ : A ⟶ B₁} {b₂ : A ⟶ B₂}
    {c₁ : B₁ ⟶ D} {c₂ : B₂ ⟶ D} {d₁ : B₁ ⟶ E} {d₂ : B₂ ⟶ E}
    (hd₁ : M d₁) (hd₂ : M d₂)
    (hpo : IsPushout b₁ b₂ c₁ c₂) (hpb : IsPullback b₁ b₂ d₁ d₂) :
    Mono (hpo.desc d₁ d₂ hpb.w) where
  right_cancellation {K} f g w := by
    have hb₂ : M b₂ := M.of_isPullback hpb hd₁
    have hb₁ : M b₁ := M.of_isPullback hpb.flip hd₂
    have hc₁ : M c₁ := M.of_isPushout hpo hb₂
    have hc₂ : M c₂ := M.of_isPushout hpo.flip hb₁
    have : HasPullback g c₁ := HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right g c₁ hc₁
    have : HasPullback g c₂ := HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right g c₂ hc₂
    have : HasPullback (pullback.snd g c₁) b₁ :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right _ b₁ hb₁
    have hvk₀ : hpo.IsHorizontalVanKampen M :=
      HorizontalWeakAdhesiveHLR.horizontal_van_kampen hb₁ hpo
    apply hvk₀.isPullback_isPullback_hom_ext hb₁ hb₂ hc₁ hc₂
      (IsPullback.of_hasPullback g c₁) (IsPullback.of_hasPullback g c₂)
    · exact mono_desc_half hd₁ hd₂ hpo hpb (hpo.inl_desc _ _ _) (hpo.inr_desc _ _ _) w
    · exact mono_desc_half hd₂ hd₁ hpo.flip hpb.flip (hpo.inr_desc _ _ _) (hpo.inl_desc _ _ _) w

/-- Specialisation of `HorizontalWeakAdhesiveHLR.mono_desc_of_isPushout_of_isPullback` to chosen
`pullback` and `pushout` objects. -/
theorem HorizontalWeakAdhesiveHLR.mono_pushout_desc_of_mem
    [HorizontalWeakAdhesiveHLR M]
    {Z A B : C} {a : A ⟶ Z} {b : B ⟶ Z} (ha : M a) (hb : M b)
    [HasPullback a b] [HasPushout (pullback.fst a b) (pullback.snd a b)] :
    Mono (pushout.desc a b pullback.condition) := by
  have hpo := IsPushout.of_hasPushout (pullback.fst a b) (pullback.snd a b)
  have h_eq : pushout.desc a b pullback.condition = hpo.desc a b pullback.condition := by
    apply pushout.hom_ext <;> simp
  rw [h_eq]
  exact mono_desc_of_isPushout_of_isPullback ha hb hpo (IsPullback.of_hasPullback a b)

end HorizontalUnionTheorem

end MorphismProperty

end CategoryTheory

namespace FintypeCat

open CategoryTheory CategoryTheory.Limits

private lemma isClosedUnderIsomorphisms_finite :
    ObjectProperty.IsClosedUnderIsomorphisms (C := Type u) Finite where
  of_iso e hX := @Finite.of_equiv _ _ hX e.toEquiv

private lemma isClosedUnderLimitsOfShape_finite (J : Type) [SmallCategory J] [Finite J] :
    ObjectProperty.IsClosedUnderLimitsOfShape (C := Type u) Finite J := by
  have := isClosedUnderIsomorphisms_finite.{u}
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' (P := (Finite : ObjectProperty (Type u))) ?_
  rintro _ ⟨F, hF⟩
  have : ∀ j, Finite (F.obj j) := hF
  exact Finite.of_equiv F.sections (Types.isLimitEquivSections (limit.isLimit F)).symm

private lemma isClosedUnderColimitsOfShape_finite (J : Type) [SmallCategory J] [Finite J] :
    ObjectProperty.IsClosedUnderColimitsOfShape (C := Type u) Finite J := by
  have := isClosedUnderIsomorphisms_finite.{u}
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' (P := (Finite : ObjectProperty (Type u)))
    ?_
  rintro _ ⟨F, hF⟩
  have : ∀ j, Finite (F.obj j) := hF
  have : Finite F.ColimitType := Finite.of_surjective _ Quot.mk_surjective
  have hc := (Types.isColimit_iff_coconeTypesIsColimit (colimit.cocone F)).mp ⟨colimit.isColimit F⟩
  exact Finite.of_surjective _ hc.bijective.surjective

/-- The category `FintypeCat.{u}` of finite types has all pullbacks. -/
theorem hasPullbacks : HasPullbacks FintypeCat.{u} := by
  have := isClosedUnderLimitsOfShape_finite.{u} WalkingCospan
  infer_instance

/-- The category `FintypeCat.{u}` of finite types has all pushouts. -/
theorem hasPushouts : HasPushouts FintypeCat.{u} := by
  have := isClosedUnderColimitsOfShape_finite.{u} WalkingSpan
  infer_instance

/-- The category `FintypeCat.{u}` of finite types is an adhesive category. -/
theorem adhesive : Adhesive FintypeCat.{u} := by
  have := isClosedUnderLimitsOfShape_finite.{u} WalkingCospan
  have := isClosedUnderColimitsOfShape_finite.{u} WalkingSpan
  exact adhesive_of_preserves_and_reflects_isomorphism (FintypeCat.incl : FintypeCat.{u} ⥤ Type u)

/-- The category `FintypeCat.{u}` of finite types carries an `AdhesiveHLR` structure with respect
to all monomorphisms. -/
instance instAdhesiveHLR :
    MorphismProperty.AdhesiveHLR (MorphismProperty.monomorphisms FintypeCat.{u}) :=
  @MorphismProperty.instAdhesiveHLRMonomorphisms _ _ FintypeCat.adhesive

/-- On `FintypeCat.{u}`, the HLR class of monomorphisms strictly contains the class of
isomorphisms (witnessed by the inclusion `PEmpty ⟶ PUnit`). -/
theorem monomorphisms_ne_isomorphisms :
    MorphismProperty.monomorphisms FintypeCat.{u} ≠
      MorphismProperty.isomorphisms FintypeCat.{u} := by
  intro h_eq
  let f : FintypeCat.of PEmpty.{u + 1} ⟶ FintypeCat.of PUnit.{u + 1} :=
    FintypeCat.homMk PEmpty.elim
  have hf_mono : MorphismProperty.monomorphisms FintypeCat.{u} f := by
    rw [MorphismProperty.monomorphisms.iff]
    exact ⟨fun g₁ _ _ => by ext x; exact (g₁ x).elim⟩
  rw [h_eq, MorphismProperty.isomorphisms.iff] at hf_mono
  exact PEmpty.elim (inv f PUnit.unit)

end FintypeCat
