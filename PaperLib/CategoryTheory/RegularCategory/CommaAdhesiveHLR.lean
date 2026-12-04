module

public import PaperLib.CategoryTheory.MorphismProperty.AdhesiveHLR
public import Mathlib.CategoryTheory.Comma.Basic

import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Weak Adhesive High-Level Replacement Structure on Comma Categories

This module formalizes componentwise morphism properties, relative pushout and pullback
characterizations, and the comma category weak adhesive high-level replacement (HLR) theorem of
Ehrig, Ehrig, Prange, and Taentzer under standard Lean axioms:

1. **Relative pushout and pullback preservation (`Functor.PreservesPushoutsAlong`,
   `Functor.PreservesPullbacksAlong`)**: predicates expressing that `L : A ⥤ T` sends pushout
   squares along `MA`-morphisms to pushouts in `T` and `R : B ⥤ T` sends pullback squares along
   `MB`-morphisms to pullbacks in `T`, satisfied automatically by functors preserving all pushouts
   or all pullbacks (in particular `𝟭 T`), and closed under span/cospan transposition and
   antitonicity in the morphism property.
2. **Componentwise morphism properties on `Comma L R` (`Comma.morphismProperty`)**: the morphism
   property `fun _ _ f ↦ MA f.left ∧ MB f.right` on `Comma L R`, its identification with
   `MA.inverseImage (Comma.fst L R) ⊓ MB.inverseImage (Comma.snd L R)`, multiplicative and
   isomorphism-stability instances, inclusion into `monomorphisms (Comma L R)` when
   `MA ≤ monomorphisms A` and `MB ≤ monomorphisms B`, and containment of
   `isomorphisms (Comma L R)`.
3. **Componentwise pushouts and pullbacks along `(MA, MB)`**: construction of pushouts in
   `Comma L R` along morphisms whose left component satisfies `MA` when `L` preserves pushouts
   along `MA`, construction of pullbacks in `Comma L R` along morphisms whose right component
   satisfies `MB` when `R` preserves pullbacks along `MB`, and iff characterizations identifying
   such pushout and pullback squares in `Comma L R` with pairs of pushout or pullback squares in
   `A` and `B`.
4. **Transfer of HLR and weak adhesive HLR structures (`Comma.isHLRClass`,
   `Comma.verticalWeakAdhesiveHLR`, `Comma.horizontalWeakAdhesiveHLR`, `Comma.weakAdhesiveHLR`,
   `Comma.adhesiveHLR`)**: transfer of `IsHLRClass`, `VerticalWeakAdhesiveHLR` (`MAdhesive`),
   `HorizontalWeakAdhesiveHLR`, and `WeakAdhesiveHLR` from `(A, MA)` and `(B, MB)` to
   `(Comma L R, Comma.morphismProperty L R MA MB)` assuming only that `L` preserves pushouts along
   `MA` and `R` preserves pullbacks along `MB` (plus `AdhesiveHLR` when `R` preserves all
   pullbacks), together with non-degenerate instantiations on `Comma (𝟭 (Type u)) (𝟭 (Type u))`
   and `Comma (𝟭 FintypeCat.{u}) (𝟭 FintypeCat.{u})`.

## Main definitions

* `PaperLib.CategoryTheory.Functor.PreservesPushoutsAlong`,
  `PaperLib.CategoryTheory.Functor.PreservesPullbacksAlong`: relative preservation of pushout
  squares along `MA` and pullback squares along `MB`, with `_def`, `_iff`, `.of_right`, `.anti`,
  `.of_preservesColimitsOfShape`, `.of_preservesLimitsOfShape`, and identity-functor lemmas.
* `PaperLib.CategoryTheory.Comma.morphismProperty`,
  `PaperLib.CategoryTheory.Comma.morphismProperty_def`,
  `PaperLib.CategoryTheory.Comma.morphismProperty_iff`,
  `PaperLib.CategoryTheory.Comma.morphismProperty_eq_inf_inverseImage`: componentwise morphism
  property on `Comma L R` and its inverse-image characterization.

## Main results

* `PaperLib.CategoryTheory.Comma.mono_of_mono_left_of_mono_right`,
  `PaperLib.CategoryTheory.Comma.morphismProperty_le_monomorphisms`,
  `PaperLib.CategoryTheory.Comma.isomorphisms_le_morphismProperty`,
  `PaperLib.CategoryTheory.Comma.isomorphisms_eq_morphismProperty`: monomorphism and isomorphism
  bounds for `Comma.morphismProperty`.
* `PaperLib.CategoryTheory.Comma.hasPushout_of_morphismProperty_left`,
  `PaperLib.CategoryTheory.Comma.hasPushout_of_morphismProperty_right`,
  `PaperLib.CategoryTheory.Comma.isPushout_iff_of_morphismProperty_left`,
  `PaperLib.CategoryTheory.Comma.isPushout_iff_of_morphismProperty_right`: existence and
  componentwise characterization of pushout squares along
  `PaperLib.CategoryTheory.Comma.morphismProperty L R MA MB`.
* `PaperLib.CategoryTheory.Comma.hasPullback_of_morphismProperty_left`,
  `PaperLib.CategoryTheory.Comma.hasPullback_of_morphismProperty_right`,
  `PaperLib.CategoryTheory.Comma.isPullback_iff_of_morphismProperty_left`,
  `PaperLib.CategoryTheory.Comma.isPullback_iff_of_morphismProperty_right`: existence and
  componentwise characterization of pullback squares along
  `PaperLib.CategoryTheory.Comma.morphismProperty L R MA MB`.
* `PaperLib.CategoryTheory.Comma.isHLRClass`,
  `PaperLib.CategoryTheory.Comma.verticalWeakAdhesiveHLR`,
  `PaperLib.CategoryTheory.Comma.horizontalWeakAdhesiveHLR`,
  `PaperLib.CategoryTheory.Comma.weakAdhesiveHLR`, `PaperLib.CategoryTheory.Comma.adhesiveHLR`:
  transfer of HLR and weak/full adhesive HLR structures to `Comma L R`.
* `PaperLib.CategoryTheory.Comma.weakAdhesiveHLR_id_type`,
  `PaperLib.CategoryTheory.Comma.adhesiveHLR_id_type`,
  `PaperLib.CategoryTheory.Comma.weakAdhesiveHLR_id_fintypeCat`,
  `PaperLib.CategoryTheory.Comma.morphismProperty_monomorphisms_ne_isomorphisms_id_type`: concrete
  non-degenerate weak adhesive HLR comma categories.

## References

- Hartmut Ehrig, Karsten Ehrig, Ulrike Prange, and Gabriele Taentzer, *Fundamentals of Algebraic
  Graph Transformation*, Springer, 2006, ISBN `3-540-31187-4` (zbMATH `1095.68047`).
- Ulrike Prange, Hartmut Ehrig, and Leen Lambers, "Construction and Properties of Adhesive and
  Weak Adhesive High-Level Replacement Categories", *Applied Categorical Structures*, 2007,
  DOI `10.1007/s10485-007-9106-3`.
- Stephen Lack and Paweł Sobociński, "Adhesive and quasiadhesive categories",
  *RAIRO - Theoretical Informatics and Applications* 39(3), 511–545, 2005,
  DOI `10.1051/ita:2005028` (zbMATH `1078.18010`).
-/

public section

universe v₁ v₂ v₃ u u₁ u₂ u₃

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Limits MorphismProperty

namespace Functor

section RelativePreservation

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T]

/-- A functor `L : A ⥤ T` *preserves pushouts along `MA`* if it maps every pushout square
`(f, g, h, i)` in `A` with top-left leg `f` satisfying `MA` to a pushout square in `T`. -/
def PreservesPushoutsAlong (L : A ⥤ T) (MA : MorphismProperty A) : Prop :=
  ∀ ⦃W X Y Z : A⦄ {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z},
    MA f → IsPushout f g h i → IsPushout (L.map f) (L.map g) (L.map h) (L.map i)

/-- Definitional unfolding of `PaperLib.CategoryTheory.Functor.PreservesPushoutsAlong`. -/
theorem preservesPushoutsAlong_def (L : A ⥤ T) (MA : MorphismProperty A) :
    PreservesPushoutsAlong L MA =
      ∀ ⦃W X Y Z : A⦄ {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z},
        MA f → IsPushout f g h i → IsPushout (L.map f) (L.map g) (L.map h) (L.map i) := by
  rfl

@[grind =]
theorem preservesPushoutsAlong_iff (L : A ⥤ T) (MA : MorphismProperty A) :
    PreservesPushoutsAlong L MA ↔
      ∀ ⦃W X Y Z : A⦄ {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z},
        MA f → IsPushout f g h i → IsPushout (L.map f) (L.map g) (L.map h) (L.map i) := by
  rfl

/-- If `L` preserves pushouts along `MA`, then `L` also preserves pushout squares whose side-left
span leg `g` satisfies `MA`. -/
theorem PreservesPushoutsAlong.of_right {L : A ⥤ T} {MA : MorphismProperty A}
    (hL : PreservesPushoutsAlong L MA)
    {W X Y Z : A} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hg : MA g) (H : IsPushout f g h i) :
    IsPushout (L.map f) (L.map g) (L.map h) (L.map i) :=
  (hL hg H.flip).flip

/-- Antitonicity of `PaperLib.CategoryTheory.Functor.PreservesPushoutsAlong` in the morphism
property. -/
theorem PreservesPushoutsAlong.anti {L : A ⥤ T} {MA MA' : MorphismProperty A}
    (hle : MA' ≤ MA) (hL : PreservesPushoutsAlong L MA) :
    PreservesPushoutsAlong L MA' :=
  fun _ _ _ _ _ _ _ _ hf H ↦ hL (hle _ hf) H

/-- Every functor preserving pushouts (colimits of shape `WalkingSpan`) preserves pushouts along
any morphism property `MA`. -/
theorem PreservesPushoutsAlong.of_preservesColimitsOfShape (L : A ⥤ T) (MA : MorphismProperty A)
    [PreservesColimitsOfShape WalkingSpan L] : PreservesPushoutsAlong L MA :=
  fun _ _ _ _ _ _ _ _ _ H ↦ L.map_isPushout H

/-- The identity functor `𝟭 A` preserves pushouts along every morphism property `MA`. -/
theorem preservesPushoutsAlong_id (MA : MorphismProperty A) :
    PreservesPushoutsAlong (𝟭 A) MA :=
  fun _ _ _ _ _ _ _ _ _ H ↦ H

/-- A functor `R : B ⥤ T` *preserves pullbacks along `MB`* if it maps every pullback square
`(fst, snd, f, g)` in `B` with cospan leg `f` satisfying `MB` to a pullback square in `T`. -/
def PreservesPullbacksAlong (R : B ⥤ T) (MB : MorphismProperty B) : Prop :=
  ∀ ⦃P X Y Z : B⦄ {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z},
    MB f → IsPullback fst snd f g → IsPullback (R.map fst) (R.map snd) (R.map f) (R.map g)

/-- Definitional unfolding of `PaperLib.CategoryTheory.Functor.PreservesPullbacksAlong`. -/
theorem preservesPullbacksAlong_def (R : B ⥤ T) (MB : MorphismProperty B) :
    PreservesPullbacksAlong R MB =
      ∀ ⦃P X Y Z : B⦄ {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z},
        MB f → IsPullback fst snd f g → IsPullback (R.map fst) (R.map snd) (R.map f) (R.map g) := by
  rfl

@[grind =]
theorem preservesPullbacksAlong_iff (R : B ⥤ T) (MB : MorphismProperty B) :
    PreservesPullbacksAlong R MB ↔
      ∀ ⦃P X Y Z : B⦄ {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z},
        MB f → IsPullback fst snd f g → IsPullback (R.map fst) (R.map snd) (R.map f) (R.map g) := by
  rfl

/-- If `R` preserves pullbacks along `MB`, then `R` also preserves pullback squares whose bottom
cospan leg `g` satisfies `MB`. -/
theorem PreservesPullbacksAlong.of_right {R : B ⥤ T} {MB : MorphismProperty B}
    (hR : PreservesPullbacksAlong R MB)
    {P X Y Z : B} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hg : MB g) (H : IsPullback fst snd f g) :
    IsPullback (R.map fst) (R.map snd) (R.map f) (R.map g) :=
  (hR hg H.flip).flip

/-- Antitonicity of `PaperLib.CategoryTheory.Functor.PreservesPullbacksAlong` in the morphism
property. -/
theorem PreservesPullbacksAlong.anti {R : B ⥤ T} {MB MB' : MorphismProperty B}
    (hle : MB' ≤ MB) (hR : PreservesPullbacksAlong R MB) :
    PreservesPullbacksAlong R MB' :=
  fun _ _ _ _ _ _ _ _ hf H ↦ hR (hle _ hf) H

/-- Every functor preserving pullbacks (limits of shape `WalkingCospan`) preserves pullbacks along
any morphism property `MB`. -/
theorem PreservesPullbacksAlong.of_preservesLimitsOfShape (R : B ⥤ T) (MB : MorphismProperty B)
    [PreservesLimitsOfShape WalkingCospan R] : PreservesPullbacksAlong R MB :=
  fun _ _ _ _ _ _ _ _ _ H ↦ R.map_isPullback H

/-- The identity functor `𝟭 B` preserves pullbacks along every morphism property `MB`. -/
theorem preservesPullbacksAlong_id (MB : MorphismProperty B) :
    PreservesPullbacksAlong (𝟭 B) MB :=
  fun _ _ _ _ _ _ _ _ _ H ↦ H

end RelativePreservation

end Functor

namespace Comma

section ComponentwiseMorphismProperty

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T] (L : A ⥤ T) (R : B ⥤ T)

/-- A morphism in `Comma L R` whose left and right components are monomorphisms is itself a
monomorphism. -/
theorem mono_of_mono_left_of_mono_right {L : A ⥤ T} {R : B ⥤ T} {X Y : Comma L R} (f : X ⟶ Y)
    [Mono f.left] [Mono f.right] : Mono f where
  right_cancellation g₁ g₂ h :=
    _root_.CategoryTheory.Comma.hom_ext g₁ g₂
      ((cancel_mono f.left).mp congr(($h).left))
      ((cancel_mono f.right).mp congr(($h).right))

/-- A morphism in `Comma L R` is an isomorphism if and only if both its left and right components
are isomorphisms. -/
private theorem isIso_iff_isIso_left_and_isIso_right {L : A ⥤ T} {R : B ⥤ T} {X Y : Comma L R}
    (f : X ⟶ Y) : IsIso f ↔ IsIso f.left ∧ IsIso f.right :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ (_root_.CategoryTheory.Comma.isoMk (asIso f.left) (asIso f.right) f.w).isIso_hom⟩

/-- The componentwise morphism property on `Comma L R` induced by `MA : MorphismProperty A` and
`MB : MorphismProperty B`, consisting of morphisms `f` with `MA f.left` and `MB f.right`. -/
def morphismProperty (MA : MorphismProperty A) (MB : MorphismProperty B) :
    MorphismProperty (Comma L R) :=
  fun _ _ f ↦ MA f.left ∧ MB f.right

/-- Definitional unfolding of `Comma.morphismProperty`. -/
theorem morphismProperty_def (MA : MorphismProperty A) (MB : MorphismProperty B) :
    morphismProperty L R MA MB = fun _ _ f ↦ MA f.left ∧ MB f.right := by
  rfl

@[grind =]
theorem morphismProperty_iff {L : A ⥤ T} {R : B ⥤ T} {MA : MorphismProperty A}
    {MB : MorphismProperty B} {X Y : Comma L R} (f : X ⟶ Y) :
    morphismProperty L R MA MB f ↔ MA f.left ∧ MB f.right := by
  rfl

/-- `Comma.morphismProperty L R MA MB` is the intersection of the inverse images of `MA` and `MB`
along the projection functors `Comma.fst L R` and `Comma.snd L R`. -/
theorem morphismProperty_eq_inf_inverseImage (MA : MorphismProperty A) (MB : MorphismProperty B) :
    morphismProperty L R MA MB =
      MA.inverseImage (_root_.CategoryTheory.Comma.fst L R) ⊓
        MB.inverseImage (_root_.CategoryTheory.Comma.snd L R) := by
  ext X Y f
  simp only [morphismProperty_iff, MorphismProperty.inf_iff, MorphismProperty.inverseImage_iff,
    _root_.CategoryTheory.Comma.fst_map, _root_.CategoryTheory.Comma.snd_map]

/-- `Comma.morphismProperty L R MA MB` contains identities when `MA` and `MB` do. -/
instance instContainsIdentitiesMorphismProperty {MA : MorphismProperty A} {MB : MorphismProperty B}
    [MA.ContainsIdentities] [MB.ContainsIdentities] :
    (morphismProperty L R MA MB).ContainsIdentities where
  id_mem X := ⟨MA.id_mem X.left, MB.id_mem X.right⟩

/-- `Comma.morphismProperty L R MA MB` is closed under composition when `MA` and `MB` are. -/
instance instIsStableUnderCompositionMorphismProperty {MA : MorphismProperty A}
    {MB : MorphismProperty B} [MA.IsStableUnderComposition] [MB.IsStableUnderComposition] :
    (morphismProperty L R MA MB).IsStableUnderComposition where
  comp_mem f g hf hg := ⟨MA.comp_mem f.left g.left hf.1 hg.1, MB.comp_mem f.right g.right hf.2 hg.2⟩

/-- `Comma.morphismProperty L R MA MB` is multiplicative when `MA` and `MB` are. -/
instance instIsMultiplicativeMorphismProperty {MA : MorphismProperty A} {MB : MorphismProperty B}
    [MA.IsMultiplicative] [MB.IsMultiplicative] :
    (morphismProperty L R MA MB).IsMultiplicative where

/-- `Comma.morphismProperty L R MA MB` respects isomorphisms when `MA` and `MB` do. -/
instance instRespectsIsoMorphismProperty {MA : MorphismProperty A} {MB : MorphismProperty B}
    [MA.RespectsIso] [MB.RespectsIso] :
    (morphismProperty L R MA MB).RespectsIso := by
  rw [morphismProperty_eq_inf_inverseImage]
  infer_instance

/-- If every morphism in `MA` is monic in `A` and every morphism in `MB` is monic in `B`, then
every morphism satisfying `Comma.morphismProperty L R MA MB` is monic in `Comma L R`. -/
theorem morphismProperty_le_monomorphisms {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hA : MA ≤ monomorphisms A) (hB : MB ≤ monomorphisms B) :
    morphismProperty L R MA MB ≤ monomorphisms (Comma L R) := by
  intro X Y f ⟨hfA, hfB⟩
  have : Mono f.left := (monomorphisms.iff (f := f.left)).mp (hA f.left hfA)
  have : Mono f.right := (monomorphisms.iff (f := f.right)).mp (hB f.right hfB)
  rw [monomorphisms.iff]
  exact mono_of_mono_left_of_mono_right f

/-- If `MA` contains all isomorphisms of `A` and `MB` contains all isomorphisms of `B`, then
`Comma.morphismProperty L R MA MB` contains all isomorphisms of `Comma L R`. -/
theorem isomorphisms_le_morphismProperty {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hA : isomorphisms A ≤ MA) (hB : isomorphisms B ≤ MB) :
    isomorphisms (Comma L R) ≤ morphismProperty L R MA MB := by
  intro X Y f hf
  rw [isomorphisms.iff] at hf
  exact ⟨hA f.left ((isomorphisms.iff (f := f.left)).mpr inferInstance),
    hB f.right ((isomorphisms.iff (f := f.right)).mpr inferInstance)⟩

/-- Isomorphisms in `Comma L R` coincide with `Comma.morphismProperty` applied to `isomorphisms A`
and `isomorphisms B`. -/
theorem isomorphisms_eq_morphismProperty :
    isomorphisms (Comma L R) = morphismProperty L R (isomorphisms A) (isomorphisms B) := by
  ext X Y f
  simp only [isomorphisms.iff, morphismProperty_iff, isIso_iff_isIso_left_and_isIso_right]

end ComponentwiseMorphismProperty

section PushoutsAndPullbacks

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T] {L : A ⥤ T} {R : B ⥤ T}

/-- A square `(f, g, h, i)` in `Comma L R` whose left and right projections are pushouts in `A` and
`B` is a pushout in `Comma L R` whenever `L` preserves pushouts along `MA` and `MA f.left` holds. -/
theorem isPushout_of_left_right_of_mem_left {MA : MorphismProperty A}
    (hL : Functor.PreservesPushoutsAlong L MA)
    {W X Y Z : Comma L R} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hf : MA f.left) (hpoL : IsPushout f.left g.left h.left i.left)
    (hpoR : IsPushout f.right g.right h.right i.right) :
    IsPushout f g h i := by
  have hw : f ≫ h = g ≫ i := _root_.CategoryTheory.Comma.hom_ext _ _ hpoL.w hpoR.w
  have hpoT : IsPushout (L.map f.left) (L.map g.left) (L.map h.left) (L.map i.left) :=
    hL hf hpoL
  refine IsPushout.of_isColimit (c := PushoutCocone.mk h i hw)
    (PushoutCocone.isColimitAux' _ fun s ↦ ?_)
  let uL : Z.left ⟶ s.pt.left :=
    hpoL.desc s.inl.left s.inr.left congr($(s.condition).left)
  let uR : Z.right ⟶ s.pt.right :=
    hpoR.desc s.inl.right s.inr.right congr($(s.condition).right)
  have huL_inl : h.left ≫ uL = s.inl.left := hpoL.inl_desc _ _ _
  have huL_inr : i.left ≫ uL = s.inr.left := hpoL.inr_desc _ _ _
  have huR_inl : h.right ≫ uR = s.inl.right := hpoR.inl_desc _ _ _
  have huR_inr : i.right ≫ uR = s.inr.right := hpoR.inr_desc _ _ _
  have hu_w : L.map uL ≫ s.pt.hom = Z.hom ≫ R.map uR := by
    apply hpoT.hom_ext
    · rw [← L.map_comp_assoc, huL_inl, s.inl.w, ← huR_inl, R.map_comp, ← Category.assoc, ← h.w,
        Category.assoc]
    · rw [← L.map_comp_assoc, huL_inr, s.inr.w, ← huR_inr, R.map_comp, ← Category.assoc, ← i.w,
        Category.assoc]
  refine ⟨⟨uL, uR, hu_w⟩, _root_.CategoryTheory.Comma.hom_ext _ _ huL_inl huR_inl,
    _root_.CategoryTheory.Comma.hom_ext _ _ huL_inr huR_inr, fun {m} hm_inl hm_inr ↦
      _root_.CategoryTheory.Comma.hom_ext _ _ ?_ ?_⟩
  · exact hpoL.hom_ext (by simpa [huL_inl] using congr(($hm_inl).left))
      (by simpa [huL_inr] using congr(($hm_inr).left))
  · exact hpoR.hom_ext (by simpa [huR_inl] using congr(($hm_inl).right))
      (by simpa [huR_inr] using congr(($hm_inr).right))

/-- Symmetric version of `Comma.isPushout_of_left_right_of_mem_left` when `MA g.left` holds. -/
theorem isPushout_of_left_right_of_mem_right {MA : MorphismProperty A}
    (hL : Functor.PreservesPushoutsAlong L MA)
    {W X Y Z : Comma L R} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hg : MA g.left) (hpoL : IsPushout f.left g.left h.left i.left)
    (hpoR : IsPushout f.right g.right h.right i.right) :
    IsPushout f g h i :=
  (isPushout_of_left_right_of_mem_left hL hg hpoL.flip hpoR.flip).flip

/-- Explicit pushout square construction in `Comma L R` from chosen pushouts in `A` and `B` when
`L` preserves pushouts along `MA` and `MA f.left` holds. -/
private theorem exists_isPushout_of_left_mem {MA : MorphismProperty A}
    (hL : Functor.PreservesPushoutsAlong L MA) {W X Y : Comma L R} (f : W ⟶ X) (g : W ⟶ Y)
    (hf : MA f.left) [HasPushout f.left g.left] [HasPushout f.right g.right] :
    ∃ (Z : Comma L R) (h : X ⟶ Z) (i : Y ⟶ Z),
      IsPushout f g h i ∧
        IsPushout f.left g.left h.left i.left ∧
        IsPushout f.right g.right h.right i.right := by
  have hpoL : IsPushout f.left g.left (pushout.inl f.left g.left) (pushout.inr f.left g.left) :=
    IsPushout.of_hasPushout f.left g.left
  have hpoR :
      IsPushout f.right g.right (pushout.inl f.right g.right) (pushout.inr f.right g.right) :=
    IsPushout.of_hasPushout f.right g.right
  have hpoT : IsPushout (L.map f.left) (L.map g.left)
      (L.map (pushout.inl f.left g.left)) (L.map (pushout.inr f.left g.left)) :=
    hL hf hpoL
  have hcompat :
      L.map f.left ≫ (X.hom ≫ R.map (pushout.inl f.right g.right)) =
        L.map g.left ≫ (Y.hom ≫ R.map (pushout.inr f.right g.right)) := by
    rw [f.w_assoc, ← R.map_comp, pushout.condition, R.map_comp, ← g.w_assoc]
  let Z : Comma L R :=
    { left := pushout f.left g.left
      right := pushout f.right g.right
      hom := hpoT.desc (X.hom ≫ R.map (pushout.inl f.right g.right))
        (Y.hom ≫ R.map (pushout.inr f.right g.right)) hcompat }
  let h : X ⟶ Z :=
    { left := pushout.inl f.left g.left
      right := pushout.inl f.right g.right
      w := hpoT.inl_desc _ _ _ }
  let i : Y ⟶ Z :=
    { left := pushout.inr f.left g.left
      right := pushout.inr f.right g.right
      w := hpoT.inr_desc _ _ _ }
  exact ⟨Z, h, i, isPushout_of_left_right_of_mem_left hL hf hpoL hpoR, hpoL, hpoR⟩

/-- Pushouts exist in `Comma L R` along any morphism `f` with `MA f.left` when `L` preserves
pushouts along `MA` and the componentwise pushouts exist in `A` and `B`. -/
theorem hasPushout_of_left_mem {MA : MorphismProperty A}
    (hL : Functor.PreservesPushoutsAlong L MA)
    {W X Y : Comma L R} (f : W ⟶ X) (g : W ⟶ Y) (hf : MA f.left)
    [HasPushout f.left g.left] [HasPushout f.right g.right] : HasPushout f g := by
  obtain ⟨_, _, _, hpo, _, _⟩ := exists_isPushout_of_left_mem hL f g hf
  exact hpo.hasPushout

/-- Pushouts exist in `Comma L R` along a left span leg satisfying
`Comma.morphismProperty L R MA MB` when `L` preserves pushouts along `MA` and componentwise
pushouts exist in `A` and `B`. -/
theorem hasPushout_of_morphismProperty_left {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hL : Functor.PreservesPushoutsAlong L MA) {W X Y : Comma L R} (f : W ⟶ X) (g : W ⟶ Y)
    (hf : morphismProperty L R MA MB f) [HasPushout f.left g.left] [HasPushout f.right g.right] :
    HasPushout f g :=
  hasPushout_of_left_mem hL f g hf.1

/-- Pushouts exist in `Comma L R` along a right span leg satisfying
`Comma.morphismProperty L R MA MB` when `L` preserves pushouts along `MA` and componentwise
pushouts exist in `A` and `B`. -/
theorem hasPushout_of_morphismProperty_right {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hL : Functor.PreservesPushoutsAlong L MA) {W X Y : Comma L R} (f : W ⟶ X) (g : W ⟶ Y)
    (hg : morphismProperty L R MA MB g) [HasPushout f.left g.left] [HasPushout f.right g.right] :
    HasPushout f g := by
  have : HasPushout g.left f.left := hasPushout_symmetry f.left g.left
  have : HasPushout g.right f.right := hasPushout_symmetry f.right g.right
  have := hasPushout_of_morphismProperty_left hL g f hg
  exact hasPushout_symmetry g f

/-- Componentwise characterization of pushout squares `(f, g, h, i)` in `Comma L R` when `MA f.left`
holds, `L` preserves pushouts along `MA`, and componentwise pushouts exist in `A` and `B`. -/
theorem isPushout_iff_of_left_mem {MA : MorphismProperty A}
    (hL : Functor.PreservesPushoutsAlong L MA)
    {W X Y Z : Comma L R} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hf : MA f.left) [HasPushout f.left g.left] [HasPushout f.right g.right] :
    IsPushout f g h i ↔
      IsPushout f.left g.left h.left i.left ∧ IsPushout f.right g.right h.right i.right := by
  refine ⟨fun H ↦ ?_, fun ⟨hpoL, hpoR⟩ ↦ isPushout_of_left_right_of_mem_left hL hf hpoL hpoR⟩
  obtain ⟨Z₀, h₀, i₀, H₀, hpoL₀, hpoR₀⟩ := exists_isPushout_of_left_mem hL f g hf
  let e : Z₀ ≅ Z := H₀.isColimit.coconePointUniqueUpToIso H.isColimit
  have he_inl : h₀ ≫ e.hom = h :=
    H₀.isColimit.comp_coconePointUniqueUpToIso_hom H.isColimit WalkingSpan.left
  have he_inr : i₀ ≫ e.hom = i :=
    H₀.isColimit.comp_coconePointUniqueUpToIso_hom H.isColimit WalkingSpan.right
  exact ⟨hpoL₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((_root_.CategoryTheory.Comma.fst L R).mapIso e)
      (by simp) (by simp) (by simpa using congr(($he_inl).left))
      (by simpa using congr(($he_inr).left)),
    hpoR₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((_root_.CategoryTheory.Comma.snd L R).mapIso e)
      (by simp) (by simp) (by simpa using congr(($he_inl).right))
      (by simpa using congr(($he_inr).right))⟩

/-- Componentwise characterization of pushout squares `(f, g, h, i)` in `Comma L R` along a top-left
morphism `f` satisfying `Comma.morphismProperty L R MA MB`. -/
theorem isPushout_iff_of_morphismProperty_left {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hL : Functor.PreservesPushoutsAlong L MA)
    {W X Y Z : Comma L R} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hf : morphismProperty L R MA MB f) [HasPushout f.left g.left] [HasPushout f.right g.right] :
    IsPushout f g h i ↔
      IsPushout f.left g.left h.left i.left ∧ IsPushout f.right g.right h.right i.right :=
  isPushout_iff_of_left_mem hL hf.1

/-- Componentwise characterization of pushout squares `(f, g, h, i)` in `Comma L R` along a
side-left morphism `g` satisfying `Comma.morphismProperty L R MA MB`. -/
theorem isPushout_iff_of_morphismProperty_right {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hL : Functor.PreservesPushoutsAlong L MA)
    {W X Y Z : Comma L R} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z} {i : Y ⟶ Z}
    (hg : morphismProperty L R MA MB g) [HasPushout f.left g.left] [HasPushout f.right g.right] :
    IsPushout f g h i ↔
      IsPushout f.left g.left h.left i.left ∧ IsPushout f.right g.right h.right i.right := by
  have : HasPushout g.left f.left := hasPushout_symmetry f.left g.left
  have : HasPushout g.right f.right := hasPushout_symmetry f.right g.right
  simpa only [IsPushout.flip_iff] using
    isPushout_iff_of_morphismProperty_left hL (f := g) (g := f) (h := i) (i := h) hg

/-- A square `(fst, snd, f, g)` in `Comma L R` whose left and right projections are pullbacks in `A`
and `B` is a pullback in `Comma L R` whenever `R` preserves pullbacks along `MB` and `MB f.right`
holds. -/
theorem isPullback_of_left_right_of_mem_left {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB)
    {P X Y Z : Comma L R} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : MB f.right) (hpbL : IsPullback fst.left snd.left f.left g.left)
    (hpbR : IsPullback fst.right snd.right f.right g.right) :
    IsPullback fst snd f g := by
  have hw : fst ≫ f = snd ≫ g := _root_.CategoryTheory.Comma.hom_ext _ _ hpbL.w hpbR.w
  have hpbT : IsPullback (R.map fst.right) (R.map snd.right) (R.map f.right) (R.map g.right) :=
    hR hf hpbR
  refine IsPullback.of_isLimit (c := PullbackCone.mk fst snd hw)
    (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  let uL : s.pt.left ⟶ P.left :=
    hpbL.lift s.fst.left s.snd.left congr($(s.condition).left)
  let uR : s.pt.right ⟶ P.right :=
    hpbR.lift s.fst.right s.snd.right congr($(s.condition).right)
  have huL_fst : uL ≫ fst.left = s.fst.left := hpbL.lift_fst _ _ _
  have huL_snd : uL ≫ snd.left = s.snd.left := hpbL.lift_snd _ _ _
  have huR_fst : uR ≫ fst.right = s.fst.right := hpbR.lift_fst _ _ _
  have huR_snd : uR ≫ snd.right = s.snd.right := hpbR.lift_snd _ _ _
  have hu_w : L.map uL ≫ P.hom = s.pt.hom ≫ R.map uR := by
    apply hpbT.hom_ext
    · rw [Category.assoc, ← fst.w, ← L.map_comp_assoc, huL_fst, s.fst.w, Category.assoc,
        ← R.map_comp, huR_fst]
    · rw [Category.assoc, ← snd.w, ← L.map_comp_assoc, huL_snd, s.snd.w, Category.assoc,
        ← R.map_comp, huR_snd]
  refine ⟨⟨uL, uR, hu_w⟩, _root_.CategoryTheory.Comma.hom_ext _ _ huL_fst huR_fst,
    _root_.CategoryTheory.Comma.hom_ext _ _ huL_snd huR_snd, fun {m} hm_fst hm_snd ↦
      _root_.CategoryTheory.Comma.hom_ext _ _ ?_ ?_⟩
  · exact hpbL.hom_ext (by simpa [huL_fst] using congr(($hm_fst).left))
      (by simpa [huL_snd] using congr(($hm_snd).left))
  · exact hpbR.hom_ext (by simpa [huR_fst] using congr(($hm_fst).right))
      (by simpa [huR_snd] using congr(($hm_snd).right))

/-- Symmetric version of `Comma.isPullback_of_left_right_of_mem_left` when `MB g.right` holds. -/
theorem isPullback_of_left_right_of_mem_right {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB)
    {P X Y Z : Comma L R} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hg : MB g.right) (hpbL : IsPullback fst.left snd.left f.left g.left)
    (hpbR : IsPullback fst.right snd.right f.right g.right) :
    IsPullback fst snd f g :=
  (isPullback_of_left_right_of_mem_left hR hg hpbL.flip hpbR.flip).flip

/-- Explicit pullback square construction in `Comma L R` from chosen pullbacks in `A` and `B` when
`R` preserves pullbacks along `MB` and `MB f.right` holds. -/
private theorem exists_isPullback_of_right_mem_left {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB) {X Y Z : Comma L R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : MB f.right) [HasPullback f.left g.left] [HasPullback f.right g.right] :
    ∃ (P : Comma L R) (fst : P ⟶ X) (snd : P ⟶ Y),
      IsPullback fst snd f g ∧
        IsPullback fst.left snd.left f.left g.left ∧
        IsPullback fst.right snd.right f.right g.right := by
  have hpbL : IsPullback (pullback.fst f.left g.left) (pullback.snd f.left g.left) f.left g.left :=
    IsPullback.of_hasPullback f.left g.left
  have hpbR :
      IsPullback (pullback.fst f.right g.right) (pullback.snd f.right g.right) f.right g.right :=
    IsPullback.of_hasPullback f.right g.right
  have hpbT : IsPullback (R.map (pullback.fst f.right g.right))
      (R.map (pullback.snd f.right g.right)) (R.map f.right) (R.map g.right) :=
    hR hf hpbR
  have hcompat :
      (L.map (pullback.fst f.left g.left) ≫ X.hom) ≫ R.map f.right =
        (L.map (pullback.snd f.left g.left) ≫ Y.hom) ≫ R.map g.right := by
    rw [Category.assoc, ← f.w, ← L.map_comp_assoc, pullback.condition, L.map_comp_assoc, g.w,
      Category.assoc]
  let P : Comma L R :=
    { left := pullback f.left g.left
      right := pullback f.right g.right
      hom := hpbT.lift (L.map (pullback.fst f.left g.left) ≫ X.hom)
        (L.map (pullback.snd f.left g.left) ≫ Y.hom) hcompat }
  let fst : P ⟶ X :=
    { left := pullback.fst f.left g.left
      right := pullback.fst f.right g.right
      w := (hpbT.lift_fst _ _ _).symm }
  let snd : P ⟶ Y :=
    { left := pullback.snd f.left g.left
      right := pullback.snd f.right g.right
      w := (hpbT.lift_snd _ _ _).symm }
  exact ⟨P, fst, snd, isPullback_of_left_right_of_mem_left hR hf hpbL hpbR, hpbL, hpbR⟩

/-- Pullbacks exist in `Comma L R` along any morphism `f` with `MB f.right` when `R` preserves
pullbacks along `MB` and the componentwise pullbacks exist in `A` and `B`. -/
theorem hasPullback_of_right_mem_left {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB) {X Y Z : Comma L R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : MB f.right) [HasPullback f.left g.left] [HasPullback f.right g.right] :
    HasPullback f g := by
  obtain ⟨_, _, _, hpb, _, _⟩ := exists_isPullback_of_right_mem_left hR f g hf
  exact hpb.hasPullback

/-- Pullbacks exist in `Comma L R` along a left cospan leg satisfying
`Comma.morphismProperty L R MA MB` when `R` preserves pullbacks along `MB` and componentwise
pullbacks exist in `A` and `B`. -/
theorem hasPullback_of_morphismProperty_left {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB) {X Y Z : Comma L R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : morphismProperty L R MA MB f) [HasPullback f.left g.left] [HasPullback f.right g.right] :
    HasPullback f g :=
  hasPullback_of_right_mem_left hR f g hf.2

/-- Pullbacks exist in `Comma L R` along a right cospan leg satisfying
`Comma.morphismProperty L R MA MB` when `R` preserves pullbacks along `MB` and componentwise
pullbacks exist in `A` and `B`. -/
theorem hasPullback_of_morphismProperty_right {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB) {X Y Z : Comma L R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hg : morphismProperty L R MA MB g) [HasPullback f.left g.left] [HasPullback f.right g.right] :
    HasPullback f g := by
  have : HasPullback g.left f.left := hasPullback_symmetry f.left g.left
  have : HasPullback g.right f.right := hasPullback_symmetry f.right g.right
  have := hasPullback_of_morphismProperty_left hR g f hg
  exact hasPullback_symmetry g f

/-- Componentwise characterization of pullback squares `(fst, snd, f, g)` in `Comma L R` when
`MB f.right` holds, `R` preserves pullbacks along `MB`, and componentwise pullbacks exist in `A`
and `B`. -/
theorem isPullback_iff_of_right_mem_left {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB)
    {P X Y Z : Comma L R} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : MB f.right) [HasPullback f.left g.left] [HasPullback f.right g.right] :
    IsPullback fst snd f g ↔
      IsPullback fst.left snd.left f.left g.left ∧
        IsPullback fst.right snd.right f.right g.right := by
  refine ⟨fun H ↦ ?_, fun ⟨hpbL, hpbR⟩ ↦ isPullback_of_left_right_of_mem_left hR hf hpbL hpbR⟩
  obtain ⟨P₀, fst₀, snd₀, H₀, hpbL₀, hpbR₀⟩ := exists_isPullback_of_right_mem_left hR f g hf
  let e : P₀ ≅ P := H₀.isLimit.conePointUniqueUpToIso H.isLimit
  have he_fst : e.hom ≫ fst = fst₀ :=
    H₀.isLimit.conePointUniqueUpToIso_hom_comp H.isLimit WalkingCospan.left
  have he_snd : e.hom ≫ snd = snd₀ :=
    H₀.isLimit.conePointUniqueUpToIso_hom_comp H.isLimit WalkingCospan.right
  exact ⟨hpbL₀.of_iso ((_root_.CategoryTheory.Comma.fst L R).mapIso e)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using congr(($he_fst).left).symm)
      (by simpa using congr(($he_snd).left).symm)
      (by simp) (by simp),
    hpbR₀.of_iso ((_root_.CategoryTheory.Comma.snd L R).mapIso e)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using congr(($he_fst).right).symm)
      (by simpa using congr(($he_snd).right).symm)
      (by simp) (by simp)⟩

/-- Componentwise characterization of pullback squares `(fst, snd, f, g)` in `Comma L R` along a
right-side cospan morphism `f` satisfying `Comma.morphismProperty L R MA MB`. -/
theorem isPullback_iff_of_morphismProperty_left {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB)
    {P X Y Z : Comma L R} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : morphismProperty L R MA MB f) [HasPullback f.left g.left] [HasPullback f.right g.right] :
    IsPullback fst snd f g ↔
      IsPullback fst.left snd.left f.left g.left ∧
        IsPullback fst.right snd.right f.right g.right :=
  isPullback_iff_of_right_mem_left hR hf.2

/-- Componentwise characterization of pullback squares `(fst, snd, f, g)` in `Comma L R` along a
bottom cospan morphism `g` satisfying `Comma.morphismProperty L R MA MB`. -/
theorem isPullback_iff_of_morphismProperty_right {MA : MorphismProperty A} {MB : MorphismProperty B}
    (hR : Functor.PreservesPullbacksAlong R MB)
    {P X Y Z : Comma L R} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hg : morphismProperty L R MA MB g) [HasPullback f.left g.left] [HasPullback f.right g.right] :
    IsPullback fst snd f g ↔
      IsPullback fst.left snd.left f.left g.left ∧
        IsPullback fst.right snd.right f.right g.right := by
  have : HasPullback g.left f.left := hasPullback_symmetry f.left g.left
  have : HasPullback g.right f.right := hasPullback_symmetry f.right g.right
  simpa only [IsPullback.flip_iff] using
    isPullback_iff_of_morphismProperty_left hR (fst := snd) (snd := fst) (f := g) (g := f) hg

end PushoutsAndPullbacks

section TransferHLR

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T] (L : A ⥤ T) (R : B ⥤ T)

/-- Base-change stability of `Comma.morphismProperty L R MA MB` when `MA` and `MB` are stable under
base change, `A` has pullbacks along `MA`, `B` has pullbacks along `MB`, and `R` preserves
pullbacks along `MB`. -/
theorem isStableUnderBaseChange_morphismProperty {MA : MorphismProperty A}
    {MB : MorphismProperty B} [MA.IsStableUnderBaseChange] [MB.IsStableUnderBaseChange]
    (hR : Functor.PreservesPullbacksAlong R MB)
    (hpbA : ∀ {X Y S : A} (f : X ⟶ S) (g : Y ⟶ S), MA f → HasPullback f g)
    (hpbB : ∀ {X Y S : B} (f : X ⟶ S) (g : Y ⟶ S), MB f → HasPullback f g) :
    (morphismProperty L R MA MB).IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} sq hg := by
    have : HasPullback g.left f.left := hpbA g.left f.left hg.1
    have : HasPullback g.right f.right := hpbB g.right f.right hg.2
    obtain ⟨hpbL, hpbR⟩ := (isPullback_iff_of_morphismProperty_left hR hg).mp sq
    exact ⟨MA.of_isPullback hpbL hg.1, MB.of_isPullback hpbR hg.2⟩

/-- Cobase-change stability of `Comma.morphismProperty L R MA MB` when `MA` and `MB` are stable
under cobase change, `A` has pushouts along `MA`, `B` has pushouts along `MB`, and `L` preserves
pushouts along `MA`. -/
theorem isStableUnderCobaseChange_morphismProperty {MA : MorphismProperty A}
    {MB : MorphismProperty B} [MA.IsStableUnderCobaseChange] [MB.IsStableUnderCobaseChange]
    (hL : Functor.PreservesPushoutsAlong L MA)
    (hpoA : ∀ {X Y S : A} (f : S ⟶ X) (g : S ⟶ Y), MA f → HasPushout f g)
    (hpoB : ∀ {X Y S : B} (f : S ⟶ X) (g : S ⟶ Y), MB f → HasPushout f g) :
    (morphismProperty L R MA MB).IsStableUnderCobaseChange where
  of_isPushout {X X' Y Y' f g f' g'} sq hf := by
    have : HasPushout f.left g.left := hpoA f.left g.left hf.1
    have : HasPushout g.left f.left := hasPushout_symmetry f.left g.left
    have : HasPushout f.right g.right := hpoB f.right g.right hf.2
    have : HasPushout g.right f.right := hasPushout_symmetry f.right g.right
    obtain ⟨hpoL, hpoR⟩ := (isPushout_iff_of_morphismProperty_right hL hf).mp sq
    exact ⟨MA.of_isPushout hpoL hf.1, MB.of_isPushout hpoR hf.2⟩

/-- If `MA` and `MB` are HLR morphism classes with pullbacks and pushouts along `MA` in `A` and
along `MB` in `B`, `L` preserves pushouts along `MA`, and `R` preserves pullbacks along `MB`, then
`Comma.morphismProperty L R MA MB` is an HLR morphism class on `Comma L R`. -/
theorem isHLRClass {MA : MorphismProperty A} {MB : MorphismProperty B}
    [MA.IsHLRClass] [MB.IsHLRClass]
    (hL : Functor.PreservesPushoutsAlong L MA) (hR : Functor.PreservesPullbacksAlong R MB)
    (hpbA : ∀ {X Y S : A} (f : X ⟶ S) (g : Y ⟶ S), MA f → HasPullback f g)
    (hpoA : ∀ {X Y S : A} (f : S ⟶ X) (g : S ⟶ Y), MA f → HasPushout f g)
    (hpbB : ∀ {X Y S : B} (f : X ⟶ S) (g : Y ⟶ S), MB f → HasPullback f g)
    (hpoB : ∀ {X Y S : B} (f : S ⟶ X) (g : S ⟶ Y), MB f → HasPushout f g) :
    (morphismProperty L R MA MB).IsHLRClass where
  toIsStableUnderBaseChange := isStableUnderBaseChange_morphismProperty L R hR hpbA hpbB
  toIsStableUnderCobaseChange := isStableUnderCobaseChange_morphismProperty L R hL hpoA hpoB
  le_monomorphisms :=
    morphismProperty_le_monomorphisms L R IsHLRClass.le_monomorphisms IsHLRClass.le_monomorphisms
  isomorphisms_le :=
    isomorphisms_le_morphismProperty L R IsHLRClass.isomorphisms_le IsHLRClass.isomorphisms_le

/-- **Comma Category Vertical Weak Adhesive HLR (`MAdhesive`) Theorem**: if `(A, MA)` and
`(B, MB)` are vertically weak adhesive HLR (`MAdhesive`) categories, `L : A ⥤ T` preserves pushouts
along `MA`, and `R : B ⥤ T` preserves pullbacks along `MB`, then
`(Comma L R, Comma.morphismProperty L R MA MB)` is a vertically weak adhesive HLR category. -/
theorem verticalWeakAdhesiveHLR {MA : MorphismProperty A} {MB : MorphismProperty B}
    [MA.VerticalWeakAdhesiveHLR] [MB.VerticalWeakAdhesiveHLR]
    (hL : Functor.PreservesPushoutsAlong L MA) (hR : Functor.PreservesPullbacksAlong R MB) :
    (morphismProperty L R MA MB).VerticalWeakAdhesiveHLR where
  toIsHLRClass := isHLRClass L R hL hR
    VerticalWeakAdhesiveHLR.hasPullback_of_mem_left
    VerticalWeakAdhesiveHLR.hasPushout_of_mem_left
    VerticalWeakAdhesiveHLR.hasPullback_of_mem_left
    VerticalWeakAdhesiveHLR.hasPushout_of_mem_left
  hasPullback_of_mem_left f g hf := by
    have : HasPullback f.left g.left :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left f.left g.left hf.1
    have : HasPullback f.right g.right :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left f.right g.right hf.2
    exact hasPullback_of_morphismProperty_left hR f g hf
  hasPushout_of_mem_left f g hf := by
    have : HasPushout f.left g.left :=
      VerticalWeakAdhesiveHLR.hasPushout_of_mem_left f.left g.left hf.1
    have : HasPushout f.right g.right :=
      VerticalWeakAdhesiveHLR.hasPushout_of_mem_left f.right g.right hf.2
    exact hasPushout_of_morphismProperty_left hL f g hf
  vertical_van_kampen {W X Y Z f g h i} hf H := by
    have : HasPushout f.left g.left :=
      VerticalWeakAdhesiveHLR.hasPushout_of_mem_left f.left g.left hf.1
    have : HasPushout f.right g.right :=
      VerticalWeakAdhesiveHLR.hasPushout_of_mem_left f.right g.right hf.2
    obtain ⟨hpoL, hpoR⟩ := (isPushout_iff_of_morphismProperty_left hL hf).mp H
    have hvkL := VerticalWeakAdhesiveHLR.vertical_van_kampen hf.1 hpoL
    have hvkR := VerticalWeakAdhesiveHLR.vertical_van_kampen hf.2 hpoR
    rw [IsPushout.isVerticalVanKampen_iff] at hvkL hvkR ⊢
    intro W' X' Y' Z' f' g' h' i' αW αX αY αZ hαW hαX hαY hαZ pb_f pb_g sq_h sq_i sq_top
    have : HasPullback αX.left f.left :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left αX.left f.left hαX.1
    have : HasPullback αX.right f.right :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left αX.right f.right hαX.2
    have : HasPullback αY.left g.left :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left αY.left g.left hαY.1
    have : HasPullback αY.right g.right :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left αY.right g.right hαY.2
    have : HasPullback αZ.left h.left :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left αZ.left h.left hαZ.1
    have : HasPullback αZ.right h.right :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left αZ.right h.right hαZ.2
    have : HasPullback αZ.left i.left :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left αZ.left i.left hαZ.1
    have : HasPullback αZ.right i.right :=
      VerticalWeakAdhesiveHLR.hasPullback_of_mem_left αZ.right i.right hαZ.2
    obtain ⟨pb_fL, pb_fR⟩ := (isPullback_iff_of_morphismProperty_left hR hαX).mp pb_f
    obtain ⟨pb_gL, pb_gR⟩ := (isPullback_iff_of_morphismProperty_left hR hαY).mp pb_g
    have hf' : morphismProperty L R MA MB f' :=
      ⟨MA.of_isPullback pb_fL.flip hf.1, MB.of_isPullback pb_fR.flip hf.2⟩
    have : HasPushout f'.left g'.left :=
      VerticalWeakAdhesiveHLR.hasPushout_of_mem_left f'.left g'.left hf'.1
    have : HasPushout f'.right g'.right :=
      VerticalWeakAdhesiveHLR.hasPushout_of_mem_left f'.right g'.right hf'.2
    rw [isPushout_iff_of_morphismProperty_left hL hf',
      isPullback_iff_of_morphismProperty_left hR hαZ,
      isPullback_iff_of_morphismProperty_left hR hαZ,
      hvkL f'.left g'.left h'.left i'.left αW.left αX.left αY.left αZ.left
        hαW.1 hαX.1 hαY.1 hαZ.1 pb_fL pb_gL
        ⟨congr($(sq_h.w).left)⟩ ⟨congr($(sq_i.w).left)⟩ ⟨congr($(sq_top.w).left)⟩,
      hvkR f'.right g'.right h'.right i'.right αW.right αX.right αY.right αZ.right
        hαW.2 hαX.2 hαY.2 hαZ.2 pb_fR pb_gR
        ⟨congr($(sq_h.w).right)⟩ ⟨congr($(sq_i.w).right)⟩ ⟨congr($(sq_top.w).right)⟩]
    tauto

/-- **Comma Category Horizontal Weak Adhesive HLR Theorem**: if `(A, MA)` and `(B, MB)` are
horizontally weak adhesive HLR categories, `L : A ⥤ T` preserves pushouts along `MA`, and
`R : B ⥤ T` preserves pullbacks along `MB`, then `(Comma L R, Comma.morphismProperty L R MA MB)` is
a horizontally weak adhesive HLR category. -/
theorem horizontalWeakAdhesiveHLR {MA : MorphismProperty A} {MB : MorphismProperty B}
    [MA.HorizontalWeakAdhesiveHLR] [MB.HorizontalWeakAdhesiveHLR]
    (hL : Functor.PreservesPushoutsAlong L MA) (hR : Functor.PreservesPullbacksAlong R MB) :
    (morphismProperty L R MA MB).HorizontalWeakAdhesiveHLR where
  toIsHLRClass := isHLRClass L R hL hR
    HorizontalWeakAdhesiveHLR.hasPullback_of_mem_left
    HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left
    HorizontalWeakAdhesiveHLR.hasPullback_of_mem_left
    HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left
  hasPullback_of_mem_left f g hf := by
    have : HasPullback f.left g.left :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_left f.left g.left hf.1
    have : HasPullback f.right g.right :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_left f.right g.right hf.2
    exact hasPullback_of_morphismProperty_left hR f g hf
  hasPushout_of_mem_left f g hf := by
    have : HasPushout f.left g.left :=
      HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left f.left g.left hf.1
    have : HasPushout f.right g.right :=
      HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left f.right g.right hf.2
    exact hasPushout_of_morphismProperty_left hL f g hf
  horizontal_van_kampen {W X Y Z f g h i} hf H := by
    have : HasPushout f.left g.left :=
      HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left f.left g.left hf.1
    have : HasPushout f.right g.right :=
      HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left f.right g.right hf.2
    obtain ⟨hpoL, hpoR⟩ := (isPushout_iff_of_morphismProperty_left hL hf).mp H
    have hvkL := HorizontalWeakAdhesiveHLR.horizontal_van_kampen hf.1 hpoL
    have hvkR := HorizontalWeakAdhesiveHLR.horizontal_van_kampen hf.2 hpoR
    rw [IsPushout.isHorizontalVanKampen_iff] at hvkL hvkR ⊢
    intro W' X' Y' Z' f' g' h' i' αW αX αY αZ _ hg hh hi hf' hg' hh' hi' pb_f pb_g sq_h sq_i sq_top
    have : HasPullback αX.left f.left :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right αX.left f.left hf.1
    have : HasPullback αX.right f.right :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right αX.right f.right hf.2
    have : HasPullback αY.left g.left :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right αY.left g.left hg.1
    have : HasPullback αY.right g.right :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right αY.right g.right hg.2
    have : HasPullback αZ.left h.left :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right αZ.left h.left hh.1
    have : HasPullback αZ.right h.right :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right αZ.right h.right hh.2
    have : HasPullback αZ.left i.left :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right αZ.left i.left hi.1
    have : HasPullback αZ.right i.right :=
      HorizontalWeakAdhesiveHLR.hasPullback_of_mem_right αZ.right i.right hi.2
    have : HasPushout f'.left g'.left :=
      HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left f'.left g'.left hf'.1
    have : HasPushout f'.right g'.right :=
      HorizontalWeakAdhesiveHLR.hasPushout_of_mem_left f'.right g'.right hf'.2
    obtain ⟨pb_fL, pb_fR⟩ := (isPullback_iff_of_morphismProperty_right hR hf).mp pb_f
    obtain ⟨pb_gL, pb_gR⟩ := (isPullback_iff_of_morphismProperty_right hR hg).mp pb_g
    rw [isPushout_iff_of_morphismProperty_left hL hf',
      isPullback_iff_of_morphismProperty_right hR hh,
      isPullback_iff_of_morphismProperty_right hR hi,
      hvkL f'.left g'.left h'.left i'.left αW.left αX.left αY.left αZ.left
        hf.1 hg.1 hh.1 hi.1 hf'.1 hg'.1 hh'.1 hi'.1 pb_fL pb_gL
        ⟨congr($(sq_h.w).left)⟩ ⟨congr($(sq_i.w).left)⟩ ⟨congr($(sq_top.w).left)⟩,
      hvkR f'.right g'.right h'.right i'.right αW.right αX.right αY.right αZ.right
        hf.2 hg.2 hh.2 hi.2 hf'.2 hg'.2 hh'.2 hi'.2 pb_fR pb_gR
        ⟨congr($(sq_h.w).right)⟩ ⟨congr($(sq_i.w).right)⟩ ⟨congr($(sq_top.w).right)⟩]
    tauto

/-- **Comma Category Weak Adhesive HLR Theorem** (Ehrig, Ehrig, Prange, and Taentzer): if
`(A, MA)` and `(B, MB)` are weak adhesive HLR categories, `L : A ⥤ T` preserves pushouts along
`MA`, and `R : B ⥤ T` preserves pullbacks along `MB`, then
`(Comma L R, Comma.morphismProperty L R MA MB)` is a weak adhesive HLR category. -/
theorem weakAdhesiveHLR {MA : MorphismProperty A} {MB : MorphismProperty B}
    [MA.WeakAdhesiveHLR] [MB.WeakAdhesiveHLR]
    (hL : Functor.PreservesPushoutsAlong L MA) (hR : Functor.PreservesPullbacksAlong R MB) :
    (morphismProperty L R MA MB).WeakAdhesiveHLR :=
  { horizontalWeakAdhesiveHLR L R hL hR, verticalWeakAdhesiveHLR L R hL hR with }

/-- **Comma Category Full Adhesive HLR Theorem**: when `(A, MA)` and `(B, MB)` are full adhesive HLR
categories with all pullbacks, `L : A ⥤ T` preserves pushouts along `MA`, and `R : B ⥤ T` preserves
all pullbacks, `(Comma L R, Comma.morphismProperty L R MA MB)` is an `AdhesiveHLR` category. -/
theorem adhesiveHLR {MA : MorphismProperty A} {MB : MorphismProperty B}
    [MA.AdhesiveHLR] [MB.AdhesiveHLR] [HasPullbacks A] [HasPullbacks B]
    (hL : Functor.PreservesPushoutsAlong L MA) [PreservesLimitsOfShape WalkingCospan R] :
    (morphismProperty L R MA MB).AdhesiveHLR where
  toIsHLRClass := isHLRClass L R hL
    (Functor.PreservesPullbacksAlong.of_preservesLimitsOfShape R MB)
    AdhesiveHLR.hasPullback_of_mem_left
    AdhesiveHLR.hasPushout_of_mem_left
    AdhesiveHLR.hasPullback_of_mem_left
    AdhesiveHLR.hasPushout_of_mem_left
  hasPullback_of_mem_left f g hf :=
    hasPullback_of_morphismProperty_left
      (Functor.PreservesPullbacksAlong.of_preservesLimitsOfShape R MB) f g hf
  hasPushout_of_mem_left f g hf := by
    have : HasPushout f.left g.left := AdhesiveHLR.hasPushout_of_mem_left f.left g.left hf.1
    have : HasPushout f.right g.right := AdhesiveHLR.hasPushout_of_mem_left f.right g.right hf.2
    exact hasPushout_of_morphismProperty_left hL f g hf
  van_kampen {W X Y Z f g h i} hf H := by
    have hR_top : Functor.PreservesPullbacksAlong R ⊤ :=
      Functor.PreservesPullbacksAlong.of_preservesLimitsOfShape R ⊤
    have : HasPushout f.left g.left := AdhesiveHLR.hasPushout_of_mem_left f.left g.left hf.1
    have : HasPushout f.right g.right := AdhesiveHLR.hasPushout_of_mem_left f.right g.right hf.2
    obtain ⟨hpoL, hpoR⟩ := (isPushout_iff_of_morphismProperty_left hL hf).mp H
    have hvkL := AdhesiveHLR.van_kampen hf.1 hpoL
    have hvkR := AdhesiveHLR.van_kampen hf.2 hpoR
    intro W' X' Y' Z' f' g' h' i' αW αX αY αZ pb_f pb_g sq_h sq_i sq_top
    obtain ⟨pb_fL, pb_fR⟩ := (isPullback_iff_of_right_mem_left hR_top trivial).mp pb_f
    obtain ⟨pb_gL, pb_gR⟩ := (isPullback_iff_of_right_mem_left hR_top trivial).mp pb_g
    have hf' : morphismProperty L R MA MB f' :=
      ⟨MA.of_isPullback pb_fL.flip hf.1, MB.of_isPullback pb_fR.flip hf.2⟩
    have : HasPushout f'.left g'.left := AdhesiveHLR.hasPushout_of_mem_left f'.left g'.left hf'.1
    have : HasPushout f'.right g'.right :=
      AdhesiveHLR.hasPushout_of_mem_left f'.right g'.right hf'.2
    rw [isPushout_iff_of_morphismProperty_left hL hf',
      isPullback_iff_of_right_mem_left hR_top trivial,
      isPullback_iff_of_right_mem_left hR_top trivial,
      hvkL f'.left g'.left h'.left i'.left αW.left αX.left αY.left αZ.left pb_fL pb_gL
        ⟨congr($(sq_h.w).left)⟩ ⟨congr($(sq_i.w).left)⟩ ⟨congr($(sq_top.w).left)⟩,
      hvkR f'.right g'.right h'.right i'.right αW.right αX.right αY.right αZ.right pb_fR pb_gR
        ⟨congr($(sq_h.w).right)⟩ ⟨congr($(sq_i.w).right)⟩ ⟨congr($(sq_top.w).right)⟩]
    tauto

end TransferHLR

section ConcreteWitnesses

/-- `Comma (𝟭 (Type u)) (𝟭 (Type u))` equipped with componentwise monomorphisms is a weak adhesive
HLR category. -/
theorem weakAdhesiveHLR_id_type :
    (morphismProperty (𝟭 (Type u)) (𝟭 (Type u))
      (monomorphisms (Type u)) (monomorphisms (Type u))).WeakAdhesiveHLR :=
  weakAdhesiveHLR (𝟭 (Type u)) (𝟭 (Type u))
    (Functor.preservesPushoutsAlong_id _) (Functor.preservesPullbacksAlong_id _)

/-- `Comma (𝟭 (Type u)) (𝟭 (Type u))` equipped with componentwise monomorphisms is a full adhesive
HLR category. -/
theorem adhesiveHLR_id_type :
    (morphismProperty (𝟭 (Type u)) (𝟭 (Type u))
      (monomorphisms (Type u)) (monomorphisms (Type u))).AdhesiveHLR :=
  adhesiveHLR (𝟭 (Type u)) (𝟭 (Type u)) (Functor.preservesPushoutsAlong_id _)

/-- `Comma (𝟭 FintypeCat.{u}) (𝟭 FintypeCat.{u})` equipped with componentwise monomorphisms is a
weak adhesive HLR category. -/
theorem weakAdhesiveHLR_id_fintypeCat :
    (morphismProperty (𝟭 FintypeCat.{u}) (𝟭 FintypeCat.{u})
      (monomorphisms FintypeCat.{u}) (monomorphisms FintypeCat.{u})).WeakAdhesiveHLR :=
  weakAdhesiveHLR (𝟭 FintypeCat.{u}) (𝟭 FintypeCat.{u})
    (Functor.preservesPushoutsAlong_id _) (Functor.preservesPullbacksAlong_id _)

/-- Non-degeneracy of the HLR class on `Comma (𝟭 (Type u)) (𝟭 (Type u))`: componentwise
monomorphisms strictly contain isomorphisms. -/
theorem morphismProperty_monomorphisms_ne_isomorphisms_id_type :
    morphismProperty (𝟭 (Type u)) (𝟭 (Type u))
      (monomorphisms (Type u)) (monomorphisms (Type u)) ≠
      isomorphisms (Comma (𝟭 (Type u)) (𝟭 (Type u))) := by
  intro h
  let X : Comma (𝟭 (Type u)) (𝟭 (Type u)) := ⟨PEmpty.{u + 1}, PEmpty.{u + 1}, 𝟙 _⟩
  let Y : Comma (𝟭 (Type u)) (𝟭 (Type u)) := ⟨PUnit.{u + 1}, PUnit.{u + 1}, 𝟙 _⟩
  let f : X ⟶ Y :=
    { left := TypeCat.ofHom PEmpty.elim
      right := TypeCat.ofHom PEmpty.elim }
  have hf_monoL : Mono f.left := (mono_iff_injective f.left).mpr fun x ↦ x.elim
  have hf_monoR : Mono f.right := (mono_iff_injective f.right).mpr fun x ↦ x.elim
  have hf_mem : morphismProperty (𝟭 (Type u)) (𝟭 (Type u))
      (monomorphisms (Type u)) (monomorphisms (Type u)) f :=
    ⟨(monomorphisms.iff (f := f.left)).mpr hf_monoL,
      (monomorphisms.iff (f := f.right)).mpr hf_monoR⟩
  rw [h, isomorphisms.iff] at hf_mem
  exact PEmpty.elim ((inv f).left PUnit.unit)

end ConcreteWitnesses

end Comma

end PaperLib.CategoryTheory
