module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.MorphismProperty.Retract

import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Homotopical Categories, Two-out-of-Six, and Saturation

Dwyer–Hirschhorn–Kan–Smith (DHKS) theory of homotopical categories, the two-out-of-six property
(`CategoryTheory.MorphismProperty.HasTwoOutOfSix`), and saturation of morphism classes with
respect to arbitrary functors and categorical localizations
(`CategoryTheory.MorphismProperty.IsSaturated`,
`CategoryTheory.MorphismProperty.IsLocalizationSaturated`).

## Main declarations

* `HasTwoOutOfSix`, `hasTwoOutOfSix_iff`, `hasTwoOutOfSix_def`, `twoOutOfSix`,
  `twoOutOfSix_left`, `twoOutOfSix_mid`, `twoOutOfSix_right`, `twoOutOfSix_comp`:
  two-out-of-six typeclass and projections.
* `HasTwoOutOfSix.hasTwoOutOfThree`, `isomorphisms_le_of_hasTwoOutOfSix`,
  `HasTwoOutOfSix.respectsIso`, `HasTwoOutOfSix.of_retract_of_comp_mem`,
  `HasTwoOutOfSix.of_retract_isIso`, `isomorphisms_hasTwoOutOfSix`, `top_hasTwoOutOfSix`,
  `bot_hasTwoOutOfSix`, `HasTwoOutOfSix.inverseImage`, `HasTwoOutOfSix.inf`,
  `HasTwoOutOfSix.sInf`, `HasTwoOutOfSix.iInf`, `HasTwoOutOfSix.prod`, `HasTwoOutOfSix.pi`,
  `identities_hasTwoOutOfThree`, `identities_hasTwoOutOfSix_iff`: implications and closure.
* `IsHomotopical`, `isHomotopical_iff`, `isHomotopical_def`: DHKS homotopical classes and
  closure instances (`isomorphisms`, `top`, `op`, `unop`, `inverseImage`, `inf`, `sInf`, `iInf`,
  `prod`, `pi`).
* `IsSaturated`, `isSaturated_def`, `isSaturated_iff`,
  `isSaturated_iff_eq_inverseImage_isomorphisms`, `IsLocalizationSaturated`,
  `isLocalizationSaturated_def`, `isLocalizationSaturated_iff`,
  `isSaturated_iff_of_isLocalization`, `IsSaturated.isHomotopical`,
  `IsSaturated.isStableUnderRetracts`, `IsSaturated.of_retract`: saturation API, retract
  stability, and independence of the choice of localization functor.
* `isSaturated_of_isLocalization_of_jointly_reflects`,
  `isSaturated_of_isLocalization_of_isSaturated`, `isSaturated_iInf_inverseImage`,
  `isSaturated_inf_inverseImage`, `isLocalizationSaturated_iInf_inverseImage`,
  `isLocalizationSaturated_inf_inverseImage`: universal reflection criterion and joint-functor
  saturation transfer theorems.
* `not_hasTwoOutOfSix_identities_codiscreteBool`, `nontrivialEquivProperty`,
  `not_hasTwoOutOfSix_nontrivialEquivProperty`, `homotopicalNotRetractClosed`,
  `not_isStableUnderRetracts_homotopicalNotRetractClosed`,
  `not_isSaturated_homotopicalNotRetractClosed`, `boolCubeJointPullback`,
  `isLocalizationSaturated_boolCubeJointPullback`: witnesses separating every level of the
  hierarchy and exhibiting a strictly intermediate saturated joint pullback.
-/

@[expose] public section

universe w v v' v'' u u' u''

namespace CategoryTheory

namespace MorphismProperty

section TwoOutOfSix

variable {C : Type u} [Category.{v} C]

/-- A class of morphisms `W` satisfies the two-out-of-six property if, whenever `u ≫ v` and
`v ≫ w` belong to `W` for a composable triple `u, v, w`, then `u`, `v`, `w`, and `u ≫ v ≫ w`
all belong to `W`. -/
class HasTwoOutOfSix (W : MorphismProperty C) : Prop where
  /-- If `u ≫ v` and `v ≫ w` lie in `W`, then `u`, `v`, `w`, and `u ≫ v ≫ w` all lie in `W`. -/
  twoOutOfSix {X₁ X₂ X₃ X₄ : C} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (w : X₃ ⟶ X₄) :
    W (u ≫ v) → W (v ≫ w) → W u ∧ W v ∧ W w ∧ W (u ≫ v ≫ w)

theorem hasTwoOutOfSix_iff (W : MorphismProperty C) :
    W.HasTwoOutOfSix ↔
      ∀ {X₁ X₂ X₃ X₄ : C} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (w : X₃ ⟶ X₄),
        W (u ≫ v) → W (v ≫ w) → W u ∧ W v ∧ W w ∧ W (u ≫ v ≫ w) :=
  ⟨fun h ↦ h.twoOutOfSix, fun h ↦ ⟨h⟩⟩

theorem hasTwoOutOfSix_def (W : MorphismProperty C) :
    W.HasTwoOutOfSix =
      (∀ {X₁ X₂ X₃ X₄ : C} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (w : X₃ ⟶ X₄),
        W (u ≫ v) → W (v ≫ w) → W u ∧ W v ∧ W w ∧ W (u ≫ v ≫ w)) :=
  propext (hasTwoOutOfSix_iff W)

section Projections

variable (W : MorphismProperty C) [W.HasTwoOutOfSix] {X₁ X₂ X₃ X₄ : C}
  (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (w : X₃ ⟶ X₄) (huv : W (u ≫ v)) (hvw : W (v ≫ w))
include u v w huv hvw

/-- Apply the two-out-of-six property of `W` to a composable triple `(u, v, w)`. -/
lemma twoOutOfSix : W u ∧ W v ∧ W w ∧ W (u ≫ v ≫ w) := HasTwoOutOfSix.twoOutOfSix u v w huv hvw

/-- Left projection of `HasTwoOutOfSix`: `W (u ≫ v)` and `W (v ≫ w)` imply `W u`. -/
lemma twoOutOfSix_left : W u := (W.twoOutOfSix u v w huv hvw).1

/-- Middle projection of `HasTwoOutOfSix`: `W (u ≫ v)` and `W (v ≫ w)` imply `W v`. -/
lemma twoOutOfSix_mid : W v := (W.twoOutOfSix u v w huv hvw).2.1

/-- Right projection of `HasTwoOutOfSix`: `W (u ≫ v)` and `W (v ≫ w)` imply `W w`. -/
lemma twoOutOfSix_right : W w := (W.twoOutOfSix u v w huv hvw).2.2.1

/-- Composite projection of `HasTwoOutOfSix`: `W (u ≫ v)` and `W (v ≫ w)` imply `W (u ≫ v ≫ w)`. -/
lemma twoOutOfSix_comp : W (u ≫ v ≫ w) := (W.twoOutOfSix u v w huv hvw).2.2.2

end Projections

/-- Two-out-of-six implies closure under composition (without requiring `ContainsIdentities`). -/
lemma HasTwoOutOfSix.isStableUnderComposition (W : MorphismProperty C) [W.HasTwoOutOfSix] :
    W.IsStableUnderComposition where
  comp_mem {_ Y _} f g hf hg := by
    have h := W.twoOutOfSix_comp f (𝟙 Y) g (by simpa using hf) (by simpa using hg)
    simpa using h

/-- Two-out-of-six implies `HasOfPostcompProperty W` (without requiring `ContainsIdentities`). -/
lemma HasTwoOutOfSix.hasOfPostcompProperty (W : MorphismProperty C) [W.HasTwoOutOfSix] :
    W.HasOfPostcompProperty W where
  of_postcomp {_ _ Z} f g hg hfg := W.twoOutOfSix_left f g (𝟙 Z) hfg (by simpa using hg)

/-- Two-out-of-six implies `HasOfPrecompProperty W` (without requiring `ContainsIdentities`). -/
lemma HasTwoOutOfSix.hasOfPrecompProperty (W : MorphismProperty C) [W.HasTwoOutOfSix] :
    W.HasOfPrecompProperty W where
  of_precomp {X _ _} f g hf hfg := W.twoOutOfSix_right (𝟙 X) f g (by simpa using hf) hfg

/-- Every morphism property satisfying two-out-of-six satisfies two-out-of-three (without requiring
`ContainsIdentities`). -/
theorem HasTwoOutOfSix.hasTwoOutOfThree (W : MorphismProperty C) [W.HasTwoOutOfSix] :
    W.HasTwoOutOfThreeProperty := by
  have := HasTwoOutOfSix.isStableUnderComposition W
  have := HasTwoOutOfSix.hasOfPostcompProperty W
  have := HasTwoOutOfSix.hasOfPrecompProperty W
  exact ⟨⟩

section WithIdentities

variable (W : MorphismProperty C) [W.ContainsIdentities] [W.HasTwoOutOfSix]

/-- If `W` contains identities and satisfies two-out-of-six, every isomorphism belongs to `W`. -/
theorem HasTwoOutOfSix.of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : W f :=
  W.twoOutOfSix_left f (inv f) f
    (by rw [IsIso.hom_inv_id]; exact W.id_mem X)
    (by rw [IsIso.inv_hom_id]; exact W.id_mem Y)

/-- If `W` contains identities and satisfies two-out-of-six, then `isomorphisms C ≤ W`. -/
theorem isomorphisms_le_of_hasTwoOutOfSix : isomorphisms C ≤ W :=
  fun _ _ f (hf : IsIso f) ↦ let _ : IsIso f := hf; HasTwoOutOfSix.of_isIso W f

/-- If `W` contains identities and satisfies two-out-of-six, then `W` respects isomorphisms. -/
theorem HasTwoOutOfSix.respectsIso : W.RespectsIso := by
  have := HasTwoOutOfSix.isStableUnderComposition W
  exact respectsIso_of_isStableUnderComposition (isomorphisms_le_of_hasTwoOutOfSix W)

/-- Retract stability under `HasTwoOutOfSix` when the induced retract idempotents belong to `W`.
(As `homotopicalNotRetractClosed` shows below, the idempotent hypotheses cannot be dropped
without saturation.) -/
theorem HasTwoOutOfSix.of_retract_of_comp_mem {X Y Z T : C} {f : X ⟶ Y} {g : Z ⟶ T}
    (h : RetractArrow f g) (hg : W g)
    (hL : W (h.r.left ≫ h.i.left)) (hR : W (h.r.right ≫ h.i.right)) : W f := by
  have hiL : W h.i.left :=
    W.twoOutOfSix_left h.i.left h.r.left h.i.left (by rw [h.retract_left]; exact W.id_mem X) hL
  have hrR : W h.r.right :=
    W.twoOutOfSix_mid h.i.right h.r.right h.i.right (by rw [h.retract_right]; exact W.id_mem Y) hR
  have := HasTwoOutOfSix.isStableUnderComposition W
  have hfac : h.i.left ≫ g ≫ h.r.right = f := by
    rw [← Category.assoc, h.i_w, Category.assoc, h.retract_right, Category.comp_id]
  rw [← hfac]; exact W.comp_mem _ _ hiL (W.comp_mem _ _ hg hrR)

/-- If `W` contains identities and satisfies two-out-of-six, `W` contains every retract of an
isomorphism. -/
theorem HasTwoOutOfSix.of_retract_isIso {X Y Z T : C} {f : X ⟶ Y} {g : Z ⟶ T}
    (h : RetractArrow f g) [IsIso g] : W f := by
  have hf : IsIso f :=
    MorphismProperty.of_retract (P := isomorphisms C) h (isomorphisms.infer_property g)
  exact HasTwoOutOfSix.of_isIso W f

end WithIdentities

/-- The class of isomorphisms in any category satisfies the two-out-of-six property. -/
instance isomorphisms_hasTwoOutOfSix : (isomorphisms C).HasTwoOutOfSix where
  twoOutOfSix u v w (huv : IsIso (u ≫ v)) (hvw : IsIso (v ≫ w)) := by
    have hv : IsIso v := by
      refine ⟨⟨w ≫ inv (v ≫ w), ?_, ?_⟩⟩
      · rw [← Category.assoc, IsIso.hom_inv_id]
      · have hcomm : inv (u ≫ v) ≫ u = w ≫ inv (v ≫ w) := by
          calc inv (u ≫ v) ≫ u
              = (inv (u ≫ v) ≫ u) ≫ ((v ≫ w) ≫ inv (v ≫ w)) := by
                rw [IsIso.hom_inv_id, Category.comp_id]
            _ = ((inv (u ≫ v) ≫ (u ≫ v)) ≫ w) ≫ inv (v ≫ w) := by simp only [Category.assoc]
            _ = w ≫ inv (v ≫ w) := by rw [IsIso.inv_hom_id, Category.id_comp]
        rw [← hcomm, Category.assoc, IsIso.inv_hom_id]
    have hu : IsIso u := (isomorphisms C).of_postcomp u v hv huv
    have hw : IsIso w := (isomorphisms C).of_precomp v w hv hvw
    exact ⟨hu, hv, hw, inferInstance⟩

/-- The top morphism property `⊤` satisfies the two-out-of-six property. -/
instance top_hasTwoOutOfSix : (⊤ : MorphismProperty C).HasTwoOutOfSix where
  twoOutOfSix _ _ _ _ _ := ⟨trivial, trivial, trivial, trivial⟩

/-- The bottom morphism property `⊥` vacuously satisfies the two-out-of-six property. -/
instance bot_hasTwoOutOfSix : (⊥ : MorphismProperty C).HasTwoOutOfSix where
  twoOutOfSix _ _ _ huv _ := False.elim huv

namespace HasTwoOutOfSix

/-- Opposite duality for `HasTwoOutOfSix`. -/
instance op (W : MorphismProperty C) [W.HasTwoOutOfSix] : W.op.HasTwoOutOfSix where
  twoOutOfSix u v w huv hvw := by
    have h := W.twoOutOfSix w.unop v.unop u.unop hvw huv
    refine ⟨h.2.2.1, h.2.1, h.1, ?_⟩
    change W (u ≫ v ≫ w).unop
    simpa only [unop_comp, Category.assoc] using h.2.2.2

/-- Unop duality for `HasTwoOutOfSix`. -/
instance unop (W : MorphismProperty Cᵒᵖ) [W.HasTwoOutOfSix] : W.unop.HasTwoOutOfSix where
  twoOutOfSix u v w huv hvw := by
    have h := W.twoOutOfSix w.op v.op u.op hvw huv
    refine ⟨h.2.2.1, h.2.1, h.1, ?_⟩
    change W (u ≫ v ≫ w).op
    simpa only [op_comp, Category.assoc] using h.2.2.2

/-- Inverse image of a two-out-of-six morphism property along any functor satisfies
two-out-of-six. -/
instance inverseImage {D : Type u'} [Category.{v'} D] {P : MorphismProperty D} [P.HasTwoOutOfSix]
    (F : C ⥤ D) : (P.inverseImage F).HasTwoOutOfSix where
  twoOutOfSix u v w huv hvw := by
    have h := P.twoOutOfSix (F.map u) (F.map v) (F.map w)
      (by simpa only [inverseImage_iff, Functor.map_comp] using huv)
      (by simpa only [inverseImage_iff, Functor.map_comp] using hvw)
    exact ⟨h.1, h.2.1, h.2.2.1, by simpa only [inverseImage_iff, Functor.map_comp] using h.2.2.2⟩

/-- Binary intersection of two-out-of-six morphism properties satisfies two-out-of-six. -/
instance inf {P Q : MorphismProperty C} [P.HasTwoOutOfSix] [Q.HasTwoOutOfSix] :
    (P ⊓ Q).HasTwoOutOfSix where
  twoOutOfSix u v w huv hvw := by
    have hp := P.twoOutOfSix u v w huv.1 hvw.1
    have hq := Q.twoOutOfSix u v w huv.2 hvw.2
    exact ⟨⟨hp.1, hq.1⟩, ⟨hp.2.1, hq.2.1⟩, ⟨hp.2.2.1, hq.2.2.1⟩, ⟨hp.2.2.2, hq.2.2.2⟩⟩

/-- Set-indexed intersection (`sInf`) of two-out-of-six morphism properties satisfies
two-out-of-six. -/
lemma sInf {S : Set (MorphismProperty C)} (hS : ∀ W ∈ S, W.HasTwoOutOfSix) :
    (sInf S).HasTwoOutOfSix where
  twoOutOfSix u v w huv hvw := by
    rw [sInf_iff] at huv hvw
    exact ⟨(sInf_iff _ _).2 fun W hW ↦ (hS W hW).twoOutOfSix u v w (huv W hW) (hvw W hW) |>.1,
      (sInf_iff _ _).2 fun W hW ↦ (hS W hW).twoOutOfSix u v w (huv W hW) (hvw W hW) |>.2.1,
      (sInf_iff _ _).2 fun W hW ↦ (hS W hW).twoOutOfSix u v w (huv W hW) (hvw W hW) |>.2.2.1,
      (sInf_iff _ _).2 fun W hW ↦ (hS W hW).twoOutOfSix u v w (huv W hW) (hvw W hW) |>.2.2.2⟩

/-- Arbitrary indexed intersection (`iInf`) of two-out-of-six morphism properties satisfies
two-out-of-six. -/
instance iInf {ι : Type*} {W : ι → MorphismProperty C} [∀ i, (W i).HasTwoOutOfSix] :
    (⨅ i, W i).HasTwoOutOfSix := by
  rw [← sInf_range]; exact sInf (by simpa)

/-- Binary product of two-out-of-six morphism properties satisfies two-out-of-six. -/
instance prod {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    [W₁.HasTwoOutOfSix] [W₂.HasTwoOutOfSix] : (prod W₁ W₂).HasTwoOutOfSix where
  twoOutOfSix u v w huv hvw := by
    have h₁ := W₁.twoOutOfSix u.1 v.1 w.1 huv.1 hvw.1
    have h₂ := W₂.twoOutOfSix u.2 v.2 w.2 huv.2 hvw.2
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2.1, h₂.2.1⟩, ⟨h₁.2.2.1, h₂.2.2.1⟩, ⟨h₁.2.2.2, h₂.2.2.2⟩⟩

/-- Indexed product of two-out-of-six morphism properties satisfies two-out-of-six. -/
instance pi {J : Type w} {Cs : J → Type u} [∀ j, Category.{v} (Cs j)]
    (W : ∀ j, MorphismProperty (Cs j)) [∀ j, (W j).HasTwoOutOfSix] :
    (pi W).HasTwoOutOfSix where
  twoOutOfSix u v w huv hvw :=
    ⟨fun j ↦ ((W j).twoOutOfSix (u j) (v j) (w j) (huv j) (hvw j)).1,
      fun j ↦ ((W j).twoOutOfSix (u j) (v j) (w j) (huv j) (hvw j)).2.1,
      fun j ↦ ((W j).twoOutOfSix (u j) (v j) (w j) (huv j) (hvw j)).2.2.1,
      fun j ↦ ((W j).twoOutOfSix (u j) (v j) (w j) (huv j) (hvw j)).2.2.2⟩

end HasTwoOutOfSix

@[simp, grind =]
theorem hasTwoOutOfSix_op_iff (W : MorphismProperty C) :
    W.op.HasTwoOutOfSix ↔ W.HasTwoOutOfSix :=
  ⟨fun _ ↦ inferInstanceAs W.op.unop.HasTwoOutOfSix, fun _ ↦ inferInstance⟩

@[simp, grind =]
theorem hasTwoOutOfSix_unop_iff (W : MorphismProperty Cᵒᵖ) :
    W.unop.HasTwoOutOfSix ↔ W.HasTwoOutOfSix :=
  ⟨fun _ ↦ inferInstanceAs W.unop.op.HasTwoOutOfSix, fun _ ↦ inferInstance⟩

/-- The class of identity morphisms of any category satisfies the two-out-of-three property. -/
instance identities_hasTwoOutOfThree : (identities C).HasTwoOutOfThreeProperty where
  of_postcomp := by rintro X Y _ f _ ⟨_⟩ hfg; simpa only [Category.comp_id] using hfg
  of_precomp := by rintro _ Y Z _ g ⟨_⟩ hfg; simpa only [Category.id_comp] using hfg

/-- `identities C` satisfies two-out-of-six if and only if every isomorphism is an identity. -/
theorem identities_hasTwoOutOfSix_iff :
    (identities C).HasTwoOutOfSix ↔ isomorphisms C ≤ identities C := by
  refine ⟨fun _ ↦ isomorphisms_le_of_hasTwoOutOfSix (identities C), fun h ↦ ?_⟩
  have heq : identities C = isomorphisms C :=
    le_antisymm (fun _ _ _ ⟨X⟩ ↦ isomorphisms.infer_property (𝟙 X)) h
  rw [heq]; infer_instance

end TwoOutOfSix

section Homotopical

variable {C : Type u} [Category.{v} C]

/-- A class of morphisms `W` is *homotopical* (making `(C, W)` a homotopical category in the
sense of Dwyer–Hirschhorn–Kan–Smith) if it contains all identities and satisfies two-out-of-six. -/
class IsHomotopical (W : MorphismProperty C) : Prop
    extends W.ContainsIdentities, W.HasTwoOutOfSix

theorem isHomotopical_iff (W : MorphismProperty C) :
    W.IsHomotopical ↔ W.ContainsIdentities ∧ W.HasTwoOutOfSix :=
  ⟨fun h ↦ ⟨h.toContainsIdentities, h.toHasTwoOutOfSix⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

theorem isHomotopical_def (W : MorphismProperty C) :
    W.IsHomotopical = (W.ContainsIdentities ∧ W.HasTwoOutOfSix) :=
  propext (isHomotopical_iff W)

namespace IsHomotopical

/-- Every homotopical morphism property satisfies the two-out-of-three property. -/
theorem hasTwoOutOfThree (W : MorphismProperty C) [W.IsHomotopical] :
    W.HasTwoOutOfThreeProperty := HasTwoOutOfSix.hasTwoOutOfThree W

/-- Every homotopical morphism property is multiplicative. -/
theorem isMultiplicative (W : MorphismProperty C) [W.IsHomotopical] : W.IsMultiplicative := by
  have := HasTwoOutOfSix.isStableUnderComposition W; exact ⟨⟩

/-- Every homotopical morphism property contains all isomorphisms. -/
theorem isomorphisms_le (W : MorphismProperty C) [W.IsHomotopical] : isomorphisms C ≤ W :=
  isomorphisms_le_of_hasTwoOutOfSix W

/-- Every homotopical morphism property respects isomorphisms. -/
theorem respectsIso (W : MorphismProperty C) [W.IsHomotopical] : W.RespectsIso :=
  HasTwoOutOfSix.respectsIso W

/-- The class of isomorphisms in any category is homotopical. -/
instance isomorphisms : (MorphismProperty.isomorphisms C).IsHomotopical where

/-- The top morphism property `⊤` is homotopical. -/
instance top : (⊤ : MorphismProperty C).IsHomotopical where

/-- Opposite duality for `IsHomotopical`. -/
instance op (W : MorphismProperty C) [W.IsHomotopical] : W.op.IsHomotopical where

/-- Unop duality for `IsHomotopical`. -/
instance unop (W : MorphismProperty Cᵒᵖ) [W.IsHomotopical] : W.unop.IsHomotopical where

/-- Inverse image of a homotopical morphism property along any functor is homotopical. -/
instance inverseImage {D : Type u'} [Category.{v'} D] {P : MorphismProperty D} [P.IsHomotopical]
    (F : C ⥤ D) : (P.inverseImage F).IsHomotopical where

/-- Binary intersection of homotopical morphism properties is homotopical. -/
instance inf {P Q : MorphismProperty C} [P.IsHomotopical] [Q.IsHomotopical] :
    (P ⊓ Q).IsHomotopical where

/-- Set-indexed intersection (`sInf`) of homotopical morphism properties is homotopical. -/
lemma sInf {S : Set (MorphismProperty C)} (hS : ∀ W ∈ S, W.IsHomotopical) :
    (sInf S).IsHomotopical := by
  have := ContainsIdentities.sInf (fun W hW ↦ (hS W hW).toContainsIdentities)
  have := HasTwoOutOfSix.sInf (fun W hW ↦ (hS W hW).toHasTwoOutOfSix)
  exact ⟨⟩

/-- Arbitrary indexed intersection (`iInf`) of homotopical morphism properties is homotopical. -/
instance iInf {ι : Type*} {W : ι → MorphismProperty C} [∀ i, (W i).IsHomotopical] :
    (⨅ i, W i).IsHomotopical where

/-- Binary product of homotopical morphism properties is homotopical. -/
instance prod {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    [W₁.IsHomotopical] [W₂.IsHomotopical] : (MorphismProperty.prod W₁ W₂).IsHomotopical where

/-- Indexed product of homotopical morphism properties is homotopical. -/
instance pi {J : Type w} {Cs : J → Type u} [∀ j, Category.{v} (Cs j)]
    (W : ∀ j, MorphismProperty (Cs j)) [∀ j, (W j).IsHomotopical] :
    (MorphismProperty.pi W).IsHomotopical where

end IsHomotopical

@[simp, grind =]
theorem isHomotopical_op_iff (W : MorphismProperty C) : W.op.IsHomotopical ↔ W.IsHomotopical :=
  ⟨fun _ ↦ inferInstanceAs W.op.unop.IsHomotopical, fun _ ↦ inferInstance⟩

@[simp, grind =]
theorem isHomotopical_unop_iff (W : MorphismProperty Cᵒᵖ) :
    W.unop.IsHomotopical ↔ W.IsHomotopical :=
  ⟨fun _ ↦ inferInstanceAs W.unop.op.IsHomotopical, fun _ ↦ inferInstance⟩

end Homotopical

section Saturation

variable {C : Type u} [Category.{v} C] {H : Type u''} [Category.{v''} H]

/-- A morphism property `W : MorphismProperty C` is *saturated with respect to a functor*
`L : C ⥤ H` if `IsIso (L.map f) ↔ W f` for every morphism `f` (equivalently,
`W = (isomorphisms H).inverseImage L`). -/
def IsSaturated (W : MorphismProperty C) (L : C ⥤ H) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (L.map f) ↔ W f

theorem isSaturated_def (W : MorphismProperty C) (L : C ⥤ H) :
    W.IsSaturated L = ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (L.map f) ↔ W f := rfl

theorem isSaturated_iff (W : MorphismProperty C) (L : C ⥤ H) :
    W.IsSaturated L ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (L.map f) ↔ W f := Iff.rfl

/-- `W` is saturated with respect to `L : C ⥤ H` iff `W = (isomorphisms H).inverseImage L`. -/
theorem isSaturated_iff_eq_inverseImage_isomorphisms (W : MorphismProperty C) (L : C ⥤ H) :
    W.IsSaturated L ↔ (isomorphisms H).inverseImage L = W :=
  ⟨fun h ↦ by ext _ _ f; exact h f, fun h _ _ f ↦ by rw [← h]; rfl⟩

/-- The inverse image of `isomorphisms H` along `L : C ⥤ H` is saturated with respect to `L`. -/
@[simp, grind .]
theorem isSaturated_inverseImage_isomorphisms (L : C ⥤ H) :
    ((isomorphisms H).inverseImage L).IsSaturated L := fun _ _ _ ↦ Iff.rfl

/-- The class of isomorphisms of `C` is saturated with respect to the identity functor `𝟭 C`. -/
@[simp]
theorem isSaturated_isomorphisms_id : (isomorphisms C).IsSaturated (𝟭 C) := fun _ _ _ ↦ Iff.rfl

namespace IsSaturated

variable {W : MorphismProperty C} {L : C ⥤ H}

lemma isIso_map_iff (h : W.IsSaturated L) {X Y : C} (f : X ⟶ Y) : IsIso (L.map f) ↔ W f := h f

/-- If `W` is saturated with respect to `L`, then `L` inverts `W`. -/
lemma isInvertedBy (h : W.IsSaturated L) : W.IsInvertedBy L := fun _ _ f hf ↦ (h f).2 hf

/-- If `W` is saturated with respect to `L` and `L.map f` is an isomorphism, then `W f`. -/
lemma mem_of_isIso (h : W.IsSaturated L) {X Y : C} (f : X ⟶ Y) [hf : IsIso (L.map f)] : W f :=
  (h f).1 hf

/-- Saturation implies `ContainsIdentities`. -/
lemma containsIdentities (h : W.IsSaturated L) : W.ContainsIdentities := by
  rw [← (isSaturated_iff_eq_inverseImage_isomorphisms W L).1 h]; infer_instance

/-- Saturation implies `HasTwoOutOfSix`. -/
lemma hasTwoOutOfSix (h : W.IsSaturated L) : W.HasTwoOutOfSix := by
  rw [← (isSaturated_iff_eq_inverseImage_isomorphisms W L).1 h]; infer_instance

/-- Every saturated morphism property is homotopical. -/
theorem isHomotopical (h : W.IsSaturated L) : W.IsHomotopical := by
  rw [← (isSaturated_iff_eq_inverseImage_isomorphisms W L).1 h]; infer_instance

/-- Every saturated morphism property satisfies the two-out-of-three property. -/
theorem hasTwoOutOfThree (h : W.IsSaturated L) : W.HasTwoOutOfThreeProperty := by
  have := h.hasTwoOutOfSix; exact HasTwoOutOfSix.hasTwoOutOfThree W

/-- Every saturated morphism property respects isomorphisms. -/
theorem respectsIso (h : W.IsSaturated L) : W.RespectsIso := by
  have := h.isHomotopical; exact IsHomotopical.respectsIso W

/-- Every saturated morphism property is stable under retracts. -/
theorem isStableUnderRetracts (h : W.IsSaturated L) : W.IsStableUnderRetracts := by
  rw [← (isSaturated_iff_eq_inverseImage_isomorphisms W L).1 h]; infer_instance

/-- Retract stability for saturated morphism properties in elimination form. -/
theorem of_retract (h : W.IsSaturated L) {X Y Z T : C} {f : X ⟶ Y} {g : Z ⟶ T}
    (hr : RetractArrow f g) (hg : W g) : W f := by
  have := h.isStableUnderRetracts; exact MorphismProperty.of_retract hr hg

/-- Opposite duality for `IsSaturated`. -/
lemma op (h : W.IsSaturated L) : W.op.IsSaturated L.op := fun _ _ f ↦ by
  simpa only [Functor.op_map, isIso_op_iff, MorphismProperty.op] using h f.unop

/-- Unop duality for `IsSaturated`. -/
lemma unop {W : MorphismProperty Cᵒᵖ} {L : Cᵒᵖ ⥤ Hᵒᵖ} (h : W.IsSaturated L) :
    W.unop.IsSaturated L.unop := fun _ _ f ↦ by
  simpa only [Functor.unop_map, isIso_unop_iff, MorphismProperty.unop] using h f.op

/-- Pulling back `W'` saturated with respect to `L' : D ⥤ H` along `F : C ⥤ D` yields saturation
with respect to `F ⋙ L'`. -/
theorem inverseImage {D : Type u'} [Category.{v'} D] {W' : MorphismProperty D} {L' : D ⥤ H}
    (h : W'.IsSaturated L') (F : C ⥤ D) : (W'.inverseImage F).IsSaturated (F ⋙ L') :=
  fun _ _ f ↦ h (F.map f)

/-- Postcomposing with a functor reflecting isomorphisms preserves saturation. -/
theorem comp_right {E : Type*} [Category* E] (h : W.IsSaturated L) (G : H ⥤ E)
    [G.ReflectsIsomorphisms] : W.IsSaturated (L ⋙ G) := fun _ _ f ↦ by
  rw [Functor.comp_map, isIso_iff_of_reflects_iso (L.map f) G]; exact h f

/-- Binary intersection of saturated morphism properties is saturated with respect to
`L₁.prod' L₂ : C ⥤ H₁ × H₂`. -/
theorem inf_prod' {H₁ H₂ : Type*} [Category* H₁] [Category* H₂]
    {W₁ W₂ : MorphismProperty C} {L₁ : C ⥤ H₁} {L₂ : C ⥤ H₂}
    (h₁ : W₁.IsSaturated L₁) (h₂ : W₂.IsSaturated L₂) :
    (W₁ ⊓ W₂).IsSaturated (L₁.prod' L₂) := fun _ _ f ↦ by
  rw [Functor.prod'_map, isIso_prod_iff, h₁ f, h₂ f, inf_iff]

end IsSaturated

/-- Saturation is invariant under natural isomorphism of functors. -/
theorem isSaturated_iff_of_natIso (W : MorphismProperty C) {L₁ L₂ : C ⥤ H} (e : L₁ ≅ L₂) :
    W.IsSaturated L₁ ↔ W.IsSaturated L₂ :=
  ⟨fun h _ _ f ↦ by rw [← NatIso.isIso_map_iff e f]; exact h f,
   fun h _ _ f ↦ by rw [NatIso.isIso_map_iff e f]; exact h f⟩

@[simp]
theorem isSaturated_op_iff (W : MorphismProperty C) (L : C ⥤ H) :
    W.op.IsSaturated L.op ↔ W.IsSaturated L :=
  ⟨fun h _ _ f ↦ by
    simpa only [Functor.op_map, isIso_op_iff, MorphismProperty.op, Quiver.Hom.unop_op]
      using h f.op, fun h ↦ h.op⟩

@[simp]
theorem isSaturated_unop_iff (W : MorphismProperty Cᵒᵖ) (L : Cᵒᵖ ⥤ Hᵒᵖ) :
    W.unop.IsSaturated L.unop ↔ W.IsSaturated L :=
  ⟨fun h _ _ f ↦ by
    simpa only [Functor.unop_map, isIso_unop_iff, MorphismProperty.unop, Quiver.Hom.op_unop]
      using h f.unop, fun h ↦ h.unop⟩

/-- A morphism property `W : MorphismProperty C` is *localization-saturated* if it is saturated
with respect to the canonical Gabriel–Zisman localization functor `W.Q : C ⥤ W.Localization`. -/
def IsLocalizationSaturated (W : MorphismProperty C) : Prop := W.IsSaturated W.Q

theorem isLocalizationSaturated_def (W : MorphismProperty C) :
    W.IsLocalizationSaturated = W.IsSaturated W.Q := rfl

theorem isLocalizationSaturated_iff (W : MorphismProperty C) :
    W.IsLocalizationSaturated ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (W.Q.map f) ↔ W f := Iff.rfl

/-- Saturation is independent of the choice of localization functor: if `L₁` and `L₂` are both
localization functors for `W`, then `W.IsSaturated L₁ ↔ W.IsSaturated L₂`. -/
theorem isSaturated_iff_of_isLocalization (W : MorphismProperty C)
    {H₁ H₂ : Type*} [Category* H₁] [Category* H₂] (L₁ : C ⥤ H₁) (L₂ : C ⥤ H₂)
    [Functor.IsLocalization L₁ W] [Functor.IsLocalization L₂ W] :
    W.IsSaturated L₁ ↔ W.IsSaturated L₂ := by
  let e : L₁ ⋙ (Localization.uniq L₁ L₂ W).functor ≅ L₂ := Localization.compUniqFunctor L₁ L₂ W
  refine ⟨fun h ↦ (isSaturated_iff_of_natIso W e).1 (h.comp_right _), fun h X Y f ↦ ?_⟩
  have hcomp : IsIso ((Localization.uniq L₁ L₂ W).functor.map (L₁.map f)) ↔ W f :=
    (isSaturated_iff_of_natIso W e).2 h f
  rwa [isIso_iff_of_reflects_iso (L₁.map f) (Localization.uniq L₁ L₂ W).functor] at hcomp

/-- `W` is localization-saturated iff `W` is saturated with respect to any localization functor. -/
theorem isLocalizationSaturated_iff_isSaturated (W : MorphismProperty C)
    (L : C ⥤ H) [L.IsLocalization W] : W.IsLocalizationSaturated ↔ W.IsSaturated L :=
  isSaturated_iff_of_isLocalization W W.Q L

@[simp]
theorem isLocalizationSaturated_op_iff (W : MorphismProperty C) :
    W.op.IsLocalizationSaturated ↔ W.IsLocalizationSaturated := by
  rw [isLocalizationSaturated_iff_isSaturated W.op W.Q.op, isSaturated_op_iff]; rfl

/-- Every localization at `isomorphisms C` saturates `isomorphisms C`. -/
theorem isSaturated_isomorphisms_of_isLocalization (L : C ⥤ H)
    [L.IsLocalization (isomorphisms C)] : (isomorphisms C).IsSaturated L :=
  (isSaturated_iff_of_isLocalization (isomorphisms C) (𝟭 C) L).1 isSaturated_isomorphisms_id

/-- The class of isomorphisms in any category is localization-saturated. -/
@[simp]
theorem isLocalizationSaturated_isomorphisms : (isomorphisms C).IsLocalizationSaturated :=
  isSaturated_isomorphisms_of_isLocalization (isomorphisms C).Q

/-- Every localization at `⊤ : MorphismProperty C` saturates `⊤`. -/
theorem isSaturated_top_of_isLocalization (L : C ⥤ H) [L.IsLocalization ⊤] :
    (⊤ : MorphismProperty C).IsSaturated L := fun _ _ f ↦
  ⟨fun _ ↦ trivial, fun _ ↦ Localization.inverts L ⊤ f trivial⟩

/-- The top morphism property `⊤` is localization-saturated in any category. -/
@[simp]
theorem isLocalizationSaturated_top : (⊤ : MorphismProperty C).IsLocalizationSaturated :=
  isSaturated_top_of_isLocalization (⊤ : MorphismProperty C).Q

/-- **Universal reflection criterion for saturation**: if a family `G : ∀ i, C ⥤ E i` inverts `W`
and jointly detects `W` (`(∀ i, IsIso ((G i).map f)) → W f`), then `W` is saturated with respect
to *every* localization functor `L : C ⥤ H` at `W`. -/
theorem isSaturated_of_isLocalization_of_jointly_reflects
    {ι : Type w} {E : ι → Type u'} [∀ i, Category.{v'} (E i)]
    (W : MorphismProperty C) (G : ∀ i, C ⥤ E i) (hInv : ∀ i, W.IsInvertedBy (G i))
    (hRef : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (∀ i, IsIso ((G i).map f)) → W f)
    (L : C ⥤ H) [L.IsLocalization W] : W.IsSaturated L := by
  intro X Y f
  refine ⟨fun hf ↦ hRef f (fun i ↦ ?_), fun hf ↦ Localization.inverts L W f hf⟩
  let K : H ⥤ E i := Localization.lift (G i) (hInv i) L
  let e : L ⋙ K ≅ G i := Localization.fac (G i) (hInv i) L
  have hK : IsIso ((L ⋙ K).map f) := by rw [Functor.comp_map]; infer_instance
  exact (NatIso.isIso_map_iff e f).1 hK

/-- If `W` is saturated with respect to *some* functor `F : C ⥤ D` (not necessarily a
localization), then `W` is saturated with respect to *every* localization functor at `W`. -/
theorem isSaturated_of_isLocalization_of_isSaturated {D : Type u'} [Category.{v'} D]
    {W : MorphismProperty C} {F : C ⥤ D} (hF : W.IsSaturated F)
    (L : C ⥤ H) [L.IsLocalization W] : W.IsSaturated L :=
  isSaturated_of_isLocalization_of_jointly_reflects (ι := PUnit.{1}) (E := fun _ ↦ D)
    W (fun _ ↦ F) (fun _ ↦ hF.isInvertedBy) (fun _ _ f hf ↦ (hF f).1 (hf PUnit.unit)) L

/-- If `W` is saturated with respect to *some* functor `F`, then `W` is localization-saturated. -/
theorem IsSaturated.isLocalizationSaturated {D : Type u'} [Category.{v'} D]
    {W : MorphismProperty C} {F : C ⥤ D} (hF : W.IsSaturated F) : W.IsLocalizationSaturated :=
  isSaturated_of_isLocalization_of_isSaturated hF W.Q

/-- Pulling back a saturated morphism property along `F : C ⥤ D` yields a morphism property
saturated with respect to every localization functor at `W'.inverseImage F`. -/
theorem isSaturated_inverseImage_of_isLocalization {D : Type u'} [Category.{v'} D]
    {E : Type*} [Category* E] (F : C ⥤ D) {W' : MorphismProperty D} {L' : D ⥤ E}
    (hL' : W'.IsSaturated L') (L : C ⥤ H) [L.IsLocalization (W'.inverseImage F)] :
    (W'.inverseImage F).IsSaturated L :=
  isSaturated_of_isLocalization_of_isSaturated (hL'.inverseImage F) L

/-- Binary intersection of saturated morphism properties is saturated with respect to every
localization functor at `W₁ ⊓ W₂`. -/
theorem isSaturated_inf_of_isLocalization {H₁ H₂ : Type*} [Category* H₁] [Category* H₂]
    {W₁ W₂ : MorphismProperty C} {L₁ : C ⥤ H₁} {L₂ : C ⥤ H₂}
    (h₁ : W₁.IsSaturated L₁) (h₂ : W₂.IsSaturated L₂)
    (L : C ⥤ H) [L.IsLocalization (W₁ ⊓ W₂)] : (W₁ ⊓ W₂).IsSaturated L :=
  isSaturated_of_isLocalization_of_isSaturated (h₁.inf_prod' h₂) L

section IndexedTransfer

variable {ι : Type w} {Ds : ι → Type u'} [∀ i, Category.{v'} (Ds i)]
  {Hs : ι → Type u''} [∀ i, Category.{v''} (Hs i)]
  (F : ∀ i, C ⥤ Ds i) (W : ∀ i, MorphismProperty (Ds i)) (L : ∀ i, Ds i ⥤ Hs i)

/-- An indexed intersection `⨅ i, (W i).inverseImage (F i)` of inverse images of saturated
morphism properties is homotopical. -/
theorem isHomotopical_iInf_inverseImage (hL : ∀ i, (W i).IsSaturated (L i)) :
    (⨅ i, (W i).inverseImage (F i)).IsHomotopical := by
  have : ∀ i, ((W i).inverseImage (F i)).IsHomotopical :=
    fun i ↦ ((hL i).inverseImage (F i)).isHomotopical
  infer_instance

/-- **Indexed joint-functor saturation transfer theorem**: given an indexed family of functors
`F i : C ⥤ Ds i` and saturated pairs `(W i, L i)`, the intersection
`⨅ i, (W i).inverseImage (F i)` is saturated with respect to *every* localization functor `K`. -/
theorem isSaturated_iInf_inverseImage (hL : ∀ i, (W i).IsSaturated (L i))
    {E : Type*} [Category* E] (K : C ⥤ E)
    [K.IsLocalization (⨅ i, (W i).inverseImage (F i))] :
    (⨅ i, (W i).inverseImage (F i)).IsSaturated K :=
  isSaturated_of_isLocalization_of_jointly_reflects
    (⨅ i, (W i).inverseImage (F i)) (fun i ↦ F i ⋙ L i)
    (fun i _ _ f hf ↦ (hL i ((F i).map f)).2 (((iInf_iff _ _).1 hf) i))
    (fun _ _ f hf ↦ (iInf_iff _ _).2 fun i ↦ (hL i ((F i).map f)).1 (hf i)) K

/-- Indexed joint-functor saturation transfer for `IsLocalizationSaturated`. -/
theorem isLocalizationSaturated_iInf_inverseImage (hL : ∀ i, (W i).IsSaturated (L i)) :
    (⨅ i, (W i).inverseImage (F i)).IsLocalizationSaturated :=
  isSaturated_iInf_inverseImage F W L hL (⨅ i, (W i).inverseImage (F i)).Q

end IndexedTransfer

section BinaryTransfer

variable {D₁ D₂ H₁ H₂ : Type*} [Category* D₁] [Category* D₂] [Category* H₁] [Category* H₂]
  (F : C ⥤ D₁) (G : C ⥤ D₂) {W₁ : MorphismProperty D₁} {W₂ : MorphismProperty D₂}
  {L₁ : D₁ ⥤ H₁} {L₂ : D₂ ⥤ H₂}

/-- Binary joint-functor pullback `W₁.inverseImage F ⊓ W₂.inverseImage G` of saturated morphism
properties is homotopical. -/
theorem isHomotopical_inf_inverseImage (h₁ : W₁.IsSaturated L₁) (h₂ : W₂.IsSaturated L₂) :
    (W₁.inverseImage F ⊓ W₂.inverseImage G).IsHomotopical := by
  have := (h₁.inverseImage F).isHomotopical
  have := (h₂.inverseImage G).isHomotopical
  infer_instance

/-- **Binary joint-functor saturation transfer theorem**: given `F : C ⥤ D₁`, `G : C ⥤ D₂`, and
saturated pairs `(W₁, L₁)`, `(W₂, L₂)`, the intersection `W₁.inverseImage F ⊓ W₂.inverseImage G`
is saturated with respect to *every* localization functor `L : C ⥤ H`. -/
theorem isSaturated_inf_inverseImage (h₁ : W₁.IsSaturated L₁) (h₂ : W₂.IsSaturated L₂)
    (L : C ⥤ H) [L.IsLocalization (W₁.inverseImage F ⊓ W₂.inverseImage G)] :
    (W₁.inverseImage F ⊓ W₂.inverseImage G).IsSaturated L :=
  isSaturated_inf_of_isLocalization (h₁.inverseImage F) (h₂.inverseImage G) L

/-- Binary joint-functor saturation transfer for `IsLocalizationSaturated`. -/
theorem isLocalizationSaturated_inf_inverseImage
    (h₁ : W₁.IsSaturated L₁) (h₂ : W₂.IsSaturated L₂) :
    (W₁.inverseImage F ⊓ W₂.inverseImage G).IsLocalizationSaturated :=
  isSaturated_inf_inverseImage F G h₁ h₂ (W₁.inverseImage F ⊓ W₂.inverseImage G).Q

end BinaryTransfer

end Saturation

section Witnesses

/-! ### Positive and negative witnesses separating the hierarchy -/

/-- On `Codiscrete Bool`, `identities` satisfies `ContainsIdentities` and
`HasTwoOutOfThreeProperty`, yet fails `HasTwoOutOfSix`. -/
theorem not_hasTwoOutOfSix_identities_codiscreteBool :
    ¬ (identities (Codiscrete Bool)).HasTwoOutOfSix := by
  intro h
  have hle := identities_hasTwoOutOfSix_iff.1 h
  let e : Codiscrete.mk false ≅ Codiscrete.mk true := Codiscrete.iso _ _
  have hm : identities (Codiscrete Bool) e.hom := hle e.hom (isomorphisms.infer_property e.hom)
  cases hm

/-- On `Codiscrete Bool`, `identities` fails `RespectsIso`. -/
theorem not_respectsIso_identities_codiscreteBool :
    ¬ (identities (Codiscrete Bool)).RespectsIso := fun _ ↦
  not_hasTwoOutOfSix_identities_codiscreteBool
    (identities_hasTwoOutOfSix_iff.2
      (isomorphisms_le_of_containsIdentities (identities (Codiscrete Bool))))

/-- On `Type`, the morphism property selecting maps `f : X ⟶ Y` such that
`Nontrivial X ↔ Nontrivial Y`. It contains identities, respects isomorphisms, and satisfies
two-out-of-three, yet fails two-out-of-six. -/
def nontrivialEquivProperty : MorphismProperty Type :=
  fun X Y _ ↦ (Nontrivial X ↔ Nontrivial Y)

theorem nontrivialEquivProperty_def {X Y : Type} (f : X ⟶ Y) :
    nontrivialEquivProperty f = (Nontrivial X ↔ Nontrivial Y) := rfl

@[simp, grind =]
theorem nontrivialEquivProperty_iff {X Y : Type} (f : X ⟶ Y) :
    nontrivialEquivProperty f ↔ (Nontrivial X ↔ Nontrivial Y) := Iff.rfl

/-- `nontrivialEquivProperty` contains all identities. -/
instance instContainsIdentitiesNontrivialEquivProperty :
    nontrivialEquivProperty.ContainsIdentities where
  id_mem _ := Iff.rfl

/-- `nontrivialEquivProperty` satisfies the two-out-of-three property. -/
instance instHasTwoOutOfThreePropertyNontrivialEquivProperty :
    nontrivialEquivProperty.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := hf.trans hg
  of_postcomp _ _ hg hfg := hfg.trans hg.symm
  of_precomp _ _ hf hfg := hf.symm.trans hfg

/-- Every isomorphism in `Type` lies in `nontrivialEquivProperty`. -/
theorem isomorphisms_le_nontrivialEquivProperty :
    isomorphisms Type ≤ nontrivialEquivProperty := fun _ _ f (_ : IsIso f) ↦
  (asIso f).toEquiv.nontrivial_congr

/-- `nontrivialEquivProperty` respects isomorphisms. -/
instance instRespectsIsoNontrivialEquivProperty : nontrivialEquivProperty.RespectsIso :=
  respectsIso_of_isStableUnderComposition isomorphisms_le_nontrivialEquivProperty

/-- `nontrivialEquivProperty` fails `HasTwoOutOfSix` via `PUnit → Bool → PUnit → Bool`. -/
theorem not_hasTwoOutOfSix_nontrivialEquivProperty :
    ¬ nontrivialEquivProperty.HasTwoOutOfSix := by
  intro h
  let u : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ false
  let v : Bool ⟶ PUnit := TypeCat.ofHom fun _ ↦ PUnit.unit
  let w : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ false
  exact not_nontrivial PUnit ((nontrivialEquivProperty.twoOutOfSix_left u v w Iff.rfl Iff.rfl).2
    inferInstance)

/-- On `Bool × Type`, the morphism property `((a ≤ b), h)` requiring that `h` is an isomorphism
in `Type` and either `a = b` or `Nontrivial X.2`. It is homotopical, yet fails retract stability
and is not saturated with respect to *any* functor. -/
def homotopicalNotRetractClosed : MorphismProperty (Bool × Type) :=
  fun X Y h ↦ (X.1 = Y.1 ∨ Nontrivial X.2) ∧ IsIso h.2

theorem homotopicalNotRetractClosed_def {X Y : Bool × Type} (h : X ⟶ Y) :
    homotopicalNotRetractClosed h = ((X.1 = Y.1 ∨ Nontrivial X.2) ∧ IsIso h.2) := rfl

@[simp, grind =]
theorem homotopicalNotRetractClosed_iff {X Y : Bool × Type} (h : X ⟶ Y) :
    homotopicalNotRetractClosed h ↔ (X.1 = Y.1 ∨ Nontrivial X.2) ∧ IsIso h.2 := Iff.rfl

/-- `homotopicalNotRetractClosed` is homotopical (`ContainsIdentities` + `HasTwoOutOfSix`). -/
instance instIsHomotopicalHomotopicalNotRetractClosed :
    homotopicalNotRetractClosed.IsHomotopical where
  id_mem X := ⟨Or.inl rfl, isomorphisms.infer_property (𝟙 X.2)⟩
  twoOutOfSix {A B D E} u v w huv hvw := by
    have h2 := (isomorphisms Type).twoOutOfSix u.2 v.2 w.2 huv.2 hvw.2
    have hu2 : IsIso u.2 := h2.1
    have hv2 : IsIso v.2 := h2.2.1
    have hw2 : IsIso w.2 := h2.2.2.1
    have hcomp2 : IsIso (u.2 ≫ v.2 ≫ w.2) := h2.2.2.2
    have hAB : Nontrivial A.2 ↔ Nontrivial B.2 := (asIso u.2).toEquiv.nontrivial_congr
    have hBD : Nontrivial B.2 ↔ Nontrivial D.2 := (asIso v.2).toEquiv.nontrivial_congr
    by_cases hntA : Nontrivial A.2
    · exact ⟨⟨Or.inr hntA, hu2⟩, ⟨Or.inr (hAB.1 hntA), hv2⟩,
        ⟨Or.inr (hBD.1 (hAB.1 hntA)), hw2⟩, ⟨Or.inr hntA, hcomp2⟩⟩
    · have hntB : ¬ Nontrivial B.2 := fun hb ↦ hntA (hAB.2 hb)
      have hAD : A.1 = D.1 := huv.1.resolve_right hntA
      have hBE : B.1 = E.1 := hvw.1.resolve_right hntB
      have hAB1 : A.1 = B.1 := le_antisymm u.1.down.down (hAD ▸ v.1.down.down)
      have hBD1 : B.1 = D.1 := hAB1.symm.trans hAD
      have hDE1 : D.1 = E.1 := hBD1.symm.trans hBE
      exact ⟨⟨Or.inl hAB1, hu2⟩, ⟨Or.inl hBD1, hv2⟩, ⟨Or.inl hDE1, hw2⟩,
        ⟨Or.inl (hAD.trans hDE1), hcomp2⟩⟩

/-- `homotopicalNotRetractClosed` fails `IsStableUnderRetracts`: `(false ≤ true, id_PUnit)` is a
retract of `(false ≤ true, id_Bool) ∈ homotopicalNotRetractClosed`, yet does not belong to it. -/
theorem not_isStableUnderRetracts_homotopicalNotRetractClosed :
    ¬ homotopicalNotRetractClosed.IsStableUnderRetracts := by
  intro _
  let f : ((false, PUnit) : Bool × Type) ⟶ (true, PUnit) := (homOfLE (Bool.false_le true), 𝟙 PUnit)
  let g : ((false, Bool) : Bool × Type) ⟶ (true, Bool) := (homOfLE (Bool.false_le true), 𝟙 Bool)
  let i₀ : PUnit ⟶ Bool := TypeCat.ofHom fun _ ↦ false
  let r₀ : Bool ⟶ PUnit := TypeCat.ofHom fun _ ↦ PUnit.unit
  let r : RetractArrow f g :=
    { i := Arrow.homMk (𝟙 false, i₀) (𝟙 true, i₀) rfl
      r := Arrow.homMk (𝟙 false, r₀) (𝟙 true, r₀) rfl
      retract := by ext <;> rfl }
  rcases (MorphismProperty.of_retract r
    (show homotopicalNotRetractClosed g from ⟨Or.inr inferInstance, inferInstance⟩)).1 with
    heq | hnt
  · exact Bool.false_ne_true heq
  · exact not_nontrivial PUnit hnt

/-- `homotopicalNotRetractClosed` is not saturated with respect to *any* functor `L`. -/
theorem not_isSaturated_homotopicalNotRetractClosed
    {H : Type*} [Category* H] (L : (Bool × Type) ⥤ H) :
    ¬ homotopicalNotRetractClosed.IsSaturated L :=
  fun h ↦ not_isStableUnderRetracts_homotopicalNotRetractClosed h.isStableUnderRetracts

/-- `homotopicalNotRetractClosed` is homotopical yet not localization-saturated. -/
theorem not_isLocalizationSaturated_homotopicalNotRetractClosed :
    ¬ homotopicalNotRetractClosed.IsLocalizationSaturated :=
  not_isSaturated_homotopicalNotRetractClosed homotopicalNotRetractClosed.Q

/-- First coordinate projection on the product category `Bool × Bool × Bool`. -/
def boolCubeProjFst : (Bool × Bool × Bool) ⥤ Bool := CategoryTheory.Prod.fst Bool (Bool × Bool)

/-- Second coordinate projection on the product category `Bool × Bool × Bool`. -/
def boolCubeProjSnd : (Bool × Bool × Bool) ⥤ Bool :=
  CategoryTheory.Prod.snd Bool (Bool × Bool) ⋙ CategoryTheory.Prod.fst Bool Bool

/-- Joint pullback of `isomorphisms Bool` along the first two coordinate projections of
`Bool × Bool × Bool`. -/
def boolCubeJointPullback : MorphismProperty (Bool × Bool × Bool) :=
  (isomorphisms Bool).inverseImage boolCubeProjFst ⊓
    (isomorphisms Bool).inverseImage boolCubeProjSnd

theorem boolCubeJointPullback_def :
    boolCubeJointPullback =
      (isomorphisms Bool).inverseImage boolCubeProjFst ⊓
        (isomorphisms Bool).inverseImage boolCubeProjSnd := rfl

private lemma isIso_bool_iff {a b : Bool} (g : a ⟶ b) : IsIso g ↔ a = b :=
  ⟨fun _ ↦ le_antisymm g.down.down (inv g).down.down,
   fun hab ↦ by subst hab; exact isomorphisms.infer_property (𝟙 a)⟩

@[simp, grind =]
theorem boolCubeJointPullback_iff {x y : Bool × Bool × Bool} (f : x ⟶ y) :
    boolCubeJointPullback f ↔ x.1 = y.1 ∧ x.2.1 = y.2.1 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨(isIso_bool_iff f.1).1 h1, (isIso_bool_iff f.2.1).1 h2⟩,
   fun ⟨h1, h2⟩ ↦ ⟨(isIso_bool_iff f.1).2 h1, (isIso_bool_iff f.2.1).2 h2⟩⟩

/-- `boolCubeJointPullback` is homotopical. -/
theorem isHomotopical_boolCubeJointPullback : boolCubeJointPullback.IsHomotopical :=
  isHomotopical_inf_inverseImage boolCubeProjFst boolCubeProjSnd
    isSaturated_isomorphisms_id isSaturated_isomorphisms_id

/-- `boolCubeJointPullback` is localization-saturated. -/
theorem isLocalizationSaturated_boolCubeJointPullback :
    boolCubeJointPullback.IsLocalizationSaturated :=
  isLocalizationSaturated_inf_inverseImage boolCubeProjFst boolCubeProjSnd
    isSaturated_isomorphisms_id isSaturated_isomorphisms_id

/-- `boolCubeJointPullback` strictly contains `isomorphisms (Bool × Bool × Bool)`. -/
theorem isomorphisms_lt_boolCubeJointPullback :
    isomorphisms (Bool × Bool × Bool) < boolCubeJointPullback := by
  refine lt_of_le_of_ne ?_ ?_
  · have := isHomotopical_boolCubeJointPullback
    exact IsHomotopical.isomorphisms_le boolCubeJointPullback
  · intro heq
    let f : ((false, false, false) : Bool × Bool × Bool) ⟶ (false, false, true) :=
      (𝟙 false, 𝟙 false, homOfLE (Bool.false_le true))
    have hiso : isomorphisms (Bool × Bool × Bool) f :=
      heq ▸ (boolCubeJointPullback_iff f).2 ⟨rfl, rfl⟩
    rw [isomorphisms.iff] at hiso
    exact Bool.false_ne_true
      ((isIso_bool_iff f.2.2).1 ((isIso_prod_iff _ _).1 ((isIso_prod_iff _ _).1 hiso).2).2)

/-- `boolCubeJointPullback` is strictly smaller than the first-projection pullback. -/
theorem boolCubeJointPullback_lt_fst :
    boolCubeJointPullback < (isomorphisms Bool).inverseImage boolCubeProjFst := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  let f : ((false, false, false) : Bool × Bool × Bool) ⟶ (false, true, false) :=
    (𝟙 false, homOfLE (Bool.false_le true), 𝟙 false)
  have hf : boolCubeJointPullback f := heq ▸ isomorphisms.infer_property (𝟙 false)
  exact Bool.false_ne_true ((boolCubeJointPullback_iff f).1 hf).2

/-- `boolCubeJointPullback` is strictly smaller than the second-projection pullback. -/
theorem boolCubeJointPullback_lt_snd :
    boolCubeJointPullback < (isomorphisms Bool).inverseImage boolCubeProjSnd := by
  refine lt_of_le_of_ne inf_le_right ?_
  intro heq
  let f : ((false, false, false) : Bool × Bool × Bool) ⟶ (true, false, false) :=
    (homOfLE (Bool.false_le true), 𝟙 false, 𝟙 false)
  have hf : boolCubeJointPullback f := heq ▸ isomorphisms.infer_property (𝟙 false)
  exact Bool.false_ne_true ((boolCubeJointPullback_iff f).1 hf).1

/-- `boolCubeJointPullback` is strictly smaller than `⊤`. -/
theorem boolCubeJointPullback_lt_top :
    boolCubeJointPullback < (⊤ : MorphismProperty (Bool × Bool × Bool)) :=
  lt_of_lt_of_le boolCubeJointPullback_lt_fst le_top

end Witnesses

end MorphismProperty

end CategoryTheory
