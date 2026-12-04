module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.RingTheory.Localization.PrincipalIdealRing

import PaperLib.AlgebraicGeometry.Cover.Refinement
import PaperLib.AlgebraicGeometry.Morphisms.RelativeGraph
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Valuative Square Reindexing, Dominant Valuation Extensions, and Multi-Way Criteria

On `ValuativeCommSq f`, we develop square reindexing (`postcomp`, `precomp`, `ofIsPullback`),
dominant local valuation-ring extensions (`ValuativeCommSq.Extension`), `HasLiftUpToExtension`, and
`ValuativeCriterion.ExistenceUpToExtension`, proving multiplicativity, isomorphism invariance,
base-change stability, separated cancellation via `Scheme.Hom.graphOver`, collapse to
`ValuativeCriterion.Existence` and universal specialization, extended lift uniqueness, multi-way
`List.TFAE` characterizations of `IsSeparated`, `UniversallyClosed`, and `IsProper`, and relative
affine-line (`IsProper.SpecMap_iff`) and non-surjective quadratic DVR extension witnesses.

## Main declarations

* `AlgebraicGeometry.ValuativeCommSq.postcomp`, `AlgebraicGeometry.ValuativeCommSq.precomp`,
  `AlgebraicGeometry.ValuativeCommSq.ofIsPullback`, `AlgebraicGeometry.ValuativeCommSq.Extension`,
  `AlgebraicGeometry.ValuativeCommSq.HasLiftUpToExtension`,
  `AlgebraicGeometry.ValuativeCriterion.ExistenceUpToExtension`.
* `AlgebraicGeometry.ValuativeCriterion.existenceUpToExtension_eq_existence`,
  `AlgebraicGeometry.ValuativeCriterion.ExistenceUpToExtension.of_comp_of_isSeparated`,
  `AlgebraicGeometry.ValuativeCommSq.Extension.liftStruct_l_eq_specMap_comp`,
  `AlgebraicGeometry.ValuativeCommSq.Extension.nonempty_unique_liftStruct`,
  `AlgebraicGeometry.tfae_isSeparated`, `AlgebraicGeometry.tfae_universallyClosed`,
  `AlgebraicGeometry.tfae_isProper`.
* `AlgebraicGeometry.specPolynomialπ`, `AlgebraicGeometry.specPolynomialZeroSection`,
  `AlgebraicGeometry.not_isProper_specPolynomialπ`, `AlgebraicGeometry.polynomialLocValuativeSq`,
  `AlgebraicGeometry.polynomialLocSqExtension`,
  `AlgebraicGeometry.not_surjective_mapR_polynomialLocSqExtension`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-! ### Valuative square reindexing and dominant local valuation-ring extensions -/

namespace ValuativeCommSq

section Postcomp

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y}

/-- Postcompose the bottom morphism of `S : ValuativeCommSq f` with `g : Y ⟶ Z`. -/
@[expose, implicit_reducible] noncomputable def postcomp (g : Y ⟶ Z) (S : ValuativeCommSq f) :
    ValuativeCommSq (f ≫ g) :=
  { R := S.R, K := S.K, i₁ := S.i₁, i₂ := S.i₂ ≫ g
    commSq := ⟨by rw [← Category.assoc, S.commSq.w, Category.assoc]⟩ }

/-- The underlying valuation ring of `S.postcomp g` is `S.R`. -/
@[simp, grind =] theorem postcomp_R (g : Y ⟶ Z) (S : ValuativeCommSq f) :
    (S.postcomp g).R = S.R := rfl

/-- The fraction field of `S.postcomp g` is `S.K`. -/
@[simp, grind =] theorem postcomp_K (g : Y ⟶ Z) (S : ValuativeCommSq f) :
    (S.postcomp g).K = S.K := rfl

/-- The generic-point morphism of `S.postcomp g` is `S.i₁`. -/
@[simp, grind =] theorem postcomp_i₁ (g : Y ⟶ Z) (S : ValuativeCommSq f) :
    (S.postcomp g).i₁ = S.i₁ := rfl

/-- The base morphism of `S.postcomp g` is `S.i₂ ≫ g`. -/
@[simp, grind =] theorem postcomp_i₂ (g : Y ⟶ Z) (S : ValuativeCommSq f) :
    (S.postcomp g).i₂ = S.i₂ ≫ g := rfl

/-- Any lift of `S : ValuativeCommSq f` is also a lift of `S.postcomp g`. -/
theorem hasLift_postcomp (g : Y ⟶ Z) {S : ValuativeCommSq f} (hS : S.commSq.HasLift) :
    (S.postcomp g).commSq.HasLift := by
  obtain ⟨l, hl₁, hl₂⟩ := hS.exists_lift; exact ⟨⟨⟨l, hl₁, by rw [← Category.assoc, hl₂]; rfl⟩⟩⟩

end Postcomp

section Precomp

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) {g : Y ⟶ Z}

/-- Precompose the top morphism of `S : ValuativeCommSq (f ≫ g)` with `f : X ⟶ Y`. -/
@[expose, implicit_reducible] noncomputable def precomp (S : ValuativeCommSq (f ≫ g)) :
    ValuativeCommSq g :=
  { R := S.R, K := S.K, i₁ := S.i₁ ≫ f, i₂ := S.i₂, commSq := ⟨by rw [Category.assoc, S.commSq.w]⟩ }

/-- The underlying valuation ring of `S.precomp f` is `S.R`. -/
@[simp, grind =] theorem precomp_R (S : ValuativeCommSq (f ≫ g)) : (S.precomp f).R = S.R := rfl

/-- The fraction field of `S.precomp f` is `S.K`. -/
@[simp, grind =] theorem precomp_K (S : ValuativeCommSq (f ≫ g)) : (S.precomp f).K = S.K := rfl

/-- The generic-point morphism of `S.precomp f` is `S.i₁ ≫ f`. -/
@[simp, grind =] theorem precomp_i₁ (S : ValuativeCommSq (f ≫ g)) :
    (S.precomp f).i₁ = S.i₁ ≫ f := rfl

/-- The base morphism of `S.precomp f` is `S.i₂`. -/
@[simp, grind =] theorem precomp_i₂ (S : ValuativeCommSq (f ≫ g)) : (S.precomp f).i₂ = S.i₂ := rfl

/-- Any lift `l` of `S : ValuativeCommSq (f ≫ g)` induces the lift `l ≫ f` of `S.precomp f`. -/
theorem hasLift_precomp {S : ValuativeCommSq (f ≫ g)} (hS : S.commSq.HasLift) :
    (S.precomp f).commSq.HasLift := by
  obtain ⟨l, hl₁, hl₂⟩ := hS.exists_lift
  exact ⟨⟨⟨l ≫ f, by rw [← Category.assoc, hl₁]; rfl, by rw [Category.assoc, hl₂]; rfl⟩⟩⟩

end Precomp

section OfIsPullback

variable {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Given `IsPullback fst snd f g`, reindex `S : ValuativeCommSq snd` along `fst` and `g`. -/
@[expose, implicit_reducible] noncomputable def ofIsPullback (hP : IsPullback fst snd f g)
    (S : ValuativeCommSq snd) : ValuativeCommSq f :=
  { R := S.R, K := S.K, i₁ := S.i₁ ≫ fst, i₂ := S.i₂ ≫ g
    commSq := ⟨by rw [Category.assoc, hP.w, ← Category.assoc, S.commSq.w, Category.assoc]⟩ }

/-- The underlying valuation ring of `S.ofIsPullback hP` is `S.R`. -/
@[simp, grind =] theorem ofIsPullback_R (hP : IsPullback fst snd f g) (S : ValuativeCommSq snd) :
    (S.ofIsPullback hP).R = S.R := rfl

/-- The fraction field of `S.ofIsPullback hP` is `S.K`. -/
@[simp, grind =] theorem ofIsPullback_K (hP : IsPullback fst snd f g) (S : ValuativeCommSq snd) :
    (S.ofIsPullback hP).K = S.K := rfl

/-- The generic-point morphism of `S.ofIsPullback hP` is `S.i₁ ≫ fst`. -/
@[simp, grind =] theorem ofIsPullback_i₁ (hP : IsPullback fst snd f g) (S : ValuativeCommSq snd) :
    (S.ofIsPullback hP).i₁ = S.i₁ ≫ fst := rfl

/-- The base morphism of `S.ofIsPullback hP` is `S.i₂ ≫ g`. -/
@[simp, grind =] theorem ofIsPullback_i₂ (hP : IsPullback fst snd f g) (S : ValuativeCommSq snd) :
    (S.ofIsPullback hP).i₂ = S.i₂ ≫ g := rfl

/-- For `hP : IsPullback fst snd f g`, `S` lifts iff `S.ofIsPullback hP` lifts. -/
theorem hasLift_iff_ofIsPullback (hP : IsPullback fst snd f g) (S : ValuativeCommSq snd) :
    S.commSq.HasLift ↔ (S.ofIsPullback hP).commSq.HasLift := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨l, hl₁, hl₂⟩ := hS.exists_lift
    exact ⟨⟨⟨l ≫ fst, by rw [← Category.assoc, hl₁]; rfl,
      by dsimp [ofIsPullback]; rw [Category.assoc, hP.w, ← Category.assoc, hl₂]⟩⟩⟩
  · obtain ⟨l₀, hl₁, hl₂⟩ := hS.exists_lift; dsimp [ofIsPullback] at hl₁ hl₂
    exact ⟨⟨⟨hP.lift l₀ S.i₂ hl₂, hP.hom_ext (by rw [Category.assoc, hP.lift_fst, hl₁])
      (by rw [Category.assoc, hP.lift_snd, S.commSq.w]), hP.lift_snd _ _ _⟩⟩⟩

end OfIsPullback

section Extensions

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- A dominant local valuation-ring extension `E = (R', K', mapR, mapK)` of `S : ValuativeCommSq f`:
a valuation ring `R'` with fraction field `K'`, a local ring homomorphism `mapR : S.R →+* R'`, and
a field homomorphism `mapK : S.K →+* K'` compatible with the fraction-field algebra maps. -/
structure Extension (S : ValuativeCommSq f) where
  /-- The extended valuation ring. -/
  R' : Type u
  [commRing : CommRing R']
  [domain : IsDomain R']
  [valuationRing : ValuationRing R']
  /-- The fraction field of the extended valuation ring `R'`. -/
  K' : Type u
  [field : Field K']
  [algebra : Algebra R' K']
  [isFractionRing : IsFractionRing R' K']
  /-- Dominant local ring homomorphism `S.R →+* R'`. -/
  mapR : S.R →+* R'
  [isLocalHomMapR : IsLocalHom mapR]
  /-- Extension homomorphism `S.K →+* K'` on fraction fields. -/
  mapK : S.K →+* K'
  /-- Compatibility of `mapR` and `mapK` with the canonical fraction-field embeddings. -/
  comp_eq : (algebraMap R' K').comp mapR = mapK.comp (algebraMap S.R S.K)

namespace Extension

attribute [instance] commRing domain valuationRing field algebra isFractionRing isLocalHomMapR

/-- The identity dominant local valuation-ring extension `(S.R, S.K, id, id)` of `S`. -/
@[expose, implicit_reducible] def id (S : ValuativeCommSq f) : S.Extension :=
  { R' := S.R, K' := S.K, mapR := RingHom.id S.R, mapK := RingHom.id S.K, comp_eq := rfl }

/-- The extended valuation ring of `Extension.id S` is `S.R`. -/
@[simp, grind =] theorem id_R' (S : ValuativeCommSq f) : (Extension.id S).R' = S.R := rfl

/-- The extended fraction field of `Extension.id S` is `S.K`. -/
@[simp, grind =] theorem id_K' (S : ValuativeCommSq f) : (Extension.id S).K' = S.K := rfl

/-- The valuation-ring homomorphism of `Extension.id S` is `RingHom.id S.R`. -/
@[simp, grind =] theorem id_mapR (S : ValuativeCommSq f) :
    (Extension.id S).mapR = RingHom.id S.R := rfl

/-- The fraction-field homomorphism of `Extension.id S` is `RingHom.id S.K`. -/
@[simp, grind =] theorem id_mapK (S : ValuativeCommSq f) :
    (Extension.id S).mapK = RingHom.id S.K := rfl

variable {S : ValuativeCommSq f}

/-- Every dominant valuation-ring extension has injective ring homomorphism `E.mapR`. -/
theorem mapR_injective (E : S.Extension) : Function.Injective E.mapR :=
  Function.Injective.of_comp (f := algebraMap E.R' E.K') <| by
    rw [← RingHom.coe_comp, E.comp_eq, RingHom.coe_comp]
    exact E.mapK.injective.comp (FaithfulSMul.algebraMap_injective S.R S.K)

/-- `Spec.map E.mapR` maps the closed point of `Spec (.of E.R')` to that of `Spec (.of S.R)`. -/
@[simp, grind =] theorem comap_closedPoint_mapR (E : S.Extension) :
    Spec.map (CommRingCat.ofHom E.mapR) (IsLocalRing.closedPoint E.R') =
      IsLocalRing.closedPoint S.R := IsLocalRing.comap_closedPoint E.mapR

/-- Pulling `S` back along `E : S.Extension` yields the extended square over `(E.R', E.K')`. -/
@[expose, implicit_reducible] noncomputable def toValuativeCommSq (E : S.Extension) :
    ValuativeCommSq f :=
  { R := E.R', K := E.K', i₁ := Spec.map (CommRingCat.ofHom E.mapK) ≫ S.i₁
    i₂ := Spec.map (CommRingCat.ofHom E.mapR) ≫ S.i₂
    commSq := ⟨by rw [Category.assoc, S.commSq.w, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← E.comp_eq, CommRingCat.ofHom_comp, Spec.map_comp_assoc]⟩ }

/-- The underlying valuation ring of `E.toValuativeCommSq` is `E.R'`. -/
@[simp, grind =] theorem toValuativeCommSq_R (E : S.Extension) : E.toValuativeCommSq.R = E.R' := rfl

/-- The fraction field of `E.toValuativeCommSq` is `E.K'`. -/
@[simp, grind =] theorem toValuativeCommSq_K (E : S.Extension) : E.toValuativeCommSq.K = E.K' := rfl

/-- The generic-point morphism of `E.toValuativeCommSq` pulls `S.i₁` back along `E.mapK`. -/
@[simp, grind =] theorem toValuativeCommSq_i₁ (E : S.Extension) :
    E.toValuativeCommSq.i₁ = Spec.map (CommRingCat.ofHom E.mapK) ≫ S.i₁ := rfl

/-- The base morphism of `E.toValuativeCommSq` pulls `S.i₂` back along `E.mapR`. -/
@[simp, grind =] theorem toValuativeCommSq_i₂ (E : S.Extension) :
    E.toValuativeCommSq.i₂ = Spec.map (CommRingCat.ofHom E.mapR) ≫ S.i₂ := rfl

/-- Pulling `S` back along `Extension.id S` recovers `S`. -/
@[simp, grind =] theorem id_toValuativeCommSq (S : ValuativeCommSq f) :
    (Extension.id S).toValuativeCommSq = S := by
  cases S; simp only [toValuativeCommSq, Extension.id, CommRingCat.ofHom_id, Spec.map_id,
    Category.id_comp]

/-- Composition of successive dominant local valuation-ring extensions. -/
@[expose, implicit_reducible] noncomputable def comp (E₁ : S.Extension)
    (E₂ : E₁.toValuativeCommSq.Extension) : S.Extension :=
  { R' := E₂.R', K' := E₂.K', mapR := E₂.mapR.comp E₁.mapR, mapK := E₂.mapK.comp E₁.mapK
    isLocalHomMapR :=
      @RingHom.isLocalHom_comp _ _ _ _ _ _ E₂.mapR E₁.mapR E₂.isLocalHomMapR E₁.isLocalHomMapR
    comp_eq := by
      ext x; have h₁ := RingHom.congr_fun E₁.comp_eq x
      have h₂ := RingHom.congr_fun E₂.comp_eq (E₁.mapR x)
      simp only [RingHom.comp_apply] at h₁ h₂ ⊢; exact h₂.trans (congrArg E₂.mapK h₁) }

/-- The extended valuation ring of `E₁.comp E₂` is `E₂.R'`. -/
@[simp, grind =] theorem comp_R' (E₁ : S.Extension) (E₂ : E₁.toValuativeCommSq.Extension) :
    (E₁.comp E₂).R' = E₂.R' := rfl

/-- The extended fraction field of `E₁.comp E₂` is `E₂.K'`. -/
@[simp, grind =] theorem comp_K' (E₁ : S.Extension) (E₂ : E₁.toValuativeCommSq.Extension) :
    (E₁.comp E₂).K' = E₂.K' := rfl

/-- The valuation-ring homomorphism of `E₁.comp E₂` is `E₂.mapR.comp E₁.mapR`. -/
@[simp, grind =] theorem comp_mapR (E₁ : S.Extension) (E₂ : E₁.toValuativeCommSq.Extension) :
    (E₁.comp E₂).mapR = E₂.mapR.comp E₁.mapR := rfl

/-- The fraction-field homomorphism of `E₁.comp E₂` is `E₂.mapK.comp E₁.mapK`. -/
@[simp, grind =] theorem comp_mapK (E₁ : S.Extension) (E₂ : E₁.toValuativeCommSq.Extension) :
    (E₁.comp E₂).mapK = E₂.mapK.comp E₁.mapK := rfl

/-- Pulling `S` back along `E₁.comp E₂` coincides with `E₂.toValuativeCommSq`. -/
@[simp, grind =] theorem comp_toValuativeCommSq (E₁ : S.Extension)
    (E₂ : E₁.toValuativeCommSq.Extension) :
    (E₁.comp E₂).toValuativeCommSq = E₂.toValuativeCommSq := by
  dsimp only [toValuativeCommSq, comp]; simp only [CommRingCat.ofHom_comp, Spec.map_comp_assoc]

/-- Associativity of composition of three successive dominant local valuation-ring extensions. -/
theorem comp_assoc (E₁ : S.Extension) (E₂ : E₁.toValuativeCommSq.Extension)
    (E₃ : E₂.toValuativeCommSq.Extension) :
    (E₁.comp E₂).comp { E₃ with } = E₁.comp (E₂.comp E₃) := by
  dsimp only [comp]; simp only [RingHom.comp_assoc]

end Extension

/-- `S : ValuativeCommSq f` admits a lift up to extension if some `E : S.Extension` lifts. -/
@[expose] def HasLiftUpToExtension (S : ValuativeCommSq f) : Prop :=
  ∃ E : S.Extension, E.toValuativeCommSq.commSq.HasLift

/-- Unfolding equation for `ValuativeCommSq.HasLiftUpToExtension`. -/
theorem hasLiftUpToExtension_def (S : ValuativeCommSq f) :
    S.HasLiftUpToExtension = ∃ E : S.Extension, E.toValuativeCommSq.commSq.HasLift := rfl

/-- `S` admits a lift up to extension iff some `E : S.Extension` induces a liftable square. -/
@[grind =] theorem hasLiftUpToExtension_iff (S : ValuativeCommSq f) :
    S.HasLiftUpToExtension ↔ ∃ E : S.Extension, E.toValuativeCommSq.commSq.HasLift := Iff.rfl

/-- Every valuative square admitting a lift admits a lift up to extension via `Extension.id S`. -/
theorem HasLiftUpToExtension.of_hasLift {S : ValuativeCommSq f} (hS : S.commSq.HasLift) :
    S.HasLiftUpToExtension := by
  obtain ⟨l, hl₁, hl₂⟩ := hS.exists_lift; exact ⟨Extension.id S, ⟨⟨⟨l,
    by dsimp [Extension.toValuativeCommSq, Extension.id]; simpa [CommRingCat.ofHom_id] using hl₁,
    by dsimp [Extension.toValuativeCommSq, Extension.id]; simpa [CommRingCat.ofHom_id] using hl₂⟩⟩⟩⟩

end Extensions

end ValuativeCommSq

/-! ### Valuative existence up to extension, permanence, uniqueness, and multi-way criteria -/

/-- Every `S : ValuativeCommSq f` admits a lift after some dominant extension `E : S.Extension`. -/
@[expose] def ValuativeCriterion.ExistenceUpToExtension : MorphismProperty Scheme.{u} :=
  fun _ _ f ↦ ∀ S : ValuativeCommSq f, S.HasLiftUpToExtension

/-- Unfolding equation for `ValuativeCriterion.ExistenceUpToExtension`. -/
theorem ValuativeCriterion.existenceUpToExtension_def :
    ValuativeCriterion.ExistenceUpToExtension.{u} =
      fun _ _ f ↦ ∀ S : ValuativeCommSq f, S.HasLiftUpToExtension := rfl

/-- `f` satisfies valuative existence up to extension iff every `S : ValuativeCommSq f` does. -/
@[grind =] theorem ValuativeCriterion.existenceUpToExtension_iff {X Y : Scheme.{u}}
    (f : X ⟶ Y) :
    ValuativeCriterion.ExistenceUpToExtension f ↔ ∀ S : ValuativeCommSq f, S.HasLiftUpToExtension :=
  Iff.rfl

namespace ValuativeCriterion.ExistenceUpToExtension

variable {X Y Z : Scheme.{u}}

/-- Every isomorphism of schemes satisfies valuative existence up to extension. -/
theorem of_isIso (f : X ⟶ Y) [IsIso f] : ValuativeCriterion.ExistenceUpToExtension f := fun S ↦
  .of_hasLift ⟨⟨⟨S.i₂ ≫ inv f, by simp [← S.commSq.w_assoc], by simp⟩⟩⟩

/-- `ValuativeCriterion.ExistenceUpToExtension` contains all identity morphisms of schemes. -/
instance instContainsIdentities :
    ValuativeCriterion.ExistenceUpToExtension.{u}.ContainsIdentities := ⟨fun X ↦ of_isIso (𝟙 X)⟩

/-- `ValuativeCriterion.ExistenceUpToExtension` is closed under composition of scheme morphisms. -/
instance instIsStableUnderComposition :
    ValuativeCriterion.ExistenceUpToExtension.{u}.IsStableUnderComposition where
  comp_mem {X Y Z} f g hf hg S := by
    obtain ⟨E₁, hLift₁⟩ := hg (S.precomp f); obtain ⟨l₁, hl₁, hl₂⟩ := hLift₁.exists_lift
    dsimp only [ValuativeCommSq.Extension.toValuativeCommSq, ValuativeCommSq.precomp] at hl₁ hl₂
    let S₂ : ValuativeCommSq f :=
      { R := E₁.R', K := E₁.K', i₁ := Spec.map (CommRingCat.ofHom E₁.mapK) ≫ S.i₁, i₂ := l₁
        commSq := ⟨(Category.assoc _ S.i₁ f).trans hl₁.symm⟩ }
    obtain ⟨E₂, hLift₂⟩ := hf S₂; obtain ⟨l₂, hl₂_left, hl₂_right⟩ := hLift₂.exists_lift
    dsimp only [ValuativeCommSq.Extension.toValuativeCommSq, S₂] at hl₂_left hl₂_right
    let E₁' : S.Extension := { E₁ with }; let E₂' : E₁'.toValuativeCommSq.Extension := { E₂ with }
    refine ⟨E₁'.comp E₂', ⟨⟨⟨l₂, ?_, ?_⟩⟩⟩⟩ <;>
      dsimp only [ValuativeCommSq.Extension.toValuativeCommSq, ValuativeCommSq.Extension.comp,
        E₁', E₂']
    · rw [hl₂_left, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    · rw [← Category.assoc, hl₂_right, Category.assoc, hl₂, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp]

/-- `ValuativeCriterion.ExistenceUpToExtension` is a multiplicative morphism property of schemes. -/
instance instIsMultiplicative : ValuativeCriterion.ExistenceUpToExtension.{u}.IsMultiplicative := ⟨⟩

/-- `ValuativeCriterion.ExistenceUpToExtension` respects isomorphisms in `Scheme`. -/
instance instRespectsIso : ValuativeCriterion.ExistenceUpToExtension.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ of_isIso f

/-- `ValuativeCriterion.ExistenceUpToExtension` is stable under arbitrary base change. -/
instance instIsStableUnderBaseChange :
    ValuativeCriterion.ExistenceUpToExtension.{u}.IsStableUnderBaseChange where
  of_isPullback {Y' X X' Y} {Y'_to_Y f X'_to_X f'} hP hf S := by
    obtain ⟨E, hLift⟩ := hf (S.ofIsPullback hP); obtain ⟨l₀, hl₁, hl₂⟩ := hLift.exists_lift
    dsimp only [ValuativeCommSq.Extension.toValuativeCommSq,
      ValuativeCommSq.ofIsPullback] at hl₁ hl₂
    let E' : S.Extension := { E with }
    refine ⟨E', ⟨⟨⟨hP.lift l₀ (Spec.map (CommRingCat.ofHom E'.mapR) ≫ S.i₂)
      (hl₂.trans (Category.assoc _ _ _).symm), hP.hom_ext ?_ ?_, hP.lift_snd _ _ _⟩⟩⟩⟩ <;>
      dsimp only [ValuativeCommSq.Extension.toValuativeCommSq, E']
    · rw [Category.assoc, hP.lift_fst, hl₁, Category.assoc]
    · rw [Category.assoc, hP.lift_snd, Category.assoc, S.commSq.w, ← Spec.map_comp_assoc,
        ← CommRingCat.ofHom_comp, E.comp_eq, CommRingCat.ofHom_comp, Spec.map_comp_assoc]

/-- Every morphism satisfying valuative existence up to extension induces a `SpecializingMap`. -/
theorem specializingMap {f : X ⟶ Y} (hf : ValuativeCriterion.ExistenceUpToExtension f) :
    SpecializingMap f := fun x' y h ↦ by
  let stalkToRes : Y.presheaf.stalk y ⟶ X.residueField x' :=
    Y.presheaf.stalkSpecializes h ≫ f.stalkMap x' ≫ X.residue x'
  obtain ⟨A, hA, _⟩ := IsLocalRing.exists_factor_valuationRing stalkToRes.hom
  let stalkToA : Y.presheaf.stalk y ⟶ .of A := CommRingCat.ofHom (stalkToRes.hom.codRestrict _ hA)
  have w : X.fromSpecResidueField x' ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap A (X.residueField x'))) ≫
        Spec.map stalkToA ≫ Y.fromSpecStalk y := by
    rw [Scheme.fromSpecResidueField, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h]; simp_rw [← Spec.map_comp_assoc]; rfl
  let S₀ : ValuativeCommSq f :=
    { R := A, K := X.residueField x', i₁ := X.fromSpecResidueField x'
      i₂ := Spec.map stalkToA ≫ Y.fromSpecStalk y, commSq := ⟨w⟩ }
  obtain ⟨E, hLift⟩ := hf S₀; obtain ⟨l, hl₁, hl₂⟩ := hLift.exists_lift
  dsimp only [ValuativeCommSq.Extension.toValuativeCommSq, S₀] at hl₁ hl₂
  have hA' : Spec.map stalkToA (IsLocalRing.closedPoint A) =
      IsLocalRing.closedPoint (Y.presheaf.stalk y) :=
    IsLocalRing.comap_closedPoint (S := A) (stalkToRes.hom.codRestrict A.toSubring hA)
  let x₀ : Spec (.of E.R') := IsLocalRing.closedPoint E.R'
  let η₀ : Spec (.of E.K') := IsLocalRing.closedPoint E.K'
  refine ⟨l x₀, ?_, ?_⟩
  · have hspec : l (Spec.map (CommRingCat.ofHom (algebraMap E.R' E.K')) η₀) ⤳ l x₀ :=
      (IsLocalRing.specializes_closedPoint _).map l.continuous
    have hx' : (Spec.map (CommRingCat.ofHom (algebraMap E.R' E.K')) ≫ l) η₀ = x' := by
      rw [hl₁, Scheme.Hom.comp_apply, X.fromSpecResidueField_apply]
    rwa [← Scheme.Hom.comp_apply, hx'] at hspec
  · have hy : (l ≫ f) x₀ = y := by
      rw [hl₂, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, E.comap_closedPoint_mapR, hA',
        Y.fromSpecStalk_closedPoint]
    simpa only [Scheme.Hom.comp_apply] using hy

/-- Standard valuative existence implies valuative existence up to extension. -/
theorem of_existence {f : X ⟶ Y} (hf : ValuativeCriterion.Existence f) :
    ValuativeCriterion.ExistenceUpToExtension f := fun S ↦ .of_hasLift (hf S)

/-- Valuative existence up to extension collapses to standard valuative existence. -/
theorem to_existence {f : X ⟶ Y} (hf : ValuativeCriterion.ExistenceUpToExtension f) :
    ValuativeCriterion.Existence f := by
  rw [ValuativeCriterion.Existence.eq]
  exact fun _ _ _ _ _ hP ↦ specializingMap (MorphismProperty.of_isPullback hP.flip hf)

/-- Every universally closed morphism satisfies valuative existence up to extension. -/
theorem of_universallyClosed (f : X ⟶ Y) [UniversallyClosed f] :
    ValuativeCriterion.ExistenceUpToExtension f := by
  have huc : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at huc; exact of_existence huc.1

/-- Every proper morphism satisfies valuative existence up to extension. -/
theorem of_isProper (f : X ⟶ Y) [IsProper f] : ValuativeCriterion.ExistenceUpToExtension f :=
  of_universallyClosed f

/-- Separated cancellation for `ValuativeCriterion.ExistenceUpToExtension`. -/
theorem of_comp_of_isSeparated (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : ValuativeCriterion.ExistenceUpToExtension (f ≫ g)) [IsSeparated g] :
    ValuativeCriterion.ExistenceUpToExtension f := by
  have hsnd := MorphismProperty.pullback_snd (f ≫ g) g hfg
  have hcomp := MorphismProperty.comp_mem _ (f.graphOver g) _ (of_isProper (f.graphOver g)) hsnd
  rwa [f.graphOver_snd g] at hcomp

/-- `ValuativeCriterion.ExistenceUpToExtension` cancels on the left against `@IsSeparated`. -/
instance instHasOfPostcompPropertyIsSeparated : MorphismProperty.HasOfPostcompProperty
    ValuativeCriterion.ExistenceUpToExtension.{u} @IsSeparated :=
  ⟨fun f g _ hfg ↦ of_comp_of_isSeparated f g hfg⟩

end ValuativeCriterion.ExistenceUpToExtension

section EquivalenceAndPermanence

variable {X Y : Scheme.{u}}

/-- Equivalence of `ExistenceUpToExtension` and `ValuativeCriterion.Existence`. -/
theorem ValuativeCriterion.existenceUpToExtension_iff_existence {f : X ⟶ Y} :
    ValuativeCriterion.ExistenceUpToExtension f ↔ ValuativeCriterion.Existence f :=
  ⟨ValuativeCriterion.ExistenceUpToExtension.to_existence,
    ValuativeCriterion.ExistenceUpToExtension.of_existence⟩

/-- Equality of `ValuativeCriterion.ExistenceUpToExtension` and `ValuativeCriterion.Existence`. -/
theorem ValuativeCriterion.existenceUpToExtension_eq_existence :
    ValuativeCriterion.ExistenceUpToExtension.{u} = ValuativeCriterion.Existence.{u} := by
  ext X Y f; exact ValuativeCriterion.existenceUpToExtension_iff_existence

/-- Equivalence of `ValuativeCriterion.ExistenceUpToExtension f` with universal specialization. -/
theorem ValuativeCriterion.existenceUpToExtension_iff_universally_specializingMap {f : X ⟶ Y} :
    ValuativeCriterion.ExistenceUpToExtension f ↔ (topologically @SpecializingMap).universally f :=
  by rw [ValuativeCriterion.existenceUpToExtension_iff_existence, ValuativeCriterion.Existence.eq]

/-- Equality of `ValuativeCriterion.ExistenceUpToExtension` and universal specialization. -/
theorem ValuativeCriterion.existenceUpToExtension_eq_universally_specializingMap :
    ValuativeCriterion.ExistenceUpToExtension.{u} = (topologically @SpecializingMap).universally :=
  by rw [ValuativeCriterion.existenceUpToExtension_eq_existence, ValuativeCriterion.Existence.eq]

/-- `List.TFAE` between `ExistenceUpToExtension`, `Existence`, and universal specialization. -/
theorem ValuativeCriterion.tfae_existenceUpToExtension (f : X ⟶ Y) :
    List.TFAE [ValuativeCriterion.ExistenceUpToExtension f, ValuativeCriterion.Existence f,
      (topologically @SpecializingMap).universally f] := by
  tfae_have 1 ↔ 2 := ValuativeCriterion.existenceUpToExtension_iff_existence
  tfae_have 1 ↔ 3 := ValuativeCriterion.existenceUpToExtension_iff_universally_specializingMap
  tfae_finish

end EquivalenceAndPermanence

namespace ValuativeCommSq.Extension

section ExtendedLiftUniqueness

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {S : ValuativeCommSq f}

/-- Any lift structure `l` of `S` pulls back along `E.mapR` to `E.toValuativeCommSq`. -/
@[expose] noncomputable def liftStructOfLift (E : S.Extension) (l : S.commSq.LiftStruct) :
    E.toValuativeCommSq.commSq.LiftStruct :=
  { l := Spec.map (CommRingCat.ofHom E.mapR) ≫ l.l
    fac_left := by dsimp only [toValuativeCommSq]; rw [← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, E.comp_eq, CommRingCat.ofHom_comp, Spec.map_comp_assoc, l.fac_left]
    fac_right := by dsimp only [toValuativeCommSq]; rw [Category.assoc, l.fac_right] }

/-- The underlying morphism of `E.liftStructOfLift l` is
`Spec.map (CommRingCat.ofHom E.mapR) ≫ l.l`. -/
@[simp, grind =] theorem liftStructOfLift_l (E : S.Extension) (l : S.commSq.LiftStruct) :
    (E.liftStructOfLift l).l = Spec.map (CommRingCat.ofHom E.mapR) ≫ l.l := rfl

/-- When `f : X ⟶ Y` is separated, `E.toValuativeCommSq.commSq.LiftStruct` is a subsingleton. -/
instance instSubsingletonLiftStruct [IsSeparated f] (E : S.Extension) :
    Subsingleton E.toValuativeCommSq.commSq.LiftStruct :=
  IsSeparated.valuativeCriterion f E.toValuativeCommSq

/-- For separated `f` and lift `l`, every lift of `E.toValuativeCommSq` factors via `E.mapR`. -/
theorem liftStruct_l_eq_specMap_comp [IsSeparated f] (E : S.Extension)
    (l : S.commSq.LiftStruct) (l' : E.toValuativeCommSq.commSq.LiftStruct) :
    l'.l = Spec.map (CommRingCat.ofHom E.mapR) ≫ l.l :=
  congrArg CommSq.LiftStruct.l (Subsingleton.elim l' (E.liftStructOfLift l))

/-- Unpacked uniqueness formula over a separated morphism `f` for extended valuative lifts. -/
theorem eq_specMap_comp_of_lift [IsSeparated f] (E : S.Extension) {l : Spec (.of S.R) ⟶ X}
    (hl₁ : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ l = S.i₁) (hl₂ : l ≫ f = S.i₂)
    {l' : Spec (.of E.R') ⟶ X}
    (hl'₁ : Spec.map (CommRingCat.ofHom (algebraMap E.R' E.K')) ≫ l' =
      Spec.map (CommRingCat.ofHom E.mapK) ≫ S.i₁)
    (hl'₂ : l' ≫ f = Spec.map (CommRingCat.ofHom E.mapR) ≫ S.i₂) :
    l' = Spec.map (CommRingCat.ofHom E.mapR) ≫ l :=
  E.liftStruct_l_eq_specMap_comp ⟨l, hl₁, hl₂⟩ ⟨l', hl'₁, hl'₂⟩

/-- When `f : X ⟶ Y` is proper, `Unique E.toValuativeCommSq.commSq.LiftStruct` is nonempty. -/
theorem nonempty_unique_liftStruct [IsProper f] (E : S.Extension) :
    Nonempty (Unique E.toValuativeCommSq.commSq.LiftStruct) := by
  have hp : IsProper f := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp; exact hp.1.1.1 E.toValuativeCommSq

/-- When `f : X ⟶ Y` is proper, `E.toValuativeCommSq` admits a unique lift `Spec (.of E.R') ⟶ X`. -/
theorem existsUnique_lift [IsProper f] (E : S.Extension) :
    ∃! l : Spec (.of E.R') ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap E.R' E.K')) ≫ l =
        Spec.map (CommRingCat.ofHom E.mapK) ≫ S.i₁ ∧
      l ≫ f = Spec.map (CommRingCat.ofHom E.mapR) ≫ S.i₂ := by
  obtain ⟨u⟩ := E.nonempty_unique_liftStruct
  exact ⟨u.default.l, ⟨u.default.fac_left, u.default.fac_right⟩,
    fun l' ⟨hl'₁, hl'₂⟩ ↦ congrArg CommSq.LiftStruct.l (u.uniq ⟨l', hl'₁, hl'₂⟩)⟩

end ExtendedLiftUniqueness

end ValuativeCommSq.Extension

section MultiWayValuativeTFAE

variable {X Y : Scheme.{u}}

/-- Multi-way `List.TFAE` characterization of separated morphisms `f : X ⟶ Y`. -/
theorem tfae_isSeparated (f : X ⟶ Y) :
    List.TFAE [IsSeparated f, IsClosedImmersion (pullback.diagonal f),
      IsPreimmersion (pullback.diagonal f) ∧ IsClosed (Set.range (pullback.diagonal f)),
      QuasiSeparated f ∧ ValuativeCriterion.Uniqueness f] := by
  tfae_have 1 ↔ 2 := isSeparated_iff f
  tfae_have 2 ↔ 3 := IsClosedImmersion.iff_isPreimmersion
  tfae_have 1 ↔ 4 := by rw [IsSeparated.eq_valuativeCriterion]; exact and_comm
  tfae_finish

/-- Multi-way `List.TFAE` characterization of universally closed morphisms `f : X ⟶ Y`. -/
theorem tfae_universallyClosed (f : X ⟶ Y) :
    List.TFAE [UniversallyClosed f, QuasiCompact f ∧ (topologically @SpecializingMap).universally f,
      QuasiCompact f ∧ ValuativeCriterion.Existence f,
      QuasiCompact f ∧ ValuativeCriterion.ExistenceUpToExtension f] := by
  tfae_have 1 ↔ 2 := by rw [universallyClosed_eq_universallySpecializing]; exact and_comm
  tfae_have 1 ↔ 3 := by rw [UniversallyClosed.eq_valuativeCriterion]; exact and_comm
  tfae_have 3 ↔ 4 := by rw [ValuativeCriterion.existenceUpToExtension_iff_existence]
  tfae_finish

/-- Multi-way `List.TFAE` characterization of proper morphisms `f : X ⟶ Y`. -/
theorem tfae_isProper (f : X ⟶ Y) :
    List.TFAE [IsProper f, IsSeparated f ∧ UniversallyClosed f ∧ LocallyOfFiniteType f,
      QuasiCompact f ∧ QuasiSeparated f ∧ LocallyOfFiniteType f ∧ ValuativeCriterion f,
      QuasiCompact f ∧ QuasiSeparated f ∧ LocallyOfFiniteType f ∧
        ValuativeCriterion.Uniqueness f ∧ ValuativeCriterion.Existence f,
      QuasiCompact f ∧ QuasiSeparated f ∧ LocallyOfFiniteType f ∧
        ValuativeCriterion.Uniqueness f ∧ ValuativeCriterion.ExistenceUpToExtension f] := by
  tfae_have 1 ↔ 2 := isProper_iff f
  tfae_have 1 ↔ 3 := by
    rw [IsProper.eq_valuativeCriterion]
    change ((ValuativeCriterion f ∧ QuasiCompact f) ∧ QuasiSeparated f) ∧ LocallyOfFiniteType f ↔ _
    tauto
  tfae_have 3 ↔ 4 := by rw [ValuativeCriterion.iff]; tauto
  tfae_have 4 ↔ 5 := by rw [ValuativeCriterion.existenceUpToExtension_iff_existence]
  tfae_finish

end MultiWayValuativeTFAE

/-! ### Relative affine line, zero section, and non-surjective valuation-extension witnesses -/

section RelativeAffineLine

variable (R : Type u) [CommRing R]

/-- The relative affine line projection `π_R : Spec (Polynomial R) ⟶ Spec R` over `R`. -/
@[expose] noncomputable def specPolynomialπ : Spec (.of (Polynomial R)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

/-- Unfolding equation for `specPolynomialπ`. -/
theorem specPolynomialπ_def : specPolynomialπ R = Spec.map (CommRingCat.ofHom Polynomial.C) := rfl

/-- `specPolynomialπ R` is an affine morphism of schemes. -/
scoped instance instIsAffineHomSpecPolynomialπ : IsAffineHom (specPolynomialπ R) := by
  rw [specPolynomialπ_def]; infer_instance

/-- `specPolynomialπ R` is separated. -/
scoped instance instIsSeparatedSpecPolynomialπ : IsSeparated (specPolynomialπ R) := by
  rw [specPolynomialπ_def]; infer_instance

/-- `specPolynomialπ R` is quasi-compact. -/
scoped instance instQuasiCompactSpecPolynomialπ : QuasiCompact (specPolynomialπ R) := by
  rw [specPolynomialπ_def]; infer_instance

/-- `specPolynomialπ R` is locally of finite presentation (and hence locally of finite type). -/
scoped instance instLocallyOfFinitePresentationSpecPolynomialπ :
    LocallyOfFinitePresentation (specPolynomialπ R) := by
  rw [specPolynomialπ_def, LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom,
    ← Polynomial.algebraMap_eq, RingHom.finitePresentation_algebraMap]; infer_instance

private theorem not_surjective_polynomial_C [Nontrivial R] :
    ¬ Function.Surjective (Polynomial.C : R →+* Polynomial R) := fun hsurj ↦ by
  obtain ⟨c, hc⟩ := hsurj Polynomial.X
  have h0 := congrArg (Polynomial.eval 0) hc; have h1 := congrArg (Polynomial.eval 1) hc
  simp only [Polynomial.eval_C, Polynomial.eval_X] at h0 h1; exact zero_ne_one (h0.symm.trans h1)

private theorem not_isIntegral_polynomial_C [Nontrivial R] :
    ¬ (Polynomial.C : R →+* Polynomial R).IsIntegral := fun hint ↦ by
  obtain ⟨p, hpmonic, hpeval⟩ := hint Polynomial.X
  rw [Polynomial.eval₂_C_X] at hpeval; exact hpmonic.ne_zero hpeval

/-- Over any nontrivial commutative ring `R`, `specPolynomialπ R` is not an isomorphism. -/
theorem not_isIso_specPolynomialπ [Nontrivial R] : ¬ IsIso (specPolynomialπ R) := by
  rw [specPolynomialπ_def]; exact fun hIso ↦ not_surjective_polynomial_C R
    ((isIso_SpecMap_iff (f := CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))).mp hIso).2

/-- Over any nontrivial ring `R`, `specPolynomialπ R` is not proper (`IsProper.SpecMap_iff`). -/
theorem not_isProper_specPolynomialπ [Nontrivial R] : ¬ IsProper (specPolynomialπ R) := by
  rw [specPolynomialπ_def, IsProper.SpecMap_iff, CommRingCat.hom_ofHom]
  exact fun hfin ↦ not_isIntegral_polynomial_C R hfin.to_isIntegral

/-- Over any nontrivial commutative ring `R`, `specPolynomialπ R` is not finite. -/
theorem not_isFinite_specPolynomialπ [Nontrivial R] : ¬ IsFinite (specPolynomialπ R) := by
  rw [IsFinite.iff_isProper_and_isAffineHom]; exact fun h ↦ not_isProper_specPolynomialπ R h.1

/-- Over any nontrivial commutative ring `R`, `specPolynomialπ R` is not universally closed. -/
theorem not_universallyClosed_specPolynomialπ [Nontrivial R] :
    ¬ UniversallyClosed (specPolynomialπ R) := fun huc ↦
  not_isProper_specPolynomialπ R ((isProper_iff _).mpr ⟨inferInstance, huc, inferInstance⟩)

/-- Over any nontrivial ring `R`, `specPolynomialπ R` fails `ValuativeCriterion.Existence`. -/
theorem not_valuativeCriterion_existence_specPolynomialπ [Nontrivial R] :
    ¬ ValuativeCriterion.Existence (specPolynomialπ R) := fun hex ↦
  not_universallyClosed_specPolynomialπ R (UniversallyClosed.of_valuativeCriterion _ hex)

/-- Over any nontrivial ring `R`, `specPolynomialπ R` fails `ExistenceUpToExtension`. -/
theorem not_existenceUpToExtension_specPolynomialπ [Nontrivial R] :
    ¬ ValuativeCriterion.ExistenceUpToExtension (specPolynomialπ R) := by
  rw [ValuativeCriterion.existenceUpToExtension_iff_existence]
  exact not_valuativeCriterion_existence_specPolynomialπ R

/-- The zero section `σ_{0, R} : Spec R ⟶ Spec (Polynomial R)` induced by evaluation at `0`. -/
@[expose] noncomputable def specPolynomialZeroSection : Spec (.of R) ⟶ Spec (.of (Polynomial R)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

/-- Unfolding equation for `specPolynomialZeroSection`. -/
theorem specPolynomialZeroSection_def :
    specPolynomialZeroSection R = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) := rfl

/-- The zero section `specPolynomialZeroSection R` is a section of `specPolynomialπ R`. -/
@[reassoc (attr := simp)] theorem specPolynomialZeroSection_comp_specPolynomialπ :
    specPolynomialZeroSection R ≫ specPolynomialπ R = 𝟙 (Spec (.of R)) := by
  rw [specPolynomialZeroSection_def, specPolynomialπ_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (Polynomial.evalRingHom (0 : R)).comp Polynomial.C = RingHom.id R by ext; simp,
    CommRingCat.ofHom_id, Spec.map_id]

/-- For every commutative ring `R`, `specPolynomialZeroSection R` is a closed immersion. -/
scoped instance instIsClosedImmersionSpecPolynomialZeroSection :
    IsClosedImmersion (specPolynomialZeroSection R) := by
  rw [specPolynomialZeroSection_def]
  exact IsClosedImmersion.spec_of_surjective _ fun r ↦ ⟨Polynomial.C r, Polynomial.eval_C⟩

/-- For every commutative ring `R`, `specPolynomialZeroSection R` is proper. -/
theorem isProper_specPolynomialZeroSection : IsProper (specPolynomialZeroSection R) := inferInstance

/-- `specPolynomialZeroSection R` satisfies `ValuativeCriterion.ExistenceUpToExtension`. -/
theorem existenceUpToExtension_specPolynomialZeroSection :
    ValuativeCriterion.ExistenceUpToExtension (specPolynomialZeroSection R) :=
  ValuativeCriterion.ExistenceUpToExtension.of_isProper (specPolynomialZeroSection R)

/-- Over any nontrivial ring `R`, `specPolynomialZeroSection R` is not an isomorphism. -/
theorem not_isIso_specPolynomialZeroSection [Nontrivial R] :
    ¬ IsIso (specPolynomialZeroSection R) := by
  rw [specPolynomialZeroSection_def]; intro hIso; exact Polynomial.X_ne_zero
    (((isIso_SpecMap_iff (f := CommRingCat.ofHom (Polynomial.evalRingHom (0 : R)))).mp hIso).1
      (by simp))

/-- Nontrivial positive witness for `ValuativeCriterion.ExistenceUpToExtension`. -/
theorem exists_nontrivial_existenceUpToExtension_not_isIso :
    ∃ (X Y : Scheme.{0}) (_ : Nontrivial X) (f : X ⟶ Y),
      ¬ IsIso f ∧ ValuativeCriterion.ExistenceUpToExtension f :=
  ⟨Spec (.of (Polynomial ℤ)), Spec (.of (Polynomial (Polynomial ℤ))),
    Scheme.nontrivial_spec_polynomial ℤ, specPolynomialZeroSection (Polynomial ℤ),
    not_isIso_specPolynomialZeroSection (Polynomial ℤ),
    existenceUpToExtension_specPolynomialZeroSection (Polynomial ℤ)⟩

/-- Nontrivial negative witness for `ValuativeCriterion.ExistenceUpToExtension`. -/
theorem exists_nontrivial_not_existenceUpToExtension :
    ∃ (X Y : Scheme.{0}) (_ : Nontrivial X) (f : X ⟶ Y),
      IsSeparated f ∧ QuasiCompact f ∧ LocallyOfFinitePresentation f ∧
        ¬ ValuativeCriterion.ExistenceUpToExtension f :=
  ⟨Spec (.of (Polynomial ℤ)), Spec (.of ℤ), Scheme.nontrivial_spec_polynomial ℤ,
    specPolynomialπ ℤ, inferInstance, inferInstance, inferInstance,
    not_existenceUpToExtension_specPolynomialπ ℤ⟩

end RelativeAffineLine

section QuadraticValuationExtensionWitness

variable (k : Type u) [Field k]

/-- For any field `k`, `Ideal.span {Polynomial.X}` in `Polynomial k` is prime. -/
scoped instance instIsPrimeSpanPolynomialX :
    (Ideal.span ({Polynomial.X} : Set (Polynomial k))).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

/-- The discrete valuation ring `k[X]_{(X)}` localized at `Ideal.span {Polynomial.X}`. -/
abbrev PolynomialLocAtX : Type u :=
  Localization.AtPrime (Ideal.span ({Polynomial.X} : Set (Polynomial k)))

variable {k} in
private theorem mem_span_polynomial_X_iff (p : Polynomial k) :
    p ∈ Ideal.span ({Polynomial.X} : Set (Polynomial k)) ↔ p.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]

/-- The DVR `Localization.AtPrime (Ideal.span {Polynomial.X})` over `k` is not a field. -/
theorem not_isField_localization_span_polynomial_X : ¬ IsField (PolynomialLocAtX k) := fun hF ↦ by
  let P : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  have hne : algebraMap (Polynomial k) (PolynomialLocAtX k) Polynomial.X ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (R := k) <| IsLocalization.injective (PolynomialLocAtX k)
      P.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hne
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff (PolynomialLocAtX k) P Polynomial.X).mp
    (.of_mul_eq_one u hu)) ((mem_span_polynomial_X_iff Polynomial.X).mpr Polynomial.coeff_X_zero)

private noncomputable def polySqSubst : Polynomial k →+* Polynomial k :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

variable {k} in
private theorem coeff_two_mul_polySqSubst (p : Polynomial k) (n : ℕ) :
    (polySqSubst k p).coeff (2 * n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m a =>
    simp only [polySqSubst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    have hEq : (2 * n = 2 * m) ↔ m = n := by omega
    by_cases h : m = n <;> simp [h, hEq]

variable {k} in
private theorem coeff_two_mul_add_one_polySqSubst (p : Polynomial k) (n : ℕ) :
    (polySqSubst k p).coeff (2 * n + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m a =>
    simp only [polySqSubst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : 2 * n + 1 ≠ 2 * m := by omega
    simp [hne]

private theorem span_polynomial_X_eq_comap_polySqSubst :
    Ideal.span ({Polynomial.X} : Set (Polynomial k)) =
      Ideal.comap (polySqSubst k) (Ideal.span {Polynomial.X}) := by
  ext p; simp only [Ideal.mem_comap, mem_span_polynomial_X_iff]
  rw [← coeff_two_mul_polySqSubst p 0, Nat.mul_zero]

/-- Local valuation-ring endomorphism on `PolynomialLocAtX k` induced by `p(X) ↦ p(X^2)`. -/
noncomputable def polynomialLocSqSubstRingHom : PolynomialLocAtX k →+* PolynomialLocAtX k :=
  Localization.localRingHom _ _ (polySqSubst k) (span_polynomial_X_eq_comap_polySqSubst k)

/-- On `Polynomial k`, `polynomialLocSqSubstRingHom k` acts by substituting `X ↦ X ^ 2`. -/
@[simp, grind =] theorem polynomialLocSqSubstRingHom_algebraMap (p : Polynomial k) :
    polynomialLocSqSubstRingHom k (algebraMap (Polynomial k) (PolynomialLocAtX k) p) =
      algebraMap (Polynomial k) (PolynomialLocAtX k)
        (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2) p) :=
  Localization.localRingHom_to_map _ _ (polySqSubst k) (span_polynomial_X_eq_comap_polySqSubst k) p

/-- `polynomialLocSqSubstRingHom k` is a local ring homomorphism on `k[X]_{(X)}`. -/
scoped instance instIsLocalHomPolynomialLocSqSubstRingHom :
    IsLocalHom (polynomialLocSqSubstRingHom k) :=
  Localization.isLocalHom_localRingHom _ _ (polySqSubst k)
    (span_polynomial_X_eq_comap_polySqSubst k)

/-- `polynomialLocSqSubstRingHom k` is injective on `k[X]_{(X)}`. -/
theorem polynomialLocSqSubstRingHom_injective :
    Function.Injective (polynomialLocSqSubstRingHom k) := by
  let P : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  rw [injective_iff_map_eq_zero]; intro z hz
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj P.primeCompl z
  have hmap := congrArg (polynomialLocSqSubstRingHom k) hps
  rw [map_mul, hz, zero_mul, polynomialLocSqSubstRingHom_algebraMap] at hmap
  have hp0 : polySqSubst k p = 0 := IsLocalization.injective (PolynomialLocAtX k)
    P.primeCompl_le_nonZeroDivisors ((map_zero _).trans hmap).symm
  have hp : p = 0 := by
    ext n; simpa [coeff_two_mul_polySqSubst] using congrArg (fun q ↦ q.coeff (2 * n)) hp0
  exact (mul_eq_zero.mp (by simpa [hp] using hps)).resolve_right
    (IsLocalization.map_units (PolynomialLocAtX k) s).ne_zero

/-- `polynomialLocSqSubstRingHom k` is not surjective on `k[X]_{(X)}`. -/
theorem not_surjective_polynomialLocSqSubstRingHom :
    ¬ Function.Surjective (polynomialLocSqSubstRingHom k) := fun hsurj ↦ by
  let P : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  obtain ⟨z, hz⟩ := hsurj (algebraMap (Polynomial k) (PolynomialLocAtX k) Polynomial.X)
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj P.primeCompl z
  have hmap := congrArg (polynomialLocSqSubstRingHom k) hps
  rw [map_mul, hz, polynomialLocSqSubstRingHom_algebraMap,
    polynomialLocSqSubstRingHom_algebraMap, ← map_mul] at hmap
  have hpoly : Polynomial.X * polySqSubst k s = polySqSubst k p :=
    IsLocalization.injective (PolynomialLocAtX k) P.primeCompl_le_nonZeroDivisors hmap
  have hc1 := congrArg (fun q ↦ q.coeff 1) hpoly
  have hodd : (polySqSubst k p).coeff 1 = 0 := by simpa using coeff_two_mul_add_one_polySqSubst p 0
  have hc0 : (polySqSubst k (s : Polynomial k)).coeff 0 = (s : Polynomial k).coeff 0 := by
    simpa using coeff_two_mul_polySqSubst (s : Polynomial k) 0
  rw [Polynomial.coeff_X_mul, hodd, hc0] at hc1
  exact s.2 ((mem_span_polynomial_X_iff (s : Polynomial k)).mpr hc1)

/-- Fraction-field endomorphism induced by `polynomialLocSqSubstRingHom k`. -/
noncomputable def polynomialLocSqSubstMapK :
    FractionRing (PolynomialLocAtX k) →+* FractionRing (PolynomialLocAtX k) :=
  IsLocalization.map _ (polynomialLocSqSubstRingHom k)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (polynomialLocSqSubstRingHom_injective k))

/-- Canonical valuative square over `specPolynomialπ k` based at `PolynomialLocAtX k`. -/
@[expose, implicit_reducible] noncomputable def polynomialLocValuativeSq :
    ValuativeCommSq (specPolynomialπ k) :=
  { R := PolynomialLocAtX k, K := FractionRing (PolynomialLocAtX k)
    i₁ := Spec.map (CommRingCat.ofHom
      ((algebraMap (PolynomialLocAtX k) (FractionRing (PolynomialLocAtX k))).comp
        (algebraMap (Polynomial k) (PolynomialLocAtX k))))
    i₂ := Spec.map (CommRingCat.ofHom
      ((algebraMap (Polynomial k) (PolynomialLocAtX k)).comp Polynomial.C))
    commSq := ⟨by rw [specPolynomialπ_def, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc]⟩ }

/-- The underlying valuation ring of `polynomialLocValuativeSq k` is `PolynomialLocAtX k`. -/
@[simp, grind =] theorem polynomialLocValuativeSq_R :
    (polynomialLocValuativeSq k).R = PolynomialLocAtX k := rfl

/-- The fraction field of `polynomialLocValuativeSq k` is `FractionRing (PolynomialLocAtX k)`. -/
@[simp, grind =] theorem polynomialLocValuativeSq_K :
    (polynomialLocValuativeSq k).K = FractionRing (PolynomialLocAtX k) := rfl

/-- The generic-point morphism of `polynomialLocValuativeSq k`. -/
@[simp, grind =] theorem polynomialLocValuativeSq_i₁ :
    (polynomialLocValuativeSq k).i₁ = Spec.map (CommRingCat.ofHom
      ((algebraMap (PolynomialLocAtX k) (FractionRing (PolynomialLocAtX k))).comp
        (algebraMap (Polynomial k) (PolynomialLocAtX k)))) := rfl

/-- The base morphism of `polynomialLocValuativeSq k`. -/
@[simp, grind =] theorem polynomialLocValuativeSq_i₂ :
    (polynomialLocValuativeSq k).i₂ = Spec.map (CommRingCat.ofHom
      ((algebraMap (Polynomial k) (PolynomialLocAtX k)).comp Polynomial.C)) := rfl

/-- Dominant local valuation-ring extension of `polynomialLocValuativeSq k` via `p(X) ↦ p(X^2)`. -/
@[expose, implicit_reducible] noncomputable def polynomialLocSqExtension :
    (polynomialLocValuativeSq k).Extension :=
  { R' := PolynomialLocAtX k, K' := FractionRing (PolynomialLocAtX k)
    mapR := polynomialLocSqSubstRingHom k
    isLocalHomMapR := instIsLocalHomPolynomialLocSqSubstRingHom k
    mapK := polynomialLocSqSubstMapK k
    comp_eq := by
      dsimp only [polynomialLocValuativeSq, polynomialLocSqSubstMapK]
      ext x; simp only [RingHom.comp_apply]; exact (IsLocalization.map_eq _ x).symm }

/-- The extended valuation ring of `polynomialLocSqExtension k` is `PolynomialLocAtX k`. -/
@[simp, grind =] theorem polynomialLocSqExtension_R' :
    (polynomialLocSqExtension k).R' = PolynomialLocAtX k := rfl

/-- The extended fraction field of `polynomialLocSqExtension k` is
`FractionRing (PolynomialLocAtX k)`. -/
@[simp, grind =] theorem polynomialLocSqExtension_K' :
    (polynomialLocSqExtension k).K' = FractionRing (PolynomialLocAtX k) := rfl

/-- The valuation-ring map of `polynomialLocSqExtension k` is `polynomialLocSqSubstRingHom k`. -/
@[simp, grind =] theorem polynomialLocSqExtension_mapR :
    (polynomialLocSqExtension k).mapR = polynomialLocSqSubstRingHom k := rfl

/-- The fraction-field map of `polynomialLocSqExtension k` is `polynomialLocSqSubstMapK k`. -/
@[simp, grind =] theorem polynomialLocSqExtension_mapK :
    (polynomialLocSqExtension k).mapK = polynomialLocSqSubstMapK k := rfl

/-- Over any field `k`, `(polynomialLocSqExtension k).mapR` is injective. -/
theorem mapR_polynomialLocSqExtension_injective :
    Function.Injective (polynomialLocSqExtension k).mapR :=
  (polynomialLocSqExtension k).mapR_injective

/-- Over any field `k`, `(polynomialLocSqExtension k).mapR` is not surjective. -/
theorem not_surjective_mapR_polynomialLocSqExtension :
    ¬ Function.Surjective (polynomialLocSqExtension k).mapR :=
  not_surjective_polynomialLocSqSubstRingHom k

/-- Over `k`, `specPolynomialπ k` admits a non-field DVR extension with non-surjective `mapR`. -/
theorem exists_extension_not_surjective_mapR :
    ∃ (S : ValuativeCommSq (specPolynomialπ k)) (_ : ¬ IsField S.R) (E : S.Extension),
      Function.Injective E.mapR ∧ ¬ Function.Surjective E.mapR :=
  ⟨polynomialLocValuativeSq k, not_isField_localization_span_polynomial_X k,
    polynomialLocSqExtension k, mapR_polynomialLocSqExtension_injective k,
    not_surjective_mapR_polynomialLocSqExtension k⟩

end QuadraticValuationExtensionWitness

end AlgebraicGeometry
