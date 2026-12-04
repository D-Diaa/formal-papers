module

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import PaperLib.CategoryTheory.Monad.Cartesian
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-!
# Split Pullbacks, Coregular Categories, and Taut Comonads

General categorical theory connecting split pullbacks, coreflexive equalizers, regular finite
intersections, coregular categories, weak pullbacks, taut functors, and Eilenberg–Moore coalgebra
categories `Comonad.Coalgebra G`.

## Main declarations

- Split pullbacks & coreflexive equalizers: `CategoryTheory.IsSplitPullback`,
  `IsSplitPullback.isPullback`, `IsSplitPullback.map`,
  `CategoryTheory.isSplitPullback_pushout_of_retraction`,
  `CategoryTheory.isCoreflexiveEqualizer_iff_isPullback`,
  `CategoryTheory.Functor.PreservesRegularFiniteIntersections`,
  `CategoryTheory.Functor.PreservesCoreflexiveEqualizers`,
  `CategoryTheory.Functor.preservesRegularFiniteIntersections_iff_preservesCoreflexiveEqualizers`,
  `CategoryTheory.Comonad.IsCrude`.
- Coregularity & lifting: `CategoryTheory.Coregular`, `CategoryTheory.Comonad.liftThroughMono`,
  `CategoryTheory.Comonad.preservesRegularMono_iff_forget`,
  `CategoryTheory.Comonad.isRegularMono_coalgebra_iff`, `CategoryTheory.Comonad.coregularCoalgebra`,
  `CategoryTheory.Comonad.reflectsLimitOfRegularMonoProj`.
- Weak pullbacks, tautness, regularity, classifiers & Linton completeness:
  `CategoryTheory.Limits.isWeakLimit_iff_isSplitEpi_lift`,
  `CategoryTheory.Functor.preservesWeakLimits_iff_preservesWeakLimit_of_isLimit`,
  `CategoryTheory.Functor.IsTaut`, `CategoryTheory.Functor.PreservesWeakPullbacks.isTaut`,
  `CategoryTheory.Comonad.hasFiniteLimits_coalgebra_of_isTaut`,
  `CategoryTheory.Comonad.preservesWeakPullbacks_forget`,
  `CategoryTheory.Comonad.preservesMonomorphisms_forget_of_preservesWeakPullbacks`,
  `CategoryTheory.Comonad.regularCoalgebra`, `CategoryTheory.Comonad.classifierCoalgebra`,
  `CategoryTheory.Comonad.hasSubobjectClassifier_coalgebra_of_preservesWeakPullbacks`,
  `CategoryTheory.Comonad.hasFiniteLimits_coalgebra_of_hasCoreflexiveEqualizers`,
  `CategoryTheory.Comonad.hasLimitsOfSize_coalgebra_of_hasCoreflexiveEqualizers`,
  `CategoryTheory.Comonad.hasFiniteLimits_coalgebra_of_isCrude`,
  `CategoryTheory.Comonad.hasLimitsOfSize_coalgebra_of_isCrude`.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

/-! ### 1. Split pullbacks, coreflexive equalizers, and regular finite intersections -/

section SplitPullbacksAndCoreflexive

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A commutative square `m₁ ≫ f₁ = m₂ ≫ f₂` is a **split pullback** (Manes) if there exist
retractions `e₁` of `m₁`, `r₁` of `f₁`, and `r₂` of `f₂` satisfying the compatibility identity
`f₁ ≫ r₂ = e₁ ≫ m₂`. -/
structure IsSplitPullback {U S₁ S₂ T : C} (m₁ : U ⟶ S₁) (m₂ : U ⟶ S₂) (f₁ : S₁ ⟶ T)
    (f₂ : S₂ ⟶ T) : Prop where
  /-- Commutativity of the square. -/
  w : m₁ ≫ f₁ = m₂ ≫ f₂
  /-- Existence of compatible retractions. -/
  exists_retractions :
    ∃ (e₁ : S₁ ⟶ U) (r₁ : T ⟶ S₁) (r₂ : T ⟶ S₂),
      m₁ ≫ e₁ = 𝟙 U ∧ f₁ ≫ r₁ = 𝟙 S₁ ∧ f₂ ≫ r₂ = 𝟙 S₂ ∧ f₁ ≫ r₂ = e₁ ≫ m₂

/-- Every split pullback is a pullback square. -/
theorem IsSplitPullback.isPullback {U S₁ S₂ T : C} {m₁ : U ⟶ S₁} {m₂ : U ⟶ S₂} {f₁ : S₁ ⟶ T}
    {f₂ : S₂ ⟶ T} (h : IsSplitPullback m₁ m₂ f₁ f₂) : IsPullback m₁ m₂ f₁ f₂ := by
  rcases h.exists_retractions with ⟨e₁, r₁, r₂, hm₁, hf₁, hf₂, hcomp⟩
  refine IsPullback.of_isLimit' ⟨h.w⟩
    (PullbackCone.IsLimit.mk _
      (fun s ↦ s.fst ≫ e₁)
      (fun s ↦ by
        let l := s.fst ≫ e₁
        have hs₂ : l ≫ m₂ = s.snd := by
          dsimp [l]; rw [assoc, ← hcomp, ← assoc, s.condition, assoc, hf₂, comp_id]
        have hf₁_eq : (l ≫ m₁) ≫ f₁ = s.fst ≫ f₁ := by
          rw [assoc, h.w, ← assoc, hs₂, s.condition]
        calc
          l ≫ m₁ = (l ≫ m₁) ≫ (f₁ ≫ r₁) := by rw [hf₁, comp_id]
          _ = ((l ≫ m₁) ≫ f₁) ≫ r₁ := (assoc _ _ _).symm
          _ = (s.fst ≫ f₁) ≫ r₁ := by rw [hf₁_eq]
          _ = s.fst ≫ (f₁ ≫ r₁) := assoc _ _ _
          _ = s.fst := by rw [hf₁, comp_id])
      (fun s ↦ by rw [assoc, ← hcomp, ← assoc, s.condition, assoc, hf₂, comp_id])
      (fun s m hm _ ↦ by
        calc
          m = (m ≫ m₁) ≫ e₁ := by rw [assoc, hm₁, comp_id]
          _ = s.fst ≫ e₁ := by rw [hm]))

/-- Every functor preserves split pullbacks. -/
theorem IsSplitPullback.map {U S₁ S₂ T : C} {m₁ : U ⟶ S₁} {m₂ : U ⟶ S₂} {f₁ : S₁ ⟶ T}
    {f₂ : S₂ ⟶ T} (h : IsSplitPullback m₁ m₂ f₁ f₂) (F : C ⥤ D) :
    IsSplitPullback (F.map m₁) (F.map m₂) (F.map f₁) (F.map f₂) := by
  rcases h.exists_retractions with ⟨e₁, r₁, r₂, hm₁, hf₁, hf₂, hcomp⟩
  refine ⟨by rw [← F.map_comp, h.w, F.map_comp],
    ⟨F.map e₁, F.map r₁, F.map r₂, ?_, ?_, ?_, ?_⟩⟩
  · rw [← F.map_comp, hm₁, F.map_id]
  · rw [← F.map_comp, hf₁, F.map_id]
  · rw [← F.map_comp, hf₂, F.map_id]
  · rw [← F.map_comp, hcomp, F.map_comp]

/-- Any pushout of a span of split monomorphisms `(i₁ : T ⟶ Q₁, i₂ : T ⟶ Q₂)` is a split pullback.
-/
theorem isSplitPullback_pushout_of_retraction {T Q₁ Q₂ P : C} {i₁ : T ⟶ Q₁} {i₂ : T ⟶ Q₂}
    {j₁ : Q₁ ⟶ P} {j₂ : Q₂ ⟶ P} (hpo : IsPushout i₁ i₂ j₁ j₂)
    {e₁ : Q₁ ⟶ T} {e₂ : Q₂ ⟶ T} (he₁ : i₁ ≫ e₁ = 𝟙 T) (he₂ : i₂ ≫ e₂ = 𝟙 T) :
    IsSplitPullback i₁ i₂ j₁ j₂ := by
  let r₁ : P ⟶ Q₁ := hpo.isColimit.desc (PushoutCocone.mk (𝟙 Q₁) (e₂ ≫ i₁)
    (by rw [comp_id, ← assoc, he₂, id_comp]))
  let r₂ : P ⟶ Q₂ := hpo.isColimit.desc (PushoutCocone.mk (e₁ ≫ i₂) (𝟙 Q₂)
    (by rw [← assoc, he₁, id_comp, comp_id]))
  exact ⟨hpo.w, ⟨e₁, r₁, r₂, he₁, hpo.isColimit.fac _ .left, hpo.isColimit.fac _ .right,
    hpo.isColimit.fac _ .left⟩⟩

/-- If `(f, g)` is a coreflexive pair, then `m : U ⟶ S` with `m ≫ f = m ≫ g` is an equalizer of
`(f, g)` if and only if `(m, m, f, g)` is a pullback square. -/
theorem isCoreflexiveEqualizer_iff_isPullback {U S T : C} {f g : S ⟶ T} [IsCoreflexivePair f g]
    {m : U ⟶ S} (hm : m ≫ f = m ≫ g) :
    Nonempty (IsLimit (Fork.ofι m hm)) ↔ IsPullback m m f g := by
  have fst_eq_snd (s : PullbackCone f g) : s.fst = s.snd := by
    calc
      s.fst = (s.fst ≫ f) ≫ commonRetraction f g := by rw [assoc, left_comp_retraction, comp_id]
      _ = (s.snd ≫ g) ≫ commonRetraction f g := by rw [s.condition]
      _ = s.snd := by rw [assoc, right_comp_retraction, comp_id]
  constructor
  · rintro ⟨hl⟩
    let fk (s : PullbackCone f g) : Fork f g :=
      Fork.ofι s.fst (by rw [s.condition, ← fst_eq_snd s])
    exact IsPullback.of_isLimit' ⟨hm⟩
      (PullbackCone.IsLimit.mk _
        (fun s ↦ hl.lift (fk s))
        (fun s ↦ hl.fac (fk s) .zero)
        (fun s ↦ (hl.fac (fk s) .zero).trans (fst_eq_snd s))
        (fun s k hk _ ↦ Fork.IsLimit.hom_ext hl (hk.trans (hl.fac (fk s) .zero).symm)))
  · intro hpb
    exact ⟨Fork.IsLimit.mk _
      (fun s ↦ hpb.lift s.ι s.ι s.condition)
      (fun s ↦ hpb.lift_fst s.ι s.ι s.condition)
      (fun s k hk ↦ hpb.hom_ext (hk.trans (hpb.lift_fst s.ι s.ι s.condition).symm)
        (hk.trans (hpb.lift_snd s.ι s.ι s.condition).symm))⟩

/-- In a category with pushouts, every regular monomorphism `u : S ⟶ T` is the equalizer of its
cokernel pair `(pushout.inl u u, pushout.inr u u)`. -/
noncomputable def isLimitForkPushoutOfIsRegularMono [HasPushouts C] {S T : C} (u : S ⟶ T)
    [IsRegularMono u] :
    IsLimit (Fork.ofι u (pushout.condition (f := u) (g := u))) := by
  let rf := IsRegularMono.getStruct u
  let θ : pushout u u ⟶ rf.Z := pushout.desc rf.left rf.right rf.w
  let fk (s : Fork (pushout.inl u u) (pushout.inr u u)) : Fork rf.left rf.right :=
    Fork.ofι s.ι (by
      have hθ := congrArg (fun k ↦ k ≫ θ) s.condition
      simpa [θ, assoc] using hθ)
  exact Fork.IsLimit.mk _
    (fun s ↦ rf.isLimit.lift (fk s))
    (fun s ↦ rf.isLimit.fac (fk s) .zero)
    (fun s k hk ↦ Fork.IsLimit.hom_ext rf.isLimit (hk.trans (rf.isLimit.fac (fk s) .zero).symm))

/-- The cokernel pair `(pushout.inl u u, pushout.inr u u)` of any morphism is a coreflexive pair. -/
instance isCoreflexivePair_pushout [HasPushouts C] {S T : C} (u : S ⟶ T) :
    IsCoreflexivePair (pushout.inl u u) (pushout.inr u u) :=
  IsCoreflexivePair.mk' (pushout.desc (𝟙 T) (𝟙 T) rfl)
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)

/-- A functor `F : C ⥤ D` **preserves regular finite intersections** if it preserves regular
monomorphisms and preserves every pullback square of a pair of regular monomorphisms. -/
class Functor.PreservesRegularFiniteIntersections (F : C ⥤ D) : Prop where
  /-- `F` preserves regular monomorphisms. -/
  map_regularMono : ∀ ⦃X Y : C⦄ (u : X ⟶ Y) [IsRegularMono u], IsRegularMono (F.map u)
  /-- `F` preserves pullbacks of pairs of regular monomorphisms. -/
  map_isPullback :
    ∀ ⦃U S₁ S₂ T : C⦄ {m₁ : U ⟶ S₁} {m₂ : U ⟶ S₂} {u₁ : S₁ ⟶ T} {u₂ : S₂ ⟶ T}
      [IsRegularMono u₁] [IsRegularMono u₂],
      IsPullback m₁ m₂ u₁ u₂ → IsPullback (F.map m₁) (F.map m₂) (F.map u₁) (F.map u₂)

/-- Universe-polymorphic predicate that `F : C ⥤ D` preserves equalizers of coreflexive pairs. -/
class Functor.PreservesCoreflexiveEqualizers (F : C ⥤ D) : Prop where
  /-- `F` preserves `parallelPair f g` whenever `IsCoreflexivePair f g`. -/
  preserves : ∀ ⦃A B : C⦄ (f g : A ⟶ B) [IsCoreflexivePair f g], PreservesLimit (parallelPair f g) F

attribute [instance] Functor.PreservesCoreflexiveEqualizers.preserves

/-- Bridge to `Comonad.PreservesLimitOfIsCoreflexivePair` when morphism universes match. -/
instance instPreservesLimitOfIsCoreflexivePair {C' : Type u₁} [Category.{v₁} C']
    {D' : Type u₂} [Category.{v₁} D'] (F : C' ⥤ D') [F.PreservesCoreflexiveEqualizers] :
    Comonad.PreservesLimitOfIsCoreflexivePair F where
  out _ _ f g _ := Functor.PreservesCoreflexiveEqualizers.preserves f g

/-- A comonad `G : Comonad C` is **crude** if its underlying endofunctor preserves coreflexive
equalizers. -/
abbrev Comonad.IsCrude (G : Comonad C) : Prop :=
  (G : C ⥤ C).PreservesCoreflexiveEqualizers

/-- On a category `C` with pushouts, a functor `F : C ⥤ D` preserves regular finite intersections
if and only if `F` preserves coreflexive equalizers. -/
theorem Functor.preservesRegularFiniteIntersections_iff_preservesCoreflexiveEqualizers
    [HasPushouts C] (F : C ⥤ D) :
    F.PreservesRegularFiniteIntersections ↔ F.PreservesCoreflexiveEqualizers := by
  constructor
  · intro _
    refine ⟨fun {S T} f g _ ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    have : IsSplitMono f := ⟨⟨⟨commonRetraction f g, left_comp_retraction f g⟩⟩⟩
    have : IsSplitMono g := ⟨⟨⟨commonRetraction f g, right_comp_retraction f g⟩⟩⟩
    have : IsRegularMono f := ⟨⟨RegularMono.ofIsSplitMono f⟩⟩
    have : IsRegularMono g := ⟨⟨RegularMono.ofIsSplitMono g⟩⟩
    let cf : Fork f g := Fork.ofι (c.π.app WalkingParallelPair.zero)
      ((c.w WalkingParallelPairHom.left).trans (c.w WalkingParallelPairHom.right).symm)
    have hcf : IsLimit cf := IsLimit.ofIsoLimit hc (Fork.isoForkOfι c)
    have hpb : IsPullback cf.ι cf.ι f g :=
      (isCoreflexiveEqualizer_iff_isPullback cf.condition).mp ⟨hcf⟩
    have hpbF : IsPullback (F.map cf.ι) (F.map cf.ι) (F.map f) (F.map g) :=
      Functor.PreservesRegularFiniteIntersections.map_isPullback hpb
    have : IsCoreflexivePair (F.map f) (F.map g) :=
      IsCoreflexivePair.mk' (F.map (commonRetraction f g))
        (by rw [← F.map_comp, left_comp_retraction, F.map_id])
        (by rw [← F.map_comp, right_comp_retraction, F.map_id])
    have hcondF : F.map cf.ι ≫ F.map f = F.map cf.ι ≫ F.map g := by
      rw [← F.map_comp, cf.condition, F.map_comp]
    obtain ⟨hlF⟩ := (isCoreflexiveEqualizer_iff_isPullback hcondF).mpr hpbF
    exact ⟨isLimitOfIsoLimitFork (c := c) (F.mapCone c) hlF⟩
  · intro _
    have mapEqOfCoref : ∀ {S T U : C} {f g : S ⟶ T} [IsCoreflexivePair f g] {m : U ⟶ S}
        (hm : m ≫ f = m ≫ g), IsLimit (Fork.ofι m hm) →
          Nonempty (IsLimit (Fork.ofι (f := F.map f) (g := F.map g) (F.map m)
            (by rw [← F.map_comp, hm, F.map_comp]))) := by
      intro S T U f g _ m hm hl
      exact ⟨IsLimit.ofIsoLimit (isLimitForkMapOfIsLimit F hm hl)
        (Fork.ext (Iso.refl _) (id_comp _))⟩
    refine
      { map_regularMono := fun {S T} u _ ↦ by
          let hl := isLimitForkPushoutOfIsRegularMono u
          obtain ⟨hlF⟩ := mapEqOfCoref (pushout.condition (f := u) (g := u)) hl
          exact ⟨⟨Fork.IsLimit.regularMono hlF⟩⟩
        map_isPullback := fun {U S₁ S₂ T m₁ m₂ u₁ u₂} _ _ hpb ↦ by
          let a₁ : T ⟶ pushout u₁ u₁ := pushout.inl u₁ u₁
          let b₁ : T ⟶ pushout u₁ u₁ := pushout.inr u₁ u₁
          let r₁ : pushout u₁ u₁ ⟶ T := pushout.desc (𝟙 T) (𝟙 T) rfl
          let a₂ : T ⟶ pushout u₂ u₂ := pushout.inl u₂ u₂
          let b₂ : T ⟶ pushout u₂ u₂ := pushout.inr u₂ u₂
          let r₂ : pushout u₂ u₂ ⟶ T := pushout.desc (𝟙 T) (𝟙 T) rfl
          let j₁ : pushout u₁ u₁ ⟶ pushout a₁ a₂ := pushout.inl a₁ a₂
          let j₂ : pushout u₂ u₂ ⟶ pushout a₁ a₂ := pushout.inr a₁ a₂
          have ha₁ : a₁ ≫ r₁ = 𝟙 T := pushout.inl_desc _ _ _
          have hb₁ : b₁ ≫ r₁ = 𝟙 T := pushout.inr_desc _ _ _
          have ha₂ : a₂ ≫ r₂ = 𝟙 T := pushout.inl_desc _ _ _
          have hb₂ : b₂ ≫ r₂ = 𝟙 T := pushout.inr_desc _ _ _
          have hsp : IsSplitPullback a₁ a₂ j₁ j₂ :=
            isSplitPullback_pushout_of_retraction (IsPushout.of_hasPushout a₁ a₂) ha₁ ha₂
          have hpb₁ : IsPullback u₁ u₁ b₁ a₁ :=
            ((isCoreflexiveEqualizer_iff_isPullback pushout.condition).mp
              ⟨isLimitForkPushoutOfIsRegularMono u₁⟩).flip
          have hpb₂ : IsPullback u₂ u₂ a₂ b₂ :=
            (isCoreflexiveEqualizer_iff_isPullback pushout.condition).mp
              ⟨isLimitForkPushoutOfIsRegularMono u₂⟩
          have htop : IsPullback m₁ (m₂ ≫ u₂) (u₁ ≫ a₂) b₂ := hpb.paste_vert hpb₂
          have hbot : IsPullback (u₁ ≫ a₂) u₁ j₂ (b₁ ≫ j₁) :=
            hpb₁.flip.paste_horiz hsp.isPullback.flip
          have houter : IsPullback (m₁ ≫ u₁) (m₁ ≫ u₁) (b₁ ≫ j₁) (b₂ ≫ j₂) := by
            have hv := htop.flip.paste_vert hbot
            simpa only [← hpb.w] using hv.flip
          let rP : pushout a₁ a₂ ⟶ T := pushout.desc r₁ r₂ (by rw [ha₁, ha₂])
          have hrP₁ : (b₁ ≫ j₁) ≫ rP = 𝟙 T := by
            dsimp only [j₁, rP]; rw [assoc, pushout.inl_desc, hb₁]
          have hrP₂ : (b₂ ≫ j₂) ≫ rP = 𝟙 T := by
            dsimp only [j₂, rP]; rw [assoc, pushout.inr_desc, hb₂]
          have : IsCoreflexivePair (b₁ ≫ j₁) (b₂ ≫ j₂) := IsCoreflexivePair.mk' rP hrP₁ hrP₂
          obtain ⟨hl_outer⟩ := (isCoreflexiveEqualizer_iff_isPullback houter.w).mpr houter
          obtain ⟨hl_outerF⟩ := mapEqOfCoref houter.w hl_outer
          have : IsCoreflexivePair (F.map (b₁ ≫ j₁)) (F.map (b₂ ≫ j₂)) :=
            IsCoreflexivePair.mk' (F.map rP)
              (by rw [← F.map_comp, hrP₁, F.map_id]) (by rw [← F.map_comp, hrP₂, F.map_id])
          have houterF :
              IsPullback (F.map m₁ ≫ F.map u₁) (F.map m₁ ≫ F.map u₁)
                (F.map b₁ ≫ F.map j₁) (F.map b₂ ≫ F.map j₂) := by
            have hp := (isCoreflexiveEqualizer_iff_isPullback
              (by rw [← F.map_comp, houter.w, F.map_comp])).mp ⟨hl_outerF⟩
            simpa only [F.map_comp] using hp
          obtain ⟨hl₁F⟩ := mapEqOfCoref (f := a₁) (g := b₁) pushout.condition
            (isLimitForkPushoutOfIsRegularMono u₁)
          have : IsCoreflexivePair (F.map a₁) (F.map b₁) :=
            IsCoreflexivePair.mk' (F.map r₁)
              (by rw [← F.map_comp, ha₁, F.map_id])
              (by rw [← F.map_comp, hb₁, F.map_id])
          have hpb₁F : IsPullback (F.map u₁) (F.map u₁) (F.map b₁) (F.map a₁) :=
            ((isCoreflexiveEqualizer_iff_isPullback
              (by rw [← F.map_comp, (pushout.condition : u₁ ≫ a₁ = u₁ ≫ b₁), F.map_comp])).mp
              ⟨hl₁F⟩).flip
          obtain ⟨hl₂F⟩ := mapEqOfCoref (f := a₂) (g := b₂) pushout.condition
            (isLimitForkPushoutOfIsRegularMono u₂)
          have : IsCoreflexivePair (F.map a₂) (F.map b₂) :=
            IsCoreflexivePair.mk' (F.map r₂)
              (by rw [← F.map_comp, ha₂, F.map_id])
              (by rw [← F.map_comp, hb₂, F.map_id])
          have hpb₂F : IsPullback (F.map u₂) (F.map u₂) (F.map a₂) (F.map b₂) :=
            (isCoreflexiveEqualizer_iff_isPullback
              (by rw [← F.map_comp, (pushout.condition : u₂ ≫ a₂ = u₂ ≫ b₂), F.map_comp])).mp
              ⟨hl₂F⟩
          have hspF : IsPullback (F.map a₁) (F.map a₂) (F.map j₁) (F.map j₂) :=
            (hsp.map F).isPullback
          have hbotF : IsPullback (F.map u₁ ≫ F.map a₂) (F.map u₁) (F.map j₂)
              (F.map b₁ ≫ F.map j₁) :=
            hpb₁F.flip.paste_horiz hspF.flip
          have houterF' : IsPullback (F.map m₂ ≫ F.map u₂) (F.map m₁ ≫ F.map u₁)
              (F.map b₂ ≫ F.map j₂) (F.map b₁ ≫ F.map j₁) := by
            have hwF : F.map m₁ ≫ F.map u₁ = F.map m₂ ≫ F.map u₂ := by
              rw [← F.map_comp, hpb.w, F.map_comp]
            simpa only [hwF] using houterF.flip
          have htopF_flip : IsPullback (F.map m₂ ≫ F.map u₂) (F.map m₁)
              (F.map b₂) (F.map u₁ ≫ F.map a₂) :=
            IsPullback.of_bot (by simpa only [assoc] using houterF')
              (by rw [assoc, ← F.map_comp, ← F.map_comp, ← assoc m₂, ← htop.w, F.map_comp,
                F.map_comp])
              hbotF
          exact IsPullback.of_bot (by simpa only [assoc] using htopF_flip.flip)
            (by rw [← F.map_comp, hpb.w, F.map_comp]) hpb₂F }
where
  isLimitOfIsoLimitFork {X Y : C} {f g : X ⟶ Y} {c : Cone (parallelPair f g)}
      {hcondF : F.map (c.π.app .zero) ≫ F.map f = F.map (c.π.app .zero) ≫ F.map g}
      (s : Cone (parallelPair f g ⋙ F)) (hl : IsLimit (Fork.ofι (F.map (c.π.app .zero)) hcondF))
      (hs : s = F.mapCone c := by rfl) : IsLimit s := by
    subst hs
    let fkOf (t : Cone (parallelPair f g ⋙ F)) : Fork (F.map f) (F.map g) :=
      Fork.ofι (t.π.app .zero : t.pt ⟶ F.obj X)
        ((t.w WalkingParallelPairHom.left).trans (t.w WalkingParallelPairHom.right).symm)
    refine { lift := fun t ↦ hl.lift (fkOf t), fac := fun t j ↦ ?_, uniq := fun t m hm ↦ ?_ }
    · cases j
      · exact hl.fac (fkOf t) .zero
      · have h₀ : (hl.lift (fkOf t) : t.pt ⟶ F.obj c.pt) ≫ F.map (c.π.app .zero) =
            t.π.app .zero := hl.fac (fkOf t) .zero
        have hc_w : c.π.app .zero ≫ f = c.π.app .one := c.w WalkingParallelPairHom.left
        change (hl.lift (fkOf t) : t.pt ⟶ F.obj c.pt) ≫ F.map (c.π.app .one) = t.π.app .one
        rw [← hc_w, F.map_comp, ← assoc, h₀]
        exact t.w WalkingParallelPairHom.left
    · exact Fork.IsLimit.hom_ext hl ((hm .zero).trans (hl.fac (fkOf t) .zero).symm)

end SplitPullbacksAndCoreflexive

/-! ### 2. Coregular categories and Barr–Grillet–van Osdol coalgebra factorization lifting -/

section CoregularCoalgebras

universe v u

/-- A **coregular category** is a category with finite colimits in which every morphism factors as
an epimorphism followed by a regular monomorphism and regular monomorphisms are stable under cobase
change (pushout). -/
class Coregular (C : Type u) [Category.{v} C] extends HasFiniteColimits C where
  /-- Every morphism factors as an epimorphism followed by a regular monomorphism. -/
  exists_epi_regularMono_fac :
    ∀ {X Y : C} (f : X ⟶ Y), ∃ (I : C) (e : X ⟶ I) (m : I ⟶ Y), Epi e ∧ IsRegularMono m ∧ e ≫ m = f
  /-- Regular monomorphisms are stable under pushout. -/
  regularMonoIsStableUnderCobaseChange :
    MorphismProperty.IsStableUnderCobaseChange (.regularMono C)

namespace Comonad

variable {S : Type u} [Category.{v} S]

lemma mono_coalgebra_of_mono_f {G : Comonad S} {E₁ E₂ : G.Coalgebra} (m : E₁ ⟶ E₂)
    [Mono m.f] : Mono m :=
  ⟨fun _ _ h ↦ Coalgebra.Hom.ext ((cancel_mono m.f).mp (congrArg Coalgebra.Hom.f h))⟩

lemma epi_coalgebra_of_epi_f {G : Comonad S} {E₁ E₂ : G.Coalgebra} (e : E₁ ⟶ E₂)
    [Epi e.f] : Epi e :=
  ⟨fun _ _ h ↦ Coalgebra.Hom.ext ((cancel_epi e.f).mp (congrArg Coalgebra.Hom.f h))⟩

/-- Unique diagonal lifting of any epimorphism against any regular monomorphism in any category. -/
private noncomputable def epiRegularMonoLift {A B X Y : S} (f : A ⟶ X) (e : A ⟶ B) [Epi e]
    (m : X ⟶ Y) [IsRegularMono m] (g : B ⟶ Y) (hw : f ≫ m = e ≫ g) :
    { l : B ⟶ X // e ≫ l = f ∧ l ≫ m = g } := by
  let rf := IsRegularMono.getStruct m
  have : Mono m := rf.mono
  have hg : g ≫ rf.left = g ≫ rf.right :=
    (cancel_epi e).mp (by rw [← assoc, ← hw, assoc, rf.w, ← assoc, hw, assoc])
  let fk : Fork rf.left rf.right := Fork.ofι g hg
  let l : B ⟶ X := rf.isLimit.lift fk
  have hlm : l ≫ m = g := rf.isLimit.fac fk .zero
  have hel : e ≫ l = f := (cancel_mono m).mp (by rw [assoc, hlm, hw])
  exact ⟨l, hel, hlm⟩

/-- Any morphism `l : W.A ⟶ E₁.A` in `S` factoring a coalgebra morphism `h : W ⟶ E₂` through a
coalgebra morphism `m : E₁ ⟶ E₂` whose image `G.map m.f` is monic lifts to a coalgebra morphism
`W ⟶ E₁`. -/
def liftThroughMono {G : Comonad S} {W E₁ E₂ : G.Coalgebra} (h : W ⟶ E₂) (m : E₁ ⟶ E₂)
    [Mono (G.map m.f)] (l : W.A ⟶ E₁.A) (hl : l ≫ m.f = h.f) :
    { k : W ⟶ E₁ // k.f = l ∧ k ≫ m = h } := by
  have hk_h : W.a ≫ G.map l = l ≫ E₁.a :=
    (cancel_mono (G.map m.f)).mp (by
      rw [assoc, ← G.map_comp, hl, h.h, ← hl, assoc, ← m.h, ← assoc])
  refine ⟨{ f := l, h := hk_h }, rfl, ?_⟩
  ext1
  exact hl

private lemma exists_coalgebra_epi_regularMono_fac [Coregular S] {G : Comonad S}
    (hG : ∀ ⦃X Y : S⦄ (m : X ⟶ Y), IsRegularMono m → IsRegularMono (G.map m))
    {E₁ E₂ : G.Coalgebra} (f : E₁ ⟶ E₂) :
    ∃ (I : G.Coalgebra) (e : E₁ ⟶ I) (n : I ⟶ E₂),
      Epi e ∧ IsRegularMono n.f ∧ e ≫ n = f := by
  obtain ⟨I, e, n, he, hn, hfac⟩ := Coregular.exists_epi_regularMono_fac f.f
  have hGn : IsRegularMono (G.map n) := hG n hn
  have hGGn : IsRegularMono (G.map (G.map n)) := hG (G.map n) hGn
  have : Mono (G.map (G.map n)) := (IsRegularMono.getStruct (G.map (G.map n))).mono
  obtain ⟨strI, hstr_e, hstr_n⟩ := epiRegularMonoLift (E₁.a ≫ G.map e) e (G.map n) (n ≫ E₂.a)
    (by rw [assoc, ← G.map_comp, hfac, f.h, ← hfac, assoc])
  have hδn : G.δ.app I ≫ G.map (G.map n) = G.map n ≫ G.δ.app E₂.A := (G.δ.naturality n).symm
  let ICoalg : G.Coalgebra :=
    { A := I
      a := strI
      counit := (cancel_epi e).mp (by
        rw [← assoc, hstr_e, assoc, G.ε.naturality, Functor.id_map, ← assoc, E₁.counit,
          id_comp, comp_id])
      coassoc := (cancel_mono (G.map (G.map n))).mp (by
        calc
          (strI ≫ G.δ.app I) ≫ G.map (G.map n)
            = strI ≫ G.map n ≫ G.δ.app E₂.A := by rw [assoc, hδn]
          _ = (n ≫ E₂.a) ≫ G.δ.app E₂.A := by rw [← assoc, hstr_n]
          _ = n ≫ E₂.a ≫ G.map E₂.a := by rw [assoc, E₂.coassoc]
          _ = (strI ≫ G.map n) ≫ G.map E₂.a := by rw [← assoc, ← hstr_n]
          _ = strI ≫ G.map (n ≫ E₂.a) := by rw [assoc, ← G.map_comp]
          _ = (strI ≫ G.map strI) ≫ G.map (G.map n) := by
              rw [← hstr_n, G.map_comp, assoc]) }
  exact ⟨ICoalg, { f := e, h := hstr_e.symm }, { f := n, h := hstr_n },
    epi_coalgebra_of_epi_f _, hn, Coalgebra.Hom.ext hfac⟩

/-- A comonad `G` on a coregular category `S` preserves regular monomorphisms if and only if its
forgetful functor `G.forget : G.Coalgebra ⥤ S` preserves regular monomorphisms. -/
theorem preservesRegularMono_iff_forget [Coregular S] (G : Comonad S) :
    (∀ ⦃X Y : S⦄ (m : X ⟶ Y), IsRegularMono m → IsRegularMono (G.map m)) ↔
      (∀ ⦃E₁ E₂ : G.Coalgebra⦄ (m : E₁ ⟶ E₂), IsRegularMono m → IsRegularMono m.f) := by
  constructor
  · intro hG E₁ E₂ m hm
    rcases hm with ⟨⟨rf⟩⟩
    obtain ⟨ICoalg, eCoalg, nCoalg, _, hn, hmn⟩ := exists_coalgebra_epi_regularMono_fac hG m
    have : Mono nCoalg.f := (IsRegularMono.getStruct nCoalg.f).mono
    have hn_eq : nCoalg ≫ rf.left = nCoalg ≫ rf.right :=
      (cancel_epi eCoalg).mp (by rw [← assoc, ← assoc, hmn, rf.w])
    let fk : Fork rf.left rf.right := Fork.ofι nCoalg hn_eq
    let lCoalg : ICoalg ⟶ E₁ := rf.isLimit.lift fk
    have hlm : lCoalg ≫ m = nCoalg := rf.isLimit.fac fk .zero
    have : Mono m := rf.mono
    have hel : eCoalg ≫ lCoalg = 𝟙 E₁ :=
      (cancel_mono m).mp (by rw [assoc, hlm, hmn, id_comp])
    have hle : lCoalg ≫ eCoalg = 𝟙 ICoalg :=
      (cancel_epi eCoalg).mp (by rw [← assoc, hel, id_comp, comp_id])
    exact ⟨⟨RegularMono.ofArrowIso
      (Arrow.isoMk { hom := lCoalg.f, inv := eCoalg.f,
                     hom_inv_id := congrArg Coalgebra.Hom.f hle,
                     inv_hom_id := congrArg Coalgebra.Hom.f hel }
        (Iso.refl E₂.A)
        (by dsimp; rw [comp_id]; exact congrArg Coalgebra.Hom.f hlm))
      hn.getStruct⟩⟩
  · intro hU X Y m hm
    rcases hm with ⟨⟨rf⟩⟩
    have : PreservesLimit (parallelPair rf.left rf.right) G.cofree :=
      (G.adj.rightAdjoint_preservesLimits.1).preservesLimit
    have hfc := isLimitForkMapOfIsLimit G.cofree rf.w rf.isLimit
    exact hU (G.cofree.map m) ⟨⟨Fork.IsLimit.regularMono hfc⟩⟩

/-- In `G.Coalgebra` over `[Coregular S]` when `G` preserves regular monomorphisms, a coalgebra
morphism is a regular monomorphism iff its underlying morphism in `S` is one. -/
theorem isRegularMono_coalgebra_iff [Coregular S] {G : Comonad S}
    (hG : ∀ ⦃X Y : S⦄ (m : X ⟶ Y), IsRegularMono m → IsRegularMono (G.map m))
    {E₁ E₂ : G.Coalgebra} (m : E₁ ⟶ E₂) :
    IsRegularMono m ↔ IsRegularMono m.f := by
  constructor
  · exact (preservesRegularMono_iff_forget G).mp hG m
  · intro hm
    have : HasPushouts G.Coalgebra :=
      hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape G.forget
    have : IsRegularMono (G.map m.f) := hG m.f hm
    have : Mono (G.map m.f) := (IsRegularMono.getStruct (G.map m.f)).mono
    let p₁ := pushout.inl m m
    let p₂ := pushout.inr m m
    have hpoS : IsPushout m.f m.f p₁.f p₂.f := (IsPushout.of_hasPushout m m).map G.forget
    let eIso : pushout m.f m.f ≅ (pushout m m).A :=
      (colimit.isColimit (span m.f m.f)).coconePointUniqueUpToIso hpoS.isColimit
    have he₁ : pushout.inl m.f m.f ≫ eIso.hom = p₁.f :=
      (colimit.isColimit (span m.f m.f)).comp_coconePointUniqueUpToIso_hom hpoS.isColimit .left
    have he₂ : pushout.inr m.f m.f ≫ eIso.hom = p₂.f :=
      (colimit.isColimit (span m.f m.f)).comp_coconePointUniqueUpToIso_hom hpoS.isColimit .right
    let hlS := isLimitForkPushoutOfIsRegularMono m.f
    let fkS (s : Fork p₁ p₂) : Fork (pushout.inl m.f m.f) (pushout.inr m.f m.f) :=
      Fork.ofι s.ι.f ((cancel_mono eIso.hom).mp (by
        rw [assoc, assoc, he₁, he₂]; exact congrArg Coalgebra.Hom.f s.condition))
    refine ⟨⟨{
      Z := pushout m m, left := p₁, right := p₂, w := pushout.condition
      isLimit := Fork.IsLimit.mk _
        (fun s ↦ (liftThroughMono s.ι m (hlS.lift (fkS s)) (hlS.fac (fkS s) .zero)).1)
        (fun s ↦ (liftThroughMono s.ι m (hlS.lift (fkS s)) (hlS.fac (fkS s) .zero)).2.2)
        (fun s k hk ↦ by
          have : Mono m.f := (IsRegularMono.getStruct m.f).mono
          have : Mono m := mono_coalgebra_of_mono_f m
          exact (cancel_mono m).mp (hk.trans
            (liftThroughMono s.ι m (hlS.lift (fkS s)) (hlS.fac (fkS s) .zero)).2.2.symm)) }⟩⟩

/-- **Barr–Grillet–van Osdol Theorem**: if `G` is a comonad on a coregular category `S` preserving
regular monomorphisms, then `G.Coalgebra` is coregular. -/
theorem coregularCoalgebra [Coregular S] {G : Comonad S}
    (hG : ∀ ⦃X Y : S⦄ (m : X ⟶ Y), IsRegularMono m → IsRegularMono (G.map m)) :
    Coregular G.Coalgebra := by
  have : HasFiniteColimits G.Coalgebra :=
    ⟨fun J _ _ ↦ hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape G.forget⟩
  refine
    { exists_epi_regularMono_fac := fun f ↦ by
        obtain ⟨I, e, m, he, hm, hfac⟩ := exists_coalgebra_epi_regularMono_fac hG f
        exact ⟨I, e, m, he, (isRegularMono_coalgebra_iff hG m).mpr hm, hfac⟩
      regularMonoIsStableUnderCobaseChange := ⟨fun hpo hreg ↦ by
        rw [MorphismProperty.regularMono_iff, isRegularMono_coalgebra_iff hG] at hreg ⊢
        exact Coregular.regularMonoIsStableUnderCobaseChange.of_isPushout
          (hpo.map G.forget) hreg⟩ }

/-- Under the hypotheses of Barr–Grillet–van Osdol, `G.forget` reflects any limit cone in
`G.Coalgebra` that has at least one regular-monic projection. -/
noncomputable def reflectsLimitOfRegularMonoProj [Coregular S] {G : Comonad S}
    (hG : ∀ ⦃X Y : S⦄ (m : X ⟶ Y), IsRegularMono m → IsRegularMono (G.map m))
    {J : Type*} [Category* J] {D : J ⥤ G.Coalgebra} (s : Cone D) (j₀ : J)
    [IsRegularMono (s.π.app j₀)] (hc : IsLimit (G.forget.mapCone s)) :
    IsLimit s := by
  have hm₀ : IsRegularMono (s.π.app j₀).f :=
    (isRegularMono_coalgebra_iff hG (s.π.app j₀)).mp inferInstance
  have : IsRegularMono (G.map (s.π.app j₀).f) := hG _ hm₀
  have : Mono (G.map (s.π.app j₀).f) := (IsRegularMono.getStruct (G.map (s.π.app j₀).f)).mono
  exact
    { lift := fun t ↦
        (liftThroughMono (t.π.app j₀) (s.π.app j₀)
          (hc.lift (G.forget.mapCone t)) (hc.fac (G.forget.mapCone t) j₀)).1
      fac := fun t j ↦ by
        ext1
        change (liftThroughMono (t.π.app j₀) (s.π.app j₀)
          (hc.lift (G.forget.mapCone t)) _).1.f ≫ (s.π.app j).f = (t.π.app j).f
        rw [(liftThroughMono (t.π.app j₀) (s.π.app j₀) (hc.lift (G.forget.mapCone t)) _).2.1]
        exact hc.fac (G.forget.mapCone t) j
      uniq := fun t k hk ↦ by
        ext1
        refine hc.uniq (G.forget.mapCone t) k.f fun j ↦ ?_
        exact congrArg Coalgebra.Hom.f (hk j) }

end Comonad

end CoregularCoalgebras

/-! ### 3. Weak limits, taut functors, regularity, classifiers, and Linton completeness -/

section TautAndWeakPullbacks

universe w v₁ v₂ u₁ u₂

/-- When `D : J ⥤ C` admits a limit cone `t`, a cone `s` over `D` is a weak limit cone if and only
if the comparison morphism `t.lift s : s.pt ⟶ t.pt` is a split epimorphism. -/
theorem Limits.isWeakLimit_iff_isSplitEpi_lift {J : Type*} [Category* J] {C : Type u₁}
    [Category.{v₁} C] {D : J ⥤ C} {t : Cone D} (ht : IsLimit t) (s : Cone D) :
    Nonempty (IsWeakLimit s) ↔ IsSplitEpi (ht.lift s) := by
  constructor
  · rintro ⟨hs⟩
    refine ⟨⟨{ section_ := hs.lift t, id := ht.hom_ext fun j ↦ ?_ }⟩⟩
    rw [assoc, ht.fac s j, hs.fac t j, id_comp]
  · intro _
    refine ⟨{ lift := fun u ↦ ht.lift u ≫ section_ (ht.lift s), fac := fun u j ↦ ?_ }⟩
    have hsec : section_ (ht.lift s) ≫ s.π.app j = t.π.app j := by
      rw [← ht.fac s j, ← assoc, IsSplitEpi.id, id_comp]
    rw [assoc, hsec, ht.fac u j]

/-- When `C` has limits of shape `J`, a functor `F : C ⥤ D` maps all weak limit cones of shape `J`
to weak limit cones if and only if `F` maps all limit cones of shape `J` to weak limit cones. -/
theorem Functor.preservesWeakLimits_iff_preservesWeakLimit_of_isLimit
    {J : Type*} [Category* J] {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasLimitsOfShape J C] (F : C ⥤ D) :
    (∀ (K : J ⥤ C) (s : Cone K), IsWeakLimit s → Nonempty (IsWeakLimit (F.mapCone s))) ↔
      (∀ (K : J ⥤ C) (t : Cone K), IsLimit t → Nonempty (IsWeakLimit (F.mapCone t))) where
  mp h K t ht := h K t ht.isWeakLimit
  mpr h K s hs := by
    obtain ⟨hwF⟩ := h K (limit.cone K) (limit.isLimit K)
    refine ⟨{ lift := fun u ↦ hwF.lift u ≫ F.map (hs.lift (limit.cone K)), fac := fun u j ↦ ?_ }⟩
    have hfac : hwF.lift u ≫ F.map ((limit.cone K).π.app j) = u.π.app j := hwF.fac u j
    dsimp; rw [assoc, ← F.map_comp, hs.fac (limit.cone K) j, hfac]

/-- A functor `F : C ⥤ D` is **taut** (Manes, Paré) if it preserves monomorphisms and preserves
pullbacks of monomorphisms along arbitrary morphisms (preimages). -/
class Functor.IsTaut {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop where
  /-- `F` preserves monomorphisms. -/
  map_mono : ∀ ⦃X Y : C⦄ (m : X ⟶ Y) [Mono m], Mono (F.map m)
  /-- `F` preserves pullbacks along monomorphisms. -/
  map_isPullback_of_mono :
    ∀ ⦃U' X' U X : C⦄ {m' : U' ⟶ X'} {f : U' ⟶ U} {g : X' ⟶ X} {m : U ⟶ X} [Mono m],
      IsPullback m' f g m → IsPullback (F.map m') (F.map f) (F.map g) (F.map m)

/-- Every weak-pullback-preserving functor is taut (JPTWW Lemma 1.2). -/
theorem Functor.PreservesWeakPullbacks.isTaut {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
    [PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks F] :
    F.IsTaut := by
  have hmono : ∀ ⦃U X : C⦄ (m : U ⟶ X) [Mono m], Mono (F.map m) := by
    intro U X m _
    have hpb : IsPullback (𝟙 U) (𝟙 U) m m :=
      IsPullback.of_horiz_isIso_mono ⟨rfl⟩
    obtain ⟨hw⟩ :=
      PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks.preservesWeakPullback
        (F := F) hpb.cone hpb.isLimit
    refine ⟨fun {W} u v huv ↦ ?_⟩
    let s : Cone (cospan m m ⋙ F) :=
      (Cone.postcompose (cospanCompIso F m m).inv).obj (PullbackCone.mk u v huv)
    have h₁ : hw.lift s ≫ F.map (𝟙 U) = u := by simpa [s] using hw.fac s .left
    have h₂ : hw.lift s ≫ F.map (𝟙 U) = v := by simpa [s] using hw.fac s .right
    exact h₁.symm.trans h₂
  refine
    { map_mono := hmono
      map_isPullback_of_mono := fun {U' X' U X m' f g m} _ hpb ↦ by
        have : Mono m' := hpb.mono_fst_of_mono
        have : Mono (F.map m') := hmono m'
        obtain ⟨hw⟩ :=
          PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks.preservesWeakPullback
            (F := F) hpb.cone hpb.isLimit
        let toC (s : PullbackCone (F.map g) (F.map m)) : Cone (cospan g m ⋙ F) :=
          (Cone.postcompose (cospanCompIso F g m).inv).obj s
        refine IsPullback.of_isLimit' ⟨by rw [← F.map_comp, hpb.w, F.map_comp]⟩
          (PullbackCone.IsLimit.mk _ (fun s ↦ hw.lift (toC s))
            (fun s ↦ by
              change hw.lift (toC s) ≫ F.map m' = s.π.app .left
              simpa [toC] using hw.fac (toC s) .left)
            (fun s ↦ by
              change hw.lift (toC s) ≫ F.map f = s.π.app .right
              simpa [toC] using hw.fac (toC s) .right)
            (fun s k hk _ ↦ (cancel_mono (F.map m')).mp <| hk.trans (by
              change s.π.app .left = hw.lift (toC s) ≫ F.map m'
              simpa [toC] using (hw.fac (toC s) .left).symm))) }

namespace Comonad

variable {S : Type u₁} [Category.{v₁} S]

/-- For a taut functor `F : C ⥤ D`, `F` preserves the limit of `cospan f m` whenever `Mono m`. -/
theorem preservesLimitCospanOfIsTaut {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.IsTaut]
    {X Y Z : C} (f : X ⟶ Z) (m : Y ⟶ Z) [Mono m] :
    PreservesLimit (cospan f m) F where
  preserves {c} hc := by
    let pc : PullbackCone f m := c
    have hpb : IsPullback pc.fst pc.snd f m := IsPullback.of_isLimit hc
    have hpbF : IsPullback (F.map pc.fst) (F.map pc.snd) (F.map f) (F.map m) :=
      Functor.IsTaut.map_isPullback_of_mono hpb
    let liftT (t : Cone (cospan f m ⋙ F)) : t.pt ⟶ F.obj c.pt :=
      hpbF.lift (t.π.app .left : t.pt ⟶ F.obj X) (t.π.app .right : t.pt ⟶ F.obj Y)
        ((t.w WalkingCospan.Hom.inl).trans (t.w WalkingCospan.Hom.inr).symm)
    refine ⟨{ lift := liftT, fac := fun t j ↦ ?_, uniq := fun t k hk ↦ ?_ }⟩
    · cases j with
      | none =>
          have h₁ : liftT t ≫ F.map pc.fst = (t.π.app .left : t.pt ⟶ F.obj X) :=
            hpbF.lift_fst _ _ _
          have hc_w : pc.fst ≫ f = c.π.app .one := c.w WalkingCospan.Hom.inl
          change liftT t ≫ F.map (c.π.app .one) = t.π.app .one
          rw [← hc_w, F.map_comp, ← assoc, h₁]; exact t.w WalkingCospan.Hom.inl
      | some j' =>
          cases j' with
          | left => exact hpbF.lift_fst _ _ _
          | right => exact hpbF.lift_snd _ _ _
    · exact hpbF.hom_ext ((hk .left).trans (hpbF.lift_fst _ _ _).symm)
        ((hk .right).trans (hpbF.lift_snd _ _ _).symm)

/-- For a taut comonad `G` on `S`, `G.forget` creates the pullback of any cospan `(f, m)` in
`G.Coalgebra` whose right leg `m.f` is monic in `S`. -/
@[instance_reducible]
noncomputable def createsPullbackOfMonoRight (G : Comonad S) [(G : S ⥤ S).IsTaut]
    {A B X : G.Coalgebra} (f : A ⟶ X) (m : B ⟶ X) [Mono m.f] :
    CreatesLimit (cospan f m) G.forget := by
  have : Mono (G.map m.f) := Functor.IsTaut.map_mono m.f
  let e₁ : cospan f m ⋙ G.forget ≅ cospan f.f m.f := cospanCompIso G.forget f m
  let e₂ : (cospan f m ⋙ G.forget) ⋙ (G : S ⥤ S) ≅ cospan (G.map f.f) (G.map m.f) :=
    Functor.isoWhiskerRight e₁ (G : S ⥤ S) ≪≫ cospanCompIso (G : S ⥤ S) f.f m.f
  have : PreservesLimit (cospan f.f m.f) (G : S ⥤ S) :=
    preservesLimitCospanOfIsTaut (G : S ⥤ S) f.f m.f
  have : PreservesLimit (cospan (G.map f.f) (G.map m.f)) (G : S ⥤ S) :=
    preservesLimitCospanOfIsTaut (G : S ⥤ S) (G.map f.f) (G.map m.f)
  have : PreservesLimit (cospan f m ⋙ G.forget) (G : S ⥤ S) :=
    preservesLimit_of_iso_diagram (G : S ⥤ S) e₁.symm
  have : PreservesLimit ((cospan f m ⋙ G.forget) ⋙ (G : S ⥤ S)) (G : S ⥤ S) :=
    preservesLimit_of_iso_diagram (G : S ⥤ S) e₂.symm
  exact Comonad.forgetCreatesLimit (cospan f m)

/-- Every coalgebra structure map `E.a` is a monomorphism in `S`. -/
instance mono_coalgebra_a {G : Comonad S} (E : G.Coalgebra) : Mono E.a :=
  have : IsSplitMono E.a := ⟨⟨⟨G.ε.app E.A, E.counit⟩⟩⟩
  inferInstance

/-- Unit `η_E : E ⟶ G.cofree.obj E.A` of `G.adj` at a coalgebra `E`, with underlying map `E.a`. -/
def coalgebraToCofree {G : Comonad S} (E : G.Coalgebra) : E ⟶ G.cofree.obj E.A where
  f := E.a
  h := E.coassoc.symm

/-- Underlying arrow of `coalgebraToCofree E`. -/
@[simp]
lemma coalgebraToCofree_f {G : Comonad S} (E : G.Coalgebra) :
    (coalgebraToCofree E).f = E.a := rfl

instance mono_coalgebraToCofree_f {G : Comonad S} (E : G.Coalgebra) :
    Mono (coalgebraToCofree E).f :=
  mono_coalgebra_a E

instance mono_coalgebraToCofree {G : Comonad S} (E : G.Coalgebra) :
    Mono (coalgebraToCofree E) :=
  mono_coalgebra_of_mono_f (coalgebraToCofree E)

/-- Cofree adjunct `E ⟶ G.cofree.obj X` of any morphism `k : E.A ⟶ X` in `S`. -/
def cofreeLift {G : Comonad S} {E : G.Coalgebra} {X : S} (k : E.A ⟶ X) :
    E ⟶ G.cofree.obj X where
  f := E.a ≫ G.map k
  h := by
    have hδn : G.map k ≫ G.δ.app X = G.δ.app E.A ≫ G.map (G.map k) := G.δ.naturality k
    change E.a ≫ G.map (E.a ≫ G.map k) = (E.a ≫ G.map k) ≫ G.δ.app X
    rw [G.map_comp, ← assoc E.a, ← E.coassoc, assoc, ← hδn, assoc]

@[simp]
lemma cofreeLift_f {G : Comonad S} {E : G.Coalgebra} {X : S} (k : E.A ⟶ X) :
    (cofreeLift k).f = E.a ≫ G.map k := rfl

lemma cofreeLift_counit {G : Comonad S} {E : G.Coalgebra} {X : S} (k : E.A ⟶ X) :
    (cofreeLift k).f ≫ G.ε.app X = k := by
  rw [cofreeLift_f, assoc, G.ε.naturality, Functor.id_map, ← assoc, E.counit, id_comp]

lemma cofree_hom_ext {G : Comonad S} {E : G.Coalgebra} {X : S} {u v : E ⟶ G.cofree.obj X}
    (h : u.f ≫ G.ε.app X = v.f ≫ G.ε.app X) : u = v := by
  ext1
  have recover (w : E ⟶ G.cofree.obj X) : w.f = E.a ≫ G.map (w.f ≫ G.ε.app X) := by
    let wf : E.A ⟶ G.obj X := w.f
    have hw : E.a ≫ G.map wf = wf ≫ G.δ.app X := w.h
    calc
      wf = wf ≫ (G.δ.app X ≫ G.map (G.ε.app X)) := by rw [G.right_counit, comp_id]
      _ = (wf ≫ G.δ.app X) ≫ G.map (G.ε.app X) := (assoc _ _ _).symm
      _ = (E.a ≫ G.map wf) ≫ G.map (G.ε.app X) := by rw [← hw]
      _ = E.a ≫ G.map (wf ≫ G.ε.app X) := by rw [assoc, ← G.map_comp]
  rw [recover u, recover v, h]

/-- If `G` is a taut comonad on a category `S` with finite limits, then `G.Coalgebra` has finite
limits (JPTWW Proposition 3.4). -/
theorem hasFiniteLimits_coalgebra_of_isTaut [HasFiniteLimits S] (G : Comonad S)
    [(G : S ⥤ S).IsTaut] : HasFiniteLimits G.Coalgebra := by
  have hTerm : HasTerminal G.Coalgebra :=
    (IsTerminal.ofUniqueHom (fun E ↦ cofreeLift (terminal.from E.A)) fun E _ ↦
      cofree_hom_ext ((terminalIsTerminal (C := S)).hom_ext _ _)).hasTerminal
  have hBinProd : HasBinaryProducts G.Coalgebra := by
    refine ⟨fun F ↦ ?_⟩
    let A := F.obj ⟨WalkingPair.left⟩
    let B := F.obj ⟨WalkingPair.right⟩
    let p₁ : A.A ⨯ B.A ⟶ A.A := Limits.prod.fst
    let p₂ : A.A ⨯ B.A ⟶ B.A := Limits.prod.snd
    have : CreatesLimit (cospan (G.cofree.map p₁) (coalgebraToCofree A)) G.forget :=
      createsPullbackOfMonoRight G (G.cofree.map p₁) (coalgebraToCofree A)
    have : HasPullback (G.cofree.map p₁) (coalgebraToCofree A) :=
      hasLimit_of_created (cospan (G.cofree.map p₁) (coalgebraToCofree A)) G.forget
    let Z₁ := pullback (G.cofree.map p₁) (coalgebraToCofree A)
    let π₁P : Z₁ ⟶ G.cofree.obj (A.A ⨯ B.A) := pullback.fst _ _
    let π₁A : Z₁ ⟶ A := pullback.snd _ _
    have : CreatesLimit (cospan (G.cofree.map p₂) (coalgebraToCofree B)) G.forget :=
      createsPullbackOfMonoRight G (G.cofree.map p₂) (coalgebraToCofree B)
    have : HasPullback (G.cofree.map p₂) (coalgebraToCofree B) :=
      hasLimit_of_created (cospan (G.cofree.map p₂) (coalgebraToCofree B)) G.forget
    let Z₂ := pullback (G.cofree.map p₂) (coalgebraToCofree B)
    let π₂P : Z₂ ⟶ G.cofree.obj (A.A ⨯ B.A) := pullback.fst _ _
    let π₂B : Z₂ ⟶ B := pullback.snd _ _
    have hpb₂S : IsPullback π₂P.f π₂B.f (G.map p₂) B.a :=
      (IsPullback.of_hasPullback (G.cofree.map p₂) (coalgebraToCofree B)).map G.forget
    have : Mono π₂P.f := hpb₂S.mono_fst_of_mono
    have : CreatesLimit (cospan π₁P π₂P) G.forget := createsPullbackOfMonoRight G π₁P π₂P
    have : HasPullback π₁P π₂P := hasLimit_of_created (cospan π₁P π₂P) G.forget
    let Z := pullback π₁P π₂P
    let q₁ : Z ⟶ Z₁ := pullback.fst π₁P π₂P
    let q₂ : Z ⟶ Z₂ := pullback.snd π₁P π₂P
    let zA : Z ⟶ A := q₁ ≫ π₁A
    let zB : Z ⟶ B := q₂ ≫ π₂B
    have hlZ : IsLimit (BinaryFan.mk zA zB) := BinaryFan.IsLimit.mk (BinaryFan.mk zA zB)
      (fun u v ↦
        let uf : _ ⟶ A.A := u.f
        let vf : _ ⟶ B.A := v.f
        let wP := cofreeLift (Limits.prod.lift uf vf)
        have hwA : wP ≫ G.cofree.map p₁ = u ≫ coalgebraToCofree A :=
          cofree_hom_ext (by
            change (wP.f ≫ G.map p₁) ≫ G.ε.app A.A = (uf ≫ A.a) ≫ G.ε.app A.A
            rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, cofreeLift_counit, assoc uf,
              A.counit, comp_id]
            exact Limits.prod.lift_fst uf vf)
        have hwB : wP ≫ G.cofree.map p₂ = v ≫ coalgebraToCofree B :=
          cofree_hom_ext (by
            change (wP.f ≫ G.map p₂) ≫ G.ε.app B.A = (vf ≫ B.a) ≫ G.ε.app B.A
            rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, cofreeLift_counit, assoc vf,
              B.counit, comp_id]
            exact Limits.prod.lift_snd uf vf)
        pullback.lift (pullback.lift wP u hwA) (pullback.lift wP v hwB)
          (by rw [pullback.lift_fst, pullback.lift_fst]))
      (fun _ _ ↦ by
        change pullback.lift _ _ _ ≫ q₁ ≫ π₁A = _
        rw [← assoc, pullback.lift_fst, pullback.lift_snd])
      (fun _ _ ↦ by
        change pullback.lift _ _ _ ≫ q₂ ≫ π₂B = _
        rw [← assoc, pullback.lift_snd, pullback.lift_snd])
      (fun u v m hm₁ hm₂ ↦ by
        have hm₁' : (m ≫ q₁) ≫ π₁A = u := by rw [assoc]; exact hm₁
        have hm₂' : (m ≫ q₂) ≫ π₂B = v := by rw [assoc]; exact hm₂
        have hmP : (m ≫ q₁) ≫ π₁P = cofreeLift (Limits.prod.lift u.f v.f) :=
          cofree_hom_ext (by
            rw [cofreeLift_counit]
            apply Limits.prod.hom_ext
            · have h₁ : ((m ≫ q₁) ≫ π₁P) ≫ G.cofree.map p₁ = u ≫ coalgebraToCofree A := by
                dsimp only [π₁P]
                rw [assoc, pullback.condition, ← assoc, hm₁']
              have h₁f := congrArg (fun k ↦ k.f ≫ G.ε.app A.A) h₁
              dsimp at h₁f
              rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, assoc u.f, A.counit,
                comp_id] at h₁f
              simpa [p₁] using h₁f
            · have h₂ : ((m ≫ q₁) ≫ π₁P) ≫ G.cofree.map p₂ = v ≫ coalgebraToCofree B := by
                dsimp only [q₁, q₂, π₂P] at hm₂' ⊢
                rw [assoc m, pullback.condition (f := π₁P) (g := π₂P), ← assoc m, assoc,
                  pullback.condition, ← assoc, hm₂']
              have h₂f := congrArg (fun k ↦ k.f ≫ G.ε.app B.A) h₂
              dsimp at h₂f
              rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, assoc v.f, B.counit,
                comp_id] at h₂f
              simpa [p₂] using h₂f)
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · rw [pullback.lift_fst, pullback.lift_fst]; exact hmP
          · rw [pullback.lift_fst, pullback.lift_snd]; exact hm₁'
        · apply pullback.hom_ext
          · rw [pullback.lift_snd, pullback.lift_fst]
            dsimp only [q₁] at hmP
            rw [assoc, ← pullback.condition (f := π₁P) (g := π₂P), ← assoc]
            exact hmP
          · rw [pullback.lift_snd, pullback.lift_snd]; exact hm₂')
    exact HasLimit.mk ⟨_, (IsLimit.postcomposeHomEquiv (diagramIsoPair F).symm _).symm hlZ⟩
  have hEq : HasEqualizers G.Coalgebra := by
    refine ⟨fun F ↦ ?_⟩
    let A := F.obj WalkingParallelPair.zero
    let B := F.obj WalkingParallelPair.one
    let f : A ⟶ B := F.map WalkingParallelPairHom.left
    let g : A ⟶ B := F.map WalkingParallelPairHom.right
    let e : equalizer f.f g.f ⟶ A.A := equalizer.ι f.f g.f
    have : Mono (G.map e) := Functor.IsTaut.map_mono e
    have : CreatesLimit (cospan (G.cofree.map e) (coalgebraToCofree A)) G.forget :=
      createsPullbackOfMonoRight G (G.cofree.map e) (coalgebraToCofree A)
    have : HasPullback (G.cofree.map e) (coalgebraToCofree A) :=
      hasLimit_of_created (cospan (G.cofree.map e) (coalgebraToCofree A)) G.forget
    let Q := pullback (G.cofree.map e) (coalgebraToCofree A)
    let qE : Q ⟶ G.cofree.obj (equalizer f.f g.f) := pullback.fst _ _
    let qA : Q ⟶ A := pullback.snd _ _
    have hpbQS : IsPullback qE.f qA.f (G.map e) A.a :=
      (IsPullback.of_hasPullback (G.cofree.map e) (coalgebraToCofree A)).map G.forget
    have : Mono qA.f := hpbQS.mono_snd_of_mono
    have : Mono qA := mono_coalgebra_of_mono_f qA
    have hqA_eq : qA.f = (qE.f ≫ G.ε.app _) ≫ e := by
      calc
        qA.f = qA.f ≫ A.a ≫ G.ε.app A.A := by rw [A.counit, comp_id]
        _ = (qA.f ≫ A.a) ≫ G.ε.app A.A := by rw [assoc]
        _ = (qE.f ≫ G.map e) ≫ G.ε.app A.A := by rw [← hpbQS.w]
        _ = (qE.f ≫ G.ε.app _) ≫ e := by rw [assoc, G.ε.naturality, Functor.id_map, ← assoc]
    have hw : qA ≫ f = qA ≫ g := by
      ext1
      change qA.f ≫ f.f = qA.f ≫ g.f
      rw [hqA_eq, assoc, equalizer.condition, ← assoc]
    have hlQ : IsLimit (Fork.ofι qA hw) := Fork.IsLimit.mk (Fork.ofι qA hw)
      (fun s ↦
        let ιf : s.pt.A ⟶ A.A := s.ι.f
        have hι : ιf ≫ f.f = ιf ≫ g.f := congrArg Coalgebra.Hom.f s.condition
        let l : s.pt.A ⟶ equalizer f.f g.f := equalizer.lift ιf hι
        let lCoalg := cofreeLift l
        have hl_cond : lCoalg ≫ G.cofree.map e = s.ι ≫ coalgebraToCofree A :=
          cofree_hom_ext (by
            change (lCoalg.f ≫ G.map e) ≫ G.ε.app A.A = (ιf ≫ A.a) ≫ G.ε.app A.A
            rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, cofreeLift_counit]
            dsimp only [l, e]
            rw [equalizer.lift_ι, assoc, A.counit, comp_id])
        pullback.lift lCoalg s.ι hl_cond)
      (fun _ ↦ pullback.lift_snd _ _ _)
      (fun s m hm ↦ (cancel_mono qA).mp (hm.trans (pullback.lift_snd _ _ _).symm))
    exact HasLimit.mk
      ⟨_, (IsLimit.postcomposeHomEquiv (diagramIsoParallelPair F).symm _).symm hlQ⟩
  have : HasFiniteProducts G.Coalgebra := hasFiniteProducts_of_has_binary_and_terminal
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- If `G` is a weak-pullback-preserving comonad on a category `S` with pullbacks, then `G.forget`
preserves weak pullbacks (JPTWW Lemma 2.8 + Proposition 3.4). -/
theorem preservesWeakPullbacks_forget [HasPullbacks S] (G : Comonad S)
    [PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks (G : S ⥤ S)] :
    PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks G.forget := by
  have : (G : S ⥤ S).IsTaut := Functor.PreservesWeakPullbacks.isTaut (G : S ⥤ S)
  refine ⟨fun {A B X f g} c hc ↦ ?_⟩
  let P := pullback f.f g.f
  let p₁ : P ⟶ A.A := pullback.fst f.f g.f
  let p₂ : P ⟶ B.A := pullback.snd f.f g.f
  obtain ⟨hwG⟩ :=
    PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks.preservesWeakPullback (F := (G : S ⥤ S))
      (pullback.cone f.f g.f) (pullback.isLimit f.f g.f)
  let sCone : Cone (cospan f.f g.f ⋙ (G : S ⥤ S)) :=
    (Cone.postcompose (cospanCompIso (G : S ⥤ S) f.f g.f).inv).obj
      (PullbackCone.mk (p₁ ≫ A.a) (p₂ ≫ B.a)
        (by dsimp only [p₁, p₂]; rw [assoc, f.h, ← assoc, pullback.condition, assoc, ← g.h, assoc]))
  let s : P ⟶ G.obj P := hwG.lift sCone
  have hs₁ : s ≫ G.map p₁ = p₁ ≫ A.a := by simpa [sCone, p₁, s] using hwG.fac sCone .left
  have hs₂ : s ≫ G.map p₂ = p₂ ≫ B.a := by simpa [sCone, p₂, s] using hwG.fac sCone .right
  have : CreatesLimit (cospan (G.cofree.map p₁) (coalgebraToCofree A)) G.forget :=
    createsPullbackOfMonoRight G (G.cofree.map p₁) (coalgebraToCofree A)
  have : HasPullback (G.cofree.map p₁) (coalgebraToCofree A) :=
    hasLimit_of_created (cospan (G.cofree.map p₁) (coalgebraToCofree A)) G.forget
  let Z₁ := pullback (G.cofree.map p₁) (coalgebraToCofree A)
  let π₁P : Z₁ ⟶ G.cofree.obj P := pullback.fst _ _
  let π₁A : Z₁ ⟶ A := pullback.snd _ _
  have hpb₁S : IsPullback π₁P.f π₁A.f (G.map p₁) A.a :=
    (IsPullback.of_hasPullback (G.cofree.map p₁) (coalgebraToCofree A)).map G.forget
  have : CreatesLimit (cospan (G.cofree.map p₂) (coalgebraToCofree B)) G.forget :=
    createsPullbackOfMonoRight G (G.cofree.map p₂) (coalgebraToCofree B)
  have : HasPullback (G.cofree.map p₂) (coalgebraToCofree B) :=
    hasLimit_of_created (cospan (G.cofree.map p₂) (coalgebraToCofree B)) G.forget
  let Z₂ := pullback (G.cofree.map p₂) (coalgebraToCofree B)
  let π₂P : Z₂ ⟶ G.cofree.obj P := pullback.fst _ _
  let π₂B : Z₂ ⟶ B := pullback.snd _ _
  have hpb₂S : IsPullback π₂P.f π₂B.f (G.map p₂) B.a :=
    (IsPullback.of_hasPullback (G.cofree.map p₂) (coalgebraToCofree B)).map G.forget
  have : Mono π₂P.f := hpb₂S.mono_fst_of_mono
  have : CreatesLimit (cospan π₁P π₂P) G.forget := createsPullbackOfMonoRight G π₁P π₂P
  have : HasPullback π₁P π₂P := hasLimit_of_created (cospan π₁P π₂P) G.forget
  let Z := pullback π₁P π₂P
  let q₁ : Z ⟶ Z₁ := pullback.fst π₁P π₂P
  let q₂ : Z ⟶ Z₂ := pullback.snd π₁P π₂P
  have hpbZS : IsPullback q₁.f q₂.f π₁P.f π₂P.f :=
    (IsPullback.of_hasPullback π₁P π₂P).map G.forget
  let zA : Z ⟶ A := q₁ ≫ π₁A
  let zB : Z ⟶ B := q₂ ≫ π₂B
  have hz_cond : zA ≫ f = zB ≫ g := by
    ext1
    have hzA : zA.f = ((q₁.f ≫ π₁P.f) ≫ G.ε.app P) ≫ p₁ := by
      calc
        zA.f = q₁.f ≫ (π₁A.f ≫ A.a) ≫ G.ε.app A.A := by rw [assoc, A.counit, comp_id]; rfl
        _ = q₁.f ≫ (π₁P.f ≫ G.map p₁) ≫ G.ε.app A.A := by rw [← hpb₁S.w]
        _ = ((q₁.f ≫ π₁P.f) ≫ G.ε.app P) ≫ p₁ := by
            rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, ← assoc]
    have hzB : zB.f = ((q₁.f ≫ π₁P.f) ≫ G.ε.app P) ≫ p₂ := by
      calc
        zB.f = q₂.f ≫ (π₂B.f ≫ B.a) ≫ G.ε.app B.A := by rw [assoc, B.counit, comp_id]; rfl
        _ = q₂.f ≫ (π₂P.f ≫ G.map p₂) ≫ G.ε.app B.A := by rw [← hpb₂S.w]
        _ = ((q₂.f ≫ π₂P.f) ≫ G.ε.app P) ≫ p₂ := by
            rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, ← assoc]
        _ = ((q₁.f ≫ π₁P.f) ≫ G.ε.app P) ≫ p₂ := by rw [← hpbZS.w]
    change zA.f ≫ f.f = zB.f ≫ g.f
    rw [hzA, hzB, assoc, pullback.condition, ← assoc]
  let wCoalg : Z ⟶ c.pt := hc.lift (PullbackCone.mk zA zB hz_cond)
  have hw_fst : wCoalg.f ≫ c.fst.f = zA.f := congrArg Coalgebra.Hom.f (hc.fac _ .left)
  have hw_snd : wCoalg.f ≫ c.snd.f = zB.f := congrArg Coalgebra.Hom.f (hc.fac _ .right)
  let u₁ : P ⟶ Z₁.A := hpb₁S.lift s p₁ hs₁
  let u₂ : P ⟶ Z₂.A := hpb₂S.lift s p₂ hs₂
  let u : P ⟶ Z.A := hpbZS.lift u₁ u₂ (by rw [hpb₁S.lift_fst, hpb₂S.lift_fst])
  have hu_fst : (u ≫ wCoalg.f) ≫ c.fst.f = p₁ := by
    rw [assoc, hw_fst]; change u ≫ q₁.f ≫ π₁A.f = p₁
    rw [← assoc, hpbZS.lift_fst, hpb₁S.lift_snd]
  have hu_snd : (u ≫ wCoalg.f) ≫ c.snd.f = p₂ := by
    rw [assoc, hw_snd]; change u ≫ q₂.f ≫ π₂B.f = p₂
    rw [← assoc, hpbZS.lift_snd, hpb₂S.lift_snd]
  let plOf (t : Cone (cospan f g ⋙ G.forget)) : t.pt ⟶ pullback f.f g.f :=
    pullback.lift (t.π.app .left : t.pt ⟶ A.A) (t.π.app .right : t.pt ⟶ B.A)
      ((t.w WalkingCospan.Hom.inl).trans (t.w WalkingCospan.Hom.inr).symm)
  refine ⟨{ lift := fun t ↦ plOf t ≫ u ≫ wCoalg.f, fac := fun t j ↦ ?_ }⟩
  cases j with
  | none =>
      have h_inl : c.fst ≫ f = c.π.app .one := c.w WalkingCospan.Hom.inl
      change (plOf t ≫ u ≫ wCoalg.f) ≫ (c.π.app .one).f = t.π.app .one
      rw [← congrArg Coalgebra.Hom.f h_inl]
      change (plOf t ≫ (u ≫ wCoalg.f)) ≫ c.fst.f ≫ f.f = t.π.app .one
      rw [assoc (plOf t), ← assoc (u ≫ wCoalg.f), hu_fst, ← assoc]
      dsimp only [plOf, p₁, P]
      rw [pullback.lift_fst]
      exact t.w WalkingCospan.Hom.inl
  | some j' =>
      cases j' with
      | left => dsimp [plOf, p₁, P]; rw [assoc, hu_fst, pullback.lift_fst]
      | right => dsimp [plOf, p₂, P]; rw [assoc, hu_snd, pullback.lift_snd]

/-- If `G` is a weak-pullback-preserving comonad on `[HasPullbacks S]`, then `G.forget` preserves
monomorphisms. -/
theorem preservesMonomorphisms_forget_of_preservesWeakPullbacks [HasPullbacks S] (G : Comonad S)
    [PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks (G : S ⥤ S)]
    {E₁ E₂ : G.Coalgebra} (m : E₁ ⟶ E₂) [Mono m] :
    Mono m.f := by
  have : PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks G.forget :=
    preservesWeakPullbacks_forget G
  have : G.forget.IsTaut := Functor.PreservesWeakPullbacks.isTaut G.forget
  exact Functor.IsTaut.map_mono (F := G.forget) m

/-- If `G` is a weak-pullback-preserving comonad on a regular category `S`, then `G.Coalgebra` is
regular (JPTWW Lemma 3.9 + Proposition 3.10). -/
theorem regularCoalgebra [Regular S] (G : Comonad S)
    [PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks (G : S ⥤ S)] :
    Regular G.Coalgebra := by
  have : (G : S ⥤ S).IsTaut := Functor.PreservesWeakPullbacks.isTaut (G : S ⥤ S)
  have : HasFiniteLimits G.Coalgebra := hasFiniteLimits_coalgebra_of_isTaut G
  have hW : PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks G.forget :=
    preservesWeakPullbacks_forget G
  have liftFac : ∀ {E₁ E₂ : G.Coalgebra} (u : E₁ ⟶ E₂),
      ∃ (I : G.Coalgebra) (e : E₁ ⟶ I) (m : I ⟶ E₂),
        IsRegularEpi e.f ∧ Mono m.f ∧ Mono m ∧ e ≫ m = u := by
    intro E₁ E₂ u
    let fac := Regular.strongEpiMonoFactorisation u.f
    let eS := fac.e
    let mS := fac.m
    have hfacS : eS ≫ mS = u.f := fac.fac
    have heReg : IsRegularEpi eS := inferInstance
    have : StrongEpi eS := inferInstance
    have : Mono mS := inferInstance
    have : Mono (G.map mS) := Functor.IsTaut.map_mono mS
    have : Mono (G.map (G.map mS)) := Functor.IsTaut.map_mono (G.map mS)
    have sq : CommSq (E₁.a ≫ G.map eS) eS (G.map mS) (mS ≫ E₂.a) :=
      ⟨by
        rw [assoc, ← G.map_comp, hfacS, u.h]
        exact (congrArg (· ≫ E₂.a) hfacS).symm.trans (assoc _ _ _)⟩
    let strI : fac.I ⟶ G.obj fac.I := sq.lift
    have hδm : G.δ.app fac.I ≫ G.map (G.map mS) = G.map mS ≫ G.δ.app E₂.A :=
      (G.δ.naturality mS).symm
    let ICoalg : G.Coalgebra :=
      { A := fac.I
        a := strI
        counit := (cancel_epi eS).mp (by
          rw [← assoc, sq.fac_left, assoc, G.ε.naturality, Functor.id_map, ← assoc, E₁.counit,
            id_comp, comp_id])
        coassoc := (cancel_mono (G.map (G.map mS))).mp (by
          calc
            (strI ≫ G.δ.app fac.I) ≫ G.map (G.map mS)
              = strI ≫ G.map mS ≫ G.δ.app E₂.A := by rw [assoc, hδm]
            _ = (mS ≫ E₂.a) ≫ G.δ.app E₂.A := by rw [← assoc, sq.fac_right]
            _ = mS ≫ E₂.a ≫ G.map E₂.a := by rw [assoc, E₂.coassoc]
            _ = (strI ≫ G.map mS) ≫ G.map E₂.a := by rw [← assoc, ← sq.fac_right]
            _ = strI ≫ G.map (mS ≫ E₂.a) := by rw [assoc, ← G.map_comp]
            _ = (strI ≫ G.map strI) ≫ G.map (G.map mS) := by
                rw [← sq.fac_right, G.map_comp, assoc]) }
    let eCoalg : E₁ ⟶ ICoalg := { f := eS, h := sq.fac_left.symm }
    let mCoalg : ICoalg ⟶ E₂ := { f := mS, h := sq.fac_right }
    exact ⟨ICoalg, eCoalg, mCoalg, heReg, inferInstance,
      mono_coalgebra_of_mono_f mCoalg, Coalgebra.Hom.ext hfacS⟩
  have coeqOfRegEpi : ∀ {E₁ E₂ Z : G.Coalgebra} {e : E₁ ⟶ E₂} {k₁ k₂ : Z ⟶ E₁}
      (hkp : IsKernelPair e k₁ k₂), IsRegularEpi e.f →
        Nonempty (IsColimit (Cofork.ofπ e hkp.w)) := by
    intro E₁ E₂ Z e k₁ k₂ hkp heReg
    obtain ⟨hwK⟩ :=
      PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks.preservesWeakPullback
        (F := G.forget) hkp.cone hkp.isLimit
    let kpS := IsPullback.of_hasPullback e.f e.f
    let hcS : IsColimit (Cofork.ofπ e.f kpS.w) :=
      (effectiveEpiStructOfRegularEpi heReg.getStruct).isColimitCoforkOfIsPullback kpS
    let kpCone : Cone (cospan e e ⋙ G.forget) :=
      (Cone.postcompose (cospanCompIso G.forget e e).inv).obj (pullback.cone e.f e.f)
    let s : pullback e.f e.f ⟶ Z.A := hwK.lift kpCone
    have hs₁ : s ≫ k₁.f = pullback.fst e.f e.f := by
      have h := hwK.fac kpCone .left; dsimp [kpCone] at h; rw [comp_id] at h; exact h
    have hs₂ : s ≫ k₂.f = pullback.snd e.f e.f := by
      have h := hwK.fac kpCone .right; dsimp [kpCone] at h; rw [comp_id] at h; exact h
    have : Epi e.f := heReg.getStruct.epi
    let cfS (u : Cofork k₁.f k₂.f) : Cofork (pullback.fst e.f e.f) (pullback.snd e.f e.f) :=
      Cofork.ofπ u.π (by rw [← hs₁, ← hs₂, assoc, u.condition, assoc])
    have hcWeakS : IsColimit (Cofork.ofπ e.f (congrArg Coalgebra.Hom.f hkp.w)) :=
      Cofork.IsColimit.mk _ (fun u ↦ hcS.desc (cfS u)) (fun u ↦ hcS.fac (cfS u) .one)
        (fun u m hm ↦ (cancel_epi e.f).mp (hm.trans (hcS.fac (cfS u) .one).symm))
    let cfU (u : Cofork k₁ k₂) : Cofork k₁.f k₂.f :=
      Cofork.ofπ u.π.f (congrArg Coalgebra.Hom.f u.condition)
    exact ⟨Cofork.IsColimit.mk _
      (fun u ↦
        let d : E₂.A ⟶ u.pt.A := hcWeakS.desc (cfU u)
        have hd : e.f ≫ d = u.π.f := hcWeakS.fac (cfU u) .one
        { f := d, h := (cancel_epi e.f).mp (by
            change e.f ≫ E₂.a ≫ G.map d = e.f ≫ d ≫ u.pt.a
            rw [← assoc, ← e.h, assoc, ← G.map_comp, hd, u.π.h, ← assoc, hd]) })
      (fun u ↦ Coalgebra.Hom.ext (hcWeakS.fac (cfU u) .one))
      (fun u m hm ↦ Coalgebra.Hom.ext <| (cancel_epi e.f).mp <|
        (congrArg Coalgebra.Hom.f hm).trans (hcWeakS.fac (cfU u) .one).symm)⟩
  have isRegEpi_iff : ∀ {E₁ E₂ : G.Coalgebra} (f : E₁ ⟶ E₂),
      IsRegularEpi f ↔ IsRegularEpi f.f := fun f ↦
    ⟨fun ⟨⟨rf⟩⟩ ↦ by
      have : PreservesColimit (parallelPair rf.left rf.right) G.forget :=
        (G.adj.leftAdjoint_preservesColimits.1).preservesColimit
      exact ⟨⟨Cofork.IsColimit.regularEpi
        (isColimitCoforkMapOfIsColimit G.forget rf.w rf.isColimit)⟩⟩,
     fun hf ↦ let ⟨hc⟩ := coeqOfRegEpi (IsKernelPair.of_hasPullback f) hf
       ⟨⟨Cofork.IsColimit.regularEpi hc⟩⟩⟩
  exact
    { hasCoequalizer_of_isKernelPair := fun {_ _ _ u g₁ g₂} hkp ↦ by
        obtain ⟨_, e, m, heReg, _, hmMono, hfac⟩ := liftFac u
        have hke : IsKernelPair e g₁ g₂ :=
          IsKernelPair.cancel_right_of_mono (by rwa [hfac] : IsKernelPair (e ≫ m) g₁ g₂)
        obtain ⟨hc⟩ := coeqOfRegEpi hke heReg
        exact ⟨⟨⟨Cofork.ofπ e hke.w, hc⟩⟩⟩
      regularEpiIsStableUnderBaseChange := ⟨fun {X Y P S₀ f b p₂ p₁} hpb hreg ↦ by
        rw [MorphismProperty.regularEpi_iff, isRegEpi_iff] at hreg ⊢
        obtain ⟨hwP⟩ :=
          PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks.preservesWeakPullback
            (F := G.forget) hpb.cone hpb.isLimit
        have : IsRegularEpi b.f := hreg
        let q₁ : pullback b.f f.f ⟶ X.A := pullback.snd b.f f.f
        have : IsRegularEpi q₁ := inferInstance
        have : StrongEpi q₁ := inferInstance
        let pbCone : Cone (cospan b f ⋙ G.forget) :=
          (Cone.postcompose (cospanCompIso G.forget b f).inv).obj (pullback.cone b.f f.f)
        let s : pullback b.f f.f ⟶ P.A := hwP.lift pbCone
        have hs₁ : s ≫ p₁.f = q₁ := by
          have h := hwP.fac pbCone .right; dsimp [pbCone] at h; rw [comp_id] at h; exact h
        obtain ⟨_, e, m, heReg, hmMonoS, _, hfac⟩ := liftFac p₁
        have hfacS : e.f ≫ m.f = p₁.f := congrArg Coalgebra.Hom.f hfac
        have sq : CommSq (s ≫ e.f) q₁ m.f (𝟙 X.A) :=
          ⟨by rw [assoc, hfacS, hs₁, comp_id]⟩
        have : IsSplitEpi m.f := ⟨⟨{ section_ := sq.lift, id := sq.fac_right }⟩⟩
        have : IsIso m.f := isIso_of_mono_of_isSplitEpi m.f
        exact ⟨⟨RegularEpi.ofArrowIso
          (Arrow.isoMk (Iso.refl P.A) (asIso m.f) (by dsimp; rw [id_comp, hfacS]))
          heReg.getStruct⟩⟩⟩ }

/-- **JPTWW Subobject Classifier Theorem** (Proposition 3.6): if `G` is a taut comonad on a
category `S` with finite limits and a subobject classifier `c : Subobject.Classifier S`, and
`G.forget` preserves monomorphisms, then `G.Coalgebra` has a subobject classifier. -/
noncomputable def classifierCoalgebra [HasFiniteLimits S] (c : Subobject.Classifier S)
    (G : Comonad S) [(G : S ⥤ S).IsTaut]
    (hmono : ∀ ⦃E₁ E₂ : G.Coalgebra⦄ (m : E₁ ⟶ E₂) [Mono m], Mono m.f) :
    Subobject.Classifier G.Coalgebra := by
  have : HasFiniteLimits G.Coalgebra := hasFiniteLimits_coalgebra_of_isTaut G
  let Ω₀C : G.Coalgebra := G.cofree.obj c.Ω₀
  let t₀ : IsTerminal Ω₀C :=
    IsTerminal.ofUniqueHom (fun E ↦ cofreeLift (c.χ₀ E.A)) fun E k ↦
      cofree_hom_ext (c.isTerminalΩ₀.hom_ext _ _)
  let tMap : Ω₀C ⟶ G.cofree.obj c.Ω := G.cofree.map c.truth
  have : Mono (G.map c.truth) := Functor.IsTaut.map_mono c.truth
  have : Mono tMap.f := inferInstanceAs (Mono (G.map c.truth))
  have : Mono tMap := mono_coalgebra_of_mono_f tMap
  let χG : G.obj c.Ω ⟶ c.Ω := c.χ (G.map c.truth)
  let e : G.cofree.obj c.Ω ⟶ G.cofree.obj c.Ω := cofreeLift (E := G.cofree.obj c.Ω) χG
  have he_adj : e.f ≫ G.ε.app c.Ω = χG := cofreeLift_counit (E := G.cofree.obj c.Ω) χG
  let φOf {U E : G.Coalgebra} (u : U ⟶ E) [Mono u] : E ⟶ G.cofree.obj c.Ω :=
    have : Mono u.f := hmono u
    cofreeLift (E := E) (c.χ u.f)
  have hφ_adj {U E : G.Coalgebra} (u : U ⟶ E) [Mono u] :
      have : Mono u.f := hmono u
      (φOf u).f ≫ G.ε.app c.Ω = c.χ u.f := by
    have : Mono u.f := hmono u
    exact cofreeLift_counit (E := E) (c.χ u.f)
  have hpb_tMap {U E : G.Coalgebra} (u : U ⟶ E) [Mono u] :
      IsPullback u (t₀.from U) (φOf u) tMap ∧
        IsPullback u.f (t₀.from U).f (φOf u).f tMap.f := by
    have : Mono u.f := hmono u
    have : Mono (G.map u.f) := Functor.IsTaut.map_mono u.f
    have : CreatesLimit (cospan (φOf u) tMap) G.forget :=
      createsPullbackOfMonoRight G (φOf u) tMap
    let U' := pullback (φOf u) tMap
    let u' : U' ⟶ E := pullback.fst (φOf u) tMap
    let b' : U' ⟶ Ω₀C := pullback.snd (φOf u) tMap
    have hpbU'S : IsPullback u'.f b'.f (φOf u).f tMap.f :=
      (IsPullback.of_hasPullback (φOf u) tMap).map G.forget
    have hu_comm : u ≫ φOf u = t₀.from U ≫ tMap :=
      cofree_hom_ext (by
        change (u.f ≫ (φOf u).f) ≫ G.ε.app c.Ω = ((t₀.from U).f ≫ G.map c.truth) ≫ G.ε.app c.Ω
        have ht₀_adj : (t₀.from U).f ≫ G.ε.app c.Ω₀ = c.χ₀ U.A :=
          c.isTerminalΩ₀.hom_ext _ _
        rw [assoc, hφ_adj u, assoc, G.ε.naturality, Functor.id_map, ← assoc, ht₀_adj]
        exact (c.isPullback u.f).w)
    let i₁ : U ⟶ U' := pullback.lift u (t₀.from U) hu_comm
    have hi₁ : i₁ ≫ u' = u := pullback.lift_fst _ _ _
    have hu'_commS : u'.f ≫ c.χ u.f = c.χ₀ U'.A ≫ c.truth := by
      have hwS : u'.f ≫ (φOf u).f = b'.f ≫ G.map c.truth := hpbU'S.w
      calc
        u'.f ≫ c.χ u.f = (u'.f ≫ (φOf u).f) ≫ G.ε.app c.Ω := by rw [assoc, hφ_adj u]
        _ = (b'.f ≫ G.map c.truth) ≫ G.ε.app c.Ω := by rw [hwS]
        _ = (b'.f ≫ G.ε.app c.Ω₀) ≫ c.truth := by
            rw [assoc, G.ε.naturality, Functor.id_map, ← assoc]
        _ = c.χ₀ U'.A ≫ c.truth := by congr 1; exact c.isTerminalΩ₀.hom_ext _ _
    let jS : U'.A ⟶ U.A := (c.isPullback u.f).lift u'.f (c.χ₀ U'.A) hu'_commS
    let i₂ : U' ⟶ U := (liftThroughMono u' u jS ((c.isPullback u.f).lift_fst _ _ _)).1
    have hi₂ : i₂ ≫ u = u' := (liftThroughMono u' u jS _).2.2
    have : Mono u' := (IsPullback.of_hasPullback (φOf u) tMap).mono_fst_of_mono
    have h12 : i₁ ≫ i₂ = 𝟙 U := (cancel_mono u).mp (by rw [assoc, hi₂, hi₁, id_comp])
    have h21 : i₂ ≫ i₁ = 𝟙 U' := (cancel_mono u').mp (by rw [assoc, hi₁, hi₂, id_comp])
    let isoU : U ≅ U' := { hom := i₁, inv := i₂, hom_inv_id := h12, inv_hom_id := h21 }
    have hpbC : IsPullback u (t₀.from U) (φOf u) tMap :=
      (IsPullback.of_hasPullback (φOf u) tMap).of_iso' isoU (Iso.refl E) (Iso.refl Ω₀C)
        (Iso.refl _) (by dsimp [isoU]; rw [comp_id]; exact hi₁)
        (t₀.hom_ext _ _) (by simp) (by simp)
    exact ⟨hpbC, hpbC.map G.forget⟩
  have hφ_e {U E : G.Coalgebra} (u : U ⟶ E) [Mono u] : φOf u ≫ e = φOf u := by
    have : Mono u.f := hmono u
    refine cofree_hom_ext ?_
    change ((φOf u).f ≫ e.f) ≫ G.ε.app c.Ω = (φOf u).f ≫ G.ε.app c.Ω
    rw [assoc, he_adj, hφ_adj u]
    have hpaste : IsPullback u.f ((t₀.from U).f ≫ c.χ₀ Ω₀C.A) ((φOf u).f ≫ χG) c.truth :=
      (hpb_tMap u).2.paste_vert (c.isPullback (G.map c.truth))
    have hχ₀ : (t₀.from U).f ≫ c.χ₀ Ω₀C.A = c.χ₀ U.A := c.isTerminalΩ₀.hom_ext _ _
    rw [hχ₀] at hpaste
    exact c.uniq u.f hpaste
  have he_eq_φ : φOf tMap = e := cofree_hom_ext (by rw [he_adj, hφ_adj tMap]; rfl)
  have he_idem : e ≫ e = e := by simpa only [he_eq_φ] using hφ_e tMap
  let ΩC : G.Coalgebra := equalizer e (𝟙 (G.cofree.obj c.Ω))
  let ιΩ : ΩC ⟶ G.cofree.obj c.Ω := equalizer.ι e (𝟙 _)
  let rΩ : G.cofree.obj c.Ω ⟶ ΩC := equalizer.lift e (by rw [comp_id]; exact he_idem)
  have hrι : rΩ ≫ ιΩ = e := equalizer.lift_ι _ _
  have hιe : ιΩ ≫ e = ιΩ := (equalizer.condition e (𝟙 _)).trans (comp_id ιΩ)
  have htMap_e : tMap ≫ e = tMap := cofree_hom_ext (by
    change (G.map c.truth ≫ e.f) ≫ G.ε.app c.Ω = G.map c.truth ≫ G.ε.app c.Ω
    rw [assoc, he_adj]; dsimp only [χG]
    rw [(c.isPullback (G.map c.truth)).w, G.ε.naturality, Functor.id_map]
    congr 1; exact c.isTerminalΩ₀.hom_ext _ _)
  let trueC : Ω₀C ⟶ ΩC := equalizer.lift tMap (htMap_e.trans (comp_id tMap).symm)
  have htrue_ι : trueC ≫ ιΩ = tMap := equalizer.lift_ι _ _
  have : Mono trueC := ⟨fun _ _ h ↦ (cancel_mono tMap).mp (by rw [← htrue_ι, ← assoc, h, assoc])⟩
  have : Mono trueC.f := hmono trueC
  have : Mono ιΩ := equalizer.ι_mono
  have : Mono ιΩ.f := hmono ιΩ
  have hpb_fixedS : IsPullback trueC.f (c.χ₀ Ω₀C.A) (ιΩ.f ≫ G.ε.app c.Ω) c.truth := by
    have hι_adj : ιΩ.f ≫ G.ε.app c.Ω = ιΩ.f ≫ χG := by
      calc
        ιΩ.f ≫ G.ε.app c.Ω = (ιΩ ≫ e).f ≫ G.ε.app c.Ω := by rw [hιe]
        _ = ιΩ.f ≫ χG := by rw [← he_adj]; exact assoc _ _ _
    rw [hι_adj]
    have h : trueC.f ≫ ιΩ.f = G.map c.truth := congrArg Coalgebra.Hom.f htrue_ι
    refine IsPullback.of_isLimit' ⟨by rw [← assoc, h]; exact (c.isPullback (G.map c.truth)).w⟩
      (PullbackCone.IsLimit.mk _
        (fun s ↦ (c.isPullback (G.map c.truth)).lift (s.fst ≫ ιΩ.f) s.snd
          (by rw [assoc]; exact s.condition))
        (fun s ↦ (cancel_mono ιΩ.f).mp (by
          rw [assoc, h]; exact (c.isPullback (G.map c.truth)).lift_fst _ _ _))
        (fun _ ↦ c.isTerminalΩ₀.hom_ext _ _)
        (fun s k hk _ ↦ (cancel_mono trueC.f).mp <|
          hk.trans <| ((cancel_mono ιΩ.f).mp (by
            rw [assoc, h]; exact (c.isPullback (G.map c.truth)).lift_fst _ _ _)).symm))
  exact Subobject.Classifier.mkOfTerminalΩ₀ Ω₀C t₀ ΩC trueC
    (fun {U E} u _ ↦ φOf u ≫ rΩ)
    (fun {U E} u _ ↦ by
      have hχ_ι : (φOf u ≫ rΩ) ≫ ιΩ = φOf u := by rw [assoc, hrι, hφ_e u]
      let pcBot : PullbackCone ιΩ (trueC ≫ ιΩ) :=
        PullbackCone.mk trueC (𝟙 Ω₀C) (id_comp (trueC ≫ ιΩ)).symm
      have hbot_ι : IsPullback trueC (𝟙 Ω₀C) ιΩ (trueC ≫ ιΩ) :=
        IsPullback.of_isLimit (c := pcBot)
          (PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
            (fun s ↦ (cancel_mono ιΩ).mp (by simpa [assoc] using s.condition.symm))
            (fun _ ↦ comp_id _) (fun _ _ _ hm₂ ↦ by simpa using hm₂))
      exact IsPullback.of_bot
        (by rw [comp_id, hχ_ι, htrue_ι]; exact (hpb_tMap u).1)
        ((cancel_mono ιΩ).mp (by rw [assoc, hχ_ι, assoc, htrue_ι]; exact (hpb_tMap u).1.w))
        hbot_ι)
    (fun {U E} u _ ψ hψ ↦ by
      have : Mono u.f := hmono u
      have : CreatesLimit (cospan ψ trueC) G.forget := createsPullbackOfMonoRight G ψ trueC
      have : PreservesLimit (cospan ψ trueC) G.forget :=
        preservesLimit_of_createsLimit_and_hasLimit (cospan ψ trueC) G.forget
      have hψS : IsPullback u.f (t₀.from U).f ψ.f trueC.f := hψ.map G.forget
      have hpasteS :
          IsPullback u.f ((t₀.from U).f ≫ c.χ₀ Ω₀C.A) (ψ.f ≫ ιΩ.f ≫ G.ε.app c.Ω) c.truth :=
        hψS.paste_vert hpb_fixedS
      have hχ₀ : (t₀.from U).f ≫ c.χ₀ Ω₀C.A = c.χ₀ U.A := c.isTerminalΩ₀.hom_ext _ _
      rw [hχ₀] at hpasteS
      have hψ_ι : ψ ≫ ιΩ = φOf u :=
        cofree_hom_ext (by
          change (ψ.f ≫ ιΩ.f) ≫ G.ε.app c.Ω = (φOf u).f ≫ G.ε.app c.Ω
          rw [assoc, hφ_adj u]
          exact c.uniq u.f hpasteS)
      have hχ_ι : (φOf u ≫ rΩ) ≫ ιΩ = φOf u := by rw [assoc, hrι, hφ_e u]
      exact (cancel_mono ιΩ).mp (hψ_ι.trans hχ_ι.symm))

/-- In particular, if `G` preserves weak pullbacks on a category `S` with finite limits and a
subobject classifier, then `G.Coalgebra` has a subobject classifier. -/
theorem hasSubobjectClassifier_coalgebra_of_preservesWeakPullbacks
    [HasFiniteLimits S] [HasSubobjectClassifier S] (G : Comonad S)
    [PaperLib.CategoryTheory.Functor.PreservesWeakPullbacks (G : S ⥤ S)] :
    HasSubobjectClassifier G.Coalgebra := by
  have : (G : S ⥤ S).IsTaut := Functor.PreservesWeakPullbacks.isTaut (G : S ⥤ S)
  exact ⟨⟨classifierCoalgebra HasSubobjectClassifier.exists_classifier.some G
    (fun _ _ m _ ↦ preservesMonomorphisms_forget_of_preservesWeakPullbacks G m)⟩⟩

end Comonad

end TautAndWeakPullbacks

/-! ### 4. Linton's completeness criterion for coalgebra categories -/

section LintonCompleteness

universe w v u

namespace Comonad

variable {S : Type u} [Category.{v} S]

/-- In any category with binary products and coreflexive equalizers, all equalizers exist (via the
graph coreflexive pair `⟨𝟙 X, f⟩, ⟨𝟙 X, g⟩ : X ⇉ X ⨯ Y`). -/
theorem hasEqualizers_of_hasBinaryProducts_of_hasCoreflexiveEqualizers
    {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasCoreflexiveEqualizers C] :
    HasEqualizers C := by
  refine ⟨fun F ↦ ?_⟩
  let X := F.obj WalkingParallelPair.zero
  let Y := F.obj WalkingParallelPair.one
  let f : X ⟶ Y := F.map WalkingParallelPairHom.left
  let g : X ⟶ Y := F.map WalkingParallelPairHom.right
  let gf : X ⟶ X ⨯ Y := Limits.prod.lift (𝟙 X) f
  let gg : X ⟶ X ⨯ Y := Limits.prod.lift (𝟙 X) g
  have : IsCoreflexivePair gf gg :=
    IsCoreflexivePair.mk' Limits.prod.fst (Limits.prod.lift_fst _ _) (Limits.prod.lift_fst _ _)
  have he : equalizer.ι gf gg ≫ f = equalizer.ι gf gg ≫ g := by
    have h := congrArg (fun k ↦ k ≫ Limits.prod.snd) (equalizer.condition gf gg)
    simpa [gf, gg, assoc] using h
  let liftS (s : Fork f g) : s.pt ⟶ equalizer gf gg :=
    equalizer.lift (s.ι : s.pt ⟶ X) (by
      apply Limits.prod.hom_ext
      · simp [gf, gg]
      · simpa [gf, gg, assoc] using s.condition)
  have hlE : IsLimit (Fork.ofι (equalizer.ι gf gg) he) :=
    Fork.IsLimit.mk (Fork.ofι (equalizer.ι gf gg) he) liftS
      (fun s ↦ equalizer.lift_ι (s.ι : s.pt ⟶ X) _)
      (fun s m hm ↦ by
        let m' : s.pt ⟶ equalizer gf gg := m
        have hm' : m' ≫ equalizer.ι gf gg = liftS s ≫ equalizer.ι gf gg :=
          hm.trans (equalizer.lift_ι _ _).symm
        exact equalizer.hom_ext hm')
  exact HasLimit.mk ⟨_, (IsLimit.postcomposeHomEquiv (diagramIsoParallelPair F).symm _).symm hlE⟩

/-- Every coalgebra `E : G.Coalgebra` is the coreflexive equalizer of `G.cofree.map E.a` and
`coalgebraToCofree (G.cofree.obj E.A)`. -/
def isLimitBeckCoreflexiveFork {G : Comonad S} (E : G.Coalgebra) :
    IsLimit (Fork.ofι (f := G.cofree.map E.a) (g := coalgebraToCofree (G.cofree.obj E.A))
      (coalgebraToCofree E) (by ext1; exact E.coassoc.symm)) :=
  Fork.IsLimit.mk _
    (fun s ↦
      { f := s.ι.f ≫ G.ε.app E.A
        h := by
          let ιf : s.pt.A ⟶ G.obj E.A := s.ι.f
          have hs : (ιf ≫ G.map E.a) ≫ G.ε.app (G.obj E.A) =
              (ιf ≫ G.δ.app E.A) ≫ G.ε.app (G.obj E.A) :=
            congrArg (fun k ↦ k.f ≫ G.ε.app (G.obj E.A)) s.condition
          rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, assoc _ (G.δ.app E.A),
            G.left_counit, comp_id] at hs
          calc
            s.pt.a ≫ G.map (ιf ≫ G.ε.app E.A)
              = (s.pt.a ≫ G.map ιf) ≫ G.map (G.ε.app E.A) := by rw [G.map_comp, assoc]
            _ = (ιf ≫ G.δ.app E.A) ≫ G.map (G.ε.app E.A) := by
                have hι : s.pt.a ≫ G.map ιf = ιf ≫ G.δ.app E.A := s.ι.h
                rw [hι]
            _ = ιf := by rw [assoc, G.right_counit, comp_id]
            _ = (ιf ≫ G.ε.app E.A) ≫ E.a := hs.symm })
    (fun s ↦ by
      ext1
      let ιf : s.pt.A ⟶ G.obj E.A := s.ι.f
      have hs : (ιf ≫ G.map E.a) ≫ G.ε.app (G.obj E.A) =
          (ιf ≫ G.δ.app E.A) ≫ G.ε.app (G.obj E.A) :=
        congrArg (fun k ↦ k.f ≫ G.ε.app (G.obj E.A)) s.condition
      rw [assoc, G.ε.naturality, Functor.id_map, ← assoc, assoc _ (G.δ.app E.A),
        G.left_counit, comp_id] at hs
      exact hs)
    (fun s m hm ↦ by
      ext1
      let mf : s.pt.A ⟶ E.A := m.f
      have hm' : mf ≫ E.a = s.ι.f := congrArg Coalgebra.Hom.f hm
      calc
        mf = mf ≫ E.a ≫ G.ε.app E.A := by rw [E.counit, comp_id]
        _ = (mf ≫ E.a) ≫ G.ε.app E.A := (assoc _ _ _).symm
        _ = s.ι.f ≫ G.ε.app E.A := by rw [hm'])

/-- Products of shape `J` exist in `G.Coalgebra` whenever `S` has products of shape `J` and
`G.Coalgebra` has coreflexive equalizers (Linton). -/
theorem hasProductsOfShape_coalgebra_of_hasCoreflexiveEqualizers {J : Type w} (G : Comonad S)
    [HasLimitsOfShape (Discrete J) S] [HasCoreflexiveEqualizers G.Coalgebra] :
    HasLimitsOfShape (Discrete J) G.Coalgebra := by
  have : PreservesLimitsOfShape (Discrete J) G.cofree := G.adj.rightAdjoint_preservesLimits.1
  refine ⟨fun F ↦ ?_⟩
  let E (j : J) : G.Coalgebra := F.obj ⟨j⟩
  have : HasProduct (fun j : J ↦ G.cofree.obj (E j).A) := by
    let hc := isLimitOfPreserves G.cofree (limit.isLimit (Discrete.functor fun j : J ↦ (E j).A))
    exact HasLimit.mk ⟨_, (IsLimit.postcomposeHomEquiv
      (Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _) _).symm hc⟩
  have : HasProduct (fun j : J ↦ G.cofree.obj (G.obj (E j).A)) := by
    let hc := isLimitOfPreserves G.cofree
      (limit.isLimit (Discrete.functor fun j : J ↦ G.obj (E j).A))
    exact HasLimit.mk ⟨_, (IsLimit.postcomposeHomEquiv
      (Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _) _).symm hc⟩
  let P₀ := ∏ᶜ fun j : J ↦ G.cofree.obj (E j).A
  let P₁ := ∏ᶜ fun j : J ↦ G.cofree.obj (G.obj (E j).A)
  let u : P₀ ⟶ P₁ := Pi.lift fun j ↦ Pi.π _ j ≫ G.cofree.map (E j).a
  let v : P₀ ⟶ P₁ := Pi.lift fun j ↦ Pi.π _ j ≫ coalgebraToCofree (G.cofree.obj (E j).A)
  let r : P₁ ⟶ P₀ := Pi.lift fun j ↦ Pi.π _ j ≫ G.cofree.map (G.ε.app (E j).A)
  have : IsCoreflexivePair u v := IsCoreflexivePair.mk' r
    (Limits.Pi.hom_ext _ _ fun j ↦ by
      rw [assoc, Pi.lift_comp_π, ← assoc, Pi.lift_comp_π, assoc, ← G.cofree.map_comp,
        (E j).counit, G.cofree.map_id, comp_id, id_comp])
    (Limits.Pi.hom_ext _ _ fun j ↦ by
      rw [assoc, Pi.lift_comp_π, ← assoc, Pi.lift_comp_π, assoc]
      have hrt : coalgebraToCofree (G.cofree.obj (E j).A) ≫ G.cofree.map (G.ε.app (E j).A) =
          𝟙 (G.cofree.obj (E j).A) := by
        ext1; exact G.right_counit (E j).A
      rw [hrt, comp_id, id_comp])
  let P := equalizer u v
  let ιP : P ⟶ P₀ := equalizer.ι u v
  let fkE (j : J) :=
    Fork.ofι (f := G.cofree.map (E j).a) (g := coalgebraToCofree (G.cofree.obj (E j).A))
      (ιP ≫ Pi.π _ j) (by
        have hc := congrArg (fun k ↦ k ≫ Pi.π _ j) (equalizer.condition u v)
        simpa [u, v, assoc] using hc)
  let proj (j : J) : P ⟶ E j := (isLimitBeckCoreflexiveFork (E j)).lift (fkE j)
  have hlP : IsLimit (Fan.mk P proj) := Fan.IsLimit.mk (Fan.mk P proj)
    (fun s ↦ equalizer.lift (Pi.lift fun j ↦ s.proj j ≫ coalgebraToCofree (E j)) (by
      refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
      rw [assoc, Pi.lift_comp_π, assoc, Pi.lift_comp_π, ← assoc, Pi.lift_comp_π, ← assoc,
        Pi.lift_comp_π, assoc, assoc]
      congr 1; ext1; exact (E j).coassoc.symm))
    (fun s j ↦ by
      apply (CategoryTheory.cancel_mono (coalgebraToCofree (E j))).mp
      have hproj : proj j ≫ coalgebraToCofree (E j) = ιP ≫ Pi.π _ j :=
        (isLimitBeckCoreflexiveFork (E j)).fac (fkE j) .zero
      change (equalizer.lift _ _ ≫ proj j) ≫ coalgebraToCofree (E j) =
        s.proj j ≫ coalgebraToCofree (E j)
      rw [assoc, hproj, ← assoc, equalizer.lift_ι, Pi.lift_comp_π])
    (fun s m hm ↦ equalizer.hom_ext <| Limits.Pi.hom_ext _ _ fun j ↦ by
      have hproj : proj j ≫ coalgebraToCofree (E j) = ιP ≫ Pi.π _ j :=
        (isLimitBeckCoreflexiveFork (E j)).fac (fkE j) .zero
      have hmj : m ≫ proj j = s.proj j := hm j
      rw [equalizer.lift_ι, Pi.lift_comp_π, ← hmj, assoc, ← hproj, ← assoc])
  exact HasLimit.mk ⟨_, (IsLimit.postcomposeHomEquiv
    (Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _) _).symm hlP⟩

/-- **Linton's Finite Completeness Criterion**: if `S` has finite products and `G.Coalgebra` has
coreflexive equalizers, then `G.Coalgebra` has finite limits. -/
theorem hasFiniteLimits_coalgebra_of_hasCoreflexiveEqualizers [HasFiniteProducts S]
    (G : Comonad S) [HasCoreflexiveEqualizers G.Coalgebra] :
    HasFiniteLimits G.Coalgebra := by
  have : HasTerminal G.Coalgebra :=
    hasProductsOfShape_coalgebra_of_hasCoreflexiveEqualizers (J := PEmpty.{1}) G
  have : HasBinaryProducts G.Coalgebra :=
    hasProductsOfShape_coalgebra_of_hasCoreflexiveEqualizers (J := WalkingPair) G
  have : HasFiniteProducts G.Coalgebra := hasFiniteProducts_of_has_binary_and_terminal
  have : HasEqualizers G.Coalgebra :=
    hasEqualizers_of_hasBinaryProducts_of_hasCoreflexiveEqualizers
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- **Linton's Completeness Criterion**: if `S` has binary products and products of size `w` and
`G.Coalgebra` has coreflexive equalizers, then `G.Coalgebra` has all limits of size `w`. -/
theorem hasLimitsOfSize_coalgebra_of_hasCoreflexiveEqualizers [HasBinaryProducts S]
    [HasProducts.{w} S] (G : Comonad S) [HasCoreflexiveEqualizers G.Coalgebra] :
    HasLimitsOfSize.{w, w} G.Coalgebra := by
  have : HasBinaryProducts G.Coalgebra :=
    hasProductsOfShape_coalgebra_of_hasCoreflexiveEqualizers (J := WalkingPair) G
  have : HasEqualizers G.Coalgebra :=
    hasEqualizers_of_hasBinaryProducts_of_hasCoreflexiveEqualizers
  have hP : ∀ J : Type w, HasLimitsOfShape (Discrete J) G.Coalgebra :=
    fun J ↦ hasProductsOfShape_coalgebra_of_hasCoreflexiveEqualizers (J := J) G
  exact ⟨fun J _ ↦ ⟨fun F ↦ hasLimit_of_equalizer_and_product F⟩⟩

/-- Every crude comonad on a category `S` with coreflexive equalizers has coreflexive equalizers in
`G.Coalgebra`. -/
theorem hasCoreflexiveEqualizers_coalgebra_of_isCrude [HasCoreflexiveEqualizers S]
    {G : Comonad S} (hG : G.IsCrude) : HasCoreflexiveEqualizers G.Coalgebra := by
  refine ⟨fun {E₁ E₂} f g _ ↦ ?_⟩
  let r := commonRetraction f g
  have hfr : f.f ≫ r.f = 𝟙 E₁.A := congrArg Coalgebra.Hom.f (left_comp_retraction f g)
  have hgr : g.f ≫ r.f = 𝟙 E₁.A := congrArg Coalgebra.Hom.f (right_comp_retraction f g)
  have : IsCoreflexivePair f.f g.f := IsCoreflexivePair.mk' r.f hfr hgr
  have : IsCoreflexivePair (G.map f.f) (G.map g.f) :=
    IsCoreflexivePair.mk' (G.map r.f)
      (by rw [← G.map_comp, hfr, G.map_id])
      (by rw [← G.map_comp, hgr, G.map_id])
  let e₁ : parallelPair f g ⋙ G.forget ≅ parallelPair f.f g.f :=
    diagramIsoParallelPair (parallelPair f g ⋙ G.forget)
  let e₂ : (parallelPair f g ⋙ G.forget) ⋙ (G : S ⥤ S) ≅ parallelPair (G.map f.f) (G.map g.f) :=
    diagramIsoParallelPair ((parallelPair f g ⋙ G.forget) ⋙ (G : S ⥤ S))
  have : PreservesLimit (parallelPair f g ⋙ G.forget) (G : S ⥤ S) :=
    preservesLimit_of_iso_diagram (G : S ⥤ S) e₁.symm
  have : PreservesLimit ((parallelPair f g ⋙ G.forget) ⋙ (G : S ⥤ S)) (G : S ⥤ S) :=
    preservesLimit_of_iso_diagram (G : S ⥤ S) e₂.symm
  have : CreatesLimit (parallelPair f g) G.forget := Comonad.forgetCreatesLimit (parallelPair f g)
  have : HasLimit (parallelPair f g ⋙ G.forget) := hasLimit_of_iso e₁.symm
  exact hasLimit_of_created (parallelPair f g) G.forget

/-- A crude comonad on `[HasFiniteLimits S]` has finite limits in `G.Coalgebra`. -/
theorem hasFiniteLimits_coalgebra_of_isCrude [HasFiniteLimits S] {G : Comonad S} (hG : G.IsCrude) :
    HasFiniteLimits G.Coalgebra :=
  have := hasCoreflexiveEqualizers_coalgebra_of_isCrude hG
  hasFiniteLimits_coalgebra_of_hasCoreflexiveEqualizers G

instance instHasFiniteLimitsCoalgebraOfIsCrude [HasFiniteLimits S] (G : Comonad S) [G.IsCrude] :
    HasFiniteLimits G.Coalgebra :=
  hasFiniteLimits_coalgebra_of_isCrude ‹G.IsCrude›

/-- A crude comonad on a complete category `S` has a complete category of coalgebras. -/
theorem hasLimitsOfSize_coalgebra_of_isCrude [HasFiniteLimits S] [HasProducts.{w} S]
    {G : Comonad S} (hG : G.IsCrude) : HasLimitsOfSize.{w, w} G.Coalgebra :=
  have := hasCoreflexiveEqualizers_coalgebra_of_isCrude hG
  hasLimitsOfSize_coalgebra_of_hasCoreflexiveEqualizers G
end Comonad
end LintonCompleteness
end CategoryTheory
