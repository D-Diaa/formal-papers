module

public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

import PaperLib.CategoryTheory.RegularCategory.Coslice
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Homological Categories and Slice Exactness Stability

This module develops Borceux--Bourn homological categories (pointed, regular, Bourn-protomodular
categories) together with their equivalence with pointed regular pointed-protomodular categories,
their relationship to semi-abelian and abelian categories, and the slice (`Over X`) stability of
regular epimorphisms, regularity, Bourn protomodularity, homologicality over initial objects, and
Barr exactness:

1. Definition of `CategoryTheory.IsHomological` and its characterization via pointed
   protomodularity (`CategoryTheory.isHomological_iff_isProtomodular`), showing that semi-abelian
   and abelian categories are homological and that a category with zero morphisms, binary
   coproducts, and cokernels is semi-abelian if and only if it is both homological and Barr-exact.
2. Characterization of regular epimorphisms in `Over X` via `Over.forget X` when `C` has binary
   products, inheritance of regularity by `Over X`, and preservation of regular epimorphisms by
   slice pullback functors `Over.pullback p`.
3. Inheritance of Bourn protomodularity by `Over X` via conservative pullback-preserving reflection
   along `Over.forget X` (`CategoryTheory.IsBournProtomodular.of_reflectsIsomorphisms`), and
   homologicality of `Over I` whenever `I` is initial in a regular Bourn-protomodular category.
4. Projection of internal equivalence relations and lifting of kernel pairs along `Over.forget B`,
   establishing Barr exactness of every slice category `Over B` of a Barr-exact category `C`,
   accompanied by nontrivial positive and negative witnesses.

## Main declarations
- `CategoryTheory.IsHomological`, `CategoryTheory.isHomological_iff`,
  `CategoryTheory.isHomological_iff_isProtomodular`: Borceux--Bourn homological categories and
  their pointed-protomodular characterization.
- `CategoryTheory.IsSemiAbelian.isHomological`, `CategoryTheory.isHomological_of_abelian`,
  `CategoryTheory.isSemiAbelian_iff_isHomological_and_isBarrExact`: semi-abelian and abelian
  homologicality and exactness decomposition of semi-abelian categories.
- `CategoryTheory.Over.isRegularEpi_iff_left`, `CategoryTheory.Over.regular`,
  `CategoryTheory.Over.pullback_preserves_isRegularEpi`: regular epimorphisms and regularity in
  slice categories `Over X`.
- `CategoryTheory.IsBournProtomodular.over`, `CategoryTheory.IsHomological.over_of_isInitial`,
  `CategoryTheory.IsHomological.over_initial`: slice stability of Bourn protomodularity and
  homologicality over initial objects.
- `CategoryTheory.IsInternalEqRel.left_of_over`, `CategoryTheory.Over.isKernelPair_homMk`,
  `CategoryTheory.Over.isBarrExact`: slice stability of Barr exactness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory

section HomologicalCategories
universe v u
variable {C : Type u} [Category.{v} C]

variable (C) in
/-- A category `C` is homological in the sense of Borceux and Bourn if it has a zero object, is a
regular category, and admits pullbacks making `C` Bourn-protomodular. -/
def IsHomological : Prop :=
  HasZeroObject C ∧ Regular C ∧ ∃ (hp : HasPullbacks C), @IsBournProtomodular C _ hp

/-- Definitional characterization of `CategoryTheory.IsHomological`. -/
@[grind =]
lemma isHomological_iff :
    IsHomological C ↔
      HasZeroObject C ∧ Regular C ∧ ∃ (hp : HasPullbacks C), @IsBournProtomodular C _ hp :=
  Iff.rfl

/-- In a category `C` with pullbacks, `IsHomological C` holds if and only if `C` has a zero object,
is a regular category, and is Bourn-protomodular. -/
lemma isHomological_iff_of_hasPullbacks [HasPullbacks C] :
    IsHomological C ↔ HasZeroObject C ∧ Regular C ∧ IsBournProtomodular C :=
  ⟨fun ⟨hz, hr, _, hb⟩ ↦ ⟨hz, hr, hb⟩, fun ⟨hz, hr, hb⟩ ↦ ⟨hz, hr, inferInstance, hb⟩⟩

/-- Every homological category has a zero object. -/
lemma IsHomological.hasZeroObject (h : IsHomological C) : HasZeroObject C := h.1

/-- Every homological category is a regular category. -/
lemma IsHomological.regular (h : IsHomological C) : Regular C := h.2.1

/-- Every homological category has finite limits. -/
lemma IsHomological.hasFiniteLimits (h : IsHomological C) : HasFiniteLimits C :=
  h.regular.toHasFiniteLimits

/-- Every homological category has pullbacks. -/
lemma IsHomological.hasPullbacks (h : IsHomological C) : HasPullbacks C := h.2.2.choose

/-- Every homological category (with a given `HasPullbacks C` instance) is Bourn-protomodular. -/
lemma IsHomological.isBournProtomodular [HasPullbacks C] (h : IsHomological C) :
    IsBournProtomodular C :=
  h.2.2.choose_spec

/-- Construct `IsHomological C` from `HasZeroObject C`, `Regular C`, and
`IsBournProtomodular C`. -/
lemma IsHomological.mk' [HasZeroObject C] [Regular C] (hB : IsBournProtomodular C) :
    IsHomological C :=
  ⟨‹HasZeroObject C›, ‹Regular C›, inferInstance, hB⟩

/-- Every homological category with zero morphisms is pointed-protomodular. -/
lemma IsHomological.isProtomodular [HasZeroMorphisms C] (h : IsHomological C) :
    IsProtomodular C := by
  have := h.hasZeroObject
  have := h.regular
  exact h.isBournProtomodular.isProtomodular

/-- A category `C` with zero morphisms is homological if and only if it has a zero object, is a
regular category, and is pointed-protomodular. -/
lemma isHomological_iff_isProtomodular [HasZeroMorphisms C] :
    IsHomological C ↔ HasZeroObject C ∧ Regular C ∧ IsProtomodular C := by
  refine ⟨fun h ↦ ⟨h.hasZeroObject, h.regular, h.isProtomodular⟩, fun ⟨hz, hr, hp⟩ ↦ ?_⟩
  have := hz
  have := hr
  exact IsHomological.mk' hp.isBournProtomodular

/-- Every semi-abelian category (with zero morphisms) is homological. -/
lemma IsSemiAbelian.isHomological [HasZeroMorphisms C] (h : IsSemiAbelian C) :
    IsHomological C :=
  isHomological_iff_isProtomodular.mpr ⟨h.hasZeroObject, h.regular, h.isProtomodular⟩

variable (C) in
/-- Every abelian category is homological. -/
lemma isHomological_of_abelian [Abelian C] : IsHomological C :=
  (isSemiAbelian_of_abelian C).isHomological

/-- A category `C` with zero morphisms, binary coproducts, and cokernels is semi-abelian if and
only if it is both homological and Barr-exact. -/
lemma isSemiAbelian_iff_isHomological_and_isBarrExact
    [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasCokernels C] :
    IsSemiAbelian C ↔ IsHomological C ∧ IsBarrExact C :=
  ⟨fun h ↦ ⟨h.isHomological, h.isBarrExact⟩,
    fun ⟨hh, hb⟩ ↦
      isSemiAbelian_iff.mpr ⟨⟨hh.hasZeroObject⟩, hh.isProtomodular, hb, inferInstance,
        inferInstance⟩⟩

/-- Positive non-vacuity witness: `GrpCat.{0}` is a nontrivial homological category. -/
lemma exists_nontrivial_isHomological :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Nontrivial C), IsHomological C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, GrpCat.isSemiAbelian.isHomological⟩

/-- Negative non-tautology witness: the discrete category `Discrete Bool` is not homological, as it
admits no zero object. -/
lemma not_isHomological_discrete_bool : ¬ IsHomological (Discrete Bool) := by
  intro h
  obtain ⟨⟨b⟩, hTo, _⟩ := h.hasZeroObject.zero
  exact Bool.false_ne_true
    ((Discrete.eq_of_hom (hTo ⟨false⟩).some.default).symm.trans
      (Discrete.eq_of_hom (hTo ⟨true⟩).some.default))

end HomologicalCategories

section OverRegularAndProtomodular
universe v u
variable {C : Type u} [Category.{v} C]

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- A morphism `f : A ⟶ B` in the slice category `Over X` is a regular epimorphism whenever its
underlying morphism `f.left` is a regular epimorphism in `C`. -/
lemma Over.isRegularEpi_of_left {X : C} {A B : Over X} (f : A ⟶ B) [IsRegularEpi f.left] :
    IsRegularEpi f := by
  let r := IsRegularEpi.getStruct f.left
  have := r.epi
  let W₀ : Over X := Over.mk (r.left ≫ A.hom)
  let g₁ : W₀ ⟶ A := Over.homMk r.left rfl
  have hg₂_w : r.right ≫ A.hom = W₀.hom := by
    dsimp only [W₀, Over.mk_hom]
    rw [← Over.w f, ← assoc, ← r.w, assoc]
  let g₂ : W₀ ⟶ A := Over.homMk r.right hg₂_w
  have hw : g₁ ≫ f = g₂ ≫ f := Over.OverMorphism.ext r.w
  let cLeft (s : Cofork g₁ g₂) : Cofork r.left r.right :=
    Cofork.ofπ s.π.left (by
      simpa only [g₁, g₂, Over.comp_left, Over.homMk_left] using
        congr_arg Over.Hom.left s.condition)
  have hfac_left (s : Cofork g₁ g₂) : f.left ≫ r.isColimit.desc (cLeft s) = s.π.left :=
    Cofork.IsColimit.π_desc r.isColimit
  have hdesc_w (s : Cofork g₁ g₂) : r.isColimit.desc (cLeft s) ≫ s.pt.hom = B.hom := by
    rw [← cancel_epi f.left, ← assoc, hfac_left s, Over.w s.π, Over.w f]
  exact ⟨⟨{
    W := W₀
    left := g₁
    right := g₂
    w := hw
    isColimit := Cofork.IsColimit.mk _
      (fun s ↦ Over.homMk (r.isColimit.desc (cLeft s)) (hdesc_w s))
      (fun s ↦ Over.OverMorphism.ext (hfac_left s))
      (fun s m hm ↦ Over.OverMorphism.ext ((cancel_epi f.left).mp
        ((congr_arg Over.Hom.left hm).trans (hfac_left s).symm))) }⟩⟩

/-- In a category `C` with binary products, the forgetful functor `Over.forget X : Over X ⥤ C`
preserves regular epimorphisms. -/
lemma Over.isRegularEpi_left_of_isRegularEpi [HasBinaryProducts C] {X : C} {A B : Over X}
    (f : A ⟶ B) [IsRegularEpi f] : IsRegularEpi f.left := by
  let r := IsRegularEpi.getStruct f
  have : PreservesColimitsOfSize.{v, v} (Over.forget X) :=
    (Over.forgetAdjStar X).leftAdjoint_preservesColimits
  let hc := isColimitCoforkMapOfIsColimit (Over.forget X) _ r.isColimit
  exact ⟨⟨{
    W := r.W.left
    left := r.left.left
    right := r.right.left
    w := congr_arg Over.Hom.left r.w
    isColimit := hc }⟩⟩

/-- In a category `C` with binary products, a morphism `f` in `Over X` is a regular epimorphism if
and only if `f.left` is a regular epimorphism in `C`. -/
@[simp, grind =]
lemma Over.isRegularEpi_iff_left [HasBinaryProducts C] {X : C} {A B : Over X} (f : A ⟶ B) :
    IsRegularEpi f ↔ IsRegularEpi f.left :=
  ⟨fun _ ↦ Over.isRegularEpi_left_of_isRegularEpi f, fun _ ↦ Over.isRegularEpi_of_left f⟩

/-- Every slice category `Over X` of a regular category `C` is a regular category. -/
theorem Over.regular [Regular C] (X : C) : Regular (Over X) where
  hasCoequalizer_of_isKernelPair {_ _ _ f g₁ g₂} hkp := by
    have hkpC : IsKernelPair f.left g₁.left g₂.left := hkp.map (Over.forget X)
    have hcoeq : HasColimit (parallelPair g₁.left g₂.left) :=
      Regular.hasCoequalizer_of_isKernelPair hkpC
    have : HasColimit (parallelPair g₁ g₂ ⋙ Over.forget X) :=
      @hasColimit_of_iso _ _ _ _ (parallelPair g₁.left g₂.left) (parallelPair g₁ g₂ ⋙ Over.forget X)
        hcoeq (diagramIsoParallelPair (parallelPair g₁ g₂ ⋙ Over.forget X))
    exact Over.hasColimit_of_hasColimit_comp_forget (parallelPair g₁ g₂)
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback {_ _ _ _ _ _ _ _} sq hg := by
        rw [MorphismProperty.regularEpi_iff, Over.isRegularEpi_iff_left] at hg ⊢
        exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback
          (sq.map (Over.forget X)) hg }

/-- In a regular category `C`, the slice pullback functor `Over.pullback p : Over B ⥤ Over E` along
any morphism `p : E ⟶ B` preserves regular epimorphisms. -/
lemma Over.pullback_preserves_isRegularEpi [Regular C] {E B : C} (p : E ⟶ B)
    {X Y : Over B} (f : X ⟶ Y) [IsRegularEpi f] :
    IsRegularEpi ((Over.pullback p).map f) := by
  have hf : IsRegularEpi f.left := (Over.isRegularEpi_iff_left f).mp inferInstance
  rw [Over.isRegularEpi_iff_left]
  have hsq : IsPullback (Limits.pullback.fst X.hom p) (((Over.pullback p).map f).left)
      f.left (Limits.pullback.fst Y.hom p) := by
    refine IsPullback.of_bot ?_
      (by simp only [Over.pullback_obj_left, Over.pullback_map_left, limit.lift_π,
        PullbackCone.mk_pt, PullbackCone.mk_π_app])
      (IsPullback.of_hasPullback Y.hom p)
    simpa only [Over.pullback_obj_left, Over.pullback_map_left, limit.lift_π, PullbackCone.mk_pt,
      PullbackCone.mk_π_app, Over.w f] using IsPullback.of_hasPullback X.hom p
  exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback hsq hf

/-- Every slice category `Over X` of a Bourn-protomodular category `C` with pullbacks is
Bourn-protomodular. -/
lemma IsBournProtomodular.over [HasPullbacks C] (hC : IsBournProtomodular C) (X : C) :
    IsBournProtomodular (Over X) := by
  have : (Over.forget X).ReflectsIsomorphisms :=
    ⟨fun {_ _} f hf ↦ by
      have : IsIso f.left := hf
      exact (Over.isoMk (asIso f.left) (Over.w f)).isIso_hom⟩
  exact IsBournProtomodular.of_reflectsIsomorphisms (Over.forget X) hC

private lemma isZero_over_mk_id_of_isInitial {I : C} (hI : IsInitial I) :
    IsZero (Over.mk (𝟙 I)) where
  unique_to Y :=
    ⟨⟨Over.homMk (hI.to Y.left) (hI.hom_ext _ _)⟩,
      fun _ ↦ Over.OverMorphism.ext (hI.hom_ext _ _)⟩
  unique_from Y :=
    ⟨⟨Over.homMk Y.hom (comp_id _)⟩,
      fun m ↦ Over.OverMorphism.ext ((comp_id m.left).symm.trans (Over.w m))⟩

private lemma hasZeroObject_over_of_isInitial {I : C} (hI : IsInitial I) :
    HasZeroObject (Over I) :=
  ⟨⟨Over.mk (𝟙 I), isZero_over_mk_id_of_isInitial hI⟩⟩

/-- If `C` is a regular Bourn-protomodular category and `I` is an initial object of `C`, then the
slice category `Over I` is homological. -/
lemma IsHomological.over_of_isInitial [Regular C] (hB : IsBournProtomodular C)
    {I : C} (hI : IsInitial I) : IsHomological (Over I) :=
  ⟨hasZeroObject_over_of_isInitial hI, Over.regular I, inferInstance, hB.over I⟩

/-- If `C` is a regular Bourn-protomodular category with an initial object, then the slice category
`Over (⊥_ C)` is homological. -/
lemma IsHomological.over_initial [Regular C] [HasInitial C] (hB : IsBournProtomodular C) :
    IsHomological (Over (⊥_ C)) :=
  IsHomological.over_of_isInitial hB initialIsInitial

end OverRegularAndProtomodular

section OverBarrExact
universe v u
variable {C : Type u} [Category.{v} C]

/-- Forgetting from the slice category `Over B` to `C` sends any internal equivalence relation
`r₁, r₂ : R ⟶ X` in `Over B` to an internal equivalence relation `r₁.left, r₂.left` in `C`. -/
lemma IsInternalEqRel.left_of_over {B : C} {R X : Over B} {r₁ r₂ : R ⟶ X}
    (hr : IsInternalEqRel r₁ r₂) : IsInternalEqRel r₁.left r₂.left := by
  refine (isInternalEqRel_iff r₁.left r₂.left).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro W u v hu₁ hu₂
    have hu_hom : u ≫ R.hom = v ≫ R.hom := by
      rw [← Over.w r₁, ← assoc, hu₁, assoc]
    let W₀ : Over B := Over.mk (u ≫ R.hom)
    let u₀ : W₀ ⟶ R := Over.homMk u rfl
    let v₀ : W₀ ⟶ R := Over.homMk v hu_hom.symm
    exact congr_arg Over.Hom.left
      (hr.hom_ext (Over.OverMorphism.ext hu₁) (Over.OverMorphism.ext hu₂) : u₀ = v₀)
  · obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
    exact ⟨δ.left, congr_arg Over.Hom.left hδ₁, congr_arg Over.Hom.left hδ₂⟩
  · obtain ⟨σ, hσ₁, hσ₂⟩ := hr.symm
    exact ⟨σ.left, congr_arg Over.Hom.left hσ₁, congr_arg Over.Hom.left hσ₂⟩
  · intro W a b hab
    have hab_hom : b ≫ R.hom = a ≫ R.hom := by
      rw [← Over.w r₁, ← assoc, ← hab, assoc, Over.w r₂, Over.w r₁]
    let W₀ : Over B := Over.mk (a ≫ R.hom)
    let a₀ : W₀ ⟶ R := Over.homMk a rfl
    let b₀ : W₀ ⟶ R := Over.homMk b hab_hom
    obtain ⟨c, hc₁, hc₂⟩ := hr.trans a₀ b₀ (Over.OverMorphism.ext hab)
    exact ⟨c.left, congr_arg Over.Hom.left hc₁, congr_arg Over.Hom.left hc₂⟩

/-- Given morphisms `r₁, r₂ : R ⟶ X` in `Over B` and a factorization `π ≫ z = X.hom` in `C` such
that `(r₁.left, r₂.left)` is a kernel pair of `π` in `C`, `(r₁, r₂)` is a kernel pair of
`Over.homMk π hz : X ⟶ Over.mk z` in `Over B`. -/
lemma Over.isKernelPair_homMk {B : C} {R X : Over B} {r₁ r₂ : R ⟶ X}
    {Z₀ : C} {π : X.left ⟶ Z₀} {z : Z₀ ⟶ B} (hz : π ≫ z = X.hom)
    (hkp : IsKernelPair π r₁.left r₂.left) :
    IsKernelPair (Over.homMk π hz : X ⟶ Over.mk z) r₁ r₂ := by
  have hq_w : r₁ ≫ (Over.homMk π hz : X ⟶ Over.mk z) = r₂ ≫ Over.homMk π hz :=
    Over.OverMorphism.ext hkp.w
  have hs_cond (s : PullbackCone (Over.homMk π hz : X ⟶ Over.mk z) (Over.homMk π hz)) :
      s.fst.left ≫ π = s.snd.left ≫ π := by
    simpa only [Over.comp_left, Over.homMk_left] using congr_arg Over.Hom.left s.condition
  exact ⟨⟨hq_w⟩, ⟨PullbackCone.IsLimit.mk hq_w
    (fun s ↦ Over.homMk (hkp.lift s.fst.left s.snd.left (hs_cond s))
      (by rw [← Over.w r₁, ← assoc, hkp.lift_fst, Over.w s.fst]))
    (fun s ↦ Over.OverMorphism.ext (hkp.lift_fst _ _ _))
    (fun s ↦ Over.OverMorphism.ext (hkp.lift_snd _ _ _))
    (fun s m hm₁ hm₂ ↦ Over.OverMorphism.ext (hkp.hom_ext
      ((congr_arg Over.Hom.left hm₁).trans (hkp.lift_fst _ _ _).symm)
      ((congr_arg Over.Hom.left hm₂).trans (hkp.lift_snd _ _ _).symm)))⟩⟩

/-- Every slice category `Over B` of a Barr-exact category `C` is Barr-exact. -/
theorem Over.isBarrExact (hC : IsBarrExact C) (B : C) : IsBarrExact (Over B) := by
  have : Regular C := hC.regular
  refine isBarrExact_iff.mpr ⟨⟨Over.regular B⟩, fun {R X} r₁ r₂ hr ↦ ?_⟩
  obtain ⟨Y₀, q₀, hkp₀⟩ := hC.exists_isKernelPair hr.left_of_over
  have : HasCoequalizer r₁.left r₂.left := Regular.hasCoequalizer_of_isKernelPair hkp₀
  let π₀ := coequalizer.π r₁.left r₂.left
  have hkp_π₀ : IsKernelPair π₀ r₁.left r₂.left := by
    have hq₀ : π₀ ≫ coequalizer.desc q₀ hkp₀.w = q₀ := coequalizer.π_desc q₀ hkp₀.w
    rw [← hq₀] at hkp₀
    exact hkp₀.cancel_right (coequalizer.condition r₁.left r₂.left)
  have hX_cond : r₁.left ≫ X.hom = r₂.left ≫ X.hom := (Over.w r₁).trans (Over.w r₂).symm
  exact ⟨Over.mk (coequalizer.desc X.hom hX_cond),
    Over.homMk π₀ (coequalizer.π_desc X.hom hX_cond),
    Over.isKernelPair_homMk (coequalizer.π_desc X.hom hX_cond) hkp_π₀⟩

end OverBarrExact

section OverWitnesses

/-- Positive non-vacuity witness: the slice category `Over (⊥_ GrpCat.{0})` over the initial group
object is a nontrivial regular, Bourn-protomodular, homological, and Barr-exact category. -/
lemma Over.exists_nontrivial_isHomological_and_isBarrExact :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Regular C) (_ : HasInitial C)
      (_ : Nontrivial (Over (⊥_ C))),
      Regular (Over (⊥_ C)) ∧ IsBournProtomodular (Over (⊥_ C)) ∧
        IsHomological (Over (⊥_ C)) ∧ IsBarrExact (Over (⊥_ C)) := by
  let I : GrpCat.{0} := ⊥_ GrpCat.{0}
  have hswap : (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
  have hNt : Nontrivial (Over I) :=
    ⟨Over.mk (0 : GrpCat.of PUnit ⟶ I),
      Over.mk (0 : GrpCat.of (Equiv.Perm (Fin 3)) ⟶ I), fun h ↦ by
      let isoL : GrpCat.of PUnit ≅ GrpCat.of (Equiv.Perm (Fin 3)) :=
        eqToIso (congrArg Comma.left h)
      have hEq : isoL.inv (Equiv.swap 0 1) = isoL.inv 1 := Subsingleton.elim _ _
      have hSwapOne : (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) = 1 := by
        calc Equiv.swap 0 1 = (isoL.inv ≫ isoL.hom) (Equiv.swap 0 1) := by
              simp only [Fin.isValue, Iso.inv_hom_id, GrpCat.hom_id, MonoidHom.id_apply]
          _ = isoL.hom (isoL.inv (Equiv.swap 0 1)) := rfl
          _ = isoL.hom (isoL.inv 1) := congrArg isoL.hom hEq
          _ = (isoL.inv ≫ isoL.hom) 1 := rfl
          _ = 1 := by simp only [Iso.inv_hom_id, GrpCat.hom_id, MonoidHom.id_apply]
      exact hswap hSwapOne⟩
  exact ⟨GrpCat.{0}, inferInstance, GrpCat.regular, inferInstance, hNt,
    Over.regular I, GrpCat.isBournProtomodular.over I,
    IsHomological.over_initial (C := GrpCat.{0}) GrpCat.isBournProtomodular,
    Over.isBarrExact GrpCat.isBarrExact I⟩

/-- Negative non-tautology witness: the slice category `Over Bool` in `Type 0` is nontrivial and not
homological. -/
lemma Over.not_isHomological_over_bool : ¬ IsHomological (Over Bool) := fun h ↦ by
  obtain ⟨Z, hZ⟩ := h.hasZeroObject.zero
  let u : Over.mk (𝟙 Bool) ⟶ Z := (hZ.unique_from _).some.default
  let v : Z ⟶ Over.mk (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ Bool) :=
    (hZ.unique_to _).some.default
  exact PEmpty.elim ((u ≫ v).left true)

end OverWitnesses

end CategoryTheory
