module

public import PaperLib.AlgebraicTopology.Reedy.LatchingMatching
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Reedy Left and Right Morphism Classes, Closure Properties, and Levelwise Collapse

This module defines the degree-independent Reedy left and right morphism classes
`HomotopicalAlgebra.reedyLeft` and `HomotopicalAlgebra.reedyRight` on functor categories `C ⥤ D`,
establishes their categorical closure properties (`RespectsIso`, `ContainsIdentities`,
`IsStableUnderRetracts`, `IsStableUnderComposition`, `IsMultiplicative`), and proves their
levelwise collapse on direct and inverse categories.

## Main declarations
- `HomotopicalAlgebra.reedyLeft`, `HomotopicalAlgebra.reedyRight`,
  `HomotopicalAlgebra.reedyLeft_monotone`, `HomotopicalAlgebra.reedyRight_monotone`: Reedy left and
  right morphism classes on `C ⥤ D` defined solely from `(W₁, W₂)`.
- `HomotopicalAlgebra.instRespectsIsoReedyLeft`,
  `HomotopicalAlgebra.instContainsIdentitiesReedyLeft`,
  `HomotopicalAlgebra.isomorphisms_le_reedyLeft`,
  `HomotopicalAlgebra.instIsStableUnderRetractsReedyLeft`,
  `HomotopicalAlgebra.instIsStableUnderCompositionReedyLeft`,
  `HomotopicalAlgebra.instIsMultiplicativeReedyLeft`,
  `HomotopicalAlgebra.instRespectsIsoReedyRight`,
  `HomotopicalAlgebra.instContainsIdentitiesReedyRight`,
  `HomotopicalAlgebra.isomorphisms_le_reedyRight`,
  `HomotopicalAlgebra.instIsStableUnderRetractsReedyRight`,
  `HomotopicalAlgebra.instIsStableUnderCompositionReedyRight`,
  `HomotopicalAlgebra.instIsMultiplicativeReedyRight`: categorical closure of Reedy classes.
- `HomotopicalAlgebra.hasLimitsOfShape_matchingCategory_identities`,
  `HomotopicalAlgebra.reedyRight_identities_eq`,
  `HomotopicalAlgebra.hasColimitsOfShape_latchingCategory_identities`,
  `HomotopicalAlgebra.reedyLeft_identities_eq`: direct and inverse levelwise collapse.
-/

open CategoryTheory Limits

@[expose] public section

namespace HomotopicalAlgebra

universe v₁ u₁ v₂ u₂

/-! ### Reedy left and right morphism classes and categorical closure -/
section MorphismClasses
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
section Left
variable (W₂ : MorphismProperty C)
  [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]

/-- The Reedy left morphism class on `C ⥤ D` associated with `W₂` and `L`, consisting of all
`i : A ⟶ B` with `relativeLatchingMap W₂ i x ∈ L` at every `x : C`. -/
def reedyLeft (L : MorphismProperty D) : MorphismProperty (C ⥤ D) :=
  fun _ _ i ↦ ∀ x : C, L (relativeLatchingMap W₂ i x)

/-- Unfolding equation for `reedyLeft`. -/
lemma reedyLeft_def (L : MorphismProperty D) :
    reedyLeft W₂ L = fun _ _ i ↦ ∀ x : C, L (relativeLatchingMap W₂ i x) := rfl

/-- Pointwise membership characterization for `reedyLeft W₂ L`. -/
@[simp, grind =] lemma mem_reedyLeft_iff (L : MorphismProperty D) {A B : C ⥤ D} (i : A ⟶ B) :
    reedyLeft W₂ L i ↔ ∀ x : C, L (relativeLatchingMap W₂ i x) := .rfl

variable {W₂} in
/-- `reedyLeft W₂` is monotone in the target morphism property `L`. -/
theorem reedyLeft_monotone {L L' : MorphismProperty D} (h : L ≤ L') :
    reedyLeft W₂ L ≤ reedyLeft W₂ L' := fun _ _ _ hi x ↦ h _ (hi x)

/-- If `L` respects arrow isomorphisms in `D`, then `reedyLeft W₂ L` respects arrow isomorphisms. -/
instance instRespectsIsoReedyLeft (L : MorphismProperty D) [L.RespectsIso] :
    (reedyLeft W₂ L).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e hf x ↦
    (L.arrow_iso_iff ((relativeLatchingArrowFunctor W₂ x).mapIso e)).mp (hf x)

/-- If `L` contains identities and respects isomorphisms, so does `reedyLeft W₂ L`. -/
instance instContainsIdentitiesReedyLeft (L : MorphismProperty D)
    [L.ContainsIdentities] [L.RespectsIso] : (reedyLeft W₂ L).ContainsIdentities where
  id_mem F x := by
    have : IsIso (latchingObjMap W₂ (𝟙 F) x) := by rw [latchingObjMap_id]; infer_instance
    have : IsIso (pushout.inl (latchingMap W₂ F x) (latchingObjMap W₂ (𝟙 F) x)) := inferInstance
    have h := inl_relativeLatchingMap W₂ (𝟙 F) x; rw [NatTrans.id_app] at h
    have : IsIso (relativeLatchingMap W₂ (𝟙 F) x) := IsIso.of_isIso_fac_left h; exact L.of_isIso _

/-- If `L` contains identities and respects isomorphisms, `reedyLeft W₂ L` contains isomorphisms. -/
theorem isomorphisms_le_reedyLeft (L : MorphismProperty D) [L.ContainsIdentities] [L.RespectsIso] :
    MorphismProperty.isomorphisms (C ⥤ D) ≤ reedyLeft W₂ L :=
  MorphismProperty.isomorphisms_le_of_containsIdentities _

/-- If `L` is stable under arrow retracts, then so is `reedyLeft W₂ L`. -/
instance instIsStableUnderRetractsReedyLeft (L : MorphismProperty D) [L.IsStableUnderRetracts] :
    (reedyLeft W₂ L).IsStableUnderRetracts where
  of_retract h hg x := L.of_retract (Retract.map h (relativeLatchingArrowFunctor W₂ x)) (hg x)

/-- `reedyLeft W₂ L` is closed under composition when `L` is multiplicative and cobase-stable. -/
instance instIsStableUnderCompositionReedyLeft (L : MorphismProperty D)
    [L.IsMultiplicative] [L.IsStableUnderCobaseChange] :
    (reedyLeft W₂ L).IsStableUnderComposition where
  comp_mem i j hi hj x := by
    let g₁ := pushout.inr (latchingMap W₂ _ x) (latchingObjMap W₂ i x)
    let f₂ := latchingObjMap W₂ j x
    have hq : L (pushout.desc (f := g₁) (g := f₂)
        (relativeLatchingMap W₂ i x ≫ pushout.inl (latchingMap W₂ _ x) f₂)
        (pushout.inr (latchingMap W₂ _ x) f₂)
        (by rw [inr_relativeLatchingMap_assoc, pushout.condition])) :=
      L.pushoutDesc_inl_inr f₂ (inr_relativeLatchingMap W₂ i x).symm (hi x)
    have hpasted : IsPushout (latchingMap W₂ _ x) (latchingObjMap W₂ (i ≫ j) x)
        (pushout.inl (latchingMap W₂ _ x) (latchingObjMap W₂ i x) ≫ pushout.inl g₁ f₂)
        (pushout.inr g₁ f₂) := by
      rw [latchingObjMap_comp]
      exact (IsPushout.of_hasPushout _ _).paste_vert (IsPushout.of_hasPushout g₁ f₂)
    let e := hpasted.isoPushout
    have hfac : relativeLatchingMap W₂ (i ≫ j) x = e.inv ≫ pushout.desc (f := g₁) (g := f₂)
        (relativeLatchingMap W₂ i x ≫ pushout.inl (latchingMap W₂ _ x) f₂)
        (pushout.inr (latchingMap W₂ _ x) f₂)
        (by rw [inr_relativeLatchingMap_assoc, pushout.condition]) ≫
        relativeLatchingMap W₂ j x := by
      apply relativeLatchingObj_hom_ext <;> simp [e, g₁, f₂]
    rw [hfac, L.cancel_left_of_respectsIso]; exact L.comp_mem _ _ hq (hj x)

/-- If `L` is multiplicative and stable under cobase change, `reedyLeft W₂ L` is multiplicative. -/
instance instIsMultiplicativeReedyLeft (L : MorphismProperty D)
    [L.IsMultiplicative] [L.IsStableUnderCobaseChange] : (reedyLeft W₂ L).IsMultiplicative where
end Left
section Right
variable (W₁ : MorphismProperty C)
  [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]

/-- The Reedy right morphism class on `C ⥤ D` associated with `W₁` and `R`, consisting of all
`p : X ⟶ Y` with `relativeMatchingMap W₁ p x ∈ R` at every `x : C`. -/
def reedyRight (R : MorphismProperty D) : MorphismProperty (C ⥤ D) :=
  fun _ _ p ↦ ∀ x : C, R (relativeMatchingMap W₁ p x)

/-- Unfolding equation for `reedyRight`. -/
lemma reedyRight_def (R : MorphismProperty D) :
    reedyRight W₁ R = fun _ _ p ↦ ∀ x : C, R (relativeMatchingMap W₁ p x) := rfl

/-- Pointwise membership characterization for `reedyRight W₁ R`. -/
@[simp, grind =] lemma mem_reedyRight_iff (R : MorphismProperty D) {X Y : C ⥤ D} (p : X ⟶ Y) :
    reedyRight W₁ R p ↔ ∀ x : C, R (relativeMatchingMap W₁ p x) := .rfl

variable {W₁} in
/-- `reedyRight W₁` is monotone in the target morphism property `R`. -/
theorem reedyRight_monotone {R R' : MorphismProperty D} (h : R ≤ R') :
    reedyRight W₁ R ≤ reedyRight W₁ R' := fun _ _ _ hp x ↦ h _ (hp x)

/-- If `R` respects arrow isomorphisms in `D`, so does `reedyRight W₁ R`. -/
instance instRespectsIsoReedyRight (R : MorphismProperty D) [R.RespectsIso] :
    (reedyRight W₁ R).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun _ _ e hf x ↦
    (R.arrow_iso_iff ((relativeMatchingArrowFunctor W₁ x).mapIso e)).mp (hf x)

/-- If `R` contains identities and respects isomorphisms, so does `reedyRight W₁ R`. -/
instance instContainsIdentitiesReedyRight (R : MorphismProperty D)
    [R.ContainsIdentities] [R.RespectsIso] : (reedyRight W₁ R).ContainsIdentities where
  id_mem F x := by
    have : IsIso (matchingObjMap W₁ (𝟙 F) x) := by rw [matchingObjMap_id]; infer_instance
    have : IsIso (pullback.snd (matchingObjMap W₁ (𝟙 F) x) (matchingMap W₁ F x)) := inferInstance
    have h := relativeMatchingMap_snd W₁ (𝟙 F) x; rw [NatTrans.id_app] at h
    have : IsIso (relativeMatchingMap W₁ (𝟙 F) x) := IsIso.of_isIso_fac_right h; exact R.of_isIso _

/-- If `R` contains identities and respects isomorphisms, `reedyRight W₁ R` has isomorphisms. -/
theorem isomorphisms_le_reedyRight (R : MorphismProperty D) [R.ContainsIdentities] [R.RespectsIso] :
    MorphismProperty.isomorphisms (C ⥤ D) ≤ reedyRight W₁ R :=
  MorphismProperty.isomorphisms_le_of_containsIdentities _

/-- If `R` is stable under arrow retracts, then so is `reedyRight W₁ R`. -/
instance instIsStableUnderRetractsReedyRight (R : MorphismProperty D) [R.IsStableUnderRetracts] :
    (reedyRight W₁ R).IsStableUnderRetracts where
  of_retract h hg x := R.of_retract (Retract.map h (relativeMatchingArrowFunctor W₁ x)) (hg x)

/-- `reedyRight W₁ R` is closed under composition when `R` is multiplicative and base-stable. -/
instance instIsStableUnderCompositionReedyRight (R : MorphismProperty D)
    [R.IsMultiplicative] [R.IsStableUnderBaseChange] :
    (reedyRight W₁ R).IsStableUnderComposition where
  comp_mem {X Y Z} p q hp hq x := by
    let f₂ := matchingObjMap W₁ p x
    let g₁ := pullback.fst (matchingObjMap W₁ q x) (matchingMap W₁ Z x)
    let rMap : pullback (matchingMap W₁ Y x) f₂ ⟶ pullback g₁ f₂ :=
      pullback.lift (pullback.fst (matchingMap W₁ Y x) f₂ ≫ relativeMatchingMap W₁ q x)
        (pullback.snd (matchingMap W₁ Y x) f₂)
        (by rw [Category.assoc, relativeMatchingMap_fst, pullback.condition])
    have hr : R rMap := R.pullbackLift_fst_snd f₂ (relativeMatchingMap_fst W₁ q x).symm (hq x)
    have hpasted : IsPullback (pullback.snd g₁ f₂)
        (pullback.fst g₁ f₂ ≫ pullback.snd (matchingObjMap W₁ q x) (matchingMap W₁ Z x))
        (matchingObjMap W₁ (p ≫ q) x) (matchingMap W₁ Z x) := by
      rw [matchingObjMap_comp]
      exact (IsPullback.of_hasPullback g₁ f₂).flip.paste_vert (IsPullback.of_hasPullback _ _)
    let e := hpasted.isoPullback
    have hfac : relativeMatchingMap W₁ (p ≫ q) x =
        (relativeMatchingMap W₁ p x ≫ (pullbackSymmetry f₂ (matchingMap W₁ Y x)).hom ≫ rMap) ≫
          e.hom := by apply relativeMatchingObj_hom_ext <;> simp [e, rMap, f₂, g₁]
    rw [hfac, R.cancel_right_of_respectsIso]
    exact R.comp_mem _ _ (hp x) ((R.cancel_left_of_respectsIso _ _).mpr hr)

/-- If `R` is multiplicative and stable under base change, `reedyRight W₁ R` is multiplicative. -/
instance instIsMultiplicativeReedyRight (R : MorphismProperty D)
    [R.IsMultiplicative] [R.IsStableUnderBaseChange] : (reedyRight W₁ R).IsMultiplicative where
end Right

/-! ### Direct and inverse levelwise collapse -/

/-- When `D` has a terminal object, `D` has limits over `MatchingCategory (identities C) x`. -/
theorem hasLimitsOfShape_matchingCategory_identities [HasTerminal D] (x : C) :
    HasLimitsOfShape (MatchingCategory (MorphismProperty.identities C) x) D :=
  hasLimitsOfShape_of_equivalence (equivalenceOfIsEmpty (Discrete.{0} PEmpty) _)

/-- When the inverse class is `MorphismProperty.identities C` and `R` respects arrow isomorphisms,
`reedyRight (MorphismProperty.identities C) R` collapses to `R.functorCategory C`. -/
theorem reedyRight_identities_eq (R : MorphismProperty D)
    [∀ x : C, HasLimitsOfShape (MatchingCategory (MorphismProperty.identities C) x) D]
    [HasPullbacks D] [R.RespectsIso] :
    reedyRight (MorphismProperty.identities C) R = R.functorCategory C := by
  ext _ _ p
  exact forall_congr' fun x ↦ R.arrow_mk_iso_iff (relativeMatchingArrowIsoOfIsEmpty _ p x)

/-- When `D` has an initial object, `D` has colimits over `LatchingCategory (identities C) x`. -/
theorem hasColimitsOfShape_latchingCategory_identities [HasInitial D] (x : C) :
    HasColimitsOfShape (LatchingCategory (MorphismProperty.identities C) x) D :=
  hasColimitsOfShape_of_equivalence (equivalenceOfIsEmpty (Discrete.{0} PEmpty) _)

/-- When the direct class is `MorphismProperty.identities C` and `L` respects arrow isomorphisms,
`reedyLeft (MorphismProperty.identities C) L` collapses to `L.functorCategory C`. -/
theorem reedyLeft_identities_eq (L : MorphismProperty D)
    [∀ x : C, HasColimitsOfShape (LatchingCategory (MorphismProperty.identities C) x) D]
    [HasPushouts D] [L.RespectsIso] :
    reedyLeft (MorphismProperty.identities C) L = L.functorCategory C := by
  ext _ _ i
  exact forall_congr' fun x ↦ L.arrow_mk_iso_iff (relativeLatchingArrowIsoOfIsEmpty _ i x)
end MorphismClasses

end HomotopicalAlgebra
