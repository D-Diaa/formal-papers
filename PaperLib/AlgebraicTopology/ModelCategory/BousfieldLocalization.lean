/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Extremal
public import PaperLib.AlgebraicTopology.ModelCategory.BousfieldLocality
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Basic

import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.DerivedAdjunction

/-!
# Left and Right Bousfield Localization Model Structures

Building on `PaperLib.AlgebraicTopology.ModelCategory.BousfieldLocality`, this module formalizes
the left and right Bousfield localization predicates comparing two `ModelCategory C` structures on
a category `C` with respect to an arbitrary morphism class `S : MorphismProperty C`, characterizes
localized fibrant and cofibrant objects, proves Hirschhorn's universal properties (both direct and
via right/left properness or all-cofibrant/all-fibrant hypotheses) and uniqueness of Bousfield
localizations, and exhibits a nontrivial left Bousfield localization on the two-element poset
`Bool`.

All public declarations live in `namespace PaperLib.AlgebraicTopology.ModelCategory`, and all
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `IsLeftBousfieldLocalization`: predicate asserting that a model structure `M_L` on `C` is a
  left Bousfield localization of `M` at `S` (same cofibrations as `M` and weak equivalences equal
  to the `S`-local equivalences of `M`).
* `IsRightBousfieldLocalization`: predicate asserting that a model structure `M_R` on `C` is a
  right Bousfield localization (colocalization) of `M` at `S` (same fibrations as `M` and weak
  equivalences equal to the `S`-colocal equivalences of `M`).

## Main results

* `isLeftBousfieldLocalization_iff`, `IsLeftBousfieldLocalization.weakEquivalences_le`,
  `IsLeftBousfieldLocalization.fibrations_le`, `IsLeftBousfieldLocalization.trivialFibrations_eq`,
  `IsLeftBousfieldLocalization.isFibrant_iff`,
  `IsLeftBousfieldLocalization.fibration_of_isFibrant`,
  `IsLeftBousfieldLocalization.eq_modelCategory`:
  fibrations, trivial fibrations, fibrant objects (`M`-fibrant and `S`-local), fibrations between
  `M_L`-fibrant objects, and uniqueness of left Bousfield localizations.
* `IsLeftBousfieldLocalization.isLeftQuillen`,
  `IsLeftBousfieldLocalization.isQuillen_of_isRightProper`,
  `IsLeftBousfieldLocalization.isLeftQuillen_of_isRightProper`,
  `IsLeftBousfieldLocalization.isQuillen_of_allCofibrant`:
  Hirschhorn's universal properties for left Bousfield localization (direct, right-proper target,
  and all objects of `M` cofibrant).
* `isRightBousfieldLocalization_iff`, `IsRightBousfieldLocalization.weakEquivalences_le`,
  `IsRightBousfieldLocalization.cofibrations_le`,
  `IsRightBousfieldLocalization.trivialCofibrations_eq`,
  `IsRightBousfieldLocalization.isCofibrant_iff`,
  `IsRightBousfieldLocalization.cofibration_of_isCofibrant`,
  `IsRightBousfieldLocalization.eq_modelCategory`:
  cofibrations, trivial cofibrations, cofibrant objects (`M`-cofibrant and `S`-colocal),
  cofibrations between `M_R`-cofibrant objects, and uniqueness of right Bousfield localizations.
* `IsRightBousfieldLocalization.isRightQuillen`,
  `IsRightBousfieldLocalization.isQuillen_of_isLeftProper`,
  `IsRightBousfieldLocalization.isRightQuillen_of_isLeftProper`,
  `IsRightBousfieldLocalization.isQuillen_of_allFibrant`:
  dual Hirschhorn universal properties for right Bousfield localization (direct, left-proper domain,
  and all objects of `M` fibrant).
* `exists_nontrivial_isLeftBousfieldLocalization`:
  nontrivial separation witness on the two-element poset `Bool` comparing
  `ModelCategory.discrete Bool` and `ModelCategory.rightIndiscrete Bool`.

## References

* [D. G. Quillen, *Homotopical Algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43,
  Chapter I, MR223432.
* P. S. Hirschhorn, *Model Categories and Their Localizations* (2003), Mathematical Surveys and
  Monographs 99, Chapters 3 and 5, doi:10.1090/surv/099, ISBN 0-8218-3279-4, MR1944041.

## Tags

model category, Bousfield localization, colocalization, Quillen adjunction, properness
-/

public section

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra

namespace PaperLib.AlgebraicTopology.ModelCategory

section LocalAux

private lemma bijective_precomp_iff_of_equiv {α β α' β' : Type*}
    (e₁ : α ≃ α') (e₂ : β ≃ β') (φ : α → β) (φ' : α' → β')
    (hcomm : ∀ x, e₂ (φ x) = φ' (e₁ x)) :
    Function.Bijective φ ↔ Function.Bijective φ' := by
  have h : (e₂ ∘ φ) = (φ' ∘ e₁) := funext hcomm
  rw [← e₂.bijective.of_comp_iff' φ, h, e₁.bijective.of_comp_iff φ']

private lemma bijective_precomp_of_iso {H : Type u₁} [Category.{v₁} H]
    {A B Z : H} (f : A ⟶ B) [IsIso f] :
    Function.Bijective (fun (g : B ⟶ Z) ↦ f ≫ g) := by
  have h : (fun (g : B ⟶ Z) ↦ f ≫ g) = ((asIso f).homCongr (Iso.refl Z)).symm := by
    funext g; simp [Iso.homCongr]
  rw [h]
  exact ((asIso f).homCongr (Iso.refl Z)).symm.bijective

private lemma bijective_postcomp_of_iso {H : Type u₁} [Category.{v₁} H]
    {A B W : H} (f : A ⟶ B) [IsIso f] :
    Function.Bijective (fun (g : W ⟶ A) ↦ g ≫ f) := by
  have h : (fun (g : W ⟶ A) ↦ g ≫ f) = ((Iso.refl W).homCongr (asIso f)) := by
    funext g; simp [Iso.homCongr]
  rw [h]
  exact ((Iso.refl W).homCongr (asIso f)).bijective

private lemma bijective_precomp_target_iso_iff {H : Type u₁} [Category.{v₁} H]
    {A B X Y : H} (f : A ⟶ B) (w : X ⟶ Y) [IsIso w] :
    Function.Bijective (fun (g : B ⟶ X) ↦ f ≫ g) ↔
      Function.Bijective (fun (g : B ⟶ Y) ↦ f ≫ g) := by
  let eB : (B ⟶ X) ≃ (B ⟶ Y) := Iso.homCongr (Iso.refl B) (asIso w)
  let eA : (A ⟶ X) ≃ (A ⟶ Y) := Iso.homCongr (Iso.refl A) (asIso w)
  exact bijective_precomp_iff_of_equiv eB eA _ _ fun g ↦ by
    dsimp [eB, eA, Iso.homCongr]; simp

private lemma isIso_of_bijective_precomp {H : Type u₁} [Category.{v₁} H]
    {X Y : H} (f : X ⟶ Y)
    (hX : Function.Bijective (fun (u : Y ⟶ X) ↦ f ≫ u))
    (hY : Function.Bijective (fun (u : Y ⟶ Y) ↦ f ≫ u)) :
    IsIso f := by
  obtain ⟨g, hg⟩ := hX.2 (𝟙 X)
  dsimp only at hg
  have hgf : g ≫ f = 𝟙 Y := by
    apply hY.1
    dsimp only
    rw [← assoc, hg, id_comp, comp_id]
  exact ⟨⟨g, hg, hgf⟩⟩

private lemma bijective_postcomp_source_iso_iff {H : Type u₁} [Category.{v₁} H]
    {A B X Y : H} (f : A ⟶ B) (w : X ⟶ Y) [IsIso w] :
    Function.Bijective (fun (g : Y ⟶ A) ↦ g ≫ f) ↔
      Function.Bijective (fun (g : X ⟶ A) ↦ g ≫ f) := by
  let eA : (Y ⟶ A) ≃ (X ⟶ A) := Iso.homCongr (asIso w).symm (Iso.refl A)
  let eB : (Y ⟶ B) ≃ (X ⟶ B) := Iso.homCongr (asIso w).symm (Iso.refl B)
  exact bijective_precomp_iff_of_equiv eA eB _ _ fun g ↦ by
    dsimp [eA, eB, Iso.homCongr]; simp

private lemma isIso_of_bijective_postcomp {H : Type u₁} [Category.{v₁} H]
    {X Y : H} (f : X ⟶ Y)
    (hX : Function.Bijective (fun (u : X ⟶ X) ↦ u ≫ f))
    (hY : Function.Bijective (fun (u : Y ⟶ X) ↦ u ≫ f)) :
    IsIso f := by
  obtain ⟨g, hg⟩ := hY.2 (𝟙 Y)
  dsimp only at hg
  have hfg : f ≫ g = 𝟙 X := by
    apply hX.1
    dsimp only
    rw [assoc, hg, comp_id, id_comp]
  exact ⟨⟨g, hfg, hg⟩⟩

private noncomputable def factorCofTrivFib {C : Type u} [Category.{v} C]
    (M : ModelCategory C) {X Y : C} (f : X ⟶ Y) :
    @MapFactorizationData C _
      (@cofibrations C _ M.categoryWithCofibrations)
      (@trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences)
      X Y f := by
  let _ : ModelCategory C := M
  exact MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f

private noncomputable def factorTrivCofFib {C : Type u} [Category.{v} C]
    (M : ModelCategory C) {X Y : C} (f : X ⟶ Y) :
    @MapFactorizationData C _
      (@trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences)
      (@fibrations C _ M.categoryWithFibrations)
      X Y f := by
  let _ : ModelCategory C := M
  exact MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C) f

private lemma isCofibrant_factorCofTrivFib_initial {C : Type u} [Category.{v} C]
    (M : ModelCategory C) (A : C) :
    @IsCofibrant C _ M.categoryWithCofibrations _
      (factorCofTrivFib M (initial.to A)).Z := by
  let _ : ModelCategory C := M
  let qA := factorCofTrivFib M (initial.to A)
  rw [isCofibrant_iff_of_isInitial qA.i initialIsInitial]
  exact (cofibration_iff qA.i).mpr qA.hi

private lemma isFibrant_factorTrivCofFib_terminal {C : Type u} [Category.{v} C]
    (M : ModelCategory C) (X : C) :
    @IsFibrant C _ M.categoryWithFibrations _
      (factorTrivCofFib M (terminal.from X)).Z := by
  let _ : ModelCategory C := M
  let rX := factorTrivCofFib M (terminal.from X)
  rw [isFibrant_iff_of_isTerminal rX.p terminalIsTerminal]
  exact (fibration_iff rX.p).mpr rX.hp

private lemma isCofibrant_of_cofibrations_eq {C : Type u} [Category.{v} C]
    {M₁ M₂ : ModelCategory C}
    (hcof : @cofibrations C _ M₁.categoryWithCofibrations =
      @cofibrations C _ M₂.categoryWithCofibrations)
    {A : C} (hA : @IsCofibrant C _ M₁.categoryWithCofibrations _ A) :
    @IsCofibrant C _ M₂.categoryWithCofibrations _ A := by
  rw [@_root_.HomotopicalAlgebra.isCofibrant_iff C _ M₂.categoryWithCofibrations _ A,
    @cofibration_iff C _ _ _ _ M₂.categoryWithCofibrations, ← hcof]
  exact (@cofibration_iff C _ _ _ _ M₁.categoryWithCofibrations).mp
    ((@_root_.HomotopicalAlgebra.isCofibrant_iff C _ M₁.categoryWithCofibrations _ A).mp hA)

private lemma isCofibrant_of_cofibrations_le {C : Type u} [Category.{v} C]
    {M₁ M₂ : ModelCategory C}
    (hcof : @cofibrations C _ M₁.categoryWithCofibrations ≤
      @cofibrations C _ M₂.categoryWithCofibrations)
    {A : C} (hA : @IsCofibrant C _ M₁.categoryWithCofibrations _ A) :
    @IsCofibrant C _ M₂.categoryWithCofibrations _ A := by
  rw [@_root_.HomotopicalAlgebra.isCofibrant_iff C _ M₂.categoryWithCofibrations _ A,
    @cofibration_iff C _ _ _ _ M₂.categoryWithCofibrations]
  exact hcof _ ((@cofibration_iff C _ _ _ _ M₁.categoryWithCofibrations).mp
    ((@_root_.HomotopicalAlgebra.isCofibrant_iff C _ M₁.categoryWithCofibrations _ A).mp hA))

private lemma isFibrant_of_fibrations_le {C : Type u} [Category.{v} C]
    {M₁ M₂ : ModelCategory C}
    (hfib : @fibrations C _ M₁.categoryWithFibrations ≤
      @fibrations C _ M₂.categoryWithFibrations)
    {X : C} (hX : @IsFibrant C _ M₁.categoryWithFibrations _ X) :
    @IsFibrant C _ M₂.categoryWithFibrations _ X := by
  rw [@_root_.HomotopicalAlgebra.isFibrant_iff C _ M₂.categoryWithFibrations _ X,
    @fibration_iff C _ _ _ _ M₂.categoryWithFibrations]
  exact hfib _ ((@fibration_iff C _ _ _ _ M₁.categoryWithFibrations).mp
    ((@_root_.HomotopicalAlgebra.isFibrant_iff C _ M₁.categoryWithFibrations _ X).mp hX))

private def mapCylinderOfWeakEquivalencesLE {C : Type u} [Category.{v} C]
    {M₁ M₂ : ModelCategory C}
    (hle : @weakEquivalences C _ M₁.categoryWithWeakEquivalences ≤
      @weakEquivalences C _ M₂.categoryWithWeakEquivalences)
    (A : C) (P : @Cylinder C _ M₁.categoryWithWeakEquivalences A) :
    @Cylinder C _ M₂.categoryWithWeakEquivalences A where
  toPrecylinder := @Cylinder.toPrecylinder C _ M₁.categoryWithWeakEquivalences A P
  weakEquivalence_π :=
    (@weakEquivalence_iff C _ _ _ _ M₂.categoryWithWeakEquivalences).mpr
      (hle (@Cylinder.toPrecylinder C _ M₁.categoryWithWeakEquivalences A P).π
        ((@weakEquivalence_iff C _ _ _ _ M₁.categoryWithWeakEquivalences).mp
          (@Cylinder.weakEquivalence_π C _ M₁.categoryWithWeakEquivalences A P)))

private def mapPathObjectOfWeakEquivalencesLE {C : Type u} [Category.{v} C]
    {M₁ M₂ : ModelCategory C}
    (hle : @weakEquivalences C _ M₁.categoryWithWeakEquivalences ≤
      @weakEquivalences C _ M₂.categoryWithWeakEquivalences)
    (Y : C) (P : @PathObject C _ M₁.categoryWithWeakEquivalences Y) :
    @PathObject C _ M₂.categoryWithWeakEquivalences Y where
  toPrepathObject := @PathObject.toPrepathObject C _ M₁.categoryWithWeakEquivalences Y P
  weakEquivalence_ι :=
    (@weakEquivalence_iff C _ _ _ _ M₂.categoryWithWeakEquivalences).mpr
      (hle (@PathObject.toPrepathObject C _ M₁.categoryWithWeakEquivalences Y P).ι
        ((@weakEquivalence_iff C _ _ _ _ M₁.categoryWithWeakEquivalences).mp
          (@PathObject.weakEquivalence_ι C _ M₁.categoryWithWeakEquivalences Y P)))

private lemma trivialCofibrations_rlp_of {C : Type u} [Category.{v} C] (M : ModelCategory C) :
    (@trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences).rlp =
      @fibrations C _ M.categoryWithFibrations := by
  let _ : ModelCategory C := M
  exact trivialCofibrations_rlp C

private lemma cofibrations_rlp_of {C : Type u} [Category.{v} C] (M : ModelCategory C) :
    (@cofibrations C _ M.categoryWithCofibrations).rlp =
      @trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences := by
  let _ : ModelCategory C := M
  exact cofibrations_rlp C

private lemma trivialFibrations_llp_of {C : Type u} [Category.{v} C] (M : ModelCategory C) :
    (@trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences).llp =
      @cofibrations C _ M.categoryWithCofibrations := by
  let _ : ModelCategory C := M
  exact trivialFibrations_llp C

private lemma fibrations_llp_of {C : Type u} [Category.{v} C] (M : ModelCategory C) :
    (@fibrations C _ M.categoryWithFibrations).llp =
      @trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences := by
  let _ : ModelCategory C := M
  exact fibrations_llp C

end LocalAux

/-! ### Left and Right Bousfield Localization Model Structures -/

section LocalizationStructures

variable {C : Type u} [Category.{v} C]

/-- A model category structure `M_L` on `C` is a **left Bousfield localization** of a model
category structure `M` on `C` with respect to `S : MorphismProperty C` if `M_L` and `M` have the
same cofibrations and the weak equivalences of `M_L` are the `S`-local equivalences of `M`. -/
structure IsLeftBousfieldLocalization (M M_L : ModelCategory C) (S : MorphismProperty C) : Prop
    where
  /-- `M_L` and `M` have the same cofibrations. -/
  cofibrations_eq :
    @cofibrations C _ M_L.categoryWithCofibrations =
      @cofibrations C _ M.categoryWithCofibrations
  /-- The weak equivalences of `M_L` coincide with the `S`-local equivalences of `M`. -/
  weakEquivalences_eq :
    @weakEquivalences C _ M_L.categoryWithWeakEquivalences =
      @IsBousfieldLocalEquivalence C _ M S

/-- Characterization of `PaperLib.AlgebraicTopology.ModelCategory.IsLeftBousfieldLocalization`. -/
theorem isLeftBousfieldLocalization_iff (M M_L : ModelCategory C) (S : MorphismProperty C) :
    IsLeftBousfieldLocalization M M_L S ↔
      @cofibrations C _ M_L.categoryWithCofibrations =
          @cofibrations C _ M.categoryWithCofibrations ∧
        @weakEquivalences C _ M_L.categoryWithWeakEquivalences =
          @IsBousfieldLocalEquivalence C _ M S :=
  ⟨fun h ↦ ⟨h.cofibrations_eq, h.weakEquivalences_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A model category structure `M_R` on `C` is a **right Bousfield localization** (colocalization)
of a model category structure `M` on `C` with respect to `S : MorphismProperty C` if `M_R` and `M`
have the same fibrations and the weak equivalences of `M_R` are the `S`-colocal equivalences of
`M`. -/
structure IsRightBousfieldLocalization (M M_R : ModelCategory C) (S : MorphismProperty C) : Prop
    where
  /-- `M_R` and `M` have the same fibrations. -/
  fibrations_eq :
    @fibrations C _ M_R.categoryWithFibrations =
      @fibrations C _ M.categoryWithFibrations
  /-- The weak equivalences of `M_R` coincide with the `S`-colocal equivalences of `M`. -/
  weakEquivalences_eq :
    @weakEquivalences C _ M_R.categoryWithWeakEquivalences =
      @IsRightBousfieldColocalEquivalence C _ M S

/-- Characterization of `PaperLib.AlgebraicTopology.ModelCategory.IsRightBousfieldLocalization`. -/
theorem isRightBousfieldLocalization_iff (M M_R : ModelCategory C) (S : MorphismProperty C) :
    IsRightBousfieldLocalization M M_R S ↔
      @fibrations C _ M_R.categoryWithFibrations =
          @fibrations C _ M.categoryWithFibrations ∧
        @weakEquivalences C _ M_R.categoryWithWeakEquivalences =
          @IsRightBousfieldColocalEquivalence C _ M S :=
  ⟨fun h ↦ ⟨h.fibrations_eq, h.weakEquivalences_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsLeftBousfieldLocalization

variable {M M_L : ModelCategory C} {S : MorphismProperty C}

/-- Every weak equivalence of `M` is a weak equivalence of `M_L`. -/
theorem weakEquivalences_le (h : IsLeftBousfieldLocalization M M_L S) :
    @weakEquivalences C _ M.categoryWithWeakEquivalences ≤
      @weakEquivalences C _ M_L.categoryWithWeakEquivalences := by
  rw [h.weakEquivalences_eq]
  exact @weakEquivalences_le_isBousfieldLocalEquivalence C _ M S

/-- Every fibration of `M_L` is a fibration of `M`. -/
theorem fibrations_le (h : IsLeftBousfieldLocalization M M_L S) :
    @fibrations C _ M_L.categoryWithFibrations ≤
      @fibrations C _ M.categoryWithFibrations := by
  have htc :
      @trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences ≤
        @trivialCofibrations C _ M_L.categoryWithCofibrations M_L.categoryWithWeakEquivalences := by
    intro X Y f hf
    exact ⟨h.cofibrations_eq ▸ hf.1, h.weakEquivalences_le f hf.2⟩
  rw [← trivialCofibrations_rlp_of M_L, ← trivialCofibrations_rlp_of M]
  intro X Y p hp A B i hi; exact hp _ (htc _ hi)

/-- `M_L` and `M` have the exact same trivial fibrations (both equal `(cofibrations M).rlp`). -/
theorem trivialFibrations_eq (h : IsLeftBousfieldLocalization M M_L S) :
    @trivialFibrations C _ M_L.categoryWithFibrations M_L.categoryWithWeakEquivalences =
      @trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences := by
  rw [← cofibrations_rlp_of M_L, ← cofibrations_rlp_of M, h.cofibrations_eq]

private lemma leftHomotopyRel_iff (h : IsLeftBousfieldLocalization M M_L S)
    {A X : C}
    (hA : @IsCofibrant C _ M.categoryWithCofibrations _ A)
    (hX : @IsFibrant C _ M_L.categoryWithFibrations _ X)
    (g₁ g₂ : A ⟶ X) :
    @LeftHomotopyRel C _ M.categoryWithWeakEquivalences _ _ g₁ g₂ ↔
      @LeftHomotopyRel C _ M_L.categoryWithWeakEquivalences _ _ g₁ g₂ := by
  have hA_L : @IsCofibrant C _ M_L.categoryWithCofibrations _ A :=
    isCofibrant_of_cofibrations_eq h.cofibrations_eq.symm hA
  refine ⟨fun ⟨P, ⟨H⟩⟩ ↦ ?_, fun hL ↦ ?_⟩
  · let P_L := mapCylinderOfWeakEquivalencesLE h.weakEquivalences_le A P
    exact ⟨P_L, ⟨⟨H.h, H.h₀, H.h₁⟩⟩⟩
  · obtain ⟨P, hP⟩ := @Cylinder.exists_very_good C _ M A
    let P_L := mapCylinderOfWeakEquivalencesLE h.weakEquivalences_le A P
    have hP_L : @Cylinder.IsGood C _ A M_L.categoryWithWeakEquivalences P_L _
        M_L.categoryWithCofibrations :=
      { cofibration_i := (@cofibration_iff C _ _ _ _ M_L.categoryWithCofibrations).mpr
          (h.cofibrations_eq ▸
            (@cofibration_iff C _ _ _ _ M.categoryWithCofibrations).mp
              (@Cylinder.IsGood.cofibration_i C _ A M.categoryWithWeakEquivalences P _
                M.categoryWithCofibrations hP.toIsGood)) }
    have H_L := @LeftHomotopyRel.leftHomotopy C _ M_L A X g₁ g₂ hA_L hX hL P_L hP_L
    exact ⟨P, ⟨⟨H_L.h, H_L.h₀, H_L.h₁⟩⟩⟩

private lemma liftLocalization_hom_bijective_of_left (h : IsLeftBousfieldLocalization M M_L S)
    (X : C) (hX : @IsFibrant C _ M_L.categoryWithFibrations _ X) :
    let L := (@weakEquivalences C _ M.categoryWithWeakEquivalences).Q
    let L_L := (@weakEquivalences C _ M_L.categoryWithWeakEquivalences).Q
    let hInv : (@weakEquivalences C _ M.categoryWithWeakEquivalences).IsInvertedBy L_L :=
      fun _ _ f hf ↦ Localization.inverts L_L
        (@weakEquivalences C _ M_L.categoryWithWeakEquivalences) f (h.weakEquivalences_le f hf)
    let Φ := Localization.lift L_L hInv L
    let eΦ : L ⋙ Φ ≅ L_L := Localization.fac L_L hInv L
    ∀ (A : C), @IsCofibrant C _ M.categoryWithCofibrations _ A →
      Function.Bijective
        (fun (u : L.obj A ⟶ L.obj X) ↦
          (eΦ.app A).inv ≫ Φ.map u ≫ (eΦ.app X).hom) := by
  intro L L_L hInv Φ eΦ A hA
  have hX_M : @IsFibrant C _ M.categoryWithFibrations _ X :=
    isFibrant_of_fibrations_le h.fibrations_le hX
  have hA_L : @IsCofibrant C _ M_L.categoryWithCofibrations _ A :=
    isCofibrant_of_cofibrations_eq h.cofibrations_eq.symm hA
  have hnat : ∀ g : A ⟶ X,
      (eΦ.app A).inv ≫ Φ.map (L.map g) ≫ (eΦ.app X).hom = L_L.map g := by
    intro g
    have hn : Φ.map (L.map g) ≫ (eΦ.app X).hom = (eΦ.app A).hom ≫ L_L.map g :=
      eΦ.hom.naturality g
    rw [hn, ← assoc, Iso.inv_hom_id, id_comp]
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨g₁, rfl⟩ := @map_surjective_of_isLocalization C _ M _ _ L _ A X hA hX_M u₁
    obtain ⟨g₂, rfl⟩ := @map_surjective_of_isLocalization C _ M _ _ L _ A X hA hX_M u₂
    dsimp only at hu
    rw [hnat g₁, hnat g₂] at hu
    have hrel_L : @LeftHomotopyRel C _ M_L.categoryWithWeakEquivalences _ _ g₁ g₂ :=
      (@LeftHomotopyRel.iff_map_eq C _ M_L _ _ L_L _ A X hA_L hX g₁ g₂).mpr hu
    have hrel_M : @LeftHomotopyRel C _ M.categoryWithWeakEquivalences _ _ g₁ g₂ :=
      (h.leftHomotopyRel_iff hA hX g₁ g₂).mpr hrel_L
    exact (@LeftHomotopyRel.iff_map_eq C _ M _ _ L _ A X hA hX_M g₁ g₂).mp hrel_M
  · obtain ⟨g, rfl⟩ := @map_surjective_of_isLocalization C _ M_L _ _ L_L _ A X hA_L hX v
    exact ⟨L.map g, hnat g⟩

private lemma isLocalObject_of_isFibrant (h : IsLeftBousfieldLocalization M M_L S)
    (X : C) (hX : @IsFibrant C _ M_L.categoryWithFibrations _ X) :
    @IsBousfieldLocalObject C _ M S X := by
  -- Step 1: Compare hom-sets in `Ho(C, M)` and `Ho(C, M_L)` from `M`-cofibrant objects to `X`.
  let L := (@weakEquivalences C _ M.categoryWithWeakEquivalences).Q
  let L_L := (@weakEquivalences C _ M_L.categoryWithWeakEquivalences).Q
  have hInv : (@weakEquivalences C _ M.categoryWithWeakEquivalences).IsInvertedBy L_L :=
    fun _ _ f hf ↦ Localization.inverts L_L
      (@weakEquivalences C _ M_L.categoryWithWeakEquivalences) f (h.weakEquivalences_le f hf)
  let Φ := Localization.lift L_L hInv L
  let eΦ : L ⋙ Φ ≅ L_L := Localization.fac L_L hInv L
  have hΦ_bij := h.liftLocalization_hom_bijective_of_left X hX
  -- Step 2: Given `f : A ⟶ B` in `S`, lift `f` to a morphism `f' : qA.Z ⟶ qB.Z` between
  -- `M`-cofibrant replacements.
  rw [@isBousfieldLocalObject_iff C _ M S X]
  intro A B f hf
  let qA := factorCofTrivFib M (initial.to A)
  let qB := factorCofTrivFib M (initial.to B)
  have hqA_cof : @IsCofibrant C _ M.categoryWithCofibrations _ qA.Z :=
    isCofibrant_factorCofTrivFib_initial M A
  have hqB_cof : @IsCofibrant C _ M.categoryWithCofibrations _ qB.Z :=
    isCofibrant_factorCofTrivFib_initial M B
  have hqA_weq : @WeakEquivalence C _ _ _ qA.p M.categoryWithWeakEquivalences :=
    (@weakEquivalence_iff C _ _ _ _ M.categoryWithWeakEquivalences).mpr qA.hp.2
  have hqB_weq : @WeakEquivalence C _ _ _ qB.p M.categoryWithWeakEquivalences :=
    (@weakEquivalence_iff C _ _ _ _ M.categoryWithWeakEquivalences).mpr qB.hp.2
  have sqQ : CommSq (initial.to qB.Z) (initial.to qA.Z) qB.p (qA.p ≫ f) :=
    ⟨initial.hom_ext _ _⟩
  have : sqQ.HasLift := by
    let _ : ModelCategory C := M
    have : IsCofibrant qA.Z := hqA_cof
    have : Fibration qB.p := (fibration_iff qB.p).mpr qB.hp.1
    have : WeakEquivalence qB.p := hqB_weq
    infer_instance
  let f' : qA.Z ⟶ qB.Z := sqQ.lift
  have hf'_fac : f' ≫ qB.p = qA.p ≫ f := sqQ.fac_right
  -- Step 3: `f'` is an `M_L`-weak equivalence, hence `L_L.map f'` is invertible; transfer
  -- precomposition bijectivity from `L_L.map f'` to `L.map f'` and along `qA.p`, `qB.p`.
  have hf'_weqL : @WeakEquivalence C _ _ _ f' M_L.categoryWithWeakEquivalences := by
    let _ : ModelCategory C := M_L
    have hqA_L : WeakEquivalence qA.p :=
      (weakEquivalence_iff qA.p).mpr (h.weakEquivalences_le qA.p qA.hp.2)
    have hqB_L : WeakEquivalence qB.p :=
      (weakEquivalence_iff qB.p).mpr (h.weakEquivalences_le qB.p qB.hp.2)
    have hf_L : WeakEquivalence f :=
      (weakEquivalence_iff f).mpr
        (h.weakEquivalences_eq ▸ @le_isBousfieldLocalEquivalence C _ M S _ _ f hf)
    have hcomp : WeakEquivalence (f' ≫ qB.p) := by rw [hf'_fac]; infer_instance
    exact weakEquivalence_of_postcomp f' qB.p
  have hf'_isoL : IsIso (L_L.map f') :=
    (@isIso_map_iff_weakEquivalence C _ M_L _ _ L_L _ _ _ f').mpr hf'_weqL
  have hf'_bijL : Function.Bijective (fun (u : L_L.obj qB.Z ⟶ L_L.obj X) ↦ L_L.map f' ≫ u) :=
    bijective_precomp_of_iso (L_L.map f')
  have hf'_bijM : Function.Bijective (fun (u : L.obj qB.Z ⟶ L.obj X) ↦ L.map f' ≫ u) := by
    let eB := Equiv.ofBijective _ (hΦ_bij qB.Z hqB_cof)
    let eA := Equiv.ofBijective _ (hΦ_bij qA.Z hqA_cof)
    refine (bijective_precomp_iff_of_equiv eB eA _ _ fun u ↦ ?_).mpr hf'_bijL
    change (eΦ.app qA.Z).inv ≫ Φ.map (L.map f' ≫ u) ≫ (eΦ.app X).hom =
      L_L.map f' ≫ (eΦ.app qB.Z).inv ≫ Φ.map u ≫ (eΦ.app X).hom
    have hn : Φ.map (L.map f') ≫ (eΦ.app qB.Z).hom = (eΦ.app qA.Z).hom ≫ L_L.map f' :=
      eΦ.hom.naturality f'
    have hn' : (eΦ.app qA.Z).inv ≫ Φ.map (L.map f') = L_L.map f' ≫ (eΦ.app qB.Z).inv := by
      rw [Iso.inv_comp_eq, ← assoc, ← hn, assoc, Iso.hom_inv_id, comp_id]
    rw [Φ.map_comp, ← assoc, ← assoc, hn', assoc, assoc]
  have hqA_iso : IsIso (L.map qA.p) :=
    (@isIso_map_iff_weakEquivalence C _ M _ _ L _ _ _ qA.p).mpr hqA_weq
  have hqB_iso : IsIso (L.map qB.p) :=
    (@isIso_map_iff_weakEquivalence C _ M _ _ L _ _ _ qB.p).mpr hqB_weq
  have hfacL : L.map f' ≫ L.map qB.p = L.map qA.p ≫ L.map f := by
    rw [← L.map_comp, hf'_fac, L.map_comp]
  let eB' : (L.obj B ⟶ L.obj X) ≃ (L.obj qB.Z ⟶ L.obj X) :=
    (Iso.homCongr (asIso (L.map qB.p)) (Iso.refl (L.obj X))).symm
  let eA' : (L.obj A ⟶ L.obj X) ≃ (L.obj qA.Z ⟶ L.obj X) :=
    (Iso.homCongr (asIso (L.map qA.p)) (Iso.refl (L.obj X))).symm
  exact (bijective_precomp_iff_of_equiv eB' eA' _ _ fun u ↦ by
    dsimp [eB', eA', Iso.homCongr]
    change L.map qA.p ≫ (L.map f ≫ u) ≫ 𝟙 (L.obj X) = L.map f' ≫ L.map qB.p ≫ u ≫ 𝟙 (L.obj X)
    simp only [comp_id, ← assoc, hfacL]).mpr hf'_bijM

/-- Characterization of fibrant objects in a left Bousfield localization: an object `X : C` is
fibrant in `M_L` if and only if it is fibrant in `M` and `S`-local in `M`. -/
theorem isFibrant_iff (h : IsLeftBousfieldLocalization M M_L S) (X : C) :
    @IsFibrant C _ M_L.categoryWithFibrations _ X ↔
      @IsFibrant C _ M.categoryWithFibrations _ X ∧ @IsBousfieldLocalObject C _ M S X := by
  refine ⟨fun hX ↦ ?_, fun ⟨hX_fib, hX_loc⟩ ↦ ?_⟩
  · -- Forward: `M_L`-fibrant objects are `M`-fibrant (since `Fib(M_L) ≤ Fib(M)`) and `S`-local.
    exact ⟨isFibrant_of_fibrations_le h.fibrations_le hX, h.isLocalObject_of_isFibrant X hX⟩
  · -- Converse: factor `X ⟶ ⊤_ C` in `M_L`, use Bousfield–Whitehead on `rX.i`, and lift.
    let rX := factorTrivCofFib M_L (terminal.from X)
    have hrX_fibL : @IsFibrant C _ M_L.categoryWithFibrations _ rX.Z :=
      isFibrant_factorTrivCofFib_terminal M_L X
    have hrX_loc : @IsBousfieldLocalObject C _ M S rX.Z :=
      h.isLocalObject_of_isFibrant rX.Z hrX_fibL
    have hj_locEq : @IsBousfieldLocalEquivalence C _ M S _ _ rX.i :=
      h.weakEquivalences_eq ▸ rX.hi.2
    have hj_weqM : @WeakEquivalence C _ _ _ rX.i M.categoryWithWeakEquivalences :=
      @isWeakEquivalence_of_isBousfieldLocalEquivalence_of_isLocalObject C _ M S _ _ rX.i
        hj_locEq hX_loc hrX_loc
    have hj_cofM : @Cofibration C _ _ _ rX.i M.categoryWithCofibrations :=
      (@cofibration_iff C _ _ _ _ M.categoryWithCofibrations).mpr (h.cofibrations_eq ▸ rX.hi.1)
    have sq : CommSq (𝟙 X) rX.i (terminal.from X) (terminal.from rX.Z) :=
      ⟨terminal.hom_ext _ _⟩
    have : sq.HasLift := by
      let _ : ModelCategory C := M
      have : Cofibration rX.i := hj_cofM
      have : WeakEquivalence rX.i := hj_weqM
      have : IsFibrant X := hX_fib
      infer_instance
    let r : rX.Z ⟶ X := sq.lift
    have hret : RetractArrow (terminal.from X) rX.p :=
      { i := Arrow.homMk rX.i (𝟙 (⊤_ C)) (by simp [rX.fac])
        r := Arrow.homMk r (𝟙 (⊤_ C)) (by simpa using terminal.hom_ext _ _)
        retract := by ext <;> simp [r, sq.fac_left] }
    rw [_root_.HomotopicalAlgebra.isFibrant_iff (C := C) X,
      @fibration_iff C _ _ _ _ M_L.categoryWithFibrations]
    let _ : ModelCategory C := M_L
    exact MorphismProperty.of_retract hret rX.hp

/-- An `M`-fibration between `M_L`-fibrant objects is an `M_L`-fibration. -/
theorem fibration_of_isFibrant (h : IsLeftBousfieldLocalization M M_L S)
    {E B : C} (q : E ⟶ B)
    (hq : @Fibration C _ _ _ q M.categoryWithFibrations)
    (hE : @IsFibrant C _ M_L.categoryWithFibrations _ E)
    (hB : @IsFibrant C _ M_L.categoryWithFibrations _ B) :
    @Fibration C _ _ _ q M_L.categoryWithFibrations := by
  -- Step 1: Factor `q` in `M_L` as an `M_L`-trivial cofibration `fac.i` followed by an
  -- `M_L`-fibration `fac.p`; then `fac.Z` is `M_L`-fibrant, hence `S`-local.
  let fac := factorTrivCofFib M_L q
  have hZ_fibL : @IsFibrant C _ M_L.categoryWithFibrations _ fac.Z := by
    let _ : ModelCategory C := M_L
    have : IsFibrant B := hB
    have : Fibration fac.p := (fibration_iff fac.p).mpr fac.hp
    exact isFibrant_of_fibration fac.p
  have hE_loc : @IsBousfieldLocalObject C _ M S E := (h.isFibrant_iff E).mp hE |>.2
  have hZ_loc : @IsBousfieldLocalObject C _ M S fac.Z := (h.isFibrant_iff fac.Z).mp hZ_fibL |>.2
  -- Step 2: By Bousfield–Whitehead, `fac.i` is an `M`-trivial cofibration; lift against `q` to
  -- exhibit `q` as a retract of `fac.p`.
  have hj_weqM : @WeakEquivalence C _ _ _ fac.i M.categoryWithWeakEquivalences :=
    @isWeakEquivalence_of_isBousfieldLocalEquivalence_of_isLocalObject C _ M S _ _ fac.i
      (h.weakEquivalences_eq ▸ fac.hi.2) hE_loc hZ_loc
  have hj_cofM : @Cofibration C _ _ _ fac.i M.categoryWithCofibrations :=
    (@cofibration_iff C _ _ _ _ M.categoryWithCofibrations).mpr (h.cofibrations_eq ▸ fac.hi.1)
  have sq : CommSq (𝟙 E) fac.i q fac.p := ⟨by simp [fac.fac]⟩
  have : sq.HasLift := by
    let _ : ModelCategory C := M
    have : Cofibration fac.i := hj_cofM
    have : WeakEquivalence fac.i := hj_weqM
    have : Fibration q := hq
    infer_instance
  let r : fac.Z ⟶ E := sq.lift
  have hret : RetractArrow q fac.p :=
    { i := Arrow.homMk fac.i (𝟙 B) (by simp [fac.fac])
      r := Arrow.homMk r (𝟙 B) (by simp [r, sq.fac_right])
      retract := by ext <;> simp [r, sq.fac_left] }
  rw [@fibration_iff C _ _ _ _ M_L.categoryWithFibrations]
  let _ : ModelCategory C := M_L
  exact MorphismProperty.of_retract hret fac.hp

/-- **Uniqueness of left Bousfield localization**: any two left Bousfield localizations of `M` at
`S` are equal as `ModelCategory C` structures. -/
theorem eq_modelCategory {M_L' : ModelCategory C} (h : IsLeftBousfieldLocalization M M_L S)
    (h' : IsLeftBousfieldLocalization M M_L' S) :
    M_L = M_L' :=
  (ModelCategory.eq_iff_cofibrations_and_weakEquivalences M_L M_L').mpr
    ⟨h.cofibrations_eq.trans h'.cofibrations_eq.symm,
      h.weakEquivalences_eq.trans h'.weakEquivalences_eq.symm⟩

/-- **Universal property of left Bousfield localization (direct form)**: if `F : C ⥤ D` is a left
Quillen functor from `(C, M)` to `D` that sends every `S`-local equivalence of `M` to a weak
equivalence in `D`, then `F` is a left Quillen functor from `(C, M_L)` to `D`. -/
theorem isLeftQuillen (h : IsLeftBousfieldLocalization M M_L S)
    {D : Type u₁} [Category.{v₁} D]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
    (F : C ⥤ D)
    (hF : @Functor.IsLeftQuillen C _ D _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
      _ _ F)
    (hS : ∀ ⦃X Y : C⦄ (w : X ⟶ Y),
      @IsBousfieldLocalEquivalence C _ M S _ _ w → WeakEquivalence (F.map w)) :
    @Functor.IsLeftQuillen C _ D _ M_L.categoryWithCofibrations M_L.categoryWithWeakEquivalences
      _ _ F := by
  rw [@Functor.isLeftQuillen_iff C _ D _ M_L.categoryWithCofibrations
    M_L.categoryWithWeakEquivalences]
  rw [@Functor.isLeftQuillen_iff C _ D _ M.categoryWithCofibrations
    M.categoryWithWeakEquivalences] at hF
  refine ⟨fun X Y f hf ↦ hF.1 f ?_, fun X Y f _ hw ↦ hS f ?_⟩
  · exact (@cofibration_iff C _ _ _ _ M.categoryWithCofibrations).mpr
      (h.cofibrations_eq ▸ (@cofibration_iff C _ _ _ _ M_L.categoryWithCofibrations).mp hf)
  · exact h.weakEquivalences_eq ▸
      (@weakEquivalence_iff C _ _ _ _ M_L.categoryWithWeakEquivalences).mp hw

private lemma isRightQuillen_trivialFibration_of_left (h : IsLeftBousfieldLocalization M M_L S)
    {D : Type u₁} [Category.{v₁} D]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    {G : D ⥤ C}
    (hG_M : @Functor.IsRightQuillen D _ C _ _ _ M.categoryWithFibrations
      M.categoryWithWeakEquivalences G)
    {X Y : D} (t : X ⟶ Y) (ht : Fibration t) (htw : WeakEquivalence t) :
    @Fibration C _ _ _ (G.map t) M_L.categoryWithFibrations ∧
      @WeakEquivalence C _ _ _ (G.map t) M_L.categoryWithWeakEquivalences := by
  have hGt_M : @trivialFibrations C _ M.categoryWithFibrations
      M.categoryWithWeakEquivalences _ _ (G.map t) := by
    have h1 := (@Functor.isRightQuillen_iff D _ C _ _ _ M.categoryWithFibrations
      M.categoryWithWeakEquivalences G).mp hG_M
    exact ⟨(@fibration_iff C _ _ _ _ M.categoryWithFibrations).mp (h1.1 t ht),
      (@weakEquivalence_iff C _ _ _ _ M.categoryWithWeakEquivalences).mp (h1.2 t ht htw)⟩
  have hGt_L : @trivialFibrations C _ M_L.categoryWithFibrations
      M_L.categoryWithWeakEquivalences _ _ (G.map t) := h.trivialFibrations_eq.symm ▸ hGt_M
  exact ⟨(@fibration_iff C _ _ _ _ M_L.categoryWithFibrations).mpr hGt_L.1,
    (@weakEquivalence_iff C _ _ _ _ M_L.categoryWithWeakEquivalences).mpr hGt_L.2⟩

/-- **Hirschhorn universal property (right-proper target)**: if `adj : F ⊣ G` is a Quillen
adjunction from `(C, M)` to a right proper model category `D` such that `G` maps every fibrant
object of `D` to an `S`-local object of `M`, then `adj` is a Quillen adjunction from `(C, M_L)` to
`D`. -/
theorem isQuillen_of_isRightProper (h : IsLeftBousfieldLocalization M M_L S)
    {D : Type u₁} [Category.{v₁} D] [ModelCategory D] [IsRightProper D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (hadj : @Adjunction.IsQuillen C _ D _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
      _ _ F G adj)
    (hG_loc : ∀ Y : D, IsFibrant Y → @IsBousfieldLocalObject C _ M S (G.obj Y)) :
    @Adjunction.IsQuillen C _ D _ M_L.categoryWithCofibrations M_L.categoryWithWeakEquivalences
      _ _ F G adj := by
  have hG_M : @Functor.IsRightQuillen D _ C _ _ _ M.categoryWithFibrations
      M.categoryWithWeakEquivalences G :=
    @Adjunction.isRightQuillen C _ M D _ _ F G adj hadj
  rw [@Adjunction.isQuillen_iff_isRightQuillen C _ M_L D _ _ F G adj,
    @Functor.isRightQuillen_iff D _ C _ _ _ M_L.categoryWithFibrations
      M_L.categoryWithWeakEquivalences G]
  refine ⟨fun X Y p hp ↦ ?_,
    fun X Y t ht htw ↦ (h.isRightQuillen_trivialFibration_of_left hG_M t ht htw).2⟩
  -- Step 1: Take a fibrant replacement `rY.i : Y ⟶ rY.Z` and factor `p ≫ rY.i = facE.p ∘ facE.i`.
  let rY := factorizationData (trivialCofibrations D) (fibrations D) (terminal.from Y)
  have hrY_fib : IsFibrant rY.Z := by
    rw [isFibrant_iff_of_isTerminal rY.p terminalIsTerminal]; infer_instance
  let facE := factorizationData (trivialCofibrations D) (fibrations D) (p ≫ rY.i)
  have hE_fib : IsFibrant facE.Z := isFibrant_of_fibration facE.p
  -- Step 2: `G(facE.p)` is an `M`-fibration between `M_L`-fibrant objects, hence an
  -- `M_L`-fibration.
  have hq_fibL : @Fibration C _ _ _ (G.map facE.p) M_L.categoryWithFibrations := by
    have hq_M : @Fibration C _ _ _ (G.map facE.p) M.categoryWithFibrations :=
      ((@Functor.isRightQuillen_iff D _ C _ _ _ M.categoryWithFibrations
        M.categoryWithWeakEquivalences G).mp hG_M).1 facE.p inferInstance
    have hGE_fibM : @IsFibrant C _ M.categoryWithFibrations _ (G.obj facE.Z) :=
      @Adjunction.isFibrant_rightAdjoint_obj C _ M D _ _ F G adj hadj facE.Z hE_fib
    have hGRY_fibM : @IsFibrant C _ M.categoryWithFibrations _ (G.obj rY.Z) :=
      @Adjunction.isFibrant_rightAdjoint_obj C _ M D _ _ F G adj hadj rY.Z hrY_fib
    have hGE_fibL : @IsFibrant C _ M_L.categoryWithFibrations _ (G.obj facE.Z) :=
      (h.isFibrant_iff (G.obj facE.Z)).mpr ⟨hGE_fibM, hG_loc facE.Z hE_fib⟩
    have hGRY_fibL : @IsFibrant C _ M_L.categoryWithFibrations _ (G.obj rY.Z) :=
      (h.isFibrant_iff (G.obj rY.Z)).mpr ⟨hGRY_fibM, hG_loc rY.Z hrY_fib⟩
    exact h.fibration_of_isFibrant (G.map facE.p) hq_M hGE_fibL hGRY_fibL
  -- Step 3: Using right properness of `D`, exhibit `p` as a retract of the composite of a
  -- trivial fibration `facU.p` with the pullback of `facE.p` along `rY.i`, then apply `G`.
  let u : X ⟶ pullback facE.p rY.i := pullback.lift facE.i p facE.fac
  have hv_weq : WeakEquivalence (pullback.fst facE.p rY.i) :=
    weakEquivalence_of_isPullback (IsPullback.of_hasPullback facE.p rY.i)
  have hu_weq : WeakEquivalence u := by
    have hcomp : u ≫ pullback.fst facE.p rY.i = facE.i := pullback.lift_fst _ _ _
    have : WeakEquivalence (u ≫ pullback.fst facE.p rY.i) := by rw [hcomp]; infer_instance
    exact weakEquivalence_of_postcomp u (pullback.fst facE.p rY.i)
  let facU := factorizationData (trivialCofibrations D) (fibrations D) u
  have ht_weq : WeakEquivalence facU.p := weakEquivalence_of_precomp_of_fac facU.fac
  have sq : CommSq (𝟙 X) facU.i p (facU.p ≫ pullback.snd facE.p rY.i) :=
    ⟨by rw [id_comp, ← assoc, facU.fac, pullback.lift_snd]⟩
  have : Fibration p := hp
  let r : facU.Z ⟶ X := sq.lift
  have hret : RetractArrow p (facU.p ≫ pullback.snd facE.p rY.i) :=
    { i := Arrow.homMk facU.i (𝟙 Y) (by dsimp; rw [comp_id, ← assoc, facU.fac, pullback.lift_snd])
      r := Arrow.homMk r (𝟙 Y) (by simp [r, sq.fac_right])
      retract := by ext <;> simp [r, sq.fac_left] }
  have hGt_fibL : @Fibration C _ _ _ (G.map facU.p) M_L.categoryWithFibrations :=
    (h.isRightQuillen_trivialFibration_of_left hG_M facU.p inferInstance ht_weq).1
  have hGp'_fibL :
      @Fibration C _ _ _ (G.map (pullback.snd facE.p rY.i)) M_L.categoryWithFibrations := by
    have : G.IsRightAdjoint := adj.isRightAdjoint
    have hpb : IsPullback (G.map (pullback.fst facE.p rY.i))
        (G.map (pullback.snd facE.p rY.i)) (G.map facE.p) (G.map rY.i) :=
      (IsPullback.of_hasPullback facE.p rY.i).map G
    rw [@fibration_iff C _ _ _ _ M_L.categoryWithFibrations]
    let _ : ModelCategory C := M_L
    exact MorphismProperty.of_isPullback hpb
      ((fibration_iff (G.map facE.p)).mp hq_fibL)
  have hGcomp_fibL :
      @Fibration C _ _ _ (G.map (facU.p ≫ pullback.snd facE.p rY.i))
        M_L.categoryWithFibrations := by
    rw [G.map_comp]
    let _ : ModelCategory C := M_L
    have : Fibration (G.map facU.p) := hGt_fibL
    have : Fibration (G.map (pullback.snd facE.p rY.i)) := hGp'_fibL
    infer_instance
  rw [@fibration_iff C _ _ _ _ M_L.categoryWithFibrations]
  let _ : ModelCategory C := M_L
  exact MorphismProperty.of_retract (hret.map G)
    ((fibration_iff _).mp hGcomp_fibL)

/-- Left-Quillen functor projection of `isQuillen_of_isRightProper`. -/
theorem isLeftQuillen_of_isRightProper (h : IsLeftBousfieldLocalization M M_L S)
    {D : Type u₁} [Category.{v₁} D] [ModelCategory D] [IsRightProper D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (hadj : @Adjunction.IsQuillen C _ D _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
      _ _ F G adj)
    (hG_loc : ∀ Y : D, IsFibrant Y → @IsBousfieldLocalObject C _ M S (G.obj Y)) :
    @Functor.IsLeftQuillen C _ D _ M_L.categoryWithCofibrations M_L.categoryWithWeakEquivalences
      _ _ F :=
  (h.isQuillen_of_isRightProper adj hadj hG_loc).isLeftQuillen

/-- **Hirschhorn universal property (all objects of `M` cofibrant)**: if every object of `(C, M)`
is cofibrant and `adj : F ⊣ G` is a Quillen adjunction from `(C, M)` to `D` whose right adjoint
maps fibrant objects of `D` to `S`-local objects of `M`, then `adj` is a Quillen adjunction from
`(C, M_L)` to `D`. -/
theorem isQuillen_of_allCofibrant (h : IsLeftBousfieldLocalization M M_L S)
    {D : Type u₁} [Category.{v₁} D] [ModelCategory D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (hadj : @Adjunction.IsQuillen C _ D _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
      _ _ F G adj)
    (hcof : ∀ X : C, @IsCofibrant C _ M.categoryWithCofibrations _ X)
    (hG_loc : ∀ Y : D, IsFibrant Y → @IsBousfieldLocalObject C _ M S (G.obj Y)) :
    @Adjunction.IsQuillen C _ D _ M_L.categoryWithCofibrations M_L.categoryWithWeakEquivalences
      _ _ F G adj := by
  rw [@Adjunction.isQuillen_iff C _ D _ M_L.categoryWithCofibrations
    M_L.categoryWithWeakEquivalences]
  refine h.isLeftQuillen F hadj.isLeftQuillen fun X Y w hw ↦ ?_
  -- Step 1: Use the total derived adjunction to verify precomposition bijectivity into fibrant
  -- targets `Z : D`.
  let L₁ := (@weakEquivalences C _ M.categoryWithWeakEquivalences).Q
  let L₂ := (weakEquivalences D).Q
  let _ : ModelCategory C := M
  have : adj.IsQuillen := hadj
  have : IsCofibrant X := hcof X
  have : IsCofibrant Y := hcof Y
  let dAdj := adj.derivedAdjunction L₁ L₂
  let ε := adj.totalLeftDerivedCounit L₁ L₂
  let η := adj.totalRightDerivedUnit L₁ L₂
  have hbij_fib : ∀ (Z : D) [IsFibrant Z],
      Function.Bijective (fun (u : L₂.obj (F.obj Y) ⟶ L₂.obj Z) ↦ L₂.map (F.map w) ≫ u) := by
    intro Z hZ
    have hZ_loc : @IsBousfieldLocalObject C _ M S (G.obj Z) := hG_loc Z hZ
    have hw_Z : Function.Bijective
        (fun (u : L₁.obj Y ⟶ L₁.obj (G.obj Z)) ↦ L₁.map w ≫ u) :=
      (@isBousfieldLocalEquivalence_iff C _ M S X Y w).mp hw (G.obj Z) hZ_loc
    have hIsoX : IsIso (ε.app X) := inferInstance
    have hIsoY : IsIso (ε.app Y) := inferInstance
    have hIsoZ : IsIso (η.app Z) := inferInstance
    let eY : (L₂.obj (F.obj Y) ⟶ L₂.obj Z) ≃ (L₁.obj Y ⟶ L₁.obj (G.obj Z)) :=
      (Iso.homCongr (asIso (ε.app Y)).symm (Iso.refl (L₂.obj Z))).trans
        ((dAdj.homEquiv (L₁.obj Y) (L₂.obj Z)).trans
          (Iso.homCongr (Iso.refl (L₁.obj Y)) (asIso (η.app Z)).symm))
    let eX : (L₂.obj (F.obj X) ⟶ L₂.obj Z) ≃ (L₁.obj X ⟶ L₁.obj (G.obj Z)) :=
      (Iso.homCongr (asIso (ε.app X)).symm (Iso.refl (L₂.obj Z))).trans
        ((dAdj.homEquiv (L₁.obj X) (L₂.obj Z)).trans
          (Iso.homCongr (Iso.refl (L₁.obj X)) (asIso (η.app Z)).symm))
    refine (bijective_precomp_iff_of_equiv eY eX _ _ fun u ↦ ?_).mpr hw_Z
    dsimp [eY, eX, Iso.homCongr]
    rw [comp_id, comp_id, id_comp, id_comp]
    have hnatε : (adj.totalLeftDerived L₁ L₂).map (L₁.map w) ≫ ε.app Y =
        ε.app X ≫ L₂.map (F.map w) := ε.naturality w
    rw [← assoc, ← hnatε, assoc, dAdj.homEquiv_naturality_left, assoc]
  -- Step 2: Extend precomposition bijectivity to arbitrary `Z : D` via fibrant replacement, then
  -- conclude by saturation that `F.map w` is a weak equivalence in `D`.
  have hbij_all : ∀ Z : D,
      Function.Bijective (fun (u : L₂.obj (F.obj Y) ⟶ L₂.obj Z) ↦ L₂.map (F.map w) ≫ u) := by
    intro Z
    let rZ := factorizationData (trivialCofibrations D) (fibrations D) (terminal.from Z)
    have hrZ_fib : IsFibrant rZ.Z := by
      rw [isFibrant_iff_of_isTerminal rZ.p terminalIsTerminal]; infer_instance
    have hrZ_iso : IsIso (L₂.map rZ.i) :=
      (isIso_map_iff_weakEquivalence L₂ rZ.i).mpr inferInstance
    exact (bijective_precomp_target_iso_iff (L₂.map (F.map w)) (L₂.map rZ.i)).mpr
      (hbij_fib rZ.Z)
  have hiso : IsIso (L₂.map (F.map w)) :=
    isIso_of_bijective_precomp (L₂.map (F.map w)) (hbij_all (F.obj X)) (hbij_all (F.obj Y))
  exact (isIso_map_iff_weakEquivalence L₂ (F.map w)).mp hiso

end IsLeftBousfieldLocalization

namespace IsRightBousfieldLocalization

variable {M M_R : ModelCategory C} {S : MorphismProperty C}

/-- Every weak equivalence of `M` is a weak equivalence of `M_R`. -/
theorem weakEquivalences_le (h : IsRightBousfieldLocalization M M_R S) :
    @weakEquivalences C _ M.categoryWithWeakEquivalences ≤
      @weakEquivalences C _ M_R.categoryWithWeakEquivalences := by
  rw [h.weakEquivalences_eq]
  exact @weakEquivalences_le_isRightBousfieldColocalEquivalence C _ M S

/-- Every cofibration of `M_R` is a cofibration of `M`. -/
theorem cofibrations_le (h : IsRightBousfieldLocalization M M_R S) :
    @cofibrations C _ M_R.categoryWithCofibrations ≤
      @cofibrations C _ M.categoryWithCofibrations := by
  have htf :
      @trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences ≤
        @trivialFibrations C _ M_R.categoryWithFibrations M_R.categoryWithWeakEquivalences := by
    intro X Y f hf
    exact ⟨h.fibrations_eq ▸ hf.1, h.weakEquivalences_le f hf.2⟩
  rw [← trivialFibrations_llp_of M_R, ← trivialFibrations_llp_of M]
  intro X Y i hi A B p hp; exact hi _ (htf _ hp)

/-- `M_R` and `M` have the exact same trivial cofibrations (both equal `(fibrations M).llp`). -/
theorem trivialCofibrations_eq (h : IsRightBousfieldLocalization M M_R S) :
    @trivialCofibrations C _ M_R.categoryWithCofibrations M_R.categoryWithWeakEquivalences =
      @trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences := by
  rw [← fibrations_llp_of M_R, ← fibrations_llp_of M, h.fibrations_eq]

private lemma rightHomotopyRel_iff (h : IsRightBousfieldLocalization M M_R S)
    {W Y : C}
    (hW : @IsCofibrant C _ M_R.categoryWithCofibrations _ W)
    (hY : @IsFibrant C _ M.categoryWithFibrations _ Y)
    (g₁ g₂ : W ⟶ Y) :
    @RightHomotopyRel C _ M.categoryWithWeakEquivalences _ _ g₁ g₂ ↔
      @RightHomotopyRel C _ M_R.categoryWithWeakEquivalences _ _ g₁ g₂ := by
  have hY_R : @IsFibrant C _ M_R.categoryWithFibrations _ Y :=
    isFibrant_of_fibrations_le (le_of_eq h.fibrations_eq.symm) hY
  refine ⟨fun ⟨P, ⟨H⟩⟩ ↦ ?_, fun hR ↦ ?_⟩
  · let P_R := mapPathObjectOfWeakEquivalencesLE h.weakEquivalences_le Y P
    exact ⟨P_R, ⟨⟨H.h, H.h₀, H.h₁⟩⟩⟩
  · obtain ⟨P, hP⟩ := @PathObject.exists_very_good C _ M Y
    let P_R := mapPathObjectOfWeakEquivalencesLE h.weakEquivalences_le Y P
    have hP_R : @PathObject.IsGood C _ Y M_R.categoryWithWeakEquivalences P_R _
        M_R.categoryWithFibrations :=
      { fibration_p := (@fibration_iff C _ _ _ _ M_R.categoryWithFibrations).mpr
          (h.fibrations_eq ▸
            (@fibration_iff C _ _ _ _ M.categoryWithFibrations).mp
              (@PathObject.IsGood.fibration_p C _ Y M.categoryWithWeakEquivalences P _
                M.categoryWithFibrations hP.toIsGood)) }
    have H_R := @RightHomotopyRel.rightHomotopy C _ M_R W Y g₁ g₂ hW hY_R hR P_R hP_R
    exact ⟨P, ⟨⟨H_R.h, H_R.h₀, H_R.h₁⟩⟩⟩

private lemma liftLocalization_hom_bijective_of_right (h : IsRightBousfieldLocalization M M_R S)
    (W : C) (hW : @IsCofibrant C _ M_R.categoryWithCofibrations _ W) :
    let L := (@weakEquivalences C _ M.categoryWithWeakEquivalences).Q
    let L_R := (@weakEquivalences C _ M_R.categoryWithWeakEquivalences).Q
    let hInv : (@weakEquivalences C _ M.categoryWithWeakEquivalences).IsInvertedBy L_R :=
      fun _ _ f hf ↦ Localization.inverts L_R
        (@weakEquivalences C _ M_R.categoryWithWeakEquivalences) f (h.weakEquivalences_le f hf)
    let Φ := Localization.lift L_R hInv L
    let eΦ : L ⋙ Φ ≅ L_R := Localization.fac L_R hInv L
    ∀ (Y : C), @IsFibrant C _ M.categoryWithFibrations _ Y →
      Function.Bijective
        (fun (u : L.obj W ⟶ L.obj Y) ↦
          (eΦ.app W).inv ≫ Φ.map u ≫ (eΦ.app Y).hom) := by
  intro L L_R hInv Φ eΦ Y hY
  have hW_M : @IsCofibrant C _ M.categoryWithCofibrations _ W :=
    isCofibrant_of_cofibrations_le h.cofibrations_le hW
  have hY_R : @IsFibrant C _ M_R.categoryWithFibrations _ Y :=
    isFibrant_of_fibrations_le (le_of_eq h.fibrations_eq.symm) hY
  have hnat : ∀ g : W ⟶ Y,
      (eΦ.app W).inv ≫ Φ.map (L.map g) ≫ (eΦ.app Y).hom = L_R.map g := by
    intro g
    have hn : Φ.map (L.map g) ≫ (eΦ.app Y).hom = (eΦ.app W).hom ≫ L_R.map g :=
      eΦ.hom.naturality g
    rw [hn, ← assoc, Iso.inv_hom_id, id_comp]
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨g₁, rfl⟩ := @map_surjective_of_isLocalization C _ M _ _ L _ W Y hW_M hY u₁
    obtain ⟨g₂, rfl⟩ := @map_surjective_of_isLocalization C _ M _ _ L _ W Y hW_M hY u₂
    dsimp only at hu
    rw [hnat g₁, hnat g₂] at hu
    have hrel_R : @RightHomotopyRel C _ M_R.categoryWithWeakEquivalences _ _ g₁ g₂ :=
      (@RightHomotopyRel.iff_map_eq C _ M_R _ _ L_R _ W Y hW hY_R g₁ g₂).mpr hu
    have hrel_M : @RightHomotopyRel C _ M.categoryWithWeakEquivalences _ _ g₁ g₂ :=
      (h.rightHomotopyRel_iff hW hY g₁ g₂).mpr hrel_R
    exact (@RightHomotopyRel.iff_map_eq C _ M _ _ L _ W Y hW_M hY g₁ g₂).mp hrel_M
  · obtain ⟨g, rfl⟩ := @map_surjective_of_isLocalization C _ M_R _ _ L_R _ W Y hW hY_R v
    exact ⟨L.map g, hnat g⟩

private lemma isColocalObject_of_isCofibrant (h : IsRightBousfieldLocalization M M_R S)
    (W : C) (hW : @IsCofibrant C _ M_R.categoryWithCofibrations _ W) :
    @IsRightBousfieldColocalObject C _ M S W := by
  -- Step 1: Compare hom-sets in `Ho(C, M)` and `Ho(C, M_R)` from `W` to `M`-fibrant objects.
  let L := (@weakEquivalences C _ M.categoryWithWeakEquivalences).Q
  let L_R := (@weakEquivalences C _ M_R.categoryWithWeakEquivalences).Q
  have hInv : (@weakEquivalences C _ M.categoryWithWeakEquivalences).IsInvertedBy L_R :=
    fun _ _ f hf ↦ Localization.inverts L_R
      (@weakEquivalences C _ M_R.categoryWithWeakEquivalences) f (h.weakEquivalences_le f hf)
  let Φ := Localization.lift L_R hInv L
  let eΦ : L ⋙ Φ ≅ L_R := Localization.fac L_R hInv L
  have hΦ_bij := h.liftLocalization_hom_bijective_of_right W hW
  -- Step 2: Given `f : A ⟶ B` in `S`, lift `f` to `f' : rA.Z ⟶ rB.Z` between `M`-fibrant
  -- replacements.
  rw [@isRightBousfieldColocalObject_iff C _ M S W]
  intro A B f hf
  let rA := factorTrivCofFib M (terminal.from A)
  let rB := factorTrivCofFib M (terminal.from B)
  have hrA_fib : @IsFibrant C _ M.categoryWithFibrations _ rA.Z :=
    isFibrant_factorTrivCofFib_terminal M A
  have hrB_fib : @IsFibrant C _ M.categoryWithFibrations _ rB.Z :=
    isFibrant_factorTrivCofFib_terminal M B
  have hrA_weq : @WeakEquivalence C _ _ _ rA.i M.categoryWithWeakEquivalences :=
    (@weakEquivalence_iff C _ _ _ _ M.categoryWithWeakEquivalences).mpr rA.hi.2
  have hrB_weq : @WeakEquivalence C _ _ _ rB.i M.categoryWithWeakEquivalences :=
    (@weakEquivalence_iff C _ _ _ _ M.categoryWithWeakEquivalences).mpr rB.hi.2
  have sqR : CommSq (f ≫ rB.i) rA.i (terminal.from rB.Z) (terminal.from rA.Z) :=
    ⟨terminal.hom_ext _ _⟩
  have : sqR.HasLift := by
    let _ : ModelCategory C := M
    have : Cofibration rA.i := (cofibration_iff rA.i).mpr rA.hi.1
    have : WeakEquivalence rA.i := hrA_weq
    have : IsFibrant rB.Z := hrB_fib
    infer_instance
  let f' : rA.Z ⟶ rB.Z := sqR.lift
  have hf'_fac : rA.i ≫ f' = f ≫ rB.i := sqR.fac_left
  -- Step 3: `f'` is an `M_R`-weak equivalence, hence `L_R.map f'` is invertible; transfer
  -- postcomposition bijectivity to `L.map f'` and along `rA.i`, `rB.i` to `L.map f`.
  have hf'_weqR : @WeakEquivalence C _ _ _ f' M_R.categoryWithWeakEquivalences := by
    let _ : ModelCategory C := M_R
    have hrA_R : WeakEquivalence rA.i :=
      (weakEquivalence_iff rA.i).mpr (h.weakEquivalences_le rA.i rA.hi.2)
    have hrB_R : WeakEquivalence rB.i :=
      (weakEquivalence_iff rB.i).mpr (h.weakEquivalences_le rB.i rB.hi.2)
    have hf_R : WeakEquivalence f :=
      (weakEquivalence_iff f).mpr
        (h.weakEquivalences_eq ▸ @le_isRightBousfieldColocalEquivalence C _ M S _ _ f hf)
    have hcomp : WeakEquivalence (rA.i ≫ f') := by rw [hf'_fac]; infer_instance
    exact weakEquivalence_of_precomp rA.i f'
  have hf'_isoR : IsIso (L_R.map f') :=
    (@isIso_map_iff_weakEquivalence C _ M_R _ _ L_R _ _ _ f').mpr hf'_weqR
  have hf'_bijR : Function.Bijective (fun (u : L_R.obj W ⟶ L_R.obj rA.Z) ↦ u ≫ L_R.map f') :=
    bijective_postcomp_of_iso (L_R.map f')
  have hf'_bijM : Function.Bijective (fun (u : L.obj W ⟶ L.obj rA.Z) ↦ u ≫ L.map f') := by
    let eA := Equiv.ofBijective _ (hΦ_bij rA.Z hrA_fib)
    let eB := Equiv.ofBijective _ (hΦ_bij rB.Z hrB_fib)
    refine (bijective_precomp_iff_of_equiv eA eB _ _ fun u ↦ ?_).mpr hf'_bijR
    change (eΦ.app W).inv ≫ Φ.map (u ≫ L.map f') ≫ (eΦ.app rB.Z).hom =
      ((eΦ.app W).inv ≫ Φ.map u ≫ (eΦ.app rA.Z).hom) ≫ L_R.map f'
    have hn : Φ.map (L.map f') ≫ (eΦ.app rB.Z).hom = (eΦ.app rA.Z).hom ≫ L_R.map f' :=
      eΦ.hom.naturality f'
    rw [Φ.map_comp, assoc, assoc, hn]; simp only [assoc]
  have hrA_iso : IsIso (L.map rA.i) :=
    (@isIso_map_iff_weakEquivalence C _ M _ _ L _ _ _ rA.i).mpr hrA_weq
  have hrB_iso : IsIso (L.map rB.i) :=
    (@isIso_map_iff_weakEquivalence C _ M _ _ L _ _ _ rB.i).mpr hrB_weq
  have hfacL : L.map rA.i ≫ L.map f' = L.map f ≫ L.map rB.i := by
    rw [← L.map_comp, hf'_fac, L.map_comp]
  let eA' : (L.obj W ⟶ L.obj A) ≃ (L.obj W ⟶ L.obj rA.Z) :=
    Iso.homCongr (Iso.refl (L.obj W)) (asIso (L.map rA.i))
  let eB' : (L.obj W ⟶ L.obj B) ≃ (L.obj W ⟶ L.obj rB.Z) :=
    Iso.homCongr (Iso.refl (L.obj W)) (asIso (L.map rB.i))
  exact (bijective_precomp_iff_of_equiv eA' eB' _ _ fun u ↦ by
    dsimp [eA', eB', Iso.homCongr]
    change 𝟙 (L.obj W) ≫ (u ≫ L.map f) ≫ L.map rB.i = (𝟙 (L.obj W) ≫ u ≫ L.map rA.i) ≫ L.map f'
    simp only [id_comp, assoc, ← hfacL]).mpr hf'_bijM

/-- Characterization of cofibrant objects in a right Bousfield localization: an object `W : C` is
cofibrant in `M_R` if and only if it is cofibrant in `M` and `S`-colocal in `M`. -/
theorem isCofibrant_iff (h : IsRightBousfieldLocalization M M_R S) (W : C) :
    @IsCofibrant C _ M_R.categoryWithCofibrations _ W ↔
      @IsCofibrant C _ M.categoryWithCofibrations _ W ∧
        @IsRightBousfieldColocalObject C _ M S W := by
  refine ⟨fun hW ↦ ?_, fun ⟨hW_cof, hW_coloc⟩ ↦ ?_⟩
  · -- Forward: `M_R`-cofibrant objects are `M`-cofibrant (since `Cof(M_R) ≤ Cof(M)`) and
    -- `S`-colocal.
    exact ⟨isCofibrant_of_cofibrations_le h.cofibrations_le hW,
      h.isColocalObject_of_isCofibrant W hW⟩
  · -- Converse: factor `⊥_ C ⟶ W` in `M_R`, use dual Bousfield–Whitehead on `qW.p`, and lift.
    let qW := factorCofTrivFib M_R (initial.to W)
    have hqW_cofR : @IsCofibrant C _ M_R.categoryWithCofibrations _ qW.Z :=
      isCofibrant_factorCofTrivFib_initial M_R W
    have hqW_coloc : @IsRightBousfieldColocalObject C _ M S qW.Z :=
      h.isColocalObject_of_isCofibrant qW.Z hqW_cofR
    have hp_colocEq : @IsRightBousfieldColocalEquivalence C _ M S _ _ qW.p :=
      h.weakEquivalences_eq ▸ qW.hp.2
    have hp_weqM : @WeakEquivalence C _ _ _ qW.p M.categoryWithWeakEquivalences :=
      @isWeakEquivalence_of_isRightBousfieldColocalEquivalence_of_isColocalObject C _ M S _ _
        qW.p hp_colocEq hqW_coloc hW_coloc
    have hp_fibM : @Fibration C _ _ _ qW.p M.categoryWithFibrations :=
      (@fibration_iff C _ _ _ _ M.categoryWithFibrations).mpr (h.fibrations_eq ▸ qW.hp.1)
    have sq : CommSq (initial.to qW.Z) (initial.to W) qW.p (𝟙 W) :=
      ⟨initial.hom_ext _ _⟩
    have : sq.HasLift := by
      let _ : ModelCategory C := M
      have : IsCofibrant W := hW_cof
      have : Fibration qW.p := hp_fibM
      have : WeakEquivalence qW.p := hp_weqM
      infer_instance
    let s : W ⟶ qW.Z := sq.lift
    have hret : RetractArrow (initial.to W) qW.i :=
      { i := Arrow.homMk (𝟙 (⊥_ C)) s (by simpa using initial.hom_ext _ _)
        r := Arrow.homMk (𝟙 (⊥_ C)) qW.p (by simp [qW.fac])
        retract := by ext <;> simp [s, sq.fac_right] }
    rw [_root_.HomotopicalAlgebra.isCofibrant_iff (C := C) W,
      @cofibration_iff C _ _ _ _ M_R.categoryWithCofibrations]
    let _ : ModelCategory C := M_R
    exact MorphismProperty.of_retract hret qW.hi

/-- An `M`-cofibration between `M_R`-cofibrant objects is an `M_R`-cofibration. -/
theorem cofibration_of_isCofibrant (h : IsRightBousfieldLocalization M M_R S)
    {A B : C} (i : A ⟶ B)
    (hi : @Cofibration C _ _ _ i M.categoryWithCofibrations)
    (hA : @IsCofibrant C _ M_R.categoryWithCofibrations _ A)
    (hB : @IsCofibrant C _ M_R.categoryWithCofibrations _ B) :
    @Cofibration C _ _ _ i M_R.categoryWithCofibrations := by
  -- Step 1: Factor `i` in `M_R` as an `M_R`-cofibration `fac.i` followed by an `M_R`-trivial
  -- fibration `fac.p`; then `fac.Z` is `M_R`-cofibrant, hence `S`-colocal.
  let fac := factorCofTrivFib M_R i
  have hZ_cofR : @IsCofibrant C _ M_R.categoryWithCofibrations _ fac.Z := by
    let _ : ModelCategory C := M_R
    have : IsCofibrant A := hA
    have : Cofibration fac.i := (cofibration_iff fac.i).mpr fac.hi
    exact isCofibrant_of_cofibration fac.i
  have hB_coloc : @IsRightBousfieldColocalObject C _ M S B := (h.isCofibrant_iff B).mp hB |>.2
  have hZ_coloc : @IsRightBousfieldColocalObject C _ M S fac.Z :=
    (h.isCofibrant_iff fac.Z).mp hZ_cofR |>.2
  -- Step 2: By dual Bousfield–Whitehead, `fac.p` is an `M`-trivial fibration; lift against `i` to
  -- exhibit `i` as a retract of `fac.i`.
  have hp_weqM : @WeakEquivalence C _ _ _ fac.p M.categoryWithWeakEquivalences :=
    @isWeakEquivalence_of_isRightBousfieldColocalEquivalence_of_isColocalObject C _ M S _ _ fac.p
      (h.weakEquivalences_eq ▸ fac.hp.2) hZ_coloc hB_coloc
  have hp_fibM : @Fibration C _ _ _ fac.p M.categoryWithFibrations :=
    (@fibration_iff C _ _ _ _ M.categoryWithFibrations).mpr (h.fibrations_eq ▸ fac.hp.1)
  have sq : CommSq fac.i i fac.p (𝟙 B) := ⟨by simp [fac.fac]⟩
  have : sq.HasLift := by
    let _ : ModelCategory C := M
    have : Cofibration i := hi
    have : Fibration fac.p := hp_fibM
    have : WeakEquivalence fac.p := hp_weqM
    infer_instance
  let s : B ⟶ fac.Z := sq.lift
  have hret : RetractArrow i fac.i :=
    { i := Arrow.homMk (𝟙 A) s (by simp [s, sq.fac_left])
      r := Arrow.homMk (𝟙 A) fac.p (by simp [fac.fac])
      retract := by ext <;> simp [s, sq.fac_right] }
  rw [@cofibration_iff C _ _ _ _ M_R.categoryWithCofibrations]
  let _ : ModelCategory C := M_R
  exact MorphismProperty.of_retract hret fac.hi

/-- **Uniqueness of right Bousfield localization**: any two right Bousfield localizations of `M` at
`S` are equal as `ModelCategory C` structures. -/
theorem eq_modelCategory {M_R' : ModelCategory C} (h : IsRightBousfieldLocalization M M_R S)
    (h' : IsRightBousfieldLocalization M M_R' S) :
    M_R = M_R' :=
  (ModelCategory.eq_iff_fibrations_and_weakEquivalences M_R M_R').mpr
    ⟨h.fibrations_eq.trans h'.fibrations_eq.symm,
      h.weakEquivalences_eq.trans h'.weakEquivalences_eq.symm⟩

/-- **Universal property of right Bousfield localization (direct form)**: if `G : C ⥤ D` is a right
Quillen functor from `(C, M)` to `D` that sends every `S`-colocal equivalence of `M` to a weak
equivalence in `D`, then `G` is a right Quillen functor from `(C, M_R)` to `D`. -/
theorem isRightQuillen (h : IsRightBousfieldLocalization M M_R S)
    {D : Type u₁} [Category.{v₁} D]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    (G : C ⥤ D)
    (hG : @Functor.IsRightQuillen C _ D _ M.categoryWithFibrations M.categoryWithWeakEquivalences
      _ _ G)
    (hS : ∀ ⦃X Y : C⦄ (w : X ⟶ Y),
      @IsRightBousfieldColocalEquivalence C _ M S _ _ w → WeakEquivalence (G.map w)) :
    @Functor.IsRightQuillen C _ D _ M_R.categoryWithFibrations M_R.categoryWithWeakEquivalences
      _ _ G := by
  rw [@Functor.isRightQuillen_iff C _ D _ M_R.categoryWithFibrations
    M_R.categoryWithWeakEquivalences]
  rw [@Functor.isRightQuillen_iff C _ D _ M.categoryWithFibrations
    M.categoryWithWeakEquivalences] at hG
  refine ⟨fun X Y f hf ↦ hG.1 f ?_, fun X Y f _ hw ↦ hS f ?_⟩
  · exact (@fibration_iff C _ _ _ _ M.categoryWithFibrations).mpr
      (h.fibrations_eq ▸ (@fibration_iff C _ _ _ _ M_R.categoryWithFibrations).mp hf)
  · exact h.weakEquivalences_eq ▸
      (@weakEquivalence_iff C _ _ _ _ M_R.categoryWithWeakEquivalences).mp hw

private lemma isLeftQuillen_trivialCofibration_of_right (h : IsRightBousfieldLocalization M M_R S)
    {D : Type u₁} [Category.{v₁} D]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
    {F : D ⥤ C}
    (hF_M : @Functor.IsLeftQuillen D _ C _ _ _ M.categoryWithCofibrations
      M.categoryWithWeakEquivalences F)
    {X Y : D} (t : X ⟶ Y) (ht : Cofibration t) (htw : WeakEquivalence t) :
    @Cofibration C _ _ _ (F.map t) M_R.categoryWithCofibrations ∧
      @WeakEquivalence C _ _ _ (F.map t) M_R.categoryWithWeakEquivalences := by
  have hFt_M : @trivialCofibrations C _ M.categoryWithCofibrations
      M.categoryWithWeakEquivalences _ _ (F.map t) := by
    have h1 := (@Functor.isLeftQuillen_iff D _ C _ _ _ M.categoryWithCofibrations
      M.categoryWithWeakEquivalences F).mp hF_M
    exact ⟨(@cofibration_iff C _ _ _ _ M.categoryWithCofibrations).mp (h1.1 t ht),
      (@weakEquivalence_iff C _ _ _ _ M.categoryWithWeakEquivalences).mp (h1.2 t ht htw)⟩
  have hFt_R : @trivialCofibrations C _ M_R.categoryWithCofibrations
      M_R.categoryWithWeakEquivalences _ _ (F.map t) := h.trivialCofibrations_eq.symm ▸ hFt_M
  exact ⟨(@cofibration_iff C _ _ _ _ M_R.categoryWithCofibrations).mpr hFt_R.1,
    (@weakEquivalence_iff C _ _ _ _ M_R.categoryWithWeakEquivalences).mpr hFt_R.2⟩

/-- **Dual Hirschhorn universal property (left-proper domain)**: if `adj : F ⊣ G` is a Quillen
adjunction from a left proper model category `D` to `(C, M)` such that `F` maps every cofibrant
object of `D` to an `S`-colocal object of `M`, then `adj` is a Quillen adjunction from `D` to
`(C, M_R)`. -/
theorem isQuillen_of_isLeftProper (h : IsRightBousfieldLocalization M M_R S)
    {D : Type u₁} [Category.{v₁} D] [ModelCategory D] [IsLeftProper D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G)
    (hadj : @Adjunction.IsQuillen D _ C _ _ _ M.categoryWithCofibrations
      M.categoryWithWeakEquivalences F G adj)
    (hF_coloc : ∀ X : D, IsCofibrant X → @IsRightBousfieldColocalObject C _ M S (F.obj X)) :
    @Adjunction.IsQuillen D _ C _ _ _ M_R.categoryWithCofibrations
      M_R.categoryWithWeakEquivalences F G adj := by
  rw [@Adjunction.isQuillen_iff D _ C _ _ _ M_R.categoryWithCofibrations
      M_R.categoryWithWeakEquivalences F G adj,
    @Functor.isLeftQuillen_iff D _ C _ _ _ M_R.categoryWithCofibrations
      M_R.categoryWithWeakEquivalences F]
  have hF_M : @Functor.IsLeftQuillen D _ C _ _ _ M.categoryWithCofibrations
      M.categoryWithWeakEquivalences F := hadj.isLeftQuillen
  refine ⟨fun X Y i hi ↦ ?_,
    fun X Y t ht htw ↦ (h.isLeftQuillen_trivialCofibration_of_right hF_M t ht htw).2⟩
  -- Step 1: Take a cofibrant replacement `qX.p : qX.Z ⟶ X` and factor `qX.p ≫ i = facB.p ∘ facB.i`.
  let qX := factorizationData (cofibrations D) (trivialFibrations D) (initial.to X)
  have hqX_cof : IsCofibrant qX.Z := by
    rw [isCofibrant_iff_of_isInitial qX.i initialIsInitial]; infer_instance
  let facB := factorizationData (cofibrations D) (trivialFibrations D) (qX.p ≫ i)
  have hB_cof : IsCofibrant facB.Z := isCofibrant_of_cofibration facB.i
  -- Step 2: `F(facB.i)` is an `M`-cofibration between `M_R`-cofibrant objects, hence an
  -- `M_R`-cofibration.
  have hj_cofR : @Cofibration C _ _ _ (F.map facB.i) M_R.categoryWithCofibrations := by
    have hj_M : @Cofibration C _ _ _ (F.map facB.i) M.categoryWithCofibrations :=
      ((@Functor.isLeftQuillen_iff D _ C _ _ _ M.categoryWithCofibrations
        M.categoryWithWeakEquivalences F).mp hF_M).1 facB.i inferInstance
    have hFqX_cofM : @IsCofibrant C _ M.categoryWithCofibrations _ (F.obj qX.Z) :=
      @Adjunction.isCofibrant_leftAdjoint_obj D _ _ C _ M F G adj hadj qX.Z hqX_cof
    have hFB_cofM : @IsCofibrant C _ M.categoryWithCofibrations _ (F.obj facB.Z) :=
      @Adjunction.isCofibrant_leftAdjoint_obj D _ _ C _ M F G adj hadj facB.Z hB_cof
    have hFqX_cofR : @IsCofibrant C _ M_R.categoryWithCofibrations _ (F.obj qX.Z) :=
      (h.isCofibrant_iff (F.obj qX.Z)).mpr ⟨hFqX_cofM, hF_coloc qX.Z hqX_cof⟩
    have hFB_cofR : @IsCofibrant C _ M_R.categoryWithCofibrations _ (F.obj facB.Z) :=
      (h.isCofibrant_iff (F.obj facB.Z)).mpr ⟨hFB_cofM, hF_coloc facB.Z hB_cof⟩
    exact h.cofibration_of_isCofibrant (F.map facB.i) hj_M hFqX_cofR hFB_cofR
  -- Step 3: Using left properness of `D`, exhibit `i` as a retract of the composite of the pushout
  -- of `facB.i` along `qX.p` with a trivial cofibration `facU.i`, then apply `F`.
  let u : pushout facB.i qX.p ⟶ Y := pushout.desc facB.p i facB.fac
  have hv_weq : WeakEquivalence (pushout.inl facB.i qX.p) :=
    weakEquivalence_of_isPushout (IsPushout.of_hasPushout facB.i qX.p)
  have hu_weq : WeakEquivalence u := by
    have hcomp : pushout.inl facB.i qX.p ≫ u = facB.p := pushout.inl_desc _ _ _
    have : WeakEquivalence (pushout.inl facB.i qX.p ≫ u) := by rw [hcomp]; infer_instance
    exact weakEquivalence_of_precomp (pushout.inl facB.i qX.p) u
  let facU := factorizationData (cofibrations D) (trivialFibrations D) u
  have ht_weq : WeakEquivalence facU.i := weakEquivalence_of_postcomp_of_fac facU.fac
  have sq : CommSq (pushout.inr facB.i qX.p ≫ facU.i) i facU.p (𝟙 Y) :=
    ⟨by rw [assoc, facU.fac, pushout.inr_desc, comp_id]⟩
  have : Cofibration i := hi
  let s : Y ⟶ facU.Z := sq.lift
  have hret : RetractArrow i (pushout.inr facB.i qX.p ≫ facU.i) :=
    { i := Arrow.homMk (𝟙 X) s (by simp [s, sq.fac_left])
      r := Arrow.homMk (𝟙 X) facU.p (by dsimp; rw [id_comp, assoc, facU.fac, pushout.inr_desc])
      retract := by ext <;> simp [s, sq.fac_right] }
  have hFt_cofR : @Cofibration C _ _ _ (F.map facU.i) M_R.categoryWithCofibrations :=
    (h.isLeftQuillen_trivialCofibration_of_right hF_M facU.i inferInstance ht_weq).1
  have hFi'_cofR :
      @Cofibration C _ _ _ (F.map (pushout.inr facB.i qX.p)) M_R.categoryWithCofibrations := by
    have : F.IsLeftAdjoint := adj.isLeftAdjoint
    have hpo : IsPushout (F.map facB.i) (F.map qX.p)
        (F.map (pushout.inl facB.i qX.p)) (F.map (pushout.inr facB.i qX.p)) :=
      (IsPushout.of_hasPushout facB.i qX.p).map F
    rw [@cofibration_iff C _ _ _ _ M_R.categoryWithCofibrations]
    let _ : ModelCategory C := M_R
    exact MorphismProperty.of_isPushout hpo.flip
      ((cofibration_iff (F.map facB.i)).mp hj_cofR)
  have hFcomp_cofR :
      @Cofibration C _ _ _ (F.map (pushout.inr facB.i qX.p ≫ facU.i))
        M_R.categoryWithCofibrations := by
    rw [F.map_comp]
    let _ : ModelCategory C := M_R
    have : Cofibration (F.map (pushout.inr facB.i qX.p)) := hFi'_cofR
    have : Cofibration (F.map facU.i) := hFt_cofR
    infer_instance
  rw [@cofibration_iff C _ _ _ _ M_R.categoryWithCofibrations]
  let _ : ModelCategory C := M_R
  exact MorphismProperty.of_retract (hret.map F)
    ((cofibration_iff _).mp hFcomp_cofR)

/-- Right-Quillen functor projection of `isQuillen_of_isLeftProper`. -/
theorem isRightQuillen_of_isLeftProper (h : IsRightBousfieldLocalization M M_R S)
    {D : Type u₁} [Category.{v₁} D] [ModelCategory D] [IsLeftProper D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G)
    (hadj : @Adjunction.IsQuillen D _ C _ _ _ M.categoryWithCofibrations
      M.categoryWithWeakEquivalences F G adj)
    (hF_coloc : ∀ X : D, IsCofibrant X → @IsRightBousfieldColocalObject C _ M S (F.obj X)) :
    @Functor.IsRightQuillen C _ D _ M_R.categoryWithFibrations M_R.categoryWithWeakEquivalences
      _ _ G :=
  @Adjunction.isRightQuillen D _ _ C _ M_R F G adj
    (h.isQuillen_of_isLeftProper adj hadj hF_coloc)

/-- **Dual Hirschhorn universal property (all objects of `M` fibrant)**: if every object of
`(C, M)` is fibrant and `adj : F ⊣ G` is a Quillen adjunction from `D` to `(C, M)` whose left
adjoint maps cofibrant objects of `D` to `S`-colocal objects of `M`, then `adj` is a Quillen
adjunction from `D` to `(C, M_R)`. -/
theorem isQuillen_of_allFibrant (h : IsRightBousfieldLocalization M M_R S)
    {D : Type u₁} [Category.{v₁} D] [ModelCategory D]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G)
    (hadj : @Adjunction.IsQuillen D _ C _ _ _ M.categoryWithCofibrations
      M.categoryWithWeakEquivalences F G adj)
    (hfib : ∀ X : C, @IsFibrant C _ M.categoryWithFibrations _ X)
    (hF_coloc : ∀ X : D, IsCofibrant X → @IsRightBousfieldColocalObject C _ M S (F.obj X)) :
    @Adjunction.IsQuillen D _ C _ _ _ M_R.categoryWithCofibrations
      M_R.categoryWithWeakEquivalences F G adj := by
  rw [@Adjunction.isQuillen_iff_isRightQuillen D _ _ C _ M_R F G adj]
  refine h.isRightQuillen G (@Adjunction.isRightQuillen D _ _ C _ M F G adj hadj) fun X Y w hw ↦ ?_
  -- Step 1: Use the total derived adjunction to verify postcomposition bijectivity from cofibrant
  -- sources `Z : D`.
  let L₁ := (weakEquivalences D).Q
  let L₂ := (@weakEquivalences C _ M.categoryWithWeakEquivalences).Q
  let _ : ModelCategory C := M
  have : adj.IsQuillen := hadj
  have : IsFibrant X := hfib X
  have : IsFibrant Y := hfib Y
  let dAdj := adj.derivedAdjunction L₁ L₂
  let ε := adj.totalLeftDerivedCounit L₁ L₂
  let η := adj.totalRightDerivedUnit L₁ L₂
  have hbij_cof : ∀ (Z : D) [IsCofibrant Z],
      Function.Bijective (fun (u : L₁.obj Z ⟶ L₁.obj (G.obj X)) ↦ u ≫ L₁.map (G.map w)) := by
    intro Z hZ
    have hZ_coloc : @IsRightBousfieldColocalObject C _ M S (F.obj Z) := hF_coloc Z hZ
    have hw_Z : Function.Bijective
        (fun (u : L₂.obj (F.obj Z) ⟶ L₂.obj X) ↦ u ≫ L₂.map w) :=
      (@isRightBousfieldColocalEquivalence_iff C _ M S X Y w).mp hw (F.obj Z) hZ_coloc
    have hIsoX : IsIso (η.app X) := inferInstance
    have hIsoY : IsIso (η.app Y) := inferInstance
    have hIsoZ : IsIso (ε.app Z) := inferInstance
    let eX : (L₁.obj Z ⟶ L₁.obj (G.obj X)) ≃ (L₂.obj (F.obj Z) ⟶ L₂.obj X) :=
      (Iso.homCongr (Iso.refl (L₁.obj Z)) (asIso (η.app X))).trans
        ((dAdj.homEquiv (L₁.obj Z) (L₂.obj X)).symm.trans
          (Iso.homCongr (asIso (ε.app Z)) (Iso.refl (L₂.obj X))))
    let eY : (L₁.obj Z ⟶ L₁.obj (G.obj Y)) ≃ (L₂.obj (F.obj Z) ⟶ L₂.obj Y) :=
      (Iso.homCongr (Iso.refl (L₁.obj Z)) (asIso (η.app Y))).trans
        ((dAdj.homEquiv (L₁.obj Z) (L₂.obj Y)).symm.trans
          (Iso.homCongr (asIso (ε.app Z)) (Iso.refl (L₂.obj Y))))
    refine (bijective_precomp_iff_of_equiv eX eY _ _ fun u ↦ ?_).mpr hw_Z
    dsimp [eX, eY, Iso.homCongr]
    rw [comp_id, comp_id, id_comp, id_comp]
    have hnatη : L₁.map (G.map w) ≫ η.app Y =
        η.app X ≫ (adj.totalRightDerived L₁ L₂).map (L₂.map w) := η.naturality w
    have hder := dAdj.homEquiv_naturality_right_symm (u ≫ η.app X) (L₂.map w)
    rw [assoc, hnatη, ← assoc]
    change (asIso (ε.app Z)).inv ≫
        (dAdj.homEquiv (L₁.obj Z) (L₂.obj Y)).symm
          ((u ≫ η.app X) ≫ (adj.totalRightDerived L₁ L₂).map (L₂.map w)) =
      ((asIso (ε.app Z)).inv ≫
        (dAdj.homEquiv (L₁.obj Z) (L₂.obj X)).symm (u ≫ η.app X)) ≫ L₂.map w
    rw [hder, assoc]
  -- Step 2: Extend postcomposition bijectivity to arbitrary `Z : D` via cofibrant replacement,
  -- then conclude by saturation that `G.map w` is a weak equivalence in `D`.
  have hbij_all : ∀ Z : D,
      Function.Bijective (fun (u : L₁.obj Z ⟶ L₁.obj (G.obj X)) ↦ u ≫ L₁.map (G.map w)) := by
    intro Z
    let qZ := factorizationData (cofibrations D) (trivialFibrations D) (initial.to Z)
    have hqZ_cof : IsCofibrant qZ.Z := by
      rw [isCofibrant_iff_of_isInitial qZ.i initialIsInitial]; infer_instance
    have hqZ_iso : IsIso (L₁.map qZ.p) :=
      (isIso_map_iff_weakEquivalence L₁ qZ.p).mpr inferInstance
    exact (bijective_postcomp_source_iso_iff (L₁.map (G.map w)) (L₁.map qZ.p)).mpr
      (hbij_cof qZ.Z)
  have hiso : IsIso (L₁.map (G.map w)) :=
    isIso_of_bijective_postcomp (L₁.map (G.map w)) (hbij_all (G.obj X)) (hbij_all (G.obj Y))
  exact (isIso_map_iff_weakEquivalence L₁ (G.map w)).mp hiso

end IsRightBousfieldLocalization

end LocalizationStructures

/-! ### Non-Trivial Witness on the Poset Category `Bool` -/

section Witness

/-- Non-trivial witness for left Bousfield localization on the two-element poset `Bool`:
localizing the discrete model structure `ModelCategory.discrete Bool` at the single non-isomorphism
`false ⟶ true` yields the distinct model structure `ModelCategory.rightIndiscrete Bool`, with
`true` local and `false` non-local. -/
theorem exists_nontrivial_isLeftBousfieldLocalization :
    ∃ (S : MorphismProperty Bool),
      Nontrivial Bool ∧
      ModelCategory.discrete Bool ≠ ModelCategory.rightIndiscrete Bool ∧
      (∀ ⦃X Y : Bool⦄ (f : X ⟶ Y), S f ↔ X = false ∧ Y = true) ∧
      S (homOfLE (Bool.false_le true)) ∧
      @IsBousfieldLocalObject Bool _ (ModelCategory.discrete Bool) S true ∧
      ¬ @IsBousfieldLocalObject Bool _ (ModelCategory.discrete Bool) S false ∧
      IsLeftBousfieldLocalization (ModelCategory.discrete Bool)
        (ModelCategory.rightIndiscrete Bool) S := by
  let S : MorphismProperty Bool := fun X Y _ ↦ X = false ∧ Y = true
  have hIdLoc :
      (𝟭 Bool).IsLocalization
        (@weakEquivalences Bool _ (ModelCategory.discrete Bool).categoryWithWeakEquivalences) := by
    rw [ModelCategory.discrete_weakEquivalences]
    infer_instance
  have htrue : @IsBousfieldLocalObject Bool _ (ModelCategory.discrete Bool) S true := by
    rw [@isBousfieldLocalObject_iff_of_isLocalization Bool _ (ModelCategory.discrete Bool)
      Bool _ (𝟭 Bool) hIdLoc S true]
    intro A B f hf
    refine ⟨fun u₁ u₂ _ ↦ Subsingleton.elim u₁ u₂, fun _ ↦
      ⟨homOfLE (Bool.le_true B), Subsingleton.elim _ _⟩⟩
  have hfalse : ¬ @IsBousfieldLocalObject Bool _ (ModelCategory.discrete Bool) S false := by
    rw [@isBousfieldLocalObject_iff_of_isLocalization Bool _ (ModelCategory.discrete Bool)
      Bool _ (𝟭 Bool) hIdLoc S false]
    intro hloc
    obtain ⟨g, _⟩ := (hloc (homOfLE (Bool.false_le true)) ⟨rfl, rfl⟩).2 (𝟙 false)
    exact Bool.false_ne_true (leOfHom g rfl)
  refine ⟨S, inferInstance, ModelCategory.extremal_pairwise_ne_bool.2.1,
    fun _ _ _ ↦ Iff.rfl, ⟨rfl, rfl⟩, htrue, hfalse, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [ModelCategory.rightIndiscrete_cofibrations, ModelCategory.discrete_cofibrations]
  · rw [ModelCategory.rightIndiscrete_weakEquivalences]
    ext X Y g
    simp only [MorphismProperty.top_apply, true_iff]
    rw [@isBousfieldLocalEquivalence_iff_of_isLocalization Bool _ (ModelCategory.discrete Bool)
      Bool _ (𝟭 Bool) hIdLoc S X Y g]
    intro Z hZ
    cases Z with
    | false => exact False.elim (hfalse hZ)
    | true =>
      exact ⟨fun u₁ u₂ _ ↦ Subsingleton.elim u₁ u₂, fun _ ↦
        ⟨homOfLE (Bool.le_true Y), Subsingleton.elim _ _⟩⟩

end Witness

end PaperLib.AlgebraicTopology.ModelCategory
