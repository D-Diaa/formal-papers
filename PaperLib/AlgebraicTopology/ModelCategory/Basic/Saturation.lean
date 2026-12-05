module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.Data.List.TFAE

import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.Tactic.TFAE

/-!
# Saturation, Determination, and Ken Brown's Lemma for Closed Model Categories

This module proves Quillen's saturation theorem (`isIso_map_iff_weakEquivalence`), two-out-of-six
closure for weak equivalences, trivial-cofibration/trivial-fibration factorization of weak
equivalences, extensionality and three-way determination of a closed model category structure by
any two of `(cofibrations, fibrations, weakEquivalences)`, and Ken Brown's lemma on cofibrant and
fibrant objects.

## Main declarations

- `HomotopicalAlgebra.isIso_map_iff_weakEquivalence`,
  `HomotopicalAlgebra.weakEquivalences_eq_inverted_of_isLocalization`,
  `HomotopicalAlgebra.weakEquivalence_of_two_out_of_six`,
  `HomotopicalAlgebra.weakEquivalence_iff_exists_trivialCofibration_trivialFibration`,
  `HomotopicalAlgebra.ModelCategory.ext`, `HomotopicalAlgebra.ModelCategory.eq_tfae`.
- `HomotopicalAlgebra.ken_brown_cofibrant_iff`, `HomotopicalAlgebra.mem_of_ken_brown_cofibrant`,
  `HomotopicalAlgebra.ken_brown_weakEquivalence_cofibrant_iff`,
  `HomotopicalAlgebra.weakEquivalence_map_of_isCofibrant`,
  `HomotopicalAlgebra.ken_brown_fibrant_iff`, `HomotopicalAlgebra.mem_of_ken_brown_fibrant`,
  `HomotopicalAlgebra.ken_brown_weakEquivalence_fibrant_iff`,
  `HomotopicalAlgebra.weakEquivalence_map_of_isFibrant`.
-/

@[expose] public section

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Category Limits MorphismProperty

namespace HomotopicalAlgebra

/-! ### Part 1: Quillen's Saturation Theorem, Two-Out-of-Six, Factorization, and Determination -/

section SaturationAndDetermination

variable {C : Type u} [Category.{v} C]

private lemma weakEquivalence_of_isIso_map_cofibrant_bifibrant [ModelCategory C]
    {H : Type u₁} [Category.{v₁} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Y]
    (f : X ⟶ Y) [IsIso (L.map f)] :
    WeakEquivalence f := by
  let fac := factorizationData (trivialCofibrations C) (fibrations C) f
  have : IsCofibrant fac.Z := isCofibrant_of_cofibration fac.i
  have : IsFibrant fac.Z := isFibrant_of_fibration fac.p
  have hi_iso : IsIso (L.map fac.i) :=
    Localization.inverts L (weakEquivalences C) fac.i (mem_weakEquivalences fac.i)
  have hp_iso : IsIso (L.map fac.p) := by
    have hcomp : L.map fac.i ≫ L.map fac.p = L.map f := by rw [← L.map_comp, fac.fac]
    have : IsIso (L.map fac.i ≫ L.map fac.p) := by rwa [hcomp]
    exact IsIso.of_isIso_comp_left (L.map fac.i) (L.map fac.p)
  obtain ⟨s₀, hs₀⟩ := map_surjective_of_isLocalization L Y fac.Z (inv (L.map fac.p))
  have hps₀_map : L.map (s₀ ≫ fac.p) = L.map (𝟙 Y) := by
    rw [L.map_comp, hs₀, IsIso.inv_hom_id, L.map_id]
  have hs₀p_map : L.map (fac.p ≫ s₀) = L.map (𝟙 fac.Z) := by
    rw [L.map_comp, hs₀, IsIso.hom_inv_id, L.map_id]
  have hps₀ : LeftHomotopyRel (s₀ ≫ fac.p) (𝟙 Y) :=
    (LeftHomotopyRel.iff_map_eq L Y Y).mpr hps₀_map
  have hs₀p : LeftHomotopyRel (fac.p ≫ s₀) (𝟙 fac.Z) :=
    (LeftHomotopyRel.iff_map_eq L fac.Z fac.Z).mpr hs₀p_map
  obtain ⟨P, _, ⟨H⟩⟩ := hps₀.exists_good_cylinder
  obtain ⟨s, H', hHp⟩ := H.covering_homotopy fac.p s₀ rfl
  have hsp_id : s ≫ fac.p = 𝟙 Y := by rw [← H'.h₁, assoc, hHp, H.h₁]
  have h_sp_idZ : LeftHomotopyRel (fac.p ≫ s) (𝟙 fac.Z) :=
    (H'.leftHomotopyRel.precomp fac.p).symm.trans hs₀p
  obtain ⟨Q, ⟨HQ⟩⟩ := h_sp_idZ
  have hweq_ps : WeakEquivalence (fac.p ≫ s) := HQ.weakEquivalence_iff.mpr inferInstance
  have hret : RetractArrow fac.p (fac.p ≫ s) :=
    { i := Arrow.homMk (𝟙 fac.Z) s (by simp)
      r := Arrow.homMk (𝟙 fac.Z) fac.p (by simp [assoc, hsp_id])
      retract := by ext <;> simp [hsp_id] }
  have hp_weq : WeakEquivalence fac.p := by
    rw [weakEquivalence_iff]
    exact MorphismProperty.of_retract hret (mem_weakEquivalences (fac.p ≫ s))
  rw [← fac.fac]; infer_instance

/-- **Quillen's saturation theorem**: in any model category `C`, for any localization functor
`L : C ⥤ H` with respect to `weakEquivalences C` and any morphism `f : X ⟶ Y` in `C`, `L.map f` is
an isomorphism in `H` if and only if `f` is a weak equivalence in `C`. -/
@[simp, grind =]
theorem isIso_map_iff_weakEquivalence [ModelCategory C] {H : Type u₁} [Category.{v₁} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ WeakEquivalence f := by
  refine ⟨fun hf_iso ↦ ?_,
    fun hf ↦ Localization.inverts L (weakEquivalences C) f (mem_weakEquivalences f)⟩
  let qX := factorizationData (cofibrations C) (trivialFibrations C) (initial.to X)
  let qY := factorizationData (cofibrations C) (trivialFibrations C) (initial.to Y)
  have : IsCofibrant qX.Z := by
    rw [isCofibrant_iff_of_isInitial qX.i initialIsInitial]; infer_instance
  have : IsCofibrant qY.Z := by
    rw [isCofibrant_iff_of_isInitial qY.i initialIsInitial]; infer_instance
  have sqQ : CommSq (initial.to qY.Z) (initial.to qX.Z) qY.p (qX.p ≫ f) := ⟨initial.hom_ext _ _⟩
  let fQ : qX.Z ⟶ qY.Z := sqQ.lift
  have hfQ_fac : fQ ≫ qY.p = qX.p ≫ f := sqQ.fac_right
  let rY := factorizationData (trivialCofibrations C) (fibrations C) (terminal.from qY.Z)
  have : IsCofibrant rY.Z := isCofibrant_of_cofibration rY.i
  have : IsFibrant rY.Z := by
    rw [isFibrant_iff_of_isTerminal rY.p terminalIsTerminal]; infer_instance
  have : IsIso (L.map qX.p) :=
    Localization.inverts L (weakEquivalences C) qX.p (mem_weakEquivalences qX.p)
  have : IsIso (L.map qY.p) :=
    Localization.inverts L (weakEquivalences C) qY.p (mem_weakEquivalences qY.p)
  have : IsIso (L.map rY.i) :=
    Localization.inverts L (weakEquivalences C) rY.i (mem_weakEquivalences rY.i)
  have hfQ_iso : IsIso (L.map fQ) := by
    have : IsIso (L.map fQ ≫ L.map qY.p) := by
      rw [← L.map_comp, hfQ_fac, L.map_comp]; infer_instance
    exact IsIso.of_isIso_comp_right (L.map fQ) (L.map qY.p)
  have hfQr_iso : IsIso (L.map (fQ ≫ rY.i)) := by rw [L.map_comp]; infer_instance
  have : WeakEquivalence (fQ ≫ rY.i) :=
    weakEquivalence_of_isIso_map_cofibrant_bifibrant L (fQ ≫ rY.i)
  have : WeakEquivalence fQ := weakEquivalence_of_postcomp fQ rY.i
  rw [← weakEquivalence_precomp_iff qX.p f, ← hfQ_fac]; infer_instance

/-- Equality form of saturation: `(isomorphisms H).inverseImage L = weakEquivalences C` for any
localization functor `L : C ⥤ H` for `weakEquivalences C`. -/
theorem weakEquivalences_eq_inverted_of_isLocalization [ModelCategory C]
    {H : Type u₁} [Category.{v₁} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] :
    (isomorphisms H).inverseImage L = weakEquivalences C := by
  ext X Y f
  change IsIso (L.map f) ↔ weakEquivalences C f
  rw [isIso_map_iff_weakEquivalence L f, weakEquivalence_iff]

/-- **Two-out-of-six property** for weak equivalences in a model category `C`: if `u ≫ v` and
`v ≫ w` are weak equivalences, then `u`, `v`, `w`, and `u ≫ v ≫ w` are all weak equivalences. -/
theorem weakEquivalence_of_two_out_of_six [ModelCategory C] {W X Y Z : C}
    (u : W ⟶ X) (v : X ⟶ Y) (w : Y ⟶ Z)
    [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] :
    WeakEquivalence u ∧ WeakEquivalence v ∧ WeakEquivalence w ∧
      WeakEquivalence (u ≫ v ≫ w) := by
  let L := (weakEquivalences C).Q
  have huv_iso : IsIso (L.map u ≫ L.map v) := by
    rw [← L.map_comp, isIso_map_iff_weakEquivalence L (u ≫ v)]; infer_instance
  have hvw_iso : IsIso (L.map v ≫ L.map w) := by
    rw [← L.map_comp, isIso_map_iff_weakEquivalence L (v ≫ w)]; infer_instance
  let lInv : L.obj Y ⟶ L.obj X := inv (L.map u ≫ L.map v) ≫ L.map u
  let rInv : L.obj Y ⟶ L.obj X := L.map w ≫ inv (L.map v ≫ L.map w)
  have hl : lInv ≫ L.map v = 𝟙 (L.obj Y) := by
    change (inv (L.map u ≫ L.map v) ≫ L.map u) ≫ L.map v = 𝟙 (L.obj Y)
    rw [assoc, IsIso.inv_hom_id]
  have hr : L.map v ≫ rInv = 𝟙 (L.obj X) := by
    change L.map v ≫ L.map w ≫ inv (L.map v ≫ L.map w) = 𝟙 (L.obj X)
    rw [← assoc, IsIso.hom_inv_id]
  have hlr : lInv = rInv := by
    rw [← comp_id lInv, ← hr, ← assoc, hl, id_comp]
  have hv_iso : IsIso (L.map v) := ⟨⟨lInv, hlr ▸ hr, hl⟩⟩
  have hv_weq : WeakEquivalence v := (isIso_map_iff_weakEquivalence L v).mp hv_iso
  have hu_weq : WeakEquivalence u := weakEquivalence_of_postcomp u v
  have hw_weq : WeakEquivalence w := weakEquivalence_of_precomp v w
  exact ⟨hu_weq, hv_weq, hw_weq, inferInstance⟩

/-- Left-factor projection of two-out-of-six for `WeakEquivalence`. -/
theorem weakEquivalence_left_of_two_out_of_six [ModelCategory C] {W X Y Z : C} (u : W ⟶ X)
    (v : X ⟶ Y) (w : Y ⟶ Z) [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] :
    WeakEquivalence u := (weakEquivalence_of_two_out_of_six u v w).1

/-- Middle-factor projection of two-out-of-six for `WeakEquivalence`. -/
theorem weakEquivalence_mid_of_two_out_of_six [ModelCategory C] {W X Y Z : C} (u : W ⟶ X)
    (v : X ⟶ Y) (w : Y ⟶ Z) [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] :
    WeakEquivalence v := (weakEquivalence_of_two_out_of_six u v w).2.1

/-- Right-factor projection of two-out-of-six for `WeakEquivalence`. -/
theorem weakEquivalence_right_of_two_out_of_six [ModelCategory C] {W X Y Z : C} (u : W ⟶ X)
    (v : X ⟶ Y) (w : Y ⟶ Z) [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] :
    WeakEquivalence w := (weakEquivalence_of_two_out_of_six u v w).2.2.1

/-- Triple-composite projection of two-out-of-six for `WeakEquivalence`. -/
theorem weakEquivalence_comp_of_two_out_of_six [ModelCategory C] {W X Y Z : C} (u : W ⟶ X)
    (v : X ⟶ Y) (w : Y ⟶ Z) [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] :
    WeakEquivalence (u ≫ v ≫ w) := (weakEquivalence_of_two_out_of_six u v w).2.2.2

/-- A morphism `f : X ⟶ Y` in a model category `C` is a weak equivalence if and only if it factors
as a trivial cofibration followed by a trivial fibration. -/
theorem weakEquivalence_iff_exists_trivialCofibration_trivialFibration [ModelCategory C]
    {X Y : C} (f : X ⟶ Y) :
    WeakEquivalence f ↔
      ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y),
        trivialCofibrations C i ∧ trivialFibrations C p ∧ i ≫ p = f := by
  refine ⟨fun hf ↦ ?_, fun ⟨Z, i, p, hi, hp, hfac⟩ ↦ ?_⟩
  · have : WeakEquivalence f := hf
    let d := factorizationData (trivialCofibrations C) (fibrations C) f
    have : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
    exact ⟨d.Z, d.i, d.p, d.hi, mem_trivialFibrations d.p, d.fac⟩
  · obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff i).mp hi
    obtain ⟨_, _⟩ := (mem_trivialFibrations_iff p).mp hp
    rw [← hfac]; infer_instance

/-- In any model category `C`, `weakEquivalences C` equals
`(trivialCofibrations C).comp (trivialFibrations C)`. -/
theorem weakEquivalences_eq_trivialCofibrations_comp_trivialFibrations [ModelCategory C] :
    weakEquivalences C = (trivialCofibrations C).comp (trivialFibrations C) := by
  ext X Y f
  rw [← weakEquivalence_iff, weakEquivalence_iff_exists_trivialCofibration_trivialFibration]
  exact ⟨fun ⟨Z, i, p, hi, hp, hfac⟩ ↦ ⟨⟨Z, i, p, hfac, hi, hp⟩⟩,
    fun ⟨d⟩ ↦ ⟨d.Z, d.i, d.p, d.hi, d.hp, d.fac⟩⟩

namespace ModelCategory

private lemma fibrations_llp_of_model (M : ModelCategory C) :
    (@fibrations C _ M.categoryWithFibrations).llp =
      @trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences :=
  fibrations_llp C

private lemma trivialCofibrations_rlp_of_model (M : ModelCategory C) :
    (@trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences).rlp =
      @fibrations C _ M.categoryWithFibrations := trivialCofibrations_rlp C

private lemma cofibrations_rlp_of_model (M : ModelCategory C) :
    (@cofibrations C _ M.categoryWithCofibrations).rlp =
      @trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences :=
  cofibrations_rlp C

private lemma trivialFibrations_llp_of_model (M : ModelCategory C) :
    (@trivialFibrations C _ M.categoryWithFibrations M.categoryWithWeakEquivalences).llp =
      @cofibrations C _ M.categoryWithCofibrations := trivialFibrations_llp C

/-- Extensionality of `ModelCategory C`: two model category structures on `C` are equal whenever
their cofibrations, fibrations, and weak equivalences coincide. -/
@[ext]
theorem ext {M₁ M₂ : ModelCategory C}
    (hcof : @cofibrations C _ M₁.categoryWithCofibrations =
      @cofibrations C _ M₂.categoryWithCofibrations)
    (hfib : @fibrations C _ M₁.categoryWithFibrations =
      @fibrations C _ M₂.categoryWithFibrations)
    (hweq : @weakEquivalences C _ M₁.categoryWithWeakEquivalences =
      @weakEquivalences C _ M₂.categoryWithWeakEquivalences) :
    M₁ = M₂ := by
  cases M₁ with | mk f₁ c₁ w₁ =>
  cases M₂ with | mk f₂ c₂ w₂ =>
  cases f₁; cases f₂; cases c₁; cases c₂; cases w₁; cases w₂
  change _ = _ at hcof hfib hweq
  subst hcof; subst hfib; subst hweq; rfl

/-- Two model category structures on `C` coincide if and only if they have the same cofibrations
and the same weak equivalences. -/
theorem eq_iff_cofibrations_and_weakEquivalences (M₁ M₂ : ModelCategory C) :
    M₁ = M₂ ↔
      @cofibrations C _ M₁.categoryWithCofibrations =
          @cofibrations C _ M₂.categoryWithCofibrations ∧
        @weakEquivalences C _ M₁.categoryWithWeakEquivalences =
          @weakEquivalences C _ M₂.categoryWithWeakEquivalences := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hcof, hweq⟩ ↦ ext hcof ?_ hweq⟩
  have htc : @trivialCofibrations C _ M₁.categoryWithCofibrations M₁.categoryWithWeakEquivalences =
      @trivialCofibrations C _ M₂.categoryWithCofibrations M₂.categoryWithWeakEquivalences :=
    congrArg₂ (· ⊓ ·) hcof hweq
  rw [← trivialCofibrations_rlp_of_model M₁, ← trivialCofibrations_rlp_of_model M₂, htc]

/-- Two model category structures on `C` coincide if and only if they have the same fibrations and
the same weak equivalences. -/
theorem eq_iff_fibrations_and_weakEquivalences (M₁ M₂ : ModelCategory C) :
    M₁ = M₂ ↔
      @fibrations C _ M₁.categoryWithFibrations =
          @fibrations C _ M₂.categoryWithFibrations ∧
        @weakEquivalences C _ M₁.categoryWithWeakEquivalences =
          @weakEquivalences C _ M₂.categoryWithWeakEquivalences := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hfib, hweq⟩ ↦ ext ?_ hfib hweq⟩
  have htf : @trivialFibrations C _ M₁.categoryWithFibrations M₁.categoryWithWeakEquivalences =
      @trivialFibrations C _ M₂.categoryWithFibrations M₂.categoryWithWeakEquivalences :=
    congrArg₂ (· ⊓ ·) hfib hweq
  rw [← trivialFibrations_llp_of_model M₁, ← trivialFibrations_llp_of_model M₂, htf]

/-- Two model category structures on `C` coincide if and only if they have the same cofibrations
and the same fibrations. -/
theorem eq_iff_cofibrations_and_fibrations (M₁ M₂ : ModelCategory C) :
    M₁ = M₂ ↔
      @cofibrations C _ M₁.categoryWithCofibrations =
          @cofibrations C _ M₂.categoryWithCofibrations ∧
        @fibrations C _ M₁.categoryWithFibrations =
          @fibrations C _ M₂.categoryWithFibrations := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨hcof, hfib⟩ ↦ ext hcof hfib ?_⟩
  have htc : @trivialCofibrations C _ M₁.categoryWithCofibrations M₁.categoryWithWeakEquivalences =
      @trivialCofibrations C _ M₂.categoryWithCofibrations M₂.categoryWithWeakEquivalences := by
    rw [← fibrations_llp_of_model M₁, ← fibrations_llp_of_model M₂, hfib]
  have htf : @trivialFibrations C _ M₁.categoryWithFibrations M₁.categoryWithWeakEquivalences =
      @trivialFibrations C _ M₂.categoryWithFibrations M₂.categoryWithWeakEquivalences := by
    rw [← cofibrations_rlp_of_model M₁, ← cofibrations_rlp_of_model M₂, hcof]
  rw [@weakEquivalences_eq_trivialCofibrations_comp_trivialFibrations C _ M₁,
    @weakEquivalences_eq_trivialCofibrations_comp_trivialFibrations C _ M₂, htc, htf]

/-- **Three-way determination of a model category structure**: for two model category structures
`M₁, M₂` on `C`, equality of `M₁` and `M₂`, equality of all three morphism classes, and equality of
any two of `(cofibrations, fibrations, weakEquivalences)` are all equivalent. -/
theorem eq_tfae (M₁ M₂ : ModelCategory C) :
    List.TFAE
      [ M₁ = M₂,
        @cofibrations C _ M₁.categoryWithCofibrations =
            @cofibrations C _ M₂.categoryWithCofibrations ∧
          @fibrations C _ M₁.categoryWithFibrations =
            @fibrations C _ M₂.categoryWithFibrations ∧
          @weakEquivalences C _ M₁.categoryWithWeakEquivalences =
            @weakEquivalences C _ M₂.categoryWithWeakEquivalences,
        @cofibrations C _ M₁.categoryWithCofibrations =
            @cofibrations C _ M₂.categoryWithCofibrations ∧
          @weakEquivalences C _ M₁.categoryWithWeakEquivalences =
            @weakEquivalences C _ M₂.categoryWithWeakEquivalences,
        @fibrations C _ M₁.categoryWithFibrations =
            @fibrations C _ M₂.categoryWithFibrations ∧
          @weakEquivalences C _ M₁.categoryWithWeakEquivalences =
            @weakEquivalences C _ M₂.categoryWithWeakEquivalences,
        @cofibrations C _ M₁.categoryWithCofibrations =
            @cofibrations C _ M₂.categoryWithCofibrations ∧
          @fibrations C _ M₁.categoryWithFibrations =
            @fibrations C _ M₂.categoryWithFibrations ] := by
  tfae_have 1 ↔ 2 := ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
    fun ⟨hcof, hfib, hweq⟩ ↦ ext hcof hfib hweq⟩
  tfae_have 1 ↔ 3 := eq_iff_cofibrations_and_weakEquivalences M₁ M₂
  tfae_have 1 ↔ 4 := eq_iff_fibrations_and_weakEquivalences M₁ M₂
  tfae_have 1 ↔ 5 := eq_iff_cofibrations_and_fibrations M₁ M₂
  tfae_finish

end ModelCategory

end SaturationAndDetermination

/-! ### Part 2: Ken Brown's Lemma -/

section KenBrown

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
variable {D : Type u₂} [Category.{v₂} D]

/-- **Ken Brown's lemma (cofibrant `MorphismProperty` form)**: for `F : C ⥤ D` out of a model
category `C` and `W : MorphismProperty D` containing identities and satisfying two-out-of-three,
`F` maps all weak equivalences between cofibrant objects into `W` if and only if `F` maps all
trivial cofibrations between cofibrant objects into `W`. -/
theorem ken_brown_cofibrant_iff (F : C ⥤ D) (W : MorphismProperty D)
    [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty] :
    (∀ ⦃X Y : C⦄ [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y),
      WeakEquivalence f → W (F.map f)) ↔
      (∀ ⦃X Y : C⦄ [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y),
        trivialCofibrations C f → W (F.map f)) := by
  refine ⟨fun h X Y _ _ f hf ↦ h f ((mem_trivialCofibrations_iff f).mp hf).2,
    fun h X Y _ _ f hf ↦ ?_⟩
  have : WeakEquivalence f := hf
  let bf : CofibrantBrownFactorization f := Classical.arbitrary _
  have : IsCofibrant bf.Z := isCofibrant_of_cofibration bf.i
  have hi : W (F.map bf.i) := h bf.i (mem_trivialCofibrations bf.i)
  have hs : W (F.map bf.s) := h bf.s (mem_trivialCofibrations bf.s)
  have hsp : W (F.map bf.s ≫ F.map bf.p) := by
    rw [← F.map_comp, bf.s_p, F.map_id]; exact W.id_mem (F.obj Y)
  have hp : W (F.map bf.p) := W.of_precomp (F.map bf.s) (F.map bf.p) hs hsp
  rw [← bf.fac, F.map_comp]; exact W.comp_mem (F.map bf.i) (F.map bf.p) hi hp

/-- Direct application of Ken Brown's lemma on cofibrant objects for a `MorphismProperty D`. -/
theorem mem_of_ken_brown_cofibrant {F : C ⥤ D} {W : MorphismProperty D}
    [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty]
    (hF : ∀ ⦃A B : C⦄ [IsCofibrant A] [IsCofibrant B] (i : A ⟶ B),
      trivialCofibrations C i → W (F.map i))
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    W (F.map f) :=
  (ken_brown_cofibrant_iff F W).mpr hF f inferInstance

/-- **Ken Brown's lemma (cofibrant `CategoryWithWeakEquivalences` form)**: `F : C ⥤ D` preserves
weak equivalences between cofibrant objects if and only if `F` sends every trivial cofibration
between cofibrant objects to a weak equivalence in `D`. -/
theorem ken_brown_weakEquivalence_cofibrant_iff [CategoryWithWeakEquivalences D]
    [(weakEquivalences D).ContainsIdentities] [(weakEquivalences D).HasTwoOutOfThreeProperty]
    (F : C ⥤ D) :
    (∀ ⦃X Y : C⦄ [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y),
      WeakEquivalence f → WeakEquivalence (F.map f)) ↔
      (∀ ⦃X Y : C⦄ [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y),
        Cofibration f → WeakEquivalence f → WeakEquivalence (F.map f)) := by
  simpa only [weakEquivalence_iff, mem_trivialCofibrations_iff, and_imp] using
    ken_brown_cofibrant_iff F (weakEquivalences D)

/-- Direct application of Ken Brown's lemma on cofibrant objects for
`CategoryWithWeakEquivalences D`. -/
theorem weakEquivalence_map_of_isCofibrant [CategoryWithWeakEquivalences D]
    [(weakEquivalences D).ContainsIdentities] [(weakEquivalences D).HasTwoOutOfThreeProperty]
    (F : C ⥤ D)
    (hF : ∀ ⦃A B : C⦄ [IsCofibrant A] [IsCofibrant B] (i : A ⟶ B),
      Cofibration i → WeakEquivalence i → WeakEquivalence (F.map i))
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (F.map f) :=
  (ken_brown_weakEquivalence_cofibrant_iff F).mpr hF f inferInstance

/-- **Ken Brown's lemma (fibrant `MorphismProperty` form)**: for `F : C ⥤ D` out of a model
category `C` and `W : MorphismProperty D` containing identities and satisfying two-out-of-three,
`F` maps all weak equivalences between fibrant objects into `W` if and only if `F` maps all trivial
fibrations between fibrant objects into `W`. -/
theorem ken_brown_fibrant_iff (F : C ⥤ D) (W : MorphismProperty D)
    [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty] :
    (∀ ⦃X Y : C⦄ [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y),
      WeakEquivalence f → W (F.map f)) ↔
      (∀ ⦃X Y : C⦄ [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y),
        trivialFibrations C f → W (F.map f)) := by
  refine ⟨fun h X Y _ _ f hf ↦ h f ((mem_trivialFibrations_iff f).mp hf).2,
    fun h X Y _ _ f hf ↦ ?_⟩
  have : WeakEquivalence f := hf
  let bf : FibrantBrownFactorization f := Classical.arbitrary _
  have : IsFibrant bf.Z := isFibrant_of_fibration bf.p
  have hp : W (F.map bf.p) := h bf.p (mem_trivialFibrations bf.p)
  have hr : W (F.map bf.r) := h bf.r (mem_trivialFibrations bf.r)
  have hir : W (F.map bf.i ≫ F.map bf.r) := by
    rw [← F.map_comp, bf.i_r, F.map_id]; exact W.id_mem (F.obj X)
  have hi : W (F.map bf.i) := W.of_postcomp (F.map bf.i) (F.map bf.r) hr hir
  rw [← bf.fac, F.map_comp]; exact W.comp_mem (F.map bf.i) (F.map bf.p) hi hp

/-- Direct application of Ken Brown's lemma on fibrant objects for a `MorphismProperty D`. -/
theorem mem_of_ken_brown_fibrant {F : C ⥤ D} {W : MorphismProperty D}
    [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty]
    (hF : ∀ ⦃A B : C⦄ [IsFibrant A] [IsFibrant B] (p : A ⟶ B),
      trivialFibrations C p → W (F.map p))
    {X Y : C} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    W (F.map f) :=
  (ken_brown_fibrant_iff F W).mpr hF f inferInstance

/-- **Ken Brown's lemma (fibrant `CategoryWithWeakEquivalences` form)**: `F : C ⥤ D` preserves weak
equivalences between fibrant objects if and only if `F` sends every trivial fibration between
fibrant objects to a weak equivalence in `D`. -/
theorem ken_brown_weakEquivalence_fibrant_iff [CategoryWithWeakEquivalences D]
    [(weakEquivalences D).ContainsIdentities] [(weakEquivalences D).HasTwoOutOfThreeProperty]
    (F : C ⥤ D) :
    (∀ ⦃X Y : C⦄ [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y),
      WeakEquivalence f → WeakEquivalence (F.map f)) ↔
      (∀ ⦃X Y : C⦄ [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y),
        Fibration f → WeakEquivalence f → WeakEquivalence (F.map f)) := by
  simpa only [weakEquivalence_iff, mem_trivialFibrations_iff, and_imp] using
    ken_brown_fibrant_iff F (weakEquivalences D)

/-- Direct application of Ken Brown's lemma on fibrant objects for
`CategoryWithWeakEquivalences D`. -/
theorem weakEquivalence_map_of_isFibrant [CategoryWithWeakEquivalences D]
    [(weakEquivalences D).ContainsIdentities] [(weakEquivalences D).HasTwoOutOfThreeProperty]
    (F : C ⥤ D)
    (hF : ∀ ⦃A B : C⦄ [IsFibrant A] [IsFibrant B] (p : A ⟶ B),
      Fibration p → WeakEquivalence p → WeakEquivalence (F.map p))
    {X Y : C} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (F.map f) :=
  (ken_brown_weakEquivalence_fibrant_iff F).mpr hF f inferInstance

end KenBrown

end HomotopicalAlgebra
