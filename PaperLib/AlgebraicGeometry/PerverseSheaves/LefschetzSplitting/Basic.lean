/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.DecompositionTheorem

/-!
# Iterated Lefschetz Operators, `t`-Cohomology Bounds, and Formal-Splitting Closure

Foundational definitions and categorical API for Deligne's Hard Lefschetz Splitting Theorem:
1. Iterated endofunctor powers `TStructure.functorPow`, iterated Lefschetz operators
   `TStructure.iteratedLefschetz`, induced heart cohomology morphisms
   `TStructure.iteratedLefschetzHeartMap`, and the Hard Lefschetz predicate
   `TStructure.SatisfiesHardLefschetz`.
2. `t`-cohomology truncation, shift-concentration, and boundary-tightening lemmas
   (`isIso_heartCohomology_truncLEι`, `isIso_heartCohomology_truncGEπ`,
   `isZero_heartCohomology_of_heart_shift_ne`, `isIso_of_isIso_heartCohomology_of_heart_shift`,
   `isoShiftHeartCohomology`, `isLE_sub_one_of_isZero_heartCohomology`,
   `isGE_add_one_of_isZero_heartCohomology`).
3. Closure of `TStructure.IsFormallySplit` under binary and finite `Fin`-indexed biproducts
   (`IsFormallySplit.biprod`, `isFormallySplit_biproduct_fin`).

## Main declarations

* `CategoryTheory.Triangulated.TStructure.functorPow`,
  `CategoryTheory.Triangulated.TStructure.instAdditiveFunctorPow`,
  `CategoryTheory.Triangulated.TStructure.instCommShiftFunctorPow`,
  `CategoryTheory.Triangulated.TStructure.instIsEquivalenceFunctorPow`
* `CategoryTheory.Triangulated.TStructure.iteratedLefschetz`,
  `CategoryTheory.Triangulated.TStructure.iteratedLefschetzHeartMap`,
  `CategoryTheory.Triangulated.TStructure.SatisfiesHardLefschetz`
* `CategoryTheory.Triangulated.TStructure.isIso_heartCohomology_truncLEι`,
  `CategoryTheory.Triangulated.TStructure.isIso_heartCohomology_truncGEπ`,
  `CategoryTheory.Triangulated.TStructure.isZero_heartCohomology_of_heart_shift_ne`,
  `CategoryTheory.Triangulated.TStructure.isIso_of_isIso_heartCohomology_of_heart_shift`,
  `CategoryTheory.Triangulated.TStructure.isoShiftHeartCohomology`,
  `CategoryTheory.Triangulated.TStructure.isLE_sub_one_of_isZero_heartCohomology`,
  `CategoryTheory.Triangulated.TStructure.isGE_add_one_of_isZero_heartCohomology`
* `CategoryTheory.Triangulated.TStructure.IsFormallySplit.biprod`,
  `CategoryTheory.Triangulated.TStructure.isFormallySplit_biproduct_fin`
-/

public section
universe u v

namespace CategoryTheory.Triangulated.TStructure
open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive

/-! ### 1. Iterated Lefschetz Operators and the Hard Lefschetz Condition -/

section HardLefschetzDefs
variable {C : Type u} [Category.{v} C]

/-- The `i`-fold iterated endofunctor `E^[i]` (`0 ↦ 𝟭 C`, `i + 1 ↦ E ⋙ functorPow E i`). -/
@[expose] def functorPow (E : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C | i + 1 => E ⋙ functorPow E i

/-- Definitional unfolding of `functorPow E i` by recursion on `i`. -/
lemma functorPow_def (E : C ⥤ C) (i : ℕ) :
    functorPow E i = match i with | 0 => 𝟭 C | k + 1 => E ⋙ functorPow E k := by cases i <;> rfl

/-- The `0`-th iterate `functorPow E 0` is the identity functor `𝟭 C`. -/
@[simp, grind =] lemma functorPow_zero (E : C ⥤ C) : functorPow E 0 = 𝟭 C := rfl

/-- The `(i + 1)`-st iterate `functorPow E (i + 1)` is `E ⋙ functorPow E i`. -/
@[simp, grind =] lemma functorPow_succ (E : C ⥤ C) (i : ℕ) :
    functorPow E (i + 1) = E ⋙ functorPow E i := rfl

/-- Every iterate `functorPow (𝟭 C) i` of the identity endofunctor is `𝟭 C`. -/
@[simp, grind =] lemma functorPow_id : ∀ i : ℕ, functorPow (𝟭 C) i = 𝟭 C
  | 0 => rfl | i + 1 => by rw [functorPow_succ, functorPow_id i, Functor.id_comp]

/-- Any power `functorPow E i` of an additive endofunctor `E` is additive. -/
instance instAdditiveFunctorPow [Preadditive C] (E : C ⥤ C) [E.Additive] :
    ∀ i : ℕ, (functorPow E i).Additive
  | 0 => inferInstanceAs (𝟭 C).Additive
  | i + 1 => have := instAdditiveFunctorPow E i; inferInstanceAs (E ⋙ functorPow E i).Additive

/-- Any power `functorPow E i` of a shift-commuting endofunctor `E` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftFunctorPow [HasShift C ℤ] (E : C ⥤ C) [E.CommShift ℤ] :
    ∀ i : ℕ, (functorPow E i).CommShift ℤ
  | 0 => Functor.CommShift.id (C := C) (A := ℤ)
  | i + 1 => have := instCommShiftFunctorPow E i; Functor.CommShift.comp E (functorPow E i)

/-- Any power `functorPow E i` of an autoequivalence `E` is an equivalence. -/
noncomputable instance instIsEquivalenceFunctorPow (E : C ⥤ C) [E.IsEquivalence] :
    ∀ i : ℕ, (functorPow E i).IsEquivalence
  | 0 => inferInstanceAs (𝟭 C).IsEquivalence
  | i + 1 =>
    have := instIsEquivalenceFunctorPow E i; inferInstanceAs (E ⋙ functorPow E i).IsEquivalence

section IteratedLefschetz
variable [HasShift C ℤ] (E : C ⥤ C) [E.CommShift ℤ] {K : C} (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧)

/-- The `i`-fold iterate `L^i : K ⟶ ((functorPow E i).obj K)⟦2 * (i : ℤ)⟧` of `L`. -/
@[expose] noncomputable def iteratedLefschetz :
    ∀ i : ℕ, K ⟶ ((functorPow E i).obj K)⟦2 * (i : ℤ)⟧
  | 0 => (shiftFunctorZero' C (2 * ((0 : ℕ) : ℤ)) (by lia)).inv.app K
  | i + 1 => iteratedLefschetz i ≫ ((functorPow E i).map L)⟦2 * (i : ℤ)⟧' ≫
      (((functorPow E i).commShiftIso 2).hom.app (E.obj K))⟦2 * (i : ℤ)⟧' ≫
      (shiftFunctorAdd' C 2 (2 * (i : ℤ)) (2 * ((i + 1 : ℕ) : ℤ)) (by lia)).inv.app
        ((functorPow E (i + 1)).obj K)

/-- Base case `i = 0` of `iteratedLefschetz E L`, given by the canonical zero-shift isomorphism
`K ⟶ K⟦0⟧`. -/
lemma iteratedLefschetz_zero :
    iteratedLefschetz E L 0 = (shiftFunctorZero' C (2 * ((0 : ℕ) : ℤ)) (by lia)).inv.app K := rfl

/-- Recursive step expressing `iteratedLefschetz E L (i + 1)` from `iteratedLefschetz E L i`,
`((functorPow E i).map L)⟦2 * i⟧'`, shift commutation, and shift addition. -/
lemma iteratedLefschetz_succ (i : ℕ) : iteratedLefschetz E L (i + 1) =
    iteratedLefschetz E L i ≫ ((functorPow E i).map L)⟦2 * (i : ℤ)⟧' ≫
      (((functorPow E i).commShiftIso 2).hom.app (E.obj K))⟦2 * (i : ℤ)⟧' ≫
      (shiftFunctorAdd' C 2 (2 * (i : ℤ)) (2 * ((i + 1 : ℕ) : ℤ)) (by lia)).inv.app
        ((functorPow E (i + 1)).obj K) := rfl

/-- Definitional unfolding of `iteratedLefschetz E L i` by recursion on `i`. -/
lemma iteratedLefschetz_def (i : ℕ) : iteratedLefschetz E L i = match i with
    | 0 => (shiftFunctorZero' C (2 * ((0 : ℕ) : ℤ)) (by lia)).inv.app K
    | k + 1 => iteratedLefschetz E L k ≫ ((functorPow E k).map L)⟦2 * (k : ℤ)⟧' ≫
        (((functorPow E k).commShiftIso 2).hom.app (E.obj K))⟦2 * (k : ℤ)⟧' ≫
        (shiftFunctorAdd' C 2 (2 * (k : ℤ)) (2 * ((k + 1 : ℕ) : ℤ)) (by lia)).inv.app
          ((functorPow E (k + 1)).obj K) := by cases i <;> rfl
end IteratedLefschetz

section HardLefschetzProp
variable [HasShift C ℤ] [Preadditive C] [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] (t : TStructure C) (E : C ⥤ C) [E.CommShift ℤ]

/-- The induced morphism `H^{-i}_t(K) ⟶ H^i_t(E^[i] K)` in `t.heart.FullSubcategory`. -/
@[expose] noncomputable def iteratedLefschetzHeartMap {K : C} (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧)
    (i : ℕ) : (t.heartCohomology (-(i : ℤ))).obj K ⟶
      (t.heartCohomology (i : ℤ)).obj ((functorPow E i).obj K) :=
  (t.heartCohomology (-(i : ℤ))).map (iteratedLefschetz E L i) ≫
    t.heartCohomology₀.map ((shiftFunctorAdd' C (2 * (i : ℤ)) (-(i : ℤ)) (i : ℤ) (by lia)).inv.app
      ((functorPow E i).obj K))

/-- Definitional unfolding of `t.iteratedLefschetzHeartMap E L i` as `(t.heartCohomology (-i)).map`
of `iteratedLefschetz E L i` composed with the `t.heartCohomology₀` shift-addition isomorphism. -/
lemma iteratedLefschetzHeartMap_def {K : C} (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) (i : ℕ) :
    t.iteratedLefschetzHeartMap E L i = (t.heartCohomology (-(i : ℤ))).map (iteratedLefschetz E L i)
      ≫ t.heartCohomology₀.map ((shiftFunctorAdd' C (2 * (i : ℤ)) (-(i : ℤ)) (i : ℤ)
          (by lia)).inv.app ((functorPow E i).obj K)) := rfl

/-- Hard Lefschetz condition: `t.iteratedLefschetzHeartMap E L i` is an iso for all `i : ℕ`. -/
@[expose] def SatisfiesHardLefschetz (K : C) (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) : Prop :=
  ∀ i : ℕ, IsIso (t.iteratedLefschetzHeartMap E L i)

/-- Definitional unfolding of `t.SatisfiesHardLefschetz E K L` as the equality with
`∀ i : ℕ, IsIso (t.iteratedLefschetzHeartMap E L i)`. -/
lemma satisfiesHardLefschetz_def (K : C) (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) :
    t.SatisfiesHardLefschetz E K L = (∀ i : ℕ, IsIso (t.iteratedLefschetzHeartMap E L i)) := rfl

/-- Characterization of `t.SatisfiesHardLefschetz E K L`: `t.iteratedLefschetzHeartMap E L i` is an
isomorphism for every `i : ℕ`. -/
@[grind =] lemma satisfiesHardLefschetz_iff (K : C) (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) :
    t.SatisfiesHardLefschetz E K L ↔ ∀ i : ℕ, IsIso (t.iteratedLefschetzHeartMap E L i) := Iff.rfl
end HardLefschetzProp
end HardLefschetzDefs

/-! ### 2. `t`-Cohomology Bounds and Formal-Splitting Biproduct Closure -/

section CohomologyAndSplittingHelpers
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

private lemma mem_heart_shift_iff_aux (X : C) (d : ℤ) :
    t.heart (X⟦d⟧) ↔ t.IsGE X d ∧ t.IsLE X d := by
  rw [t.mem_heart_iff]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨t.isGE_of_shift X d d 0 (add_zero d), t.isLE_of_shift X d d 0 (add_zero d)⟩,
    fun ⟨_, _⟩ ↦ ⟨t.isLE_shift X d d 0 (add_zero d), t.isGE_shift X d d 0 (add_zero d)⟩⟩

variable [IsTriangulated C]

/-- Truncation `τ_{≤ n} K ⟶ K` induces an isomorphism on degree-`n` `t`-cohomology `H^n_t`. -/
lemma isIso_heartCohomology_truncLEι (n : ℤ) (K : C) :
    IsIso ((t.heartCohomology n).map ((t.truncLEι n).app K)) :=
  let T := (t.triangleLEGT n).obj K; have hT := t.triangleLEGT_distinguished n K
  have : t.IsGE T.obj₃ (n + 1) := t.isGE_truncGT_obj K n (n + 1) le_rfl
  have hz1 : IsZero ((t.heartCohomology (n - 1)).obj T.obj₃) :=
    have := t.isGE_shift T.obj₃ (n + 1) (n - 1) 2 (by lia)
    have := t.isGE_of_ge (T.obj₃⟦n - 1⟧) 1 2 (by lia); t.isZero_heartCohomology₀_obj_of_isGE _
  have hz2 : IsZero ((t.heartCohomology n).obj T.obj₃) :=
    have := t.isGE_shift T.obj₃ (n + 1) n 1 (by lia); t.isZero_heartCohomology₀_obj_of_isGE _
  have := (t.heartCohomology_exact₁ T hT (n - 1) n (by lia)).mono_g (hz1.eq_of_src _ _)
  have := (t.heartCohomology_exact₂ T hT n).epi_f (hz2.eq_of_tgt _ _)
  isIso_of_mono_of_epi ((t.heartCohomology n).map T.mor₁)

/-- Truncation `K ⟶ τ_{≥ m} K` induces an isomorphism on degree-`m` `t`-cohomology `H^m_t`. -/
lemma isIso_heartCohomology_truncGEπ (m : ℤ) (K : C) :
    IsIso ((t.heartCohomology m).map ((t.truncGEπ m).app K)) :=
  let T := (t.triangleLTGE m).obj K; have hT := t.triangleLTGE_distinguished m K
  have : t.IsLE T.obj₁ (m - 1) := t.isLE_truncLT_obj K m (m - 1) (by lia)
  have hz1 : IsZero ((t.heartCohomology m).obj T.obj₁) :=
    have := t.isLE_shift T.obj₁ (m - 1) m (-1) (by lia); t.isZero_heartCohomology₀_obj_of_isLE _
  have hz2 : IsZero ((t.heartCohomology (m + 1)).obj T.obj₁) :=
    have := t.isLE_shift T.obj₁ (m - 1) (m + 1) (-2) (by lia)
    have := t.isLE_of_le (T.obj₁⟦m + 1⟧) (-2) (-1) (by lia); t.isZero_heartCohomology₀_obj_of_isLE _
  have := (t.heartCohomology_exact₂ T hT m).mono_g (hz1.eq_of_src _ _)
  have := (t.heartCohomology_exact₃ T hT m (m + 1) rfl).epi_f (hz2.eq_of_tgt _ _)
  isIso_of_mono_of_epi ((t.heartCohomology m).map T.mor₂)

/-- An object `X` with `X⟦m⟧` in the heart has vanishing `t`-cohomology in every degree `n ≠ m`. -/
lemma isZero_heartCohomology_of_heart_shift_ne {X : C} {m n : ℤ} (hX : t.heart (X⟦m⟧))
    (hnm : n ≠ m) : IsZero ((t.heartCohomology n).obj X) := by
  obtain ⟨_, _⟩ := (mem_heart_shift_iff_aux t X m).1 hX
  rcases lt_or_gt_of_ne hnm with _ | _
  · have := t.isGE_shift X m n (m - n) (by lia); have := t.isGE_of_ge (X⟦n⟧) 1 (m - n) (by lia)
    exact t.isZero_heartCohomology₀_obj_of_isGE _
  · have := t.isLE_shift X m n (m - n) (by lia); have := t.isLE_of_le (X⟦n⟧) (m - n) (-1) (by lia)
    exact t.isZero_heartCohomology₀_obj_of_isLE _

/-- A morphism between objects with `X⟦m⟧, Y⟦m⟧` in the heart is an isomorphism if it induces an
isomorphism on `H^m_t`. -/
lemma isIso_of_isIso_heartCohomology_of_heart_shift {X Y : C} {m : ℤ} (hX : t.heart (X⟦m⟧))
    (hY : t.heart (Y⟦m⟧)) {u : X ⟶ Y} (hu : IsIso ((t.heartCohomology m).map u)) : IsIso u :=
  let uH : (⟨X⟦m⟧, hX⟩ : t.heart.FullSubcategory) ⟶ ⟨Y⟦m⟧, hY⟩ := ObjectProperty.homMk (u⟦m⟧')
  have : IsIso uH := (NatIso.isIso_map_iff t.ιCompHeartCohomology₀Iso uH).1 hu
  have : IsIso (u⟦m⟧') := inferInstanceAs (IsIso (t.heart.ι.map uH))
  @isIso_of_reflects_iso _ _ _ _ _ _ _ (shiftFunctor C m) this _

/-- Canonical identification `X ≅ (t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧` for an object
`X` whose `m`-shift lies in the heart. -/
@[expose] noncomputable def isoShiftHeartCohomology {X : C} {m : ℤ} (hX : t.heart (X⟦m⟧)) :
    X ≅ (t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧ :=
  (shiftEquiv C m).unitIso.app X ≪≫
    (shiftFunctor C (-m)).mapIso (t.heart.ι.mapIso (t.ιCompHeartCohomology₀Iso.app ⟨X⟦m⟧, hX⟩).symm)

/-- If `X ∈ C^{≤ m}` and `H^m_t(X) = 0`, then `X ∈ C^{≤ m - 1}`. -/
lemma isLE_sub_one_of_isZero_heartCohomology {X : C} (m : ℤ) [t.IsLE X m]
    (hz : IsZero ((t.heartCohomology m).obj X)) : t.IsLE X (m - 1) :=
  have := isIso_heartCohomology_truncGEπ t m X
  (t.isLE_iff_isZero_truncGE_obj (m - 1) m (by lia) X).2 <| ((shiftFunctor C (-m)).map_isZero
    (t.heart.ι.map_isZero (hz.of_iso (asIso ((t.heartCohomology m).map
      ((t.truncGEπ m).app X))).symm))).of_iso
    (isoShiftHeartCohomology t ((mem_heart_shift_iff_aux t _ m).2 ⟨inferInstance, inferInstance⟩))

/-- If `X ∈ C^{≥ n}` and `H^n_t(X) = 0`, then `X ∈ C^{≥ n + 1}`. -/
lemma isGE_add_one_of_isZero_heartCohomology {X : C} (n : ℤ) [t.IsGE X n]
    (hz : IsZero ((t.heartCohomology n).obj X)) : t.IsGE X (n + 1) :=
  have := isIso_heartCohomology_truncLEι t n X
  (t.isGE_iff_isZero_truncLE_obj n (n + 1) rfl X).2 <| ((shiftFunctor C (-n)).map_isZero
    (t.heart.ι.map_isZero (hz.of_iso (asIso ((t.heartCohomology n).map
      ((t.truncLEι n).app X)))))).of_iso
    (isoShiftHeartCohomology t ((mem_heart_shift_iff_aux t _ n).2 ⟨inferInstance, inferInstance⟩))

private noncomputable def biprodExtZeroIso [HasFiniteBiproducts C] {I J : Type*}
    [Finite I] [Finite J] {G : J → C} (σ : I → J) (hσ : Function.Injective σ)
    (hz : ∀ j : J, (∀ i : I, σ i ≠ j) → IsZero (G j)) : (⨁ fun i ↦ G (σ i)) ≅ ⨁ G where
  hom := biproduct.desc fun i ↦ biproduct.ι G (σ i)
  inv := biproduct.lift fun i ↦ biproduct.π G (σ i)
  hom_inv_id := biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun i' ↦ by
    simp only [assoc, biproduct.ι_desc_assoc, biproduct.lift_π, id_comp]
    by_cases h : i = i' <;>
      [(subst h; simp); rw [biproduct.ι_π_ne _ (fun e ↦ h (hσ e)), biproduct.ι_π_ne _ h]]
  inv_hom_id := biproduct.hom_ext' _ _ fun j ↦ by
    by_cases hex : ∃ i : I, σ i = j
    · rcases hex with ⟨i₀, rfl⟩
      rw [← assoc, (biproduct.hom_ext _ _ fun i ↦ by
        rw [assoc, biproduct.lift_π]
        by_cases h : i₀ = i <;>
          [(subst h; simp); rw [biproduct.ι_π_ne _ (fun e ↦ h (hσ e)), biproduct.ι_π_ne _ h]] :
        biproduct.ι G (σ i₀) ≫ biproduct.lift (fun i ↦ biproduct.π G (σ i)) =
          biproduct.ι (fun k ↦ G (σ k)) i₀), biproduct.ι_desc, comp_id]
    · push Not at hex; exact (hz j hex).eq_of_src _ _

private noncomputable def biproductBiprodIso [HasBinaryBiproducts C] [HasFiniteBiproducts C]
    {J : Type*} [Finite J] (F₁ F₂ : J → C) :
    (⨁ F₁) ⊞ (⨁ F₂) ≅ ⨁ fun j ↦ F₁ j ⊞ F₂ j where
  hom := biprod.desc (biproduct.desc fun j ↦ biprod.inl ≫ biproduct.ι (fun k ↦ F₁ k ⊞ F₂ k) j)
    (biproduct.desc fun j ↦ biprod.inr ≫ biproduct.ι (fun k ↦ F₁ k ⊞ F₂ k) j)
  inv := biproduct.desc fun j ↦
    biprod.desc (biproduct.ι F₁ j ≫ biprod.inl) (biproduct.ι F₂ j ≫ biprod.inr)
  hom_inv_id := by apply biprod.hom_ext' <;> apply biproduct.hom_ext' <;> intro j <;> simp
  inv_hom_id := by apply biproduct.hom_ext'; intro j; apply biprod.hom_ext' <;> simp

private noncomputable def addMapBiprodIso {D : Type*} [Category* D] [Preadditive D]
    [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive] (X Y : C) :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp]

/-- The binary biproduct of two formally split complexes is formally split. -/
theorem IsFormallySplit.biprod [HasFiniteBiproducts C] {X Y : C}
    (hX : t.IsFormallySplit X) (hY : t.IsFormallySplit Y) : t.IsFormallySplit (X ⊞ Y) := by
  classical
  obtain ⟨SX, ⟨eX⟩⟩ := hX; obtain ⟨SY, ⟨eY⟩⟩ := hY; let S : Finset ℤ := SX ∪ SY
  let F (Z : C) (i : ℤ) := (t.heart.ι.obj ((t.heartCohomology i).obj Z))⟦-i⟧
  have extS : ∀ {Z : C} {S₀ : Finset ℤ} (hsub : S₀ ⊆ S),
      (Z ≅ ⨁ fun i : S₀ ↦ F Z i.1) → Nonempty (Z ≅ ⨁ fun i : S ↦ F Z i.1) := by
    intro Z S₀ hsub eZ
    refine ⟨eZ ≪≫ biprodExtZeroIso (G := fun i : S ↦ F Z i.1) (fun i : S₀ ↦ (⟨i.1, hsub i.2⟩ : S))
      (fun a b h ↦ Subtype.ext (congrArg (fun x : S ↦ x.1) h)) fun j hj ↦
      (shiftFunctor C (-j.1)).map_isZero (t.heart.ι.map_isZero <|
        ((IsZero.iff_id_eq_zero _).2 ?_).of_iso ((t.heartCohomology j.1).mapIso eZ))⟩
    rw [← (t.heartCohomology j.1).map_id, ← biproduct.total, Functor.map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz := isZero_heartCohomology_of_heart_shift_ne t (n := j.1)
      (t.heart.prop_of_iso ((shiftFunctorCompIsoId C (-i.1) i.1 (by lia)).symm.app _)
        ((t.heartCohomology i.1).obj Z).2) (fun e ↦ hj i (Subtype.ext e.symm))
    rw [Functor.map_comp]; exact (congrArg (· ≫ _) (hz.eq_of_tgt _ 0)).trans zero_comp
  obtain ⟨eX'⟩ := extS Finset.subset_union_left eX
  obtain ⟨eY'⟩ := extS Finset.subset_union_right eY
  exact ⟨S, ⟨biprod.mapIso eX' eY' ≪≫ biproductBiprodIso _ _ ≪≫ biproduct.mapIso fun i ↦
    (addMapBiprodIso (shiftFunctor C (-i.1)) _ _).symm ≪≫ (shiftFunctor C (-i.1)).mapIso
      ((addMapBiprodIso t.heart.ι _ _).symm ≪≫ t.heart.ι.mapIso
        (addMapBiprodIso (t.heartCohomology i.1) X Y).symm)⟩⟩

/-- Any finite `Fin n`-indexed biproduct of formally split complexes is formally split. -/
theorem isFormallySplit_biproduct_fin [HasFiniteBiproducts C] :
    ∀ {n : ℕ} (B : Fin n → C), (∀ j, t.IsFormallySplit (B j)) → t.IsFormallySplit (⨁ B)
  | 0, _, _ => (t.isFormallySplit_zero).of_iso t ((isZero_zero C).iso <|
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ i.elim0))
  | n + 1, B, hB =>
    let e : (⨁ fun j : Fin n ↦ B j.castSucc) ⊞ B (Fin.last n) ≅ ⨁ B :=
      { hom := biprod.desc (biproduct.desc fun j ↦ biproduct.ι B j.castSucc)
          (biproduct.ι B (Fin.last n))
        inv := biproduct.desc fun j ↦ Fin.lastCases biprod.inr
          (fun i ↦ biproduct.ι (fun k : Fin n ↦ B k.castSucc) i ≫ biprod.inl) j
        hom_inv_id := biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun j ↦ by
          simp [Fin.lastCases_castSucc]) (by simp [Fin.lastCases_last])
        inv_hom_id := biproduct.hom_ext' _ _ fun j ↦
          Fin.lastCases (by simp) (fun i ↦ by simp [Fin.lastCases_castSucc]) j }
    (IsFormallySplit.biprod t (isFormallySplit_biproduct_fin _ fun j ↦ hB j.castSucc)
      (hB (Fin.last n))).of_iso t e

end CohomologyAndSplittingHelpers
end CategoryTheory.Triangulated.TStructure
