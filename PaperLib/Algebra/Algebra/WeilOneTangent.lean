/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.WeilOneTransverse
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.DisplaySystem

import Mathlib.Algebra.BigOperators.Fin

/-!
# Tangent Category Structure on `WeilOne`

This module equips the symmetric strict monoidal category `Algebra.WeilOne` of basic Weil rigs
over `ℕ` with its canonical tangent category structure (**TC.1**–**TC.3**), where the tangent
functor is `T(X) = W ⊗ X` (`tensorLeft W`), `T₂(X) = W₂ ⊗ X`, and `T_n(X) = W_n ⊗ X`.

We compute all iterates `iter T k ≅ tensorLeft (Wpow k)`, prove that every `tensorLeft Z` and
every iterate `iter T k` preserves the `n`-fold wide tangent pullbacks `W_n ⊗ X`, identify the
universal lift `TangentCategory.μ X` as `((mu ≫ symm) ▷ X) ≫ (α_ W W X).hom`, and verify all
tangent category axioms. Non-triviality and tangent-submersion separation witnesses are developed
in `PaperLib.Algebra.Algebra.WeilOneSubmersion`.

## Main declarations

* `Algebra.WeilOne.tangentFunctor`, `Algebra.WeilOne.pNat`, `Algebra.WeilOne.zeroNat`,
  `Algebra.WeilOne.twoFunctor`, `Algebra.WeilOne.piZeroNat`, `Algebra.WeilOne.piOneNat`,
  `Algebra.WeilOne.addNat`, `Algebra.WeilOne.ellNat`, `Algebra.WeilOne.cNat`: tangent category
  endofunctors and structural natural transformations on `WeilOne`.
* `Algebra.WeilOne.Wpow`, `Algebra.WeilOne.tangentFunctorIterIso`, `Algebra.WeilOne.coordProj`,
  `Algebra.WeilOne.TypesWidePullback`, `Algebra.WeilOne.isLimitOfTypesWidePullback`,
  `Algebra.WeilOne.tangentWideCone`, `Algebra.WeilOne.isLimitTangentWideCone`: iterated tangent
  functors, type-level wide pullbacks, and `n`-fold wide tangent pullbacks `W_n ⊗ X`.
* `Algebra.WeilOne.instTangentCategory`, `Algebra.WeilOne.μ_eq`, `Algebra.WeilOne.μ_eq_comp_c`:
  the `TangentCategory WeilOne` instance and explicit formula for `TangentCategory.μ`.

## References

* J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), JR1–JR11.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
* P. Leung, *Classifying tangent structures using Weil algebras*, Theory Appl. Categ. 32 (2017),
  286–337.
-/

public section

namespace Algebra

namespace WeilOne

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory Limits
open PaperLib.CategoryTheory.Functor (iter iterOneIso)

section MonoidalHelpers

private lemma leftUnitor_inv_eq (X : WeilOne) : (λ_ X).inv = 𝟙 X :=
  congrArg Iso.inv (leftUnitor_def X)

private lemma inr_W₀ (X : WeilOne) : inr W₀ X = 𝟙 X := by
  apply hom_ext_var; intro i j; simp only [toRingHom_inr_var, toRingHom_id, RingHom.id_apply]
  exact var_congr (Fin.ext (by simp [W₀_def])) rfl

private lemma whiskerLeft_W₀ {X Y : WeilOne} (f : X ⟶ Y) : W₀ ◁ f = f := by
  apply tensor_hom_ext
  · exact isInitialUnit.hom_ext _ _
  · rw [inr_whiskerLeft, inr_W₀, inr_W₀, Category.comp_id, Category.id_comp]

private lemma toRingHom_eqToHom_var {X Y : WeilOne} (h : X = Y)
    (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    toRingHom (eqToHom h) (var X i j) =
      var Y ⟨i.1, by rw [← h]; exact i.isLt⟩ (Fin.cast (by subst h; rfl) j) := by
  subst h; simp

@[reassoc] private lemma inl_inl_associator (X Y Z : WeilOne) :
    inl X Y ≫ inl (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inl X (Y ⊗ Z) := by
  apply hom_ext_var; intro i j
  have hα : (α_ X Y Z).hom = eqToHom (WeilOne.ext (List.append_assoc _ _ _)) := by
    change (associator X Y Z).hom = _; rw [associator_def]; rfl
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, hα]
  change toRingHom (eqToHom _) (var ((X ⊗ Y) ⊗ Z) _ _) = _
  rw [toRingHom_eqToHom_var]; exact var_congr (Fin.ext rfl) rfl

@[reassoc] private lemma inr_inl_associator (X Y Z : WeilOne) :
    inr X Y ≫ inl (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inl Y Z ≫ inr X (Y ⊗ Z) := by
  apply hom_ext_var; intro i j
  have hα : (α_ X Y Z).hom = eqToHom (WeilOne.ext (List.append_assoc _ _ _)) := by
    change (associator X Y Z).hom = _; rw [associator_def]; rfl
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inr_var, toRingHom_inl_var, hα]
  change toRingHom (eqToHom _) (var ((X ⊗ Y) ⊗ Z) _ _) = _
  rw [toRingHom_eqToHom_var]; exact var_congr (Fin.ext (by simp)) rfl

@[reassoc] private lemma inr_associator (X Y Z : WeilOne) :
    inr (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inr Y Z ≫ inr X (Y ⊗ Z) := by
  apply hom_ext_var; intro i j
  have hα : (α_ X Y Z).hom = eqToHom (WeilOne.ext (List.append_assoc _ _ _)) := by
    change (associator X Y Z).hom = _; rw [associator_def]; rfl
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inr_var, hα]
  change toRingHom (eqToHom _) (var ((X ⊗ Y) ⊗ Z) _ _) = _
  rw [toRingHom_eqToHom_var]
  exact var_congr (Fin.ext (by simp only [tensorObj_dims, List.length_append]; omega)) rfl

@[reassoc] private lemma inl_inv_associator (X Y Z : WeilOne) :
    inl X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inl X Y ≫ inl (X ⊗ Y) Z := by
  rw [← inl_inl_associator X Y Z, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

@[reassoc] private lemma inl_inr_inv_associator (X Y Z : WeilOne) :
    inl Y Z ≫ inr X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inr X Y ≫ inl (X ⊗ Y) Z := by
  rw [← Category.assoc, ← inr_inl_associator X Y Z, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

@[reassoc] private lemma inr_inr_inv_associator (X Y Z : WeilOne) :
    inr Y Z ≫ inr X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inr (X ⊗ Y) Z := by
  rw [← Category.assoc, ← inr_associator X Y Z, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma var_ww_zero : var (W ⊗ W) 0 0 = toRingHom (inl W W) (var W 0 0) := by
  rw [toRingHom_inl_var]; exact var_congr (Fin.ext rfl) rfl

private lemma var_ww_one : var (W ⊗ W) 1 0 = toRingHom (inr W W) (var W 0 0) := by
  rw [toRingHom_inr_var]; exact var_congr (Fin.ext (by decide)) rfl

private lemma var_w_wn2_zero : var (W ⊗ Wₙ 2) 0 0 = toRingHom (inl W (Wₙ 2)) (var W 0 0) := by
  rw [toRingHom_inl_var]; exact var_congr (Fin.ext rfl) rfl

private lemma var_w_wn2_one_zero :
    var (W ⊗ Wₙ 2) 1 0 = toRingHom (inr W (Wₙ 2)) (varWn (0 : Fin 2)) := by
  rw [varWn_def, Monomial.wnVar_succ, ← var_def, toRingHom_inr_var]
  exact var_congr (Fin.ext (by decide)) rfl

private lemma var_w_wn2_one_one :
    var (W ⊗ Wₙ 2) 1 1 = toRingHom (inr W (Wₙ 2)) (varWn (1 : Fin 2)) := by
  rw [varWn_def, Monomial.wnVar_succ, ← var_def, toRingHom_inr_var]
  exact var_congr (Fin.ext (by decide)) rfl

private lemma toRingHom_whiskerLeft_w_wn2_zero (g : Wₙ 2 ⟶ W) :
    toRingHom (W ◁ g) (var (W ⊗ Wₙ 2) 0 0) = var (W ⊗ W) 0 0 := by
  rw [var_w_wn2_zero, ← RingHom.comp_apply, ← toRingHom_comp, inl_whiskerLeft, toRingHom_inl_var]
  exact var_congr (Fin.ext rfl) rfl

private lemma toRingHom_whiskerLeft_w_wn2_inr (g : Wₙ 2 ⟶ W) (j : Fin 2) :
    toRingHom (W ◁ g) (toRingHom (inr W (Wₙ 2)) (varWn j)) =
      toRingHom (inr W W) (toRingHom g (varWn j)) := by
  rw [← RingHom.comp_apply, ← toRingHom_comp, inr_whiskerLeft, toRingHom_comp, RingHom.comp_apply]

private lemma hom_ext_W {Y : WeilOne} {f g : W ⟶ Y}
    (h : toRingHom f (var W 0 0) = toRingHom g (var W 0 0)) : f = g :=
  hom_ext_var fun i j ↦ by
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    exact h

private lemma hom_ext_two_comp {Y : WeilOne} {f g : Wₙ 2 ⟶ Y}
    (h0 : inlW₂ ≫ f = inlW₂ ≫ g) (h1 : inrW₂ ≫ f = inrW₂ ≫ g) : f = g := by
  apply hom_ext_wn; intro j; fin_cases j
  · have h := congrArg (fun φ ↦ toRingHom φ (var W 0 0)) h0
    rw [toRingHom_comp, toRingHom_comp, RingHom.comp_apply, RingHom.comp_apply,
      toRingHom_inlW₂_var] at h
    exact h
  · have h := congrArg (fun φ ↦ toRingHom φ (var W 0 0)) h1
    rw [toRingHom_comp, toRingHom_comp, RingHom.comp_apply, RingHom.comp_apply,
      toRingHom_inrW₂_var] at h
    exact h

end MonoidalHelpers

section TangentData

/-- The tangent endofunctor `T(X) = W ⊗ X` on `WeilOne`. -/
@[expose, implicit_reducible] noncomputable def tangentFunctor : WeilOne ⥤ WeilOne where
  obj X := W ⊗ X
  map f := W ◁ f

/-- Definitional unfolding of `tangentFunctor`. -/
theorem tangentFunctor_def : tangentFunctor = tensorLeft W := by rfl

/-- Object action of `tangentFunctor`. -/
@[simp] theorem tangentFunctor_obj (X : WeilOne) : tangentFunctor.obj X = W ⊗ X := by rfl

/-- Morphism action of `tangentFunctor`. -/
@[simp] theorem tangentFunctor_map {X Y : WeilOne} (f : X ⟶ Y) :
    tangentFunctor.map f = W ◁ f := by rfl

/-- The bundle projection natural transformation `p : T ⟶ 𝟭 WeilOne` with components
`(proj ▷ X) ≫ (λ_ X).hom`. -/
noncomputable def pNat : tangentFunctor ⟶ 𝟭 WeilOne where
  app X := (proj ▷ X) ≫ (λ_ X).hom
  naturality _ _ f := by
    rw [tangentFunctor_map, Functor.id_map]
    have hnat : (W₀ ◁ f) ≫ (λ_ _).hom = (λ_ _).hom ≫ f := leftUnitor_naturality f
    rw [← Category.assoc, whisker_exchange, Category.assoc, hnat, ← Category.assoc]

/-- Component formula for `pNat`. -/
@[simp] theorem pNat_app (X : WeilOne) : pNat.app X = (proj ▷ X) ≫ (λ_ X).hom := by rfl

/-- Definitional unfolding of `pNat`. -/
theorem pNat_def :
    pNat = {
      app := fun X ↦ (proj ▷ X) ≫ (λ_ X).hom
      naturality := fun _ _ f ↦ by simpa using pNat.naturality f } := by rfl

/-- At `X = W₀`, `pNat.app W₀` coincides with `proj`. -/
theorem pNat_app_W₀_eq_proj : pNat.app W₀ = proj := isTerminalUnit.hom_ext _ _

/-- The zero section natural transformation `zero : 𝟭 WeilOne ⟶ T` with components
`(λ_ X).inv ≫ (zero ▷ X)`. -/
noncomputable def zeroNat : 𝟭 WeilOne ⟶ tangentFunctor where
  app X := (λ_ X).inv ≫ (zero ▷ X)
  naturality _ _ f := by
    rw [tangentFunctor_map, Functor.id_map, leftUnitor_inv_eq, leftUnitor_inv_eq]
    change f ≫ (𝟙 _ ≫ (zero ▷ _)) = (𝟙 _ ≫ (zero ▷ _)) ≫ (W ◁ f)
    rw [Category.id_comp, Category.id_comp, ← whisker_exchange, whiskerLeft_W₀]

/-- Component formula for `zeroNat`. -/
@[simp] theorem zeroNat_app (X : WeilOne) : zeroNat.app X = (λ_ X).inv ≫ (zero ▷ X) := by rfl

/-- Definitional unfolding of `zeroNat`. -/
theorem zeroNat_def :
    zeroNat = {
      app := fun X ↦ (λ_ X).inv ≫ (zero ▷ X)
      naturality := fun _ _ f ↦ by simpa using zeroNat.naturality f } := by rfl

private lemma zeroNat_app_eq (Y : WeilOne) : zeroNat.app Y = inr W Y := by
  rw [zeroNat_app, leftUnitor_inv_eq, Category.id_comp]
  change 𝟙 Y ≫ (zero ▷ Y) = inr W Y
  rw [← inr_unit_left Y, inr_whiskerRight]

/-- The pullback endofunctor `T₂(X) = W₂ ⊗ X` on `WeilOne`. -/
@[expose, implicit_reducible] noncomputable def twoFunctor : WeilOne ⥤ WeilOne where
  obj X := Wₙ 2 ⊗ X
  map f := Wₙ 2 ◁ f

/-- Definitional unfolding of `twoFunctor`. -/
theorem twoFunctor_def : twoFunctor = tensorLeft (Wₙ 2) := by rfl

/-- Object action of `twoFunctor`. -/
@[simp] theorem twoFunctor_obj (X : WeilOne) : twoFunctor.obj X = Wₙ 2 ⊗ X := by rfl

/-- Morphism action of `twoFunctor`. -/
@[simp] theorem twoFunctor_map {X Y : WeilOne} (f : X ⟶ Y) :
    twoFunctor.map f = Wₙ 2 ◁ f := by rfl

/-- The first pullback projection `π₀ : T₂ ⟶ T` with components `pi₀ ▷ X`. -/
noncomputable def piZeroNat : twoFunctor ⟶ tangentFunctor where
  app X := pi₀ ▷ X
  naturality _ _ f := by
    rw [twoFunctor_map, tangentFunctor_map]; exact whisker_exchange _ _

/-- Component formula for `piZeroNat`. -/
@[simp] theorem piZeroNat_app (X : WeilOne) : piZeroNat.app X = pi₀ ▷ X := by rfl

/-- Definitional unfolding of `piZeroNat`. -/
theorem piZeroNat_def :
    piZeroNat = {
      app := fun X ↦ pi₀ ▷ X
      naturality := fun _ _ f ↦ by simpa using piZeroNat.naturality f } := by rfl

/-- The second pullback projection `π₁ : T₂ ⟶ T` with components `pi₁ ▷ X`. -/
noncomputable def piOneNat : twoFunctor ⟶ tangentFunctor where
  app X := pi₁ ▷ X
  naturality _ _ f := by
    rw [twoFunctor_map, tangentFunctor_map]; exact whisker_exchange _ _

/-- Component formula for `piOneNat`. -/
@[simp] theorem piOneNat_app (X : WeilOne) : piOneNat.app X = pi₁ ▷ X := by rfl

/-- Definitional unfolding of `piOneNat`. -/
theorem piOneNat_def :
    piOneNat = {
      app := fun X ↦ pi₁ ▷ X
      naturality := fun _ _ f ↦ by simpa using piOneNat.naturality f } := by rfl

/-- The fiberwise addition natural transformation `add : T₂ ⟶ T` with components `add ▷ X`. -/
noncomputable def addNat : twoFunctor ⟶ tangentFunctor where
  app X := add ▷ X
  naturality _ _ f := by
    rw [twoFunctor_map, tangentFunctor_map]; exact whisker_exchange _ _

/-- Component formula for `addNat`. -/
@[simp] theorem addNat_app (X : WeilOne) : addNat.app X = add ▷ X := by rfl

/-- Definitional unfolding of `addNat`. -/
theorem addNat_def :
    addNat = {
      app := fun X ↦ add ▷ X
      naturality := fun _ _ f ↦ by simpa using addNat.naturality f } := by rfl

/-- The vertical lift natural transformation `ℓ : T ⟶ T ⋙ T` with components
`(lift ▷ X) ≫ (α_ W W X).hom`. -/
noncomputable def ellNat : tangentFunctor ⟶ tangentFunctor ⋙ tangentFunctor where
  app X := (lift ▷ X) ≫ (α_ W W X).hom
  naturality _ _ f := by
    rw [tangentFunctor_map, Functor.comp_map, tangentFunctor_map, tangentFunctor_map,
      ← Category.assoc, whisker_exchange, Category.assoc, associator_naturality_right,
      ← Category.assoc]

/-- Component formula for `ellNat`. -/
@[simp] theorem ellNat_app (X : WeilOne) :
    ellNat.app X = (lift ▷ X) ≫ (α_ W W X).hom := by rfl

/-- Definitional unfolding of `ellNat`. -/
theorem ellNat_def :
    ellNat = {
      app := fun X ↦ (lift ▷ X) ≫ (α_ W W X).hom
      naturality := fun _ _ f ↦ by simpa using ellNat.naturality f } := by rfl

/-- The canonical flip natural transformation `c : T ⋙ T ⟶ T ⋙ T` with components
`(α_ W W X).inv ≫ (symm ▷ X) ≫ (α_ W W X).hom`. -/
noncomputable def cNat : tangentFunctor ⋙ tangentFunctor ⟶ tangentFunctor ⋙ tangentFunctor where
  app X := (α_ W W X).inv ≫ (symm ▷ X) ≫ (α_ W W X).hom
  naturality _ _ f := by
    rw [Functor.comp_map, tangentFunctor_map, tangentFunctor_map, ← Category.assoc,
      ← Category.assoc, associator_inv_naturality_right]
    simp only [Category.assoc]
    rw [← Category.assoc _ (symm ▷ _), whisker_exchange, Category.assoc,
      associator_naturality_right, ← Category.assoc, ← Category.assoc]

/-- Component formula for `cNat`. -/
@[simp] theorem cNat_app (X : WeilOne) :
    cNat.app X = (α_ W W X).inv ≫ (symm ▷ X) ≫ (α_ W W X).hom := by rfl

/-- Definitional unfolding of `cNat`. -/
theorem cNat_def :
    cNat = {
      app := fun X ↦ (α_ W W X).inv ≫ (symm ▷ X) ≫ (α_ W W X).hom
      naturality := fun _ _ f ↦ by simpa using cNat.naturality f } := by rfl

end TangentData

section IteratesAndWidePullbacks

/-- Iterated tensor powers of `W`: `Wpow 0 = W₀` and `Wpow (k + 1) = W ⊗ Wpow k`. -/
@[expose] noncomputable def Wpow : ℕ → WeilOne
  | 0 => W₀
  | k + 1 => W ⊗ Wpow k

/-- Definitional unfolding of `Wpow`. -/
theorem Wpow_def :
    Wpow = fun k ↦ match k with | 0 => W₀ | k + 1 => W ⊗ Wpow k := by
  funext k; cases k <;> rfl

/-- `Wpow 0` equals the monoidal unit `W₀`. -/
@[simp] theorem Wpow_zero : Wpow 0 = W₀ := by rfl

/-- Recursion equation for `Wpow (k + 1)`. -/
@[simp] theorem Wpow_succ (k : ℕ) : Wpow (k + 1) = W ⊗ Wpow k := by rfl

/-- Natural isomorphism `iter tangentFunctor k ≅ tensorLeft (Wpow k)` for all `k : ℕ`. -/
noncomputable def tangentFunctorIterIso : ∀ k : ℕ, iter tangentFunctor k ≅ tensorLeft (Wpow k)
  | 0 =>
    NatIso.ofComponents (fun X ↦ (λ_ X).symm) fun {X Y} f ↦ by
      dsimp [Wpow, iter]
      rw [leftUnitor_inv_eq, leftUnitor_inv_eq, whiskerLeft_W₀, Category.comp_id,
        Category.id_comp]
  | k + 1 =>
    Functor.isoWhiskerRight (tangentFunctorIterIso k) tangentFunctor ≪≫
      NatIso.ofComponents (fun X ↦ (α_ W (Wpow k) X).symm) fun {X Y} f ↦ by
        dsimp [Wpow]
        rw [tangentFunctor_map]
        exact associator_inv_naturality_right W (Wpow k) f

/-- Forward component of `tangentFunctorIterIso` at `k = 0`. -/
@[simp] theorem tangentFunctorIterIso_zero_hom_app (X : WeilOne) :
    (tangentFunctorIterIso 0).hom.app X = (λ_ X).inv := by rfl

/-- Inverse component of `tangentFunctorIterIso` at `k = 0`. -/
@[simp] theorem tangentFunctorIterIso_zero_inv_app (X : WeilOne) :
    (tangentFunctorIterIso 0).inv.app X = (λ_ X).hom := by rfl

/-- Forward component of `tangentFunctorIterIso` at `k + 1`. -/
@[simp] theorem tangentFunctorIterIso_succ_hom_app (k : ℕ) (X : WeilOne) :
    (tangentFunctorIterIso (k + 1)).hom.app X =
      (W ◁ (tangentFunctorIterIso k).hom.app X) ≫ (α_ W (Wpow k) X).inv := by rfl

/-- Inverse component of `tangentFunctorIterIso` at `k + 1`. -/
@[simp] theorem tangentFunctorIterIso_succ_inv_app (k : ℕ) (X : WeilOne) :
    (tangentFunctorIterIso (k + 1)).inv.app X =
      (α_ W (Wpow k) X).hom ≫ (W ◁ (tangentFunctorIterIso k).inv.app X) := by rfl

/-- The `i`-th coordinate projection `Wₙ n ⟶ W`, sending `varWn i` to `var W 0 0` and all
other generators to `0`. -/
noncomputable def coordProj {n : ℕ} (i : Fin n) : Wₙ n ⟶ W :=
  ofRingHom <| liftWnHom (fun j : Fin n ↦ if j = i then var W 0 0 else 0)
    (fun _ _ ↦ by split_ifs <;> simp)

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def {n : ℕ} (i : Fin n) :
    coordProj i = ofRingHom (liftWnHom (fun j : Fin n ↦ if j = i then var W 0 0 else 0)
      (fun _ _ ↦ by split_ifs <;> simp)) := by rfl

/-- Action of `coordProj i` on generators `varWn j`. -/
@[simp] theorem toRingHom_coordProj_varWn {n : ℕ} (i j : Fin n) :
    toRingHom (coordProj i) (varWn j) = if j = i then var W 0 0 else 0 := by
  rw [coordProj_def, toRingHom_ofRingHom, liftWnHom_varWn]

/-- Postcomposing `coordProj i` with `proj` yields `terminalFrom (Wₙ n)`. -/
@[reassoc (attr := simp)] theorem coordProj_proj {n : ℕ} (i : Fin n) :
    coordProj i ≫ proj = terminalFrom (Wₙ n) :=
  isTerminalUnit.hom_ext _ _

/-- At `n = 2` and `i = 0`, `coordProj` coincides with `pi₀`. -/
@[simp] theorem coordProj_two_zero : coordProj (0 : Fin 2) = pi₀ := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp

/-- At `n = 2` and `i = 1`, `coordProj` coincides with `pi₁`. -/
@[simp] theorem coordProj_two_one : coordProj (1 : Fin 2) = pi₁ := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp

/-- Type-level `n`-fold wide pullback condition on a wide cone `(base, π)` over `f` in
`WeilOne`. -/
def TypesWidePullback {n : ℕ} {P B Y : WeilOne} (base : P ⟶ B)
    (π : Fin n → (P ⟶ Y)) (f : Y ⟶ B) : Prop :=
  ∀ (b : Carrier B) (y : Fin n → Carrier Y), (∀ i, toRingHom f (y i) = b) →
    ∃! p : Carrier P, toRingHom base p = b ∧ ∀ i, toRingHom (π i) p = y i

/-- Characterization of `TypesWidePullback`. -/
theorem typesWidePullback_def {n : ℕ} {P B Y : WeilOne} (base : P ⟶ B)
    (π : Fin n → (P ⟶ Y)) (f : Y ⟶ B) :
    TypesWidePullback base π f ↔
      ∀ (b : Carrier B) (y : Fin n → Carrier Y), (∀ i, toRingHom f (y i) = b) →
        ∃! p : Carrier P, toRingHom base p = b ∧ ∀ i, toRingHom (π i) p = y i := by rfl

private lemma eq_of_sliceLeft_eq {Z Y : WeilOne} {a b : Carrier (Z ⊗ Y)}
    (h : ∀ m₁, sliceLeft a m₁ = sliceLeft b m₁) : a = b := by
  rw [← assembleLeft_sliceLeft a, ← assembleLeft_sliceLeft b, funext h]

/-- `TypesWidePullback` is stable under left whiskering `Z ◁ -`. -/
theorem typesWidePullback_whiskerLeft (Z : WeilOne) {n : ℕ} {P B Y : WeilOne} {base : P ⟶ B}
    {π : Fin n → (P ⟶ Y)} {f : Y ⟶ B} (htw : TypesWidePullback base π f) :
    TypesWidePullback (Z ◁ base) (fun i ↦ Z ◁ π i) (Z ◁ f) := by
  rw [typesWidePullback_def] at htw ⊢; intro b y hby
  have hslice (m₁ : Monomial Z) (i : Fin n) :
      toRingHom f (sliceLeft (y i) m₁) = sliceLeft b m₁ := by
    have hc := congrArg (fun a ↦ sliceLeft a m₁) (hby i)
    simpa [sliceLeft_whiskerLeft] using hc
  refine ⟨assembleLeft fun m₁ ↦ (htw (sliceLeft b m₁) (fun i ↦ sliceLeft (y i) m₁)
      (hslice m₁)).choose, ⟨?_, fun i ↦ ?_⟩, fun p' ⟨hb', hπ'⟩ ↦ ?_⟩
  · refine eq_of_sliceLeft_eq fun m₁ ↦ ?_
    rw [sliceLeft_whiskerLeft, sliceLeft_assembleLeft]
    exact (htw (sliceLeft b m₁) (fun i ↦ sliceLeft (y i) m₁) (hslice m₁)).choose_spec.1.1
  · refine eq_of_sliceLeft_eq fun m₁ ↦ ?_
    rw [sliceLeft_whiskerLeft, sliceLeft_assembleLeft]
    exact (htw (sliceLeft b m₁) (fun i ↦ sliceLeft (y i) m₁) (hslice m₁)).choose_spec.1.2 i
  · refine eq_of_sliceLeft_eq fun m₁ ↦ ?_
    rw [sliceLeft_assembleLeft]
    have hbSlice : toRingHom base (sliceLeft p' m₁) = sliceLeft b m₁ := by
      have hc := congrArg (fun a ↦ sliceLeft a m₁) hb'
      simpa [sliceLeft_whiskerLeft] using hc
    have hπSlice (i : Fin n) : toRingHom (π i) (sliceLeft p' m₁) = sliceLeft (y i) m₁ := by
      have hπi : toRingHom (Z ◁ π i) p' = y i := hπ' i
      have hc := congrArg (fun a ↦ sliceLeft a m₁) hπi
      simpa [sliceLeft_whiskerLeft] using hc
    exact (htw (sliceLeft b m₁) (fun i ↦ sliceLeft (y i) m₁) (hslice m₁)).choose_spec.2 _
      ⟨hbSlice, hπSlice⟩

/-- `TypesWidePullback` is stable under right whiskering `- ▷ Z`. -/
theorem typesWidePullback_whiskerRight (Z : WeilOne) {n : ℕ} {P B Y : WeilOne} {base : P ⟶ B}
    {π : Fin n → (P ⟶ Y)} {f : Y ⟶ B} (htw : TypesWidePullback base π f) :
    TypesWidePullback (base ▷ Z) (fun i ↦ π i ▷ Z) (f ▷ Z) := by
  have hwl := typesWidePullback_whiskerLeft Z htw
  rw [typesWidePullback_def] at hwl ⊢; intro b y hby
  have hbr {A C : WeilOne} (h : A ⟶ C) (a : Carrier (A ⊗ Z)) :
      toRingHom (h ▷ Z) a =
        toRingHom (β_ Z C).hom (toRingHom (Z ◁ h) (toRingHom (β_ A Z).hom a)) := by
    have hb : h ▷ Z = (β_ A Z).hom ≫ (Z ◁ h) ≫ (β_ Z C).hom := by
      rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc,
        SymmetricCategory.symmetry, Category.comp_id]
    simpa only [toRingHom_comp, RingHom.comp_apply] using congrArg (fun φ ↦ toRingHom φ a) hb
  have hinv (A C : WeilOne) (u : Carrier (A ⊗ C)) :
      toRingHom (β_ C A).hom (toRingHom (β_ A C).hom u) = u := by
    simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using
      congrArg (fun φ ↦ toRingHom φ u) (SymmetricCategory.symmetry A C)
  have hby' (i : Fin n) : toRingHom (Z ◁ f) (toRingHom (β_ Y Z).hom (y i)) =
      toRingHom (β_ B Z).hom b := by
    have h1 := congrArg (toRingHom (β_ B Z).hom) (hby i)
    rw [hbr f (y i)] at h1
    simpa [hinv] using h1
  obtain ⟨p₀, ⟨hpbase, hpπ⟩, hpuniq⟩ := hwl _ _ hby'
  refine ⟨toRingHom (β_ Z P).hom p₀,
    ⟨by rw [hbr base, hinv, hpbase, hinv], fun i ↦ by rw [hbr (π i), hinv, hpπ i, hinv]⟩,
    fun p' ⟨hb', hπ'⟩ ↦ ?_⟩
  have hb'' : toRingHom (Z ◁ base) (toRingHom (β_ P Z).hom p') = toRingHom (β_ B Z).hom b := by
    have hc := congrArg (toRingHom (β_ B Z).hom) hb'
    rw [hbr base p'] at hc; simpa [hinv] using hc
  have hπ'' (i : Fin n) :
      toRingHom (Z ◁ π i) (toRingHom (β_ P Z).hom p') = toRingHom (β_ Y Z).hom (y i) := by
    have hπi : toRingHom (π i ▷ Z) p' = y i := hπ' i
    have hc := congrArg (toRingHom (β_ Y Z).hom) hπi
    rw [hbr (π i) p'] at hc; simpa [hinv] using hc
  simpa [hinv] using congrArg (toRingHom (β_ Z P).hom) (hpuniq _ ⟨hb'', hπ''⟩)

private lemma typesWidePullback_comp_iso_base {n : ℕ} {P B B' Y : WeilOne} {base : P ⟶ B}
    {π : Fin n → (P ⟶ Y)} {f : Y ⟶ B} (e : B ≅ B') (htw : TypesWidePullback base π f) :
    TypesWidePullback (base ≫ e.hom) π (f ≫ e.hom) := by
  rw [typesWidePullback_def] at htw ⊢; intro b' y hby
  have hinv {A C : WeilOne} (φ : A ≅ C) (c : Carrier C) :
      toRingHom φ.hom (toRingHom φ.inv c) = c := by
    have hc := congrArg (fun ψ ↦ toRingHom ψ c) φ.inv_hom_id
    simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using hc
  have hhom {A C : WeilOne} (φ : A ≅ C) (a : Carrier A) :
      toRingHom φ.inv (toRingHom φ.hom a) = a := by
    have hc := congrArg (fun ψ ↦ toRingHom ψ a) φ.hom_inv_id
    simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using hc
  have hby' (i : Fin n) : toRingHom f (y i) = toRingHom e.inv b' := by
    have hc := congrArg (toRingHom e.inv) (hby i)
    simpa only [toRingHom_comp, RingHom.comp_apply, hhom] using hc
  obtain ⟨p, ⟨hpb, hpπ⟩, hpuniq⟩ := htw (toRingHom e.inv b') y hby'
  refine ⟨p, ⟨by simpa only [toRingHom_comp, RingHom.comp_apply, hpb] using hinv e b', hpπ⟩,
    fun p' ⟨hb', hπ'⟩ ↦ hpuniq p' ⟨?_, hπ'⟩⟩
  have hc := congrArg (toRingHom e.inv) hb'
  simpa only [toRingHom_comp, RingHom.comp_apply, hhom] using hc

private lemma wn_monomial_cases {k : ℕ} (m : Monomial (Wₙ k)) :
    m = Monomial.one (Wₙ k) ∨ ∃ j : Fin k, m = Monomial.wnVar j := by
  cases k with
  | zero => exact Or.inl (DFunLike.ext _ _ fun i ↦ Fin.elim0 i)
  | succ k' =>
    have h0 : ∀ i : Fin (Wₙ (k' + 1)).dims.length, i = ⟨0, Nat.zero_lt_one⟩ :=
      fun i ↦ Fin.ext (Nat.lt_one_iff.mp i.isLt)
    cases hm : m ⟨0, Nat.zero_lt_one⟩ with
    | none => exact Or.inl (DFunLike.ext _ _ fun i ↦ by rw [h0 i, hm, Monomial.one_apply])
    | some j => exact Or.inr ⟨⟨j.1, j.isLt⟩, DFunLike.ext _ _ fun i ↦ by
        rw [h0 i, hm, Monomial.wnVar_succ, Monomial.var_apply_self]⟩

private lemma wnVar_ne_one {k : ℕ} (j : Fin k) : Monomial.wnVar j ≠ Monomial.one (Wₙ k) := by
  cases k with | zero => exact Fin.elim0 j | succ _ =>
    intro h; have := congrArg (fun m ↦ m ⟨0, Nat.zero_lt_one⟩) h
    simp [Monomial.wnVar_succ] at this

private lemma wnVar_inj {k : ℕ} {j₁ j₂ : Fin k}
    (h : Monomial.wnVar j₁ = Monomial.wnVar j₂) : j₁ = j₂ := by
  cases k with | zero => exact Fin.elim0 j₁ | succ _ =>
    have := congrArg (fun m ↦ m ⟨0, Nat.zero_lt_one⟩) h
    simp only [Monomial.wnVar_succ, Monomial.var_apply_self, Option.some.injEq,
      Fin.ext_iff] at this
    exact Fin.ext this

private noncomputable def coeffAddHom (X : WeilOne) (m : Monomial X) : Carrier X →+ ℕ where
  toFun a := coeff X a m
  map_zero' := coeff_zero X m
  map_add' a b := coeff_add X a b m

private noncomputable def evalWnCoeffs {k : ℕ} (c₀ : ℕ) (v : Fin k → ℕ) : Carrier (Wₙ k) :=
  (c₀ : Carrier (Wₙ k)) + ∑ j : Fin k, (v j : Carrier (Wₙ k)) * varWn j

private lemma coeff_evalWnCoeffs_one {k : ℕ} (c₀ : ℕ) (v : Fin k → ℕ) :
    coeff (Wₙ k) (evalWnCoeffs c₀ v) (Monomial.one (Wₙ k)) = c₀ := by
  have hs : coeff (Wₙ k) (∑ j : Fin k, (v j : Carrier (Wₙ k)) * varWn j)
      (Monomial.one (Wₙ k)) = 0 := by
    change coeffAddHom (Wₙ k) (Monomial.one (Wₙ k)) _ = 0
    rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
      change coeff (Wₙ k) ((v j : Carrier (Wₙ k)) * varWn j) (Monomial.one (Wₙ k)) = 0
      rw [varWn_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (wnVar_ne_one j))]
  rw [evalWnCoeffs, coeff_add, coeff_natCast, hs, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    add_zero]

private lemma coeff_evalWnCoeffs_wnVar {k : ℕ} (c₀ : ℕ) (v : Fin k → ℕ) (i : Fin k) :
    coeff (Wₙ k) (evalWnCoeffs c₀ v) (Monomial.wnVar i) = v i := by
  have hs : coeff (Wₙ k) (∑ j : Fin k, (v j : Carrier (Wₙ k)) * varWn j)
      (Monomial.wnVar i) = v i := by
    change coeffAddHom (Wₙ k) (Monomial.wnVar i) _ = v i
    rw [map_sum]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
    · change coeff (Wₙ k) ((v j : Carrier (Wₙ k)) * varWn j) (Monomial.wnVar i) = 0
      rw [varWn_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_right_iff.mpr (fun h ↦ absurd (wnVar_inj h) hji)]
    · change coeff (Wₙ k) ((v i : Carrier (Wₙ k)) * varWn i) (Monomial.wnVar i) = v i
      rw [varWn_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  rw [evalWnCoeffs, coeff_add, coeff_natCast, hs,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (wnVar_ne_one i)), zero_add]

private lemma wn_decomp {k : ℕ} (p : Carrier (Wₙ k)) :
    p = evalWnCoeffs (coeff (Wₙ k) p (Monomial.one (Wₙ k)))
      (fun j ↦ coeff (Wₙ k) p (Monomial.wnVar j)) := by
  apply carrier_ext; intro mon
  rcases wn_monomial_cases mon with rfl | ⟨i, rfl⟩ <;>
    simp [coeff_evalWnCoeffs_one, coeff_evalWnCoeffs_wnVar]

private lemma coeff_terminalFrom_w0 (X : WeilOne) (a : Carrier X) :
    coeff W₀ (toRingHom (terminalFrom X) a) (Monomial.one W₀) = coeff X a (Monomial.one X) := by
  induction a using carrier_induction with
  | zero => simp
  | add_single m c a' ih =>
    rw [map_add, coeff_add, coeff_add, ih, toRingHom_terminalFrom_single, coeff_single]
    congr 1; by_cases hm : m = Monomial.one X <;> simp [hm]

private lemma w_decomp (a : Carrier W) :
    a = (coeff W a (Monomial.one W) : Carrier W) +
      (coeff W a (Monomial.var W 0 0) : Carrier W) * var W 0 0 := by
  have h := wn_decomp (k := 1) a
  rw [evalWnCoeffs, Fin.sum_univ_one, varWn_def, Monomial.wnVar_succ, ← var_def] at h
  exact h

/-- `Wₙ n` satisfies `TypesWidePullback` over `W₀` along `coordProj` and `proj`. -/
theorem typesWidePullback_wn (n : ℕ) :
    TypesWidePullback (terminalFrom (Wₙ n)) (fun i : Fin n ↦ coordProj i) proj := by
  rw [typesWidePullback_def]; intro b y hby
  let c₀ : ℕ := coeff W₀ b (Monomial.one W₀)
  let v : Fin n → ℕ := fun i ↦ coeff W (y i) (Monomial.var W 0 0)
  have hyc₀ (i : Fin n) : coeff W (y i) (Monomial.one W) = c₀ := by
    rw [← coeff_terminalFrom_w0 W (y i), ← proj_def, hby i]
  have hterm (c : ℕ) (w : Fin n → ℕ) :
      toRingHom (terminalFrom (Wₙ n)) (evalWnCoeffs c w) = (c : Carrier W₀) := by
    simp [evalWnCoeffs]
  have hcoord (c : ℕ) (w : Fin n → ℕ) (i : Fin n) :
      toRingHom (coordProj i) (evalWnCoeffs c w) =
        (c : Carrier W) + (w i : Carrier W) * var W 0 0 := by
    simp only [evalWnCoeffs, map_add, map_natCast, map_sum, map_mul, toRingHom_coordProj_varWn,
      mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ i (fun j ↦ (w j : Carrier W) * var W 0 0)]
    simp
  refine ⟨evalWnCoeffs c₀ v, ⟨by rw [hterm, ← carrier_w0_eq_nat], fun i ↦ by
    rw [hcoord]; conv_rhs => rw [w_decomp (y i), hyc₀ i]⟩, fun p' ⟨hb', hπ'⟩ ↦ ?_⟩
  rw [wn_decomp p']; congr 1
  · have h0 : coeff (Wₙ n) p' (Monomial.one (Wₙ n)) = c₀ := by
      rw [← coeff_terminalFrom_w0 (Wₙ n) p', hb']
    rw [h0]
  · ext i
    have hvi : coeff (Wₙ n) p' (Monomial.wnVar i) = v i := by
      have hc := congrArg (fun a ↦ coeff W a (Monomial.var W 0 0)) (hπ' i)
      conv_lhs at hc => rw [wn_decomp p', hcoord]
      have hne : Monomial.one W ≠ Monomial.var W 0 0 := fun h ↦ by
        have hm := congrArg (fun m ↦ m (0 : Fin W.dims.length)) h
        rw [Monomial.one_apply, Monomial.var_apply_self] at hm; cases hm
      rw [coeff_add, coeff_natCast, var_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add] at hc
      exact hc
    rw [hvi]

/-- Every commuting wide pullback cone in `WeilOne` satisfying `TypesWidePullback` is a limit
cone. -/
noncomputable def isLimitOfTypesWidePullback {n : ℕ} {P B Y : WeilOne} (base : P ⟶ B)
    (π : Fin n → (P ⟶ Y)) (f : Y ⟶ B) (hcomm : ∀ i, π i ≫ f = base)
    (htw : TypesWidePullback base π f) :
    IsLimit (WidePullbackCone.mk base π hcomm) :=
  have htw' : ∀ (b : Carrier B) (y : Fin n → Carrier Y), (∀ i, toRingHom f (y i) = b) →
      ∃! p : Carrier P, toRingHom base p = b ∧ ∀ i, toRingHom (π i) p = y i :=
    (typesWidePullback_def base π f).mp htw
  let hhk (s : WidePullbackCone (fun _ : Fin n ↦ f)) (q : Carrier s.pt) (i : Fin n) :
      toRingHom f (toRingHom (s.π i) q) = toRingHom s.base q := by
    have hc := congrArg (fun φ ↦ toRingHom φ q) (s.condition i)
    simpa only [toRingHom_comp, RingHom.comp_apply] using hc
  let lfun (s : WidePullbackCone (fun _ : Fin n ↦ f)) (q : Carrier s.pt) : Carrier P :=
    (htw' (toRingHom s.base q) (fun i ↦ toRingHom (s.π i) q) (hhk s q)).choose
  let hlSpec (s : WidePullbackCone (fun _ : Fin n ↦ f)) (q : Carrier s.pt) :
      toRingHom base (lfun s q) = toRingHom s.base q ∧
        ∀ i, toRingHom (π i) (lfun s q) = toRingHom (s.π i) q :=
    (htw' (toRingHom s.base q) (fun i ↦ toRingHom (s.π i) q) (hhk s q)).choose_spec.1
  let hlUniq (s : WidePullbackCone (fun _ : Fin n ↦ f)) (q : Carrier s.pt) (r : Carrier P)
      (h1 : toRingHom base r = toRingHom s.base q)
      (h2 : ∀ i, toRingHom (π i) r = toRingHom (s.π i) q) : r = lfun s q :=
    (htw' (toRingHom s.base q) (fun i ↦ toRingHom (s.π i) q) (hhk s q)).choose_spec.2 r ⟨h1, h2⟩
  let lhom (s : WidePullbackCone (fun _ : Fin n ↦ f)) :
      s.pt ⟶ (WidePullbackCone.mk base π hcomm).pt :=
    ofRingHom (X := s.pt) (Y := P)
      { toFun := lfun s
        map_one' := (hlUniq s 1 1 (by simp) (fun _ ↦ by simp)).symm
        map_zero' := (hlUniq s 0 0 (by simp) (fun _ ↦ by simp)).symm
        map_add' := fun a b ↦ (hlUniq s (a + b) (lfun s a + lfun s b)
          (by simp [(hlSpec s a).1, (hlSpec s b).1])
          (fun i ↦ by simp [(hlSpec s a).2 i, (hlSpec s b).2 i])).symm
        map_mul' := fun a b ↦ (hlUniq s (a * b) (lfun s a * lfun s b)
          (by simp [(hlSpec s a).1, (hlSpec s b).1])
          (fun i ↦ by simp [(hlSpec s a).2 i, (hlSpec s b).2 i])).symm }
  WidePullbackCone.IsLimit.mk (WidePullbackCone.mk base π hcomm) lhom
    (fun s ↦ by
      dsimp only [WidePullbackCone.mk, WidePullbackShape.mkCone, WidePullbackCone.base, lhom]
      apply hom_ext; apply RingHom.ext; intro q
      rw [toRingHom_comp, RingHom.comp_apply, toRingHom_ofRingHom]
      exact (hlSpec s q).1)
    (fun s i ↦ by
      dsimp only [WidePullbackCone.mk, WidePullbackShape.mkCone, WidePullbackCone.π, lhom]
      apply hom_ext; apply RingHom.ext; intro q
      rw [toRingHom_comp, RingHom.comp_apply, toRingHom_ofRingHom]
      exact (hlSpec s q).2 i)
    (fun s m hm hπ ↦ by
      dsimp only [WidePullbackCone.mk, WidePullbackShape.mkCone, WidePullbackCone.base,
        WidePullbackCone.π, lhom] at m hm hπ ⊢
      apply hom_ext; apply RingHom.ext; intro q
      rw [toRingHom_ofRingHom]
      refine hlUniq s q (toRingHom m q) ?_ (fun i ↦ ?_)
      · have hc := congrArg (fun φ ↦ toRingHom φ q) hm
        rw [toRingHom_comp, RingHom.comp_apply] at hc
        exact hc
      · have hc := congrArg (fun φ ↦ toRingHom φ q) (hπ i)
        rw [toRingHom_comp, RingHom.comp_apply] at hc
        exact hc)

/-- Definitional unfolding of `isLimitOfTypesWidePullback`. -/
theorem isLimitOfTypesWidePullback_def {n : ℕ} {P B Y : WeilOne} (base : P ⟶ B)
    (π : Fin n → (P ⟶ Y)) (f : Y ⟶ B) (hcomm : ∀ i, π i ≫ f = base)
    (htw : TypesWidePullback base π f) :
    isLimitOfTypesWidePullback base π f hcomm htw =
      WidePullbackCone.IsLimit.mk (WidePullbackCone.mk base π hcomm)
        (fun s ↦ (isLimitOfTypesWidePullback base π f hcomm htw).lift s)
        (fun s ↦ (isLimitOfTypesWidePullback base π f hcomm htw).fac s none)
        (fun s i ↦ (isLimitOfTypesWidePullback base π f hcomm htw).fac s (some i))
        (fun s m hm hπ ↦ (isLimitOfTypesWidePullback base π f hcomm htw).uniq s m
          (fun j ↦ match j with | none => hm | some i => hπ i)) := by rfl

/-- The canonical `n`-fold wide pullback cone `Wₙ n ⊗ X` over `pNat.app X`. -/
noncomputable def tangentWideCone (n : ℕ) (X : WeilOne) :
    WidePullbackCone (fun _ : Fin n ↦ pNat.app X) :=
  WidePullbackCone.mk ((terminalFrom (Wₙ n) ▷ X) ≫ (λ_ X).hom) (fun i ↦ coordProj i ▷ X)
    (fun i ↦ by
      rw [pNat_app, ← Category.assoc, ← comp_whiskerRight, coordProj_proj])

/-- Definitional unfolding of `tangentWideCone`. -/
theorem tangentWideCone_def (n : ℕ) (X : WeilOne) :
    tangentWideCone n X =
      WidePullbackCone.mk ((terminalFrom (Wₙ n) ▷ X) ≫ (λ_ X).hom) (fun i ↦ coordProj i ▷ X)
        (fun i ↦ by
          rw [pNat_app, ← Category.assoc, ← comp_whiskerRight, coordProj_proj]) := by rfl

/-- The wide pullback cone `tangentWideCone n X` is a limit cone in `WeilOne`. -/
noncomputable def isLimitTangentWideCone (n : ℕ) (X : WeilOne) :
    IsLimit (tangentWideCone n X) :=
  have htw : TypesWidePullback ((terminalFrom (Wₙ n) ▷ X) ≫ (λ_ X).hom)
      (fun i : Fin n ↦ coordProj i ▷ X) (pNat.app X) :=
    typesWidePullback_comp_iso_base (λ_ X)
      (typesWidePullback_whiskerRight X (typesWidePullback_wn n))
  isLimitOfTypesWidePullback _ _ _ _ htw

/-- Definitional unfolding of `isLimitTangentWideCone`. -/
theorem isLimitTangentWideCone_def (n : ℕ) (X : WeilOne) :
    isLimitTangentWideCone n X =
      WidePullbackCone.IsLimit.mk (tangentWideCone n X)
        (fun s ↦ (isLimitTangentWideCone n X).lift s)
        (fun s ↦ (isLimitTangentWideCone n X).fac s none)
        (fun s i ↦ (isLimitTangentWideCone n X).fac s (some i))
        (fun s m hm hπ ↦ (isLimitTangentWideCone n X).uniq s m
          (fun j ↦ match j with | none => hm | some i => hπ i)) := by rfl

/-- Every left tensor functor `tensorLeft Z` preserves the `n`-fold tangent wide pullback. -/
theorem preservesLimit_tensorLeft_wideCospan (Z : WeilOne) (n : ℕ) (X : WeilOne) :
    PreservesLimit
      (WidePullbackShape.wideCospan X (fun _ : Fin n ↦ W ⊗ X) (fun _ ↦ pNat.app X))
      (tensorLeft Z) := by
  refine preservesLimit_of_preserves_limit_cone (isLimitTangentWideCone n X) ?_
  have htw : TypesWidePullback (Z ◁ ((terminalFrom (Wₙ n) ▷ X) ≫ (λ_ X).hom))
      (fun i : Fin n ↦ Z ◁ (coordProj i ▷ X)) (Z ◁ pNat.app X) :=
    typesWidePullback_whiskerLeft Z (typesWidePullback_comp_iso_base (λ_ X)
      (typesWidePullback_whiskerRight X (typesWidePullback_wn n)))
  have hcomm : ∀ i : Fin n,
      (Z ◁ (coordProj i ▷ X)) ≫ (Z ◁ pNat.app X) =
        Z ◁ ((terminalFrom (Wₙ n) ▷ X) ≫ (λ_ X).hom) := fun i ↦ by
    rw [← whiskerLeft_comp, pNat_app, ← Category.assoc, ← comp_whiskerRight, coordProj_proj]
  let hd := isLimitOfTypesWidePullback _ _ _ hcomm htw
  let toCone (s : Cone (WidePullbackShape.wideCospan X (fun _ : Fin n ↦ W ⊗ X)
      (fun _ ↦ pNat.app X) ⋙ tensorLeft Z)) :
      WidePullbackCone (fun _ : Fin n ↦ Z ◁ pNat.app X) :=
    WidePullbackCone.mk (s.π.app none) (fun i ↦ s.π.app (some i)) fun i ↦ by
      have hw := (s.π.naturality (.term i)).symm
      dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
        Functor.comp_map, WidePullbackShape.wideCospan_map] at hw
      exact hw
  exact {
    lift := fun s ↦ hd.lift (toCone s)
    fac := fun s j ↦ match j with
      | none => hd.fac (toCone s) none
      | some i => hd.fac (toCone s) (some i)
    uniq := fun s m hm ↦ hd.uniq (toCone s) m fun j ↦ match j with
      | none => hm none
      | some i => hm (some i) }

/-- Every iterate `iter tangentFunctor k` preserves the `n`-fold tangent wide pullback. -/
theorem preservesLimit_iter_wideCospan (n k : ℕ) (X : WeilOne) :
    PreservesLimit
      (WidePullbackShape.wideCospan X (fun _ : Fin n ↦ W ⊗ X) (fun _ ↦ pNat.app X))
      (iter tangentFunctor k) :=
  have : PreservesLimit
      (WidePullbackShape.wideCospan X (fun _ : Fin n ↦ W ⊗ X) (fun _ ↦ pNat.app X))
      (tensorLeft (Wpow k)) := preservesLimit_tensorLeft_wideCospan (Wpow k) n X
  preservesLimit_of_natIso _ (tangentFunctorIterIso k).symm

end IteratesAndWidePullbacks

section PullbackAndMu

private lemma typesPullback_of_iso {P X Y Z P' X' Y' Z' : WeilOne}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (htp : TypesPullback fst snd f g)
    (eP : P ≅ P') (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (commfst : fst ≫ eX.hom = eP.hom ≫ fst') (commsnd : snd ≫ eY.hom = eP.hom ≫ snd')
    (commf : f ≫ eZ.hom = eX.hom ≫ f') (commg : g ≫ eZ.hom = eY.hom ≫ g') :
    TypesPullback fst' snd' f' g' := by
  have hinv {A B : WeilOne} (φ : A ≅ B) (b : Carrier B) :
      toRingHom φ.hom (toRingHom φ.inv b) = b := by
    have hc := congrArg (fun ψ ↦ toRingHom ψ b) φ.inv_hom_id
    simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using hc
  have hhom {A B : WeilOne} (φ : A ≅ B) (a : Carrier A) :
      toRingHom φ.inv (toRingHom φ.hom a) = a := by
    have hc := congrArg (fun ψ ↦ toRingHom ψ a) φ.hom_inv_id
    simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using hc
  rw [typesPullback_def] at htp ⊢; intro x' y' hxy'
  have hxy : toRingHom f (toRingHom eX.inv x') = toRingHom g (toRingHom eY.inv y') := by
    have h1 := congrArg (fun φ ↦ toRingHom φ (toRingHom eX.inv x')) commf
    have h2 := congrArg (fun φ ↦ toRingHom φ (toRingHom eY.inv y')) commg
    simp only [toRingHom_comp, RingHom.comp_apply, hinv] at h1 h2
    have h3 : toRingHom eZ.hom (toRingHom f (toRingHom eX.inv x')) =
        toRingHom eZ.hom (toRingHom g (toRingHom eY.inv y')) := h1.trans (hxy'.trans h2.symm)
    have h4 := congrArg (toRingHom eZ.inv) h3
    simpa only [hhom] using h4
  obtain ⟨p, ⟨hp1, hp2⟩, hpuniq⟩ := htp (toRingHom eX.inv x') (toRingHom eY.inv y') hxy
  refine ⟨toRingHom eP.hom p, ⟨?_, ?_⟩, fun p' ⟨h1', h2'⟩ ↦ ?_⟩
  · have hc := congrArg (fun φ ↦ toRingHom φ p) commfst
    simpa only [toRingHom_comp, RingHom.comp_apply, hp1, hinv] using hc.symm
  · have hc := congrArg (fun φ ↦ toRingHom φ p) commsnd
    simpa only [toRingHom_comp, RingHom.comp_apply, hp2, hinv] using hc.symm
  · have h1 : toRingHom fst (toRingHom eP.inv p') = toRingHom eX.inv x' := by
      have hc := congrArg (fun φ ↦ toRingHom φ (toRingHom eP.inv p')) commfst
      simp only [toRingHom_comp, RingHom.comp_apply, hinv, h1'] at hc
      have hc' := congrArg (toRingHom eX.inv) hc
      simpa only [hhom] using hc'
    have h2 : toRingHom snd (toRingHom eP.inv p') = toRingHom eY.inv y' := by
      have hc := congrArg (fun φ ↦ toRingHom φ (toRingHom eP.inv p')) commsnd
      simp only [toRingHom_comp, RingHom.comp_apply, hinv, h2'] at hc
      have hc' := congrArg (toRingHom eY.inv) hc
      simpa only [hhom] using hc'
    have hpe := congrArg (toRingHom eP.hom) (hpuniq (toRingHom eP.inv p') ⟨h1, h2⟩)
    simpa only [hinv] using hpe

/-- `W₂ ⊗ X` is the pullback of `pNat.app X` along itself. -/
theorem isPullback_twoFunctor (X : WeilOne) :
    IsPullback (piZeroNat.app X) (piOneNat.app X) (pNat.app X) (pNat.app X) := by
  have hcomm : CommSq (piZeroNat.app X) (piOneNat.app X) (pNat.app X) (pNat.app X) := ⟨by
    rw [piZeroNat_app, piOneNat_app, pNat_app, ← Category.assoc, ← comp_whiskerRight,
      ← Category.assoc, ← comp_whiskerRight]
    have hp : pi₀ ≫ proj = pi₁ ≫ proj := isTerminalUnit.hom_ext _ _
    rw [hp]⟩
  have h0 : TypesPullback pi₀ pi₁ proj proj := by
    rw [pi₀_def, pi₁_def, proj_def]; exact typesPullback_wAdd 1 1
  exact isPullback_of_typesPullback hcomm (typesPullback_of_iso
    (typesPullback_whiskerRight (Z := X) h0) (Iso.refl _) (Iso.refl _) (Iso.refl _) (λ_ X)
    (by simp) (by simp) (by simp) (by simp))

private lemma comm_symm_proj_whisker (X : WeilOne) :
    (((proj ▷ W) ≫ (λ_ W).hom) ▷ X) =
      (symm ▷ X) ≫ (α_ W W X).hom ≫ (W ◁ ((proj ▷ X) ≫ (λ_ X).hom)) := by
  have h1 : (proj ▷ W) ≫ (λ_ W).hom = proj ▷ W := by
    rw [leftUnitor_hom_eq]; exact Category.comp_id _
  have h2 : (proj ▷ X) ≫ (λ_ X).hom = proj ▷ X := by
    rw [leftUnitor_hom_eq]; exact Category.comp_id _
  rw [h1, h2]
  apply tensor_hom_ext <;> [apply tensor_hom_ext; skip]
  · simp only [inl_whiskerRight_assoc, symm_def, inl_braiding_hom_assoc,
      inr_inl_associator_assoc, inr_whiskerLeft, inl_whiskerRight]
    congr 1; exact isInitialUnit.hom_ext _ _
  · simp only [inl_whiskerRight_assoc, symm_def, inr_braiding_hom_assoc,
      inl_inl_associator_assoc, inl_whiskerLeft, inr_whiskerRight_assoc, inr_W₀, Category.id_comp,
      inl_whiskerRight]
  · simp only [inr_whiskerRight_assoc, symm_def, inr_associator_assoc,
      inr_whiskerLeft, inr_whiskerRight, inr_W₀, Category.id_comp]

/-- Type-level pullback property for `((mu ≫ symm) ▷ X) ≫ (α_ W W X).hom`. -/
theorem typesPullback_muNat (X : WeilOne) :
    TypesPullback (((mu ≫ symm) ▷ X) ≫ (α_ W W X).hom) (piZeroNat.app X ≫ pNat.app X)
      (tangentFunctor.map (pNat.app X)) (zeroNat.app X) := by
  have hbase := typesPullback_whiskerRight (Z := X) typesPullback_mu
  let eX : (W ⊗ W) ⊗ X ≅ W ⊗ (W ⊗ X) := (whiskerRightIso (β_ W W) X) ≪≫ (α_ W W X)
  have heX : eX.hom = (symm ▷ X) ≫ (α_ W W X).hom := by simp [eX, symm_def]
  refine typesPullback_of_iso hbase (Iso.refl (Wₙ 2 ⊗ X)) eX (λ_ X) (Iso.refl (W ⊗ X))
    ?_ ?_ ?_ ?_
  · rw [heX, Iso.refl_hom, Category.id_comp, comp_whiskerRight_assoc]
  · simp only [Iso.refl_hom, Category.id_comp, piZeroNat_app, pNat_app]
    rw [← Category.assoc, ← comp_whiskerRight]
    have hp : pi₀ ≫ proj = terminalFrom (Wₙ 2) := isTerminalUnit.hom_ext _ _
    rw [hp]
  · rw [tangentFunctor_map, Iso.refl_hom, Category.comp_id, heX, pNat_app,
      comm_symm_proj_whisker, Category.assoc]
  · rw [Iso.refl_hom, Category.comp_id, zeroNat_app, Iso.hom_inv_id_assoc]

private lemma commSq_muNat (X : WeilOne) :
    CommSq (((mu ≫ symm) ▷ X) ≫ (α_ W W X).hom) (piZeroNat.app X ≫ pNat.app X)
      (tangentFunctor.map (pNat.app X)) (zeroNat.app X) := by
  refine ⟨?_⟩
  have hproj : (proj ▷ X) ≫ (λ_ X).hom = proj ▷ X := by
    rw [leftUnitor_hom_eq]; exact Category.comp_id _
  rw [tangentFunctor_map]
  apply tensor_hom_ext <;> [apply hom_ext_two_comp; skip]
  · simp only [Functor.id_obj, Category.assoc, inl_whiskerRight_assoc, inlW₂_mu_assoc, symm_def,
      inl_braiding_hom_assoc, inr_inl_associator_assoc, pNat_app, hproj,
      piZeroNat_app, zeroNat_app_eq, inlW₂_pi₀_assoc, inr_whiskerLeft]
  · simp only [Functor.id_obj, Category.assoc, inl_whiskerRight_assoc, inrW₂_mu_assoc, pNat_app,
      hproj, piZeroNat_app, zeroNat_app_eq, inrW₂_pi₀_assoc]
    have heq : lift ≫ ((inl (W ⊗ W) X ≫ (α_ W W X).hom) ≫ (W ◁ (proj ▷ X))) =
        proj ≫ initialTo (W ⊗ X) := by
      apply hom_ext_W
      have h0 : toRingHom ((inl (W ⊗ W) X ≫ (α_ W W X).hom) ≫ (W ◁ (proj ▷ X)))
          (var (W ⊗ W) 0 0) = var (W ⊗ X) 0 0 := by
        rw [var_ww_zero, ← RingHom.comp_apply, ← toRingHom_comp, Category.assoc,
          inl_inl_associator_assoc, inl_whiskerLeft, toRingHom_inl_var]
        exact var_congr (Fin.ext rfl) rfl
      have h1 : toRingHom ((inl (W ⊗ W) X ≫ (α_ W W X).hom) ≫ (W ◁ (proj ▷ X)))
          (var (W ⊗ W) 1 0) = 0 := by
        rw [var_ww_one, ← RingHom.comp_apply, ← toRingHom_comp, Category.assoc,
          inr_inl_associator_assoc, inr_whiskerLeft, inl_whiskerRight_assoc, toRingHom_comp,
          RingHom.comp_apply, toRingHom_proj_var, map_zero]
      rw [toRingHom_comp, RingHom.comp_apply, toRingHom_lift_var, map_mul, h0, h1, mul_zero,
        toRingHom_comp, RingHom.comp_apply, toRingHom_proj_var, map_zero]
    rw [← Category.assoc lift symm, lift_symm]
    simp only [Category.assoc] at heq ⊢
    rw [heq, zero_proj_assoc]
    congr 1; exact isInitialUnit.hom_ext _ _
  · simp only [Functor.id_obj, Category.assoc, inr_whiskerRight_assoc, inr_associator_assoc,
      pNat_app, hproj, piZeroNat_app, zeroNat_app_eq, inr_whiskerLeft]

/-- Left whiskering `Z ◁ -` preserves the universal lift pullback square in `WeilOne`. -/
theorem isPullback_muNat_whiskerLeft (Z X : WeilOne) :
    IsPullback (Z ◁ (((mu ≫ symm) ▷ X) ≫ (α_ W W X).hom))
      (Z ◁ (piZeroNat.app X ≫ pNat.app X))
      (Z ◁ tangentFunctor.map (pNat.app X)) (Z ◁ zeroNat.app X) :=
  isPullback_of_typesPullback
    ⟨by rw [← whiskerLeft_comp, ← whiskerLeft_comp, (commSq_muNat X).w]⟩
    (typesPullback_whiskerLeft (Z := Z) (typesPullback_muNat X))

/-- Every iterate `iter tangentFunctor k` preserves the universal lift pullback square in
`WeilOne`. -/
theorem isPullback_muNat_iter (k : ℕ) (X : WeilOne) :
    IsPullback ((iter tangentFunctor k).map (((mu ≫ symm) ▷ X) ≫ (α_ W W X).hom))
      ((iter tangentFunctor k).map (piZeroNat.app X ≫ pNat.app X))
      ((iter tangentFunctor k).map (tangentFunctor.map (pNat.app X)))
      ((iter tangentFunctor k).map (zeroNat.app X)) := by
  have h := isPullback_muNat_whiskerLeft (Wpow k) X
  let e := (tangentFunctorIterIso k).symm
  exact h.of_iso (e.app (Wₙ 2 ⊗ X)) (e.app (W ⊗ (W ⊗ X))) (e.app X) (e.app (W ⊗ X))
    (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)

end PullbackAndMu

section TangentCategoryInstance

private noncomputable def swapTwo : Wₙ 2 ⟶ Wₙ 2 :=
  ofRingHom <| liftWnHom (fun j : Fin 2 ↦ if j.1 = 0 then varWn (1 : Fin 2) else varWn (0 : Fin 2))
    (fun _ _ ↦ by split_ifs <;> simp)

private lemma swapTwo_pi₀ : swapTwo ≫ pi₀ = pi₁ := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [swapTwo]

private lemma swapTwo_pi₁ : swapTwo ≫ pi₁ = pi₀ := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [swapTwo]

private lemma swapTwo_add : swapTwo ≫ add = add := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [swapTwo]

private noncomputable def projZeroOne : Wₙ 3 ⟶ Wₙ 2 :=
  ofRingHom <| liftWnHom
    (fun j : Fin 3 ↦ if j.1 = 0 then varWn (0 : Fin 2) else
      if j.1 = 1 then varWn (1 : Fin 2) else 0)
    (fun _ _ ↦ by split_ifs <;> simp)

private lemma projZeroOne_pi₀ : projZeroOne ≫ pi₀ = coordProj (0 : Fin 3) := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [projZeroOne]

private lemma projZeroOne_pi₁ : projZeroOne ≫ pi₁ = coordProj (1 : Fin 3) := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [projZeroOne]

private noncomputable def projOneTwo : Wₙ 3 ⟶ Wₙ 2 :=
  ofRingHom <| liftWnHom
    (fun j : Fin 3 ↦ if j.1 = 1 then varWn (0 : Fin 2) else
      if j.1 = 2 then varWn (1 : Fin 2) else 0)
    (fun _ _ ↦ by split_ifs <;> simp)

private lemma projOneTwo_pi₀ : projOneTwo ≫ pi₀ = coordProj (1 : Fin 3) := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [projOneTwo]

private lemma projOneTwo_pi₁ : projOneTwo ≫ pi₁ = coordProj (2 : Fin 3) := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [projOneTwo]

private noncomputable def addLeftThree : Wₙ 3 ⟶ Wₙ 2 :=
  ofRingHom <| liftWnHom
    (fun j : Fin 3 ↦ if j.1 = 2 then varWn (1 : Fin 2) else varWn (0 : Fin 2))
    (fun _ _ ↦ by split_ifs <;> simp)

private lemma addLeftThree_pi₀ : addLeftThree ≫ pi₀ = projZeroOne ≫ add := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [addLeftThree, projZeroOne]

private lemma addLeftThree_pi₁ : addLeftThree ≫ pi₁ = coordProj (2 : Fin 3) := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [addLeftThree]

private noncomputable def addRightThree : Wₙ 3 ⟶ Wₙ 2 :=
  ofRingHom <| liftWnHom
    (fun j : Fin 3 ↦ if j.1 = 0 then varWn (0 : Fin 2) else varWn (1 : Fin 2))
    (fun _ _ ↦ by split_ifs <;> simp)

private lemma addRightThree_pi₀ : addRightThree ≫ pi₀ = coordProj (0 : Fin 3) := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [addRightThree]

private lemma addRightThree_pi₁ : addRightThree ≫ pi₁ = projOneTwo ≫ add := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [addRightThree, projOneTwo]

private lemma addLeftThree_add : addLeftThree ≫ add = addRightThree ≫ add := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [addLeftThree, addRightThree]

private noncomputable def flipTwo (X : WeilOne) : W ⊗ (Wₙ 2 ⊗ X) ⟶ Wₙ 2 ⊗ (W ⊗ X) :=
  (α_ W (Wₙ 2) X).inv ≫ ((β_ W (Wₙ 2)).hom ▷ X) ≫ (α_ (Wₙ 2) W X).hom

private lemma flipTwo_comp (X : WeilOne) (g : Wₙ 2 ⟶ W) :
    flipTwo X ≫ (g ▷ (W ⊗ X)) = (W ◁ (g ▷ X)) ≫ cNat.app X := by
  dsimp only [flipTwo]
  apply tensor_hom_ext <;> [skip; apply tensor_hom_ext]
  · simp [cNat_app, symm_def, inl_inv_associator_assoc, inr_inl_associator]
  · simp [cNat_app, symm_def, inl_inr_inv_associator_assoc, inl_inl_associator]
  · simp [cNat_app, symm_def, inr_inr_inv_associator_assoc, inr_associator]

private noncomputable def liftTwo : Wₙ 2 ⟶ W ⊗ Wₙ 2 :=
  ofRingHom <| liftWnHom
    (fun j : Fin 2 ↦
      if j.1 = 0 then var (W ⊗ Wₙ 2) 0 0 * var (W ⊗ Wₙ 2) 1 0
      else var (W ⊗ Wₙ 2) 0 0 * var (W ⊗ Wₙ 2) 1 1)
    (fun j₁ j₂ ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [↓reduceIte, Nat.one_ne_zero] <;>
        (rw [mul_mul_mul_comm, var_mul_var_same, zero_mul]))

private lemma liftTwo_comp_whiskerLeft (g : Wₙ 2 ⟶ W)
    (h0 : toRingHom g (varWn 0) = var W 0 0 ∨ toRingHom g (varWn 0) = 0)
    (h1 : toRingHom g (varWn 1) = var W 0 0 ∨ toRingHom g (varWn 1) = 0) :
    liftTwo ≫ (W ◁ g) = g ≫ lift := by
  have hi0 := toRingHom_whiskerLeft_w_wn2_zero g
  have hi10 : toRingHom (W ◁ g) (var (W ⊗ Wₙ 2) 1 0) =
      toRingHom (inr W W) (toRingHom g (varWn 0)) := by
    rw [var_w_wn2_one_zero, toRingHom_whiskerLeft_w_wn2_inr]
  have hi11 : toRingHom (W ◁ g) (var (W ⊗ Wₙ 2) 1 1) =
      toRingHom (inr W W) (toRingHom g (varWn 1)) := by
    rw [var_w_wn2_one_one, toRingHom_whiskerLeft_w_wn2_inr]
  have hinr : toRingHom (inr W W) (var W 0 0) = var (W ⊗ W) 1 0 := var_ww_one.symm
  apply hom_ext_wn; intro j; fin_cases j
  · change toRingHom (liftTwo ≫ (W ◁ g)) (varWn 0) = toRingHom (g ≫ lift) (varWn 0)
    simp only [toRingHom_comp, RingHom.comp_apply, liftTwo, toRingHom_ofRingHom, liftWnHom_varWn,
      Fin.val_zero, ↓reduceIte, map_mul, hi0, hi10]
    rcases h0 with h | h <;> simp [h, hinr]
  · change toRingHom (liftTwo ≫ (W ◁ g)) (varWn 1) = toRingHom (g ≫ lift) (varWn 1)
    simp only [toRingHom_comp, RingHom.comp_apply, liftTwo, toRingHom_ofRingHom, liftWnHom_varWn,
      Fin.val_one, Nat.one_ne_zero, ↓reduceIte, map_mul, hi0, hi11]
    rcases h1 with h | h <;> simp [h, hinr]

private lemma associator_whisker_nat {A B C X : WeilOne} (f : A ⟶ W ⊗ B) (g : B ⟶ C) :
    ((f ▷ X) ≫ (α_ W B X).hom) ≫ (W ◁ (g ▷ X)) = ((f ≫ (W ◁ g)) ▷ X) ≫ (α_ W C X).hom := by
  have ha := associator_naturality (𝟙 W) g (𝟙 X)
  simp only [tensorHom_id, id_tensorHom] at ha
  rw [Category.assoc, ← ha, ← Category.assoc, ← comp_whiskerRight]

private noncomputable def muLiftTwo : Wₙ 2 ⟶ W ⊗ Wₙ 2 :=
  ofRingHom <| liftWnHom
    (fun j : Fin 2 ↦
      if j.1 = 0 then var (W ⊗ Wₙ 2) 1 0 else var (W ⊗ Wₙ 2) 0 0 * var (W ⊗ Wₙ 2) 1 1)
    (fun j₁ j₂ ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [↓reduceIte, Nat.one_ne_zero]
      · exact var_mul_var_same _ _ _ _
      · rw [mul_left_comm, var_mul_var_same, mul_zero]
      · rw [mul_assoc, var_mul_var_same, mul_zero]
      · rw [mul_mul_mul_comm, var_mul_var_same, zero_mul])

private lemma muLiftTwo_pi₀ : muLiftTwo ≫ (W ◁ pi₀) = pi₀ ≫ inr W W := by
  apply hom_ext_wn; intro j; fin_cases j
  · change toRingHom (muLiftTwo ≫ (W ◁ pi₀)) (varWn 0) = toRingHom (pi₀ ≫ inr W W) (varWn 0)
    simp only [toRingHom_comp, RingHom.comp_apply, muLiftTwo, toRingHom_ofRingHom, liftWnHom_varWn,
      Fin.val_zero, ↓reduceIte]
    rw [var_w_wn2_one_zero, toRingHom_whiskerLeft_w_wn2_inr]
  · change toRingHom (muLiftTwo ≫ (W ◁ pi₀)) (varWn 1) = toRingHom (pi₀ ≫ inr W W) (varWn 1)
    simp only [toRingHom_comp, RingHom.comp_apply, muLiftTwo, toRingHom_ofRingHom, liftWnHom_varWn,
      Fin.val_one, Nat.one_ne_zero, ↓reduceIte, map_mul]
    rw [var_w_wn2_one_one, toRingHom_whiskerLeft_w_wn2_inr, toRingHom_pi₀_varWn_one, map_zero,
      mul_zero]

private lemma muLiftTwo_pi₁ : muLiftTwo ≫ (W ◁ pi₁) = pi₁ ≫ lift := by
  have hi0 := toRingHom_whiskerLeft_w_wn2_zero pi₁
  have hinr : toRingHom (inr W W) (var W 0 0) = var (W ⊗ W) 1 0 := var_ww_one.symm
  apply hom_ext_wn; intro j; fin_cases j
  · change toRingHom (muLiftTwo ≫ (W ◁ pi₁)) (varWn 0) = toRingHom (pi₁ ≫ lift) (varWn 0)
    simp only [toRingHom_comp, RingHom.comp_apply, muLiftTwo, toRingHom_ofRingHom, liftWnHom_varWn,
      Fin.val_zero, ↓reduceIte]
    rw [var_w_wn2_one_zero, toRingHom_whiskerLeft_w_wn2_inr, toRingHom_pi₁_varWn_zero,
      map_zero, map_zero]
  · change toRingHom (muLiftTwo ≫ (W ◁ pi₁)) (varWn 1) = toRingHom (pi₁ ≫ lift) (varWn 1)
    simp only [toRingHom_comp, RingHom.comp_apply, muLiftTwo, toRingHom_ofRingHom, liftWnHom_varWn,
      Fin.val_one, Nat.one_ne_zero, ↓reduceIte, map_mul, hi0]
    rw [var_w_wn2_one_one, toRingHom_whiskerLeft_w_wn2_inr, toRingHom_pi₁_varWn_one, hinr,
      toRingHom_lift_var]

private lemma muLiftTwo_add : muLiftTwo ≫ (W ◁ add) = mu ≫ symm := by
  have hi0 := toRingHom_whiskerLeft_w_wn2_zero add
  have hinr : toRingHom (inr W W) (var W 0 0) = var (W ⊗ W) 1 0 := var_ww_one.symm
  apply hom_ext_wn; intro j; fin_cases j
  · change toRingHom (muLiftTwo ≫ (W ◁ add)) (varWn 0) = toRingHom (mu ≫ symm) (varWn 0)
    simp only [toRingHom_comp, RingHom.comp_apply, muLiftTwo, toRingHom_ofRingHom, liftWnHom_varWn,
      Fin.val_zero, ↓reduceIte]
    rw [var_w_wn2_one_zero, toRingHom_whiskerLeft_w_wn2_inr, toRingHom_add_varWn, hinr,
      toRingHom_mu_varWn_zero, toRingHom_symm_var_zero]
  · change toRingHom (muLiftTwo ≫ (W ◁ add)) (varWn 1) = toRingHom (mu ≫ symm) (varWn 1)
    simp only [toRingHom_comp, RingHom.comp_apply, muLiftTwo, toRingHom_ofRingHom, liftWnHom_varWn,
      Fin.val_one, Nat.one_ne_zero, ↓reduceIte, map_mul, hi0]
    rw [var_w_wn2_one_one, toRingHom_whiskerLeft_w_wn2_inr, toRingHom_add_varWn, hinr,
      toRingHom_mu_varWn_one, map_mul, toRingHom_symm_var_zero, toRingHom_symm_var_one, mul_comm]

private lemma whisker_inr_eq (g : Wₙ 2 ⟶ W) (X : WeilOne) :
    ((g ≫ inr W W) ▷ X) ≫ (α_ W W X).hom = (g ▷ X) ≫ zeroNat.app (W ⊗ X) := by
  rw [zeroNat_app_eq]
  apply tensor_hom_ext
  · simp only [Category.assoc, inl_whiskerRight_assoc, inr_inl_associator]
  · simp only [inr_whiskerRight_assoc, inr_associator]

private lemma hasWidePullback_weilOne (n : ℕ) (X : WeilOne) :
    HasWidePullback X (fun _ : Fin n ↦ W ⊗ X) (fun _ ↦ pNat.app X) :=
  ⟨⟨tangentWideCone n X, isLimitTangentWideCone n X⟩⟩

private lemma addNat_pNat (X : WeilOne) :
    addNat.app X ≫ pNat.app X = piZeroNat.app X ≫ pNat.app X := by
  rw [addNat_app, piZeroNat_app, pNat_app, ← Category.assoc, ← comp_whiskerRight,
    show add ≫ proj = pi₀ ≫ proj from isTerminalUnit.hom_ext _ _, comp_whiskerRight_assoc]

private lemma add_assoc_weilOne {Z X : WeilOne} (f g h : Z ⟶ W ⊗ X)
    (hfg : f ≫ pNat.app X = g ≫ pNat.app X) (hgh : g ≫ pNat.app X = h ≫ pNat.app X) :
    (isPullback_twoFunctor X).lift
        ((isPullback_twoFunctor X).lift f g hfg ≫ addNat.app X) h
        (by rw [Category.assoc, addNat_pNat, ← Category.assoc, IsPullback.lift_fst, hfg, hgh]) ≫
        addNat.app X =
      (isPullback_twoFunctor X).lift f
        ((isPullback_twoFunctor X).lift g h hgh ≫ addNat.app X)
        (by rw [Category.assoc, addNat_pNat, ← Category.assoc, IsPullback.lift_fst, hfg]) ≫
        addNat.app X := by
  let hc : WidePullbackCone (fun _ : Fin 3 ↦ pNat.app X) :=
    WidePullbackCone.mk (f ≫ pNat.app X) ![f, g, h] fun i ↦ by
      fin_cases i <;> [rfl; exact hfg.symm; exact (hfg.trans hgh).symm]
  let u : Z ⟶ Wₙ 3 ⊗ X := (isLimitTangentWideCone 3 X).lift hc
  have hu0 : u ≫ (coordProj 0 ▷ X) = f := (isLimitTangentWideCone 3 X).fac hc (some 0)
  have hu1 : u ≫ (coordProj 1 ▷ X) = g := (isLimitTangentWideCone 3 X).fac hc (some 1)
  have hu2 : u ≫ (coordProj 2 ▷ X) = h := (isLimitTangentWideCone 3 X).fac hc (some 2)
  have hfg' : (isPullback_twoFunctor X).lift f g hfg = u ≫ (projZeroOne ▷ X) := by
    apply (isPullback_twoFunctor X).hom_ext
    · rw [IsPullback.lift_fst, piZeroNat_app, Category.assoc, ← comp_whiskerRight,
        projZeroOne_pi₀, hu0]
    · rw [IsPullback.lift_snd, piOneNat_app, Category.assoc, ← comp_whiskerRight,
        projZeroOne_pi₁, hu1]
  have hgh' : (isPullback_twoFunctor X).lift g h hgh = u ≫ (projOneTwo ▷ X) := by
    apply (isPullback_twoFunctor X).hom_ext
    · rw [IsPullback.lift_fst, piZeroNat_app, Category.assoc, ← comp_whiskerRight,
        projOneTwo_pi₀, hu1]
    · rw [IsPullback.lift_snd, piOneNat_app, Category.assoc, ← comp_whiskerRight,
        projOneTwo_pi₁, hu2]
  have hwL : ((isPullback_twoFunctor X).lift f g hfg ≫ addNat.app X) ≫ pNat.app X =
      h ≫ pNat.app X := by
    rw [Category.assoc, addNat_pNat, ← Category.assoc, IsPullback.lift_fst, hfg, hgh]
  have hwR : f ≫ pNat.app X =
      ((isPullback_twoFunctor X).lift g h hgh ≫ addNat.app X) ≫ pNat.app X := by
    rw [Category.assoc, addNat_pNat, ← Category.assoc, IsPullback.lift_fst, hfg]
  have hL : (isPullback_twoFunctor X).lift
      ((isPullback_twoFunctor X).lift f g hfg ≫ addNat.app X) h hwL = u ≫ (addLeftThree ▷ X) := by
    apply (isPullback_twoFunctor X).hom_ext
    · rw [IsPullback.lift_fst, hfg', Category.assoc, addNat_app, ← comp_whiskerRight,
        Category.assoc, piZeroNat_app, ← comp_whiskerRight, addLeftThree_pi₀, comp_whiskerRight]
    · rw [IsPullback.lift_snd, Category.assoc, piOneNat_app, ← comp_whiskerRight,
        addLeftThree_pi₁, hu2]
  have hR : (isPullback_twoFunctor X).lift f
      ((isPullback_twoFunctor X).lift g h hgh ≫ addNat.app X) hwR = u ≫ (addRightThree ▷ X) := by
    apply (isPullback_twoFunctor X).hom_ext
    · rw [IsPullback.lift_fst, Category.assoc, piZeroNat_app, ← comp_whiskerRight,
        addRightThree_pi₀, hu0]
    · rw [IsPullback.lift_snd, hgh', Category.assoc, addNat_app, ← comp_whiskerRight,
        Category.assoc, piOneNat_app, ← comp_whiskerRight, addRightThree_pi₁, comp_whiskerRight]
  rw [hL, hR, Category.assoc, Category.assoc, addNat_app, ← comp_whiskerRight,
    ← comp_whiskerRight, addLeftThree_add]

private lemma c_yang_baxter_weilOne (X : WeilOne) :
    W ◁ cNat.app X ≫ cNat.app (W ⊗ X) ≫ W ◁ cNat.app X =
      cNat.app (W ⊗ X) ≫ W ◁ cNat.app X ≫ cNat.app (W ⊗ X) := by
  simp only [cNat_app, symm_def]
  dsimp only [Functor.comp_obj, tangentFunctor]
  apply tensor_hom_ext <;> [skip; apply tensor_hom_ext <;> [skip; apply tensor_hom_ext]] <;>
    simp only [Category.assoc, inl_whiskerLeft_assoc, inr_whiskerLeft_assoc,
      inl_whiskerRight_assoc, inr_whiskerRight_assoc, inl_inl_associator_assoc,
      inr_inl_associator_assoc, inr_associator_assoc, inl_inv_associator_assoc,
      inl_inr_inv_associator_assoc, inr_inr_inv_associator_assoc, inl_braiding_hom_assoc,
      inr_braiding_hom_assoc, inl_whiskerLeft, inr_whiskerLeft, inl_inl_associator,
      inr_inl_associator, inr_associator]

private lemma c_ℓ_weilOne (X : WeilOne) :
    (W ◁ ellNat.app X) ≫ cNat.app (W ⊗ X) ≫ (W ◁ cNat.app X) =
      cNat.app X ≫ ellNat.app (W ⊗ X) := by
  simp only [cNat_app, ellNat_app, symm_def]
  dsimp only [Functor.comp_obj, tangentFunctor]
  apply tensor_hom_ext <;> [skip; apply tensor_hom_ext]
  · simp only [Category.assoc, inl_whiskerLeft_assoc, inl_inv_associator_assoc,
      inl_whiskerRight_assoc, inl_braiding_hom_assoc, inr_inl_associator_assoc,
      inr_whiskerLeft, inr_whiskerRight_assoc, inr_associator]
  · apply hom_ext_W
    simp only [Category.assoc, inr_whiskerLeft_assoc, inl_whiskerRight_assoc,
      inl_inr_inv_associator_assoc, inr_braiding_hom_assoc, inl_inl_associator_assoc,
      toRingHom_comp, RingHom.comp_apply, toRingHom_lift_var]
    simp only [var_ww_zero, var_ww_one, map_mul, ← RingHom.comp_apply, ← toRingHom_comp]
    simp only [Category.assoc, inl_inl_associator_assoc, inl_inr_inv_associator_assoc,
      inr_inr_inv_associator_assoc, inr_whiskerRight_assoc, inr_whiskerLeft, inl_whiskerLeft,
      inr_braiding_hom_assoc, inl_whiskerRight_assoc, inl_inl_associator, inr_inl_associator,
      inr_associator]
  · simp only [Category.assoc, inr_whiskerLeft_assoc, inr_whiskerLeft, inr_whiskerRight_assoc,
      inr_associator_assoc, inr_associator, inr_inr_inv_associator_assoc]

private lemma ℓ_coassoc_weilOne (X : WeilOne) :
    ellNat.app X ≫ ellNat.app (W ⊗ X) = ellNat.app X ≫ (W ◁ ellNat.app X) := by
  simp only [ellNat_app]
  dsimp only [Functor.comp_obj, tangentFunctor]
  apply tensor_hom_ext
  · apply hom_ext_W
    simp only [Category.assoc, inl_whiskerRight_assoc, toRingHom_comp,
      RingHom.comp_apply, toRingHom_lift_var]
    simp only [var_ww_zero, var_ww_one, map_mul, ← RingHom.comp_apply, ← toRingHom_comp]
    simp only [Category.assoc, inl_inl_associator, inr_inl_associator, inl_whiskerRight,
      inr_whiskerRight, inl_whiskerLeft, inr_whiskerLeft, inl_whiskerRight_assoc]
    simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_lift_var, var_ww_zero, var_ww_one,
      map_mul]
    simp only [← RingHom.comp_apply, ← toRingHom_comp]
    simp only [Category.assoc, inl_inl_associator, inr_inl_associator, inr_associator]
    simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, toRingHom_inr_var]
    rw [mul_assoc]
  · simp only [Category.assoc, inr_whiskerLeft, inr_whiskerRight_assoc, inr_associator_assoc,
      inr_associator]

private lemma ℓ_proj_weilOne (X : WeilOne) :
    ellNat.app X ≫ (W ◁ pNat.app X) = pNat.app X ≫ zeroNat.app X := by
  rw [zeroNat_app_eq]
  apply tensor_hom_ext
  · apply hom_ext_W
    simp only [Functor.id_obj, Category.assoc, ellNat_app, inl_whiskerRight_assoc, pNat_app,
      leftUnitor_hom_eq, toRingHom_comp, RingHom.comp_apply, toRingHom_lift_var, map_mul]
    simp only [var_ww_zero, var_ww_one, ← RingHom.comp_apply, ← toRingHom_comp,
      Category.assoc, inl_inl_associator_assoc, inl_whiskerLeft, inr_inl_associator_assoc,
      inr_whiskerLeft, inl_whiskerRight_assoc]
    simp only [toRingHom_comp, RingHom.comp_apply, proj_def, toRingHom_terminalFrom_var,
      map_zero, mul_zero]
  · simp [ellNat_app, pNat_app, leftUnitor_hom_eq, inr_associator_assoc]

private lemma μ_lift_weilOne (X : WeilOne)
    (hp : IsPullback (tangentFunctor.map (piZeroNat.app X))
      (tangentFunctor.map (piOneNat.app X))
      (tangentFunctor.map (pNat.app X)) (tangentFunctor.map (pNat.app X)))
    (hw : (piZeroNat.app X ≫ zeroNat.app (tangentFunctor.obj X)) ≫
        tangentFunctor.map (pNat.app X) =
      (piOneNat.app X ≫ ellNat.app X) ≫ tangentFunctor.map (pNat.app X)) :
    hp.lift (piZeroNat.app X ≫ zeroNat.app (tangentFunctor.obj X))
        (piOneNat.app X ≫ ellNat.app X) hw ≫
        tangentFunctor.map (addNat.app X) =
      ((mu ≫ symm) ▷ X) ≫ (α_ W W X).hom := by
  have hlift : hp.lift (piZeroNat.app X ≫ zeroNat.app (tangentFunctor.obj X))
      (piOneNat.app X ≫ ellNat.app X) hw = (muLiftTwo ▷ X) ≫ (α_ W (Wₙ 2) X).hom := by
    apply hp.hom_ext
    · rw [hp.lift_fst, tangentFunctor_map, piZeroNat_app, associator_whisker_nat,
        muLiftTwo_pi₀, whisker_inr_eq]; rfl
    · rw [hp.lift_snd, tangentFunctor_map, piOneNat_app, associator_whisker_nat,
        muLiftTwo_pi₁, comp_whiskerRight_assoc, ellNat_app]
  rw [hlift, tangentFunctor_map, addNat_app, associator_whisker_nat, muLiftTwo_add]

/-- The canonical tangent category structure on `WeilOne`. -/
noncomputable instance instTangentCategory : TangentCategory WeilOne where
  T := tangentFunctor
  p := pNat
  zero := zeroNat
  T₂ := twoFunctor
  π₀ := piZeroNat
  π₁ := piOneNat
  isPullback_T₂ := isPullback_twoFunctor
  add := addNat
  ℓ := ellNat
  c := cNat
  hasWidePullback := by intro n X; exact hasWidePullback_weilOne n X
  preservesWidePullback := by
    intro n k X
    have h : WidePullbackShape.wideCospan X (fun _ : Fin n ↦ tangentFunctor.obj X)
        (fun _ ↦ pNat.app X) =
        WidePullbackShape.wideCospan X (fun _ : Fin n ↦ W ⊗ X) (fun _ ↦ pNat.app X) := rfl
    rw [h]
    exact preservesLimit_iter_wideCospan n k X
  zero_proj X := by
    rw [zeroNat_app, pNat_app, Category.assoc, ← Category.assoc (zero ▷ X),
      ← comp_whiskerRight, zero_proj, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    rfl
  add_proj X := by
    rw [addNat_app, pNat_app, piZeroNat_app, ← Category.assoc, ← comp_whiskerRight,
      ← Category.assoc, ← comp_whiskerRight]
    congr 2; exact isTerminalUnit.hom_ext _ _
  add_comm X := by
    have hswap : (isPullback_twoFunctor X).lift (piOneNat.app X) (piZeroNat.app X)
        (isPullback_twoFunctor X).w.symm = swapTwo ▷ X := by
      apply (isPullback_twoFunctor X).hom_ext
      · rw [IsPullback.lift_fst, piZeroNat_app, piOneNat_app, ← comp_whiskerRight, swapTwo_pi₀]
      · rw [IsPullback.lift_snd, piOneNat_app, piZeroNat_app, ← comp_whiskerRight, swapTwo_pi₁]
    rw [hswap, addNat_app, ← comp_whiskerRight, swapTwo_add]
  add_zero_id X := by
    have hinl : (isPullback_twoFunctor X).lift (𝟙 (tangentFunctor.obj X))
        (pNat.app X ≫ zeroNat.app X)
        (by rw [Category.id_comp, Category.assoc]
            simp only [pNat_app, zeroNat_app, Category.assoc, Iso.hom_inv_id_assoc]
            have hz : (proj ≫ zero) ≫ proj = proj := by
              rw [Category.assoc, zero_proj, Category.comp_id]
            simp only [← Category.assoc, ← comp_whiskerRight, hz]) =
        inlW₂ ▷ X := by
      apply (isPullback_twoFunctor X).hom_ext
      · rw [IsPullback.lift_fst, piZeroNat_app, ← comp_whiskerRight, inlW₂_pi₀, id_whiskerRight]
        rfl
      · rw [IsPullback.lift_snd, piOneNat_app, ← comp_whiskerRight, inlW₂_pi₁]
        simp only [pNat_app, zeroNat_app, Category.assoc, Iso.hom_inv_id_assoc,
          ← comp_whiskerRight]
    rw [hinl, addNat_app, ← comp_whiskerRight, inlW₂_add, id_whiskerRight]; rfl
  add_assoc := by intro Z X f g h hfg hgh; exact add_assoc_weilOne f g h hfg hgh
  c_c X := by
    dsimp only [Functor.comp_obj, tangentFunctor]
    rw [cNat_app, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc (symm ▷ X), ← comp_whiskerRight, symm_symm, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  c_yang_baxter := by intro X; exact c_yang_baxter_weilOne X
  c_proj X := by
    rw [cNat_app, pNat_app, tangentFunctor_map]
    change ((α_ W W X).inv ≫ (symm ▷ X) ≫ (α_ W W X).hom) ≫
        (W ◁ ((proj ▷ X) ≫ (λ_ X).hom)) =
      (proj ▷ (W ⊗ X)) ≫ (λ_ (W ⊗ X)).hom
    rw [Category.assoc, Category.assoc, ← comm_symm_proj_whisker]
    have hW : (proj ▷ W) ≫ (λ_ W).hom = proj ▷ W := by
      rw [leftUnitor_hom_eq]; exact Category.comp_id _
    have hWX : (proj ▷ (W ⊗ X)) ≫ (λ_ (W ⊗ X)).hom = proj ▷ (W ⊗ X) := by
      rw [leftUnitor_hom_eq]; exact Category.comp_id _
    rw [hW, hWX]
    apply tensor_hom_ext <;> [skip; apply tensor_hom_ext]
    · simp only [inl_inv_associator_assoc, inl_whiskerRight_assoc, inl_whiskerRight]
      congr 1; exact isInitialUnit.hom_ext _ _
    · simp only [inl_inr_inv_associator_assoc, inr_whiskerRight_assoc, inr_W₀,
        Category.id_comp, inl_whiskerRight, inr_whiskerRight, Category.comp_id]
    · simp only [inr_inr_inv_associator_assoc, inr_whiskerRight, inr_W₀, Category.comp_id]
  zero_c X := by
    rw [tangentFunctor_map, zeroNat_app_eq, zeroNat_app_eq, cNat_app, symm_def]
    change inr W (W ⊗ X) ≫ (α_ W W X).inv ≫ ((β_ W W).hom ▷ X) ≫ (α_ W W X).hom =
      W ◁ inr W X
    apply tensor_hom_ext
    · simp [inl_inr_inv_associator_assoc, inl_inl_associator]
    · simp [inr_inr_inv_associator_assoc, inr_associator]
  add_c X := by
    have h0 : tangentFunctor.map (piZeroNat.app X) ≫ cNat.app X =
        flipTwo X ≫ piZeroNat.app (W ⊗ X) := by
      rw [tangentFunctor_map, piZeroNat_app, piZeroNat_app, flipTwo_comp]
    have h1 : tangentFunctor.map (piOneNat.app X) ≫ cNat.app X =
        flipTwo X ≫ piOneNat.app (W ⊗ X) := by
      rw [tangentFunctor_map, piOneNat_app, piOneNat_app, flipTwo_comp]
    have hcomm : (tangentFunctor.map (piZeroNat.app X) ≫ cNat.app X) ≫ pNat.app (W ⊗ X) =
        (tangentFunctor.map (piOneNat.app X) ≫ cNat.app X) ≫ pNat.app (W ⊗ X) := by
      rw [h0, h1, Category.assoc, Category.assoc, (isPullback_twoFunctor (W ⊗ X)).w]
    have hlift : (isPullback_twoFunctor (W ⊗ X)).lift
        (tangentFunctor.map (piZeroNat.app X) ≫ cNat.app X)
        (tangentFunctor.map (piOneNat.app X) ≫ cNat.app X) hcomm = flipTwo X := by
      apply (isPullback_twoFunctor (W ⊗ X)).hom_ext
      · rw [IsPullback.lift_fst, h0]
      · rw [IsPullback.lift_snd, h1]
    rw [hlift, tangentFunctor_map, addNat_app, addNat_app]
    dsimp only [Functor.comp_obj, tangentFunctor]
    exact (flipTwo_comp X add).symm
  ℓ_proj := by intro X; exact ℓ_proj_weilOne X
  zero_ℓ X := by
    simp only [Functor.id_obj, tangentFunctor_map, zeroNat_app_eq, ellNat_app,
      inr_whiskerRight_assoc, inr_associator, inr_whiskerLeft]; rfl
  add_ℓ X := by
    dsimp only
    have : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 WeilOne).obj X)
        (fun _ : Fin 2 ↦ tangentFunctor.obj X) (fun _ ↦ pNat.app X))
        (iter tangentFunctor 1) := preservesLimit_iter_wideCospan 2 1 X
    have hcomm : (piZeroNat.app X ≫ ellNat.app X) ≫ tangentFunctor.map (pNat.app X) =
        (piOneNat.app X ≫ ellNat.app X) ≫ tangentFunctor.map (pNat.app X) := by
      rw [tangentFunctor_map, Category.assoc, ℓ_proj_weilOne, ← Category.assoc,
        (isPullback_twoFunctor X).w, Category.assoc, ← ℓ_proj_weilOne, Category.assoc]
    have hlift : (@isPullback_map_of_preservesWidePullback _ _ _ _ tangentFunctor _ _ _ _ _ _
        (isPullback_twoFunctor X) (preservesLimit_of_natIso _ (iterOneIso tangentFunctor))).lift
        (piZeroNat.app X ≫ ellNat.app X) (piOneNat.app X ≫ ellNat.app X) hcomm =
        (liftTwo ▷ X) ≫ (α_ W (Wₙ 2) X).hom := by
      apply (@isPullback_map_of_preservesWidePullback _ _ _ _ tangentFunctor _ _ _ _ _ _
        (isPullback_twoFunctor X) (preservesLimit_of_natIso _ (iterOneIso tangentFunctor))).hom_ext
      · rw [IsPullback.lift_fst, tangentFunctor_map, piZeroNat_app, associator_whisker_nat,
          liftTwo_comp_whiskerLeft _ (Or.inl toRingHom_pi₀_varWn_zero)
            (Or.inr toRingHom_pi₀_varWn_one), comp_whiskerRight_assoc, ellNat_app]
      · rw [IsPullback.lift_snd, tangentFunctor_map, piOneNat_app, associator_whisker_nat,
          liftTwo_comp_whiskerLeft _ (Or.inr toRingHom_pi₁_varWn_zero)
            (Or.inl toRingHom_pi₁_varWn_one), comp_whiskerRight_assoc, ellNat_app]
    rw [hlift, tangentFunctor_map, addNat_app, associator_whisker_nat,
      liftTwo_comp_whiskerLeft _ (Or.inl (toRingHom_add_varWn 0)) (Or.inl (toRingHom_add_varWn 1)),
      comp_whiskerRight_assoc, ellNat_app]
  ℓ_coassoc := by intro X; exact ℓ_coassoc_weilOne X
  ℓ_c X := by
    rw [ellNat_app, cNat_app, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      ← comp_whiskerRight, lift_symm]
  c_ℓ := by intro X; exact c_ℓ_weilOne X
  isPullback_μ k X := by
    dsimp only
    have : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 WeilOne).obj X)
        (fun _ : Fin 2 ↦ tangentFunctor.obj X) (fun _ ↦ pNat.app X))
        (iter tangentFunctor 1) := preservesLimit_iter_wideCospan 2 1 X
    have hcomm : (piZeroNat.app X ≫ zeroNat.app (tangentFunctor.obj X)) ≫
        tangentFunctor.map (pNat.app X) =
        (piOneNat.app X ≫ ellNat.app X) ≫ tangentFunctor.map (pNat.app X) := by
      simp only [Category.assoc, ← zeroNat.naturality, Functor.id_map, Functor.id_obj]
      rw [← Category.assoc, (isPullback_twoFunctor X).w, Category.assoc, tangentFunctor_map,
        ← ℓ_proj_weilOne]
    rw [μ_lift_weilOne X _ hcomm]
    exact isPullback_muNat_iter k X

/-- Tangent endofunctor of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_T : (TangentCategory.T (C := WeilOne)) = tangentFunctor := rfl

/-- Bundle projection of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_p : (TangentCategory.p (C := WeilOne)) = pNat := rfl

/-- Zero section of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_zero : (TangentCategory.zero (C := WeilOne)) = zeroNat := rfl

/-- Pullback endofunctor of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_T₂ : (TangentCategory.T₂ (C := WeilOne)) = twoFunctor := rfl

/-- First pullback projection of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_π₀ : (TangentCategory.π₀ (C := WeilOne)) = piZeroNat := rfl

/-- Second pullback projection of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_π₁ : (TangentCategory.π₁ (C := WeilOne)) = piOneNat := rfl

/-- Fiberwise addition of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_add : (TangentCategory.add (C := WeilOne)) = addNat := rfl

/-- Vertical lift of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_ℓ : (TangentCategory.ℓ (C := WeilOne)) = ellNat := rfl

/-- Canonical flip of `instTangentCategory`. -/
@[simp] theorem instTangentCategory_c : (TangentCategory.c (C := WeilOne)) = cNat := rfl

/-- Explicit formula for `TangentCategory.μ X` in `WeilOne`. -/
@[simp] theorem μ_eq (X : WeilOne) :
    TangentCategory.μ X = ((mu ≫ symm) ▷ X) ≫ (α_ W W X).hom := by
  rw [TangentCategory.μ_def]
  exact μ_lift_weilOne X _ (TangentCategory.μ_lift_cond X)

/-- Alternative formula for `TangentCategory.μ X` factored through `cNat.app X`. -/
theorem μ_eq_comp_c (X : WeilOne) :
    TangentCategory.μ X = (mu ▷ X) ≫ (α_ W W X).hom ≫ cNat.app X := by
  rw [μ_eq, comp_whiskerRight_assoc, cNat_app, Iso.hom_inv_id_assoc]

end TangentCategoryInstance

end WeilOne

end Algebra
