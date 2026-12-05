/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.AdditiveBundle
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Tangent Categories and Cartesian Tangent Categories

This module formalizes **tangent categories** (**TC.1**–**TC.3**) and **Cartesian tangent
categories** following Rosický (1984) and Cockett–Cruttwell (2014), using diagrammatic
composition order `≫` and `PaperLib.CategoryTheory.Functor.iter`.

## Main declarations

* `CategoryTheory.isPullback_map_of_preservesWidePullback`: bridge from preserving wide pullbacks
  indexed by `Fin 2` to preserving binary self-pullback squares.
* `CategoryTheory.TangentCategory`: tangent category structure `(T, p, zero, T₂, π₀, π₁, add,
  ℓ, c)` with finite-pullback preservation (`preservesWidePullback`) and universal lift
  `isPullback_μ`.
* `CategoryTheory.TangentCategory.additiveBundle`,
  `CategoryTheory.TangentCategory.appliedAdditiveBundle`,
  `CategoryTheory.TangentCategory.cBundleIso`, `CategoryTheory.TangentCategory.ellBundleHom`,
  `CategoryTheory.TangentCategory.μ`: additive bundle packaging of `T` and `T(p)`, flip
  isomorphism `c`, vertical lift bundle map `ℓ`, and universal lift morphism `μ`.
* `CategoryTheory.CartesianTangentCategory`: Cartesian tangent categories and product comparison
  compatibility (`isIso_prodComparison_T₂`, `preservesFiniteProducts_T₂`, `p_prodComparison`,
  `zero_prodComparison`, `ℓ_prodComparison`, `c_prodComparison`, `add_prodComparison`).

## References

* J. Rosický, *Abstract tangent functors*, Diagrammes 12 (1984), JR1–JR11.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
-/

public section

universe v v₁ v₂ u u₁ u₂

namespace CategoryTheory

open Limits hiding prodComparison prodComparison_fst prodComparison_snd
  prodComparison_fst_assoc prodComparison_snd_assoc terminalComparison
open PaperLib.CategoryTheory.Functor (iter iterOneIso)

section WidePullbackBridge
private def finTwoEquivWalkingPair : Fin 2 ≃ WalkingPair where
  toFun | ⟨0, _⟩ => .left | ⟨1, _⟩ => .right
  invFun | .left => 0 | .right => 1
  left_inv | ⟨0, _⟩ | ⟨1, _⟩ => rfl | ⟨_ + 2, h⟩ => absurd h (by omega)
  right_inv | .left | .right => rfl

/-- If a functor `F : C ⥤ D` preserves the wide pullback of `Fin 2` copies of `p : Y ⟶ X`,
then it preserves any pullback square of `p` along itself. -/
theorem isPullback_map_of_preservesWidePullback {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) {P X Y : C} {π₀ π₁ : P ⟶ Y} {p : Y ⟶ X}
    (h : IsPullback π₀ π₁ p p)
    [PreservesLimit (WidePullbackShape.wideCospan X (fun _ : Fin 2 ↦ Y) (fun _ ↦ p)) F] :
    IsPullback (F.map π₀) (F.map π₁) (F.map p) (F.map p) := by
  let e : WidePullbackShape (Fin 2) ≌ WalkingCospan :=
    WidePullbackShape.equivalenceOfEquiv WalkingPair finTwoEquivWalkingPair
  have hdiag : WidePullbackShape.wideCospan X (fun _ : Fin 2 ↦ Y) (fun _ ↦ p) ≅
      e.functor ⋙ cospan p p := WidePullbackShape.functorExt (Iso.refl X)
    (fun | ⟨0, _⟩ | ⟨1, _⟩ => Iso.refl Y | ⟨_ + 2, h⟩ => absurd h (by omega))
    (fun | ⟨0, _⟩ | ⟨1, _⟩ => by dsimp [e, finTwoEquivWalkingPair]; simp
         | ⟨_ + 2, h⟩ => absurd h (by omega))
  have := preservesLimit_of_iso_diagram F hdiag
  have : PreservesLimit (cospan p p) F := ⟨fun {c} hc ↦
    ⟨IsLimit.ofWhiskerEquivalence e (isLimitOfPreserves F (hc.whiskerEquivalence e))⟩⟩
  exact h.map F
end WidePullbackBridge

/-- A *tangent category* `(C, T, p, zero, T₂, π₀, π₁, add, ℓ, c)` satisfying **TC.1**–**TC.3**. -/
class TangentCategory (C : Type u) [Category.{v} C] where
  /-- The tangent endofunctor `T : C ⥤ C`. -/
  T : C ⥤ C
  /-- The bundle projection natural transformation `p : T ⟶ 𝟭 C`. -/
  p : T ⟶ 𝟭 C
  /-- The zero section natural transformation `zero : 𝟭 C ⟶ T`. -/
  zero : 𝟭 C ⟶ T
  /-- The pullback endofunctor `T₂ : C ⥤ C` of `p` along itself. -/
  T₂ : C ⥤ C
  /-- The first projection `π₀ : T₂ ⟶ T`. -/
  π₀ : T₂ ⟶ T
  /-- The second projection `π₁ : T₂ ⟶ T`. -/
  π₁ : T₂ ⟶ T
  /-- Witness that `(T₂ X, π₀ X, π₁ X)` is a pullback of `p X` along itself. -/
  isPullback_T₂ : ∀ X : C, IsPullback (π₀.app X) (π₁.app X) (p.app X) (p.app X)
  /-- The fiberwise addition natural transformation `add : T₂ ⟶ T`. -/
  add : T₂ ⟶ T
  /-- The vertical lift natural transformation `ℓ : T ⟶ T ⋙ T`. -/
  ℓ : T ⟶ T ⋙ T
  /-- The canonical flip natural transformation `c : T ⋙ T ⟶ T ⋙ T`. -/
  c : T ⋙ T ⟶ T ⋙ T
  /-- Existence of `n`-fold fibered tangent pullbacks `T_n`. -/
  hasWidePullback :
    ∀ (n : ℕ) (X : C), HasWidePullback X (fun _ : Fin n ↦ T.obj X) (fun _ ↦ p.app X)
  /-- Every iterate `iter T k` preserves the `n`-fold tangent pullbacks. -/
  preservesWidePullback : ∀ (n k : ℕ) (X : C), PreservesLimit
    (WidePullbackShape.wideCospan X (fun _ : Fin n ↦ T.obj X) (fun _ ↦ p.app X)) (iter T k)
  /-- `zero` is a section of `p`. -/
  zero_proj : ∀ X : C, zero.app X ≫ p.app X = 𝟙 X
  /-- Fiberwise addition commutes with `p`. -/
  add_proj : ∀ X : C, add.app X ≫ p.app X = π₀.app X ≫ p.app X
  /-- Commutativity of fiberwise addition. -/
  add_comm : ∀ X : C,
    (isPullback_T₂ X).lift (π₁.app X) (π₀.app X) (isPullback_T₂ X).w.symm ≫ add.app X = add.app X
  /-- Right unit law for fiberwise addition. -/
  add_zero_id : ∀ X : C,
    (isPullback_T₂ X).lift (𝟙 (T.obj X)) (p.app X ≫ zero.app X) (by simp [zero_proj]) ≫
      add.app X = 𝟙 (T.obj X)
  /-- Associativity of fiberwise addition on generalized elements. -/
  add_assoc : ∀ {W X : C} (f g h : W ⟶ T.obj X) (hfg : f ≫ p.app X = g ≫ p.app X)
    (hgh : g ≫ p.app X = h ≫ p.app X),
    (isPullback_T₂ X).lift ((isPullback_T₂ X).lift f g hfg ≫ add.app X) h
        (by rw [Category.assoc, add_proj, IsPullback.lift_fst_assoc, hfg, hgh]) ≫ add.app X =
      (isPullback_T₂ X).lift f ((isPullback_T₂ X).lift g h hgh ≫ add.app X)
        (by rw [Category.assoc, add_proj, IsPullback.lift_fst_assoc, hfg]) ≫ add.app X
  /-- `c` is an involution. -/
  c_c : ∀ X : C, c.app X ≫ c.app X = 𝟙 (T.obj (T.obj X))
  /-- Yang–Baxter coherence identity for `c`. -/
  c_yang_baxter : ∀ X : C, T.map (c.app X) ≫ c.app (T.obj X) ≫ T.map (c.app X) =
    c.app (T.obj X) ≫ T.map (c.app X) ≫ c.app (T.obj X)
  /-- `c` intertwines `T(p)` and `p_T`. -/
  c_proj : ∀ X : C, c.app X ≫ T.map (p.app X) = p.app (T.obj X)
  /-- `c` commutes with `zero`. -/
  zero_c : ∀ X : C, zero.app (T.obj X) ≫ c.app X = T.map (zero.app X)
  /-- `c` is additive over the two bundle structures on `T(T X)`. -/
  add_c : ∀ X : C, T.map (add.app X) ≫ c.app X =
    (isPullback_T₂ (T.obj X)).lift (T.map (π₀.app X) ≫ c.app X) (T.map (π₁.app X) ≫ c.app X)
      (by have hc : c.app X ≫ p.app (T.obj X) = T.map (p.app X) := by
            simpa [← Category.assoc, c_c] using (congrArg (c.app X ≫ ·) (c_proj X)).symm
          rw [Category.assoc, hc, ← T.map_comp, (isPullback_T₂ X).w, T.map_comp, ← hc,
            Category.assoc]) ≫ add.app (T.obj X)
  /-- `ℓ` projects along `T(p)` to `p ≫ zero`. -/
  ℓ_proj : ∀ X : C, ℓ.app X ≫ T.map (p.app X) = p.app X ≫ zero.app X
  /-- `ℓ` preserves the zero section. -/
  zero_ℓ : ∀ X : C, zero.app X ≫ ℓ.app X = zero.app X ≫ T.map (zero.app X)
  /-- `ℓ` is a bundle morphism with respect to addition. -/
  add_ℓ : ∀ X : C,
    have : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 C).obj X) (fun _ : Fin 2 ↦ T.obj X)
        (fun _ ↦ p.app X)) (iter T 1) := preservesWidePullback 2 1 X
    add.app X ≫ ℓ.app X =
      (@isPullback_map_of_preservesWidePullback _ _ _ _ T _ _ _ _ _ _ (isPullback_T₂ X)
        (preservesLimit_of_natIso _ (iterOneIso T))).lift (π₀.app X ≫ ℓ.app X)
        (π₁.app X ≫ ℓ.app X) (by rw [Category.assoc, ℓ_proj, ← Category.assoc,
          (isPullback_T₂ X).w, Category.assoc, ← ℓ_proj, Category.assoc]) ≫ T.map (add.app X)
  /-- Coassociativity of the vertical lift `ℓ`. -/
  ℓ_coassoc : ∀ X : C, ℓ.app X ≫ ℓ.app (T.obj X) = ℓ.app X ≫ T.map (ℓ.app X)
  /-- Symmetry of `ℓ` under `c`. -/
  ℓ_c : ∀ X : C, ℓ.app X ≫ c.app X = ℓ.app X
  /-- Coherence between `c` and `ℓ` (**TC.2**):
  `T.map (ℓ.app X) ≫ c.app (T.obj X) ≫ T.map (c.app X) = c.app X ≫ ℓ.app (T.obj X)`. -/
  c_ℓ : ∀ X : C,
    T.map (ℓ.app X) ≫ c.app (T.obj X) ≫ T.map (c.app X) = c.app X ≫ ℓ.app (T.obj X)
  /-- Universal lift axiom (**TC.3**): `μ X` forms a pullback preserved by all `iter T k`. -/
  isPullback_μ : ∀ (k : ℕ) (X : C),
    have : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 C).obj X) (fun _ : Fin 2 ↦ T.obj X)
        (fun _ ↦ p.app X)) (iter T 1) := preservesWidePullback 2 1 X
    IsPullback ((iter T k).map ((@isPullback_map_of_preservesWidePullback _ _ _ _ T _ _ _ _ _ _
        (isPullback_T₂ X) (preservesLimit_of_natIso _ (iterOneIso T))).lift
        (π₀.app X ≫ zero.app (T.obj X)) (π₁.app X ≫ ℓ.app X)
        (by simp only [Category.assoc, ← zero.naturality, Functor.id_map, Functor.id_obj]
            rw [← Category.assoc, (isPullback_T₂ X).w, Category.assoc, ← ℓ_proj]) ≫
        T.map (add.app X)))
      ((iter T k).map (π₀.app X ≫ p.app X))
      ((iter T k).map (T.map (p.app X))) ((iter T k).map (zero.app X))

namespace TangentCategory

attribute [instance] hasWidePullback preservesWidePullback
attribute [reassoc (attr := simp)] zero_proj c_c
attribute [reassoc] add_proj c_proj zero_c ℓ_proj zero_ℓ ℓ_c c_ℓ

section BasicAPI
variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- `add.app X ≫ p.app X` also equals `π₁.app X ≫ p.app X`. -/
@[reassoc] theorem add_proj_snd (X : C) :
    (add (C := C)).app X ≫ p.app X = π₁.app X ≫ p.app X := (add_proj X).trans (isPullback_T₂ X).w

/-- Every iterate `iter T k` preserves the pullback square `isPullback_T₂ X`. -/
theorem preserves_T₂ (k : ℕ) (X : C) :
    IsPullback ((iter T k).map ((π₀ (C := C)).app X)) ((iter T k).map (π₁.app X))
      ((iter T k).map (p.app X)) ((iter T k).map (p.app X)) :=
  @isPullback_map_of_preservesWidePullback _ _ _ _ (iter T k) _ _ _ _ _ _
    (isPullback_T₂ X) (preservesWidePullback 2 k X)

/-- The tangent functor `T` preserves the pullback square `isPullback_T₂ X`. -/
theorem preserves_T₂_one (X : C) :
    IsPullback (T.map ((π₀ (C := C)).app X)) (T.map (π₁.app X))
      (T.map (p.app X)) (T.map (p.app X)) :=
  have : PreservesLimit (WidePullbackShape.wideCospan ((𝟭 C).obj X) (fun _ : Fin 2 ↦ T.obj X)
      (fun _ ↦ p.app X)) (iter T 1) := preservesWidePullback 2 1 X
  @isPullback_map_of_preservesWidePullback _ _ _ _ T _ _ _ _ _ _ (isPullback_T₂ X)
    (preservesLimit_of_natIso _ (iterOneIso T))

/-- `T₂.map f` coincides with the pullback lift of `π₀.app X ≫ T.map f` and
`π₁.app X ≫ T.map f`. -/
theorem T₂_map_eq {X Y : C} (f : X ⟶ Y) :
    (T₂ (C := C)).map f = (isPullback_T₂ Y).lift (π₀.app X ≫ T.map f) (π₁.app X ≫ T.map f)
      (by rw [Category.assoc, p.naturality, ← Category.assoc, (isPullback_T₂ X).w,
        Category.assoc, ← p.naturality, Category.assoc]) := by
  apply (isPullback_T₂ Y).hom_ext <;> simp

/-- `c.app X` swaps the two bundle projections: `c.app X ≫ p.app (T.obj X) = T.map (p.app X)`. -/
@[reassoc] theorem c_proj_snd (X : C) :
    (c (C := C)).app X ≫ p.app (T.obj X) = T.map (p.app X) := by
  simpa [← Category.assoc, c_c] using (congrArg (c.app X ≫ ·) (c_proj X)).symm

/-- Applying `c.app X` on the right to `T.map (zero.app X)` gives `zero.app (T.obj X)`. -/
@[reassoc] theorem map_zero_c (X : C) :
    T.map ((zero (C := C)).app X) ≫ c.app X = zero.app (T.obj X) := by
  rw [← zero_c X, Category.assoc, c_c X, Category.comp_id]

/-- Projecting `ℓ.app X` along `p.app (T.obj X)` yields `p.app X ≫ zero.app X`. -/
@[reassoc] theorem ℓ_proj_fst (X : C) :
    (ℓ (C := C)).app X ≫ p.app (T.obj X) = p.app X ≫ zero.app X := by
  rw [← ℓ_c X, Category.assoc, c_proj_snd X, ℓ_proj X]

/-- Conjugated coherence between `c` and `ℓ`:
`c.app X ≫ T.map (ℓ.app X) ≫ c.app (T.obj X) = ℓ.app (T.obj X) ≫ T.map (c.app X)`. -/
@[reassoc] theorem c_ℓ_conj (X : C) :
    (c (C := C)).app X ≫ T.map (ℓ.app X) ≫ c.app (T.obj X) =
      ℓ.app (T.obj X) ≫ T.map (c.app X) := by
  have h := congrArg (fun f ↦ c.app X ≫ f ≫ T.map (c.app X)) (c_ℓ X)
  simpa [Category.assoc, ← T.map_comp, c_c] using h

/-- `zero.app X ≫ ℓ.app X` equals `zero.app X ≫ zero.app (T.obj X)` by naturality of `zero`. -/
@[reassoc] theorem zero_ℓ_eq (X : C) :
    (zero (C := C)).app X ≫ ℓ.app X = zero.app X ≫ zero.app (T.obj X) := by
  rw [zero_ℓ X, ← zero.naturality]; rfl

/-- Additivity of `ℓ.app X` formulated using `preserves_T₂_one X`. -/
theorem add_ℓ_eq (X : C) :
    (add (C := C)).app X ≫ ℓ.app X =
      (preserves_T₂_one X).lift (π₀.app X ≫ ℓ.app X) (π₁.app X ≫ ℓ.app X)
        (by rw [Category.assoc, ℓ_proj, ← Category.assoc, (isPullback_T₂ X).w,
          Category.assoc, ← ℓ_proj, Category.assoc]) ≫ T.map (add.app X) := add_ℓ X

/-- The tangent bundle of `X : C` packaged as an `AdditiveBundle C`. -/
@[expose] noncomputable def additiveBundle (X : C) : AdditiveBundle C where
  total := T.obj X
  base := X
  proj := p.app X
  zero := zero.app X
  two := T₂.obj X
  fst := π₀.app X
  snd := π₁.app X
  isPullback := isPullback_T₂ X
  add := add.app X
  zero_proj := zero_proj X
  add_proj := add_proj X
  add_comm := add_comm X
  add_zero_id := add_zero_id X
  add_assoc := add_assoc

theorem additiveBundle_def (X : C) :
    additiveBundle X =
      { total := T.obj X, base := X, proj := p.app X, zero := zero.app X, two := T₂.obj X,
        fst := π₀.app X, snd := π₁.app X, isPullback := isPullback_T₂ X, add := add.app X,
        zero_proj := zero_proj X, add_proj := add_proj X, add_comm := add_comm X,
        add_zero_id := add_zero_id X, add_assoc := add_assoc } := rfl

@[simp] theorem additiveBundle_total (X : C) : (additiveBundle X).total = T.obj X := rfl

@[simp] theorem additiveBundle_base (X : C) : (additiveBundle X).base = X := rfl

@[simp] theorem additiveBundle_proj (X : C) : (additiveBundle X).proj = p.app X := rfl

@[simp] theorem additiveBundle_zero (X : C) : (additiveBundle X).zero = zero.app X := rfl

@[simp] theorem additiveBundle_two (X : C) : (additiveBundle X).two = T₂.obj X := rfl

@[simp] theorem additiveBundle_fst (X : C) : (additiveBundle X).fst = π₀.app X := rfl

@[simp] theorem additiveBundle_snd (X : C) : (additiveBundle X).snd = π₁.app X := rfl

@[simp] theorem additiveBundle_add (X : C) : (additiveBundle X).add = add.app X := rfl

/-- The `T`-applied tangent bundle `T(p.app X) : T(T X) ⟶ T X` packaged as an
`AdditiveBundle C`. -/
@[expose] noncomputable def appliedAdditiveBundle (X : C) : AdditiveBundle C where
  total := T.obj (T.obj X)
  base := T.obj X
  proj := T.map (p.app X)
  zero := T.map (zero.app X)
  two := T.obj (T₂.obj X)
  fst := T.map (π₀.app X)
  snd := T.map (π₁.app X)
  isPullback := preserves_T₂_one X
  add := T.map (add.app X)
  zero_proj := by rw [← T.map_comp, zero_proj, T.map_id]
  add_proj := by rw [← T.map_comp, add_proj, T.map_comp]
  add_comm := by
    have hl : (preserves_T₂_one X).lift (T.map (π₁.app X)) (T.map (π₀.app X))
        (preserves_T₂_one X).w.symm =
        T.map ((isPullback_T₂ X).lift (π₁.app X) (π₀.app X) (isPullback_T₂ X).w.symm) := by
      apply (preserves_T₂_one X).hom_ext <;>
        simp only [IsPullback.lift_fst, IsPullback.lift_snd, (preserves_T₂_one X).lift_fst,
          (preserves_T₂_one X).lift_snd, ← T.map_comp]
    rw [hl, ← T.map_comp, add_comm]
  add_zero_id := by
    have hl : (preserves_T₂_one X).lift (𝟙 (T.obj (T.obj X)))
        (T.map (p.app X) ≫ T.map (zero.app X))
        (by rw [Category.id_comp, Category.assoc, ← T.map_comp]; simp) =
        T.map ((isPullback_T₂ X).lift (𝟙 (T.obj X)) (p.app X ≫ zero.app X) (by simp)) := by
      apply (preserves_T₂_one X).hom_ext <;>
        simp only [IsPullback.lift_fst, IsPullback.lift_snd, (preserves_T₂_one X).lift_fst,
          (preserves_T₂_one X).lift_snd, ← T.map_comp];
        simp
    rw [hl, ← T.map_comp, add_zero_id, T.map_id]
  add_assoc := fun {W} f g h hfg hgh ↦ by
    have hc (u : W ⟶ T.obj (T.obj X)) :
        (u ≫ c.app X) ≫ p.app (T.obj X) = u ≫ T.map (p.app X) := by
      rw [Category.assoc, c_proj_snd]
    have hc_lift (u v : W ⟶ T.obj (T.obj X)) (huv : u ≫ T.map (p.app X) = v ≫ T.map (p.app X)) :
        ((preserves_T₂_one X).lift u v huv ≫ T.map (add.app X)) ≫ c.app X =
          (isPullback_T₂ (T.obj X)).lift (u ≫ c.app X) (v ≫ c.app X) (by rw [hc, hc, huv]) ≫
            add.app (T.obj X) := by
      rw [Category.assoc, add_c, ← Category.assoc]
      congr 1; apply (isPullback_T₂ (T.obj X)).hom_ext <;> simp
    have hcancel {u v : W ⟶ T.obj (T.obj X)} (huv : u ≫ c.app X = v ≫ c.app X) : u = v := by
      simpa [Category.assoc, c_c] using congrArg (· ≫ c.app X) huv
    apply hcancel; refine (hc_lift _ h _).trans (Eq.trans ?_ (hc_lift f _ _).symm)
    refine Eq.trans ?_ ((add_assoc (f ≫ c.app X) (g ≫ c.app X) (h ≫ c.app X)
      (by rw [hc, hc, hfg]) (by rw [hc, hc, hgh])).trans ?_) <;>
      (congr 1; apply (isPullback_T₂ (T.obj X)).hom_ext <;> simp [hc_lift])

theorem appliedAdditiveBundle_def (X : C) :
    appliedAdditiveBundle X =
      { total := T.obj (T.obj X), base := T.obj X, proj := T.map (p.app X),
        zero := T.map (zero.app X), two := T.obj (T₂.obj X), fst := T.map (π₀.app X),
        snd := T.map (π₁.app X), isPullback := preserves_T₂_one X, add := T.map (add.app X),
        zero_proj := (appliedAdditiveBundle X).zero_proj,
        add_proj := (appliedAdditiveBundle X).add_proj,
        add_comm := (appliedAdditiveBundle X).add_comm,
        add_zero_id := (appliedAdditiveBundle X).add_zero_id,
        add_assoc := (appliedAdditiveBundle X).add_assoc } := rfl

@[simp] theorem appliedAdditiveBundle_total (X : C) :
    (appliedAdditiveBundle X).total = T.obj (T.obj X) := rfl

@[simp] theorem appliedAdditiveBundle_base (X : C) :
    (appliedAdditiveBundle X).base = T.obj X := rfl

@[simp] theorem appliedAdditiveBundle_proj (X : C) :
    (appliedAdditiveBundle X).proj = T.map (p.app X) := rfl

@[simp] theorem appliedAdditiveBundle_zero (X : C) :
    (appliedAdditiveBundle X).zero = T.map (zero.app X) := rfl

@[simp] theorem appliedAdditiveBundle_two (X : C) :
    (appliedAdditiveBundle X).two = T.obj (T₂.obj X) := rfl

@[simp] theorem appliedAdditiveBundle_fst (X : C) :
    (appliedAdditiveBundle X).fst = T.map (π₀.app X) := rfl

@[simp] theorem appliedAdditiveBundle_snd (X : C) :
    (appliedAdditiveBundle X).snd = T.map (π₁.app X) := rfl

@[simp] theorem appliedAdditiveBundle_add (X : C) :
    (appliedAdditiveBundle X).add = T.map (add.app X) := rfl

/-- The morphism `f : X ⟶ Y` lifts functorially to an `AdditiveBundle.Hom`. -/
def additiveBundleMap {X Y : C} (f : X ⟶ Y) : additiveBundle X ⟶ additiveBundle Y where
  totalHom := T.map f
  baseHom := f
  proj_comm := p.naturality f
  zero_comm := by dsimp only [additiveBundle]; exact (zero.naturality f).symm
  add_comm := by dsimp only [additiveBundle]; rw [← T₂_map_eq f]; exact (add.naturality f).symm

@[simp] theorem additiveBundleMap_totalHom {X Y : C} (f : X ⟶ Y) :
    (additiveBundleMap f).totalHom = T.map f := by rfl

@[simp] theorem additiveBundleMap_baseHom {X Y : C} (f : X ⟶ Y) :
    (additiveBundleMap f).baseHom = f := by rfl

theorem additiveBundleMap_def {X Y : C} (f : X ⟶ Y) :
    additiveBundleMap f =
      { totalHom := T.map f, baseHom := f, proj_comm := p.naturality f,
        zero_comm := by simpa using (additiveBundleMap f).zero_comm,
        add_comm := by simpa using (additiveBundleMap f).add_comm } := by rfl

/-- The canonical flip `c.app X` is an `AdditiveBundle.Hom` from `appliedAdditiveBundle X` to
`additiveBundle (T.obj X)`. -/
def cBundleHom (X : C) : appliedAdditiveBundle X ⟶ additiveBundle (T.obj X) where
  totalHom := c.app X
  baseHom := 𝟙 (T.obj X)
  proj_comm := by
    dsimp only [appliedAdditiveBundle, additiveBundle]
    rw [c_proj_snd, Category.comp_id]
  zero_comm := by
    dsimp only [appliedAdditiveBundle, additiveBundle]
    rw [map_zero_c, Category.id_comp]
  add_comm := by dsimp only [appliedAdditiveBundle, additiveBundle]; exact add_c X

@[simp] theorem cBundleHom_totalHom (X : C) : (cBundleHom X).totalHom = c.app X := by rfl

@[simp] theorem cBundleHom_baseHom (X : C) :
    (cBundleHom X).baseHom = 𝟙 (T.obj X) := by rfl

theorem cBundleHom_def (X : C) :
    cBundleHom X =
      { totalHom := c.app X, baseHom := 𝟙 (T.obj X),
        proj_comm := by simpa using (cBundleHom X).proj_comm,
        zero_comm := by simpa using (cBundleHom X).zero_comm,
        add_comm := by simpa using (cBundleHom X).add_comm } := by rfl

private lemma cBundleHomInv_add_comm (X : C) :
    (additiveBundle (T.obj X)).add ≫ c.app X =
      (appliedAdditiveBundle X).isPullback.lift ((additiveBundle (T.obj X)).fst ≫ c.app X)
        ((additiveBundle (T.obj X)).snd ≫ c.app X)
        (by dsimp only [additiveBundle, appliedAdditiveBundle]
            rw [Category.assoc, c_proj, Category.assoc, c_proj, (isPullback_T₂ (T.obj X)).w]) ≫
        (appliedAdditiveBundle X).add := by
  dsimp only [additiveBundle, appliedAdditiveBundle]
  have hc (u : T₂.obj (T.obj X) ⟶ T.obj (T.obj X)) :
      (u ≫ c.app X) ≫ T.map (p.app X) = u ≫ p.app (T.obj X) := by rw [Category.assoc, c_proj]
  have hlift : (preserves_T₂_one X).lift (π₀.app (T.obj X) ≫ c.app X)
        (π₁.app (T.obj X) ≫ c.app X) (by rw [hc, hc, (isPullback_T₂ (T.obj X)).w]) ≫
      (isPullback_T₂ (T.obj X)).lift (T.map (π₀.app X) ≫ c.app X) (T.map (π₁.app X) ≫ c.app X)
        (by rw [Category.assoc, c_proj_snd, ← T.map_comp, (isPullback_T₂ X).w, T.map_comp,
          ← c_proj_snd, Category.assoc]) = 𝟙 (T₂.obj (T.obj X)) := by
    apply (isPullback_T₂ (T.obj X)).hom_ext <;> simp
  have hL : (preserves_T₂_one X).lift (π₀.app (T.obj X) ≫ c.app X) (π₁.app (T.obj X) ≫ c.app X)
      (by rw [hc, hc, (isPullback_T₂ (T.obj X)).w]) ≫ T.map (add.app X) ≫ c.app X =
      add.app (T.obj X) := by rw [add_c, ← Category.assoc, hlift, Category.id_comp]
  simpa [Category.assoc] using (congrArg (· ≫ c.app X) hL).symm

/-- The inverse bundle morphism `additiveBundle (T.obj X) ⟶ appliedAdditiveBundle X` induced by
the involution `c.app X`. -/
def cBundleHomInv (X : C) : additiveBundle (T.obj X) ⟶ appliedAdditiveBundle X where
  totalHom := c.app X
  baseHom := 𝟙 (T.obj X)
  proj_comm := by
    dsimp only [additiveBundle, appliedAdditiveBundle]
    rw [c_proj, Category.comp_id]
  zero_comm := by
    dsimp only [additiveBundle, appliedAdditiveBundle]
    rw [zero_c, Category.id_comp]
  add_comm := cBundleHomInv_add_comm X

@[simp] theorem cBundleHomInv_totalHom (X : C) :
    (cBundleHomInv X).totalHom = c.app X := by rfl

@[simp] theorem cBundleHomInv_baseHom (X : C) :
    (cBundleHomInv X).baseHom = 𝟙 (T.obj X) := by rfl

theorem cBundleHomInv_def (X : C) :
    cBundleHomInv X =
      { totalHom := c.app X, baseHom := 𝟙 (T.obj X),
        proj_comm := by simpa using (cBundleHomInv X).proj_comm,
        zero_comm := by simpa using (cBundleHomInv X).zero_comm,
        add_comm := by simpa using (cBundleHomInv X).add_comm } := by rfl

/-- The canonical flip `c.app X` is an isomorphism of additive bundles. -/
def cBundleIso (X : C) : appliedAdditiveBundle X ≅ additiveBundle (T.obj X) where
  hom := cBundleHom X
  inv := cBundleHomInv X
  hom_inv_id := by apply AdditiveBundle.Hom.ext <;> simp
  inv_hom_id := by apply AdditiveBundle.Hom.ext <;> simp

@[simp] theorem cBundleIso_hom (X : C) : (cBundleIso X).hom = cBundleHom X := by rfl

@[simp] theorem cBundleIso_inv (X : C) : (cBundleIso X).inv = cBundleHomInv X := by rfl

theorem cBundleIso_def (X : C) :
    cBundleIso X =
      { hom := cBundleHom X, inv := cBundleHomInv X,
        hom_inv_id := by simpa using (cBundleIso X).hom_inv_id,
        inv_hom_id := by simpa using (cBundleIso X).inv_hom_id } := by rfl

/-- The vertical lift `ℓ.app X` is an `AdditiveBundle.Hom` from `additiveBundle X` to
`appliedAdditiveBundle X` over `zero.app X`. -/
def ellBundleHom (X : C) : additiveBundle X ⟶ appliedAdditiveBundle X where
  totalHom := ℓ.app X
  baseHom := zero.app X
  proj_comm := ℓ_proj X
  zero_comm := zero_ℓ X
  add_comm := add_ℓ_eq X

theorem ellBundleHom_def (X : C) :
    ellBundleHom X =
      { totalHom := ℓ.app X, baseHom := zero.app X, proj_comm := ℓ_proj X,
        zero_comm := zero_ℓ X, add_comm := add_ℓ_eq X } := by rfl

@[simp] theorem ellBundleHom_totalHom (X : C) : (ellBundleHom X).totalHom = ℓ.app X := by rfl

@[simp] theorem ellBundleHom_baseHom (X : C) : (ellBundleHom X).baseHom = zero.app X := by rfl

/-- Compatibility condition for the universal lift pullback morphism `μ`. -/
theorem μ_lift_cond (X : C) :
    (π₀.app X ≫ zero.app (T.obj X)) ≫ T.map (p.app X) =
      (π₁.app X ≫ ℓ.app X) ≫ T.map (p.app X) := by
  simp only [Category.assoc, ← zero.naturality, Functor.id_map, Functor.id_obj]
  rw [← Category.assoc, (isPullback_T₂ X).w, Category.assoc, ← ℓ_proj]

/-- The universal lift morphism `μ X : T₂.obj X ⟶ T.obj (T.obj X)`. -/
noncomputable def μ (X : C) : T₂.obj X ⟶ T.obj (T.obj X) :=
  (preserves_T₂_one X).lift (π₀.app X ≫ zero.app (T.obj X)) (π₁.app X ≫ ℓ.app X)
    (μ_lift_cond X) ≫ T.map (add.app X)

theorem μ_def (X : C) :
    μ X = (preserves_T₂_one X).lift (π₀.app X ≫ zero.app (T.obj X)) (π₁.app X ≫ ℓ.app X)
      (μ_lift_cond X) ≫ T.map (add.app X) := by rfl

/-- The universal lift square for `μ X`, preserved by every iterate `iter T k`. -/
theorem isPullback_μ_iter (k : ℕ) (X : C) :
    IsPullback ((iter T k).map (μ X)) ((iter T k).map (π₀.app X ≫ p.app X))
      ((iter T k).map (T.map (p.app X))) ((iter T k).map (zero.app X)) :=
  TangentCategory.isPullback_μ k X

/-- At `k = 0`, `μ X` forms a pullback square with `π₀.app X ≫ p.app X`, `T.map (p.app X)`, and
`zero.app X`. -/
theorem isPullback_μ_zero (X : C) :
    IsPullback (μ X) (π₀.app X ≫ p.app X) (T.map (p.app X)) (zero.app X) := isPullback_μ_iter 0 X

@[reassoc (attr := simp)] theorem μ_proj_fst (X : C) : μ X ≫ p.app (T.obj X) = π₀.app X := by
  rw [μ_def, Category.assoc, p.naturality (add.app X)]
  have hlift : (preserves_T₂_one X).lift (π₀.app X ≫ zero.app (T.obj X)) (π₁.app X ≫ ℓ.app X)
        (μ_lift_cond X) ≫ p.app (T₂.obj X) =
      π₀.app X ≫ (isPullback_T₂ X).lift (𝟙 (T.obj X)) (p.app X ≫ zero.app X) (by simp) := by
    apply (isPullback_T₂ X).hom_ext
    · have hp0 := (p.naturality (π₀.app X)).symm; dsimp at hp0
      simp only [Category.assoc, hp0, (preserves_T₂_one X).lift_fst_assoc, zero_proj,
        Category.comp_id, IsPullback.lift_fst]
    · have hp1 := (p.naturality (π₁.app X)).symm; dsimp at hp1
      simp only [Category.assoc, hp1, (preserves_T₂_one X).lift_snd_assoc, ℓ_proj_fst,
        IsPullback.lift_snd, (isPullback_T₂ X).w_assoc]
  simp only [reassoc_of% hlift, Functor.id_map, add_zero_id, Category.comp_id]

@[reassoc] theorem μ_map_proj (X : C) :
    μ X ≫ T.map (p.app X) = π₀.app X ≫ p.app X ≫ zero.app X :=
  (isPullback_μ_zero X).w.trans (Category.assoc _ _ _)

@[reassoc] theorem μ_natural {X Y : C} (f : X ⟶ Y) :
    (T₂ (C := C)).map f ≫ μ Y = μ X ≫ T.map (T.map f) := by
  rw [μ_def, μ_def, Category.assoc, ← T.map_comp, ← add.naturality f, T.map_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1; apply (preserves_T₂_one Y).hom_ext
  · rw [Category.assoc, (preserves_T₂_one Y).lift_fst, Category.assoc, ← T.map_comp,
      π₀.naturality, T.map_comp, (preserves_T₂_one X).lift_fst_assoc, π₀.naturality_assoc]
    have hz := (zero.naturality (T.map f)).symm; dsimp at hz; rw [← hz, Category.assoc]
  · rw [Category.assoc, (preserves_T₂_one Y).lift_snd, Category.assoc, ← T.map_comp,
      π₁.naturality, T.map_comp, (preserves_T₂_one X).lift_snd_assoc, π₁.naturality_assoc]
    have hℓ := ℓ.naturality f; dsimp at hℓ; rw [hℓ, Category.assoc]
end BasicAPI

end TangentCategory

/-- A *Cartesian tangent category* is a tangent category in a `CartesianMonoidalCategory` whose
tangent functor `T` preserves finite products. -/
class CartesianTangentCategory (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]
    [TangentCategory C] : Prop where
  /-- The tangent endofunctor `T` preserves finite products. -/
  preservesFiniteProducts : PreservesFiniteProducts (TangentCategory.T (C := C))

namespace CartesianTangentCategory

open MonoidalCategory CartesianMonoidalCategory TangentCategory

attribute [instance] preservesFiniteProducts

section Compat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [TangentCategory C]

/-- `prodComparison T X Y` is an isomorphism in any Cartesian tangent category. -/
theorem isIso_prodComparison_T [CartesianTangentCategory C] (X Y : C) :
    IsIso (prodComparison (T (C := C)) X Y) := inferInstance

/-- `terminalComparison T` is an isomorphism in any Cartesian tangent category. -/
theorem isIso_terminalComparison_T [CartesianTangentCategory C] :
    IsIso (terminalComparison (T (C := C))) := inferInstance

@[reassoc] theorem p_prodComparison (X Y : C) :
    (p (C := C)).app (X ⊗ Y) = prodComparison T X Y ≫ (p.app X ⊗ₘ p.app Y) := by
  apply hom_ext <;> simp

theorem p_terminalComparison : (p (C := C)).app (𝟙_ C) = terminalComparison T := toUnit_unique _ _

@[reassoc] theorem zero_prodComparison (X Y : C) :
    (zero (C := C)).app (X ⊗ Y) ≫ prodComparison T X Y = zero.app X ⊗ₘ zero.app Y := by
  apply hom_ext
  · have h := zero.naturality (fst X Y); dsimp at h; simp [h]
  · have h := zero.naturality (snd X Y); dsimp at h; simp [h]

theorem zero_terminalComparison :
    (zero (C := C)).app (𝟙_ C) ≫ terminalComparison T = 𝟙 (𝟙_ C) := toUnit_unique _ _

@[reassoc] theorem ℓ_prodComparison (X Y : C) :
    (ℓ (C := C)).app (X ⊗ Y) ≫ prodComparison (T ⋙ T) X Y =
      prodComparison T X Y ≫ (ℓ.app X ⊗ₘ ℓ.app Y) := by
  apply hom_ext
  · rw [Category.assoc, prodComparison_fst, Category.assoc, tensorHom_fst,
      prodComparison_fst_assoc]; exact (ℓ.naturality (fst X Y)).symm
  · rw [Category.assoc, prodComparison_snd, Category.assoc, tensorHom_snd,
      prodComparison_snd_assoc]; exact (ℓ.naturality (snd X Y)).symm

@[simp] theorem ℓ_terminalComparison :
    (ℓ (C := C)).app (𝟙_ C) ≫ terminalComparison (T ⋙ T) = terminalComparison T :=
  toUnit_unique _ _

@[reassoc] theorem c_prodComparison (X Y : C) :
    (c (C := C)).app (X ⊗ Y) ≫ prodComparison (T ⋙ T) X Y =
      prodComparison (T ⋙ T) X Y ≫ (c.app X ⊗ₘ c.app Y) := by
  have h0 := prodComparison_fst (T ⋙ T) X Y; have h1 := prodComparison_snd (T ⋙ T) X Y
  apply hom_ext
  · rw [Category.assoc, h0, Category.assoc, tensorHom_fst, ← Category.assoc, h0]
    exact (c.naturality (fst X Y)).symm
  · rw [Category.assoc, h1, Category.assoc, tensorHom_snd, ← Category.assoc, h1]
    exact (c.naturality (snd X Y)).symm

@[simp] theorem c_terminalComparison :
    (c (C := C)).app (𝟙_ C) ≫ terminalComparison (T ⋙ T) = terminalComparison (T ⋙ T) :=
  toUnit_unique _ _

/-- `prodComparison T₂ X Y : T₂(X ⊗ Y) ⟶ T₂(X) ⊗ T₂(Y)` is an isomorphism. -/
instance isIso_prodComparison_T₂ [CartesianTangentCategory C] (X Y : C) :
    IsIso (prodComparison (T₂ (C := C)) X Y) := by
  let u₀ := (π₀.app X ⊗ₘ π₀.app Y) ≫ inv (prodComparison T X Y)
  let u₁ := (π₁.app X ⊗ₘ π₁.app Y) ≫ inv (prodComparison T X Y)
  have hu : u₀ ≫ p.app (X ⊗ Y) = u₁ ≫ p.app (X ⊗ Y) := by
    simp only [u₀, u₁, p_prodComparison, Category.assoc, IsIso.inv_hom_id_assoc,
      tensorHom_comp_tensorHom, (isPullback_T₂ X).w, (isPullback_T₂ Y).w]
  let g := (isPullback_T₂ (X ⊗ Y)).lift u₀ u₁ hu
  have hg0 : g ≫ π₀.app (X ⊗ Y) = u₀ := IsPullback.lift_fst _ _ _ _
  have hg1 : g ≫ π₁.app (X ⊗ Y) = u₁ := IsPullback.lift_snd _ _ _ _
  have hnat0 : prodComparison T₂ X Y ≫ (π₀.app X ⊗ₘ π₀.app Y) =
      π₀.app (X ⊗ Y) ≫ prodComparison T X Y := by apply hom_ext <;> simp
  have hnat1 : prodComparison T₂ X Y ≫ (π₁.app X ⊗ₘ π₁.app Y) =
      π₁.app (X ⊗ Y) ≫ prodComparison T X Y := by apply hom_ext <;> simp
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (isPullback_T₂ (X ⊗ Y)).hom_ext <;>
      [rw [Category.assoc, hg0, ← Category.assoc, hnat0];
       rw [Category.assoc, hg1, ← Category.assoc, hnat1]] <;> simp
  · apply hom_ext
    · simp only [Category.assoc, prodComparison_fst, Category.id_comp]
      apply (isPullback_T₂ X).hom_ext <;>
        [rw [Category.assoc, π₀.naturality, reassoc_of% hg0];
         rw [Category.assoc, π₁.naturality, reassoc_of% hg1]] <;>
        (dsimp only [u₀, u₁]; rw [Category.assoc, ← prodComparison_fst, IsIso.inv_hom_id_assoc,
          tensorHom_fst])
    · simp only [Category.assoc, prodComparison_snd, Category.id_comp]
      apply (isPullback_T₂ Y).hom_ext <;>
        [rw [Category.assoc, π₀.naturality, reassoc_of% hg0];
         rw [Category.assoc, π₁.naturality, reassoc_of% hg1]] <;>
        (dsimp only [u₀, u₁]; rw [Category.assoc, ← prodComparison_snd, IsIso.inv_hom_id_assoc,
          tensorHom_snd])

/-- `terminalComparison T₂ : T₂(𝟙_ C) ⟶ 𝟙_ C` is an isomorphism. -/
instance isIso_terminalComparison_T₂ [CartesianTangentCategory C] :
    IsIso (terminalComparison (T₂ (C := C))) := by
  let g : 𝟙_ C ⟶ T₂.obj (𝟙_ C) :=
    (isPullback_T₂ (𝟙_ C)).lift (inv (terminalComparison T)) (inv (terminalComparison T)) rfl
  refine ⟨⟨g, ?_, toUnit_unique _ _⟩⟩
  apply (isPullback_T₂ (𝟙_ C)).hom_ext
  · have h0 : π₀.app (𝟙_ C) ≫ terminalComparison T = terminalComparison T₂ := toUnit_unique _ _
    rw [Category.assoc, Category.id_comp, ← h0, Category.assoc]
    dsimp only [g]; rw [IsPullback.lift_fst, IsIso.hom_inv_id, Category.comp_id]
  · have h0 : π₁.app (𝟙_ C) ≫ terminalComparison T = terminalComparison T₂ := toUnit_unique _ _
    rw [Category.assoc, Category.id_comp, ← h0, Category.assoc]
    dsimp only [g]; rw [IsPullback.lift_snd, IsIso.hom_inv_id, Category.comp_id]

/-- `T₂` automatically preserves finite products in any Cartesian tangent category. -/
instance preservesFiniteProducts_T₂ [CartesianTangentCategory C] :
    PreservesFiniteProducts (T₂ (C := C)) :=
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison (T₂ (C := C))
  have := preservesLimit_empty_of_isIso_terminalComparison (T₂ (C := C))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (T₂ (C := C))
  .of_preserves_binary_and_terminal _

@[reassoc] theorem π₀_prodComparison (X Y : C) :
    (π₀ (C := C)).app (X ⊗ Y) ≫ prodComparison T X Y =
      prodComparison T₂ X Y ≫ (π₀.app X ⊗ₘ π₀.app Y) := by apply hom_ext <;> simp

@[reassoc] theorem π₁_prodComparison (X Y : C) :
    (π₁ (C := C)).app (X ⊗ Y) ≫ prodComparison T X Y =
      prodComparison T₂ X Y ≫ (π₁.app X ⊗ₘ π₁.app Y) := by apply hom_ext <;> simp

@[reassoc] theorem add_prodComparison (X Y : C) :
    (add (C := C)).app (X ⊗ Y) ≫ prodComparison T X Y =
      prodComparison T₂ X Y ≫ (add.app X ⊗ₘ add.app Y) := by apply hom_ext <;> simp

theorem add_terminalComparison :
    (add (C := C)).app (𝟙_ C) ≫ terminalComparison T = terminalComparison T₂ := toUnit_unique _ _

end Compat

end CartesianTangentCategory

end CategoryTheory
