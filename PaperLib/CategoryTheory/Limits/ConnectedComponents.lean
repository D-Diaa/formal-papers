/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat.Adjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat

/-!
# Functoriality, Equivalence Invariance, and Finite-Product Cohesion of Connected Components

For any category `C`, `CategoryTheory.ConnectedComponents C` is the quotient of the object type of
`C` by the zigzag equivalence relation `Zigzag`. This module establishes functoriality and natural
transformation invariance of `Functor.mapConnectedComponents`, equivalence invariance of
`ConnectedComponents`, the canonical bijection `ConnectedComponents (Discrete X) ≃ X`, binary and
arbitrary finite indexed product preservation (`ConnectedComponents.prodEquiv`,
`ConnectedComponents.piEquiv`, and `PreservesFiniteProducts Cat.connectedComponents`), the
characterization of connected categories by unique inhabitance of `ConnectedComponents C`, and
closure of preconnected and connected categories under arbitrary finite indexed products. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.CategoryTheory.Functor.mapConnectedComponents_id`,
  `PaperLib.CategoryTheory.Functor.mapConnectedComponents_comp`,
  `PaperLib.CategoryTheory.Functor.mapConnectedComponents_eq_of_natTrans`,
  `PaperLib.CategoryTheory.ConnectedComponents.equivOfEquivalence`: functoriality,
  natural-transformation invariance, and equivalence invariance of `ConnectedComponents`.
- `PaperLib.CategoryTheory.Discrete.instNontrivial`,
  `PaperLib.CategoryTheory.ConnectedComponents.isEmpty_iff`,
  `PaperLib.CategoryTheory.ConnectedComponents.nonempty_iff`,
  `PaperLib.CategoryTheory.ConnectedComponents.discreteEquiv`: inhabitance and discrete component
  bijection `ConnectedComponents (Discrete X) ≃ X`.
- `PaperLib.CategoryTheory.zigzag_prod_iff`,
  `PaperLib.CategoryTheory.ConnectedComponents.prodEquiv`,
  `PaperLib.CategoryTheory.zigzag_pi_iff`,
  `PaperLib.CategoryTheory.ConnectedComponents.piEquiv`,
  `PaperLib.CategoryTheory.Cat.instPreservesFiniteProductsConnectedComponents`: binary and
  finite-product decompositions of zigzags and connected components, and finite-product
  preservation of `Cat.connectedComponents` (Lawvere's categorical cohesion).
- `PaperLib.CategoryTheory.isPreconnected_iff_subsingleton_connectedComponents`,
  `PaperLib.CategoryTheory.isConnected_iff_nonempty_and_subsingleton_connectedComponents`,
  `PaperLib.CategoryTheory.isConnected_iff_nonempty_unique_connectedComponents`,
  `PaperLib.CategoryTheory.ConnectedComponents.uniqueOfIsConnected`,
  `PaperLib.CategoryTheory.IsPreconnected.pi`, `PaperLib.CategoryTheory.IsConnected.pi`,
  `PaperLib.CategoryTheory.isConnected_pi_fin_two`,
  `PaperLib.CategoryTheory.not_isConnected_discrete_bool`: connected-component characterizations of
  preconnected and connected categories, finite-product closure, and `[Nontrivial]` witnesses.

## References

* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications **50**, Cambridge University Press, 1994,
  `doi:10.1017/cbo9780511525858`, ISBN 0-521-44178-1.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics **5**,
  Springer-Verlag, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.
* E. Riehl, *Category theory in context*, Dover Publications, 2017, ISBN 048680903X.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

/-! ### 1. Functoriality, Equivalence Invariance, and Discrete Components -/

section ConnectedComponentsGeneral

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- The identity functor induces the identity map on connected components. -/
@[scoped simp, scoped grind =]
theorem Functor.mapConnectedComponents_id (C : Type u₁) [Category.{v₁} C] :
    (𝟭 C).mapConnectedComponents = id := by
  ext z; obtain ⟨c, rfl⟩ := Quotient.exists_rep z; rfl

/-- Functor composition commutes with `Functor.mapConnectedComponents`. -/
@[scoped simp, scoped grind =]
theorem Functor.mapConnectedComponents_comp {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) (G : D ⥤ E) :
    (F ⋙ G).mapConnectedComponents = G.mapConnectedComponents ∘ F.mapConnectedComponents := by
  ext z; obtain ⟨c, rfl⟩ := Quotient.exists_rep z; rfl

/-- Any natural transformation `α : F ⟶ G` identifies the induced maps on connected components. -/
theorem Functor.mapConnectedComponents_eq_of_natTrans {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (α : F ⟶ G) :
    F.mapConnectedComponents = G.mapConnectedComponents := by
  ext z; obtain ⟨c, rfl⟩ := Quotient.exists_rep z
  exact Quotient.sound (Zigzag.of_hom (α.app c))

namespace Discrete

/-- `Discrete X` inherits nontriviality from `X`. -/
scoped instance instNontrivial {X : Type u₁} [Nontrivial X] :
    Nontrivial (_root_.CategoryTheory.Discrete X) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne X
  ⟨⟨_root_.CategoryTheory.Discrete.mk x, _root_.CategoryTheory.Discrete.mk y,
    fun h ↦ hxy (congrArg _root_.CategoryTheory.Discrete.as h)⟩⟩

end Discrete

namespace ConnectedComponents

section EquivOfEquivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Any equivalence `e : C ≌ D` induces a canonical bijection between connected components. -/
@[expose] def equivOfEquivalence (e : C ≌ D) :
    _root_.CategoryTheory.ConnectedComponents C ≃
      _root_.CategoryTheory.ConnectedComponents D where
  toFun := e.functor.mapConnectedComponents
  invFun := e.inverse.mapConnectedComponents
  left_inv z := by
    have h := Functor.mapConnectedComponents_eq_of_natTrans e.unitInv
    exact congrFun ((Functor.mapConnectedComponents_comp e.functor e.inverse).symm.trans
      (h.trans (Functor.mapConnectedComponents_id C))) z
  right_inv z := by
    have h := Functor.mapConnectedComponents_eq_of_natTrans e.counit
    exact congrFun ((Functor.mapConnectedComponents_comp e.inverse e.functor).symm.trans
      (h.trans (Functor.mapConnectedComponents_id D))) z

/-- Definitional formula for the forward map of `ConnectedComponents.equivOfEquivalence`. -/
lemma equivOfEquivalence_def (e : C ≌ D) :
    (equivOfEquivalence e :
      _root_.CategoryTheory.ConnectedComponents C →
        _root_.CategoryTheory.ConnectedComponents D) =
      e.functor.mapConnectedComponents := rfl

/-- Applying `equivOfEquivalence e` evaluates `e.functor.mapConnectedComponents`. -/
@[simp, grind =] lemma equivOfEquivalence_apply (e : C ≌ D)
    (z : _root_.CategoryTheory.ConnectedComponents C) :
    equivOfEquivalence e z = e.functor.mapConnectedComponents z := rfl

/-- Applying `(equivOfEquivalence e).symm` evaluates `e.inverse.mapConnectedComponents`. -/
@[simp, grind =] lemma equivOfEquivalence_symm_apply (e : C ≌ D)
    (z : _root_.CategoryTheory.ConnectedComponents D) :
    (equivOfEquivalence e).symm z = e.inverse.mapConnectedComponents z := rfl

/-- Symmetry of `equivOfEquivalence` corresponds to `Equivalence.symm`. -/
@[simp, grind =] lemma equivOfEquivalence_symm (e : C ≌ D) :
    (equivOfEquivalence e).symm = equivOfEquivalence e.symm := rfl

variable (C) in
/-- `equivOfEquivalence` sends the identity equivalence to `Equiv.refl`. -/
@[simp, grind =] lemma equivOfEquivalence_refl :
    equivOfEquivalence (_root_.CategoryTheory.Equivalence.refl (C := C)) =
      Equiv.refl (_root_.CategoryTheory.ConnectedComponents C) := by
  ext z; simp [Functor.mapConnectedComponents_id]

/-- `equivOfEquivalence` respects composition of equivalences of categories. -/
lemma equivOfEquivalence_trans {E : Type u₃} [Category.{v₃} E] (e₁ : C ≌ D) (e₂ : D ≌ E) :
    equivOfEquivalence (e₁.trans e₂) =
      (equivOfEquivalence e₁).trans (equivOfEquivalence e₂) := by
  ext z; simp [Functor.mapConnectedComponents_comp]

end EquivOfEquivalence

/-- `ConnectedComponents C` is empty if and only if `C` is empty. -/
@[scoped simp, scoped grind =]
theorem isEmpty_iff (C : Type u₁) [Category.{v₁} C] :
    IsEmpty (_root_.CategoryTheory.ConnectedComponents C) ↔ IsEmpty C :=
  ⟨fun h ↦ ⟨fun c ↦ h.false (_root_.CategoryTheory.ConnectedComponents.mk c)⟩,
    fun h ↦ ⟨fun z ↦ (Quotient.exists_rep z).elim fun c _ ↦ h.false c⟩⟩

/-- `ConnectedComponents C` is nonempty if and only if `C` is nonempty. -/
@[scoped grind =]
theorem nonempty_iff (C : Type u₁) [Category.{v₁} C] :
    Nonempty (_root_.CategoryTheory.ConnectedComponents C) ↔ Nonempty C := by
  rw [← not_isEmpty_iff, ← not_isEmpty_iff, isEmpty_iff]

/-- The connected components of `Discrete X` are canonically in bijection with `X`. -/
@[expose] def discreteEquiv (X : Type u₁) :
    _root_.CategoryTheory.ConnectedComponents (_root_.CategoryTheory.Discrete X) ≃ X where
  toFun :=
    _root_.CategoryTheory.ConnectedComponents.liftFunctor
      (_root_.CategoryTheory.Discrete X) (𝟭 (_root_.CategoryTheory.Discrete X))
  invFun x :=
    _root_.CategoryTheory.ConnectedComponents.mk (_root_.CategoryTheory.Discrete.mk x)
  left_inv z := by obtain ⟨⟨x⟩, rfl⟩ := Quotient.exists_rep z; rfl
  right_inv _ := rfl

/-- Definitional formula for the forward map of `ConnectedComponents.discreteEquiv`. -/
lemma discreteEquiv_def (X : Type u₁) :
    (discreteEquiv X :
      _root_.CategoryTheory.ConnectedComponents (_root_.CategoryTheory.Discrete X) → X) =
      _root_.CategoryTheory.ConnectedComponents.liftFunctor
        (_root_.CategoryTheory.Discrete X) (𝟭 (_root_.CategoryTheory.Discrete X)) := rfl

/-- Evaluation of `discreteEquiv X` on a component `ConnectedComponents.mk x`. -/
@[simp, grind =] lemma discreteEquiv_apply_mk (X : Type u₁)
    (x : _root_.CategoryTheory.Discrete X) :
    discreteEquiv X (_root_.CategoryTheory.ConnectedComponents.mk x) = x.as := rfl

/-- Evaluation of `(discreteEquiv X).symm` on an element `x : X`. -/
@[simp, grind =] lemma discreteEquiv_symm_apply (X : Type u₁) (x : X) :
    (discreteEquiv X).symm x =
      _root_.CategoryTheory.ConnectedComponents.mk (_root_.CategoryTheory.Discrete.mk x) := rfl

end ConnectedComponents

end ConnectedComponentsGeneral

/-! ### 2. Cohesion: Finite-Product Preservation of Connected Components -/

section Cohesion

universe v v₁ v₂ u u₁ u₂

/-- Pairs in `C × D` are zigzag-connected iff both coordinates are zigzag-connected. -/
theorem zigzag_prod_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {c₁ c₂ : C} {d₁ d₂ : D} :
    Zigzag (c₁, d₁) (c₂, d₂) ↔ Zigzag c₁ c₂ ∧ Zigzag d₁ d₂ :=
  ⟨fun h ↦ ⟨zigzag_obj_of_zigzag (_root_.CategoryTheory.Prod.fst C D) h,
      zigzag_obj_of_zigzag (_root_.CategoryTheory.Prod.snd C D) h⟩,
    fun ⟨hc, hd⟩ ↦ (zigzag_obj_of_zigzag (_root_.CategoryTheory.Prod.sectL C d₁) hc).trans
      (zigzag_obj_of_zigzag (_root_.CategoryTheory.Prod.sectR c₂ D) hd)⟩

namespace ConnectedComponents

section ProdEquiv

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- Bijection `ConnectedComponents (C × D) ≃ ConnectedComponents C × ConnectedComponents D`. -/
@[expose] def prodEquiv :
    _root_.CategoryTheory.ConnectedComponents (C × D) ≃
      _root_.CategoryTheory.ConnectedComponents C ×
        _root_.CategoryTheory.ConnectedComponents D where
  toFun z :=
    ((_root_.CategoryTheory.Prod.fst C D).mapConnectedComponents z,
      (_root_.CategoryTheory.Prod.snd C D).mapConnectedComponents z)
  invFun p := Quotient.lift₂ (fun c d ↦ _root_.CategoryTheory.ConnectedComponents.mk (c, d))
    (fun _ _ _ _ hc hd ↦ Quotient.sound (zigzag_prod_iff.mpr ⟨hc, hd⟩)) p.1 p.2
  left_inv z := by obtain ⟨⟨c, d⟩, rfl⟩ := Quotient.exists_rep z; rfl
  right_inv := by
    rintro ⟨x, y⟩
    obtain ⟨c, rfl⟩ := Quotient.exists_rep x
    obtain ⟨d, rfl⟩ := Quotient.exists_rep y
    rfl

/-- Definitional formula for `ConnectedComponents.prodEquiv`. -/
lemma prodEquiv_def (z : _root_.CategoryTheory.ConnectedComponents (C × D)) :
    prodEquiv C D z =
      ((_root_.CategoryTheory.Prod.fst C D).mapConnectedComponents z,
        (_root_.CategoryTheory.Prod.snd C D).mapConnectedComponents z) := rfl

variable {C D}

/-- First coordinate of `prodEquiv C D z`. -/
@[simp, grind =] lemma prodEquiv_apply_fst
    (z : _root_.CategoryTheory.ConnectedComponents (C × D)) :
    (prodEquiv C D z).1 = (_root_.CategoryTheory.Prod.fst C D).mapConnectedComponents z := rfl

/-- Second coordinate of `prodEquiv C D z`. -/
@[simp, grind =] lemma prodEquiv_apply_snd
    (z : _root_.CategoryTheory.ConnectedComponents (C × D)) :
    (prodEquiv C D z).2 = (_root_.CategoryTheory.Prod.snd C D).mapConnectedComponents z := rfl

/-- Evaluation of `prodEquiv C D` on a component `ConnectedComponents.mk (c, d)`. -/
@[simp, grind =] lemma prodEquiv_apply_mk (c : C) (d : D) :
    prodEquiv C D (_root_.CategoryTheory.ConnectedComponents.mk (c, d)) =
      (_root_.CategoryTheory.ConnectedComponents.mk c,
        _root_.CategoryTheory.ConnectedComponents.mk d) := rfl

/-- Evaluation of `(prodEquiv C D).symm` on a pair of components. -/
@[simp, grind =] lemma prodEquiv_symm_apply_mk (c : C) (d : D) :
    (prodEquiv C D).symm
        (_root_.CategoryTheory.ConnectedComponents.mk c,
          _root_.CategoryTheory.ConnectedComponents.mk d) =
      _root_.CategoryTheory.ConnectedComponents.mk (c, d) := rfl

end ProdEquiv

end ConnectedComponents

private def piUpdateHom {I : Type*} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
    (x₀ : ∀ i, C i) {i : I} {a b : C i} (u : a ⟶ b) :
    Function.update x₀ i a ⟶ Function.update x₀ i b := fun j ↦ by
  by_cases hj : j = i
  · subst hj
    exact eqToHom (Function.update_self j a x₀) ≫ u ≫ eqToHom (Function.update_self j b x₀).symm
  · exact eqToHom ((Function.update_of_ne hj a x₀).trans (Function.update_of_ne hj b x₀).symm)

private lemma zigzag_update_of_zigzag {I : Type*} [DecidableEq I] {C : I → Type u}
    [∀ i, Category.{v} (C i)] (x₀ : ∀ i, C i) {i : I} {a b : C i} (h : Zigzag a b) :
    Zigzag (Function.update x₀ i a) (Function.update x₀ i b) := by
  induction h with
  | refl => exact Zigzag.refl _
  | tail _ hz ih =>
    refine ih.trans ?_
    rcases hz with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
    · exact Zigzag.of_hom (piUpdateHom x₀ u)
    · exact Zigzag.of_inv (piUpdateHom x₀ u)

/-- Families in `∀ i, C i` (`[Finite I]`) are zigzag-connected iff connected coordinatewise. -/
theorem zigzag_pi_iff {I : Type*} [Finite I] {C : I → Type u} [∀ i, Category.{v} (C i)]
    {f g : ∀ i, C i} : Zigzag f g ↔ ∀ i, Zigzag (f i) (g i) := by
  refine ⟨fun h i ↦ zigzag_obj_of_zigzag (Pi.eval C i) h, fun h ↦ ?_⟩
  classical
  cases nonempty_fintype I
  suffices ∀ s : Finset I, Zigzag f (fun j ↦ if j ∈ s then g j else f j) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using Zigzag.refl f
  | insert i s hi ih =>
    let f₁ : ∀ j, C j := fun j ↦ if j ∈ s then g j else f j
    have hf₁ : Function.update f₁ i (f i) = f₁ := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [f₁, hi]
      · simp [f₁, hj]
    have hf₂ : Function.update f₁ i (g i) = fun j ↦ if j ∈ insert i s then g j else f j := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [f₁, hj]
    have hstep : Zigzag (Function.update f₁ i (f i)) (Function.update f₁ i (g i)) :=
      zigzag_update_of_zigzag f₁ (h i)
    rw [hf₁, hf₂] at hstep
    exact ih.trans hstep

namespace ConnectedComponents

section PiEquiv

variable {I : Type*} [Finite I] (C : I → Type u) [∀ i, Category.{v} (C i)]

/-- Canonical bijection `ConnectedComponents (∀ i, C i) ≃ ∀ i, ConnectedComponents (C i)` for
any finite index type `I`. -/
@[expose] noncomputable def piEquiv :
    _root_.CategoryTheory.ConnectedComponents (∀ i, C i) ≃
      ∀ i, _root_.CategoryTheory.ConnectedComponents (C i) :=
  Equiv.ofBijective (fun z i ↦ (Pi.eval C i).mapConnectedComponents z) ⟨by
    intro z₁ z₂ hz
    obtain ⟨f, rfl⟩ := Quotient.exists_rep z₁
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z₂
    exact Quotient.sound (zigzag_pi_iff.mpr fun i ↦ Quotient.exact (congrFun hz i)), by
    intro q
    choose f hf using fun i ↦ Quotient.exists_rep (q i)
    exact ⟨_root_.CategoryTheory.ConnectedComponents.mk f, funext hf⟩⟩

/-- Definitional formula for `ConnectedComponents.piEquiv`. -/
lemma piEquiv_def (z : _root_.CategoryTheory.ConnectedComponents (∀ i, C i)) :
    piEquiv C z = fun i ↦ (Pi.eval C i).mapConnectedComponents z := rfl

variable {C}

/-- Coordinatewise evaluation of `piEquiv C z`. -/
@[simp, grind =] lemma piEquiv_apply
    (z : _root_.CategoryTheory.ConnectedComponents (∀ i, C i)) (i : I) :
    piEquiv C z i = (Pi.eval C i).mapConnectedComponents z := rfl

/-- Evaluation of `piEquiv C` on a component `ConnectedComponents.mk f`. -/
@[simp, grind =] lemma piEquiv_apply_mk (f : ∀ i, C i) :
    piEquiv C (_root_.CategoryTheory.ConnectedComponents.mk f) =
      fun i ↦ _root_.CategoryTheory.ConnectedComponents.mk (f i) := rfl

/-- Evaluation of `(piEquiv C).symm` on a family of components `fun i ↦ mk (f i)`. -/
@[simp] lemma piEquiv_symm_apply_mk (f : ∀ i, C i) :
    (piEquiv C).symm (fun i ↦ _root_.CategoryTheory.ConnectedComponents.mk (f i)) =
      _root_.CategoryTheory.ConnectedComponents.mk f :=
  (piEquiv C).symm_apply_eq.mpr rfl

end PiEquiv

end ConnectedComponents

namespace Cat

open _root_.CategoryTheory.Limits

/-- `Cat.connectedComponents` preserves empty products (terminal objects). -/
scoped instance instPreservesLimitsOfShapePEmptyConnectedComponents :
    PreservesLimitsOfShape (_root_.CategoryTheory.Discrete.{0} PEmpty)
      _root_.CategoryTheory.Cat.connectedComponents.{v, u} := by
  have huniq :
      Unique (_root_.CategoryTheory.ConnectedComponents
        _root_.CategoryTheory.Cat.chosenTerminal.{v, u}) :=
    { default :=
        _root_.CategoryTheory.ConnectedComponents.mk
          ⟨_root_.CategoryTheory.Discrete.mk ()⟩
      uniq := fun z ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        rcases x with ⟨d⟩
        rcases d with ⟨⟨⟩⟩
        rfl }
  have hterm :
      IsTerminal (_root_.CategoryTheory.Cat.connectedComponents.{v, u}.obj
        _root_.CategoryTheory.Cat.chosenTerminal.{v, u}) :=
    (Types.isTerminalEquivUnique _).symm huniq
  have :
      PreservesLimit (_root_.CategoryTheory.Functor.empty.{0}
          _root_.CategoryTheory.Cat.{v, u})
        _root_.CategoryTheory.Cat.connectedComponents.{v, u} :=
    preservesLimit_of_preserves_limit_cone _root_.CategoryTheory.Cat.chosenTerminalIsTerminal
      ((isLimitMapConeEmptyConeEquiv _ _).symm hterm)
  exact preservesLimitsOfShape_pempty_of_preservesTerminal _

/-- `Cat.connectedComponents` preserves binary products of every pair of categories. -/
scoped instance instPreservesLimitPairConnectedComponents
    (X Y : _root_.CategoryTheory.Cat.{v, u}) :
    PreservesLimit (pair X Y) _root_.CategoryTheory.Cat.connectedComponents.{v, u} := by
  refine preservesLimit_of_preserves_limit_cone
    (_root_.CategoryTheory.Cat.isLimitProdCone X Y) ?_
  refine (isLimitMapConeBinaryFanEquiv _ _ _).symm ?_
  refine IsLimit.ofIsoLimit
    (Types.binaryProductLimit
      (_root_.CategoryTheory.ConnectedComponents X)
      (_root_.CategoryTheory.ConnectedComponents Y)) ?_
  refine Cone.ext (ConnectedComponents.prodEquiv X Y).symm.toIso ?_
  rintro ⟨_ | _⟩ <;>
    { ext ⟨x, y⟩
      obtain ⟨c, rfl⟩ := Quotient.exists_rep x
      obtain ⟨d, rfl⟩ := Quotient.exists_rep y
      rfl }

/-- `Cat.connectedComponents` preserves all limits indexed by `Discrete WalkingPair`. -/
scoped instance instPreservesLimitsOfShapeWalkingPairConnectedComponents :
    PreservesLimitsOfShape (_root_.CategoryTheory.Discrete WalkingPair)
      _root_.CategoryTheory.Cat.connectedComponents.{v, u} where
  preservesLimit {K} :=
    preservesLimit_of_iso_diagram _root_.CategoryTheory.Cat.connectedComponents.{v, u}
      (diagramIsoPair K).symm

/-- Cohesion of `Cat` over `Type`: `Cat.connectedComponents` preserves all finite products. -/
scoped instance instPreservesFiniteProductsConnectedComponents :
    PreservesFiniteProducts _root_.CategoryTheory.Cat.connectedComponents.{v, u} := by
  have : HasFiniteProducts _root_.CategoryTheory.Cat.{v, u} :=
    hasFiniteProducts_of_has_binary_and_terminal
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal
    _root_.CategoryTheory.Cat.connectedComponents.{v, u}

end Cat

/-- A category `C` is preconnected if and only if `ConnectedComponents C` is a subsingleton. -/
theorem isPreconnected_iff_subsingleton_connectedComponents (C : Type u₁) [Category.{v₁} C] :
    _root_.CategoryTheory.IsPreconnected C ↔
      Subsingleton (_root_.CategoryTheory.ConnectedComponents C) := by
  constructor
  · intro hpre
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    obtain ⟨c₁, rfl⟩ := Quotient.exists_rep z₁
    obtain ⟨c₂, rfl⟩ := Quotient.exists_rep z₂
    exact Quotient.sound (@isPreconnected_zigzag _ _ hpre c₁ c₂)
  · intro hsub
    exact zigzag_isPreconnected fun c₁ c₂ ↦
      Quotient.exact
        (hsub.elim (_root_.CategoryTheory.ConnectedComponents.mk c₁)
          (_root_.CategoryTheory.ConnectedComponents.mk c₂))

/-- `C` is connected iff `C` is nonempty and `ConnectedComponents C` is a subsingleton. -/
theorem isConnected_iff_nonempty_and_subsingleton_connectedComponents
    (C : Type u₁) [Category.{v₁} C] :
    _root_.CategoryTheory.IsConnected C ↔
      Nonempty C ∧ Subsingleton (_root_.CategoryTheory.ConnectedComponents C) :=
  ⟨fun h ↦ ⟨h.is_nonempty, (isPreconnected_iff_subsingleton_connectedComponents C).mp
      h.toIsPreconnected⟩,
    fun ⟨hne, hsub⟩ ↦
      { is_nonempty := hne
        toIsPreconnected := (isPreconnected_iff_subsingleton_connectedComponents C).mpr hsub }⟩

/-- A category `C` is connected if and only if `ConnectedComponents C` has a unique element. -/
theorem isConnected_iff_nonempty_unique_connectedComponents (C : Type u₁) [Category.{v₁} C] :
    _root_.CategoryTheory.IsConnected C ↔
      Nonempty (Unique (_root_.CategoryTheory.ConnectedComponents C)) := by
  rw [isConnected_iff_nonempty_and_subsingleton_connectedComponents,
    ← ConnectedComponents.nonempty_iff]
  exact ⟨fun ⟨⟨z⟩, hsub⟩ ↦ ⟨@uniqueOfSubsingleton _ hsub z⟩,
    fun ⟨huniq⟩ ↦ ⟨⟨huniq.default⟩, huniq.instSubsingleton⟩⟩

/-- Canonical `Unique` structure on `ConnectedComponents C` for any connected category `C`. -/
@[expose, instance_reducible]
noncomputable def ConnectedComponents.uniqueOfIsConnected (C : Type u₁) [Category.{v₁} C]
    [_root_.CategoryTheory.IsConnected C] :
    Unique (_root_.CategoryTheory.ConnectedComponents C) :=
  ((isConnected_iff_nonempty_unique_connectedComponents C).mp inferInstance).some

/-- Definitional formula for `ConnectedComponents.uniqueOfIsConnected`. -/
lemma ConnectedComponents.uniqueOfIsConnected_def (C : Type u₁) [Category.{v₁} C]
    [_root_.CategoryTheory.IsConnected C] :
    ConnectedComponents.uniqueOfIsConnected C =
      ((isConnected_iff_nonempty_unique_connectedComponents C).mp inferInstance).some := rfl

namespace IsPreconnected

/-- Finite indexed product of preconnected categories is preconnected. -/
scoped instance pi {I : Type*} [Finite I] (C : I → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, _root_.CategoryTheory.IsPreconnected (C i)] :
    _root_.CategoryTheory.IsPreconnected (∀ i, C i) := by
  rw [isPreconnected_iff_subsingleton_connectedComponents]
  have : ∀ i, Subsingleton (_root_.CategoryTheory.ConnectedComponents (C i)) := fun i ↦
    (isPreconnected_iff_subsingleton_connectedComponents (C i)).mp inferInstance
  exact (ConnectedComponents.piEquiv C).subsingleton

end IsPreconnected

namespace IsConnected

/-- Finite indexed product of connected categories is connected. -/
scoped instance pi {I : Type*} [Finite I] (C : I → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, _root_.CategoryTheory.IsConnected (C i)] :
    _root_.CategoryTheory.IsConnected (∀ i, C i) := by
  rw [isConnected_iff_nonempty_unique_connectedComponents]
  let uPi : Unique (∀ i, _root_.CategoryTheory.ConnectedComponents (C i)) :=
    @Pi.unique _ _ (fun i ↦ ConnectedComponents.uniqueOfIsConnected (C i))
  exact ⟨@Equiv.unique _ _ uPi (ConnectedComponents.piEquiv C)⟩

end IsConnected

open scoped IsConnected in
/-- Positive `[Nontrivial]` witness: the indexed product `Bool → Fin 2` of two walking-arrow
categories is connected, with a unique connected component. -/
theorem isConnected_pi_fin_two : _root_.CategoryTheory.IsConnected (Bool → Fin 2) := by
  have : ∀ _ : Bool, _root_.CategoryTheory.IsConnected (Fin 2) := fun _ ↦
    zigzag_isConnected fun i j ↦ (le_total i j).elim (Zigzag.of_hom ∘ homOfLE)
      (Zigzag.of_inv ∘ homOfLE)
  infer_instance

/-- Negative `[Nontrivial]` witness: `Discrete Bool` is not a connected category. -/
theorem not_isConnected_discrete_bool :
    ¬ _root_.CategoryTheory.IsConnected (_root_.CategoryTheory.Discrete Bool) := by
  rw [isConnected_iff_nonempty_and_subsingleton_connectedComponents]
  rintro ⟨_, hsub⟩
  have hbij := ConnectedComponents.discreteEquiv Bool
  have : Nontrivial (_root_.CategoryTheory.ConnectedComponents
      (_root_.CategoryTheory.Discrete Bool)) := hbij.nontrivial
  exact false_of_nontrivial_of_subsingleton
    (_root_.CategoryTheory.ConnectedComponents (_root_.CategoryTheory.Discrete Bool))

end Cohesion

end PaperLib.CategoryTheory
