/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic

import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Categories Fibered and Cofibered in Groupoids and Right/Left Fibrations of Nerves

This module develops functors fibered and cofibered in groupoids between ordinary categories,
establishes opposite duality between the two notions, characterizes right and left fibrations of
nerves `nerveMap F : nerve C ⟶ nerve D` as functors fibered and cofibered in groupoids, connects
discrete fibrations and discrete opfibrations to right and left fibrations of nerves, and exhibits
a nontrivial separating witness on `SingleObj (Multiplicative ℤ) ⥤ Discrete PUnit.{1}`, all under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.InfinityCategory.IsFiberedInGroupoids`,
  `PaperLib.CategoryTheory.InfinityCategory.IsFiberedInGroupoids.chosenLiftObj`,
  `PaperLib.CategoryTheory.InfinityCategory.IsFiberedInGroupoids.chosenLiftHom`: functors fibered in
  groupoids and their chosen cartesian hom-lifts.
* `PaperLib.CategoryTheory.InfinityCategory.IsCofiberedInGroupoids`,
  `PaperLib.CategoryTheory.InfinityCategory.IsCofiberedInGroupoids.chosenLiftObj`,
  `PaperLib.CategoryTheory.InfinityCategory.IsCofiberedInGroupoids.chosenLiftHom`: functors
  cofibered in groupoids and their chosen cocartesian hom-lifts.

## Main results

* `PaperLib.CategoryTheory.InfinityCategory.isFiberedInGroupoids_op_iff`,
  `PaperLib.CategoryTheory.InfinityCategory.isCofiberedInGroupoids_op_iff`,
  `PaperLib.CategoryTheory.InfinityCategory.instIsFiberedInGroupoidsOfIsDiscreteFibration`,
  `PaperLib.CategoryTheory.InfinityCategory.instIsCofiberedInGroupoidsOfIsDiscreteOpfibration`:
  opposite duality and inclusions from discrete fibrations and discrete opfibrations.
* `PaperLib.CategoryTheory.InfinityCategory.rightFibration_nerveMap_iff`,
  `PaperLib.CategoryTheory.InfinityCategory.leftFibration_nerveMap_iff`,
  `PaperLib.CategoryTheory.InfinityCategory.rightFibration_nerveMap_of_isDiscreteFibration`,
  `PaperLib.CategoryTheory.InfinityCategory.leftFibration_nerveMap_of_isDiscreteOpfibration`:
  exact characterizations of right and left fibrations of nerves and bridges from discrete
  (op)fibrations.
* `PaperLib.CategoryTheory.InfinityCategory.singleObjIntToUnit_right_and_left_not_discrete`:
  separation witness on `SingleObj (Multiplicative ℤ) ⥤ Discrete PUnit.{1}` whose nerve map is
  both a right and a left fibration without the functor being a discrete (op)fibration.

## References

* J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies **170**, Princeton University
  Press, 2009, doi:10.1515/9781400830558.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra **175** (2002), 207–222,
  doi:10.1016/s0022-4049(02)00135-4.
* P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford University Press,
  2002, doi:10.1093/oso/9780198515982.001.0001.
* A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent theory*, in
  *Fundamental Algebraic Geometry*, Math. Surveys Monogr. **123**, Amer. Math. Soc., 2005
  (arXiv:math/0412512).
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Modern Birkhäuser Classics,
  Birkhäuser, 2009, doi:10.1007/978-3-0346-0189-4.
* E. Riehl and D. Verity, *Elements of Infinity-Category Theory*, Cambridge Studies in Advanced
  Mathematics **194**, Cambridge University Press, 2022, doi:10.1017/9781108936880.
-/

public section

open CategoryTheory MorphismProperty Opposite Simplicial

universe v v₁ v₂ u u₁ u₂

namespace PaperLib.CategoryTheory.InfinityCategory

/-! ### Functors fibered and cofibered in groupoids -/

section Defs

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- A functor `F : C ⥤ D` between categories is *fibered in groupoids* if every morphism
`u : d ⟶ F.obj c` in `D` lifts to a morphism `φ : c' ⟶ c` in `C` along `F`, and every morphism
`φ : c₁ ⟶ c₂` of `C` is strongly `F`-cartesian over its image. -/
class IsFiberedInGroupoids (F : C ⥤ D) : Prop where
  /-- Every morphism in `D` with codomain `F.obj c` admits a hom-lift with codomain `c`. -/
  exists_homLift :
    ∀ ⦃c : C⦄ ⦃d : D⦄ (u : d ⟶ F.obj c), ∃ (c' : C) (φ : c' ⟶ c), F.IsHomLift u φ
  /-- Every morphism in `C` is strongly `F`-cartesian over its image. -/
  isStronglyCartesian : ∀ ⦃c₁ c₂ : C⦄ (φ : c₁ ⟶ c₂), F.IsStronglyCartesian (F.map φ) φ

/-- Explicit characterization of `IsFiberedInGroupoids F` in terms of hom-lift existence and
strong cartesianness of all morphisms in `C`. -/
theorem isFiberedInGroupoids_iff (F : C ⥤ D) :
    IsFiberedInGroupoids F ↔
      (∀ ⦃c : C⦄ ⦃d : D⦄ (u : d ⟶ F.obj c), ∃ (c' : C) (φ : c' ⟶ c), F.IsHomLift u φ) ∧
        ∀ ⦃c₁ c₂ : C⦄ (φ : c₁ ⟶ c₂), F.IsStronglyCartesian (F.map φ) φ :=
  ⟨fun h ↦ ⟨h.exists_homLift, h.isStronglyCartesian⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A functor `F : C ⥤ D` between categories is *cofibered in groupoids* if every morphism
`u : F.obj c ⟶ d` in `D` lifts to a morphism `φ : c ⟶ c'` in `C` along `F`, and every morphism
`φ : c₁ ⟶ c₂` of `C` is strongly `F`-cocartesian over its image. -/
class IsCofiberedInGroupoids (F : C ⥤ D) : Prop where
  /-- Every morphism in `D` with domain `F.obj c` admits a hom-lift with domain `c`. -/
  exists_homLift :
    ∀ ⦃c : C⦄ ⦃d : D⦄ (u : F.obj c ⟶ d), ∃ (c' : C) (φ : c ⟶ c'), F.IsHomLift u φ
  /-- Every morphism in `C` is strongly `F`-cocartesian over its image. -/
  isStronglyCocartesian : ∀ ⦃c₁ c₂ : C⦄ (φ : c₁ ⟶ c₂), F.IsStronglyCocartesian (F.map φ) φ

/-- Explicit characterization of `IsCofiberedInGroupoids F` in terms of hom-lift existence and
strong cocartesianness of all morphisms in `C`. -/
theorem isCofiberedInGroupoids_iff (F : C ⥤ D) :
    IsCofiberedInGroupoids F ↔
      (∀ ⦃c : C⦄ ⦃d : D⦄ (u : F.obj c ⟶ d), ∃ (c' : C) (φ : c ⟶ c'), F.IsHomLift u φ) ∧
        ∀ ⦃c₁ c₂ : C⦄ (φ : c₁ ⟶ c₂), F.IsStronglyCocartesian (F.map φ) φ :=
  ⟨fun h ↦ ⟨h.exists_homLift, h.isStronglyCocartesian⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsFiberedInGroupoids

/-- Chosen domain object of a lift of `u : d ⟶ F.obj c` along `F`. -/
noncomputable def chosenLiftObj (F : C ⥤ D) [IsFiberedInGroupoids F] {c : C} {d : D}
    (u : d ⟶ F.obj c) : C :=
  (exists_homLift (F := F) u).choose

/-- Chosen morphism `chosenLiftObj F u ⟶ c` lifting `u : d ⟶ F.obj c` along `F`. -/
noncomputable def chosenLiftHom (F : C ⥤ D) [IsFiberedInGroupoids F] {c : C} {d : D}
    (u : d ⟶ F.obj c) : chosenLiftObj F u ⟶ c :=
  (exists_homLift (F := F) u).choose_spec.choose

/-- The chosen lift `chosenLiftHom F u` is an `F`-hom-lift of `u`. -/
instance isHomLift_chosenLiftHom (F : C ⥤ D) [IsFiberedInGroupoids F] {c : C} {d : D}
    (u : d ⟶ F.obj c) : F.IsHomLift u (chosenLiftHom F u) :=
  (exists_homLift (F := F) u).choose_spec.choose_spec

/-- The chosen lifted domain object `chosenLiftObj F u` lies strictly over `d`. -/
@[simp]
lemma obj_chosenLiftObj (F : C ⥤ D) [IsFiberedInGroupoids F] {c : C} {d : D}
    (u : d ⟶ F.obj c) : F.obj (chosenLiftObj F u) = d :=
  IsHomLift.domain_eq F u (chosenLiftHom F u)

/-- The image under `F` of `chosenLiftHom F u` equals `u` up to `eqToHom`. -/
@[simp]
lemma map_chosenLiftHom (F : C ⥤ D) [IsFiberedInGroupoids F] {c : C} {d : D}
    (u : d ⟶ F.obj c) :
    F.map (chosenLiftHom F u) = eqToHom (obj_chosenLiftObj F u) ≫ u := by
  simpa using IsHomLift.fac' F u (chosenLiftHom F u)

end IsFiberedInGroupoids

namespace IsCofiberedInGroupoids

/-- Chosen codomain object of a lift of `u : F.obj c ⟶ d` along `F`. -/
noncomputable def chosenLiftObj (F : C ⥤ D) [IsCofiberedInGroupoids F] {c : C} {d : D}
    (u : F.obj c ⟶ d) : C :=
  (exists_homLift (F := F) u).choose

/-- Chosen morphism `c ⟶ chosenLiftObj F u` lifting `u : F.obj c ⟶ d` along `F`. -/
noncomputable def chosenLiftHom (F : C ⥤ D) [IsCofiberedInGroupoids F] {c : C} {d : D}
    (u : F.obj c ⟶ d) : c ⟶ chosenLiftObj F u :=
  (exists_homLift (F := F) u).choose_spec.choose

/-- The chosen lift `chosenLiftHom F u` is an `F`-hom-lift of `u`. -/
instance isHomLift_chosenLiftHom (F : C ⥤ D) [IsCofiberedInGroupoids F] {c : C} {d : D}
    (u : F.obj c ⟶ d) : F.IsHomLift u (chosenLiftHom F u) :=
  (exists_homLift (F := F) u).choose_spec.choose_spec

/-- The chosen lifted codomain object `chosenLiftObj F u` lies strictly over `d`. -/
@[simp]
lemma obj_chosenLiftObj (F : C ⥤ D) [IsCofiberedInGroupoids F] {c : C} {d : D}
    (u : F.obj c ⟶ d) : F.obj (chosenLiftObj F u) = d :=
  IsHomLift.codomain_eq F u (chosenLiftHom F u)

/-- The image under `F` of `chosenLiftHom F u` equals `u` up to `eqToHom`. -/
@[simp]
lemma map_chosenLiftHom (F : C ⥤ D) [IsCofiberedInGroupoids F] {c : C} {d : D}
    (u : F.obj c ⟶ d) :
    F.map (chosenLiftHom F u) = u ≫ eqToHom (obj_chosenLiftObj F u).symm := by
  simpa using IsHomLift.fac' F u (chosenLiftHom F u)

end IsCofiberedInGroupoids

private lemma isHomLift_op_iff {F : C ⥤ D} {d₁ d₂ : D} {c₁ c₂ : C} (f : d₁ ⟶ d₂) (φ : c₁ ⟶ c₂) :
    F.op.IsHomLift f.op φ.op ↔ F.IsHomLift f φ where
  mp h := by
    have hd : F.obj c₂ = d₂ := congrArg Opposite.unop (IsHomLift.domain_eq F.op f.op φ.op)
    have hc : F.obj c₁ = d₁ := congrArg Opposite.unop (IsHomLift.codomain_eq F.op f.op φ.op)
    cases hd; cases hc
    have hfac := congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift F.op f.op φ.op)
    dsimp at hfac
    rw [hfac]
    infer_instance
  mpr h := by
    subst_hom_lift F f φ
    exact Functor.IsHomLift.map φ.op

private lemma isStronglyCartesian_op_iff (F : C ⥤ D) {c₁ c₂ : C} (φ : c₁ ⟶ c₂) :
    F.op.IsStronglyCartesian (F.op.map φ.op) φ.op ↔ F.IsStronglyCocartesian (F.map φ) φ where
  mp h := ⟨fun {b'} g φ' hφ' ↦ by
    have hlift : F.op.IsHomLift (g.op ≫ F.op.map φ.op) φ'.op := (isHomLift_op_iff _ _).2 hφ'
    obtain ⟨χ, ⟨hχ₁, hχ₂⟩, huniq⟩ :=
      Functor.IsStronglyCartesian.universal_property' (p := F.op) (f := F.op.map φ.op)
        (φ := φ.op) g.op φ'.op
    refine ⟨χ.unop, ⟨(isHomLift_op_iff g χ.unop).1 hχ₁, Quiver.Hom.op_inj hχ₂⟩,
      fun ψ ⟨hψ₁, hψ₂⟩ ↦ Quiver.Hom.op_inj (huniq ψ.op ⟨(isHomLift_op_iff g ψ).2 hψ₁, ?_⟩)⟩
    simpa using congrArg Quiver.Hom.op hψ₂⟩
  mpr h := ⟨fun {a'} g φ' hφ' ↦ by
    have hlift : F.IsHomLift (F.map φ ≫ g.unop) φ'.unop := (isHomLift_op_iff _ _).1 hφ'
    obtain ⟨χ, ⟨hχ₁, hχ₂⟩, huniq⟩ :=
      Functor.IsStronglyCocartesian.universal_property' (p := F) (f := F.map φ)
        (φ := φ) g.unop φ'.unop
    refine ⟨χ.op, ⟨(isHomLift_op_iff g.unop χ).2 hχ₁, Quiver.Hom.unop_inj hχ₂⟩,
      fun ψ ⟨hψ₁, hψ₂⟩ ↦ Quiver.Hom.unop_inj (huniq ψ.unop ⟨(isHomLift_op_iff g.unop ψ.unop).1 hψ₁,
        ?_⟩)⟩
    simpa using congrArg Quiver.Hom.unop hψ₂⟩

private lemma isStronglyCocartesian_op_iff (F : C ⥤ D) {c₁ c₂ : C} (φ : c₁ ⟶ c₂) :
    F.op.IsStronglyCocartesian (F.op.map φ.op) φ.op ↔ F.IsStronglyCartesian (F.map φ) φ where
  mp h := ⟨fun {a'} g φ' hφ' ↦ by
    have hlift : F.op.IsHomLift (F.op.map φ.op ≫ g.op) φ'.op := (isHomLift_op_iff _ _).2 hφ'
    obtain ⟨χ, ⟨hχ₁, hχ₂⟩, huniq⟩ :=
      Functor.IsStronglyCocartesian.universal_property' (p := F.op) (f := F.op.map φ.op)
        (φ := φ.op) g.op φ'.op
    refine ⟨χ.unop, ⟨(isHomLift_op_iff g χ.unop).1 hχ₁, Quiver.Hom.op_inj hχ₂⟩,
      fun ψ ⟨hψ₁, hψ₂⟩ ↦ Quiver.Hom.op_inj (huniq ψ.op ⟨(isHomLift_op_iff g ψ).2 hψ₁, ?_⟩)⟩
    simpa using congrArg Quiver.Hom.op hψ₂⟩
  mpr h := ⟨fun {b'} g φ' hφ' ↦ by
    have hlift : F.IsHomLift (g.unop ≫ F.map φ) φ'.unop := (isHomLift_op_iff _ _).1 hφ'
    obtain ⟨χ, ⟨hχ₁, hχ₂⟩, huniq⟩ :=
      Functor.IsStronglyCartesian.universal_property' (p := F) (f := F.map φ)
        (φ := φ) g.unop φ'.unop
    refine ⟨χ.op, ⟨(isHomLift_op_iff g.unop χ).2 hχ₁, Quiver.Hom.unop_inj hχ₂⟩,
      fun ψ ⟨hψ₁, hψ₂⟩ ↦ Quiver.Hom.unop_inj (huniq ψ.unop ⟨(isHomLift_op_iff g.unop ψ.unop).1 hψ₁,
        ?_⟩)⟩
    simpa using congrArg Quiver.Hom.unop hψ₂⟩

/-- The opposite functor `F.op` is fibered in groupoids if and only if `F` is cofibered in
groupoids. -/
@[grind =]
theorem isFiberedInGroupoids_op_iff (F : C ⥤ D) :
    IsFiberedInGroupoids F.op ↔ IsCofiberedInGroupoids F where
  mp h := ⟨fun {c d} u ↦ by
      obtain ⟨c', φ, hφ⟩ := h.exists_homLift (c := op c) (d := op d) u.op
      exact ⟨c'.unop, φ.unop, (isHomLift_op_iff u φ.unop).1 hφ⟩,
    fun {_ _} φ ↦ (isStronglyCartesian_op_iff F φ).1 (h.isStronglyCartesian φ.op)⟩
  mpr h := ⟨fun {c d} u ↦ by
      obtain ⟨c', φ, hφ⟩ := h.exists_homLift (c := c.unop) (d := d.unop) u.unop
      exact ⟨op c', φ.op, (isHomLift_op_iff u.unop φ).2 hφ⟩,
    fun {_ _} φ ↦ (isStronglyCartesian_op_iff F φ.unop).2 (h.isStronglyCocartesian φ.unop)⟩

/-- The opposite functor `F.op` is cofibered in groupoids if and only if `F` is fibered in
groupoids. -/
@[grind =]
theorem isCofiberedInGroupoids_op_iff (F : C ⥤ D) :
    IsCofiberedInGroupoids F.op ↔ IsFiberedInGroupoids F where
  mp h := ⟨fun {c d} u ↦ by
      obtain ⟨c', φ, hφ⟩ := h.exists_homLift (c := op c) (d := op d) u.op
      exact ⟨c'.unop, φ.unop, (isHomLift_op_iff u φ.unop).1 hφ⟩,
    fun {_ _} φ ↦ (isStronglyCocartesian_op_iff F φ).1 (h.isStronglyCocartesian φ.op)⟩
  mpr h := ⟨fun {c d} u ↦ by
      obtain ⟨c', φ, hφ⟩ := h.exists_homLift (c := c.unop) (d := d.unop) u.unop
      exact ⟨op c', φ.op, (isHomLift_op_iff u.unop φ).2 hφ⟩,
    fun {_ _} φ ↦ (isStronglyCocartesian_op_iff F φ.unop).2 (h.isStronglyCartesian φ.unop)⟩

/-- Every discrete fibration is fibered in groupoids. -/
instance instIsFiberedInGroupoidsOfIsDiscreteFibration (F : C ⥤ D) [F.IsDiscreteFibration] :
    IsFiberedInGroupoids F where
  exists_homLift _ _ u := ⟨Functor.IsDiscreteFibration.liftObj F _ u,
    Functor.IsDiscreteFibration.liftHom F _ u, inferInstance⟩
  isStronglyCartesian _ _ φ := Functor.IsDiscreteFibration.isStronglyCartesian F (F.map φ) φ

/-- Every discrete opfibration is cofibered in groupoids. -/
instance instIsCofiberedInGroupoidsOfIsDiscreteOpfibration (F : C ⥤ D) [F.IsDiscreteOpfibration] :
    IsCofiberedInGroupoids F where
  exists_homLift _ _ u := ⟨Functor.IsDiscreteOpfibration.liftObj F _ u,
    Functor.IsDiscreteOpfibration.liftHom F _ u, inferInstance⟩
  isStronglyCocartesian _ _ φ := Functor.IsDiscreteOpfibration.isStronglyCocartesian F (F.map φ) φ

end Defs

/-! ### Nerves of categories fibered and cofibered in groupoids -/

section NerveFib

open SSet

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

private lemma δ₀_mk₁_eq {x y : C} (f : x ⟶ y) :
    (nerve C).δ (0 : Fin 2) (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ y :=
  ComposableArrows.ext₀ rfl

private lemma mk₀_injective {x y : C} (h : ComposableArrows.mk₀ x = ComposableArrows.mk₀ y) :
    x = y :=
  congrArg (fun z : ComposableArrows C 0 ↦ z.obj 0) h

private lemma mk₁_eq_mk₁_same {x y : C} {f g : x ⟶ y}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g := by
  obtain ⟨h₁, h₂, hfg⟩ := (Arrow.mk_eq_mk_iff _ _).1 (ComposableArrows.mk₁_eq_mk₁_iff.1 h)
  cases h₁; cases h₂
  simpa using hfg

private lemma eq_of_mk₁_eq_of_cod {x₁ x₂ y : C} {f : x₁ ⟶ y} {g : x₂ ⟶ y}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    ∃ hx : x₁ = x₂, f = eqToHom hx ≫ g := by
  obtain ⟨hx, hy, hfg⟩ := (Arrow.mk_eq_mk_iff _ _).1 (ComposableArrows.mk₁_eq_mk₁_iff.1 h)
  cases hy
  simp only [eqToHom_refl, Category.comp_id] at hfg
  exact ⟨hx, hfg⟩

private lemma eq_of_mk₁_eq {x₁ y₁ x₂ y₂ : C} {f : x₁ ⟶ y₁} {g : x₂ ⟶ y₂}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) :
    ∃ (hx : x₁ = x₂) (hy : y₁ = y₂), f = eqToHom hx ≫ g ≫ eqToHom hy.symm :=
  (Arrow.mk_eq_mk_iff _ _).1 (ComposableArrows.mk₁_eq_mk₁_iff.1 h)

private lemma nerveMap_app_mk₂ (F : C ⥤ D) {x₀ x₁ x₂ : C} (f : x₀ ⟶ x₁) (g : x₁ ⟶ x₂) :
    (nerveMap F).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) =
      ComposableArrows.mk₂ (F.map f) (F.map g) :=
  ComposableArrows.ext₂_of_arrow rfl rfl

private lemma nerveMap_app_mk₃ (F : C ⥤ D) {x₀ x₁ x₂ x₃ : C}
    (f : x₀ ⟶ x₁) (g : x₁ ⟶ x₂) (h : x₂ ⟶ x₃) :
    (nerveMap F).app (op ⦋3⦌) (ComposableArrows.mk₃ f g h) =
      ComposableArrows.mk₃ (F.map f) (F.map g) (F.map h) := by
  refine IsStrictSegal.ext_of_δ_zero_of_δ_last (X := nerve D) ?_ ?_
  · rw [← δ_naturality_apply (nerveMap F) 0 (ComposableArrows.mk₃ f g h),
      nerve.δ₀_mk₃_eq, nerveMap_app_mk₂, nerve.δ₀_mk₃_eq]
  · change (nerve D).δ 3 ((nerveMap F).app (op ⦋3⦌) (ComposableArrows.mk₃ f g h)) =
      (nerve D).δ 3 (ComposableArrows.mk₃ (F.map f) (F.map g) (F.map h))
    rw [← δ_naturality_apply (nerveMap F) 3 (ComposableArrows.mk₃ f g h),
      nerve.δ₃_mk₃_eq, nerveMap_app_mk₂, nerve.δ₃_mk₃_eq]

private lemma nerveMap_app_eq_δ_of_comm {F : C ⥤ D} {m : ℕ}
    {g : Δ[m] ⟶ nerve C} {b : Δ[m + 1] ⟶ nerve D} {j : Fin (m + 2)}
    (hcomm : g ≫ nerveMap F = stdSimplex.δ j ≫ b) :
    (nerveMap F).app (op ⦋m⦌) (SSet.yonedaEquiv g) =
      (nerve D).δ j (SSet.yonedaEquiv b) := by
  have h := congrArg SSet.yonedaEquiv hcomm
  rwa [SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp] at h

private lemma nerveMap_opIso_comm (F : C ⥤ D) :
    (nerve.opIso C).hom ≫ opFunctor.map (nerveMap F) =
      nerveMap F.op ≫ (nerve.opIso D).hom := by
  ext ⟨k⟩ G
  induction k using SimplexCategory.rec with | _ n
  apply (nerve D).opObjEquiv.injective
  let C1 : ComposableArrows C n := (nerve C).opObjEquiv ((nerve.opIso C).hom.app (op ⦋n⦌) G)
  let LHS : ComposableArrows D n := (F.mapComposableArrows n).obj C1
  let RHS : ComposableArrows D n :=
    (nerve D).opObjEquiv ((nerve.opIso D).hom.app (op ⦋n⦌) ((F.op.mapComposableArrows n).obj G))
  change LHS = RHS
  refine ComposableArrows.ext_of_totalArrow fun i j hij ↦ ?_
  rw [ComposableArrows.totalArrow_mapComposableArrows_obj F C1 i j hij,
    ComposableArrows.totalArrow_def C1 i j hij, ComposableArrows.totalArrow_def RHS i j hij]
  have hobj (t : Fin (n + 1)) : F.obj (C1.obj t) = RHS.obj t :=
    (congrArg F.obj (nerve.opIso_hom_app_obj C G t)).trans
      (nerve.opIso_hom_app_obj D ((F.op.mapComposableArrows n).obj G) t).symm
  have hmapC := nerve.opIso_hom_app_map C G hij
  have hmapD := nerve.opIso_hom_app_map D ((F.op.mapComposableArrows n).obj G) hij
  refine Quiver.Total.ext (hobj i) (hobj j) ?_
  apply (conj_eqToHom_iff_heq (F.map (C1.map (homOfLE hij))) (RHS.map (homOfLE hij))
    (hobj i) (hobj j)).1
  dsimp [RHS, C1]
  rw [hmapC, hmapD, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

private lemma exists_homLift_of_rightFibration_nerveMap (F : C ⥤ D)
    [HasLiftingProperty Λ[1, 1].ι (nerveMap F)]
    {c : C} {d : D} (u : d ⟶ F.obj c) :
    ∃ (c' : C) (φ : c' ⟶ c), F.IsHomLift u φ := by
  obtain ⟨e, he₀, heF⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ (nerveMap F)
    (ComposableArrows.mk₀ c) (ComposableArrows.mk₁ u) (by rw [δ₀_mk₁_eq, nerveMap_app_mk₀])
  obtain ⟨c', c'', φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : c'' = c := mk₀_injective ((δ₀_mk₁_eq φ).symm.trans he₀)
  rw [nerveMap_app_mk₁] at heF
  obtain ⟨rfl, hφu⟩ := eq_of_mk₁_eq_of_cod heF
  simp only [eqToHom_refl, Category.id_comp] at hφu
  exact ⟨c', φ, hφu ▸ inferInstance⟩

private lemma isStronglyCartesian_of_rightFibration_nerveMap (F : C ⥤ D)
    [HasLiftingProperty Λ[2, 2].ι (nerveMap F)] [HasLiftingProperty Λ[3, 3].ι (nerveMap F)]
    {c₁ c₂ : C} (φ : c₁ ⟶ c₂) :
    F.IsStronglyCartesian (F.map φ) φ := by
  refine ⟨fun {c₀} g ψ hψ ↦ ?_⟩
  -- Step 1: obtain a factorization `χ ≫ φ = ψ` over `g` by filling `Λ[2, 2]`.
  have hψ_eq : F.map ψ = g ≫ F.map φ :=
    (IsHomLift.eq_of_isHomLift F (g ≫ F.map φ) ψ).symm
  obtain ⟨χ_e, ⟨c_tri⟩, hχ_map⟩ := Edge.exists_compStruct_of_hasLiftingProperty_horn₂₂
    (nerveMap F) (nerve.edgeMk φ) (nerve.edgeMk ψ) (ComposableArrows.mk₂ g (F.map φ))
    (by rw [nerve.δ₀_mk₂_eq, nerve.edgeMk_edge, nerveMap_app_mk₁])
    (by rw [nerve.δ₁_mk₂_eq, nerve.edgeMk_edge, nerveMap_app_mk₁, hψ_eq])
  obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective χ_e
  have hχ_fac : χ ≫ φ = ψ := (nerve.nonempty_compStruct_iff χ φ ψ).1 ⟨c_tri⟩
  rw [nerve.edgeMk_edge, nerveMap_app_mk₁, nerve.δ₂_mk₂_eq] at hχ_map
  have hχg : F.map χ = g := mk₁_eq_mk₁_same hχ_map
  refine ⟨χ, ⟨hχg ▸ inferInstance, hχ_fac⟩, fun χ' ⟨hχ'₁, hχ'₂⟩ ↦ ?_⟩
  -- Step 2: deduce uniqueness `χ' = χ` by filling a `Λ[3, 3]` horn in `nerve C`.
  have hχ'_eq : F.map χ' = g := (IsHomLift.eq_of_isHomLift F g χ').symm
  let w0 : Fin 4 → (nerve C) _⦋2⦌ :=
    ![ComposableArrows.mk₂ χ φ, ComposableArrows.mk₂ χ' φ,
      ComposableArrows.mk₂ (𝟙 c₀) ψ, ComposableArrows.mk₂ (𝟙 c₀) ψ]
  let w : ∀ (j : Fin 4), j ≠ (3 : Fin 4) → (Δ[2] ⟶ nerve C) := fun j _ ↦
    SSet.yonedaEquiv.symm (w0 j)
  have hw : horn.IsCompatible w := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    fin_cases j <;> fin_cases k <;> try contradiction
    · exact (nerve.δ₀_mk₂_eq χ φ).trans (nerve.δ₀_mk₂_eq χ' φ).symm
    · change (nerve C).δ 1 (ComposableArrows.mk₂ χ φ) =
        (nerve C).δ 0 (ComposableArrows.mk₂ (𝟙 c₀) ψ)
      rw [nerve.δ₁_mk₂_eq, nerve.δ₀_mk₂_eq, hχ_fac]
    · change (nerve C).δ 1 (ComposableArrows.mk₂ χ' φ) =
        (nerve C).δ 1 (ComposableArrows.mk₂ (𝟙 c₀) ψ)
      rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq, Category.id_comp, hχ'₂]
  let b0 : (nerve D) _⦋3⦌ := ComposableArrows.mk₃ (𝟙 (F.obj c₀)) g (F.map φ)
  let b : Δ[3] ⟶ nerve D := SSet.yonedaEquiv.symm b0
  have sq : CommSq hw.desc Λ[3, 3].ι (nerveMap F) b := ⟨horn.hom_ext' fun j hj ↦ by
    rw [hw.ι_desc_assoc, horn.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
    dsimp [w, b]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    fin_cases j
    · change (nerveMap F).app (op ⦋2⦌) (ComposableArrows.mk₂ χ φ) = (nerve D).δ 0 b0
      rw [nerveMap_app_mk₂, hχg, nerve.δ₀_mk₃_eq]
    · change (nerveMap F).app (op ⦋2⦌) (ComposableArrows.mk₂ χ' φ) = (nerve D).δ 1 b0
      rw [nerveMap_app_mk₂, hχ'_eq, nerve.δ₁_mk₃_eq, Category.id_comp]
    · change (nerveMap F).app (op ⦋2⦌) (ComposableArrows.mk₂ (𝟙 c₀) ψ) = (nerve D).δ 2 b0
      rw [nerveMap_app_mk₂, F.map_id, hψ_eq, nerve.δ₂_mk₃_eq]
    · exact absurd rfl hj⟩
  let σ₃ : (nerve C) _⦋3⦌ := SSet.yonedaEquiv sq.lift
  have hface (j : Fin 4) (hj : j ≠ 3) : (nerve C).δ j σ₃ = w0 j := by
    change (nerve C).δ j (SSet.yonedaEquiv sq.lift) = w0 j
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (3 : Fin 4) j hj,
      sq.fac_left, hw.ι_desc]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨_, _, _, _, r₀, r₁, r₂, hσ₃⟩ := ComposableArrows.mk₃_surjective σ₃
  have hd₀ : ComposableArrows.mk₂ r₁ r₂ = ComposableArrows.mk₂ χ φ := by
    have h := hface 0 (by decide)
    change _ = ComposableArrows.mk₂ χ φ at h
    rwa [hσ₃, nerve.δ₀_mk₃_eq] at h
  have hd₁ : ComposableArrows.mk₂ (r₀ ≫ r₁) r₂ = ComposableArrows.mk₂ χ' φ := by
    have h := hface 1 (by decide)
    change _ = ComposableArrows.mk₂ χ' φ at h
    rwa [hσ₃, nerve.δ₁_mk₃_eq] at h
  have hd₂ : ComposableArrows.mk₂ r₀ (r₁ ≫ r₂) = ComposableArrows.mk₂ (𝟙 c₀) ψ := by
    have h := hface 2 (by decide)
    change _ = ComposableArrows.mk₂ (𝟙 c₀) ψ at h
    rwa [hσ₃, nerve.δ₂_mk₃_eq] at h
  have h_id : ComposableArrows.mk₁ r₀ = ComposableArrows.mk₁ (𝟙 c₀) := by
    have h := congrArg ((nerve C).δ 2) hd₂
    rwa [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h
  have h_r₁ : ComposableArrows.mk₁ r₁ = ComposableArrows.mk₁ χ := by
    have h := congrArg ((nerve C).δ 2) hd₀
    rwa [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h
  have h_r₀₁ : ComposableArrows.mk₁ (r₀ ≫ r₁) = ComposableArrows.mk₁ χ' := by
    have h := congrArg ((nerve C).δ 2) hd₁
    rwa [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h
  obtain ⟨rfl, rfl, hr₀⟩ := eq_of_mk₁_eq h_id
  simp only [eqToHom_refl, Category.comp_id] at hr₀
  subst hr₀
  rw [Category.id_comp] at h_r₀₁
  exact mk₁_eq_mk₁_same (h_r₀₁.symm.trans h_r₁)

private lemma isFiberedInGroupoids_of_rightFibration_nerveMap (F : C ⥤ D)
    [RightFibration (nerveMap F)] : IsFiberedInGroupoids F := by
  have : HasLiftingProperty Λ[1, 1].ι (nerveMap F) :=
    (rightFibration_iff_hasLiftingProperty (nerveMap F)).1 inferInstance (1 : Fin 2) (by decide)
  have : HasLiftingProperty Λ[2, 2].ι (nerveMap F) :=
    (rightFibration_iff_hasLiftingProperty (nerveMap F)).1 inferInstance (2 : Fin 3) (by decide)
  have : HasLiftingProperty Λ[3, 3].ι (nerveMap F) :=
    (rightFibration_iff_hasLiftingProperty (nerveMap F)).1 inferInstance (3 : Fin 4) (by decide)
  exact ⟨fun {_ _} u ↦ exists_homLift_of_rightFibration_nerveMap F u,
    fun {_ _} φ ↦ isStronglyCartesian_of_rightFibration_nerveMap F φ⟩

private lemma hasLiftingProperty_horn_one_one_nerveMap (F : C ⥤ D)
    [hF : IsFiberedInGroupoids F] :
    HasLiftingProperty Λ[1, 1].ι (nerveMap F) := by
  rw [hasLiftingProperty_horn_ι_iff]
  intro f _ b comm
  let x₀ : (nerve C) _⦋0⦌ := SSet.yonedaEquiv (f 0 (by decide))
  let c₀ : C := nerveEquiv x₀
  have hx₀ : ComposableArrows.mk₀ c₀ = x₀ := nerveEquiv.symm_apply_apply x₀
  obtain ⟨d₀, d₁, u, hb⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv b)
  have hcod : d₁ = F.obj c₀ := by
    have hw := nerveMap_app_eq_δ_of_comm (comm 0 (by decide))
    rw [hb, δ₀_mk₁_eq] at hw
    change (nerveMap F).app (op ⦋0⦌) x₀ = ComposableArrows.mk₀ d₁ at hw
    rw [← hx₀, nerveMap_app_mk₀] at hw
    exact (mk₀_injective hw).symm
  subst hcod
  obtain ⟨c', φ, _⟩ := hF.exists_homLift u
  have hd₀ : F.obj c' = d₀ := IsHomLift.domain_eq F u φ
  subst hd₀
  have hφu : F.map φ = u := (IsHomLift.eq_of_isHomLift F u φ).symm
  let l₁ : (nerve C) _⦋1⦌ := ComposableArrows.mk₁ φ
  refine ⟨SSet.yonedaEquiv.symm l₁, fun j hj ↦ ?_, ?_⟩
  · obtain rfl : j = 0 := by fin_cases j <;> simp_all
    rw [stdSimplex.δ_comp_yonedaEquiv_symm (x := l₁)]
    exact SSet.yonedaEquiv.injective
      ((Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve C)) _).trans
        ((δ₀_mk₁_eq φ).trans hx₀))
  · rw [SSet.yonedaEquiv_symm_comp (x := l₁), nerveMap_app_mk₁, hφu, ← hb,
      Equiv.symm_apply_apply]

private lemma hasLiftingProperty_horn_two_two_nerveMap (F : C ⥤ D)
    [hF : IsFiberedInGroupoids F] :
    HasLiftingProperty Λ[2, 2].ι (nerveMap F) := by
  rw [hasLiftingProperty_horn_ι_iff]
  intro f hf b comm
  let e₀ := SSet.yonedaEquiv (f 0 (by decide))
  let e₁ := SSet.yonedaEquiv (f 1 (by decide))
  obtain ⟨c₁, c₂, φ, he₀⟩ := ComposableArrows.mk₁_surjective e₀
  obtain ⟨c₀, c₂', ψ, he₁⟩ := ComposableArrows.mk₁_surjective e₁
  have hc₂ : c₂ = c₂' := by
    have hcomp := congrArg SSet.yonedaEquiv
      (hf.δ_pred_comp 0 1 (by decide) (by decide) (by decide))
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hcomp
    change (nerve C).δ 0 e₀ = (nerve C).δ 0 e₁ at hcomp
    rw [he₀, he₁, δ₀_mk₁_eq, δ₀_mk₁_eq] at hcomp
    exact mk₀_injective hcomp
  subst hc₂
  obtain ⟨d₀, d₁, d₂, u, v, hb⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv b)
  have hw₀ : ComposableArrows.mk₁ (F.map φ) = ComposableArrows.mk₁ v := by
    have h := nerveMap_app_eq_δ_of_comm (comm 0 (by decide))
    rw [hb, nerve.δ₀_mk₂_eq] at h
    change (nerveMap F).app _ e₀ = _ at h
    rwa [he₀, nerveMap_app_mk₁] at h
  have hw₁ : ComposableArrows.mk₁ (F.map ψ) = ComposableArrows.mk₁ (u ≫ v) := by
    have h := nerveMap_app_eq_δ_of_comm (comm 1 (by decide))
    rw [hb, nerve.δ₁_mk₂_eq] at h
    change (nerveMap F).app _ e₁ = _ at h
    rwa [he₁, nerveMap_app_mk₁] at h
  obtain ⟨hd₁, hd₂, hv⟩ := eq_of_mk₁_eq hw₀
  cases hd₁; cases hd₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hv
  subst hv
  obtain ⟨hd₀, _, huv⟩ := eq_of_mk₁_eq hw₁
  cases hd₀
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at huv
  have : F.IsStronglyCartesian (F.map φ) φ := hF.isStronglyCartesian φ
  have : F.IsHomLift (u ≫ F.map φ) ψ := huv ▸ inferInstance
  obtain ⟨g, ⟨_, hg₂⟩, -⟩ :=
    Functor.IsStronglyCartesian.universal_property' (p := F) (f := F.map φ) (φ := φ) u ψ
  have hgu : F.map g = u := (IsHomLift.eq_of_isHomLift F u g).symm
  let l₂ : (nerve C) _⦋2⦌ := ComposableArrows.mk₂ g φ
  refine ⟨SSet.yonedaEquiv.symm l₂, fun j hj ↦ ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm (x := l₂)]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve C))]
    fin_cases j
    · exact (nerve.δ₀_mk₂_eq g φ).trans he₀.symm
    · exact (nerve.δ₁_mk₂_eq g φ).trans ((congrArg ComposableArrows.mk₁ hg₂).trans he₁.symm)
    · exact absurd rfl hj
  · rw [SSet.yonedaEquiv_symm_comp (x := l₂), nerveMap_app_mk₂, hgu, ← hb,
      Equiv.symm_apply_apply]

private lemma hasLiftingProperty_horn_three_three_nerveMap (F : C ⥤ D)
    [hF : IsFiberedInGroupoids F] :
    HasLiftingProperty Λ[3, 3].ι (nerveMap F) := by
  rw [hasLiftingProperty_horn_ι_iff]
  intro f hf b comm
  -- Step 1: unpack the three 2-faces of the horn in `nerve C` and match shared edges.
  let s₀ := SSet.yonedaEquiv (f 0 (by decide))
  let s₁ := SSet.yonedaEquiv (f 1 (by decide))
  let s₂ := SSet.yonedaEquiv (f 2 (by decide))
  obtain ⟨c₁, c₂, c₃, g₂, g₃, hs₀⟩ := ComposableArrows.mk₂_surjective s₀
  obtain ⟨c₀, c₂', c₃', h, g₃', hs₁⟩ := ComposableArrows.mk₂_surjective s₁
  obtain ⟨c₀', c₁', c₂'', g₁, g₂₃, hs₂⟩ := ComposableArrows.mk₂_surjective s₂
  have hc₀₁ : (nerve C).δ 0 s₀ = (nerve C).δ 0 s₁ := by
    have hcomp := congrArg SSet.yonedaEquiv
      (hf.δ_pred_comp 0 1 (by decide) (by decide) (by decide))
    rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hcomp
  have hc₀₂ : (nerve C).δ 1 s₀ = (nerve C).δ 0 s₂ := by
    have hcomp := congrArg SSet.yonedaEquiv
      (hf.δ_pred_comp 0 2 (by decide) (by decide) (by decide))
    rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hcomp
  have hc₁₂ : (nerve C).δ 1 s₁ = (nerve C).δ 1 s₂ := by
    have hcomp := congrArg SSet.yonedaEquiv
      (hf.δ_pred_comp 1 2 (by decide) (by decide) (by decide))
    rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at hcomp
  rw [hs₀, hs₁, nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq] at hc₀₁
  rw [hs₀, hs₂, nerve.δ₁_mk₂_eq, nerve.δ₀_mk₂_eq] at hc₀₂
  rw [hs₁, hs₂, nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at hc₁₂
  obtain ⟨rfl, rfl, hg₃'⟩ := eq_of_mk₁_eq hc₀₁
  obtain ⟨rfl, rfl, hg₂₃⟩ := eq_of_mk₁_eq hc₀₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg₃' hg₂₃
  subst hg₃' hg₂₃
  obtain ⟨rfl, _, hh_comp⟩ := eq_of_mk₁_eq hc₁₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hh_comp
  -- Step 2: match the image faces with the base 3-simplex `b` and use strong cartesianness.
  obtain ⟨d₀, d₁, d₂, d₃, u₁, u₂, u₃, hb⟩ :=
    ComposableArrows.mk₃_surjective (SSet.yonedaEquiv b)
  have hw₀ : ComposableArrows.mk₂ (F.map g₂) (F.map g₃) = ComposableArrows.mk₂ u₂ u₃ := by
    have hw := nerveMap_app_eq_δ_of_comm (comm 0 (by decide))
    rw [hb, nerve.δ₀_mk₃_eq] at hw
    change (nerveMap F).app _ s₀ = _ at hw
    rwa [hs₀, nerveMap_app_mk₂] at hw
  have hw₁ : ComposableArrows.mk₂ (F.map h) (F.map g₃) =
      ComposableArrows.mk₂ (u₁ ≫ u₂) u₃ := by
    have hw := nerveMap_app_eq_δ_of_comm (comm 1 (by decide))
    rw [hb, nerve.δ₁_mk₃_eq] at hw
    change (nerveMap F).app _ s₁ = _ at hw
    rwa [hs₁, nerveMap_app_mk₂] at hw
  have hw₂ : ComposableArrows.mk₂ (F.map g₁) (F.map (g₂ ≫ g₃)) =
      ComposableArrows.mk₂ u₁ (u₂ ≫ u₃) := by
    have hw := nerveMap_app_eq_δ_of_comm (comm 2 (by decide))
    rw [hb, nerve.δ₂_mk₃_eq] at hw
    change (nerveMap F).app _ s₂ = _ at hw
    rwa [hs₂, nerveMap_app_mk₂] at hw
  have hw₀_2 := congrArg ((nerve D).δ 2) hw₀
  have hw₀_0 := congrArg ((nerve D).δ 0) hw₀
  have hw₂_2 := congrArg ((nerve D).δ 2) hw₂
  have hw₁_2 := congrArg ((nerve D).δ 2) hw₁
  simp only [nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq] at hw₀_2 hw₀_0 hw₂_2 hw₁_2
  obtain ⟨hd₁, hd₂, hu₂⟩ := eq_of_mk₁_eq hw₀_2
  cases hd₁; cases hd₂
  obtain ⟨_, hd₃, hu₃⟩ := eq_of_mk₁_eq hw₀_0
  cases hd₃
  obtain ⟨hd₀, _, hu₁⟩ := eq_of_mk₁_eq hw₂_2
  cases hd₀
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hu₁ hu₂ hu₃
  subst hu₁ hu₂ hu₃
  have hh_map : F.map h = F.map (g₁ ≫ g₂) := by
    rw [F.map_comp]
    exact mk₁_eq_mk₁_same hw₁_2
  have : F.IsStronglyCartesian (F.map g₃) g₃ := hF.isStronglyCartesian g₃
  have : F.IsHomLift (F.map (g₁ ≫ g₂)) h := hh_map ▸ inferInstance
  have hg₁₂ : h = g₁ ≫ g₂ :=
    Functor.IsStronglyCartesian.ext F (F.map g₃) g₃ (F.map (g₁ ≫ g₂))
      (by rw [Category.assoc, hh_comp])
  subst hg₁₂
  -- Step 3: assemble the 3-simplex filler `(g₁, g₂, g₃)`.
  let l₃ : (nerve C) _⦋3⦌ := ComposableArrows.mk₃ g₁ g₂ g₃
  refine ⟨SSet.yonedaEquiv.symm l₃, fun j hj ↦ ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm (x := l₃)]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve C))]
    fin_cases j
    · exact (nerve.δ₀_mk₃_eq g₁ g₂ g₃).trans hs₀.symm
    · exact (nerve.δ₁_mk₃_eq g₁ g₂ g₃).trans hs₁.symm
    · exact (nerve.δ₂_mk₃_eq g₁ g₂ g₃).trans hs₂.symm
    · exact absurd rfl hj
  · rw [SSet.yonedaEquiv_symm_comp (x := l₃), nerveMap_app_mk₃, ← hb,
      Equiv.symm_apply_apply]

private lemma rightFibration_nerveMap_of_isFiberedInGroupoids (F : C ⥤ D)
    [IsFiberedInGroupoids F] : RightFibration (nerveMap F) := by
  rw [rightFibration_iff_hasLiftingProperty]
  intro m i hi
  obtain _ | m := m
  · fin_cases i
    exact absurd hi (by decide)
  by_cases hlt : i < Fin.last (m + 1)
  · exact (mem_innerFibrations (nerveMap F)) _ (horn_ι_mem_innerHornInclusions hi hlt)
  obtain rfl : i = Fin.last (m + 1) := le_antisymm (Fin.le_last i) (not_lt.1 hlt)
  obtain _ | _ | _ | m := m
  · exact hasLiftingProperty_horn_one_one_nerveMap F
  · exact hasLiftingProperty_horn_two_two_nerveMap F
  · exact hasLiftingProperty_horn_three_three_nerveMap F
  · change HasLiftingProperty Λ[m + 4, Fin.last (m + 4)].ι (nerveMap F)
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨σ, hσ, -⟩ := existsUnique_horn_extension_of_isCoskeletal (X := nerve C)
      (k := 2) (m := m + 4) (by omega) (Fin.last (m + 4)) a
    obtain ⟨_, -, huniqD⟩ := existsUnique_horn_extension_of_isCoskeletal (X := nerve D)
      (k := 2) (m := m + 4) (by omega) (Fin.last (m + 4)) (a ≫ nerveMap F)
    have hσF : Λ[m + 4, Fin.last (m + 4)].ι ≫ σ ≫ nerveMap F = a ≫ nerveMap F := by
      rw [← Category.assoc, hσ]
    exact ⟨⟨{ l := σ
              fac_left := hσ
              fac_right := (huniqD (σ ≫ nerveMap F) hσF).trans (huniqD b sq.w.symm).symm }⟩⟩

/-- The induced nerve morphism `nerveMap F : nerve C ⟶ nerve D` is a right fibration if and only if
`F` is fibered in groupoids. -/
theorem rightFibration_nerveMap_iff (F : C ⥤ D) :
    RightFibration (nerveMap F) ↔ IsFiberedInGroupoids F :=
  ⟨fun _ ↦ isFiberedInGroupoids_of_rightFibration_nerveMap F,
    fun _ ↦ rightFibration_nerveMap_of_isFiberedInGroupoids F⟩

/-- Dually, `nerveMap F : nerve C ⟶ nerve D` is a left fibration if and only if `F` is cofibered in
groupoids. -/
theorem leftFibration_nerveMap_iff (F : C ⥤ D) :
    LeftFibration (nerveMap F) ↔ IsCofiberedInGroupoids F := by
  rw [← rightFibration_op_iff, ← isFiberedInGroupoids_op_iff,
    ← rightFibration_nerveMap_iff F.op, rightFibration_iff, rightFibration_iff]
  exact (MorphismProperty.arrow_mk_iso_iff rightFibrations
    (Arrow.isoMk (nerve.opIso C) (nerve.opIso D) (nerveMap_opIso_comm F))).symm

/-- Every discrete fibration induces a right fibration between nerves. -/
scoped instance rightFibration_nerveMap_of_isDiscreteFibration (F : C ⥤ D) [F.IsDiscreteFibration] :
    RightFibration (nerveMap F) :=
  (rightFibration_nerveMap_iff F).2 inferInstance

/-- Every discrete opfibration induces a left fibration between nerves. -/
scoped instance leftFibration_nerveMap_of_isDiscreteOpfibration (F : C ⥤ D)
    [F.IsDiscreteOpfibration] : LeftFibration (nerveMap F) :=
  (leftFibration_nerveMap_iff F).2 inferInstance

/-- The unique functor from `SingleObj (Multiplicative ℤ)` to `Discrete PUnit.{1}` has a
nontrivial domain morphism type, and its nerve morphism is both a right fibration and a left
fibration even though the functor is neither a discrete fibration nor a discrete opfibration. -/
theorem singleObjIntToUnit_right_and_left_not_discrete :
    let F : SingleObj (Multiplicative ℤ) ⥤ Discrete PUnit.{1} :=
      (Functor.const _).obj ⟨PUnit.unit⟩
    Nontrivial (SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ)) ∧
      RightFibration (nerveMap F) ∧ LeftFibration (nerveMap F) ∧
      ¬ F.IsDiscreteFibration ∧ ¬ F.IsDiscreteOpfibration := by
  intro F
  let x := SingleObj.star (Multiplicative ℤ)
  let φ₀ : x ⟶ x := Multiplicative.ofAdd 0
  let φ₁ : x ⟶ x := Multiplicative.ofAdd 1
  have hnt : Nontrivial (x ⟶ x) :=
    ⟨φ₀, φ₁, fun h ↦ zero_ne_one (Multiplicative.ofAdd.injective h)⟩
  have hfib : IsFiberedInGroupoids F :=
    ⟨fun {_ _} u ↦ ⟨_, 𝟙 _, IsHomLift.of_fac F u (𝟙 _) (Subsingleton.elim _ _) rfl
      (Subsingleton.elim _ _)⟩,
     fun {_ _} _ ↦ inferInstance⟩
  have hcofib : IsCofiberedInGroupoids F :=
    ⟨fun {_ _} u ↦ ⟨_, 𝟙 _, IsHomLift.of_fac F u (𝟙 _) rfl (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩,
     fun {_ _} _ ↦ inferInstance⟩
  have h₀ : F.IsHomLift (𝟙 (F.obj x)) φ₀ :=
    IsHomLift.of_fac F _ φ₀ rfl rfl (Subsingleton.elim _ _)
  have h₁ : F.IsHomLift (𝟙 (F.obj x)) φ₁ :=
    IsHomLift.of_fac F _ φ₁ rfl rfl (Subsingleton.elim _ _)
  refine ⟨hnt, (rightFibration_nerveMap_iff F).2 hfib, (leftFibration_nerveMap_iff F).2 hcofib,
    fun hdisc ↦ ?_, fun hdop ↦ ?_⟩
  · have heq := Functor.IsDiscreteFibration.hom_ext_of_isHomLift F (𝟙 (F.obj x)) φ₀ φ₁
    exact zero_ne_one (Multiplicative.ofAdd.injective heq)
  · obtain ⟨_, _, huniq⟩ := hdop.existsUnique_lift (x := x) (𝟙 (F.obj x))
    have heq01 : (⟨x, φ₀⟩ : Σ y, x ⟶ y) = ⟨x, φ₁⟩ :=
      (huniq ⟨x, φ₀⟩ h₀).trans (huniq ⟨x, φ₁⟩ h₁).symm
    injection heq01 with _ hφ
    exact zero_ne_one (Multiplicative.ofAdd.injective hφ)

end NerveFib

end PaperLib.CategoryTheory.InfinityCategory
