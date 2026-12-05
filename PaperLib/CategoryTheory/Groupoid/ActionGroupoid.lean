/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration
public import PaperLib.GroupTheory.GroupAction.MonoidBurnsideRing
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map

import Mathlib.Data.ZMod.Basic
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Action Groupoids, Elements Equivalences, Induced Actions, and Morita Induction

For a monoid `M` acting on a type `X`, Mathlib's `CategoryTheory.ActionCategory M X` realizes the
action category `M ⋉ X` over `SingleObj M`, becoming an action groupoid when `G` is a group.
Working under standard Lean axioms, this module establishes the category-of-elements equivalence and
discrete-opfibration anchor structure on `ActionCategory M X`, proves exact structural criteria
characterizing preconnected, connected, thin, totally disconnected, skeletal, and discrete action
groupoids, constructs the balanced induced `G`-set `PaperLib.MulAction.Induced G H Y`
(`G ×_H Y`) over a subgroup `H ≤ G` together with its slice properties and Frobenius reciprocity
bijection, and proves the Morita induction equivalence
`ActionCategory H Y ≌ ActionCategory G (PaperLib.MulAction.Induced G H Y)` along with its coset
and orbit–stabilizer specializations.

## Main definitions

* `PaperLib.CategoryTheory.ActionCategory.elementsEquivalence`,
  `PaperLib.CategoryTheory.ActionCategory.elementsGrpdIso`: canonical equivalence
  `ActionCategory M X ≌ (actionAsFunctor M X).Elements` commuting strictly with the anchor
  projections to `SingleObj M`, and the corresponding isomorphism in `Grpd`.
* `PaperLib.MulAction.inducedSetoid`, `PaperLib.MulAction.Induced`,
  `PaperLib.MulAction.Induced.mk`, `PaperLib.MulAction.Induced.incl`,
  `PaperLib.MulAction.Induced.homEquiv`, `PaperLib.MulAction.Induced.toQuotient`,
  `PaperLib.MulAction.Induced.orbitQuotientEquiv`,
  `PaperLib.MulAction.Induced.stabilizerInclMulEquiv`,
  `PaperLib.MulAction.Induced.punitEquivQuotient`: balanced quotient `G ×_H Y`, left `G`-action,
  `H`-equivariant slice inclusion `y ↦ [1, y]_H`, Frobenius reciprocity, induced orbit bijection,
  stabilizer isomorphism, and `G`-equivariant coset identification `Induced G H PUnit ≃[G] G ⧸ H`.
* `PaperLib.CategoryTheory.ActionCategory.indFunctor`,
  `PaperLib.CategoryTheory.ActionCategory.indEquivalence`,
  `PaperLib.CategoryTheory.ActionCategory.mapEquiv`,
  `PaperLib.CategoryTheory.ActionCategory.singleObjPUnitEquivalence`,
  `PaperLib.CategoryTheory.ActionCategory.singleObjSubgroupEquivalence`,
  `PaperLib.CategoryTheory.ActionCategory.orbitMulActionEquivQuotientStabilizer`,
  `PaperLib.CategoryTheory.ActionCategory.quotientStabilizerMulActionEquiv`,
  `PaperLib.CategoryTheory.ActionCategory.orbitSingleObjEquivalence`,
  `PaperLib.CategoryTheory.ActionCategory.transitiveSingleObjEquivalence`: Morita induction
  equivalence `ActionCategory H Y ≌ ActionCategory G (Induced G H Y)`, equivariant-bijection
  invariance, `SingleObj H ≌ ActionCategory G (G ⧸ H)`, and the orbit–stabilizer equivalences.

## Main results

* `PaperLib.CategoryTheory.ActionCategory.instIsDiscreteOpfibrationπ`: the anchor projection
  `ActionCategory.π M X : ActionCategory M X ⥤ SingleObj M` is a discrete opfibration.
* `PaperLib.CategoryTheory.ActionCategory.isPreconnected_iff_isPretransitive`,
  `PaperLib.CategoryTheory.ActionCategory.isConnected_iff`,
  `PaperLib.CategoryTheory.ActionCategory.isThin_iff_forall_stabilizer_eq_bot`,
  `PaperLib.CategoryTheory.ActionCategory.isTotallyDisconnected_iff_forall_smul_eq`,
  `PaperLib.CategoryTheory.ActionCategory.skeletal_iff_forall_smul_eq`,
  `PaperLib.CategoryTheory.ActionCategory.isDiscrete_iff`,
  `PaperLib.CategoryTheory.ActionCategory.isDiscrete_iff_subsingleton`: structural criteria for
  preconnected, connected, thin, totally disconnected, skeletal, and discrete action groupoids,
  together with `[Nontrivial]` separation witnesses on `Multiplicative (ZMod 2)` and `Bool`.
* `PaperLib.MulAction.Induced.incl_injective`,
  `PaperLib.MulAction.Induced.smul_incl_eq_incl_iff`,
  `PaperLib.MulAction.Induced.mem_of_smul_mem_range_incl`,
  `PaperLib.MulAction.Induced.stabilizer_incl`: injectivity and slice characterizations for
  `incl G H Y`.
* `PaperLib.CategoryTheory.ActionCategory.instIsEquivalenceIndFunctor`: `indFunctor G H Y` is an
  equivalence of groupoids.

## References

* R. Brown, *Topology and Groupoids*, BookSurge, 2006.
* P. J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold, 1971.
* J. Renault, *A Groupoid Approach to C*-Algebras*, Lecture Notes in Mathematics, Vol. 793,
  Springer, 1980, doi:10.1007/bfb0091072, ISBN 9783540099772.

## Tags

action groupoid, category of elements, discrete opfibration, induced G-set, Morita equivalence
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.ActionCategory _root_.MulAction
open scoped PaperLib.MulActionEquiv

namespace PaperLib

namespace CategoryTheory.ActionCategory

/-! ### Categories of Elements, Covering Anchor, and Structural Criteria -/

section ElementsAndAnchor

universe u v

variable (M : Type u) [Monoid M] (X : Type v) [MulAction M X]

/-- Universe-polymorphic equivalence identifying the action category `ActionCategory M X` with the
category of elements `(actionAsFunctor M X).Elements`, commuting strictly with the anchor functors
to `SingleObj M`. -/
@[expose] def elementsEquivalence : ActionCategory M X ≌ (actionAsFunctor M X).Elements where
  functor := { obj := fun a ↦ a, map := fun f ↦ f }
  inverse := { obj := fun a ↦ a, map := fun f ↦ f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Explicit unfolding of `ActionCategory.elementsEquivalence`. -/
theorem elementsEquivalence_def : elementsEquivalence M X =
    { functor := { obj := fun a ↦ a, map := fun f ↦ f }
      inverse := { obj := fun a ↦ a, map := fun f ↦ f }
      unitIso := Iso.refl _, counitIso := Iso.refl _ } := rfl

@[simp, grind =]
theorem elementsEquivalence_functor_obj (x : X) :
    (elementsEquivalence M X).functor.obj (objEquiv M X x) =
      (actionAsFunctor M X).elementsMk (SingleObj.star M) x := rfl

@[simp, grind =]
theorem elementsEquivalence_functor_map_hom {a b : ActionCategory M X} (f : a ⟶ b) :
    ((elementsEquivalence M X).functor.map f).hom = f.hom := rfl

@[simp, grind =]
theorem elementsEquivalence_inverse_obj (e : (actionAsFunctor M X).Elements) :
    ((elementsEquivalence M X).inverse.obj e).back = e.val := rfl

@[simp, grind =]
theorem elementsEquivalence_inverse_map_hom {e₁ e₂ : (actionAsFunctor M X).Elements}
    (f : e₁ ⟶ e₂) : ((elementsEquivalence M X).inverse.map f).hom = f.hom := rfl

/-- The forward functor of `elementsEquivalence M X` commutes strictly with `ActionCategory.π M X`
and `Functor.Elements.π (actionAsFunctor M X)`. -/
@[simp, grind =]
theorem elementsEquivalence_functor_comp_pi :
    (elementsEquivalence M X).functor ⋙ Functor.Elements.π (actionAsFunctor M X) = π M X := rfl

/-- The inverse functor of `elementsEquivalence M X` commutes strictly with `ActionCategory.π M X`
and `Functor.Elements.π (actionAsFunctor M X)`. -/
@[simp, grind =]
theorem elementsEquivalence_inverse_comp_pi :
    (elementsEquivalence M X).inverse ⋙ π M X = Functor.Elements.π (actionAsFunctor M X) := rfl

/-- Explicit isomorphism in `Grpd` between `Grpd.of (ActionCategory G X)` and
`Grpd.of (actionAsFunctor G X).Elements` for a group `G` acting on `X` in the same universe. -/
@[expose] def elementsGrpdIso (G : Type u) [Group G] (X : Type u) [MulAction G X] :
    Grpd.of (ActionCategory G X) ≅ Grpd.of (actionAsFunctor G X).Elements where
  hom := (elementsEquivalence G X).functor
  inv := (elementsEquivalence G X).inverse
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Explicit unfolding of `ActionCategory.elementsGrpdIso`. -/
theorem elementsGrpdIso_def (G : Type u) [Group G] (X : Type u) [MulAction G X] :
    elementsGrpdIso G X =
      { hom := (elementsEquivalence G X).functor, inv := (elementsEquivalence G X).inverse
        hom_inv_id := rfl, inv_hom_id := rfl } := rfl

@[simp, grind =] theorem elementsGrpdIso_hom (G : Type u) [Group G] (X : Type u) [MulAction G X] :
    (elementsGrpdIso G X).hom = (elementsEquivalence G X).functor := rfl

@[simp, grind =] theorem elementsGrpdIso_inv (G : Type u) [Group G] (X : Type u) [MulAction G X] :
    (elementsGrpdIso G X).inv = (elementsEquivalence G X).inverse := rfl

/-- The anchor projection `ActionCategory.π M X : ActionCategory M X ⥤ SingleObj M` is a covariant
discrete opfibration (and thus a covering morphism of groupoids when `M` is a group): every label
`u : M` lifts uniquely from a source object `x` to the arrow `(u, x) : x ⟶ u • x`. -/
instance instIsDiscreteOpfibrationπ : (π M X).IsDiscreteOpfibration := by
  refine Functor.IsDiscreteOpfibration.of_exists_unique ?_ ?_
  · intro x S u
    let φ₀ : x ⟶ objEquiv M X (u • x.back) := Functor.Elements.homMk u rfl
    have hcod : (π M X).obj (objEquiv M X (u • x.back)) = S := Subsingleton.elim _ _
    exact ⟨objEquiv M X (u • x.back), φ₀,
      IsHomLift.of_fac (π M X) u φ₀ rfl hcod (by
        cases hcod; simp [φ₀, SingleObj.id_as_one, SingleObj.comp_as_mul])⟩
  · intro x y₁ y₂ S u φ₁ φ₂ h₁ h₂
    have hm₁ := @IsHomLift.fac' _ _ _ _ (π M X) _ _ _ _ u φ₁ h₁
    have hm₂ := @IsHomLift.fac' _ _ _ _ (π M X) _ _ _ _ u φ₂ h₂
    have hhom : φ₁.hom = φ₂.hom := by
      change (π M X).map φ₁ = (π M X).map φ₂
      rw [hm₁, hm₂]
    have hy : y₁ = y₂ := by
      apply back_injective
      have hv₁ : (φ₁.hom : M) • x.back = y₁.back := φ₁.map_val
      have hv₂ : (φ₂.hom : M) • x.back = y₂.back := φ₂.map_val
      rw [← hv₁, ← hv₂, hhom]
    refine ⟨hy, Functor.Elements.hom_ext ?_⟩
    rw [ActionCategory.comp_hom, eqToHom_hom, one_mul, hhom]

end ElementsAndAnchor

section StructuralCriteria

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- The action groupoid `ActionCategory G X` is preconnected if and only if the action of `G` on `X`
is pretransitive (every pair of points lies in a single `G`-orbit). -/
theorem isPreconnected_iff_isPretransitive :
    IsPreconnected (ActionCategory G X) ↔ IsPretransitive G X where
  mp h := ⟨fun x y ↦ by
    obtain ⟨f⟩ := @nonempty_hom_of_preconnected_groupoid (ActionCategory G X) _ h
      (objEquiv G X x) (objEquiv G X y)
    exact ⟨f.hom, hom_smul f⟩⟩
  mpr _ := zigzag_isPreconnected fun a b ↦ by
    obtain ⟨g, hg⟩ := exists_smul_eq G a.back b.back
    exact Zigzag.of_hom (Functor.Elements.homMk g hg)

/-- If the action of `G` on `X` is pretransitive, `ActionCategory G X` is preconnected. -/
scoped instance instIsPreconnected [IsPretransitive G X] : IsPreconnected (ActionCategory G X) :=
  isPreconnected_iff_isPretransitive.mpr inferInstance

/-- The action groupoid `ActionCategory G X` is connected if and only if `X` is nonempty and the
action of `G` on `X` is pretransitive. -/
theorem isConnected_iff :
    IsConnected (ActionCategory G X) ↔ Nonempty X ∧ IsPretransitive G X where
  mp h := ⟨Nonempty.map (objEquiv G X).symm h.is_nonempty,
    isPreconnected_iff_isPretransitive.mp h.toIsPreconnected⟩
  mpr := fun ⟨_, _⟩ ↦ inferInstance

/-- The action groupoid `ActionCategory G X` is thin if and only if every point of `X` has trivial
stabilizer in `G` (the action is free). -/
theorem isThin_iff_forall_stabilizer_eq_bot :
    Quiver.IsThin (ActionCategory G X) ↔ ∀ x : X, stabilizer G x = ⊥ := by
  rw [Groupoid.isThin_iff]
  constructor
  · intro h x
    have _ : Subsingleton (objEquiv G X x ⟶ objEquiv G X x) := h (objEquiv G X x)
    have : Subsingleton (stabilizer G x) :=
      (stabilizerMulEquivVertexGroupMulOpposite G x).toEquiv.subsingleton
    exact Subgroup.eq_bot_of_subsingleton _
  · intro h a
    rw [← back_coe a]
    change Subsingleton (objEquiv G X a.back ⟶ objEquiv G X a.back)
    have : Subsingleton (stabilizer G a.back) := by rw [h a.back]; infer_instance
    exact (MulOpposite.opEquiv.trans
      (stabilizerMulEquivVertexGroupMulOpposite G a.back).symm.toEquiv).subsingleton

/-- A free group action (`[IsCancelSMul G X]`) has a thin action groupoid. -/
scoped instance instIsThinOfIsCancelSMul [IsCancelSMul G X] :
    Quiver.IsThin (ActionCategory G X) :=
  isThin_iff_forall_stabilizer_eq_bot.mpr IsCancelSMul.stabilizer_eq_bot

/-- The action groupoid `ActionCategory G X` is totally disconnected (every morphism is a loop) if
and only if the action of `G` on `X` is trivial (`∀ g x, g • x = x`). -/
theorem isTotallyDisconnected_iff_forall_smul_eq :
    Groupoid.IsTotallyDisconnected (ActionCategory G X) ↔ ∀ (g : G) (x : X), g • x = x where
  mp h g x := (congrArg ActionCategory.back
    (h (objEquiv G X x) (objEquiv G X (g • x)) (Functor.Elements.homMk g rfl))).symm
  mpr h a b f := by
    apply back_injective
    have hmv : (f.hom : G) • a.back = b.back := f.map_val
    rw [← hmv, h f.hom a.back]

/-- The action groupoid `ActionCategory G X` is skeletal if and only if the action of `G` on `X` is
trivial (`∀ g x, g • x = x`). -/
theorem skeletal_iff_forall_smul_eq :
    Skeletal (ActionCategory G X) ↔ ∀ (g : G) (x : X), g • x = x := by
  rw [← isTotallyDisconnected_iff_forall_smul_eq]
  exact ⟨fun h _ _ f ↦ h ⟨asIso f⟩, fun h _ _ ⟨e⟩ ↦ h _ _ e.hom⟩

/-- Equivalence of skeletalness and total disconnectedness for action groupoids. -/
theorem skeletal_iff_isTotallyDisconnected :
    Skeletal (ActionCategory G X) ↔ Groupoid.IsTotallyDisconnected (ActionCategory G X) :=
  skeletal_iff_forall_smul_eq.trans isTotallyDisconnected_iff_forall_smul_eq.symm

/-- The action groupoid `ActionCategory G X` is discrete if and only if the action is both free
(`∀ x, stabilizer G x = ⊥`) and trivial (`∀ g x, g • x = x`). -/
theorem isDiscrete_iff :
    IsDiscrete (ActionCategory G X) ↔
      (∀ x : X, stabilizer G x = ⊥) ∧ ∀ (g : G) (x : X), g • x = x where
  mp _ := ⟨isThin_iff_forall_stabilizer_eq_bot.mp inferInstance,
    isTotallyDisconnected_iff_forall_smul_eq.mp fun _ _ f ↦ IsDiscrete.eq_of_hom f⟩
  mpr := fun ⟨hthin, htriv⟩ ↦
    let _ : Quiver.IsThin (ActionCategory G X) := isThin_iff_forall_stabilizer_eq_bot.mpr hthin
    { eq_of_hom := fun f ↦ isTotallyDisconnected_iff_forall_smul_eq.mpr htriv _ _ f }

/-- When `X` is nonempty, the action groupoid `ActionCategory G X` is discrete if and only if `G` is
a subsingleton (the trivial group). -/
theorem isDiscrete_iff_subsingleton [Nonempty X] :
    IsDiscrete (ActionCategory G X) ↔ Subsingleton G := by
  rw [isDiscrete_iff]
  constructor
  · rintro ⟨hstab, htriv⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have htop : stabilizer G x₀ = ⊤ :=
      (Subgroup.eq_top_iff' _).mpr fun g ↦ mem_stabilizer_iff.mpr (htriv g x₀)
    have hbot : (⊤ : Subgroup G) = ⊥ := htop.symm.trans (hstab x₀)
    exact ⟨fun g₁ g₂ ↦
      (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top g₁)).trans
        (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top g₂)).symm⟩
  · intro _
    refine ⟨fun _ ↦ Subgroup.eq_bot_of_subsingleton _, fun g x ↦ ?_⟩
    rw [Subsingleton.elim g 1, one_smul]

end StructuralCriteria

section SeparationWitnesses

/-- `Multiplicative (ZMod 2)` acting regularly by translation on `ZMod 2` yields a connected action
groupoid. -/
theorem isConnected_zmodTwo : IsConnected (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2)) :=
  inferInstance

/-- `Multiplicative (ZMod 2)` acting regularly by translation on `ZMod 2` yields a thin action
groupoid. -/
theorem isThin_zmodTwo : Quiver.IsThin (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2)) := by
  rw [isThin_iff_forall_stabilizer_eq_bot]; intro x; ext g
  rw [mem_stabilizer_iff, Subgroup.mem_bot]
  change g.toAdd + x = x ↔ g = 1
  rw [add_eq_right]
  exact Multiplicative.toAdd.injective.eq_iff

/-- `Multiplicative (ZMod 2)` acting regularly by translation on `ZMod 2` is not skeletal (hence
not discrete). -/
theorem not_skeletal_zmodTwo :
    ¬ Skeletal (ActionCategory (Multiplicative (ZMod 2)) (ZMod 2)) := by
  rw [skeletal_iff_forall_smul_eq]; intro h
  have h1 := h (Multiplicative.ofAdd (1 : ZMod 2)) (0 : ZMod 2)
  change (1 : ZMod 2) + 0 = 0 at h1; rw [add_zero] at h1
  exact one_ne_zero h1

/-- Explicit `[Nontrivial]` witness of a group action whose action groupoid is connected and thin,
yet not skeletal (and hence not discrete). -/
theorem exists_nontrivial_connected_thin_not_skeletal :
    ∃ (G X : Type) (instG : Group G) (instAct : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧
      @IsConnected (ActionCategory G X)
        (@CategoryTheory.instCategoryActionCategory G instG.toMonoid X instAct) ∧
      @Quiver.IsThin (ActionCategory G X)
        (@CategoryTheory.instCategoryActionCategory G instG.toMonoid X instAct).toQuiver ∧
      ¬ @Skeletal (ActionCategory G X)
        (@CategoryTheory.instCategoryActionCategory G instG.toMonoid X instAct) :=
  ⟨Multiplicative (ZMod 2), ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    isConnected_zmodTwo, isThin_zmodTwo, not_skeletal_zmodTwo⟩

@[instance_reducible]
private def trivialBoolMulAction : MulAction (Multiplicative (ZMod 2)) Bool :=
  MulAction.compHom Bool (1 : Multiplicative (ZMod 2) →* Equiv.Perm Bool)

/-- Explicit `[Nontrivial]` witness of a group action whose action groupoid is skeletal (totally
disconnected), yet neither thin nor preconnected (and hence not discrete). -/
theorem exists_nontrivial_skeletal_not_thin_not_preconnected :
    ∃ (G X : Type) (instG : Group G) (instAct : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧
      @Skeletal (ActionCategory G X)
        (@CategoryTheory.instCategoryActionCategory G instG.toMonoid X instAct) ∧
      ¬ @Quiver.IsThin (ActionCategory G X)
        (@CategoryTheory.instCategoryActionCategory G instG.toMonoid X instAct).toQuiver ∧
      ¬ @IsPreconnected (ActionCategory G X)
        (@CategoryTheory.instCategoryActionCategory G instG.toMonoid X instAct) := by
  let act : MulAction (Multiplicative (ZMod 2)) Bool := trivialBoolMulAction
  refine ⟨Multiplicative (ZMod 2), Bool, inferInstance, act, inferInstance, inferInstance,
    @skeletal_iff_forall_smul_eq (Multiplicative (ZMod 2)) _ Bool act |>.mpr fun _ _ ↦ rfl, ?_, ?_⟩
  · rw [@isThin_iff_forall_stabilizer_eq_bot (Multiplicative (ZMod 2)) _ Bool act]; intro h
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈
        @stabilizer (Multiplicative (ZMod 2)) Bool _ act false := rfl
    rw [h false, Subgroup.mem_bot] at hmem
    exact one_ne_zero (α := ZMod 2) (congrArg Multiplicative.toAdd hmem)
  · rw [@isPreconnected_iff_isPretransitive (Multiplicative (ZMod 2)) _ Bool act]; intro htr
    obtain ⟨_, hg⟩ := @exists_smul_eq (Multiplicative (ZMod 2)) Bool act.toSMul htr false true
    exact Bool.false_ne_true hg

end SeparationWitnesses

end CategoryTheory.ActionCategory

/-! ### Balanced Induced `G`-Sets `G ×_H Y`, Slice Properties, and Frobenius Reciprocity -/

namespace MulAction

section Induced

variable (G : Type*) [Group G] (H : Subgroup G) (Y : Type*) [MulAction H Y]

/-- Equivalence relation on `G × Y` identifying `(g₁, y₁)` with `(g₂, y₂)` when there exists
`h : H` such that `g₁ = g₂ * (h : G)⁻¹` and `y₁ = h • y₂`. Defining the quotient directly via this
setoid avoids any `SMul` diamond with the diagonal product action of `H` on `G × Y`. -/
@[expose] def inducedSetoid : Setoid (G × Y) where
  r p₁ p₂ := ∃ h : H, p₁.1 = p₂.1 * (h : G)⁻¹ ∧ p₁.2 = h • p₂.2
  iseqv :=
    { refl := fun p ↦ ⟨1, by simp, (one_smul H p.2).symm⟩
      symm := fun ⟨h, hg, hy⟩ ↦
        ⟨h⁻¹, by rw [hg, Subgroup.coe_inv, inv_inv, inv_mul_cancel_right],
          by rw [hy, inv_smul_smul]⟩
      trans := fun ⟨h₁, hg₁, hy₁⟩ ⟨h₂, hg₂, hy₂⟩ ↦
        ⟨h₁ * h₂, by rw [hg₁, hg₂, Subgroup.coe_mul, mul_inv_rev, mul_assoc],
          by rw [hy₁, hy₂, mul_smul]⟩ }

variable {G H Y} in
/-- Explicit characterization of the balanced relation `MulAction.inducedSetoid G H Y`. -/
theorem inducedSetoid_rel_iff {p₁ p₂ : G × Y} :
    (inducedSetoid G H Y).r p₁ p₂ ↔ ∃ h : H, p₁.1 = p₂.1 * (h : G)⁻¹ ∧ p₁.2 = h • p₂.2 := Iff.rfl

/-- The *induced `G`-set* `G ×_H Y = (G × Y) / H` associated to a subgroup `H ≤ G` and a left
`H`-set `Y`, defined as the quotient of `G × Y` by `MulAction.inducedSetoid G H Y`. -/
@[expose] def Induced : Type _ := _root_.Quotient (inducedSetoid G H Y)

namespace Induced

variable {G Y}

/-- Equivalence class `[g, y]_H` in the induced `G`-set `MulAction.Induced G H Y`. -/
@[expose] def mk (g : G) (y : Y) : Induced G H Y :=
  _root_.Quotient.mk (inducedSetoid G H Y) (g, y)

/-- Explicit unfolding of `MulAction.Induced.mk`. -/
theorem mk_def (g : G) (y : Y) : mk H g y = _root_.Quotient.mk (inducedSetoid G H Y) (g, y) := rfl

variable {H}

/-- Surjectivity induction principle on `MulAction.Induced G H Y`. -/
@[elab_as_elim]
theorem ind {motive : Induced G H Y → Prop} (hmk : ∀ (g : G) (y : Y), motive (mk H g y))
    (z : Induced G H Y) : motive z :=
  _root_.Quotient.inductionOn' z fun p ↦ hmk p.1 p.2

/-- Two pairs `(g₁, y₁)` and `(g₂, y₂)` define equal elements in `MulAction.Induced G H Y` if and
only if `g₁ = g₂ * (h : G)⁻¹` and `y₁ = h • y₂` for some `h : H`. -/
theorem mk_eq_mk_iff {g₁ g₂ : G} {y₁ y₂ : Y} :
    mk H g₁ y₁ = mk H g₂ y₂ ↔ ∃ h : H, g₁ = g₂ * (h : G)⁻¹ ∧ y₁ = h • y₂ := _root_.Quotient.eq

/-- Balanced relation `[g h⁻¹, h • y]_H = [g, y]_H` in `MulAction.Induced G H Y`. -/
@[simp, grind =]
theorem mk_mul_inv_smul (g : G) (h : H) (y : Y) : mk H (g * (h : G)⁻¹) (h • y) = mk H g y :=
  mk_eq_mk_iff.mpr ⟨h, rfl, rfl⟩

/-- Balanced right-multiplication law `[g h, y]_H = [g, h • y]_H` in `MulAction.Induced G H Y`. -/
@[simp, grind =]
theorem mk_mul_coe (g : G) (h : H) (y : Y) : mk H (g * (h : G)) y = mk H g (h • y) :=
  mk_eq_mk_iff.mpr ⟨h⁻¹, by simp, by simp⟩

/-- Special case `[h, y]_H = [1, h • y]_H` at the identity coset representative. -/
@[simp, grind =]
theorem mk_coe (h : H) (y : Y) : mk H (h : G) y = mk H 1 (h • y) := by
  simpa using mk_mul_coe (H := H) (1 : G) h y

/-- Left `G`-action on the induced `G`-set `MulAction.Induced G H Y` given by
`k • [g, y]_H = [k * g, y]_H`. -/
instance instMulAction : MulAction G (Induced G H Y) where
  smul k := _root_.Quotient.map' (fun p : G × Y ↦ (k * p.1, p.2))
    fun _ p₂ ⟨h, hg, hy⟩ ↦ ⟨h, (congrArg (k * ·) hg).trans (mul_assoc k p₂.1 (h : G)⁻¹).symm, hy⟩
  one_smul z := _root_.Quotient.inductionOn' z fun p ↦
    congrArg (_root_.Quotient.mk (inducedSetoid G H Y)) (Prod.ext (one_mul p.1) rfl)
  mul_smul k₁ k₂ z := _root_.Quotient.inductionOn' z fun p ↦
    congrArg (_root_.Quotient.mk (inducedSetoid G H Y)) (Prod.ext (mul_assoc k₁ k₂ p.1) rfl)

/-- Action of `k : G` on a representative `[g, y]_H` in `MulAction.Induced G H Y`. -/
@[simp, grind =]
theorem smul_mk (k g : G) (y : Y) : k • mk H g y = mk H (k * g) y := rfl

variable (G H Y) in
/-- Canonical `H.subtype`-equivariant slice inclusion `η_Y : Y →ₑ[H.subtype] Induced G H Y`
sending `y ↦ [1, y]_H`. -/
@[expose] def incl : Y →ₑ[H.subtype] Induced G H Y where
  toFun y := mk H 1 y
  map_smul' h y := by
    change mk H 1 (h • y) = (h : G) • mk H 1 y
    rw [smul_mk, mul_one, mk_coe]

variable (G H Y) in
/-- Explicit unfolding of `MulAction.Induced.incl`. -/
theorem incl_def :
    incl G H Y = { toFun := fun y ↦ mk H 1 y, map_smul' := (incl G H Y).map_smul' } := rfl

@[simp, grind =]
theorem incl_apply (y : Y) : incl G H Y y = mk H 1 y := rfl

/-- Every element `[g, y]_H` of `MulAction.Induced G H Y` equals the `g`-translate `g • incl y`. -/
theorem mk_eq_smul_incl (g : G) (y : Y) : mk H g y = g • incl G H Y y := by
  rw [incl_apply, smul_mk, mul_one]

/-- The equivariant slice inclusion `MulAction.Induced.incl G H Y` is injective. -/
theorem incl_injective : Function.Injective (incl G H Y) := by
  intro y₁ y₂ h
  obtain ⟨k, hk, hy⟩ := mk_eq_mk_iff.mp h
  have hk' : k = 1 := Subtype.ext (inv_eq_one.mp (by simpa using hk.symm))
  rw [hy, hk', one_smul]

@[simp, grind =]
theorem incl_inj {y₁ y₂ : Y} : incl G H Y y₁ = incl G H Y y₂ ↔ y₁ = y₂ := incl_injective.eq_iff

/-- Exact slice characterization for `incl G H Y`: a translate `g • incl y` equals `incl y'` if and
only if `g` lies in `H` and carries `y` to `y'`. -/
theorem smul_incl_eq_incl_iff {g : G} {y y' : Y} :
    g • incl G H Y y = incl G H Y y' ↔ ∃ h : H, (h : G) = g ∧ h • y = y' := by
  rw [incl_apply, incl_apply, smul_mk, mul_one, mk_eq_mk_iff]
  exact ⟨fun ⟨h, hg, hy⟩ ↦ ⟨h⁻¹, by rw [Subgroup.coe_inv, hg, one_mul], by rw [hy, inv_smul_smul]⟩,
    fun ⟨h, hg, hy⟩ ↦ ⟨h⁻¹, by rw [← hg, Subgroup.coe_inv, inv_inv, one_mul],
      by rw [← hy, inv_smul_smul]⟩⟩

/-- The image `Set.range (incl G H Y)` is an `H`-slice in `Induced G H Y`: any `g : G` carrying a
point of `Set.range (incl G H Y)` into `Set.range (incl G H Y)` belongs to `H`. -/
theorem mem_of_smul_mem_range_incl {g : G} {z : Induced G H Y}
    (hz : z ∈ Set.range (incl G H Y)) (hgz : g • z ∈ Set.range (incl G H Y)) : g ∈ H := by
  obtain ⟨y, rfl⟩ := hz; obtain ⟨y', hy'⟩ := hgz
  obtain ⟨h, rfl, -⟩ := smul_incl_eq_incl_iff.mp hy'.symm
  exact h.2

variable (G H Y) in
/-- Frobenius reciprocity for induced `G`-sets: `G`-equivariant maps `Induced G H Y →[G] X`
correspond bijectively to `H`-equivariant maps `Y →ₑ[(Subtype.val : H → G)] X` (definitionally
`Y →ₑ[H.subtype] X`) via restriction along `MulAction.Induced.incl G H Y`. -/
@[expose] def homEquiv (X : Type*) [MulAction G X] :
    (Induced G H Y →[G] X) ≃ (Y →ₑ[(Subtype.val : H → G)] X) where
  toFun f := f.comp (incl G H Y)
  invFun φ :=
    { toFun := _root_.Quotient.lift (fun p : G × Y ↦ p.1 • φ p.2) fun _ p₂ ⟨h, hg, hy⟩ ↦ by
        rw [hg, hy, map_smulₛₗ φ h p₂.2, mul_smul, inv_smul_smul]
      map_smul' := fun k z ↦ _root_.Quotient.inductionOn' z fun p ↦ by
        change (k * p.1) • φ p.2 = k • (p.1 • φ p.2); rw [mul_smul] }
  left_inv f := by
    ext z; refine _root_.Quotient.inductionOn' z fun ⟨g, y⟩ ↦ ?_
    change g • f (incl G H Y y) = f (mk H g y)
    rw [incl_apply, ← map_smul f g, smul_mk, mul_one]
  right_inv φ := by ext y; exact one_smul G (φ y)

variable (G H Y) in
/-- Explicit forward-map unfolding of `MulAction.Induced.homEquiv`. -/
theorem homEquiv_def (X : Type*) [MulAction G X] (f : Induced G H Y →[G] X) :
    homEquiv G H Y X f = f.comp (incl G H Y) := rfl

@[simp, grind =]
theorem homEquiv_apply {X : Type*} [MulAction G X] (f : Induced G H Y →[G] X) (y : Y) :
    homEquiv G H Y X f y = f (incl G H Y y) := rfl

@[simp, grind =]
theorem homEquiv_symm_apply_mk {X : Type*} [MulAction G X]
    (φ : Y →ₑ[(Subtype.val : H → G)] X) (g : G) (y : Y) :
    (homEquiv G H Y X).symm φ (mk H g y) = g • φ y := rfl

@[simp, grind =]
theorem homEquiv_symm_apply_incl {X : Type*} [MulAction G X]
    (φ : Y →ₑ[(Subtype.val : H → G)] X) (y : Y) :
    (homEquiv G H Y X).symm φ (incl G H Y y) = φ y := one_smul G (φ y)

variable (G H Y) in
/-- Canonical `G`-equivariant projection `Induced G H Y →[G] G ⧸ H` sending `[g, y]_H` to the left
coset `gH`. -/
@[expose] def toQuotient : Induced G H Y →[G] G ⧸ H where
  toFun := _root_.Quotient.lift (fun p : G × Y ↦ (p.1 : G ⧸ H)) fun p₁ p₂ hp ↦ by
    obtain ⟨h, hg, -⟩ := hp
    rw [hg, QuotientGroup.eq]
    simp [mul_assoc]
  map_smul' _ z := _root_.Quotient.inductionOn' z fun _ ↦ rfl

@[simp, grind =] theorem toQuotient_mk (g : G) (y : Y) :
    toQuotient G H Y (mk H g y) = (g : G ⧸ H) := rfl

@[simp, grind =] theorem toQuotient_incl (y : Y) :
    toQuotient G H Y (incl G H Y y) = ((1 : G) : G ⧸ H) := rfl

/-- If `Y` is nontrivial, the induced `G`-set `Induced G H Y` is nontrivial. -/
instance instNontrivialOfNontrivial [Nontrivial Y] : Nontrivial (Induced G H Y) :=
  (incl_injective (G := G) (H := H) (Y := Y)).nontrivial

/-- If the coset space `G ⧸ H` is nontrivial and `Y` is nonempty, the induced `G`-set
`Induced G H Y` is nontrivial. -/
instance instNontrivialOfQuotient [Nontrivial (G ⧸ H)] [Nonempty Y] :
    Nontrivial (Induced G H Y) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›; obtain ⟨q₁, q₂, hq⟩ := exists_pair_ne (G ⧸ H)
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  exact ⟨mk H g₁ y₀, mk H g₂ y₀, fun h ↦ hq (by simpa using congrArg (toQuotient G H Y) h)⟩

/-- Nonemptiness of `Y` transfers to `Induced G H Y`. -/
instance instNonempty [Nonempty Y] : Nonempty (Induced G H Y) :=
  Nonempty.map (incl G H Y) inferInstance

variable (G H Y) in
/-- Canonical bijection between the `H`-orbit space `orbitRel.Quotient H Y` and the `G`-orbit space
`orbitRel.Quotient G (Induced G H Y)` sending `⟦y⟧ ↦ ⟦incl G H Y y⟧`. -/
@[expose] def orbitQuotientEquiv :
    orbitRel.Quotient H Y ≃ orbitRel.Quotient G (Induced G H Y) where
  toFun := _root_.Quotient.map' (incl G H Y) fun _ y₂ ⟨h, hy⟩ ↦
    ⟨(h : G), by rw [← hy, map_smulₛₗ (incl G H Y) h y₂, Subgroup.subtype_apply]⟩
  invFun := _root_.Quotient.lift
    (fun z : Induced G H Y ↦
      _root_.Quotient.liftOn' z (fun p : G × Y ↦ (⟦p.2⟧ : orbitRel.Quotient H Y))
        fun _ _ ⟨h, _, hy⟩ ↦ _root_.Quotient.sound ⟨h, hy.symm⟩)
    fun z₁ z₂ ⟨g, hz⟩ ↦ by
      refine z₂.ind (fun g₂ y₂ ↦ ?_) hz
      refine z₁.ind fun g₁ y₁ hgeq ↦ ?_
      have hmk : mk H (g * g₂) y₂ = mk H g₁ y₁ := by simpa [smul_mk] using hgeq
      obtain ⟨h, _, hy⟩ := mk_eq_mk_iff.mp hmk
      exact _root_.Quotient.sound ⟨h⁻¹, by change h⁻¹ • y₂ = y₁; rw [hy, inv_smul_smul]⟩
  left_inv q := _root_.Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := _root_.Quotient.inductionOn' q fun z ↦ z.ind fun g y ↦ by
    change (⟦incl G H Y y⟧ : orbitRel.Quotient G (Induced G H Y)) = ⟦mk H g y⟧
    rw [mk_eq_smul_incl]
    exact (orbitRel.Quotient.quotient_smul_eq (g := g) (a := incl G H Y y)).symm

variable (G H Y) in
/-- Explicit forward-map unfolding of `MulAction.Induced.orbitQuotientEquiv`. -/
theorem orbitQuotientEquiv_toFun_eq :
    ⇑(orbitQuotientEquiv G H Y) =
      _root_.Quotient.map' (s₁ := orbitRel H Y) (s₂ := orbitRel G (Induced G H Y))
        (incl G H Y) fun _ y₂ ⟨h, hy⟩ ↦
          ⟨(h : G), by rw [← hy, map_smulₛₗ (incl G H Y) h y₂, Subgroup.subtype_apply]⟩ := rfl

@[simp, grind =]
theorem orbitQuotientEquiv_mk (y : Y) :
    orbitQuotientEquiv G H Y (⟦y⟧ : orbitRel.Quotient H Y) = ⟦incl G H Y y⟧ := rfl

@[simp, grind =]
theorem orbitQuotientEquiv_symm_mk (g : G) (y : Y) :
    (orbitQuotientEquiv G H Y).symm (⟦mk H g y⟧ : orbitRel.Quotient G (Induced G H Y)) = ⟦y⟧ := rfl

@[simp, grind =]
theorem orbitQuotientEquiv_symm_incl (y : Y) :
    (orbitQuotientEquiv G H Y).symm (⟦incl G H Y y⟧ : orbitRel.Quotient G (Induced G H Y)) = ⟦y⟧ :=
  rfl

/-- The stabilizer in `G` of a slice point `incl G H Y y` equals the image `(stabilizer H y).map
H.subtype` of the `H`-stabilizer of `y`. -/
theorem stabilizer_incl (y : Y) :
    stabilizer G (incl G H Y y) = (stabilizer H y).map H.subtype := by
  ext g; rw [mem_stabilizer_iff, smul_incl_eq_incl_iff, Subgroup.mem_map]
  exact ⟨fun ⟨h, hg, hy⟩ ↦ ⟨h, hy, hg⟩, fun ⟨h, hy, hg⟩ ↦ ⟨h, hg, hy⟩⟩

/-- Canonical group isomorphism identifying `stabilizer H y` with `stabilizer G (incl G H Y y)` via
`H.subtype`. -/
@[expose] def stabilizerInclMulEquiv (y : Y) :
    stabilizer H y ≃* stabilizer G (incl G H Y y) where
  toFun h := ⟨(h.1 : G), by rw [mem_stabilizer_iff, smul_incl_eq_incl_iff]; exact ⟨h.1, rfl, h.2⟩⟩
  invFun g :=
    have hg : g.1 ∈ (stabilizer H y).map H.subtype := stabilizer_incl (G := G) (H := H) y ▸ g.2
    ⟨⟨g.1, by obtain ⟨h, _, hh⟩ := Subgroup.mem_map.mp hg; exact hh ▸ h.2⟩, by
      obtain ⟨h, hy, hh⟩ := Subgroup.mem_map.mp hg
      have heq : (⟨g.1, hh ▸ h.2⟩ : H) = h := Subtype.ext hh.symm
      exact heq.symm ▸ hy⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Explicit forward-map unfolding of `MulAction.Induced.stabilizerInclMulEquiv`. -/
theorem stabilizerInclMulEquiv_apply_def (y : Y) (h : stabilizer H y) :
    stabilizerInclMulEquiv (G := G) (H := H) y h =
      ⟨(h.1 : G), by rw [mem_stabilizer_iff, smul_incl_eq_incl_iff]; exact ⟨h.1, rfl, h.2⟩⟩ := rfl

@[simp, grind =]
theorem coe_stabilizerInclMulEquiv_apply (y : Y) (h : stabilizer H y) :
    (stabilizerInclMulEquiv (G := G) (H := H) y h : G) = (h.1 : G) := rfl

@[simp, grind =]
theorem coe_stabilizerInclMulEquiv_symm_apply (y : Y) (g : stabilizer G (incl G H Y y)) :
    (((stabilizerInclMulEquiv (G := G) (H := H) y).symm g : stabilizer H y) : G) = (g : G) := rfl

variable (G H) in
/-- Canonical `G`-equivariant bijection `Induced G H PUnit ≃[G] G ⧸ H` sending `[g, ()]_H` to the
left coset `(g : G ⧸ H)`. -/
@[expose] def punitEquivQuotient : Induced G H PUnit ≃[G] G ⧸ H where
  toFun := toQuotient G H PUnit
  invFun q := Quotient.liftOn' q (fun g : G ↦ mk H g PUnit.unit) fun g₁ g₂ hg ↦
    mk_eq_mk_iff.mpr ⟨⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hg⟩, by simp, rfl⟩
  left_inv z := z.ind fun _ u ↦ by cases u; rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  map_smul' g z := map_smul (toQuotient G H PUnit) g z

variable (G H) in
/-- Explicit unfolding of `MulAction.Induced.punitEquivQuotient`. -/
theorem punitEquivQuotient_def : punitEquivQuotient G H =
    { toFun := toQuotient G H PUnit, invFun := (punitEquivQuotient G H).invFun
      left_inv := (punitEquivQuotient G H).left_inv
      right_inv := (punitEquivQuotient G H).right_inv
      map_smul' := (punitEquivQuotient G H).map_smul' } := rfl

@[simp, grind =] theorem punitEquivQuotient_mk (g : G) (u : PUnit) :
    punitEquivQuotient G H (mk H g u) = (g : G ⧸ H) := rfl

@[simp, grind =] theorem punitEquivQuotient_incl (u : PUnit) :
    punitEquivQuotient G H (incl G H PUnit u) = ((1 : G) : G ⧸ H) := rfl

@[simp, grind =]
theorem punitEquivQuotient_symm_mk (g : G) :
    MulActionEquiv.symm (punitEquivQuotient G H) (g : G ⧸ H) = mk H g PUnit.unit := by
  apply (punitEquivQuotient G H).toEquiv.injective
  rw [MulActionEquiv.apply_eq_toEquiv, MulActionEquiv.apply_symm_apply,
    MulActionEquiv.apply_eq_toEquiv, punitEquivQuotient_mk]

end Induced

end Induced

end MulAction

/-! ### Morita Induction Equivalence and Coset / Orbit–Stabilizer Equivalences -/

namespace CategoryTheory.ActionCategory

section MoritaInduction

variable (G : Type*) [Group G] (H : Subgroup G) (Y : Type*) [MulAction H Y]

/-- The *Morita induction functor* `ActionCategory H Y ⥤ ActionCategory G (MulAction.Induced G H Y)`
induced along `(H.subtype, MulAction.Induced.incl G H Y)` via `ActionCategory.map`. -/
@[expose] def indFunctor : ActionCategory H Y ⥤ ActionCategory G (MulAction.Induced G H Y) :=
  map H.subtype (MulAction.Induced.incl G H Y)

/-- Explicit unfolding of `ActionCategory.indFunctor`. -/
theorem indFunctor_def : indFunctor G H Y = map H.subtype (MulAction.Induced.incl G H Y) := rfl

@[simp, grind =]
theorem indFunctor_obj (y : Y) :
    (indFunctor G H Y).obj (objEquiv H Y y) =
      objEquiv G (MulAction.Induced G H Y) (MulAction.Induced.incl G H Y y) :=
  map_obj H.subtype (MulAction.Induced.incl G H Y) y

@[simp, grind =]
theorem back_indFunctor_obj (a : ActionCategory H Y) :
    ((indFunctor G H Y).obj a).back = MulAction.Induced.incl G H Y a.back :=
  back_map_obj H.subtype (MulAction.Induced.incl G H Y) a

@[simp, grind =]
theorem indFunctor_map_hom {a b : ActionCategory H Y} (f : a ⟶ b) :
    ((indFunctor G H Y).map f).hom = H.subtype f.hom :=
  map_map_hom H.subtype (MulAction.Induced.incl G H Y) f

/-- Faithfulness of `ActionCategory.indFunctor G H Y`, inherited from injectivity of `H.subtype`. -/
instance instFaithfulIndFunctor : (indFunctor G H Y).Faithful :=
  faithful_map H.subtype (MulAction.Induced.incl G H Y) H.subtype_injective

/-- Fullness of `ActionCategory.indFunctor G H Y`, deduced from the slice property
`MulAction.Induced.smul_incl_eq_incl_iff`. -/
instance instFullIndFunctor : (indFunctor G H Y).Full :=
  (full_map_iff H.subtype (MulAction.Induced.incl G H Y)).mpr fun _ _ _ hg ↦
    MulAction.Induced.smul_incl_eq_incl_iff.mp hg

/-- Essential surjectivity of `ActionCategory.indFunctor G H Y`: every element `[g, y]_H` is
connected to `[1, y]_H` in `ActionCategory G (MulAction.Induced G H Y)` via the arrow labelled
`g`. -/
instance instEssSurjIndFunctor : (indFunctor G H Y).EssSurj where
  mem_essImage a := by
    obtain ⟨g, y, hgy⟩ : ∃ (g : G) (y : Y), a.back = MulAction.Induced.mk H g y :=
      a.back.ind fun g y ↦ ⟨g, y, rfl⟩
    have ha : objEquiv G (MulAction.Induced G H Y)
        (g • MulAction.Induced.incl G H Y y) = a :=
      back_injective ((MulAction.Induced.mk_eq_smul_incl g y).symm.trans hgy.symm)
    refine ⟨objEquiv H Y y, ⟨?_⟩⟩
    rw [indFunctor_obj]
    exact ((Groupoid.isoEquivHom _ _).symm (Functor.Elements.homMk g rfl)).trans (eqToIso ha)

/-- `ActionCategory.indFunctor G H Y` is an equivalence of groupoids. -/
instance instIsEquivalenceIndFunctor : (indFunctor G H Y).IsEquivalence where

/-- The *Morita induction equivalence*
`ActionCategory H Y ≌ ActionCategory G (MulAction.Induced G H Y)` whose forward functor is
`ActionCategory.indFunctor G H Y`. -/
@[expose] noncomputable def indEquivalence :
    ActionCategory H Y ≌ ActionCategory G (MulAction.Induced G H Y) :=
  (indFunctor G H Y).asEquivalence

/-- Explicit unfolding of `ActionCategory.indEquivalence`. -/
theorem indEquivalence_def : indEquivalence G H Y = (indFunctor G H Y).asEquivalence := rfl

@[simp, grind =]
theorem indEquivalence_functor : (indEquivalence G H Y).functor = indFunctor G H Y := rfl

end MoritaInduction

section CosetAndOrbitStabilizer

/-- An `M`-equivariant bijection `e : X ≃[M] Y` induces an explicit equivalence of action categories
`ActionCategory M X ≌ ActionCategory M Y` via `ActionCategory.map`. -/
@[expose] def mapEquiv {M : Type*} [Monoid M] {X Y : Type*} [MulAction M X] [MulAction M Y]
    (e : X ≃[M] Y) : ActionCategory M X ≌ ActionCategory M Y where
  functor := map (MonoidHom.id M) e.toMulActionHom
  inverse := map (MonoidHom.id M) (MulActionEquiv.symm e).toMulActionHom
  unitIso := NatIso.ofComponents
    (fun _ ↦ eqToIso <| back_injective <| by simp [MulActionEquiv.symm_apply_apply])
    fun _ ↦ Functor.Elements.hom_ext (by simp [ActionCategory.comp_hom, eqToHom_hom])
  counitIso := NatIso.ofComponents
    (fun _ ↦ eqToIso <| back_injective <| by simp [MulActionEquiv.apply_symm_apply])
    fun _ ↦ Functor.Elements.hom_ext (by simp [ActionCategory.comp_hom, eqToHom_hom])
  functor_unitIso_comp _ := Functor.Elements.hom_ext
    (by simp [ActionCategory.comp_hom, eqToHom_hom, ActionCategory.id_hom])

/-- Explicit unfolding of `ActionCategory.mapEquiv`. -/
theorem mapEquiv_def {M : Type*} [Monoid M] {X Y : Type*} [MulAction M X] [MulAction M Y]
    (e : X ≃[M] Y) : mapEquiv e =
    { functor := map (MonoidHom.id M) e.toMulActionHom
      inverse := map (MonoidHom.id M) (MulActionEquiv.symm e).toMulActionHom
      unitIso := (mapEquiv e).unitIso, counitIso := (mapEquiv e).counitIso
      functor_unitIso_comp := (mapEquiv e).functor_unitIso_comp } := rfl

@[simp, grind =] theorem mapEquiv_functor {M : Type*} [Monoid M] {X Y : Type*} [MulAction M X]
    [MulAction M Y] (e : X ≃[M] Y) :
    (mapEquiv e).functor = map (MonoidHom.id M) e.toMulActionHom := rfl

@[simp, grind =] theorem mapEquiv_inverse {M : Type*} [Monoid M] {X Y : Type*} [MulAction M X]
    [MulAction M Y] (e : X ≃[M] Y) :
    (mapEquiv e).inverse = map (MonoidHom.id M) (MulActionEquiv.symm e).toMulActionHom := rfl

/-- Canonical equivalence `SingleObj M ≌ ActionCategory M PUnit` between the one-object category of
a monoid `M` and its action category on the one-point type `PUnit`. -/
@[expose] def singleObjPUnitEquivalence (M : Type*) [Monoid M] :
    SingleObj M ≌ ActionCategory M PUnit where
  functor := singleObjFunctor (MonoidHom.id M) PUnit.unit fun _ ↦ rfl
  inverse := π M PUnit
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun _ ↦ eqToIso (back_injective (Subsingleton.elim _ _)))
    fun _ ↦ Functor.Elements.hom_ext (by simp [ActionCategory.comp_hom, eqToHom_hom])
  functor_unitIso_comp _ := Functor.Elements.hom_ext (by simp [ActionCategory.id_hom])

/-- Explicit unfolding of `ActionCategory.singleObjPUnitEquivalence`. -/
theorem singleObjPUnitEquivalence_def (M : Type*) [Monoid M] : singleObjPUnitEquivalence M =
    { functor := singleObjFunctor (MonoidHom.id M) PUnit.unit fun _ ↦ rfl, inverse := π M PUnit
      unitIso := Iso.refl _, counitIso := (singleObjPUnitEquivalence M).counitIso
      functor_unitIso_comp := (singleObjPUnitEquivalence M).functor_unitIso_comp } := rfl

@[simp, grind =]
theorem singleObjPUnitEquivalence_functor_obj (M : Type*) [Monoid M] (a : SingleObj M) :
    (singleObjPUnitEquivalence M).functor.obj a = objEquiv M PUnit PUnit.unit := rfl

@[simp, grind =]
theorem singleObjPUnitEquivalence_functor_map_hom (M : Type*) [Monoid M] {a b : SingleObj M}
    (m : a ⟶ b) : ((singleObjPUnitEquivalence M).functor.map m).hom = m := rfl

@[simp, grind =]
theorem singleObjPUnitEquivalence_inverse (M : Type*) [Monoid M] :
    (singleObjPUnitEquivalence M).inverse = π M PUnit := rfl

/-- Canonical coset Morita equivalence `SingleObj H ≌ ActionCategory G (G ⧸ H)` obtained by
composing `singleObjPUnitEquivalence H`, `indEquivalence G H PUnit`, and `mapEquiv` along
`MulAction.Induced.punitEquivQuotient G H`. -/
@[expose] noncomputable def singleObjSubgroupEquivalence (G : Type*) [Group G] (H : Subgroup G) :
    SingleObj H ≌ ActionCategory G (G ⧸ H) :=
  (singleObjPUnitEquivalence.{_, 0} H).trans <|
    (indEquivalence G H PUnit.{1}).trans <|
      mapEquiv (MulAction.Induced.punitEquivQuotient.{_, 0} G H)

/-- Explicit unfolding of `ActionCategory.singleObjSubgroupEquivalence`. -/
theorem singleObjSubgroupEquivalence_def (G : Type*) [Group G] (H : Subgroup G) :
    singleObjSubgroupEquivalence G H =
      ((singleObjPUnitEquivalence.{_, 0} H).trans <|
        (indEquivalence G H PUnit.{1}).trans <|
          mapEquiv (MulAction.Induced.punitEquivQuotient.{_, 0} G H)) := rfl

@[simp, grind =]
theorem singleObjSubgroupEquivalence_functor_obj (G : Type*) [Group G] (H : Subgroup G)
    (a : SingleObj H) :
    (singleObjSubgroupEquivalence G H).functor.obj a = objEquiv G (G ⧸ H) ((1 : G) : G ⧸ H) := by
  rw [singleObjSubgroupEquivalence_def, Equivalence.trans_functor, Equivalence.trans_functor,
    Functor.comp_obj, Functor.comp_obj, singleObjPUnitEquivalence_functor_obj,
    indEquivalence_functor, indFunctor_obj, mapEquiv_functor, map_obj]
  exact congrArg (objEquiv G (G ⧸ H)) (MulAction.Induced.punitEquivQuotient_incl PUnit.unit)

@[simp, grind =]
theorem singleObjSubgroupEquivalence_functor_map_hom (G : Type*) [Group G] (H : Subgroup G)
    {a b : SingleObj H} (h : a ⟶ b) :
    ((singleObjSubgroupEquivalence G H).functor.map h).hom = H.subtype h := by
  rw [singleObjSubgroupEquivalence_def, Equivalence.trans_functor, Equivalence.trans_functor,
    Functor.comp_map, Functor.comp_map, mapEquiv_functor, map_map_hom, MonoidHom.id_apply,
    indEquivalence_functor, indFunctor_map_hom, singleObjPUnitEquivalence_functor_map_hom]

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- Orbit–stabilizer bijection `↥(orbit G x₀) ≃ G ⧸ stabilizer G x₀` promoted to a bundled
`G`-equivariant bijection `↥(orbit G x₀) ≃[G] G ⧸ stabilizer G x₀`. -/
noncomputable def orbitMulActionEquivQuotientStabilizer (x₀ : X) :
    ↥(orbit G x₀) ≃[G] G ⧸ stabilizer G x₀ where
  __ := orbitEquivQuotientStabilizer G x₀
  map_smul' g x := by
    change orbitEquivQuotientStabilizer G x₀ (g • x) = g • orbitEquivQuotientStabilizer G x₀ x
    apply (orbitEquivQuotientStabilizer G x₀).symm.injective
    obtain ⟨q, hq⟩ := (orbitEquivQuotientStabilizer G x₀).symm.surjective x
    rw [← hq, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    induction q using QuotientGroup.induction_on with
    | H k => apply Subtype.ext; simp [orbitEquivQuotientStabilizer_symm_apply, mul_smul]

@[simp, grind =]
theorem coe_orbitMulActionEquivQuotientStabilizer_symm_apply (x₀ : X) (g : G) :
    (MulActionEquiv.symm (orbitMulActionEquivQuotientStabilizer x₀) (g : G ⧸ stabilizer G x₀) :
      X) = g • x₀ := by
  rw [← MulActionEquiv.apply_eq_toEquiv, MulActionEquiv.toEquiv_symm]
  exact orbitEquivQuotientStabilizer_symm_apply G x₀ g

/-- Transitive orbit–stabilizer bijection `G ⧸ stabilizer G x₀ ≃ X` promoted to a bundled
`G`-equivariant bijection `G ⧸ stabilizer G x₀ ≃[G] X`. -/
noncomputable def quotientStabilizerMulActionEquiv (x₀ : X) [IsPretransitive G X] :
    G ⧸ stabilizer G x₀ ≃[G] X where
  __ := TauCeti.quotientStabilizerEquiv G x₀
  map_smul' g q := TauCeti.quotientStabilizerEquiv_smul G x₀ g q

@[simp, grind =]
theorem quotientStabilizerMulActionEquiv_mk (x₀ : X) [IsPretransitive G X] (g : G) :
    quotientStabilizerMulActionEquiv x₀ (g : G ⧸ stabilizer G x₀) = g • x₀ :=
  TauCeti.quotientStabilizerEquiv_mk G x₀ g

/-- Canonical orbit–stabilizer Morita equivalence
`SingleObj (stabilizer G x₀) ≌ ActionCategory G ↥(orbit G x₀)` identifying the classifying groupoid
of the point stabilizer with the action groupoid on the orbit `orbit G x₀`. -/
@[expose] noncomputable def orbitSingleObjEquivalence (x₀ : X) :
    SingleObj (stabilizer G x₀) ≌ ActionCategory G ↥(orbit G x₀) :=
  (singleObjSubgroupEquivalence G (stabilizer G x₀)).trans <|
    mapEquiv (MulActionEquiv.symm (orbitMulActionEquivQuotientStabilizer x₀))

/-- Explicit unfolding of `ActionCategory.orbitSingleObjEquivalence`. -/
theorem orbitSingleObjEquivalence_def (x₀ : X) :
    orbitSingleObjEquivalence x₀ =
      ((singleObjSubgroupEquivalence G (stabilizer G x₀)).trans <|
        mapEquiv (MulActionEquiv.symm (orbitMulActionEquivQuotientStabilizer x₀))) := rfl

@[simp, grind =]
theorem orbitSingleObjEquivalence_functor_obj (x₀ : X) (a : SingleObj (stabilizer G x₀)) :
    (orbitSingleObjEquivalence x₀).functor.obj a =
      objEquiv G ↥(orbit G x₀) ⟨x₀, mem_orbit_self x₀⟩ := by
  rw [orbitSingleObjEquivalence_def, Equivalence.trans_functor, Functor.comp_obj,
    singleObjSubgroupEquivalence_functor_obj, mapEquiv_functor, map_obj]
  congr 1
  apply Subtype.ext
  exact (coe_orbitMulActionEquivQuotientStabilizer_symm_apply x₀ (1 : G)).trans (one_smul G x₀)

@[simp, grind =]
theorem orbitSingleObjEquivalence_functor_map_hom (x₀ : X) {a b : SingleObj (stabilizer G x₀)}
    (h : a ⟶ b) :
    ((orbitSingleObjEquivalence x₀).functor.map h).hom = (stabilizer G x₀).subtype h := by
  rw [orbitSingleObjEquivalence_def, Equivalence.trans_functor, Functor.comp_map,
    mapEquiv_functor, map_map_hom, MonoidHom.id_apply, singleObjSubgroupEquivalence_functor_map_hom]

/-- Canonical transitive orbit–stabilizer Morita equivalence
`SingleObj (stabilizer G x₀) ≌ ActionCategory G X` when `G` acts pretransitively on `X`. -/
@[expose] noncomputable def transitiveSingleObjEquivalence (x₀ : X) [IsPretransitive G X] :
    SingleObj (stabilizer G x₀) ≌ ActionCategory G X :=
  (singleObjSubgroupEquivalence G (stabilizer G x₀)).trans <|
    mapEquiv (quotientStabilizerMulActionEquiv x₀)

/-- Explicit unfolding of `ActionCategory.transitiveSingleObjEquivalence`. -/
theorem transitiveSingleObjEquivalence_def (x₀ : X) [IsPretransitive G X] :
    transitiveSingleObjEquivalence x₀ =
      ((singleObjSubgroupEquivalence G (stabilizer G x₀)).trans <|
        mapEquiv (quotientStabilizerMulActionEquiv x₀)) := rfl

@[simp, grind =]
theorem transitiveSingleObjEquivalence_functor_obj (x₀ : X) [IsPretransitive G X]
    (a : SingleObj (stabilizer G x₀)) :
    (transitiveSingleObjEquivalence x₀).functor.obj a = objEquiv G X x₀ := by
  rw [transitiveSingleObjEquivalence_def, Equivalence.trans_functor, Functor.comp_obj,
    singleObjSubgroupEquivalence_functor_obj, mapEquiv_functor, map_obj]
  congr 1
  exact (quotientStabilizerMulActionEquiv_mk x₀ (1 : G)).trans (one_smul G x₀)

@[simp, grind =]
theorem transitiveSingleObjEquivalence_functor_map_hom (x₀ : X) [IsPretransitive G X]
    {a b : SingleObj (stabilizer G x₀)} (h : a ⟶ b) :
    ((transitiveSingleObjEquivalence x₀).functor.map h).hom = (stabilizer G x₀).subtype h := by
  rw [transitiveSingleObjEquivalence_def, Equivalence.trans_functor, Functor.comp_map,
    mapEquiv_functor, map_map_hom, MonoidHom.id_apply, singleObjSubgroupEquivalence_functor_map_hom]

end CosetAndOrbitStabilizer

end CategoryTheory.ActionCategory

end PaperLib
