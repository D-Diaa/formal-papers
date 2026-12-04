/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.DoubleOrbit.Schreier
public import Mathlib.Algebra.Group.Action.Opposite

import Mathlib.Data.ZMod.Defs

/-!
# Twin Commuting Actions on Simply Transitive Torsors

This module develops the general theory of commuting left and right simply transitive group actions
(bi-torsors) over Mathlib's `MulAction G X`, `MulOpposite` (`MulAction Gᵐᵒᵖ X` for right actions),
`SMulCommClass G Gᵐᵒᵖ X`, `FaithfulSMul`, and `MulAction.IsSimplyTransitive`:

1. **Right-action bridge on `Gᵐᵒᵖ`**: constructing `MulAction Gᵐᵒᵖ X` from a right action law
   `act : X → G → X` (`PaperLib.MulAction.ofRightAct`), characterizing simple transitivity via
   unique right transporters (`PaperLib.MulAction.isSimplyTransitive_op_iff_existsUnique`,
   `PaperLib.MulAction.isSimplyTransitive_ofRightAct_iff`), establishing simple transitivity of
   right regular multiplication and faithfulness on nonempty torsors, and building the basepoint
   orbit bijection `PaperLib.MulAction.rightOrbitEquiv : G ≃ X` (`g ↦ MulOpposite.op g • x₀`).
2. **Canonical twin left action**: for any simply transitive right `G`-torsor `X` and basepoint
   `x₀ : X`, defining `PaperLib.MulAction.twinLeftAct G x₀` and
   `PaperLib.MulAction.twinLeftMulAction G x₀ : MulAction G X`, proving simple transitivity,
   faithfulness, right-commutation (`SMulCommClass G Gᵐᵒᵖ X`), and exact uniqueness
   (`PaperLib.MulAction.eq_twinLeftAct_of_comm`,
   `PaperLib.MulAction.existsUnique_leftMulAction_comm_right`).
3. **Dual canonical twin right action**: for any simply transitive left `G`-torsor `X` and
   basepoint `x₀ : X`, defining `PaperLib.MulAction.twinRightAct G x₀` and
   `PaperLib.MulAction.twinRightMulAction G x₀ : MulAction Gᵐᵒᵖ X`, proving simple transitivity,
   faithfulness, left-commutation, uniqueness, and mutual inversion with the twin left
   construction.
4. **Same-side conjugation obstruction**: proving that shifting the basepoint `x₀` to
   `MulOpposite.op b • x₀` conjugates the twin left action by `b`
   (`PaperLib.MulAction.twinLeftAct_op_smul_base`), hence agrees at `a : G` if and only if
   `Commute b a`, and collapses completely for `CommGroup G` (with private separation and collapse
   witnesses on `Equiv.Perm (Fin 3)` and `Multiplicative (ZMod 2)`).

## Main declarations

- `PaperLib.MulAction.ofRightAct`, `PaperLib.MulAction.ofRightAct_smul`,
  `PaperLib.MulAction.instIsCancelSMulOppositeSelf`,
  `PaperLib.MulAction.instIsSimplyTransitiveOppositeSelf`,
  `PaperLib.MulAction.faithfulSMul_of_isCancelSMul`,
  `PaperLib.MulAction.isSimplyTransitive_op_iff_existsUnique`,
  `PaperLib.MulAction.isSimplyTransitive_ofRightAct_iff`, `PaperLib.MulAction.rightOrbitEquiv`.
- `PaperLib.MulAction.twinLeftAct`, `PaperLib.MulAction.twinLeftMulAction`,
  `PaperLib.MulAction.isSimplyTransitive_twinLeftMulAction`,
  `PaperLib.MulAction.faithfulSMul_twinLeftMulAction`,
  `PaperLib.MulAction.twinLeftAct_comm_right`,
  `PaperLib.MulAction.smulCommClass_twinLeftMulAction`,
  `PaperLib.MulAction.eq_twinLeftAct_of_comm`,
  `PaperLib.MulAction.existsUnique_leftMulAction_comm_right`.
- `PaperLib.MulAction.twinRightAct`, `PaperLib.MulAction.twinRightMulAction`,
  `PaperLib.MulAction.isSimplyTransitive_twinRightMulAction`,
  `PaperLib.MulAction.faithfulSMul_twinRightMulAction`,
  `PaperLib.MulAction.twinRightAct_comm_left`,
  `PaperLib.MulAction.smulCommClass_twinRightMulAction`,
  `PaperLib.MulAction.eq_twinRightAct_of_comm`,
  `PaperLib.MulAction.existsUnique_rightMulAction_comm_left`,
  `PaperLib.MulAction.twinRightMulAction_twinLeftMulAction`,
  `PaperLib.MulAction.twinLeftMulAction_twinRightMulAction`.
- `PaperLib.MulAction.twinLeftAct_op_smul_base`,
  `PaperLib.MulAction.twinLeftAct_op_smul_base_eq_iff`,
  `PaperLib.MulAction.twinLeftAct_op_smul_base_ne_iff`,
  `PaperLib.MulAction.twinLeftAct_eq_op_smul_of_commGroup`,
  `PaperLib.MulAction.twinLeftAct_base_eq_of_commGroup`.
-/

public section

namespace PaperLib.MulAction

open _root_.MulAction

/-! ### Right-action bridge on `Gᵐᵒᵖ` and basepoint orbit bijections -/

section RightActionBridge

/-- Construct a canonical right monoid action `MulAction Gᵐᵒᵖ X` from an explicit right action
map `act : X → G → X` satisfying `act x 1 = x` and `act (act x g) h = act x (g * h)`. -/
@[instance_reducible]
def ofRightAct {G X : Type*} [Monoid G] (act : X → G → X)
    (one_act : ∀ x : X, act x 1 = x)
    (mul_act : ∀ (x : X) (g h : G), act (act x g) h = act x (g * h)) :
    MulAction Gᵐᵒᵖ X where
  smul g x := act x g.unop
  one_smul x := one_act x
  mul_smul g₁ g₂ x := by
    change act x (g₁ * g₂).unop = act (act x g₂.unop) g₁.unop
    rw [MulOpposite.unop_mul, mul_act]

/-- Scalar multiplication for `PaperLib.MulAction.ofRightAct` evaluates `g • x` to
`act x g.unop`. -/
@[simp]
theorem ofRightAct_smul {G X : Type*} [Monoid G] (act : X → G → X)
    (one_act : ∀ x : X, act x 1 = x)
    (mul_act : ∀ (x : X) (g h : G), act (act x g) h = act x (g * h))
    (g : Gᵐᵒᵖ) (x : X) :
    @SMul.smul Gᵐᵒᵖ X (ofRightAct act one_act mul_act).toSMul g x = act x g.unop :=
  (rfl)

/-- Right multiplication of any group `G` on itself (`MulAction Gᵐᵒᵖ G`) is free. -/
scoped instance instIsCancelSMulOppositeSelf (G : Type*) [Group G] : IsCancelSMul Gᵐᵒᵖ G where
  right_cancel' _ _ c h :=
    MulOpposite.unop_injective (mul_left_cancel (a := c) h)

/-- Right multiplication of any group `G` on itself (`MulAction Gᵐᵒᵖ G`) is simply transitive. -/
instance instIsSimplyTransitiveOppositeSelf (G : Type*) [Group G] :
    IsSimplyTransitive Gᵐᵒᵖ G where
  right_cancel' _ _ c h :=
    MulOpposite.unop_injective (mul_left_cancel (a := c) h)

/-- Any free action of a type `G` on a nonempty type `X` is faithful. -/
theorem faithfulSMul_of_isCancelSMul (G X : Type*) [SMul G X] [IsCancelSMul G X]
    [Nonempty X] : FaithfulSMul G X :=
  ⟨fun h ↦
    let ⟨x⟩ := ‹Nonempty X›
    IsCancelSMul.right_cancel _ _ x (h x)⟩

/-- A right group action `MulAction Gᵐᵒᵖ X` is simply transitive if and only if every ordered pair
`(x, y) : X × X` admits a unique transporter `g : G` satisfying `MulOpposite.op g • x = y`. -/
theorem isSimplyTransitive_op_iff_existsUnique (G X : Type*) [Group G] [MulAction Gᵐᵒᵖ X] :
    IsSimplyTransitive Gᵐᵒᵖ X ↔ ∀ x y : X, ∃! g : G, MulOpposite.op g • x = y := by
  rw [isSimplyTransitive_iff_existsUnique]
  refine forall₂_congr fun x y ↦ ⟨?_, ?_⟩
  · rintro ⟨g, hg, huniq⟩
    refine ⟨g.unop, by simpa using hg, fun g' hg' ↦ ?_⟩
    simpa using congrArg MulOpposite.unop (huniq (MulOpposite.op g') hg')
  · rintro ⟨g, hg, huniq⟩
    refine ⟨MulOpposite.op g, hg, fun g' hg' ↦ ?_⟩
    induction g' using MulOpposite.rec' with | _ a =>
    exact congrArg MulOpposite.op (huniq a hg')

/-- A right action `PaperLib.MulAction.ofRightAct act one_act mul_act` is simply transitive if and
only if every ordered pair `(x, y) : X × X` admits a unique `g : G` with `act x g = y`. -/
theorem isSimplyTransitive_ofRightAct_iff {G X : Type*} [Group G] (act : X → G → X)
    (one_act : ∀ x : X, act x 1 = x)
    (mul_act : ∀ (x : X) (g h : G), act (act x g) h = act x (g * h)) :
    @IsSimplyTransitive Gᵐᵒᵖ X _ (ofRightAct act one_act mul_act) ↔
      ∀ x y : X, ∃! g : G, act x g = y :=
  @isSimplyTransitive_op_iff_existsUnique G X _ (ofRightAct act one_act mul_act)

/-- For a simply transitive right action of `G` on `X` and a basepoint `x₀ : X`, the right-orbit
map `g ↦ MulOpposite.op g • x₀` is a bijection `G ≃ X`. -/
noncomputable def rightOrbitEquiv (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) : G ≃ X :=
  MulOpposite.opEquiv.trans (simplyTransitiveEquiv Gᵐᵒᵖ x₀)

/-- `PaperLib.MulAction.rightOrbitEquiv` evaluates at `g : G` to `MulOpposite.op g • x₀`. -/
@[simp, grind =]
theorem rightOrbitEquiv_apply (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) (g : G) :
    rightOrbitEquiv G x₀ g = MulOpposite.op g • x₀ := by
  rw [rightOrbitEquiv, Equiv.trans_apply, MulOpposite.opEquiv_apply, simplyTransitiveEquiv_apply]

/-- `PaperLib.MulAction.rightOrbitEquiv` maps `1 : G` to the basepoint `x₀`. -/
@[grind =]
theorem rightOrbitEquiv_one (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) :
    rightOrbitEquiv G x₀ 1 = x₀ := by
  simp

/-- `PaperLib.MulAction.rightOrbitEquiv` is right `G`-equivariant: multiplying by `h` on the right
acts by `MulOpposite.op h • ·`. -/
theorem rightOrbitEquiv_mul (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) (g h : G) :
    rightOrbitEquiv G x₀ (g * h) = MulOpposite.op h • rightOrbitEquiv G x₀ g := by
  simp [MulOpposite.op_mul, mul_smul]

/-- The inverse of `PaperLib.MulAction.rightOrbitEquiv` sends `MulOpposite.op g • x₀` back to
`g`. -/
@[simp, grind =]
theorem rightOrbitEquiv_symm_op_smul (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) (g : G) :
    (rightOrbitEquiv G x₀).symm (MulOpposite.op g • x₀) = g := by
  rw [← rightOrbitEquiv_apply, Equiv.symm_apply_apply]

/-- The inverse of `PaperLib.MulAction.rightOrbitEquiv G x₀` maps `x₀` to `1`. -/
@[simp, grind =]
theorem rightOrbitEquiv_symm_self (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) :
    (rightOrbitEquiv G x₀).symm x₀ = 1 := by
  simpa using rightOrbitEquiv_symm_op_smul G x₀ (1 : G)

/-- Acting on `x₀` on the right by `(rightOrbitEquiv G x₀).symm y` yields `y`. -/
@[simp, grind =]
theorem rightOrbitEquiv_symm_apply_smul (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ y : X) :
    MulOpposite.op ((rightOrbitEquiv G x₀).symm y) • x₀ = y := by
  rw [← rightOrbitEquiv_apply, Equiv.apply_symm_apply]

/-- The inverse of `PaperLib.MulAction.rightOrbitEquiv` returns the unique right transporter from
`x₀` to `y`. -/
theorem rightOrbitEquiv_symm_eq_iff (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ y : X) (g : G) :
    (rightOrbitEquiv G x₀).symm y = g ↔ MulOpposite.op g • x₀ = y := by
  rw [Equiv.symm_apply_eq, rightOrbitEquiv_apply, eq_comm]

/-- Right-translating `x` by `MulOpposite.op h` multiplies its `rightOrbitEquiv` coordinate on
the right by `h`. -/
theorem rightOrbitEquiv_symm_op_smul_right (G : Type*) {X : Type*} [Group G]
    [MulAction Gᵐᵒᵖ X] [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ x : X) (h : G) :
    (rightOrbitEquiv G x₀).symm (MulOpposite.op h • x) = (rightOrbitEquiv G x₀).symm x * h := by
  rw [rightOrbitEquiv_symm_eq_iff, MulOpposite.op_mul, mul_smul, rightOrbitEquiv_symm_apply_smul]

end RightActionBridge

/-! ### Canonical twin left action commuting with a simply transitive right action -/

section TwinLeftAction

variable (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] [IsSimplyTransitive Gᵐᵒᵖ X]

/-- The canonical twin left action `g •ₗ x := MulOpposite.op (g * (rightOrbitEquiv G x₀).symm x)
• x₀` attached to a simply transitive right `G`-torsor `X` and basepoint `x₀ : X`. -/
noncomputable def twinLeftAct (x₀ : X) (g : G) (x : X) : X :=
  MulOpposite.op (g * (rightOrbitEquiv G x₀).symm x) • x₀

/-- Structural unfolding of `PaperLib.MulAction.twinLeftAct`. -/
theorem twinLeftAct_def (x₀ : X) (g : G) (x : X) :
    twinLeftAct G x₀ g x = MulOpposite.op (g * (rightOrbitEquiv G x₀).symm x) • x₀ :=
  (rfl)

/-- Evaluation of `PaperLib.MulAction.twinLeftAct` in basepoint orbit coordinates:
`twinLeftAct G x₀ g (MulOpposite.op h • x₀) = MulOpposite.op (g * h) • x₀`. -/
@[simp, grind =]
theorem twinLeftAct_rightOrbitEquiv (x₀ : X) (g h : G) :
    twinLeftAct G x₀ g (MulOpposite.op h • x₀) = MulOpposite.op (g * h) • x₀ := by
  simp [twinLeftAct]

/-- At the basepoint `x₀`, `PaperLib.MulAction.twinLeftAct` acts by `MulOpposite.op g • x₀`. -/
@[simp, grind =]
theorem twinLeftAct_base (x₀ : X) (g : G) :
    twinLeftAct G x₀ g x₀ = MulOpposite.op g • x₀ := by
  simp [twinLeftAct]

/-- The identity element `1 : G` acts trivially under `PaperLib.MulAction.twinLeftAct`. -/
@[simp, grind =]
theorem twinLeftAct_one (x₀ : X) (x : X) :
    twinLeftAct G x₀ 1 x = x := by
  rw [twinLeftAct_def, one_mul, rightOrbitEquiv_symm_apply_smul]

/-- Left associativity law for `PaperLib.MulAction.twinLeftAct`. -/
theorem twinLeftAct_mul (x₀ : X) (g₁ g₂ : G) (x : X) :
    twinLeftAct G x₀ (g₁ * g₂) x = twinLeftAct G x₀ g₁ (twinLeftAct G x₀ g₂ x) := by
  rw [twinLeftAct_def, twinLeftAct_def, twinLeftAct_def, rightOrbitEquiv_symm_op_smul, mul_assoc]

/-- The `MulAction G X` instance associated to `PaperLib.MulAction.twinLeftAct G x₀`. -/
@[instance_reducible]
noncomputable def twinLeftMulAction (x₀ : X) : MulAction G X where
  smul := twinLeftAct G x₀
  one_smul := twinLeftAct_one G x₀
  mul_smul := twinLeftAct_mul G x₀

/-- Scalar multiplication under `PaperLib.MulAction.twinLeftMulAction` evaluates to
`PaperLib.MulAction.twinLeftAct`. -/
@[simp]
theorem twinLeftMulAction_smul (x₀ : X) (g : G) (x : X) :
    @SMul.smul G X (twinLeftMulAction G x₀).toSMul g x = twinLeftAct G x₀ g x :=
  (rfl)

/-- The canonical twin left action `PaperLib.MulAction.twinLeftMulAction G x₀` is simply
transitive. -/
theorem isSimplyTransitive_twinLeftMulAction (x₀ : X) :
    @IsSimplyTransitive G X _ (twinLeftMulAction G x₀) := by
  let _ := twinLeftMulAction G x₀
  rw [isSimplyTransitive_iff_existsUnique]
  intro x y
  refine ⟨(rightOrbitEquiv G x₀).symm y * ((rightOrbitEquiv G x₀).symm x)⁻¹, ?_, ?_⟩
  · change twinLeftAct G x₀ _ x = y
    rw [twinLeftAct_def, mul_assoc, inv_mul_cancel, mul_one, rightOrbitEquiv_symm_apply_smul]
  · intro g hg
    change twinLeftAct G x₀ g x = y at hg
    rw [twinLeftAct_def, ← rightOrbitEquiv_symm_eq_iff] at hg
    exact eq_mul_inv_of_mul_eq hg.symm

/-- The canonical twin left action `PaperLib.MulAction.twinLeftMulAction G x₀` is faithful. -/
theorem faithfulSMul_twinLeftMulAction (x₀ : X) :
    @FaithfulSMul G X (twinLeftMulAction G x₀).toSMul :=
  let _ := twinLeftMulAction G x₀
  let _ := isSimplyTransitive_twinLeftMulAction G x₀
  let _ : Nonempty X := ⟨x₀⟩
  faithfulSMul_of_isCancelSMul G X

/-- `PaperLib.MulAction.twinLeftAct G x₀` commutes with the ambient right action of `G` on `X`. -/
theorem twinLeftAct_comm_right (x₀ : X) (g h : G) (x : X) :
    MulOpposite.op h • twinLeftAct G x₀ g x = twinLeftAct G x₀ g (MulOpposite.op h • x) := by
  rw [twinLeftAct_def, twinLeftAct_def, ← mul_smul, ← MulOpposite.op_mul, mul_assoc,
    rightOrbitEquiv_symm_op_smul_right]

/-- `PaperLib.MulAction.twinLeftMulAction G x₀` satisfies `SMulCommClass G Gᵐᵒᵖ X` with the
ambient right action. -/
theorem smulCommClass_twinLeftMulAction (x₀ : X) :
    @SMulCommClass G Gᵐᵒᵖ X (twinLeftMulAction G x₀).toSMul _ :=
  let _ := twinLeftMulAction G x₀
  ⟨fun g h x ↦ by
    induction h using MulOpposite.rec' with | _ b =>
    exact (twinLeftAct_comm_right G x₀ g b x).symm⟩

/-- Pointwise uniqueness of the twin left action: any map `actL : G → X → X` commuting with the
right `G`-action and agreeing with `g ↦ MulOpposite.op g • x₀` at `x₀` equals
`PaperLib.MulAction.twinLeftAct G x₀`. -/
theorem eq_twinLeftAct_of_comm (x₀ : X) (actL : G → X → X)
    (hcomm : ∀ (g h : G) (x : X), MulOpposite.op h • actL g x = actL g (MulOpposite.op h • x))
    (hbase : ∀ g : G, actL g x₀ = MulOpposite.op g • x₀) :
    ∀ (g : G) (x : X), actL g x = twinLeftAct G x₀ g x := by
  intro g x
  set h := (rightOrbitEquiv G x₀).symm x
  have hx : MulOpposite.op h • x₀ = x := rightOrbitEquiv_symm_apply_smul G x₀ x
  rw [← hx, ← hcomm g h x₀, hbase g, ← mul_smul, ← MulOpposite.op_mul,
    twinLeftAct_rightOrbitEquiv]

/-- Uniqueness of the commuting `MulAction G X`: there is a unique left `G`-action on `X` that
commutes with the ambient right `G`-action and maps `x₀` to `MulOpposite.op g • x₀`. -/
theorem existsUnique_leftMulAction_comm_right (x₀ : X) :
    ∃! inst : MulAction G X,
      @SMulCommClass G Gᵐᵒᵖ X inst.toSMul _ ∧
        ∀ g : G, @SMul.smul G X inst.toSMul g x₀ = MulOpposite.op g • x₀ := by
  refine ⟨twinLeftMulAction G x₀,
    ⟨smulCommClass_twinLeftMulAction G x₀, twinLeftAct_base G x₀⟩, ?_⟩
  rintro inst ⟨hcomm, hbase⟩
  refine _root_.MulAction.ext (funext₂ fun g x ↦ eq_twinLeftAct_of_comm G x₀
    (fun a y ↦ @SMul.smul G X inst.toSMul a y) ?_ hbase g x)
  intro a b y
  exact (@SMulCommClass.smul_comm G Gᵐᵒᵖ X inst.toSMul _ hcomm a (MulOpposite.op b) y).symm

end TwinLeftAction

/-! ### Dual: canonical twin right action commuting with a simply transitive left action -/

section TwinRightAction

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [IsSimplyTransitive G X]

/-- Left-translating `x` by `h` multiplies its `simplyTransitiveEquiv` coordinate on the left by
`h`. -/
theorem simplyTransitiveEquiv_symm_smul_left (x₀ x : X) (h : G) :
    (simplyTransitiveEquiv G x₀).symm (h • x) = h * (simplyTransitiveEquiv G x₀).symm x := by
  rw [simplyTransitiveEquiv_symm_eq_iff, mul_smul, simplyTransitiveEquiv_symm_apply_smul]

/-- The canonical twin right action `x •ᵣ g := ((simplyTransitiveEquiv G x₀).symm x * g) • x₀`
attached to a simply transitive left `G`-torsor `X` and basepoint `x₀ : X`. -/
noncomputable def twinRightAct (x₀ : X) (x : X) (g : G) : X :=
  ((simplyTransitiveEquiv G x₀).symm x * g) • x₀

/-- Structural unfolding of `PaperLib.MulAction.twinRightAct`. -/
theorem twinRightAct_def (x₀ : X) (x : X) (g : G) :
    twinRightAct G x₀ x g = ((simplyTransitiveEquiv G x₀).symm x * g) • x₀ :=
  (rfl)

/-- Evaluation of `PaperLib.MulAction.twinRightAct` in basepoint orbit coordinates:
`twinRightAct G x₀ (h • x₀) g = (h * g) • x₀`. -/
@[simp, grind =]
theorem twinRightAct_smul_base (x₀ : X) (h g : G) :
    twinRightAct G x₀ (h • x₀) g = (h * g) • x₀ := by
  simp [twinRightAct]

/-- At the basepoint `x₀`, `PaperLib.MulAction.twinRightAct` acts by `g • x₀`. -/
@[simp, grind =]
theorem twinRightAct_base (x₀ : X) (g : G) :
    twinRightAct G x₀ x₀ g = g • x₀ := by
  simp [twinRightAct]

/-- The identity element `1 : G` acts trivially on the right under
`PaperLib.MulAction.twinRightAct`. -/
@[simp, grind =]
theorem twinRightAct_one (x₀ : X) (x : X) :
    twinRightAct G x₀ x 1 = x := by
  rw [twinRightAct_def, mul_one, simplyTransitiveEquiv_symm_apply_smul]

/-- Right associativity law for `PaperLib.MulAction.twinRightAct`. -/
theorem twinRightAct_mul (x₀ : X) (x : X) (g₁ g₂ : G) :
    twinRightAct G x₀ (twinRightAct G x₀ x g₁) g₂ = twinRightAct G x₀ x (g₁ * g₂) := by
  rw [twinRightAct_def, twinRightAct_def, twinRightAct_def, simplyTransitiveEquiv_symm_smul,
    mul_assoc]

/-- The `MulAction Gᵐᵒᵖ X` instance associated to `PaperLib.MulAction.twinRightAct G x₀`. -/
@[instance_reducible]
noncomputable def twinRightMulAction (x₀ : X) : MulAction Gᵐᵒᵖ X :=
  ofRightAct (twinRightAct G x₀) (twinRightAct_one G x₀) (twinRightAct_mul G x₀)

/-- Scalar multiplication under `PaperLib.MulAction.twinRightMulAction` evaluates to
`PaperLib.MulAction.twinRightAct`. -/
theorem twinRightMulAction_smul (x₀ : X) (g : Gᵐᵒᵖ) (x : X) :
    @SMul.smul Gᵐᵒᵖ X (twinRightMulAction G x₀).toSMul g x = twinRightAct G x₀ x g.unop :=
  (rfl)

/-- The canonical twin right action `PaperLib.MulAction.twinRightMulAction G x₀` is simply
transitive. -/
theorem isSimplyTransitive_twinRightMulAction (x₀ : X) :
    @IsSimplyTransitive Gᵐᵒᵖ X _ (twinRightMulAction G x₀) := by
  rw [twinRightMulAction, isSimplyTransitive_ofRightAct_iff]
  intro x y
  refine ⟨((simplyTransitiveEquiv G x₀).symm x)⁻¹ * (simplyTransitiveEquiv G x₀).symm y, ?_, ?_⟩
  · dsimp only
    rw [twinRightAct_def, ← mul_assoc, mul_inv_cancel, one_mul,
      simplyTransitiveEquiv_symm_apply_smul]
  · intro g hg
    rw [twinRightAct_def, ← simplyTransitiveEquiv_symm_eq_iff] at hg
    exact eq_inv_mul_of_mul_eq hg.symm

/-- The canonical twin right action `PaperLib.MulAction.twinRightMulAction G x₀` is faithful. -/
theorem faithfulSMul_twinRightMulAction (x₀ : X) :
    @FaithfulSMul Gᵐᵒᵖ X (twinRightMulAction G x₀).toSMul :=
  let _ := twinRightMulAction G x₀
  let _ := isSimplyTransitive_twinRightMulAction G x₀
  let _ : Nonempty X := ⟨x₀⟩
  faithfulSMul_of_isCancelSMul Gᵐᵒᵖ X

/-- `PaperLib.MulAction.twinRightAct G x₀` commutes with the ambient left action of `G` on `X`. -/
theorem twinRightAct_comm_left (x₀ : X) (h : G) (x : X) (g : G) :
    h • twinRightAct G x₀ x g = twinRightAct G x₀ (h • x) g := by
  rw [twinRightAct_def, twinRightAct_def, ← mul_smul, ← mul_assoc,
    simplyTransitiveEquiv_symm_smul_left]

/-- `PaperLib.MulAction.twinRightMulAction G x₀` satisfies `SMulCommClass G Gᵐᵒᵖ X` with the
ambient left action. -/
theorem smulCommClass_twinRightMulAction (x₀ : X) :
    @SMulCommClass G Gᵐᵒᵖ X _ (twinRightMulAction G x₀).toSMul :=
  let _ := twinRightMulAction G x₀
  ⟨fun h g x ↦ by
    induction g using MulOpposite.rec' with | _ a =>
    exact twinRightAct_comm_left G x₀ h x a⟩

/-- Pointwise uniqueness of the twin right action: any map `actR : X → G → X` commuting with the
left `G`-action and agreeing with `g ↦ g • x₀` at `x₀` equals
`PaperLib.MulAction.twinRightAct G x₀`. -/
theorem eq_twinRightAct_of_comm (x₀ : X) (actR : X → G → X)
    (hcomm : ∀ (h : G) (x : X) (g : G), h • actR x g = actR (h • x) g)
    (hbase : ∀ g : G, actR x₀ g = g • x₀) :
    ∀ (x : X) (g : G), actR x g = twinRightAct G x₀ x g := by
  intro x g
  set h := (simplyTransitiveEquiv G x₀).symm x
  have hx : h • x₀ = x := simplyTransitiveEquiv_symm_apply_smul G x₀ x
  rw [← hx, ← hcomm h x₀ g, hbase g, ← mul_smul, twinRightAct_smul_base]

/-- Uniqueness of the commuting `MulAction Gᵐᵒᵖ X`: there is a unique right `G`-action on `X`
that commutes with the ambient left `G`-action and sends `(x₀, g)` to `g • x₀`. -/
theorem existsUnique_rightMulAction_comm_left (x₀ : X) :
    ∃! inst : MulAction Gᵐᵒᵖ X,
      @SMulCommClass G Gᵐᵒᵖ X _ inst.toSMul ∧
        ∀ g : G, @SMul.smul Gᵐᵒᵖ X inst.toSMul (MulOpposite.op g) x₀ = g • x₀ := by
  refine ⟨twinRightMulAction G x₀,
    ⟨smulCommClass_twinRightMulAction G x₀, twinRightAct_base G x₀⟩, ?_⟩
  rintro inst ⟨hcomm, hbase⟩
  refine _root_.MulAction.ext (funext₂ fun g x ↦ ?_)
  induction g using MulOpposite.rec' with | _ a =>
  exact eq_twinRightAct_of_comm G x₀ (fun y b ↦ @SMul.smul Gᵐᵒᵖ X inst.toSMul (MulOpposite.op b) y)
    (fun h y b ↦ @SMulCommClass.smul_comm G Gᵐᵒᵖ X _ inst.toSMul hcomm h (MulOpposite.op b) y)
    hbase x a

end TwinRightAction

section TwinDuality

/-- Taking the twin right action of `PaperLib.MulAction.twinLeftMulAction G x₀` recovers the
original simply transitive right action `MulAction Gᵐᵒᵖ X`. -/
theorem twinRightMulAction_twinLeftMulAction (G : Type*) {X : Type*} [Group G]
    [instR : MulAction Gᵐᵒᵖ X] [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) :
    @twinRightMulAction G X _ (twinLeftMulAction G x₀)
      (isSimplyTransitive_twinLeftMulAction G x₀) x₀ = instR := by
  let _ := twinLeftMulAction G x₀
  let _ := isSimplyTransitive_twinLeftMulAction G x₀
  let _ := smulCommClass_twinLeftMulAction G x₀
  refine (@existsUnique_rightMulAction_comm_left G X _ _ _ x₀).unique
    ⟨smulCommClass_twinRightMulAction G x₀, twinRightAct_base G x₀⟩ ⟨inferInstance, ?_⟩
  intro g
  exact (twinLeftAct_base G x₀ g).symm

/-- Taking the twin left action of `PaperLib.MulAction.twinRightMulAction G x₀` recovers the
original simply transitive left action `MulAction G X`. -/
theorem twinLeftMulAction_twinRightMulAction (G : Type*) {X : Type*} [Group G]
    [instL : MulAction G X] [IsSimplyTransitive G X] (x₀ : X) :
    @twinLeftMulAction G X _ (twinRightMulAction G x₀)
      (isSimplyTransitive_twinRightMulAction G x₀) x₀ = instL := by
  let _ := twinRightMulAction G x₀
  let _ := isSimplyTransitive_twinRightMulAction G x₀
  let _ := smulCommClass_twinRightMulAction G x₀
  refine (@existsUnique_leftMulAction_comm_right G X _ _ _ x₀).unique
    ⟨smulCommClass_twinLeftMulAction G x₀, twinLeftAct_base G x₀⟩ ⟨inferInstance, ?_⟩
  intro g
  exact (twinRightAct_base G x₀ g).symm

end TwinDuality

/-! ### Same-side conjugation obstruction and concrete separation witnesses -/

section SameSideObstruction

/-- Shifting the basepoint `x₀` on the right by `b : G` shifts `rightOrbitEquiv` coordinates on
the left by `b⁻¹`. -/
theorem rightOrbitEquiv_symm_op_smul_base (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) (b : G) (x : X) :
    (rightOrbitEquiv G (MulOpposite.op b • x₀)).symm x = b⁻¹ * (rightOrbitEquiv G x₀).symm x := by
  rw [rightOrbitEquiv_symm_eq_iff, ← mul_smul, ← MulOpposite.op_mul, ← mul_assoc, mul_inv_cancel,
    one_mul, rightOrbitEquiv_symm_apply_smul]

/-- Same-side conjugation obstruction: shifting the basepoint `x₀` to `MulOpposite.op b • x₀`
conjugates the twin left action by `b`. -/
theorem twinLeftAct_op_smul_base (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) (b a : G) (x : X) :
    twinLeftAct G (MulOpposite.op b • x₀) a x = twinLeftAct G x₀ (b * a * b⁻¹) x := by
  rw [twinLeftAct_def, twinLeftAct_def, rightOrbitEquiv_symm_op_smul_base, ← mul_smul,
    ← MulOpposite.op_mul]
  simp only [mul_assoc]

/-- Shifting the basepoint by `MulOpposite.op b` preserves the twin left action at `a : G` if
and only if `b` and `a` commute (`Commute b a`). -/
theorem twinLeftAct_op_smul_base_eq_iff (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) (b a : G) :
    twinLeftAct G (MulOpposite.op b • x₀) a = twinLeftAct G x₀ a ↔ Commute b a := by
  constructor
  · intro h
    have hx₀ := congrFun h x₀
    rw [twinLeftAct_op_smul_base, twinLeftAct_base, twinLeftAct_base] at hx₀
    have hop := MulOpposite.op_inj.mp (IsCancelSMul.right_cancel _ _ x₀ hx₀)
    exact mul_inv_eq_iff_eq_mul.mp hop
  · intro h
    funext x
    rw [twinLeftAct_op_smul_base, h.eq, mul_inv_cancel_right]

/-- Shifting the basepoint by `MulOpposite.op b` changes the twin left action at `a : G` if and
only if `b` and `a` do not commute (`¬ Commute b a`). -/
theorem twinLeftAct_op_smul_base_ne_iff (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]
    [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) (b a : G) :
    twinLeftAct G (MulOpposite.op b • x₀) a ≠ twinLeftAct G x₀ a ↔ ¬ Commute b a :=
  (twinLeftAct_op_smul_base_eq_iff G x₀ b a).not

/-- Over an abelian group `G`, the twin left action collapses to the right action
`MulOpposite.op g • x` for every basepoint `x₀`. -/
theorem twinLeftAct_eq_op_smul_of_commGroup (G : Type*) {X : Type*} [CommGroup G]
    [MulAction Gᵐᵒᵖ X] [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ : X) (g : G) (x : X) :
    twinLeftAct G x₀ g x = MulOpposite.op g • x := by
  rw [twinLeftAct_def, mul_comm, MulOpposite.op_mul, mul_smul, rightOrbitEquiv_symm_apply_smul]

/-- Over an abelian group `G`, `PaperLib.MulAction.twinLeftAct` is completely independent of the
chosen basepoint. -/
theorem twinLeftAct_base_eq_of_commGroup (G : Type*) {X : Type*} [CommGroup G]
    [MulAction Gᵐᵒᵖ X] [IsSimplyTransitive Gᵐᵒᵖ X] (x₀ x₁ : X) :
    twinLeftAct G x₁ = twinLeftAct G x₀ := by
  funext g x
  rw [twinLeftAct_eq_op_smul_of_commGroup, twinLeftAct_eq_op_smul_of_commGroup]

/-- Concrete non-abelian separation witness on `Equiv.Perm (Fin 3)` acting on itself on the right:
shifting the basepoint from `1` by `b = Equiv.swap 0 1` strictly changes the twin left action at
`a = Equiv.swap 1 2` and produces a distinct left `MulAction`. -/
private theorem twinLeftAct_perm_fin_three_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      let b : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let a : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      b ≠ 1 ∧ ¬ Commute b a ∧
        twinLeftAct (Equiv.Perm (Fin 3)) (MulOpposite.op b • (1 : Equiv.Perm (Fin 3))) a ≠
          twinLeftAct (Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3)) a ∧
        twinLeftMulAction (Equiv.Perm (Fin 3)) (MulOpposite.op b • (1 : Equiv.Perm (Fin 3))) ≠
          twinLeftMulAction (Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3)) := by
  let b : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let a : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hb1 : b ≠ 1 := by
    intro h
    have h0 : b 0 = (1 : Equiv.Perm (Fin 3)) 0 := DFunLike.congr_fun h 0
    have hne : b 0 ≠ (1 : Equiv.Perm (Fin 3)) 0 := by decide
    exact hne h0
  have hncomm : ¬ Commute b a := by
    intro h
    have h0 : (b * a) 0 = (a * b) 0 := DFunLike.congr_fun h.eq 0
    have hne : (b * a) 0 ≠ (a * b) 0 := by decide
    exact hne h0
  have hact : twinLeftAct (Equiv.Perm (Fin 3)) (MulOpposite.op b • (1 : Equiv.Perm (Fin 3))) a ≠
      twinLeftAct (Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3)) a :=
    (twinLeftAct_op_smul_base_ne_iff (Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3)) b a).mpr hncomm
  refine ⟨⟨⟨b, 1, hb1⟩⟩, hb1, hncomm, hact, fun hm ↦ hact ?_⟩
  have hsm := congrArg (fun inst : MulAction (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) ↦
    fun x : Equiv.Perm (Fin 3) ↦ @SMul.smul _ _ inst.toSMul a x) hm
  simpa [twinLeftMulAction_smul] using hsm

/-- Concrete abelian witness on `Multiplicative (ZMod 2)` acting on itself on the right:
shifting the basepoint from `1` by the nontrivial element `b = Multiplicative.ofAdd (1 : ZMod 2)`
leaves the twin left action and `MulAction` identical. -/
private theorem twinLeftAct_multiplicative_zmod_two_witness :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      let b : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      b ≠ 1 ∧
        (∀ a : Multiplicative (ZMod 2),
          twinLeftAct (Multiplicative (ZMod 2))
              (MulOpposite.op b • (1 : Multiplicative (ZMod 2))) a =
            twinLeftAct (Multiplicative (ZMod 2)) (1 : Multiplicative (ZMod 2)) a) ∧
        twinLeftMulAction (Multiplicative (ZMod 2))
            (MulOpposite.op b • (1 : Multiplicative (ZMod 2))) =
          twinLeftMulAction (Multiplicative (ZMod 2)) (1 : Multiplicative (ZMod 2)) := by
  let b : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hb1 : b ≠ 1 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  have hact : ∀ a : Multiplicative (ZMod 2),
      twinLeftAct (Multiplicative (ZMod 2))
          (MulOpposite.op b • (1 : Multiplicative (ZMod 2))) a =
        twinLeftAct (Multiplicative (ZMod 2)) (1 : Multiplicative (ZMod 2)) a :=
    fun a ↦ (twinLeftAct_op_smul_base_eq_iff (Multiplicative (ZMod 2))
      (1 : Multiplicative (ZMod 2)) b a).mpr (Commute.all b a)
  refine ⟨⟨⟨b, 1, hb1⟩⟩, hb1, hact, ?_⟩
  exact _root_.MulAction.ext (funext fun a ↦ hact a)

end SameSideObstruction

end PaperLib.MulAction
