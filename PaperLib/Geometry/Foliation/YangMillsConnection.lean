/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Foliation.FormalFoliation
public import PaperLib.Geometry.Diffeology.PrincipalBundle
public import Mathlib.Topology.Homotopy.Path

/-!
# Diffeological Group Bundles, Restricted Holonomy, and Vertical Lie Actions

This module develops foundational structures for diffeological group bundles, fiberwise actions,
functorial path parallel transport with restricted holonomy in the fiberwise smooth identity
component, vertical Lie algebra actions on formal neighborhoods, field redefinitions of formal
Ehresmann connections, and the inner group bundle of a diffeological principal bundle.

## Main declarations

- `PaperLib.FormalFoliation.smoothIdentityComponent`: smooth identity component of a diffeological
  group.
- `PaperLib.FormalFoliation.DiffeologicalGroupBundle`: diffeological group bundle over a
  diffeological space, with fiberwise group/diffeological group structures, smooth identity
  component `idComp`, and trivial product bundle `trivial`.
- `PaperLib.FormalFoliation.FiberAction`: smooth fiberwise action of a diffeological group bundle,
  faithfulness `FiberAction.IsFaithful`, and canonical left action `FiberAction.trivialLeft`.
- `PaperLib.FormalFoliation.PathParallelTransport`,
  `PaperLib.FormalFoliation.CompatibleParallelTransport`,
  `PaperLib.FormalFoliation.HasRestrictedHolonomyInIdComp`,
  `PaperLib.FormalFoliation.CompatibleRestrictedHolonomyPair`: functorial path parallel transport,
  action compatibility, and restricted holonomy landing in `G.idComp x`.
- `PaperLib.FormalFoliation.VerticalLieAction`,
  `PaperLib.FormalFoliation.FormalEhresmannConnection.fieldRedefinition`: `C^∞(L)`-linear vertical
  Lie algebra actions on a formal neighborhood and affine field redefinitions of formal Ehresmann
  connections.
- `PaperLib.Diffeology.PrincipalBundle.innerGroupBundle`,
  `PaperLib.Diffeology.PrincipalBundle.innerGroupFiberAction`: inner diffeological group bundle
  `c_H(P) = (P × H)/H → L` of a diffeological principal bundle and its fiberwise action on
  associated bundles.
-/

noncomputable section

universe u v w uA uL

open Bundle Manifold TopologicalSpace Diffeology FormalFoliation
open scoped ContDiff Manifold Topology

namespace PaperLib

namespace FormalFoliation

/-! ### 1. Diffeological group bundles and smooth identity components -/

/-- Smooth identity component of a diffeological group `Γ`, consisting of elements joined to `1` by
a smooth curve `ℝ → Γ`. -/
public def smoothIdentityComponent (Γ : Type*) [Group Γ] [DiffeologicalSpace Γ]
    [Diffeology.IsDiffeologicalGroup Γ] : Subgroup Γ where
  carrier := {g : Γ | ∃ γ : ℝ → Γ, DSmooth γ ∧ γ 0 = 1 ∧ γ 1 = g}
  one_mem' := ⟨fun _ ↦ 1, dSmooth_const, rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨γ₁, hγ₁, h10, h11⟩ ⟨γ₂, hγ₂, h20, h21⟩
    exact ⟨fun t ↦ γ₁ t * γ₂ t, hγ₁.mul hγ₂, by simp [h10, h20], by simp [h11, h21]⟩
  inv_mem' := by
    rintro a ⟨γ, hγ, h0, h1⟩
    exact ⟨fun t ↦ (γ t)⁻¹, hγ.inv, by simp [h0], by simp [h1]⟩

/-- Membership characterization for `smoothIdentityComponent`. -/
public theorem mem_smoothIdentityComponent_iff {Γ : Type*} [Group Γ] [DiffeologicalSpace Γ]
    [Diffeology.IsDiffeologicalGroup Γ] {g : Γ} :
    g ∈ smoothIdentityComponent Γ ↔ ∃ γ : ℝ → Γ, DSmooth γ ∧ γ 0 = 1 ∧ γ 1 = g := Iff.rfl

/-- For any discrete diffeological group `Γ`, the smooth identity component is trivial (`⊥`). -/
public theorem smoothIdentityComponent_eq_bot_of_isDiscrete (Γ : Type*) [Group Γ]
    [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ]
    [Diffeology.IsDiscreteDiffeology Γ] :
    smoothIdentityComponent Γ = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨γ, hγ, h0, h1⟩
  rw [Subgroup.mem_bot, ← h1, ← h0]
  have hp : IsPlot (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    isPlot_iff_contDiff.mpr (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hconst := (Diffeology.IsDiscreteDiffeology.isPlot_iff).mp (hγ 1 _ hp)
  exact hconst (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    (WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)))

/-- A **diffeological group bundle** `𝒢 → L` over a diffeological space `L`. -/
public structure DiffeologicalGroupBundle.{u₀, v₀} (L : Type u₀) [DiffeologicalSpace L] where
  /-- Total space of the diffeological group bundle. -/
  Total : Type v₀
  /-- Diffeology on the total space `Total`. -/
  instDiff : DiffeologicalSpace Total
  /-- Smooth bundle projection to the base `L`. -/
  proj : Total → L
  /-- Smooth identity section over `L`. -/
  one : L → Total
  /-- Fiberwise multiplication operation. -/
  mul : Total → Total → Total
  /-- Fiberwise inversion operation. -/
  inv : Total → Total
  /-- The identity section lands in the fiber over `x`. -/
  proj_one : ∀ x : L, proj (one x) = x
  /-- Multiplication preserves fibers. -/
  proj_mul : ∀ {g h : Total}, proj g = proj h → proj (mul g h) = proj g
  /-- Inversion preserves fibers. -/
  proj_inv : ∀ g : Total, proj (inv g) = proj g
  /-- Left identity law on each fiber. -/
  one_mul : ∀ g : Total, mul (one (proj g)) g = g
  /-- Right identity law on each fiber. -/
  mul_one : ∀ g : Total, mul g (one (proj g)) = g
  /-- Left inverse law on each fiber. -/
  inv_mul_cancel : ∀ g : Total, mul (inv g) g = one (proj g)
  /-- Right inverse law on each fiber. -/
  mul_inv_cancel : ∀ g : Total, mul g (inv g) = one (proj g)
  /-- Associativity of fiberwise multiplication. -/
  mul_assoc : ∀ {g h k : Total}, proj g = proj h → proj h = proj k →
    mul (mul g h) k = mul g (mul h k)
  /-- Smoothness of the bundle projection. -/
  dSmooth_proj : let _ : DiffeologicalSpace Total := instDiff; DSmooth proj
  /-- Smoothness of the identity section. -/
  dSmooth_one : let _ : DiffeologicalSpace Total := instDiff; DSmooth one
  /-- Smoothness of fiberwise inversion. -/
  dSmooth_inv : let _ : DiffeologicalSpace Total := instDiff; DSmooth inv
  /-- Smoothness of fiberwise multiplication on the fiber product. -/
  dSmooth_mul : let _ : DiffeologicalSpace Total := instDiff
    DSmooth (fun q : {gh : Total × Total // proj gh.1 = proj gh.2} ↦ mul q.1.1 q.1.2)

namespace DiffeologicalGroupBundle
section Basic
variable {L : Type u} [DiffeologicalSpace L] (G : DiffeologicalGroupBundle.{u, v} L)

/-- Canonical diffeology on the total space of a diffeological group bundle. -/
public instance instDiffeologicalSpaceTotal : DiffeologicalSpace G.Total := G.instDiff

/-- Fiber of the diffeological group bundle over `x : L`. -/
public abbrev Fiber (x : L) : Type v := {g : G.Total // G.proj g = x}

/-- Group structure on the fiber `G.Fiber x` over `x : L`. -/
public instance instGroupFiber (x : L) : Group (G.Fiber x) where
  one := ⟨G.one x, G.proj_one x⟩
  mul a b := ⟨G.mul a.1 b.1, (G.proj_mul (a.2.trans b.2.symm)).trans a.2⟩
  inv a := ⟨G.inv a.1, (G.proj_inv a.1).trans a.2⟩
  mul_assoc a b c := Subtype.ext (G.mul_assoc (a.2.trans b.2.symm) (b.2.trans c.2.symm))
  one_mul a := Subtype.ext (by
    change G.mul (G.one x) a.1 = a.1; rw [congrArg G.one a.2.symm, G.one_mul])
  mul_one a := Subtype.ext (by
    change G.mul a.1 (G.one x) = a.1; rw [congrArg G.one a.2.symm, G.mul_one])
  inv_mul_cancel a := Subtype.ext (by
    change G.mul (G.inv a.1) a.1 = G.one x; rw [G.inv_mul_cancel, a.2])

/-- Underlying total-space element of the fiber identity. -/
@[simp] public theorem one_fiber_val (x : L) : ((1 : G.Fiber x) : G.Total) = G.one x := rfl

/-- Underlying total-space element of a fiber product. -/
@[simp] public theorem mul_fiber_val (x : L) (a b : G.Fiber x) :
    ((a * b : G.Fiber x) : G.Total) = G.mul a.1 b.1 := rfl

/-- Underlying total-space element of a fiber inverse. -/
@[simp] public theorem inv_fiber_val (x : L) (a : G.Fiber x) :
    ((a⁻¹ : G.Fiber x) : G.Total) = G.inv a.1 := rfl

/-- Diffeological group structure on the fiber `G.Fiber x` over `x : L`. -/
public instance instIsDiffeologicalGroupFiber (x : L) :
    Diffeology.IsDiffeologicalGroup (G.Fiber x) where
  dSmooth_mul :=
    (G.dSmooth_mul.comp
      (((TauCeti.Diffeology.dSmooth_subtype_val.comp TauCeti.Diffeology.dSmooth_fst).prodMk
        (TauCeti.Diffeology.dSmooth_subtype_val.comp TauCeti.Diffeology.dSmooth_snd)).subtype_mk
        fun p : G.Fiber x × G.Fiber x ↦ p.1.2.trans p.2.2.symm)).subtype_mk
      fun p : G.Fiber x × G.Fiber x ↦ (p.1 * p.2).2
  dSmooth_inv :=
    (G.dSmooth_inv.comp TauCeti.Diffeology.dSmooth_subtype_val).subtype_mk fun a ↦ a⁻¹.2

/-- Canonical fiberwise smooth identity component `G_x^0` of `G` over `x : L`. -/
@[expose] public def idComp (x : L) : Subgroup (G.Fiber x) :=
  smoothIdentityComponent (G.Fiber x)

/-- For a discrete fiber `G.Fiber x`, `G.idComp x` is trivial (`⊥`). -/
public theorem idComp_eq_bot_of_isDiscrete (x : L)
    [Diffeology.IsDiscreteDiffeology (G.Fiber x)] :
    G.idComp x = ⊥ :=
  smoothIdentityComponent_eq_bot_of_isDiscrete (G.Fiber x)

end Basic

/-- The trivial product diffeological group bundle `L × Γ → L`. -/
@[expose] public def trivial (L : Type u) [DiffeologicalSpace L]
    (Γ : Type v) [Group Γ] [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ] :
    DiffeologicalGroupBundle.{u, max u v} L where
  Total := L × Γ
  instDiff := inferInstance
  proj := Prod.fst
  one x := (x, 1)
  mul a b := (a.1, a.2 * b.2)
  inv a := (a.1, a.2⁻¹)
  proj_one _ := rfl
  proj_mul _ := rfl
  proj_inv _ := rfl
  one_mul _ := Prod.ext rfl (_root_.one_mul _)
  mul_one _ := Prod.ext rfl (_root_.mul_one _)
  inv_mul_cancel _ := Prod.ext rfl (_root_.inv_mul_cancel _)
  mul_inv_cancel _ := Prod.ext rfl (_root_.mul_inv_cancel _)
  mul_assoc _ _ := Prod.ext rfl (_root_.mul_assoc _ _ _)
  dSmooth_proj := TauCeti.Diffeology.dSmooth_fst
  dSmooth_one := dSmooth_id.prodMk dSmooth_const
  dSmooth_inv := TauCeti.Diffeology.dSmooth_fst.prodMk
    (Diffeology.dSmooth_inv.comp TauCeti.Diffeology.dSmooth_snd)
  dSmooth_mul := DSmooth.comp
    ((TauCeti.Diffeology.dSmooth_fst.comp TauCeti.Diffeology.dSmooth_fst).prodMk
      (Diffeology.dSmooth_mul.comp
        ((TauCeti.Diffeology.dSmooth_snd.comp TauCeti.Diffeology.dSmooth_fst).prodMk
          (TauCeti.Diffeology.dSmooth_snd.comp TauCeti.Diffeology.dSmooth_snd))))
    TauCeti.Diffeology.dSmooth_subtype_val

/-- Projection formula for the trivial product group bundle. -/
@[simp] public theorem trivial_proj (L : Type u) [DiffeologicalSpace L]
    (Γ : Type v) [Group Γ] [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ] :
    (trivial L Γ).proj = Prod.fst := rfl

/-- Identity section formula for the trivial product group bundle. -/
@[simp] public theorem trivial_one (L : Type u) [DiffeologicalSpace L]
    (Γ : Type v) [Group Γ] [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ] (x : L) :
    (trivial L Γ).one x = (x, (1 : Γ)) := rfl

/-- Multiplication formula for the trivial product group bundle. -/
@[simp] public theorem trivial_mul (L : Type u) [DiffeologicalSpace L]
    (Γ : Type v) [Group Γ] [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ]
    (a b : L × Γ) : (trivial L Γ).mul a b = (a.1, a.2 * b.2) := rfl

/-- Inversion formula for the trivial product group bundle. -/
@[simp] public theorem trivial_inv (L : Type u) [DiffeologicalSpace L]
    (Γ : Type v) [Group Γ] [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ]
    (a : L × Γ) : (trivial L Γ).inv a = (a.1, a.2⁻¹) := rfl

end DiffeologicalGroupBundle

/-! ### 2. Fiberwise group bundle actions -/

/-- A smooth fiberwise action of a diffeological group bundle `G → L` on `projE : E → L`. -/
public structure FiberAction {L : Type u} [DiffeologicalSpace L]
    (G : DiffeologicalGroupBundle.{u, w} L) (E : Type v) [DiffeologicalSpace E]
    (projE : E → L) where
  /-- Fiberwise group action map `G.Total → E → E`. -/
  act : G.Total → E → E
  /-- The action preserves fibers over `L`. -/
  proj_act : ∀ (g : G.Total) (p : E), G.proj g = projE p → projE (act g p) = projE p
  /-- The fiberwise identity element acts trivially. -/
  one_act : ∀ p : E, act (G.one (projE p)) p = p
  /-- Compatibility of the action with fiberwise multiplication. -/
  mul_act : ∀ {g h : G.Total} {p : E},
    G.proj g = G.proj h → G.proj h = projE p → act (G.mul g h) p = act g (act h p)
  /-- Smoothness of the action on the fiber product `G.Total ×_L E`. -/
  dSmooth_act : DSmooth (fun q : {gp : G.Total × E // G.proj gp.1 = projE gp.2} ↦ act q.1.1 q.1.2)

attribute [simp] FiberAction.one_act FiberAction.mul_act

namespace FiberAction
section Basic
variable {L : Type u} [DiffeologicalSpace L] {G : DiffeologicalGroupBundle.{u, w} L}
  {E : Type v} [DiffeologicalSpace E] {projE : E → L}

/-- Faithfulness of a fiberwise group bundle action. -/
public def IsFaithful (α : FiberAction G E projE) : Prop :=
  ∀ (x : L) (g : G.Fiber x), (∀ p : {p : E // projE p = x}, α.act g.1 p.1 = p.1) → g = 1

/-- Unfolding characterization of `FiberAction.IsFaithful`. -/
public theorem isFaithful_iff (α : FiberAction G E projE) :
    α.IsFaithful ↔
      ∀ (x : L) (g : G.Fiber x), (∀ p : {p : E // projE p = x}, α.act g.1 p.1 = p.1) → g = 1 :=
  Iff.rfl

end Basic

/-- Canonical fiberwise left multiplication action of `L × Γ` on itself. -/
@[expose] public def trivialLeft (L : Type u) [DiffeologicalSpace L]
    (Γ : Type v) [Group Γ] [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ] :
    FiberAction (DiffeologicalGroupBundle.trivial L Γ) (L × Γ) Prod.fst where
  act g p := (p.1, g.2 * p.2)
  proj_act _ _ _ := rfl
  one_act _ := Prod.ext rfl (one_mul _)
  mul_act _ _ := Prod.ext rfl (mul_assoc _ _ _)
  dSmooth_act := DSmooth.comp
    ((TauCeti.Diffeology.dSmooth_fst.comp TauCeti.Diffeology.dSmooth_snd).prodMk
      (dSmooth_mul.comp ((TauCeti.Diffeology.dSmooth_snd.comp TauCeti.Diffeology.dSmooth_fst).prodMk
        (TauCeti.Diffeology.dSmooth_snd.comp TauCeti.Diffeology.dSmooth_snd))))
    TauCeti.Diffeology.dSmooth_subtype_val

/-- Fiberwise left multiplication of `L × Γ` on itself is faithful. -/
public theorem trivialLeft_isFaithful (L : Type u) [DiffeologicalSpace L]
    (Γ : Type v) [Group Γ] [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ] :
    (trivialLeft L Γ).IsFaithful := by
  intro x g hg
  have h1 := hg ⟨(x, 1), rfl⟩
  have h2 : g.1.2 = 1 := by
    simpa [trivialLeft] using congrArg Prod.snd h1
  exact Subtype.ext (Prod.ext g.2 h2)

end FiberAction

/-! ### 3. Path parallel transport and restricted holonomy -/

/-- Functorial parallel transport along continuous paths in `L` on the fibers of `proj : E → L`. -/
public structure PathParallelTransport (L : Type u) [TopologicalSpace L]
    (E : Type v) (proj : E → L) where
  /-- Parallel transport bijection between fibers along a continuous path in `L`. -/
  pt : ∀ {x y : L}, Path x y → {p : E // proj p = x} ≃ {p : E // proj p = y}
  /-- Parallel transport along a constant path is the identity. -/
  pt_refl : ∀ (x : L) (p : {p : E // proj p = x}), pt (Path.refl x) p = p
  /-- Parallel transport is functorial with respect to path concatenation. -/
  pt_trans : ∀ {x y z : L} (γ₁ : Path x y) (γ₂ : Path y z) (p : {p : E // proj p = x}),
    pt (γ₁.trans γ₂) p = pt γ₂ (pt γ₁ p)

attribute [simp] PathParallelTransport.pt_refl PathParallelTransport.pt_trans

namespace PathParallelTransport

/-- Flat parallel transport on a trivial product bundle `L × F → L`. -/
@[expose] public def trivial (L : Type u) [TopologicalSpace L] (F : Type v) :
    PathParallelTransport L (L × F) Prod.fst where
  pt {x y} _ :=
    { toFun := fun p ↦ ⟨(y, p.1.2), rfl⟩
      invFun := fun p ↦ ⟨(x, p.1.2), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl)
      right_inv := fun ⟨⟨_, _⟩, hy⟩ ↦ Subtype.ext (Prod.ext hy.symm rfl) }
  pt_refl _ := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl)
  pt_trans _ _ _ := rfl

end PathParallelTransport

/-- Compatibility of parallel transport `(ptG, ptE)` with a fiberwise group bundle action. -/
public def CompatibleParallelTransport {L : Type u} [TopologicalSpace L] [DiffeologicalSpace L]
    {G : DiffeologicalGroupBundle.{u, w} L} {E : Type v} [DiffeologicalSpace E] {projE : E → L}
    (act : FiberAction G E projE) (ptG : PathParallelTransport L G.Total G.proj)
    (ptE : PathParallelTransport L E projE) : Prop :=
  ∀ {x y : L} (γ : Path x y) (g : {g : G.Total // G.proj g = x}) (p : {p : E // projE p = x}),
    (ptE.pt γ ⟨act.act g.1 p.1,
      (act.proj_act g.1 p.1 (g.2.trans p.2.symm)).trans p.2⟩).1 =
      act.act (ptG.pt γ g).1 (ptE.pt γ p).1

/-- Unfolding characterization of `CompatibleParallelTransport`. -/
public theorem compatibleParallelTransport_iff {L : Type u} [TopologicalSpace L]
    [DiffeologicalSpace L] {G : DiffeologicalGroupBundle.{u, w} L} {E : Type v}
    [DiffeologicalSpace E] {projE : E → L} (act : FiberAction G E projE)
    (ptG : PathParallelTransport L G.Total G.proj) (ptE : PathParallelTransport L E projE) :
    CompatibleParallelTransport act ptG ptE ↔
      ∀ {x y : L} (γ : Path x y) (g : {g : G.Total // G.proj g = x}) (p : {p : E // projE p = x}),
        (ptE.pt γ ⟨act.act g.1 p.1,
          (act.proj_act g.1 p.1 (g.2.trans p.2.symm)).trans p.2⟩).1 =
          act.act (ptG.pt γ g).1 (ptE.pt γ p).1 := Iff.rfl

/-- **Restricted-holonomy condition**: holonomy of `ptE` around every null-homotopic loop at `x`
agrees on the fiber `projE⁻¹(x)` with the action of some element `h ∈ G.idComp x`. -/
public def HasRestrictedHolonomyInIdComp {L : Type u} [TopologicalSpace L] [DiffeologicalSpace L]
    {G : DiffeologicalGroupBundle.{u, w} L} {E : Type v} [DiffeologicalSpace E] {projE : E → L}
    (act : FiberAction G E projE) (ptE : PathParallelTransport L E projE) : Prop :=
  ∀ (x : L) (γ : Path x x), Nonempty (Path.Homotopic γ (Path.refl x)) →
    ∃ h : G.idComp x, ∀ p : {p : E // projE p = x}, (ptE.pt γ p).1 = act.act h.1.1 p.1

/-- Unfolding characterization of `HasRestrictedHolonomyInIdComp`. -/
public theorem hasRestrictedHolonomyInIdComp_iff {L : Type u} [TopologicalSpace L]
    [DiffeologicalSpace L] {G : DiffeologicalGroupBundle.{u, w} L} {E : Type v}
    [DiffeologicalSpace E] {projE : E → L} (act : FiberAction G E projE)
    (ptE : PathParallelTransport L E projE) :
    HasRestrictedHolonomyInIdComp act ptE ↔
      ∀ (x : L) (γ : Path x x), Nonempty (Path.Homotopic γ (Path.refl x)) →
        ∃ h : G.idComp x, ∀ p : {p : E // projE p = x}, (ptE.pt γ p).1 = act.act h.1.1 p.1 :=
  Iff.rfl

/-- When `act` is faithful, the restricted holonomy element `h ∈ G.idComp x` realizing a
null-homotopic loop is unique. -/
public theorem HasRestrictedHolonomyInIdComp.existsUnique_of_isFaithful
    {L : Type u} [TopologicalSpace L] [DiffeologicalSpace L]
    {G : DiffeologicalGroupBundle.{u, w} L} {E : Type v} [DiffeologicalSpace E] {projE : E → L}
    {act : FiberAction G E projE} {ptE : PathParallelTransport L E projE}
    (hhol : HasRestrictedHolonomyInIdComp act ptE) (hfaith : act.IsFaithful)
    (x : L) (γ : Path x x) (hγ : Nonempty (Path.Homotopic γ (Path.refl x))) :
    ∃! h : G.idComp x, ∀ p : {p : E // projE p = x}, (ptE.pt γ p).1 = act.act h.1.1 p.1 := by
  obtain ⟨h, hh⟩ := hhol x γ hγ
  refine ⟨h, hh, fun h' hh' ↦ Subtype.ext ?_⟩
  have hmul : h'.1 * h.1⁻¹ = 1 := hfaith x (h'.1 * h.1⁻¹) fun p ↦ by
    have hinv : G.proj (G.inv h.1.1) = projE p.1 := (G.proj_inv _).trans (h.1.2.trans p.2.symm)
    have hact_inv : act.act (G.inv h.1.1) p.1 = (ptE.pt γ |>.symm p).1 := by
      have hp' := hh (ptE.pt γ |>.symm p)
      rw [Equiv.apply_symm_apply] at hp'
      calc
        act.act (G.inv h.1.1) p.1
            = act.act (G.inv h.1.1) (act.act h.1.1 (ptE.pt γ |>.symm p).1) :=
                congrArg (act.act (G.inv h.1.1)) hp'
        _ = act.act (G.mul (G.inv h.1.1) h.1.1) (ptE.pt γ |>.symm p).1 :=
                (act.mul_act ((G.proj_inv _).trans rfl)
                  (h.1.2.trans (ptE.pt γ |>.symm p).2.symm)).symm
        _ = act.act (G.one (projE (ptE.pt γ |>.symm p).1)) (ptE.pt γ |>.symm p).1 := by
                rw [G.inv_mul_cancel, h.1.2, (ptE.pt γ |>.symm p).2]
        _ = (ptE.pt γ |>.symm p).1 := act.one_act _
    rw [G.mul_fiber_val, G.inv_fiber_val,
      act.mul_act (h'.1.2.trans ((G.proj_inv _).trans h.1.2).symm) hinv, hact_inv]
    have h2 := hh' (ptE.pt γ |>.symm p)
    rw [Equiv.apply_symm_apply] at h2
    exact h2.symm
  exact eq_of_mul_inv_eq_one hmul

/-- A **compatible restricted-holonomy pair** `(ptG, ptE)` consists of compatible parallel
transports such that `ptE` has restricted holonomy in `G.idComp`. -/
public def CompatibleRestrictedHolonomyPair {L : Type u} [TopologicalSpace L]
    [DiffeologicalSpace L] {G : DiffeologicalGroupBundle.{u, w} L} {E : Type v}
    [DiffeologicalSpace E] {projE : E → L} (act : FiberAction G E projE)
    (ptG : PathParallelTransport L G.Total G.proj) (ptE : PathParallelTransport L E projE) : Prop :=
  CompatibleParallelTransport act ptG ptE ∧ HasRestrictedHolonomyInIdComp act ptE

/-- Unfolding characterization of `CompatibleRestrictedHolonomyPair`. -/
public theorem compatibleRestrictedHolonomyPair_iff {L : Type u} [TopologicalSpace L]
    [DiffeologicalSpace L] {G : DiffeologicalGroupBundle.{u, w} L} {E : Type v}
    [DiffeologicalSpace E] {projE : E → L} (act : FiberAction G E projE)
    (ptG : PathParallelTransport L G.Total G.proj) (ptE : PathParallelTransport L E projE) :
    CompatibleRestrictedHolonomyPair act ptG ptE ↔
      CompatibleParallelTransport act ptG ptE ∧ HasRestrictedHolonomyInIdComp act ptE := Iff.rfl

/-- Flat parallel transport on the trivial product bundle `L × Γ` forms a compatible
restricted-holonomy pair with fiberwise left multiplication. -/
public theorem trivial_compatibleRestrictedHolonomyPair
    (L : Type u) [TopologicalSpace L] [DiffeologicalSpace L]
    (Γ : Type v) [Group Γ] [DiffeologicalSpace Γ] [Diffeology.IsDiffeologicalGroup Γ] :
    CompatibleRestrictedHolonomyPair (FiberAction.trivialLeft L Γ)
      (PathParallelTransport.trivial L Γ) (PathParallelTransport.trivial L Γ) := by
  refine ⟨fun _ _ _ ↦ rfl, fun x _ _ ↦ ⟨1, fun p ↦ ?_⟩⟩
  change (x, p.1.2) = (p.1.1, (1 : Γ) * p.1.2)
  rw [one_mul, p.2]

/-! ### 4. Vertical Lie actions and field redefinitions -/

section FieldRedefinition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type uL} [TopologicalSpace L] [ChartedSpace H L] {d : ℕ}

/-- The Lie bracket of vertical formal vector fields is `C^∞(L)`-bilinear with respect to the
tubular pullback `T.pullback`. -/
public theorem lie_pullback_smul_of_isVertical {N : FormalNeighborhood.{uA} I L d}
    {T : FormalTubularNeighborhood N} {X Y : FormalVectorFieldOn N ⊤}
    (hX : X.IsVertical T) (hY : Y.IsVertical T) (f g : C^∞⟮I, L; ℝ⟯) :
    ⁅T.pullback ⊤ (smoothTopEquiv I L f) • X, T.pullback ⊤ (smoothTopEquiv I L g) • Y⁆ =
      T.pullback ⊤ (smoothTopEquiv I L (f * g)) • ⁅X, Y⁆ := by
  rw [FormalVectorFieldOn.lie_smul_left, FormalVectorFieldOn.lie_smul_right,
    FormalVectorFieldOn.smul_section_deriv,
    FormalVectorFieldOn.isVertical_iff.mp hX le_rfl (smoothTopEquiv I L g),
    smul_apply,
    FormalVectorFieldOn.isVertical_iff.mp hY le_rfl (smoothTopEquiv I L f),
    smul_zero, zero_smul, zero_smul, add_zero, sub_zero, smul_smul, map_mul, map_mul]

/-- A `C^∞(L)`-linear vertical Lie algebra action of a gauge Lie algebra `Γg` on `(N, T)`, mapping
sections into global formal vector fields tangent to `L` and vertical with respect to `T`. -/
public structure VerticalLieAction (N : FormalNeighborhood.{uA} I L d)
    (T : FormalTubularNeighborhood N) (Γg : Type*)
    [LieRing Γg] [LieAlgebra ℝ Γg] [Module C^∞⟮I, L; ℝ⟯ Γg] [IsScalarTower ℝ C^∞⟮I, L; ℝ⟯ Γg] where
  /-- Action mapping a gauge-algebra section to a global vertical formal vector field. -/
  act : Γg → FormalVectorFieldOn N ⊤
  /-- Additivity of the vertical Lie action. -/
  act_add : ∀ ν₁ ν₂ : Γg, act (ν₁ + ν₂) = act ν₁ + act ν₂
  /-- `C^∞(L)`-linearity of the vertical Lie action via the tubular pullback. -/
  act_smul : ∀ (f : C^∞⟮I, L; ℝ⟯) (ν : Γg),
    act (f • ν) = T.pullback ⊤ (smoothTopEquiv I L f) • act ν
  /-- Compatibility with the Lie bracket of formal vector fields. -/
  act_lie : ∀ ν₁ ν₂ : Γg, act ⁅ν₁, ν₂⁆ = ⁅act ν₁, act ν₂⁆
  /-- Every image vector field is tangent to the leaf `L`. -/
  isTangent : ∀ ν : Γg, (act ν).IsTangent
  /-- Every image vector field is vertical with respect to `T`. -/
  isVertical : ∀ ν : Γg, (act ν).IsVertical T

namespace VerticalLieAction
variable {N : FormalNeighborhood.{uA} I L d} {T : FormalTubularNeighborhood N}
  {Γg : Type*} [LieRing Γg] [LieAlgebra ℝ Γg] [Module C^∞⟮I, L; ℝ⟯ Γg]
  [IsScalarTower ℝ C^∞⟮I, L; ℝ⟯ Γg] (vAct : VerticalLieAction N T Γg)

/-- A vertical Lie action maps `0` to `0`. -/
@[simp] public theorem act_zero : vAct.act 0 = 0 := by
  have h := vAct.act_add 0 0
  simpa using h.symm

/-- `ℝ`-linearity of a vertical Lie action, induced from `C^∞(L)`-linearity. -/
public theorem act_smul_real (r : ℝ) (ν : Γg) : vAct.act (r • ν) = r • vAct.act ν := by
  have h1 : r • ν = (algebraMap ℝ C^∞⟮I, L; ℝ⟯ r) • ν := (algebraMap_smul C^∞⟮I, L; ℝ⟯ r ν).symm
  rw [h1, vAct.act_smul, AlgEquiv.commutes, AlgHom.commutes, algebraMap_smul]

/-- The underlying `ℝ`-Lie algebra homomorphism `Γg →ₗ⁅ℝ⁆ FormalVectorFieldOn N ⊤`. -/
@[expose] public def toLieHom : Γg →ₗ⁅ℝ⁆ FormalVectorFieldOn N ⊤ where
  toFun := vAct.act
  map_add' := vAct.act_add
  map_smul' := vAct.act_smul_real
  map_lie' {ν₁ ν₂} := vAct.act_lie ν₁ ν₂

/-- Evaluation formula for `VerticalLieAction.toLieHom`. -/
@[simp] public theorem toLieHom_apply (ν : Γg) : vAct.toLieHom ν = vAct.act ν := rfl

end VerticalLieAction

private lemma baseDeriv_add {N : FormalNeighborhood.{uA} I L d} {U V : Opens L} (hV : V ≤ U)
    {X Y : FormalVectorFieldOn N U} (hX : X.IsTangent) (hY : Y.IsTangent) :
    (X + Y).baseDeriv (hX.add hY) hV = X.baseDeriv hX hV + Y.baseDeriv hY hV := by
  ext g; rcases N.aug_surjective V g with ⟨f, rfl⟩; simp

variable [IsManifold I ∞ L]

/-- **Field redefinition** `ℍ'(X) = ℍ(X) + vAct.act (lam X)` of a formal Ehresmann connection. -/
@[expose] public def FormalEhresmannConnection.fieldRedefinition
    {N : FormalNeighborhood.{uA} I L d} {T : FormalTubularNeighborhood N}
    {Γg : Type*} [LieRing Γg] [LieAlgebra ℝ Γg] [Module C^∞⟮I, L; ℝ⟯ Γg]
    [IsScalarTower ℝ C^∞⟮I, L; ℝ⟯ Γg]
    (conn : FormalEhresmannConnection N T) (vAct : VerticalLieAction N T Γg)
    (lam : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯ →ₗ[C^∞⟮I, L; ℝ⟯] Γg) :
    FormalEhresmannConnection N T where
  lift X := conn.lift X + vAct.act (lam X)
  lift_add X Y := by rw [conn.lift_add, map_add, vAct.act_add, add_add_add_comm]
  lift_smul f X := by rw [conn.lift_smul, map_smul, vAct.act_smul, smul_add]
  isTangent X := (conn.isTangent X).add (vAct.isTangent (lam X))
  isPiCompatible X := by
    rw [FormalVectorFieldOn.isPiCompatible_iff_baseDeriv
      ((conn.isTangent X).add (vAct.isTangent (lam X)))]
    intro V hV f
    have hvert := (FormalVectorFieldOn.isVertical_iff_isPiCompatible_and_baseDeriv_eq_zero
      (vAct.isTangent (lam X))).mp (vAct.isVertical (lam X))
    have hpiX := (FormalVectorFieldOn.isPiCompatible_iff_baseDeriv (conn.isTangent X)).mp
      (conn.isPiCompatible X) hV f
    have hpiV := (FormalVectorFieldOn.isPiCompatible_iff_baseDeriv
      (vAct.isTangent (lam X))).mp hvert.1 hV f
    rw [FormalVectorFieldOn.add_deriv, add_apply, hpiX, hpiV,
      baseDeriv_add hV (conn.isTangent X) (vAct.isTangent (lam X)), hvert.2 hV,
      zero_apply, map_zero, add_zero, add_zero]
  baseDeriv_lift X {V} hV := by
    have hvert := (FormalVectorFieldOn.isVertical_iff_isPiCompatible_and_baseDeriv_eq_zero
      (vAct.isTangent (lam X))).mp (vAct.isVertical (lam X))
    rw [baseDeriv_add hV (conn.isTangent X) (vAct.isTangent (lam X)), hvert.2 hV, add_zero,
      conn.baseDeriv_lift X hV]

/-- Horizontal lift formula for `FormalEhresmannConnection.fieldRedefinition`. -/
@[simp] public theorem FormalEhresmannConnection.fieldRedefinition_lift
    {N : FormalNeighborhood.{uA} I L d} {T : FormalTubularNeighborhood N}
    {Γg : Type*} [LieRing Γg] [LieAlgebra ℝ Γg] [Module C^∞⟮I, L; ℝ⟯ Γg]
    [IsScalarTower ℝ C^∞⟮I, L; ℝ⟯ Γg]
    (conn : FormalEhresmannConnection N T) (vAct : VerticalLieAction N T Γg)
    (lam : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯ →ₗ[C^∞⟮I, L; ℝ⟯] Γg)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯) :
    (FormalEhresmannConnection.fieldRedefinition conn vAct lam).lift X =
      conn.lift X + vAct.act (lam X) := rfl

/-- Field redefinition by the zero 1-form leaves a formal Ehresmann connection unchanged. -/
@[simp] public theorem FormalEhresmannConnection.fieldRedefinition_zero
    {N : FormalNeighborhood.{uA} I L d} {T : FormalTubularNeighborhood N}
    {Γg : Type*} [LieRing Γg] [LieAlgebra ℝ Γg] [Module C^∞⟮I, L; ℝ⟯ Γg]
    [IsScalarTower ℝ C^∞⟮I, L; ℝ⟯ Γg]
    (conn : FormalEhresmannConnection N T) (vAct : VerticalLieAction N T Γg) :
    FormalEhresmannConnection.fieldRedefinition conn vAct 0 = conn := by
  cases conn
  simp only [FormalEhresmannConnection.fieldRedefinition, FormalEhresmannConnection.mk.injEq]
  funext X
  simp [vAct.act_zero]

/-- Successive field redefinitions add their gauge-valued 1-forms. -/
public theorem FormalEhresmannConnection.fieldRedefinition_add
    {N : FormalNeighborhood.{uA} I L d} {T : FormalTubularNeighborhood N}
    {Γg : Type*} [LieRing Γg] [LieAlgebra ℝ Γg] [Module C^∞⟮I, L; ℝ⟯ Γg]
    [IsScalarTower ℝ C^∞⟮I, L; ℝ⟯ Γg]
    (conn : FormalEhresmannConnection N T) (vAct : VerticalLieAction N T Γg)
    (lam₁ lam₂ : Cₛ^∞⟮I; E, (TangentSpace I : L → Type _)⟯ →ₗ[C^∞⟮I, L; ℝ⟯] Γg) :
    FormalEhresmannConnection.fieldRedefinition
        (FormalEhresmannConnection.fieldRedefinition conn vAct lam₁) vAct lam₂ =
      FormalEhresmannConnection.fieldRedefinition conn vAct (lam₁ + lam₂) := by
  cases conn
  simp only [FormalEhresmannConnection.fieldRedefinition, FormalEhresmannConnection.mk.injEq]
  funext X
  simp [vAct.act_add, add_assoc]

end FieldRedefinition
end FormalFoliation

/-! ### 5. Inner group bundle and fiber action of a diffeological principal bundle -/

namespace Diffeology.PrincipalBundle
open PaperLib.FormalFoliation

section InnerGroupBundle
variable {H L T : Type*} [Group H] [DiffeologicalSpace H] [IsDiffeologicalGroup H]
  [DiffeologicalSpace L] [DiffeologicalSpace T] [MulAction Hᵐᵒᵖ T]

/-- The **inner diffeological group bundle** `c_H(P) = (P × H)/H → L` of `P`. -/
@[expose] public def innerGroupBundle (P : _root_.Diffeology.PrincipalBundle H L T) :
    DiffeologicalGroupBundle L where
  Total := _root_.Diffeology.PrincipalBundle.InnerGroupTotal P
  instDiff := inferInstance
  proj := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.proj
  one := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.one
  mul := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.mul
  inv := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.inv
  proj_one := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.proj_one
  proj_mul _ := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.proj_mul _ _
  proj_inv := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.proj_inv
  one_mul := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.one_mul
  mul_one := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.mul_one
  inv_mul_cancel := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.inv_mul_cancel
  mul_inv_cancel := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.mul_inv_cancel
  mul_assoc hxy hyz := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.mul_assoc hxy hyz
  dSmooth_proj := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.dSmooth_proj
  dSmooth_one := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.dSmooth_one
  dSmooth_inv := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.dSmooth_inv
  dSmooth_mul := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.dSmooth_mul

/-- Projection formula for `innerGroupBundle`. -/
@[simp] public theorem innerGroupBundle_proj (P : _root_.Diffeology.PrincipalBundle H L T) :
    (innerGroupBundle P).proj =
      @_root_.Diffeology.PrincipalBundle.InnerGroupTotal.proj H L T _ _ _ _ _ _ P := rfl

/-- Identity section formula for `innerGroupBundle`. -/
@[simp] public theorem innerGroupBundle_one (P : _root_.Diffeology.PrincipalBundle H L T) :
    (innerGroupBundle P).one =
      @_root_.Diffeology.PrincipalBundle.InnerGroupTotal.one H L T _ _ _ _ _ _ P := rfl

/-- Multiplication formula for `innerGroupBundle`. -/
@[simp] public theorem innerGroupBundle_mul (P : _root_.Diffeology.PrincipalBundle H L T) :
    (innerGroupBundle P).mul =
      @_root_.Diffeology.PrincipalBundle.InnerGroupTotal.mul H L T _ _ _ _ _ _ P := rfl

/-- Inversion formula for `innerGroupBundle`. -/
@[simp] public theorem innerGroupBundle_inv (P : _root_.Diffeology.PrincipalBundle H L T) :
    (innerGroupBundle P).inv =
      @_root_.Diffeology.PrincipalBundle.InnerGroupTotal.inv H L T _ _ _ _ _ _ P := rfl

/-- Canonical smooth fiberwise action of `innerGroupBundle P` on `AssociatedTotal P F`. -/
@[expose] public def innerGroupFiberAction (P : _root_.Diffeology.PrincipalBundle H L T) (F : Type*)
    [DiffeologicalSpace F] [MulAction H F] [DSmoothSMul H F] :
    FiberAction (innerGroupBundle P)
      (_root_.Diffeology.PrincipalBundle.AssociatedTotal P F)
      _root_.Diffeology.PrincipalBundle.AssociatedTotal.proj where
  act := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.act
  proj_act g p _ := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.proj_act g p
  one_act := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.one_act
  mul_act hgh hgp := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.mul_act hgh hgp
  dSmooth_act := _root_.Diffeology.PrincipalBundle.InnerGroupTotal.dSmooth_act

/-- Action unfolding formula for `innerGroupFiberAction`. -/
@[simp] public theorem innerGroupFiberAction_act
    (P : _root_.Diffeology.PrincipalBundle H L T) (F : Type*)
    [DiffeologicalSpace F] [MulAction H F] [DSmoothSMul H F] :
    (innerGroupFiberAction P F).act =
      _root_.Diffeology.PrincipalBundle.InnerGroupTotal.act := rfl

end InnerGroupBundle
end Diffeology.PrincipalBundle

/-! ### 6. Non-vacuity examples -/

section Examples
open PaperLib.FormalFoliation

private example :
    ∃ (Γg : Type) (_ : LieRing Γg) (_ : LieAlgebra ℝ Γg)
      (_ : Module C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ Γg) (_ : IsScalarTower ℝ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ Γg)
      (vAct : VerticalLieAction (trivialFormalNeighborhood 𝓘(ℝ, ℝ) ℝ 1)
        (trivialTubular 𝓘(ℝ, ℝ) ℝ 1) Γg)
      (conn : FormalEhresmannConnection (trivialFormalNeighborhood 𝓘(ℝ, ℝ) ℝ 1)
        (trivialTubular 𝓘(ℝ, ℝ) ℝ 1))
      (lam : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯ →ₗ[C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯] Γg),
      (∃ ν₁ ν₂ : Γg, vAct.act ⁅ν₁, ν₂⁆ ≠ 0) ∧
      lam ≠ 0 ∧
      FormalEhresmannConnection.fieldRedefinition conn vAct lam ≠ conn := by
  let N := trivialFormalNeighborhood 𝓘(ℝ, ℝ) ℝ 1
  let T := trivialTubular 𝓘(ℝ, ℝ) ℝ 1
  let R := C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯
  let Γg := R × R
  let _ : LieRing Γg :=
    { bracket := fun u v ↦ (0, u.1 * v.2 - v.1 * u.2)
      add_lie := fun _ _ _ ↦ Prod.ext (by change (0 : R) = 0 + 0; simp)
        (by change (_ + _) * _ - _ * (_ + _) = _ + _; ring)
      lie_add := fun _ _ _ ↦ Prod.ext (by change (0 : R) = 0 + 0; simp)
        (by change _ * (_ + _) - (_ + _) * _ = _ + _; ring)
      lie_self := fun _ ↦ Prod.ext rfl (by dsimp; ring)
      leibniz_lie := fun _ _ _ ↦ Prod.ext (by change (0 : R) = 0 + 0; simp)
        (by change _ * (_ - _) - 0 * _ = (0 * _ - _ * (_ - _)) + (_ * (_ - _) - 0 * _); ring) }
  let _ : LieAlgebra ℝ Γg :=
    { lie_smul := fun r u v ↦ Prod.ext (by change (0 : R) = r • (0 : R); simp) (by
        change u.1 * (r • v.2) - (r • v.1) * u.2 = r • (u.1 * v.2 - v.1 * u.2)
        rw [smul_sub, mul_smul_comm, smul_mul_assoc]) }
  let Z₁ := MvPowerSeries.eulerDerivation (Fin 1) ℝ
  let Z₂ : MvPowerSeries.FormalVectorField (Fin 1) ℝ :=
    (MvPowerSeries.X (R := ℝ) (0 : Fin 1)) • Z₁
  have hZ₁_van : Z₁ ∈ MvPowerSeries.FormalVectorField.vanishingSubmodule (Fin 1) ℝ 1 := by
    rw [MvPowerSeries.FormalVectorField.mem_vanishingSubmodule_one_iff]
    intro i; fin_cases i; simp [Z₁, MvPowerSeries.eulerDerivation_X]
  have hZ₂_van : Z₂ ∈ MvPowerSeries.FormalVectorField.vanishingSubmodule (Fin 1) ℝ 1 := by
    rw [MvPowerSeries.FormalVectorField.mem_vanishingSubmodule_one_iff]
    intro i; fin_cases i
    simp [Z₂, Z₁, MvPowerSeries.eulerDerivation_X, smul_eq_mul]
  have hZ₁₂ : ⁅Z₁, Z₂⁆ = Z₂ := by
    apply MvPowerSeries.derivation_ext; intro i; fin_cases i
    change Z₁ (MvPowerSeries.X (0 : Fin 1) * Z₁ (MvPowerSeries.X 0)) -
        MvPowerSeries.X 0 * Z₁ (Z₁ (MvPowerSeries.X 0)) =
      MvPowerSeries.X 0 * Z₁ (MvPowerSeries.X 0)
    rw [Derivation.leibniz]
    simp only [Z₁, MvPowerSeries.eulerDerivation_X, smul_eq_mul]
    ring
  let V₁ := trivialVerticalLift (I := 𝓘(ℝ, ℝ)) (L := ℝ) ⊤ Z₁
  let V₂ := trivialVerticalLift (I := 𝓘(ℝ, ℝ)) (L := ℝ) ⊤ Z₂
  have hV₁_tan : V₁.IsTangent := trivialVerticalLift_isTangent_of_vanishing ⊤ hZ₁_van
  have hV₂_tan : V₂.IsTangent := trivialVerticalLift_isTangent_of_vanishing ⊤ hZ₂_van
  have hV₁_vert : V₁.IsVertical T := trivialVerticalLift_isVertical ⊤ Z₁
  have hV₂_vert : V₂.IsVertical T := trivialVerticalLift_isVertical ⊤ Z₂
  have hV₁₂ : ⁅V₁, V₂⁆ = V₂ := by
    dsimp only [V₁, V₂]; rw [lie_trivialVerticalLift, hZ₁₂]
  let pb (f : R) : N.Section ⊤ := T.pullback ⊤ (smoothTopEquiv 𝓘(ℝ, ℝ) ℝ f)
  let vAct : VerticalLieAction N T Γg :=
    { act := fun u ↦ pb u.1 • V₁ + pb u.2 • V₂
      act_add := fun u v ↦ by
        change pb (u.1 + v.1) • V₁ + pb (u.2 + v.2) • V₂ = _
        simp only [pb, map_add, add_smul]; abel
      act_smul := fun f u ↦ by
        change pb (f * u.1) • V₁ + pb (f * u.2) • V₂ = pb f • (pb u.1 • V₁ + pb u.2 • V₂)
        simp only [pb, map_mul, smul_add, mul_smul]
      act_lie := fun u v ↦ by
        change pb 0 • V₁ + pb (u.1 * v.2 - v.1 * u.2) • V₂ =
          ⁅pb u.1 • V₁ + pb u.2 • V₂, pb v.1 • V₁ + pb v.2 • V₂⁆
        rw [add_lie, lie_add, lie_add,
          lie_pullback_smul_of_isVertical hV₁_vert hV₁_vert,
          lie_pullback_smul_of_isVertical hV₁_vert hV₂_vert,
          lie_pullback_smul_of_isVertical hV₂_vert hV₁_vert,
          lie_pullback_smul_of_isVertical hV₂_vert hV₂_vert,
          lie_self, lie_self, smul_zero, smul_zero, zero_add, add_zero,
          ← lie_skew V₂ V₁, hV₁₂, smul_neg]
        simp only [pb, map_zero, zero_smul, zero_add, map_sub, sub_smul]
        rw [← sub_eq_add_neg, mul_comm v.1 u.2]
      isTangent := fun u ↦ (hV₁_tan.smul _).add (hV₂_tan.smul _)
      isVertical := fun u ↦ (hV₁_vert.smul _).add (hV₂_vert.smul _) }
  let conn : FormalEhresmannConnection N T :=
    (trivialProductFoliationConnection 𝓘(ℝ, ℝ) ℝ
      (MvPowerSeries.FormalSingularFoliation.bot (Fin 1) ℝ)).toFormalEhresmannConnection
  let idMap : R := ⟨id, contMDiff_id⟩
  let lam : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯ →ₗ[R] Γg :=
    { toFun := fun X ↦ (TauCeti.vectorFieldDerivation X idMap, 0)
      map_add' := fun X Y ↦ Prod.ext
        (DFunLike.congr_fun (map_add TauCeti.vectorFieldDerivation X Y) idMap)
        (by change (0 : R) = 0 + 0; simp)
      map_smul' := fun f X ↦ Prod.ext (by
        ext x
        change (TauCeti.vectorFieldDerivation (f • X) idMap) x =
          f x • (TauCeti.vectorFieldDerivation X idMap) x
        rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
          ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply,
          map_smul]) (by change (0 : R) = f * 0; simp) }
  let X₀ : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯ :=
    ⟨fun _ ↦ (1 : ℝ),
      contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, ℝ) (1 : ℝ) ∞⟩
  have hlam_X₀ : lam X₀ = (1, 0) := Prod.ext (by
    ext x
    change (TauCeti.vectorFieldDerivation X₀ idMap) x = (1 : ℝ)
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply, TauCeti.mvfderiv_eq_fderiv_apply]
    change fderiv ℝ (fun y : ℝ ↦ y) x (1 : ℝ) = (1 : ℝ)
    rw [fderiv_fun_id]; rfl) rfl
  have hV₁_ne : vAct.act ((1 : R), (0 : R)) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun W : FormalVectorFieldOn N ⊤ ↦
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)
        (trivialSectionEquiv 𝓘(ℝ, ℝ) ℝ 1 ⊤
          (W.deriv le_rfl ((trivialSectionEquiv 𝓘(ℝ, ℝ) ℝ 1 ⊤).symm (MvPowerSeries.X 0))))
        ⟨(0 : ℝ), trivial⟩) h0
    have hact1 : vAct.act ((1 : R), (0 : R)) = V₁ := by
      change pb 1 • V₁ + pb 0 • V₂ = V₁
      simp [pb]
    rw [hact1] at h1
    dsimp only [V₁] at h1
    rw [trivialVerticalLift_deriv_apply, AlgEquiv.apply_symm_apply] at h1
    simp only [Fin.sum_univ_one, MvPowerSeries.pderiv_X_self, one_mul, Z₁,
      MvPowerSeries.eulerDerivation_X, coeff_mvPowerSeriesConst, MvPowerSeries.coeff_X,
      FormalVectorFieldOn.zero_deriv, zero_apply, map_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hV₂_ne : vAct.act ⁅((1 : R), (0 : R)), ((0 : R), (1 : R))⁆ ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun W : FormalVectorFieldOn N ⊤ ↦
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)
        (trivialSectionEquiv 𝓘(ℝ, ℝ) ℝ 1 ⊤
          (W.deriv le_rfl ((trivialSectionEquiv 𝓘(ℝ, ℝ) ℝ 1 ⊤).symm (MvPowerSeries.X 0))))
        ⟨(0 : ℝ), trivial⟩) h0
    have hact2 : vAct.act ⁅((1 : R), (0 : R)), ((0 : R), (1 : R))⁆ = V₂ := by
      change pb 0 • V₁ + pb (1 * 1 - 0 * 0) • V₂ = V₂
      simp [pb]
    rw [hact2] at h1
    dsimp only [V₂] at h1
    rw [trivialVerticalLift_deriv_apply, AlgEquiv.apply_symm_apply] at h1
    have hpow : MvPowerSeries.X (0 : Fin 1) * MvPowerSeries.X (0 : Fin 1) =
        MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) 2) (1 : ℝ) := by
      rw [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, ← Finsupp.single_add, mul_one]
    simp only [Fin.sum_univ_one, MvPowerSeries.pderiv_X_self, one_mul, Z₂, Z₁,
      MvPowerSeries.eulerDerivation_X, smul_apply, smul_eq_mul,
      FormalVectorFieldOn.zero_deriv, zero_apply, map_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply] at h1
    rw [hpow, coeff_mvPowerSeriesConst, MvPowerSeries.coeff_monomial_same] at h1
    simp only [map_one, ContMDiffMap.coe_one, Pi.one_apply] at h1
    exact one_ne_zero h1
  exact ⟨Γg, inferInstance, inferInstance, inferInstance, inferInstance, vAct, conn, lam,
    ⟨(1, 0), (0, 1), hV₂_ne⟩,
    fun h ↦ by
      have h1 := congrArg Prod.fst (DFunLike.congr_fun h X₀)
      rw [hlam_X₀, LinearMap.zero_apply] at h1
      exact one_ne_zero (DFunLike.congr_fun h1 (0 : ℝ)),
    fun h ↦ by
      have h1 := congr_arg (fun c : FormalEhresmannConnection N T ↦ c.lift X₀) h
      rw [FormalEhresmannConnection.fieldRedefinition_lift, hlam_X₀, add_eq_left] at h1
      exact hV₁_ne h1⟩

end Examples

end PaperLib
