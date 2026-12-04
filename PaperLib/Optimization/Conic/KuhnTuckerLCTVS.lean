/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Kuhn–Tucker Linear Programming Duality in Locally Convex Spaces

Infinite-dimensional linear programming duality for arbitrary linear inequality systems in a real
topological vector space `X` (in particular, any real locally convex Hausdorff topological vector
space):

1. **Primal and dual feasible sets, closed conic hull, and slices**: `Optimization.feasibleSet`,
   `Optimization.dualFeasibleSet`, `Optimization.closedConvexConeHull`, and `Optimization.sliceAt`,
   with complete closure, convexity, cone-hull minimality, and intersection APIs.
2. **Pre-Kuhn–Tucker separation theorem**: if `feasibleSet F` is nonempty and `h` is bounded above
   on `feasibleSet F`, then `(h, sSup (h '' feasibleSet F)) ∈ closedConvexConeHull F`
   (`Optimization.mem_closedConvexConeHull_of_bddAbove`).
3. **Kuhn–Tucker duality theorem**: minimum attainment
   `Optimization.isLeast_sliceAt_closedConvexConeHull`, boundedness–nonemptiness equivalence,
   unified `EReal` minimax duality `Optimization.iSup_coe_feasibleSet_eq_iInf_sliceAt`, and direct
   `StrongDual ℝ X` corollaries for normed and Hilbert spaces.
4. **Sharpness and non-vacuity witnesses**: strict inclusion
   `closedConvexConeHull F ⊂ dualFeasibleSet (feasibleSet F)` on `ℝ`, failure of duality when
   `feasibleSet F = ∅` on `ℝ²`, and an explicit positive attainment witness on `ℝ²`.

## Main declarations

- `Optimization.feasibleSet`, `Optimization.dualFeasibleSet`, `Optimization.closedConvexConeHull`,
  `Optimization.sliceAt`.
- `Optimization.feasibleSet_closedConvexConeHull`,
  `Optimization.closedConvexConeHull_subset_dualFeasibleSet`,
  `Optimization.isLeast_sliceAt_dualFeasibleSet`.
- `Optimization.mem_closedConvexConeHull_of_bddAbove`,
  `Optimization.isLeast_sliceAt_closedConvexConeHull`,
  `Optimization.bddAbove_image_feasibleSet_iff_nonempty_sliceAt_closedConvexConeHull`,
  `Optimization.iSup_coe_feasibleSet_eq_iInf_sliceAt`,
  `Optimization.iSup_coe_feasibleSet_lt_top_iff_nonempty_sliceAt`.
- `Optimization.strongDual_mem_closedConvexConeHull_of_bddAbove`,
  `Optimization.isLeast_sliceAt_strongDual`,
  `Optimization.iSup_coe_strongDual_feasibleSet_eq_iInf_sliceAt`.
- `Optimization.closedConvexConeHull_singleton_id_zero_ssubset_dualFeasibleSet`,
  `Optimization.iSup_coe_inconsistent_pair_ne_iInf_sliceAt`,
  `Optimization.isLeast_sliceAt_closedConvexConeHull_posWitness`.
-/

open Set
open scoped Topology

namespace Optimization

/-! ### Feasible sets, dual cones, closed convex conic hulls, and slices -/

section Definitions

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

private lemma continuous_weakDual_eval (x : X) :
    Continuous fun f : WeakDual ℝ X ↦ f x :=
  WeakBilin.eval_continuous (topDualPairing ℝ X) x

public section

/-- The primal feasible set `{x : X | ∀ p ∈ F, p.1 x ≤ p.2}` determined by a set of continuous
linear inequalities `F ⊆ WeakDual ℝ X × ℝ`. -/
@[expose] def feasibleSet (F : Set (WeakDual ℝ X × ℝ)) : Set X :=
  {x : X | ∀ p ∈ F, p.1 x ≤ p.2}

/-- Definitional equality for `Optimization.feasibleSet`. -/
lemma feasibleSet_def (F : Set (WeakDual ℝ X × ℝ)) :
    feasibleSet F = {x : X | ∀ p ∈ F, p.1 x ≤ p.2} := rfl

/-- Membership characterization for `Optimization.feasibleSet`. -/
lemma mem_feasibleSet_iff {F : Set (WeakDual ℝ X × ℝ)} {x : X} :
    x ∈ feasibleSet F ↔ ∀ p ∈ F, p.1 x ≤ p.2 := .rfl

@[simp] lemma feasibleSet_empty : feasibleSet (∅ : Set (WeakDual ℝ X × ℝ)) = Set.univ := by
  ext x; simp [mem_feasibleSet_iff]

lemma feasibleSet_singleton (p : WeakDual ℝ X × ℝ) :
    feasibleSet ({p} : Set (WeakDual ℝ X × ℝ)) = {x : X | p.1 x ≤ p.2} := by
  ext x; simp [mem_feasibleSet_iff]

lemma feasibleSet_union (F₁ F₂ : Set (WeakDual ℝ X × ℝ)) :
    feasibleSet (F₁ ∪ F₂) = feasibleSet F₁ ∩ feasibleSet F₂ := by
  ext x; simp [mem_feasibleSet_iff, or_imp, forall_and]

lemma feasibleSet_mono {F₁ F₂ : Set (WeakDual ℝ X × ℝ)} (h : F₁ ⊆ F₂) :
    feasibleSet F₂ ⊆ feasibleSet F₁ := fun _ hx p hp ↦ hx p (h hp)

/-- The primal feasible set `feasibleSet F` is closed in `X`. -/
theorem isClosed_feasibleSet (F : Set (WeakDual ℝ X × ℝ)) : IsClosed (feasibleSet F) := by
  have heq : feasibleSet F = ⋂ p ∈ F, {x : X | p.1 x ≤ p.2} := by
    ext x; simp [mem_feasibleSet_iff]
  rw [heq]
  exact isClosed_biInter fun p _ ↦ isClosed_le p.1.continuous continuous_const

/-- The primal feasible set `feasibleSet F` is convex. -/
theorem convex_feasibleSet (F : Set (WeakDual ℝ X × ℝ)) : Convex ℝ (feasibleSet F) := by
  intro x hx y hy a b ha hb hab p hp
  have hlin : p.1 (a • x + b • y) = a * p.1 x + b * p.1 y := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  calc a * p.1 x + b * p.1 y ≤ a * p.2 + b * p.2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
          (mul_le_mul_of_nonneg_left (hy p hp) hb)
    _ = p.2 := by rw [← add_mul, hab, one_mul]

/-- The dual feasible set `{p : WeakDual ℝ X × ℝ | ∀ x ∈ K, p.1 x ≤ p.2}` of all valid
continuous affine upper bounds on `K ⊆ X`. -/
@[expose] def dualFeasibleSet (K : Set X) : Set (WeakDual ℝ X × ℝ) :=
  {p : WeakDual ℝ X × ℝ | ∀ x ∈ K, p.1 x ≤ p.2}

/-- Definitional equality for `Optimization.dualFeasibleSet`. -/
lemma dualFeasibleSet_def (K : Set X) :
    dualFeasibleSet K = {p : WeakDual ℝ X × ℝ | ∀ x ∈ K, p.1 x ≤ p.2} := rfl

/-- Membership characterization for `Optimization.dualFeasibleSet`. -/
lemma mem_dualFeasibleSet_iff {K : Set X} {p : WeakDual ℝ X × ℝ} :
    p ∈ dualFeasibleSet K ↔ ∀ x ∈ K, p.1 x ≤ p.2 := .rfl

@[simp] lemma dualFeasibleSet_empty : dualFeasibleSet (∅ : Set X) = Set.univ := by
  ext p; simp [mem_dualFeasibleSet_iff]

lemma dualFeasibleSet_mono {K₁ K₂ : Set X} (h : K₁ ⊆ K₂) :
    dualFeasibleSet K₂ ⊆ dualFeasibleSet K₁ := fun _ hp x hx ↦ hp x (h hx)

lemma subset_dualFeasibleSet_iff_subset_feasibleSet {F : Set (WeakDual ℝ X × ℝ)} {K : Set X} :
    F ⊆ dualFeasibleSet K ↔ K ⊆ feasibleSet F :=
  ⟨fun h _ hx _ hp ↦ h hp _ hx, fun h _ hp _ hx ↦ h hx _ hp⟩

lemma zero_mem_dualFeasibleSet (K : Set X) :
    (0 : WeakDual ℝ X × ℝ) ∈ dualFeasibleSet K := fun _ _ ↦ le_rfl

lemma add_mem_dualFeasibleSet {K : Set X} {p q : WeakDual ℝ X × ℝ}
    (hp : p ∈ dualFeasibleSet K) (hq : q ∈ dualFeasibleSet K) :
    p + q ∈ dualFeasibleSet K := fun x hx ↦
  add_le_add (hp x hx) (hq x hx)

lemma smul_mem_dualFeasibleSet {K : Set X} {c : ℝ} (hc : 0 ≤ c) {p : WeakDual ℝ X × ℝ}
    (hp : p ∈ dualFeasibleSet K) : c • p ∈ dualFeasibleSet K := fun x hx ↦
  mul_le_mul_of_nonneg_left (hp x hx) hc

/-- The dual feasible set `dualFeasibleSet K` is convex. -/
theorem convex_dualFeasibleSet (K : Set X) : Convex ℝ (dualFeasibleSet K) := by
  intro p hp q hq a b ha hb _
  exact add_mem_dualFeasibleSet (smul_mem_dualFeasibleSet ha hp) (smul_mem_dualFeasibleSet hb hq)

/-- The dual feasible set `dualFeasibleSet K` is weak-* closed in `WeakDual ℝ X × ℝ`. -/
theorem isClosed_dualFeasibleSet (K : Set X) : IsClosed (dualFeasibleSet K) := by
  have heq : dualFeasibleSet K = ⋂ x ∈ K, {p : WeakDual ℝ X × ℝ | p.1 x ≤ p.2} := by
    ext p; simp [mem_dualFeasibleSet_iff]
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_le ((continuous_weakDual_eval x).comp continuous_fst) continuous_snd

/-- The smallest weak-* closed pointed convex cone in `WeakDual ℝ X × ℝ` containing `F`. -/
@[expose] noncomputable def closedConvexConeHull (F : Set (WeakDual ℝ X × ℝ)) :
    Set (WeakDual ℝ X × ℝ) :=
  closure (PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ))

/-- Definitional equality for `Optimization.closedConvexConeHull`. -/
lemma closedConvexConeHull_def (F : Set (WeakDual ℝ X × ℝ)) :
    closedConvexConeHull F = closure (PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ)) := rfl

lemma subset_closedConvexConeHull (F : Set (WeakDual ℝ X × ℝ)) :
    F ⊆ closedConvexConeHull F :=
  (PointedCone.subset_hull (R := ℝ)).trans subset_closure

@[simp] lemma zero_mem_closedConvexConeHull (F : Set (WeakDual ℝ X × ℝ)) :
    (0 : WeakDual ℝ X × ℝ) ∈ closedConvexConeHull F :=
  subset_closure (PointedCone.hull ℝ F).zero_mem

lemma zero_pair_mem_closedConvexConeHull (F : Set (WeakDual ℝ X × ℝ)) :
    ((0 : WeakDual ℝ X), (0 : ℝ)) ∈ closedConvexConeHull F :=
  zero_mem_closedConvexConeHull F

/-- `closedConvexConeHull F` is weak-* closed in `WeakDual ℝ X × ℝ`. -/
theorem isClosed_closedConvexConeHull (F : Set (WeakDual ℝ X × ℝ)) :
    IsClosed (closedConvexConeHull F) :=
  isClosed_closure

/-- `closedConvexConeHull F` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_closedConvexConeHull {F : Set (WeakDual ℝ X × ℝ)} {c : ℝ} (hc : 0 ≤ c)
    {p : WeakDual ℝ X × ℝ} (hp : p ∈ closedConvexConeHull F) :
    c • p ∈ closedConvexConeHull F := by
  have hsub : (fun q : WeakDual ℝ X × ℝ ↦ c • q) ''
      (PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ)) ⊆
      (PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ)) := by
    rintro _ ⟨q, hq, rfl⟩
    exact (PointedCone.hull ℝ F).smul_mem hc hq
  exact closure_mono hsub
    (image_closure_subset_closure_image (continuous_const_smul c) ⟨p, hp, rfl⟩)

/-- `closedConvexConeHull F` is closed under addition. -/
theorem add_mem_closedConvexConeHull {F : Set (WeakDual ℝ X × ℝ)} {p q : WeakDual ℝ X × ℝ}
    (hp : p ∈ closedConvexConeHull F) (hq : q ∈ closedConvexConeHull F) :
    p + q ∈ closedConvexConeHull F := by
  have hprod : (p, q) ∈
      closure ((PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ)) ×ˢ
        (PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ))) := by
    rw [closure_prod_eq]; exact ⟨hp, hq⟩
  have hsub : (fun r : (WeakDual ℝ X × ℝ) × (WeakDual ℝ X × ℝ) ↦ r.1 + r.2) ''
      ((PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ)) ×ˢ
        (PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ))) ⊆
      (PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ)) := by
    rintro _ ⟨⟨r₁, r₂⟩, ⟨hr₁, hr₂⟩, rfl⟩
    exact (PointedCone.hull ℝ F).add_mem hr₁ hr₂
  exact closure_mono hsub (image_closure_subset_closure_image continuous_add ⟨_, hprod, rfl⟩)

/-- `closedConvexConeHull F` is convex. -/
theorem convex_closedConvexConeHull (F : Set (WeakDual ℝ X × ℝ)) :
    Convex ℝ (closedConvexConeHull F) := by
  intro p hp q hq a b ha hb _
  exact add_mem_closedConvexConeHull (smul_mem_closedConvexConeHull ha hp)
    (smul_mem_closedConvexConeHull hb hq)

lemma closedConvexConeHull_mono {F₁ F₂ : Set (WeakDual ℝ X × ℝ)} (h : F₁ ⊆ F₂) :
    closedConvexConeHull F₁ ⊆ closedConvexConeHull F₂ :=
  closure_mono (Submodule.span_mono h)

/-- Minimality of `closedConvexConeHull F`: any closed pointed convex cone containing `F`
contains `closedConvexConeHull F`. -/
theorem closedConvexConeHull_minimal {F C : Set (WeakDual ℝ X × ℝ)} (hFC : F ⊆ C)
    (hC_closed : IsClosed C) (hC_zero : (0 : WeakDual ℝ X × ℝ) ∈ C)
    (hC_add : ∀ p ∈ C, ∀ q ∈ C, p + q ∈ C)
    (hC_smul : ∀ c : ℝ, 0 ≤ c → ∀ p ∈ C, c • p ∈ C) :
    closedConvexConeHull F ⊆ C := by
  let K : PointedCone ℝ (WeakDual ℝ X × ℝ) :=
    PointedCone.ofConeComb C ⟨0, hC_zero⟩ fun p hp q hq a ha b hb ↦
      hC_add (a • p) (hC_smul a ha p hp) (b • q) (hC_smul b hb q hq)
  have hhull : (PointedCone.hull ℝ F : Set (WeakDual ℝ X × ℝ)) ⊆
      (K : Set (WeakDual ℝ X × ℝ)) :=
    Submodule.span_le.mpr hFC
  exact closure_minimal hhull hC_closed

theorem closedConvexConeHull_eq_self_of_isClosed {C : Set (WeakDual ℝ X × ℝ)}
    (hC_closed : IsClosed C) (hC_zero : (0 : WeakDual ℝ X × ℝ) ∈ C)
    (hC_add : ∀ p ∈ C, ∀ q ∈ C, p + q ∈ C)
    (hC_smul : ∀ c : ℝ, 0 ≤ c → ∀ p ∈ C, c • p ∈ C) :
    closedConvexConeHull C = C :=
  (closedConvexConeHull_minimal Subset.rfl hC_closed hC_zero hC_add hC_smul).antisymm
    (subset_closedConvexConeHull C)

@[simp] theorem closedConvexConeHull_idem (F : Set (WeakDual ℝ X × ℝ)) :
    closedConvexConeHull (closedConvexConeHull F) = closedConvexConeHull F :=
  closedConvexConeHull_eq_self_of_isClosed (isClosed_closedConvexConeHull F)
    (zero_mem_closedConvexConeHull F) (fun _ hp _ hq ↦ add_mem_closedConvexConeHull hp hq)
    (fun _ hc _ hp ↦ smul_mem_closedConvexConeHull hc hp)

/-- `closedConvexConeHull F` equals the intersection of all weak-* closed pointed convex cones
containing `F`. -/
theorem closedConvexConeHull_eq_sInter (F : Set (WeakDual ℝ X × ℝ)) :
    closedConvexConeHull F = ⋂₀ {C : Set (WeakDual ℝ X × ℝ) |
      F ⊆ C ∧ IsClosed C ∧ (0 : WeakDual ℝ X × ℝ) ∈ C ∧
        (∀ p ∈ C, ∀ q ∈ C, p + q ∈ C) ∧
        (∀ c : ℝ, 0 ≤ c → ∀ p ∈ C, c • p ∈ C)} := by
  refine Subset.antisymm (subset_sInter fun C hC ↦ ?_) (sInter_subset_of_mem ?_)
  · exact closedConvexConeHull_minimal hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2
  · exact ⟨subset_closedConvexConeHull F, isClosed_closedConvexConeHull F,
      zero_mem_closedConvexConeHull F, fun _ hp _ hq ↦ add_mem_closedConvexConeHull hp hq,
      fun _ hc _ hp ↦ smul_mem_closedConvexConeHull hc hp⟩

/-- `closedConvexConeHull F` equals the intersection of all weak-* closed `PointedCone`s
containing `F`. -/
theorem closedConvexConeHull_eq_iInter_pointedCone (F : Set (WeakDual ℝ X × ℝ)) :
    closedConvexConeHull F =
      ⋂ C ∈ {C : PointedCone ℝ (WeakDual ℝ X × ℝ) |
        F ⊆ (C : Set (WeakDual ℝ X × ℝ)) ∧ IsClosed (C : Set (WeakDual ℝ X × ℝ))},
        (C : Set (WeakDual ℝ X × ℝ)) := by
  refine Subset.antisymm (subset_iInter₂ fun C ⟨hFC, hC⟩ ↦ ?_) ?_
  · exact closedConvexConeHull_minimal hFC hC C.zero_mem (fun _ hp _ hq ↦ C.add_mem hp hq)
      (fun c hc _ hp ↦ C.smul_mem hc hp)
  · let K : PointedCone ℝ (WeakDual ℝ X × ℝ) :=
      PointedCone.ofConeComb (closedConvexConeHull F) ⟨0, zero_mem_closedConvexConeHull F⟩
        fun p hp q hq a ha b hb ↦ add_mem_closedConvexConeHull
          (smul_mem_closedConvexConeHull ha hp) (smul_mem_closedConvexConeHull hb hq)
    exact iInter₂_subset K ⟨subset_closedConvexConeHull F, isClosed_closedConvexConeHull F⟩

/-- The vertical slice `{α : ℝ | (h, α) ∈ S}` of a dual cone or subset
`S ⊆ WeakDual ℝ X × ℝ` at functional `h : WeakDual ℝ X`. -/
@[expose] def sliceAt (S : Set (WeakDual ℝ X × ℝ)) (h : WeakDual ℝ X) : Set ℝ :=
  {α : ℝ | (h, α) ∈ S}

/-- Definitional equality for `Optimization.sliceAt`. -/
lemma sliceAt_def (S : Set (WeakDual ℝ X × ℝ)) (h : WeakDual ℝ X) :
    sliceAt S h = {α : ℝ | (h, α) ∈ S} := rfl

/-- Membership characterization for `Optimization.sliceAt`. -/
@[simp, grind =] lemma mem_sliceAt_iff {S : Set (WeakDual ℝ X × ℝ)} {h : WeakDual ℝ X}
    {α : ℝ} : α ∈ sliceAt S h ↔ (h, α) ∈ S := .rfl

lemma sliceAt_mono {S₁ S₂ : Set (WeakDual ℝ X × ℝ)} (hS : S₁ ⊆ S₂)
    (h : WeakDual ℝ X) : sliceAt S₁ h ⊆ sliceAt S₂ h := fun _ hα ↦ hS hα

lemma isClosed_sliceAt {S : Set (WeakDual ℝ X × ℝ)} (hS : IsClosed S) (h : WeakDual ℝ X) :
    IsClosed (sliceAt S h) :=
  hS.preimage (continuous_const.prodMk continuous_id)

lemma convex_sliceAt {S : Set (WeakDual ℝ X × ℝ)} (hS : Convex ℝ S) (h : WeakDual ℝ X) :
    Convex ℝ (sliceAt S h) := by
  intro α hα β hβ a b ha hb hab
  have hpair : (h, a • α + b • β) = a • (h, α) + b • (h, β) := by
    refine Prod.ext ?_ rfl
    change h = a • h + b • h
    rw [← add_smul, hab, one_smul]
  change (h, a • α + b • β) ∈ S
  rw [hpair]
  exact hS hα hβ ha hb hab

/-! ### Core duality inclusions and slices of `dualFeasibleSet` -/

/-- The closed convex conic hull of `F` is contained in the dual feasible set of `feasibleSet F`. -/
theorem closedConvexConeHull_subset_dualFeasibleSet (F : Set (WeakDual ℝ X × ℝ)) :
    closedConvexConeHull F ⊆ dualFeasibleSet (feasibleSet F) :=
  closedConvexConeHull_minimal
    (subset_dualFeasibleSet_iff_subset_feasibleSet.mpr Subset.rfl)
    (isClosed_dualFeasibleSet _) (zero_mem_dualFeasibleSet _)
    (fun _ hp _ hq ↦ add_mem_dualFeasibleSet hp hq)
    (fun _ hc _ hp ↦ smul_mem_dualFeasibleSet hc hp)

/-- Taking the closed convex conic hull of `F` preserves the primal feasible set. -/
theorem feasibleSet_closedConvexConeHull (F : Set (WeakDual ℝ X × ℝ)) :
    feasibleSet (closedConvexConeHull F) = feasibleSet F :=
  Subset.antisymm (feasibleSet_mono (subset_closedConvexConeHull F))
    (subset_dualFeasibleSet_iff_subset_feasibleSet.mp
      (closedConvexConeHull_subset_dualFeasibleSet F))

/-- `h` is bounded above on `feasibleSet F` if and only if the vertical slice
`sliceAt (dualFeasibleSet (feasibleSet F)) h` is nonempty. -/
theorem bddAbove_image_feasibleSet_iff_nonempty_sliceAt_dualFeasibleSet
    (F : Set (WeakDual ℝ X × ℝ)) (h : WeakDual ℝ X) :
    BddAbove (h '' feasibleSet F) ↔
      (sliceAt (dualFeasibleSet (feasibleSet F)) h).Nonempty := by
  constructor
  · intro hbdd
    refine ⟨sSup (h '' feasibleSet F), fun x hx ↦ ?_⟩
    exact le_csSup hbdd (mem_image_of_mem h hx)
  · rintro ⟨α, hα⟩
    exact ⟨α, by rintro _ ⟨x, hx, rfl⟩; exact hα x hx⟩

/-- When `feasibleSet F` is nonempty and `h` is bounded above on it, `sSup (h '' feasibleSet F)`
is the least element of `sliceAt (dualFeasibleSet (feasibleSet F)) h`. -/
theorem isLeast_sliceAt_dualFeasibleSet {F : Set (WeakDual ℝ X × ℝ)}
    (hne : (feasibleSet F).Nonempty) {h : WeakDual ℝ X} (hbdd : BddAbove (h '' feasibleSet F)) :
    IsLeast (sliceAt (dualFeasibleSet (feasibleSet F)) h) (sSup (h '' feasibleSet F)) := by
  refine ⟨fun x hx ↦ le_csSup hbdd (mem_image_of_mem h hx), fun α hα ↦ ?_⟩
  exact csSup_le (hne.image h) (by rintro _ ⟨x, hx, rfl⟩; exact hα x hx)

end

end Definitions

/-! ### Kuhn–Tucker separation and duality theorems in topological vector spaces -/

section Duality

private lemma iSup_coe_eq_top_of_not_bddAbove {Y : Type*} {s : Set Y} (hs : s.Nonempty)
    {f : Y → ℝ} (hnb : ¬ BddAbove (f '' s)) :
    (⨆ x ∈ s, (f x : EReal)) = ⊤ := by
  rw [iSup_eq_top]
  intro b hb
  cases b using EReal.rec with
  | bot =>
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, lt_iSup_iff.mpr ⟨hx, EReal.bot_lt_coe _⟩⟩
  | coe r =>
    rw [not_bddAbove_iff] at hnb
    obtain ⟨_, ⟨x, hx, rfl⟩, hrx⟩ := hnb r
    exact ⟨x, lt_iSup_iff.mpr ⟨hx, EReal.coe_lt_coe_iff.mpr hrx⟩⟩
  | top =>
    exact absurd hb (lt_irrefl ⊤)

private lemma iSup_coe_eq_coe_sSup {Y : Type*} {s : Set Y} (hs : s.Nonempty)
    {f : Y → ℝ} (hbdd : BddAbove (f '' s)) :
    (⨆ x ∈ s, (f x : EReal)) = ((sSup (f '' s) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd (mem_image_of_mem f hx))
  · by_contra hlt
    push Not at hlt
    have hlt_real : (⨆ x ∈ s, (f x : EReal)) < ((sSup (f '' s) : ℝ) : EReal) := hlt
    have hne_top : (⨆ x ∈ s, (f x : EReal)) ≠ ⊤ := hlt_real.ne_top
    have hne_bot : (⨆ x ∈ s, (f x : EReal)) ≠ ⊥ := by
      obtain ⟨x, hx⟩ := hs
      have hle : (f x : EReal) ≤ ⨆ x ∈ s, (f x : EReal) :=
        le_iSup₂ (f := fun x (_ : x ∈ s) ↦ (f x : EReal)) x hx
      exact ne_of_gt ((EReal.bot_lt_coe (f x)).trans_le hle)
    let r : ℝ := (⨆ x ∈ s, (f x : EReal)).toReal
    have hr_eq : (r : EReal) = ⨆ x ∈ s, (f x : EReal) := EReal.coe_toReal hne_top hne_bot
    have hr_lt : r < sSup (f '' s) := EReal.coe_lt_coe_iff.mp (hr_eq ▸ hlt_real)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxr⟩ := exists_lt_of_lt_csSup (hs.image f) hr_lt
    have hle : (f x : EReal) ≤ (r : EReal) :=
      hr_eq ▸ le_iSup₂ (f := fun x (_ : x ∈ s) ↦ (f x : EReal)) x hx
    exact absurd (EReal.coe_le_coe_iff.mp hle) (not_le_of_gt hxr)

private lemma iInf_coe_eq_coe_of_isLeast {t : Set ℝ} {m : ℝ} (hm : IsLeast t m) :
    (⨅ α ∈ t, (α : EReal)) = (m : EReal) :=
  le_antisymm (iInf₂_le m hm.1) (le_iInf₂ fun _ hα ↦ EReal.coe_le_coe_iff.mpr (hm.2 hα))

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- **Pre-Kuhn–Tucker Separation Theorem** (`\label{preKT}`): if `feasibleSet F` is nonempty and
`h : WeakDual ℝ X` is bounded above on `feasibleSet F`, then the optimal bound pair
`(h, sSup (h '' feasibleSet F))` belongs to `closedConvexConeHull F`. -/
theorem mem_closedConvexConeHull_of_bddAbove {F : Set (WeakDual ℝ X × ℝ)}
    (hne : (feasibleSet F).Nonempty) {h : WeakDual ℝ X} (hbdd : BddAbove (h '' feasibleSet F)) :
    (h, sSup (h '' feasibleSet F)) ∈ closedConvexConeHull F := by
  let m : ℝ := sSup (h '' feasibleSet F)
  change (h, m) ∈ closedConvexConeHull F
  by_contra hnot
  obtain ⟨L, γ, hLm, hγ⟩ := geometric_hahn_banach_point_closed
    (convex_closedConvexConeHull F) (isClosed_closedConvexConeHull F) hnot
  have hγ_neg : γ < 0 := by
    simpa using hγ (0 : WeakDual ℝ X × ℝ) (zero_mem_closedConvexConeHull F)
  have hL_neg : L (h, m) < 0 := hLm.trans hγ_neg
  have hL_nonneg : ∀ p ∈ closedConvexConeHull F, 0 ≤ L p := by
    intro p hp
    by_contra hp_neg
    push Not at hp_neg
    let t : ℝ := (γ - 1) / L p
    have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hp_neg
    have htp : L (t • p) = γ - 1 := by
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ (γ - 1) hp_neg.ne
    have hlt := hγ (t • p) (smul_mem_closedConvexConeHull ht_pos.le hp)
    linarith
  let L₁ : StrongDual ℝ (WeakDual ℝ X) :=
    L.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ X) ℝ)
  obtain ⟨ξ₀, hξ₀⟩ := WeakDual.exists_forall_apply_eq_apply L₁
  let μ₀ : ℝ := L (0, 1)
  have hL_eq : ∀ p : WeakDual ℝ X × ℝ, L p = p.1 ξ₀ + μ₀ * p.2 := by
    intro ⟨f, α⟩
    have hdecomp : (f, α) = (f, (0 : ℝ)) + α • ((0 : WeakDual ℝ X), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, smul_eq_mul]
    have h1 : L (f, (0 : ℝ)) = L₁ f := rfl
    rw [h1, hξ₀ f]
    change f ξ₀ + α * μ₀ = f ξ₀ + μ₀ * α
    ring
  have h_strict : h ξ₀ + μ₀ * m < 0 := by simpa [hL_eq (h, m)] using hL_neg
  have h_cone : ∀ p ∈ F, 0 ≤ p.1 ξ₀ + μ₀ * p.2 := fun p hp ↦ by
    simpa [hL_eq p] using hL_nonneg p (subset_closedConvexConeHull F hp)
  rcases lt_trichotomy 0 μ₀ with hμ_pos | hμ_zero | hμ_neg
  · let x : X := (-μ₀⁻¹) • ξ₀
    have hx_feas : x ∈ feasibleSet F := by
      intro p hp
      have hp_ineq := h_cone p hp
      dsimp only [x]
      rw [map_smul, smul_eq_mul]
      have hmul : 0 ≤ μ₀ * (p.2 - -μ₀⁻¹ * p.1 ξ₀) := by
        calc μ₀ * (p.2 - -μ₀⁻¹ * p.1 ξ₀)
            = p.1 ξ₀ + μ₀ * p.2 := by field_simp [hμ_pos.ne']; ring
          _ ≥ 0 := hp_ineq
      linarith [nonneg_of_mul_nonneg_right hmul hμ_pos]
    have hx_le : h x ≤ m := le_csSup hbdd (mem_image_of_mem h hx_feas)
    have hx_gt : m < h x := by
      dsimp only [x]
      rw [map_smul, smul_eq_mul]
      have hmul : m * μ₀ < (-μ₀⁻¹ * h ξ₀) * μ₀ := by
        calc m * μ₀ < -h ξ₀ := by linarith
          _ = (-μ₀⁻¹ * h ξ₀) * μ₀ := by field_simp [hμ_pos.ne']
      exact lt_of_mul_lt_mul_right hmul hμ_pos.le
    linarith
  · simp only [← hμ_zero, zero_mul, add_zero] at h_strict h_cone
    obtain ⟨u, hu⟩ := hne
    let t : ℝ := max 0 ((m - h u + 1) / (-h ξ₀))
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have hut_feas : u - t • ξ₀ ∈ feasibleSet F := by
      intro p hp
      rw [map_sub, map_smul, smul_eq_mul]
      have h1 : p.1 u ≤ p.2 := hu p hp
      have h2 : 0 ≤ t * p.1 ξ₀ := mul_nonneg ht_nonneg (h_cone p hp)
      linarith
    have hut_le : h (u - t • ξ₀) ≤ m := le_csSup hbdd (mem_image_of_mem h hut_feas)
    have hξ_neg_pos : 0 < -h ξ₀ := neg_pos.mpr h_strict
    have ht_ge : (m - h u + 1) / (-h ξ₀) ≤ t := le_max_right _ _
    have h_mul : m - h u + 1 ≤ t * (-h ξ₀) := (div_le_iff₀ hξ_neg_pos).mp ht_ge
    have hut_gt : m < h (u - t • ξ₀) := by
      rw [map_sub, map_smul, smul_eq_mul]
      linarith
    linarith
  · let ν₀ : ℝ := -μ₀
    have hν_pos : 0 < ν₀ := neg_pos.mpr hμ_neg
    have h_strict' : h ξ₀ - ν₀ * m < 0 := by
      simpa [ν₀, sub_eq_add_neg, neg_mul] using h_strict
    have h_cone' : ∀ p ∈ F, ν₀ * p.2 ≤ p.1 ξ₀ := fun p hp ↦ by
      have := h_cone p hp
      have hμ_eq : μ₀ = -ν₀ := by simp [ν₀]
      rw [hμ_eq] at this
      linarith
    have hlt_sup : m + (h ξ₀ - ν₀ * m) / (2 * ν₀) < sSup (h '' feasibleSet F) := by
      have hneg : (h ξ₀ - ν₀ * m) / (2 * ν₀) < 0 :=
        div_neg_of_neg_of_pos h_strict' (by positivity)
      change m + (h ξ₀ - ν₀ * m) / (2 * ν₀) < m
      linarith
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ := exists_lt_of_lt_csSup (hne.image h) hlt_sup
    let t : ℝ := (2 * ν₀)⁻¹
    let y : X := (2 : ℝ) • (x₀ - t • ξ₀)
    have hy_feas : y ∈ feasibleSet F := by
      intro p hp
      simp only [y, map_smul, map_sub, smul_eq_mul]
      have h1 : p.1 x₀ ≤ p.2 := hx₀ p hp
      have h2 : ν₀ * p.2 ≤ p.1 ξ₀ := h_cone' p hp
      have ht_half : t * ν₀ = 1 / 2 := by
        dsimp [t]
        field_simp [hν_pos.ne']
      have hsub : p.1 x₀ - t * p.1 ξ₀ ≤ (1 / 2 : ℝ) * p.2 := by
        have ht_pos : 0 < t := inv_pos.mpr (by positivity)
        have h3 : t * (ν₀ * p.2) ≤ t * p.1 ξ₀ := mul_le_mul_of_nonneg_left h2 ht_pos.le
        have h4 : t * (ν₀ * p.2) = (1 / 2 : ℝ) * p.2 := by
          rw [← mul_assoc, ht_half]
        linarith
      linarith
    have hy_le : h y ≤ m := le_csSup hbdd (mem_image_of_mem h hy_feas)
    have hy_eq : h y = m + 2 * (h x₀ - m - (h ξ₀ - ν₀ * m) / (2 * ν₀)) := by
      simp only [y, map_smul, map_sub, smul_eq_mul, t]
      field_simp [hν_pos.ne']
      ring
    have hy_gt : m < h y := by rw [hy_eq]; linarith
    linarith

/-- **Kuhn–Tucker Duality Theorem (Real-Valued Minimum Attainment)** (`\label{th:KT}`): if
`feasibleSet F` is nonempty and `h` is bounded above on `feasibleSet F`, then
`sSup (h '' feasibleSet F)` is attained as the minimum of `sliceAt (closedConvexConeHull F) h`. -/
theorem isLeast_sliceAt_closedConvexConeHull {F : Set (WeakDual ℝ X × ℝ)}
    (hne : (feasibleSet F).Nonempty) {h : WeakDual ℝ X} (hbdd : BddAbove (h '' feasibleSet F)) :
    IsLeast (sliceAt (closedConvexConeHull F) h) (sSup (h '' feasibleSet F)) := by
  refine ⟨mem_closedConvexConeHull_of_bddAbove hne hbdd, fun α hα ↦ ?_⟩
  exact (isLeast_sliceAt_dualFeasibleSet hne hbdd).2
    (sliceAt_mono (closedConvexConeHull_subset_dualFeasibleSet F) h hα)

/-- When `feasibleSet F` is nonempty, `h` is bounded above on `feasibleSet F` if and only if
the dual slice `sliceAt (closedConvexConeHull F) h` is nonempty. -/
theorem bddAbove_image_feasibleSet_iff_nonempty_sliceAt_closedConvexConeHull
    {F : Set (WeakDual ℝ X × ℝ)} (hne : (feasibleSet F).Nonempty) (h : WeakDual ℝ X) :
    BddAbove (h '' feasibleSet F) ↔ (sliceAt (closedConvexConeHull F) h).Nonempty := by
  constructor
  · intro hbdd
    exact ⟨sSup (h '' feasibleSet F), mem_closedConvexConeHull_of_bddAbove hne hbdd⟩
  · rintro ⟨α, hα⟩
    exact (bddAbove_image_feasibleSet_iff_nonempty_sliceAt_dualFeasibleSet F h).mpr
      ⟨α, sliceAt_mono (closedConvexConeHull_subset_dualFeasibleSet F) h hα⟩

/-- **Kuhn–Tucker Duality Theorem (Extended-Real Minimax Equality)** (`\label{dualLP}`):
whenever `feasibleSet F` is nonempty, the primal supremum equals the dual infimum in `EReal`:
`⨆ x ∈ feasibleSet F, (h x : EReal) =`
`⨅ α ∈ sliceAt (closedConvexConeHull F) h, (α : EReal)`. -/
theorem iSup_coe_feasibleSet_eq_iInf_sliceAt {F : Set (WeakDual ℝ X × ℝ)}
    (hne : (feasibleSet F).Nonempty) (h : WeakDual ℝ X) :
    (⨆ x ∈ feasibleSet F, (h x : EReal)) =
      ⨅ α ∈ sliceAt (closedConvexConeHull F) h, (α : EReal) := by
  by_cases hbdd : BddAbove (h '' feasibleSet F)
  · rw [iSup_coe_eq_coe_sSup hne hbdd,
      iInf_coe_eq_coe_of_isLeast (isLeast_sliceAt_closedConvexConeHull hne hbdd)]
  · have hemp : sliceAt (closedConvexConeHull F) h = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro α hα
      exact hbdd ((bddAbove_image_feasibleSet_iff_nonempty_sliceAt_closedConvexConeHull hne h).mpr
        ⟨α, hα⟩)
    rw [iSup_coe_eq_top_of_not_bddAbove hne hbdd, hemp]
    simp

/-- When `feasibleSet F` is nonempty, the primal optimal value in `EReal` is strictly below `⊤`
if and only if `sliceAt (closedConvexConeHull F) h` is nonempty (in which case the dual infimum
is attained at `sSup (h '' feasibleSet F)`). -/
theorem iSup_coe_feasibleSet_lt_top_iff_nonempty_sliceAt {F : Set (WeakDual ℝ X × ℝ)}
    (hne : (feasibleSet F).Nonempty) (h : WeakDual ℝ X) :
    (⨆ x ∈ feasibleSet F, (h x : EReal)) < ⊤ ↔
      (sliceAt (closedConvexConeHull F) h).Nonempty := by
  rw [← bddAbove_image_feasibleSet_iff_nonempty_sliceAt_closedConvexConeHull hne h]
  constructor
  · intro hlt
    by_contra hnb
    rw [iSup_coe_eq_top_of_not_bddAbove hne hnb] at hlt
    exact (lt_irrefl (⊤ : EReal)) hlt
  · intro hbdd
    rw [iSup_coe_eq_coe_sSup hne hbdd]
    exact EReal.coe_lt_top _

end Duality

/-! ### `StrongDual ℝ X` corollaries for normed and Hilbert spaces -/

section StrongDualHelpers

variable {X : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]

private def toWeakDualProd (p : StrongDual ℝ X × ℝ) : WeakDual ℝ X × ℝ :=
  (StrongDual.toWeakDual p.1, p.2)

private lemma feasibleSet_image_toWeakDualProd (F : Set (StrongDual ℝ X × ℝ)) :
    feasibleSet (toWeakDualProd '' F) = {x : X | ∀ p ∈ F, p.1 x ≤ p.2} := by
  ext x
  simp only [mem_feasibleSet_iff, mem_image, forall_exists_index, and_imp, Prod.forall,
    mem_ofPred_eq]
  constructor
  · intro h f α hmem
    exact h (StrongDual.toWeakDual f) α f α hmem rfl
  · rintro h _ _ f α hmem hEq
    cases hEq
    exact h f α hmem

end StrongDualHelpers

section StrongDualDuality

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- `StrongDual ℝ X` specialization of `Optimization.mem_closedConvexConeHull_of_bddAbove`:
if `{x : X | ∀ p ∈ F, p.1 x ≤ p.2}` is nonempty and `h : StrongDual ℝ X` is bounded above on
it, then `(StrongDual.toWeakDual h, m)` belongs to `closedConvexConeHull` of the weak-* image
of `F`. -/
theorem strongDual_mem_closedConvexConeHull_of_bddAbove {F : Set (StrongDual ℝ X × ℝ)}
    (hne : {x : X | ∀ p ∈ F, p.1 x ≤ p.2}.Nonempty) {h : StrongDual ℝ X}
    (hbdd : BddAbove (h '' {x : X | ∀ p ∈ F, p.1 x ≤ p.2})) :
    (StrongDual.toWeakDual h, sSup (h '' {x : X | ∀ p ∈ F, p.1 x ≤ p.2})) ∈
      closedConvexConeHull
        ((fun p : StrongDual ℝ X × ℝ ↦ (StrongDual.toWeakDual p.1, p.2)) '' F) := by
  change (StrongDual.toWeakDual h, sSup (h '' {x : X | ∀ p ∈ F, p.1 x ≤ p.2})) ∈
    closedConvexConeHull (toWeakDualProd '' F)
  have hne' : (feasibleSet (toWeakDualProd '' F)).Nonempty := by
    rwa [feasibleSet_image_toWeakDualProd]
  have himg : (StrongDual.toWeakDual h) '' feasibleSet (toWeakDualProd '' F) =
      h '' {x : X | ∀ p ∈ F, p.1 x ≤ p.2} := by
    rw [feasibleSet_image_toWeakDualProd]; rfl
  have hbdd' : BddAbove ((StrongDual.toWeakDual h) '' feasibleSet (toWeakDualProd '' F)) := by
    rwa [himg]
  simpa [himg] using mem_closedConvexConeHull_of_bddAbove hne' hbdd'

/-- `StrongDual ℝ X` specialization of `Optimization.isLeast_sliceAt_closedConvexConeHull`. -/
theorem isLeast_sliceAt_strongDual {F : Set (StrongDual ℝ X × ℝ)}
    (hne : {x : X | ∀ p ∈ F, p.1 x ≤ p.2}.Nonempty) {h : StrongDual ℝ X}
    (hbdd : BddAbove (h '' {x : X | ∀ p ∈ F, p.1 x ≤ p.2})) :
    IsLeast
      (sliceAt
        (closedConvexConeHull
          ((fun p : StrongDual ℝ X × ℝ ↦ (StrongDual.toWeakDual p.1, p.2)) '' F))
        (StrongDual.toWeakDual h))
      (sSup (h '' {x : X | ∀ p ∈ F, p.1 x ≤ p.2})) := by
  change IsLeast (sliceAt (closedConvexConeHull (toWeakDualProd '' F)) (StrongDual.toWeakDual h))
    (sSup (h '' {x : X | ∀ p ∈ F, p.1 x ≤ p.2}))
  have hne' : (feasibleSet (toWeakDualProd '' F)).Nonempty := by
    rwa [feasibleSet_image_toWeakDualProd]
  have himg : (StrongDual.toWeakDual h) '' feasibleSet (toWeakDualProd '' F) =
      h '' {x : X | ∀ p ∈ F, p.1 x ≤ p.2} := by
    rw [feasibleSet_image_toWeakDualProd]; rfl
  have hbdd' : BddAbove ((StrongDual.toWeakDual h) '' feasibleSet (toWeakDualProd '' F)) := by
    rwa [himg]
  simpa [himg] using isLeast_sliceAt_closedConvexConeHull hne' hbdd'

/-- `StrongDual ℝ X` specialization of `Optimization.iSup_coe_feasibleSet_eq_iInf_sliceAt`. -/
theorem iSup_coe_strongDual_feasibleSet_eq_iInf_sliceAt {F : Set (StrongDual ℝ X × ℝ)}
    (hne : {x : X | ∀ p ∈ F, p.1 x ≤ p.2}.Nonempty) (h : StrongDual ℝ X) :
    (⨆ x ∈ {x : X | ∀ p ∈ F, p.1 x ≤ p.2}, (h x : EReal)) =
      ⨅ α ∈ sliceAt
        (closedConvexConeHull
          ((fun p : StrongDual ℝ X × ℝ ↦ (StrongDual.toWeakDual p.1, p.2)) '' F))
        (StrongDual.toWeakDual h), (α : EReal) := by
  change (⨆ x ∈ {x : X | ∀ p ∈ F, p.1 x ≤ p.2}, (h x : EReal)) =
    ⨅ α ∈ sliceAt (closedConvexConeHull (toWeakDualProd '' F)) (StrongDual.toWeakDual h),
      (α : EReal)
  have hne' : (feasibleSet (toWeakDualProd '' F)).Nonempty := by
    rwa [feasibleSet_image_toWeakDualProd]
  simpa [feasibleSet_image_toWeakDualProd] using
    iSup_coe_feasibleSet_eq_iInf_sliceAt hne' (StrongDual.toWeakDual h)

end StrongDualDuality

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Witness 1 (strict inclusion `closedConvexConeHull F ⊂ dualFeasibleSet (feasibleSet F)`):
on `X = ℝ` with `F = {(id, 0)}`, `feasibleSet F = (-∞, 0]` and `(0, 1)` belongs to
`dualFeasibleSet (feasibleSet F)` but not to `closedConvexConeHull F`. -/
theorem closedConvexConeHull_singleton_id_zero_ssubset_dualFeasibleSet :
    let F : Set (WeakDual ℝ ℝ × ℝ) :=
      {(StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ), (0 : ℝ))}
    closedConvexConeHull F ⊂ dualFeasibleSet (feasibleSet F) := by
  intro F
  refine ⟨closedConvexConeHull_subset_dualFeasibleSet F, ?_⟩
  rw [not_subset]
  refine ⟨((0 : WeakDual ℝ ℝ), (1 : ℝ)), ?_, ?_⟩
  · intro _ _
    change (0 : ℝ) ≤ 1
    norm_num
  · intro hmem
    have hclosed : IsClosed {p : WeakDual ℝ ℝ × ℝ | p.2 = 0} :=
      isClosed_singleton.preimage continuous_snd
    have hsub : closedConvexConeHull F ⊆ {p : WeakDual ℝ ℝ × ℝ | p.2 = 0} :=
      closedConvexConeHull_minimal (by intro p hp; simp [F] at hp; simp [hp])
        hclosed (by simp) (fun p hp q hq ↦ by simp_all) (fun c _ p hp ↦ by simp_all)
    have h10 : (1 : ℝ) = 0 := hsub hmem
    norm_num at h10

/-- Witness 2a (empty primal feasible set): on `X = ℝ × ℝ`, the inconsistent system
`F = {(fst, 0), (-fst, -1)}` has `feasibleSet F = ∅`. -/
theorem feasibleSet_inconsistent_pair_eq_empty :
    feasibleSet ({(StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (0 : ℝ)),
      (-StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (-1 : ℝ))} :
        Set (WeakDual ℝ (ℝ × ℝ) × ℝ)) = ∅ := by
  ext x
  simp only [mem_feasibleSet_iff, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
    mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have hx1 : x.1 ≤ 0 := h1
  have hx2 : -x.1 ≤ -1 := h2
  linarith

/-- Witness 2b: for the inconsistent system `F = {(fst, 0), (-fst, -1)}` on `ℝ × ℝ`, the dual
slice at `snd` is empty. -/
theorem sliceAt_closedConvexConeHull_inconsistent_pair_snd_eq_empty :
    sliceAt
      (closedConvexConeHull
        ({(StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (0 : ℝ)),
          (-StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (-1 : ℝ))} :
            Set (WeakDual ℝ (ℝ × ℝ) × ℝ)))
      (StrongDual.toWeakDual (ContinuousLinearMap.snd ℝ ℝ ℝ)) = ∅ := by
  ext α
  simp only [mem_sliceAt_iff, mem_empty_iff_false, iff_false]
  intro hmem
  let C : Set (WeakDual ℝ (ℝ × ℝ) × ℝ) := {p | p.1 (0, 1) = 0}
  have hC_closed : IsClosed C :=
    isClosed_singleton.preimage
      ((WeakBilin.eval_continuous (topDualPairing ℝ (ℝ × ℝ)) (0, 1)).comp continuous_fst)
  have hsub : closedConvexConeHull
      ({(StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (0 : ℝ)),
        (-StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (-1 : ℝ))} :
          Set (WeakDual ℝ (ℝ × ℝ) × ℝ)) ⊆ C := by
    refine closedConvexConeHull_minimal ?_ hC_closed ?_ ?_ ?_
    · rintro p (rfl | rfl)
      · change (0 : ℝ) = 0; rfl
      · change -(0 : ℝ) = 0; simp
    · change (0 : ℝ) = 0; rfl
    · intro p hp q hq
      change p.1 (0, 1) + q.1 (0, 1) = 0
      rw [show p.1 (0, 1) = 0 from hp, show q.1 (0, 1) = 0 from hq, add_zero]
    · intro c _ p hp
      change c * p.1 (0, 1) = 0
      rw [show p.1 (0, 1) = 0 from hp, mul_zero]
  have h10 : (1 : ℝ) = 0 := hsub hmem
  norm_num at h10

/-- Witness 2c (necessity of `(feasibleSet F).Nonempty`): for `F = {(fst, 0), (-fst, -1)}` and
`h = snd` on `ℝ × ℝ`, the primal `EReal` supremum is `⊥` while the dual infimum is `⊤`. -/
theorem iSup_coe_inconsistent_pair_ne_iInf_sliceAt :
    let F : Set (WeakDual ℝ (ℝ × ℝ) × ℝ) :=
      {(StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (0 : ℝ)),
        (-StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (-1 : ℝ))}
    let h : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (⨆ x ∈ feasibleSet F, (h x : EReal)) ≠
      ⨅ α ∈ sliceAt (closedConvexConeHull F) h, (α : EReal) := by
  intro F h
  rw [feasibleSet_inconsistent_pair_eq_empty,
    sliceAt_closedConvexConeHull_inconsistent_pair_snd_eq_empty]
  simp

/-- Witness 3 (positive attainment witness): on `X = ℝ × ℝ` with `F = {(fst, 1), (snd, 2)}` and
`h = fst + snd`, `feasibleSet F` is nonempty, `h` is bounded above by `3`, and `3` is the least
element of `sliceAt (closedConvexConeHull F) h`. -/
theorem isLeast_sliceAt_closedConvexConeHull_posWitness :
    let F : Set (WeakDual ℝ (ℝ × ℝ) × ℝ) :=
      {(StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), (1 : ℝ)),
        (StrongDual.toWeakDual (ContinuousLinearMap.snd ℝ ℝ ℝ), (2 : ℝ))}
    let h : WeakDual ℝ (ℝ × ℝ) :=
      StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        StrongDual.toWeakDual (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (feasibleSet F).Nonempty ∧
      BddAbove (h '' feasibleSet F) ∧
      sSup (h '' feasibleSet F) = 3 ∧
      IsLeast (sliceAt (closedConvexConeHull F) h) 3 := by
  intro F h
  have hne : (feasibleSet F).Nonempty := by
    refine ⟨(1, 2), ?_⟩
    rintro p (rfl | rfl) <;> norm_num
  have hle3 : ∀ x ∈ feasibleSet F, h x ≤ 3 := by
    intro x hx
    have hx1 : x.1 ≤ 1 :=
      hx (StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ), 1) (Or.inl rfl)
    have hx2 : x.2 ≤ 2 :=
      hx (StrongDual.toWeakDual (ContinuousLinearMap.snd ℝ ℝ ℝ), 2) (Or.inr rfl)
    change x.1 + x.2 ≤ 3
    linarith
  have hbdd : BddAbove (h '' feasibleSet F) :=
    ⟨3, by rintro _ ⟨x, hx, rfl⟩; exact hle3 x hx⟩
  have hsup : sSup (h '' feasibleSet F) = 3 := by
    refine le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hle3 x hx)) ?_
    refine le_csSup hbdd ⟨(1, 2), ?_, ?_⟩
    · rintro p (rfl | rfl) <;> norm_num
    · change (1 : ℝ) + 2 = 3; norm_num
  refine ⟨hne, hbdd, hsup, ?_⟩
  simpa [hsup] using isLeast_sliceAt_closedConvexConeHull hne hbdd

end Witnesses

end Optimization
