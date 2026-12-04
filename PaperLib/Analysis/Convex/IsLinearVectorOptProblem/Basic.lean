/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Multiobjective.ApproximateProperEfficiency
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Tactic.Ring

/-!
# Linear Vector Optimization Problems and Solution Sets for Approximate Efficiency

This module develops foundational textbook definitions and characterizations for linear vector
optimization problems and solution sets associated with exact and approximate efficiency and
Geoffrion proper efficiency:

- **Linear vector optimization problems**: `Multiobjective.IsLinearVectorOptProblem` for a vector
  optimization problem `(K, X, f)` with an affine objective `f`, a convex polyhedral feasible set
  `X`, and a convex polyhedral ordering cone `K`, together with coordinatewise affine and
  linear-plus-constant characterizations
  (`Multiobjective.isLinearVectorOptProblem_iff_coord_affine`,
  `Multiobjective.isLinearVectorOptProblem_iff_coord_linear_add`) and the nonnegative-orthant
  identity example (`Multiobjective.isLinearVectorOptProblem_id_nonnegOrthant`).
- **Efficient and approximate efficient solution sets**: `Multiobjective.efficientSet`,
  `Multiobjective.approxEfficientSet`, their `_def`/`_iff` API, reduction at zero tolerance
  (`Multiobjective.approxEfficientSet_zero_eq`), nonnegative-orthant coordinatewise
  characterization (`Multiobjective.mem_approxEfficientSet_nonnegOrthant_iff`), and radial-cone
  characterizations (`Multiobjective.mem_approxEfficientSet_iff_radialCone`,
  `Multiobjective.radialCone_add_inter_neg_iff_of_isSalient`,
  `Multiobjective.mem_approxEfficientSet_iff_radialCone_add`).
- **Trade-off ratios and Geoffrion proper efficiency sets**: `Multiobjective.tradeOffRatio`,
  `Multiobjective.geoffrionProperSet`, `Multiobjective.approxGeoffrionProperSet`, reduction at
  zero tolerance (`Multiobjective.approxGeoffrionProperSet_zero_eq`), inclusion in the
  approximate efficient set (`Multiobjective.approxGeoffrionProperSet_subset_approxEfficientSet`),
  trade-off ratio characterization
  (`Multiobjective.mem_approxGeoffrionProperSet_iff_tradeOffRatio`), and the unbounded trade-off
  characterization for approximate efficient points failing approximate Geoffrion proper
  efficiency (`Multiobjective.not_mem_approxGeoffrionProperSet_iff`).

## Main declarations

- `Multiobjective.IsLinearVectorOptProblem`, `Multiobjective.isLinearVectorOptProblem_def`,
  `Multiobjective.isLinearVectorOptProblem_iff`,
  `Multiobjective.isLinearVectorOptProblem_iff_coord_affine`,
  `Multiobjective.isLinearVectorOptProblem_iff_coord_linear_add`,
  `Multiobjective.isLinearVectorOptProblem_id_nonnegOrthant`.
- `Multiobjective.efficientSet`, `Multiobjective.efficientSet_def`,
  `Multiobjective.mem_efficientSet_iff`, `Multiobjective.approxEfficientSet`,
  `Multiobjective.approxEfficientSet_def`, `Multiobjective.mem_approxEfficientSet_iff`,
  `Multiobjective.approxEfficientSet_zero_eq`,
  `Multiobjective.mem_approxEfficientSet_nonnegOrthant_iff`.
- `Multiobjective.mem_approxEfficientSet_iff_radialCone`,
  `Multiobjective.radialCone_add_inter_neg_iff_of_isSalient`,
  `Multiobjective.mem_approxEfficientSet_iff_radialCone_add`.
- `Multiobjective.tradeOffRatio`, `Multiobjective.tradeOffRatio_def`,
  `Multiobjective.tradeOffRatio_apply`, `Multiobjective.geoffrionProperSet`,
  `Multiobjective.geoffrionProperSet_def`, `Multiobjective.mem_geoffrionProperSet_iff`,
  `Multiobjective.approxGeoffrionProperSet`, `Multiobjective.approxGeoffrionProperSet_def`,
  `Multiobjective.mem_approxGeoffrionProperSet_iff`,
  `Multiobjective.approxGeoffrionProperSet_zero_eq`,
  `Multiobjective.approxGeoffrionProperSet_subset_approxEfficientSet`,
  `Multiobjective.mem_approxGeoffrionProperSet_iff_tradeOffRatio`,
  `Multiobjective.not_mem_approxGeoffrionProperSet_iff`.
-/

public section

open scoped Pointwise

namespace Multiobjective

/-! ### Linear vector optimization problems -/

/-- A vector optimization problem `(K, X, f)` between real vector spaces equipped with topologies
is a linear vector optimization problem if `f` agrees with an affine map, the feasible set `X` is
a convex polyhedron, and the ordering cone `K` is a convex polyhedron. -/
structure IsLinearVectorOptProblem {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set E) (f : E → F) : Prop where
  /-- The objective agrees pointwise with an affine map `E →ᵃ[ℝ] F`. -/
  affine_obj : ∃ A : E →ᵃ[ℝ] F, ∀ x, f x = A x
  /-- The feasible set `X` is a convex polyhedron. -/
  polyhedral_feasible : TauCeti.IsConvexPolyhedron X
  /-- The ordering cone `K` is a convex polyhedron. -/
  polyhedral_cone : TauCeti.IsConvexPolyhedron (K : Set F)

/-- Definitional equality for `IsLinearVectorOptProblem`. -/
theorem isLinearVectorOptProblem_def {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set E) (f : E → F) :
    IsLinearVectorOptProblem K X f =
      ((∃ A : E →ᵃ[ℝ] F, ∀ x, f x = A x) ∧
        TauCeti.IsConvexPolyhedron X ∧
        TauCeti.IsConvexPolyhedron (K : Set F)) :=
  propext
    ⟨fun h ↦ ⟨h.affine_obj, h.polyhedral_feasible, h.polyhedral_cone⟩,
     fun ⟨ha, hx, hk⟩ ↦ ⟨ha, hx, hk⟩⟩

/-- Logical characterization of `IsLinearVectorOptProblem`. -/
theorem isLinearVectorOptProblem_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {K : ProperCone ℝ F} {X : Set E} {f : E → F} :
    IsLinearVectorOptProblem K X f ↔
      (∃ A : E →ᵃ[ℝ] F, ∀ x, f x = A x) ∧
        TauCeti.IsConvexPolyhedron X ∧
        TauCeti.IsConvexPolyhedron (K : Set F) :=
  ⟨fun h ↦ ⟨h.affine_obj, h.polyhedral_feasible, h.polyhedral_cone⟩,
   fun ⟨ha, hx, hk⟩ ↦ ⟨ha, hx, hk⟩⟩

/-- Coordinatewise affine characterization of `IsLinearVectorOptProblem`:
`f : E → EuclideanSpace ℝ ι` agrees with an affine map if and only if every coordinate function
`fun x ↦ (f x).ofLp i` agrees with an affine functional `E →ᵃ[ℝ] ℝ`. -/
theorem isLinearVectorOptProblem_iff_coord_affine {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : ProperCone ℝ (EuclideanSpace ℝ ι)} {X : Set E}
    {f : E → EuclideanSpace ℝ ι} :
    IsLinearVectorOptProblem K X f ↔
      (∀ i : ι, ∃ A : E →ᵃ[ℝ] ℝ, ∀ x, (f x).ofLp i = A x) ∧
        TauCeti.IsConvexPolyhedron X ∧
        TauCeti.IsConvexPolyhedron (K : Set (EuclideanSpace ℝ ι)) := by
  rw [isLinearVectorOptProblem_iff]
  refine and_congr_left fun _ ↦ ⟨fun ⟨A, hA⟩ i ↦ ?_, fun hcoord ↦ ?_⟩
  · refine ⟨(PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : ι ↦ ℝ) i).toAffineMap.comp A, fun x ↦ ?_⟩
    simp [hA x]
  · choose A_i hA_i using hcoord
    let L : E →ₗ[ℝ] EuclideanSpace ℝ ι :=
      { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ (A_i i).linear x
        map_add' := fun x y ↦ by ext i; simp [map_add]
        map_smul' := fun c x ↦ by ext i; simp [map_smul] }
    let A : E →ᵃ[ℝ] EuclideanSpace ℝ ι :=
      { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ A_i i x
        linear := L
        map_vadd' := fun p v ↦ by
          ext i
          simpa [vadd_eq_add, L] using (A_i i).map_vadd p v }
    refine ⟨A, fun x ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_)⟩
    simp [A, hA_i i x]

/-- Coordinatewise linear-plus-constant characterization of `IsLinearVectorOptProblem`. -/
theorem isLinearVectorOptProblem_iff_coord_linear_add {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {K : ProperCone ℝ (EuclideanSpace ℝ ι)} {X : Set E}
    {f : E → EuclideanSpace ℝ ι} :
    IsLinearVectorOptProblem K X f ↔
      (∀ i : ι, ∃ L : E →ₗ[ℝ] ℝ, ∃ c : ℝ, ∀ x, (f x).ofLp i = L x + c) ∧
        TauCeti.IsConvexPolyhedron X ∧
        TauCeti.IsConvexPolyhedron (K : Set (EuclideanSpace ℝ ι)) := by
  rw [isLinearVectorOptProblem_iff_coord_affine]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦
    ⟨fun ⟨A, hA⟩ ↦ ⟨A.linear, A 0, fun x ↦ ?_⟩, fun ⟨L, c, hLc⟩ ↦ ?_⟩
  · have hv := A.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at hv
    rw [hA x, hv]
  · refine ⟨{ toFun := fun x ↦ L x + c
              linear := L
              map_vadd' := fun p v ↦ by simp [vadd_eq_add, map_add]; ring }, hLc⟩

/-- Minimizing the identity map over the nonnegative orthant ordered by the nonnegative orthant in
finite-dimensional Euclidean space is a linear vector optimization problem. -/
theorem isLinearVectorOptProblem_id_nonnegOrthant {ι : Type*} [Finite ι] :
    IsLinearVectorOptProblem (ProperCone.nonnegOrthant ι)
      (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) id := by
  have : Fintype ι := Fintype.ofFinite ι
  have hK : TauCeti.IsConvexPolyhedron
      (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
    let g : ι → (EuclideanSpace ℝ ι →ᴬ[ℝ] ℝ) := fun i ↦
      (-(EuclideanSpace.proj (𝕜 := ℝ) i)).toContinuousAffineMap
    have hset : (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) =
        {x | ∀ i, g i x ≤ 0} := by
      ext x
      simp [g, ProperCone.mem_nonnegOrthant_iff]
    rw [hset]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  exact ⟨⟨AffineMap.id ℝ (EuclideanSpace ℝ ι), fun _ ↦ rfl⟩, hK, hK⟩

/-! ### Efficient and approximate efficient solution sets -/

/-- The set of efficient solutions of `(K, X, f)`. -/
def efficientSet {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set U) (f : U → F) : Set U :=
  {x | IsApproxEfficient K X f 0 x}

/-- Definitional equality for `efficientSet`. -/
theorem efficientSet_def {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set U) (f : U → F) :
    efficientSet K X f = {x | IsApproxEfficient K X f 0 x} := by
  rfl

/-- Membership characterization for `efficientSet`. -/
@[simp, grind =]
theorem mem_efficientSet_iff {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {K : ProperCone ℝ F} {X : Set U} {f : U → F} {x : U} :
    x ∈ efficientSet K X f ↔ IsApproxEfficient K X f 0 x := Iff.rfl

/-- The set of `e`-efficient solutions of `(K, X, f)`. -/
def approxEfficientSet {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set U) (f : U → F) (e : F) : Set U :=
  {x | IsApproxEfficient K X f e x}

/-- Definitional equality for `approxEfficientSet`. -/
theorem approxEfficientSet_def {U F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : ProperCone ℝ F) (X : Set U) (f : U → F) (e : F) :
    approxEfficientSet K X f e = {x | IsApproxEfficient K X f e x} := by
  rfl

/-- Membership characterization for `approxEfficientSet`. -/
@[simp, grind =]
theorem mem_approxEfficientSet_iff {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} {X : Set U} {f : U → F} {e : F} {x : U} :
    x ∈ approxEfficientSet K X f e ↔ IsApproxEfficient K X f e x := Iff.rfl

/-- At zero tolerance, `approxEfficientSet K X f 0` reduces to `efficientSet K X f`. -/
theorem approxEfficientSet_zero_eq {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (K : ProperCone ℝ F) (X : Set U) (f : U → F) :
    approxEfficientSet K X f 0 = efficientSet K X f := by
  ext x
  rw [mem_approxEfficientSet_iff, mem_efficientSet_iff]

/-- Coordinatewise characterization of membership in `approxEfficientSet` for the nonnegative
orthant cone. -/
theorem mem_approxEfficientSet_nonnegOrthant_iff {U ι : Type*}
    {X : Set U} {f : U → EuclideanSpace ℝ ι} {ε : EuclideanSpace ℝ ι} {xBar : U} :
    xBar ∈ approxEfficientSet (ProperCone.nonnegOrthant ι) X f ε ↔
      xBar ∈ X ∧ ¬ ∃ y ∈ X, (∀ i, (f y).ofLp i ≤ (f xBar).ofLp i - ε.ofLp i) ∧
        (fun i ↦ (f y).ofLp i) ≠ fun i ↦ (f xBar).ofLp i - ε.ofLp i := by
  rw [mem_approxEfficientSet_iff, isApproxEfficient_nonnegOrthant_iff]

/-! ### Radial cone characterizations of approximate efficiency -/

/-- Radial-cone characterization of membership in `approxEfficientSet K X f e` for feasible points
`xBar ∈ X`. -/
theorem mem_approxEfficientSet_iff_radialCone {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} {X : Set U} {f : U → F} {e : F} {xBar : U}
    (hx : xBar ∈ X) :
    xBar ∈ approxEfficientSet K X f e ↔
      radialCone ((fun y ↦ y - (f xBar - e)) '' (f '' X)) ∩ -(K : Set F) = {0} := by
  rw [mem_approxEfficientSet_iff, isApproxEfficient_iff_radialCone_inter_neg_eq_singleton hx]

/-- Adding a salient proper cone `K` to the shifted objective image preserves triviality of the
radial-cone intersection with `-K`. -/
theorem radialCone_add_inter_neg_iff_of_isSalient {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} (hK : K.IsSalient) {X : Set U} {f : U → F}
    {e : F} {xBar : U} (hx : xBar ∈ X) :
    radialCone ((fun y ↦ y - (f xBar - e)) '' (f '' X + (K : Set F))) ∩ -(K : Set F) = {0} ↔
      radialCone ((fun y ↦ y - (f xBar - e)) '' (f '' X)) ∩ -(K : Set F) = {0} :=
  (isApproxEfficient_iff_radialCone_add_inter_neg_eq_singleton hK hx).symm.trans
    (isApproxEfficient_iff_radialCone_inter_neg_eq_singleton hx)

/-- Cone-extended radial-cone characterization of `approxEfficientSet K X f e` when `K` is salient
and `xBar ∈ X`. -/
theorem mem_approxEfficientSet_iff_radialCone_add {U F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {K : ProperCone ℝ F} (hK : K.IsSalient) {X : Set U} {f : U → F}
    {e : F} {xBar : U} (hx : xBar ∈ X) :
    xBar ∈ approxEfficientSet K X f e ↔
      radialCone ((fun y ↦ y - (f xBar - e)) '' (f '' X + (K : Set F))) ∩ -(K : Set F) = {0} := by
  rw [mem_approxEfficientSet_iff, isApproxEfficient_iff_radialCone_add_inter_neg_eq_singleton hK hx]

/-! ### Geoffrion and approximate Geoffrion proper efficiency -/

/-- Approximate trade-off ratio `((f xBar)_i - (f x)_i - ε_i) / ((f x)_j - (f xBar)_j + ε_j)`
between improvement in criterion `i` and deterioration in criterion `j` relative to `ε`. -/
noncomputable def tradeOffRatio {U ι : Type*} (f : U → EuclideanSpace ℝ ι)
    (xBar x : U) (ε : EuclideanSpace ℝ ι) (i j : ι) : ℝ :=
  ((f xBar).ofLp i - (f x).ofLp i - ε.ofLp i) / ((f x).ofLp j - (f xBar).ofLp j + ε.ofLp j)

/-- Definitional equality for `tradeOffRatio`. -/
theorem tradeOffRatio_def {U ι : Type*} (f : U → EuclideanSpace ℝ ι)
    (xBar x : U) (ε : EuclideanSpace ℝ ι) (i j : ι) :
    tradeOffRatio f xBar x ε i j =
      ((f xBar).ofLp i - (f x).ofLp i - ε.ofLp i) /
        ((f x).ofLp j - (f xBar).ofLp j + ε.ofLp j) := by
  rfl

/-- Evaluation formula for `tradeOffRatio`. -/
@[simp]
theorem tradeOffRatio_apply {U ι : Type*} (f : U → EuclideanSpace ℝ ι)
    (xBar x : U) (ε : EuclideanSpace ℝ ι) (i j : ι) :
    tradeOffRatio f xBar x ε i j =
      ((f xBar).ofLp i - (f x).ofLp i - ε.ofLp i) /
        ((f x).ofLp j - (f xBar).ofLp j + ε.ofLp j) := by
  rfl

/-- The set of Geoffrion properly efficient solutions of `(X, f)` with respect to the nonnegative
orthant. -/
def geoffrionProperSet {U ι : Type*} (X : Set U) (f : U → EuclideanSpace ℝ ι) : Set U :=
  {xBar | IsGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) xBar}

/-- Definitional equality for `geoffrionProperSet`. -/
theorem geoffrionProperSet_def {U ι : Type*} (X : Set U) (f : U → EuclideanSpace ℝ ι) :
    geoffrionProperSet X f =
      {xBar | IsGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) xBar} := by
  rfl

/-- Membership characterization for `geoffrionProperSet`. -/
@[simp, grind =]
theorem mem_geoffrionProperSet_iff {U ι : Type*} {X : Set U} {f : U → EuclideanSpace ℝ ι}
    {xBar : U} :
    xBar ∈ geoffrionProperSet X f ↔
      IsGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) xBar := Iff.rfl

/-- The set of `ε`-Geoffrion properly efficient solutions of `(X, f)` with respect to the
nonnegative orthant. -/
def approxGeoffrionProperSet {U ι : Type*} (X : Set U) (f : U → EuclideanSpace ℝ ι)
    (ε : EuclideanSpace ℝ ι) : Set U :=
  {xBar | IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar}

/-- Definitional equality for `approxGeoffrionProperSet`. -/
theorem approxGeoffrionProperSet_def {U ι : Type*} (X : Set U) (f : U → EuclideanSpace ℝ ι)
    (ε : EuclideanSpace ℝ ι) :
    approxGeoffrionProperSet X f ε =
      {xBar | IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar} := by
  rfl

/-- Membership characterization for `approxGeoffrionProperSet`. -/
@[simp, grind =]
theorem mem_approxGeoffrionProperSet_iff {U ι : Type*} {X : Set U}
    {f : U → EuclideanSpace ℝ ι} {ε : EuclideanSpace ℝ ι} {xBar : U} :
    xBar ∈ approxGeoffrionProperSet X f ε ↔
      IsApproxGeoffrionProperlyEfficient X (fun u i ↦ (f u).ofLp i) ε.ofLp xBar := Iff.rfl

/-- At `ε = 0`, `approxGeoffrionProperSet X f 0` equals `geoffrionProperSet X f`. -/
theorem approxGeoffrionProperSet_zero_eq {U ι : Type*} (X : Set U)
    (f : U → EuclideanSpace ℝ ι) :
    approxGeoffrionProperSet X f 0 = geoffrionProperSet X f := by
  ext xBar
  rw [mem_approxGeoffrionProperSet_iff, mem_geoffrionProperSet_iff]
  have h0 : (0 : EuclideanSpace ℝ ι).ofLp = 0 := rfl
  rw [h0, isApproxGeoffrionProperlyEfficient_zero_iff]

/-- Every `ε`-Geoffrion properly efficient point is `ε`-efficient with respect to the nonnegative
orthant. -/
theorem approxGeoffrionProperSet_subset_approxEfficientSet {U ι : Type*}
    (X : Set U) (f : U → EuclideanSpace ℝ ι) (ε : EuclideanSpace ℝ ι) :
    approxGeoffrionProperSet X f ε ⊆
      approxEfficientSet (ProperCone.nonnegOrthant ι) X f ε := by
  intro xBar hxBar
  rw [mem_approxGeoffrionProperSet_iff, isApproxGeoffrionProperlyEfficient_iff] at hxBar
  rw [mem_approxEfficientSet_nonnegOrthant_iff]
  exact hxBar.1

/-- Trade-off ratio characterization of `ε`-Geoffrion proper efficiency. -/
theorem mem_approxGeoffrionProperSet_iff_tradeOffRatio {U ι : Type*}
    {X : Set U} {f : U → EuclideanSpace ℝ ι} {ε : EuclideanSpace ℝ ι} {xBar : U} :
    xBar ∈ approxGeoffrionProperSet X f ε ↔
      xBar ∈ approxEfficientSet (ProperCone.nonnegOrthant ι) X f ε ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x ∈ X, ∀ i : ι, (f x).ofLp i < (f xBar).ofLp i - ε.ofLp i →
          ∃ j : ι, (f xBar).ofLp j - ε.ofLp j < (f x).ofLp j ∧
            tradeOffRatio f xBar x ε i j ≤ M := by
  rw [mem_approxGeoffrionProperSet_iff, isApproxGeoffrionProperlyEfficient_iff_div,
    mem_approxEfficientSet_nonnegOrthant_iff]
  simp only [tradeOffRatio_apply]

/-- Unbounded trade-off ratio characterization for an `ε`-efficient point failing `ε`-Geoffrion
proper efficiency. -/
theorem not_mem_approxGeoffrionProperSet_iff {U ι : Type*}
    {X : Set U} {f : U → EuclideanSpace ℝ ι} {ε : EuclideanSpace ℝ ι} {xBar : U}
    (hx : xBar ∈ approxEfficientSet (ProperCone.nonnegOrthant ι) X f ε) :
    xBar ∉ approxGeoffrionProperSet X f ε ↔
      ∀ M : ℝ, 0 < M → ∃ x ∈ X, ∃ i : ι, (f x).ofLp i < (f xBar).ofLp i - ε.ofLp i ∧
        ∀ j : ι, (f xBar).ofLp j - ε.ofLp j < (f x).ofLp j →
          M < tradeOffRatio f xBar x ε i j := by
  rw [mem_approxGeoffrionProperSet_iff,
    not_isApproxGeoffrionProperlyEfficient_iff (mem_approxEfficientSet_iff.mp hx).mem]
  simp only [tradeOffRatio_apply]

end Multiobjective
