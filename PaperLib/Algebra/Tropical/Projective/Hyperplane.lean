/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Tropical.Projective.Convexity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Tropical Hyperplanes, Sectors, and Metric Differentiability

This module develops max- and min-tropical hyperplanes and sectors over $\mathbb{R}^\iota$ and
the tropical projective torus `TropicalProjectiveTorus ι`, their convexity, topological, and
partition properties, and the exact Fréchet and coordinate partial derivatives of `tropVecDist`
on intersections of open max- and min-tropical sectors:

1. **Max- and min-tropical hyperplanes and sectors**:
   `maxTropHyperplaneVec`, `minTropHyperplaneVec`, `maxTropOpenSectorVec`,
   `maxTropClosedSectorVec`, `minTropOpenSectorVec`, `minTropClosedSectorVec`, constant-shift
   invariance in both argument and weight, negation duality, and quotient-torus lifts
   `maxTropHyperplane`, `minTropHyperplane`, `maxTropOpenSector`, `maxTropClosedSector`,
   `minTropOpenSector`, `minTropClosedSector` with `@[simp, grind =]` `mk_mem_*_iff` APIs.
2. **Convexity, counterexample, topology, and sector partitions**:
   max-tropical convexity of max-tropical hyperplanes (`isMaxTropConvex_maxTropHyperplaneVec`,
   `isMaxTropConvexTorus_maxTropHyperplane`), min-tropical convexity of min-tropical hyperplanes
   (`isMinTropConvex_minTropHyperplaneVec`, `isMinTropConvexTorus_minTropHyperplane`), the `Fin 3`
   counterexample `exists_not_isMaxTropConvex_minTropHyperplane_fin3` showing that min-tropical
   hyperplanes need not be max-tropically convex, tropical and classical convexity of open/closed
   sectors, openness/closedness, pairwise disjointness of open sectors, disjointness from the
   hyperplane, and the hyperplane-sector partition of `Set.univ`.
3. **Exact Fréchet derivatives of `tropVecDist` on open sectors**:
   local coincidence of `Finset.univ.sup'` and `Finset.univ.inf'` with single coordinate projections
   on open sectors (`sup'_sub_eq_of_mem_maxTropOpenSectorVec`,
   `inf'_sub_eq_of_mem_minTropOpenSectorVec`), exact Fréchet derivatives (`hasFDerivAt_sup'_sub`,
   `hasFDerivAt_inf'_sub`, `hasFDerivAt_tropVecDist`), and coordinatewise partial derivatives
   `hasDerivAt_tropVecDist_update`, together with a concrete `Fin 3` witness.

## Main declarations

* `PaperLib.TropicalProjective.maxTropHyperplaneVec`,
  `PaperLib.TropicalProjective.minTropHyperplaneVec`,
  `PaperLib.TropicalProjective.maxTropOpenSectorVec`,
  `PaperLib.TropicalProjective.maxTropClosedSectorVec`,
  `PaperLib.TropicalProjective.minTropOpenSectorVec`,
  `PaperLib.TropicalProjective.minTropClosedSectorVec`
* `PaperLib.TropicalProjective.maxTropHyperplane`,
  `PaperLib.TropicalProjective.minTropHyperplane`,
  `PaperLib.TropicalProjective.maxTropOpenSector`,
  `PaperLib.TropicalProjective.maxTropClosedSector`,
  `PaperLib.TropicalProjective.minTropOpenSector`,
  `PaperLib.TropicalProjective.minTropClosedSector`
* `PaperLib.TropicalProjective.isMaxTropConvex_maxTropHyperplaneVec`,
  `PaperLib.TropicalProjective.isMaxTropConvexTorus_maxTropHyperplane`,
  `PaperLib.TropicalProjective.isMinTropConvex_minTropHyperplaneVec`,
  `PaperLib.TropicalProjective.isMinTropConvexTorus_minTropHyperplane`,
  `PaperLib.TropicalProjective.exists_not_isMaxTropConvex_minTropHyperplane_fin3`
* `PaperLib.TropicalProjective.isMaxTropConvex_maxTropOpenSectorVec`,
  `PaperLib.TropicalProjective.isMaxTropConvex_maxTropClosedSectorVec`,
  `PaperLib.TropicalProjective.isMinTropConvex_minTropOpenSectorVec`,
  `PaperLib.TropicalProjective.isMinTropConvex_minTropClosedSectorVec`,
  `PaperLib.TropicalProjective.convex_maxTropOpenSectorVec`,
  `PaperLib.TropicalProjective.convex_maxTropClosedSectorVec`,
  `PaperLib.TropicalProjective.convex_minTropOpenSectorVec`,
  `PaperLib.TropicalProjective.convex_minTropClosedSectorVec`
* `PaperLib.TropicalProjective.isOpen_maxTropOpenSectorVec`,
  `PaperLib.TropicalProjective.isOpen_minTropOpenSectorVec`,
  `PaperLib.TropicalProjective.isClosed_maxTropClosedSectorVec`,
  `PaperLib.TropicalProjective.isClosed_minTropClosedSectorVec`,
  `PaperLib.TropicalProjective.isClosed_maxTropHyperplaneVec`,
  `PaperLib.TropicalProjective.isClosed_minTropHyperplaneVec`
* `PaperLib.TropicalProjective.pairwise_disjoint_maxTropOpenSector`,
  `PaperLib.TropicalProjective.pairwise_disjoint_minTropOpenSector`,
  `PaperLib.TropicalProjective.disjoint_maxTropHyperplane_maxTropOpenSector`,
  `PaperLib.TropicalProjective.disjoint_minTropHyperplane_minTropOpenSector`,
  `PaperLib.TropicalProjective.maxTropHyperplane_union_iUnion_openSector`,
  `PaperLib.TropicalProjective.minTropHyperplane_union_iUnion_openSector`,
  `PaperLib.TropicalProjective.iUnion_maxTropClosedSector`,
  `PaperLib.TropicalProjective.iUnion_minTropClosedSector`
* `PaperLib.TropicalProjective.sup'_sub_eq_of_mem_maxTropOpenSectorVec`,
  `PaperLib.TropicalProjective.inf'_sub_eq_of_mem_minTropOpenSectorVec`,
  `PaperLib.TropicalProjective.hasFDerivAt_sup'_sub`,
  `PaperLib.TropicalProjective.hasFDerivAt_inf'_sub`,
  `PaperLib.TropicalProjective.hasFDerivAt_tropVecDist`,
  `PaperLib.TropicalProjective.hasDerivAt_tropVecDist_update`

## References

* M. Develin and B. Sturmfels, *Tropical convexity*, Doc. Math. 9 (2004), 1–27.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, AMS GSM 161, 2015.
* B. Lin and R. Yoshida, *Tropical Fermat–Weber Points*,
  SIAM J. Discrete Math. 32 (2018), 1229–1245.
* M. Joswig, *Essentials of Tropical Combinatorics*, AMS GSM 219, 2021.
-/

public section

namespace PaperLib.TropicalProjective

section VectorHyperplanesAndSectors

/-- The max-tropical hyperplane with weight `ω : ι → ℝ`: all `x : ι → ℝ` where `max_k (x k + ω k)`
is attained at two distinct indices `i ≠ j`. -/
def maxTropHyperplaneVec {ι : Type*} (ω : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∃ i j : ι, i ≠ j ∧ (∀ k, x k + ω k ≤ x i + ω i) ∧ x i + ω i = x j + ω j}

/-- Definitional unfolding of `PaperLib.TropicalProjective.maxTropHyperplaneVec`. -/
theorem maxTropHyperplaneVec_def {ι : Type*} (ω : ι → ℝ) :
    maxTropHyperplaneVec ω =
      {x | ∃ i j : ι, i ≠ j ∧ (∀ k, x k + ω k ≤ x i + ω i) ∧ x i + ω i = x j + ω j} := by
  rw [maxTropHyperplaneVec]

/-- Membership characterization for `PaperLib.TropicalProjective.maxTropHyperplaneVec`. -/
@[grind =]
theorem mem_maxTropHyperplaneVec_iff {ι : Type*} (ω x : ι → ℝ) :
    x ∈ maxTropHyperplaneVec ω ↔
      ∃ i j : ι, i ≠ j ∧ (∀ k, x k + ω k ≤ x i + ω i) ∧ x i + ω i = x j + ω j := Iff.rfl

/-- Constant-shift invariance of `maxTropHyperplaneVec` in the point `x`. -/
theorem mem_maxTropHyperplaneVec_add_const {ι : Type*} (ω x : ι → ℝ) (c : ℝ) :
    (fun i ↦ x i + c) ∈ maxTropHyperplaneVec ω ↔ x ∈ maxTropHyperplaneVec ω := by
  simp only [mem_maxTropHyperplaneVec_iff]
  refine exists₂_congr fun i j ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hmax, heq⟩
    exact ⟨fun k ↦ by linarith [hmax k], by linarith⟩
  · rintro ⟨hmax, heq⟩
    exact ⟨fun k ↦ by linarith [hmax k], by linarith⟩

/-- Constant-shift invariance of `maxTropHyperplaneVec` in the weight `ω`. -/
@[simp]
theorem maxTropHyperplaneVec_add_const {ι : Type*} (ω : ι → ℝ) (c : ℝ) :
    maxTropHyperplaneVec (fun i ↦ ω i + c) = maxTropHyperplaneVec ω := by
  ext x
  simp only [mem_maxTropHyperplaneVec_iff]
  refine exists₂_congr fun i j ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hmax, heq⟩
    exact ⟨fun k ↦ by linarith [hmax k], by linarith⟩
  · rintro ⟨hmax, heq⟩
    exact ⟨fun k ↦ by linarith [hmax k], by linarith⟩

/-- `maxTropHyperplaneVec ω` depends only on `mk ω`. -/
theorem maxTropHyperplaneVec_eq_of_mk_eq {ι : Type*} {ω₀ ω₁ : ι → ℝ} (h : mk ω₀ = mk ω₁) :
    maxTropHyperplaneVec ω₀ = maxTropHyperplaneVec ω₁ := by
  obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp h
  exact maxTropHyperplaneVec_add_const ω₁ c

/-- The min-tropical hyperplane with weight `ω : ι → ℝ`: all `x : ι → ℝ` where `min_k (x k + ω k)`
is attained at two distinct indices `i ≠ j`. -/
def minTropHyperplaneVec {ι : Type*} (ω : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∃ i j : ι, i ≠ j ∧ (∀ k, x i + ω i ≤ x k + ω k) ∧ x i + ω i = x j + ω j}

/-- Definitional unfolding of `PaperLib.TropicalProjective.minTropHyperplaneVec`. -/
theorem minTropHyperplaneVec_def {ι : Type*} (ω : ι → ℝ) :
    minTropHyperplaneVec ω =
      {x | ∃ i j : ι, i ≠ j ∧ (∀ k, x i + ω i ≤ x k + ω k) ∧ x i + ω i = x j + ω j} := by
  rw [minTropHyperplaneVec]

/-- Membership characterization for `PaperLib.TropicalProjective.minTropHyperplaneVec`. -/
@[grind =]
theorem mem_minTropHyperplaneVec_iff {ι : Type*} (ω x : ι → ℝ) :
    x ∈ minTropHyperplaneVec ω ↔
      ∃ i j : ι, i ≠ j ∧ (∀ k, x i + ω i ≤ x k + ω k) ∧ x i + ω i = x j + ω j := Iff.rfl

/-- Negation duality between `minTropHyperplaneVec` and `maxTropHyperplaneVec`. -/
theorem minTropHyperplaneVec_eq_preimage_neg {ι : Type*} (ω : ι → ℝ) :
    minTropHyperplaneVec ω = Neg.neg ⁻¹' maxTropHyperplaneVec (-ω) := by
  ext x
  simp only [mem_minTropHyperplaneVec_iff, Set.mem_preimage, mem_maxTropHyperplaneVec_iff,
    Pi.neg_apply]
  refine exists₂_congr fun i j ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hmin, heq⟩
    exact ⟨fun k ↦ by linarith [hmin k], by linarith⟩
  · rintro ⟨hmax, heq⟩
    exact ⟨fun k ↦ by linarith [hmax k], by linarith⟩

/-- Constant-shift invariance of `minTropHyperplaneVec` in the point `x`. -/
theorem mem_minTropHyperplaneVec_add_const {ι : Type*} (ω x : ι → ℝ) (c : ℝ) :
    (fun i ↦ x i + c) ∈ minTropHyperplaneVec ω ↔ x ∈ minTropHyperplaneVec ω := by
  rw [minTropHyperplaneVec_eq_preimage_neg]
  have hneg : -(fun i ↦ x i + c) = fun i ↦ (-x) i + (-c) :=
    funext fun i ↦ by simp only [Pi.neg_apply]; ring
  change -(fun i ↦ x i + c) ∈ maxTropHyperplaneVec (-ω) ↔ _
  rw [hneg, mem_maxTropHyperplaneVec_add_const, ← Set.mem_preimage,
    ← minTropHyperplaneVec_eq_preimage_neg]

/-- Constant-shift invariance of `minTropHyperplaneVec` in the weight `ω`. -/
@[simp]
theorem minTropHyperplaneVec_add_const {ι : Type*} (ω : ι → ℝ) (c : ℝ) :
    minTropHyperplaneVec (fun i ↦ ω i + c) = minTropHyperplaneVec ω := by
  rw [minTropHyperplaneVec_eq_preimage_neg, minTropHyperplaneVec_eq_preimage_neg]
  have hneg : -(fun i ↦ ω i + c) = fun i ↦ (-ω) i + (-c) :=
    funext fun i ↦ by simp only [Pi.neg_apply]; ring
  rw [hneg, maxTropHyperplaneVec_add_const]

/-- `minTropHyperplaneVec ω` depends only on `mk ω`. -/
theorem minTropHyperplaneVec_eq_of_mk_eq {ι : Type*} {ω₀ ω₁ : ι → ℝ} (h : mk ω₀ = mk ω₁) :
    minTropHyperplaneVec ω₀ = minTropHyperplaneVec ω₁ := by
  obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp h
  exact minTropHyperplaneVec_add_const ω₁ c

/-- The `i`-th max-tropical open sector with weight `ω : ι → ℝ`: all `x : ι → ℝ` where `i` is
the unique strict maximizer of `ω j + x j`. -/
def maxTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) : Set (ι → ℝ) :=
  {x | ∀ j ≠ i, ω j + x j < ω i + x i}

/-- Definitional unfolding of `PaperLib.TropicalProjective.maxTropOpenSectorVec`. -/
theorem maxTropOpenSectorVec_def {ι : Type*} (ω : ι → ℝ) (i : ι) :
    maxTropOpenSectorVec ω i = {x | ∀ j ≠ i, ω j + x j < ω i + x i} := by
  rw [maxTropOpenSectorVec]

/-- Membership characterization for `PaperLib.TropicalProjective.maxTropOpenSectorVec`. -/
@[grind =]
theorem mem_maxTropOpenSectorVec_iff {ι : Type*} (ω : ι → ℝ) (i : ι) (x : ι → ℝ) :
    x ∈ maxTropOpenSectorVec ω i ↔ ∀ j ≠ i, ω j + x j < ω i + x i := Iff.rfl

/-- Constant-shift invariance of `maxTropOpenSectorVec` in the point `x`. -/
theorem mem_maxTropOpenSectorVec_add_const {ι : Type*} (ω : ι → ℝ) (i : ι) (x : ι → ℝ) (c : ℝ) :
    (fun k ↦ x k + c) ∈ maxTropOpenSectorVec ω i ↔ x ∈ maxTropOpenSectorVec ω i := by
  simp only [mem_maxTropOpenSectorVec_iff]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- Constant-shift invariance of `maxTropOpenSectorVec` in the weight `ω`. -/
@[simp]
theorem maxTropOpenSectorVec_add_const {ι : Type*} (ω : ι → ℝ) (i : ι) (c : ℝ) :
    maxTropOpenSectorVec (fun k ↦ ω k + c) i = maxTropOpenSectorVec ω i := by
  ext x
  simp only [mem_maxTropOpenSectorVec_iff]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- `maxTropOpenSectorVec ω i` depends only on `mk ω`. -/
theorem maxTropOpenSectorVec_eq_of_mk_eq {ι : Type*} {ω₀ ω₁ : ι → ℝ} (i : ι) (h : mk ω₀ = mk ω₁) :
    maxTropOpenSectorVec ω₀ i = maxTropOpenSectorVec ω₁ i := by
  obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp h
  exact maxTropOpenSectorVec_add_const ω₁ i c

/-- The `i`-th max-tropical closed sector with weight `ω : ι → ℝ`: all `x : ι → ℝ` where `i`
attains `max_j (ω j + x j)`. -/
def maxTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) : Set (ι → ℝ) :=
  {x | ∀ j ≠ i, ω j + x j ≤ ω i + x i}

/-- Definitional unfolding of `PaperLib.TropicalProjective.maxTropClosedSectorVec`. -/
theorem maxTropClosedSectorVec_def {ι : Type*} (ω : ι → ℝ) (i : ι) :
    maxTropClosedSectorVec ω i = {x | ∀ j ≠ i, ω j + x j ≤ ω i + x i} := by
  rw [maxTropClosedSectorVec]

/-- Membership characterization for `PaperLib.TropicalProjective.maxTropClosedSectorVec`. -/
@[grind =]
theorem mem_maxTropClosedSectorVec_iff {ι : Type*} (ω : ι → ℝ) (i : ι) (x : ι → ℝ) :
    x ∈ maxTropClosedSectorVec ω i ↔ ∀ j ≠ i, ω j + x j ≤ ω i + x i := Iff.rfl

/-- Constant-shift invariance of `maxTropClosedSectorVec` in the point `x`. -/
theorem mem_maxTropClosedSectorVec_add_const {ι : Type*} (ω : ι → ℝ) (i : ι) (x : ι → ℝ)
    (c : ℝ) :
    (fun k ↦ x k + c) ∈ maxTropClosedSectorVec ω i ↔ x ∈ maxTropClosedSectorVec ω i := by
  simp only [mem_maxTropClosedSectorVec_iff]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- Constant-shift invariance of `maxTropClosedSectorVec` in the weight `ω`. -/
@[simp]
theorem maxTropClosedSectorVec_add_const {ι : Type*} (ω : ι → ℝ) (i : ι) (c : ℝ) :
    maxTropClosedSectorVec (fun k ↦ ω k + c) i = maxTropClosedSectorVec ω i := by
  ext x
  simp only [mem_maxTropClosedSectorVec_iff]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- `maxTropClosedSectorVec ω i` depends only on `mk ω`. -/
theorem maxTropClosedSectorVec_eq_of_mk_eq {ι : Type*} {ω₀ ω₁ : ι → ℝ} (i : ι)
    (h : mk ω₀ = mk ω₁) :
    maxTropClosedSectorVec ω₀ i = maxTropClosedSectorVec ω₁ i := by
  obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp h
  exact maxTropClosedSectorVec_add_const ω₁ i c

/-- The `i`-th min-tropical open sector with weight `ω : ι → ℝ`: all `x : ι → ℝ` where `i` is
the unique strict minimizer of `ω j + x j`. -/
def minTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) : Set (ι → ℝ) :=
  {x | ∀ j ≠ i, ω i + x i < ω j + x j}

/-- Definitional unfolding of `PaperLib.TropicalProjective.minTropOpenSectorVec`. -/
theorem minTropOpenSectorVec_def {ι : Type*} (ω : ι → ℝ) (i : ι) :
    minTropOpenSectorVec ω i = {x | ∀ j ≠ i, ω i + x i < ω j + x j} := by
  rw [minTropOpenSectorVec]

/-- Membership characterization for `PaperLib.TropicalProjective.minTropOpenSectorVec`. -/
@[grind =]
theorem mem_minTropOpenSectorVec_iff {ι : Type*} (ω : ι → ℝ) (i : ι) (x : ι → ℝ) :
    x ∈ minTropOpenSectorVec ω i ↔ ∀ j ≠ i, ω i + x i < ω j + x j := Iff.rfl

/-- Negation duality between `minTropOpenSectorVec` and `maxTropOpenSectorVec`. -/
theorem minTropOpenSectorVec_eq_preimage_neg {ι : Type*} (ω : ι → ℝ) (i : ι) :
    minTropOpenSectorVec ω i = Neg.neg ⁻¹' maxTropOpenSectorVec (-ω) i := by
  ext x
  simp only [mem_minTropOpenSectorVec_iff, Set.mem_preimage, mem_maxTropOpenSectorVec_iff,
    Pi.neg_apply]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- Constant-shift invariance of `minTropOpenSectorVec` in the point `x`. -/
theorem mem_minTropOpenSectorVec_add_const {ι : Type*} (ω : ι → ℝ) (i : ι) (x : ι → ℝ) (c : ℝ) :
    (fun k ↦ x k + c) ∈ minTropOpenSectorVec ω i ↔ x ∈ minTropOpenSectorVec ω i := by
  simp only [mem_minTropOpenSectorVec_iff]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- Constant-shift invariance of `minTropOpenSectorVec` in the weight `ω`. -/
@[simp]
theorem minTropOpenSectorVec_add_const {ι : Type*} (ω : ι → ℝ) (i : ι) (c : ℝ) :
    minTropOpenSectorVec (fun k ↦ ω k + c) i = minTropOpenSectorVec ω i := by
  ext x
  simp only [mem_minTropOpenSectorVec_iff]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- `minTropOpenSectorVec ω i` depends only on `mk ω`. -/
theorem minTropOpenSectorVec_eq_of_mk_eq {ι : Type*} {ω₀ ω₁ : ι → ℝ} (i : ι) (h : mk ω₀ = mk ω₁) :
    minTropOpenSectorVec ω₀ i = minTropOpenSectorVec ω₁ i := by
  obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp h
  exact minTropOpenSectorVec_add_const ω₁ i c

/-- The `i`-th min-tropical closed sector with weight `ω : ι → ℝ`: all `x : ι → ℝ` where `i`
attains `min_j (ω j + x j)`. -/
def minTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) : Set (ι → ℝ) :=
  {x | ∀ j ≠ i, ω i + x i ≤ ω j + x j}

/-- Definitional unfolding of `PaperLib.TropicalProjective.minTropClosedSectorVec`. -/
theorem minTropClosedSectorVec_def {ι : Type*} (ω : ι → ℝ) (i : ι) :
    minTropClosedSectorVec ω i = {x | ∀ j ≠ i, ω i + x i ≤ ω j + x j} := by
  rw [minTropClosedSectorVec]

/-- Membership characterization for `PaperLib.TropicalProjective.minTropClosedSectorVec`. -/
@[grind =]
theorem mem_minTropClosedSectorVec_iff {ι : Type*} (ω : ι → ℝ) (i : ι) (x : ι → ℝ) :
    x ∈ minTropClosedSectorVec ω i ↔ ∀ j ≠ i, ω i + x i ≤ ω j + x j := Iff.rfl

/-- Negation duality between `minTropClosedSectorVec` and `maxTropClosedSectorVec`. -/
theorem minTropClosedSectorVec_eq_preimage_neg {ι : Type*} (ω : ι → ℝ) (i : ι) :
    minTropClosedSectorVec ω i = Neg.neg ⁻¹' maxTropClosedSectorVec (-ω) i := by
  ext x
  simp only [mem_minTropClosedSectorVec_iff, Set.mem_preimage, mem_maxTropClosedSectorVec_iff,
    Pi.neg_apply]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- Constant-shift invariance of `minTropClosedSectorVec` in the point `x`. -/
theorem mem_minTropClosedSectorVec_add_const {ι : Type*} (ω : ι → ℝ) (i : ι) (x : ι → ℝ)
    (c : ℝ) :
    (fun k ↦ x k + c) ∈ minTropClosedSectorVec ω i ↔ x ∈ minTropClosedSectorVec ω i := by
  simp only [mem_minTropClosedSectorVec_iff]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- Constant-shift invariance of `minTropClosedSectorVec` in the weight `ω`. -/
@[simp]
theorem minTropClosedSectorVec_add_const {ι : Type*} (ω : ι → ℝ) (i : ι) (c : ℝ) :
    minTropClosedSectorVec (fun k ↦ ω k + c) i = minTropClosedSectorVec ω i := by
  ext x
  simp only [mem_minTropClosedSectorVec_iff]
  exact forall₂_congr fun j _ ↦ by constructor <;> intro h <;> linarith

/-- `minTropClosedSectorVec ω i` depends only on `mk ω`. -/
theorem minTropClosedSectorVec_eq_of_mk_eq {ι : Type*} {ω₀ ω₁ : ι → ℝ} (i : ι)
    (h : mk ω₀ = mk ω₁) :
    minTropClosedSectorVec ω₀ i = minTropClosedSectorVec ω₁ i := by
  obtain ⟨c, rfl⟩ := mk_eq_mk_iff.mp h
  exact minTropClosedSectorVec_add_const ω₁ i c

end VectorHyperplanesAndSectors

section TorusHyperplanesAndSectors

private lemma mk_mem_quotSet_iff {ι : Type*} (P : (ι → ℝ) → (ι → ℝ) → Prop)
    (hshift_x : ∀ ω x c, P ω (fun i ↦ x i + c) ↔ P ω x)
    (hshift_ω : ∀ ω x c, P (fun i ↦ ω i + c) x ↔ P ω x)
    (ω₀ x₀ : ι → ℝ) :
    (∃ ω₁ x₁ : ι → ℝ, mk ω₁ = mk ω₀ ∧ mk x₁ = mk x₀ ∧ P ω₁ x₁) ↔ P ω₀ x₀ := by
  constructor
  · rintro ⟨ω₁, x₁, hω, hx, hP⟩
    obtain ⟨c₁, rfl⟩ := mk_eq_mk_iff.mp hω
    obtain ⟨c₂, rfl⟩ := mk_eq_mk_iff.mp hx
    exact (hshift_ω ω₀ x₀ c₁).mp ((hshift_x (fun i ↦ ω₀ i + c₁) x₀ c₂).mp hP)
  · exact fun hP ↦ ⟨ω₀, x₀, rfl, rfl, hP⟩

private lemma quotSet_mk_eq_image {ι : Type*} (S : (ι → ℝ) → Set (ι → ℝ))
    (hmem : ∀ ω₀ x₀, mk x₀ ∈ {x | ∃ ω₁ x₁, mk ω₁ = mk ω₀ ∧ mk x₁ = x ∧ x₁ ∈ S ω₁} ↔ x₀ ∈ S ω₀)
    (ω₀ : ι → ℝ) :
    {x | ∃ ω₁ x₁, mk ω₁ = mk ω₀ ∧ mk x₁ = x ∧ x₁ ∈ S ω₁} = mk '' S ω₀ := by
  ext x
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  constructor
  · intro hx
    exact ⟨x₀, (hmem ω₀ x₀).mp hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨ω₀, y, rfl, hyx, hy⟩

/-- The max-tropical hyperplane with weight `ω` in `TropicalProjectiveTorus ι`. -/
def maxTropHyperplane {ι : Type*} (ω : TropicalProjectiveTorus ι) :
    Set (TropicalProjectiveTorus ι) :=
  {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ maxTropHyperplaneVec ω₀}

/-- Definitional unfolding of `PaperLib.TropicalProjective.maxTropHyperplane`. -/
theorem maxTropHyperplane_def {ι : Type*} (ω : TropicalProjectiveTorus ι) :
    maxTropHyperplane ω =
      {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ maxTropHyperplaneVec ω₀} := by
  rw [maxTropHyperplane]

/-- Membership characterization for `maxTropHyperplane (mk ω₀)` at `mk x₀`. -/
@[simp, grind =]
theorem mk_mem_maxTropHyperplane_iff {ι : Type*} (ω₀ x₀ : ι → ℝ) :
    mk x₀ ∈ maxTropHyperplane (mk ω₀) ↔ x₀ ∈ maxTropHyperplaneVec ω₀ :=
  mk_mem_quotSet_iff (fun ω x ↦ x ∈ maxTropHyperplaneVec ω)
    (fun ω x c ↦ mem_maxTropHyperplaneVec_add_const ω x c)
    (fun ω x c ↦ by rw [maxTropHyperplaneVec_add_const]) ω₀ x₀

/-- Preimage of `maxTropHyperplane (mk ω₀)` under `mk`. -/
theorem preimage_mk_maxTropHyperplane {ι : Type*} (ω₀ : ι → ℝ) :
    mk ⁻¹' maxTropHyperplane (mk ω₀) = maxTropHyperplaneVec ω₀ := by
  ext x; exact mk_mem_maxTropHyperplane_iff ω₀ x

/-- Image characterization of `maxTropHyperplane (mk ω₀)`. -/
theorem maxTropHyperplane_mk {ι : Type*} (ω₀ : ι → ℝ) :
    maxTropHyperplane (mk ω₀) = mk '' maxTropHyperplaneVec ω₀ :=
  quotSet_mk_eq_image maxTropHyperplaneVec mk_mem_maxTropHyperplane_iff ω₀

/-- The min-tropical hyperplane with weight `ω` in `TropicalProjectiveTorus ι`. -/
def minTropHyperplane {ι : Type*} (ω : TropicalProjectiveTorus ι) :
    Set (TropicalProjectiveTorus ι) :=
  {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ minTropHyperplaneVec ω₀}

/-- Definitional unfolding of `PaperLib.TropicalProjective.minTropHyperplane`. -/
theorem minTropHyperplane_def {ι : Type*} (ω : TropicalProjectiveTorus ι) :
    minTropHyperplane ω =
      {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ minTropHyperplaneVec ω₀} := by
  rw [minTropHyperplane]

/-- Membership characterization for `minTropHyperplane (mk ω₀)` at `mk x₀`. -/
@[simp, grind =]
theorem mk_mem_minTropHyperplane_iff {ι : Type*} (ω₀ x₀ : ι → ℝ) :
    mk x₀ ∈ minTropHyperplane (mk ω₀) ↔ x₀ ∈ minTropHyperplaneVec ω₀ :=
  mk_mem_quotSet_iff (fun ω x ↦ x ∈ minTropHyperplaneVec ω)
    (fun ω x c ↦ mem_minTropHyperplaneVec_add_const ω x c)
    (fun ω x c ↦ by rw [minTropHyperplaneVec_add_const]) ω₀ x₀

/-- Preimage of `minTropHyperplane (mk ω₀)` under `mk`. -/
theorem preimage_mk_minTropHyperplane {ι : Type*} (ω₀ : ι → ℝ) :
    mk ⁻¹' minTropHyperplane (mk ω₀) = minTropHyperplaneVec ω₀ := by
  ext x; exact mk_mem_minTropHyperplane_iff ω₀ x

/-- Image characterization of `minTropHyperplane (mk ω₀)`. -/
theorem minTropHyperplane_mk {ι : Type*} (ω₀ : ι → ℝ) :
    minTropHyperplane (mk ω₀) = mk '' minTropHyperplaneVec ω₀ :=
  quotSet_mk_eq_image minTropHyperplaneVec mk_mem_minTropHyperplane_iff ω₀

/-- The `i`-th max-tropical open sector with weight `ω` in `TropicalProjectiveTorus ι`. -/
def maxTropOpenSector {ι : Type*} (ω : TropicalProjectiveTorus ι) (i : ι) :
    Set (TropicalProjectiveTorus ι) :=
  {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ maxTropOpenSectorVec ω₀ i}

/-- Definitional unfolding of `PaperLib.TropicalProjective.maxTropOpenSector`. -/
theorem maxTropOpenSector_def {ι : Type*} (ω : TropicalProjectiveTorus ι) (i : ι) :
    maxTropOpenSector ω i =
      {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ maxTropOpenSectorVec ω₀ i} := by
  rw [maxTropOpenSector]

/-- Membership characterization for `maxTropOpenSector (mk ω₀) i` at `mk x₀`. -/
@[simp, grind =]
theorem mk_mem_maxTropOpenSector_iff {ι : Type*} (ω₀ : ι → ℝ) (i : ι) (x₀ : ι → ℝ) :
    mk x₀ ∈ maxTropOpenSector (mk ω₀) i ↔ x₀ ∈ maxTropOpenSectorVec ω₀ i :=
  mk_mem_quotSet_iff (fun ω x ↦ x ∈ maxTropOpenSectorVec ω i)
    (fun ω x c ↦ mem_maxTropOpenSectorVec_add_const ω i x c)
    (fun ω x c ↦ by rw [maxTropOpenSectorVec_add_const]) ω₀ x₀

/-- Preimage of `maxTropOpenSector (mk ω₀) i` under `mk`. -/
theorem preimage_mk_maxTropOpenSector {ι : Type*} (ω₀ : ι → ℝ) (i : ι) :
    mk ⁻¹' maxTropOpenSector (mk ω₀) i = maxTropOpenSectorVec ω₀ i := by
  ext x; exact mk_mem_maxTropOpenSector_iff ω₀ i x

/-- Image characterization of `maxTropOpenSector (mk ω₀) i`. -/
theorem maxTropOpenSector_mk {ι : Type*} (ω₀ : ι → ℝ) (i : ι) :
    maxTropOpenSector (mk ω₀) i = mk '' maxTropOpenSectorVec ω₀ i :=
  quotSet_mk_eq_image (fun ω ↦ maxTropOpenSectorVec ω i)
    (fun ω x ↦ mk_mem_maxTropOpenSector_iff ω i x) ω₀

/-- The `i`-th max-tropical closed sector with weight `ω` in `TropicalProjectiveTorus ι`. -/
def maxTropClosedSector {ι : Type*} (ω : TropicalProjectiveTorus ι) (i : ι) :
    Set (TropicalProjectiveTorus ι) :=
  {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ maxTropClosedSectorVec ω₀ i}

/-- Definitional unfolding of `PaperLib.TropicalProjective.maxTropClosedSector`. -/
theorem maxTropClosedSector_def {ι : Type*} (ω : TropicalProjectiveTorus ι) (i : ι) :
    maxTropClosedSector ω i =
      {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ maxTropClosedSectorVec ω₀ i} := by
  rw [maxTropClosedSector]

/-- Membership characterization for `maxTropClosedSector (mk ω₀) i` at `mk x₀`. -/
@[simp, grind =]
theorem mk_mem_maxTropClosedSector_iff {ι : Type*} (ω₀ : ι → ℝ) (i : ι) (x₀ : ι → ℝ) :
    mk x₀ ∈ maxTropClosedSector (mk ω₀) i ↔ x₀ ∈ maxTropClosedSectorVec ω₀ i :=
  mk_mem_quotSet_iff (fun ω x ↦ x ∈ maxTropClosedSectorVec ω i)
    (fun ω x c ↦ mem_maxTropClosedSectorVec_add_const ω i x c)
    (fun ω x c ↦ by rw [maxTropClosedSectorVec_add_const]) ω₀ x₀

/-- Preimage of `maxTropClosedSector (mk ω₀) i` under `mk`. -/
theorem preimage_mk_maxTropClosedSector {ι : Type*} (ω₀ : ι → ℝ) (i : ι) :
    mk ⁻¹' maxTropClosedSector (mk ω₀) i = maxTropClosedSectorVec ω₀ i := by
  ext x; exact mk_mem_maxTropClosedSector_iff ω₀ i x

/-- Image characterization of `maxTropClosedSector (mk ω₀) i`. -/
theorem maxTropClosedSector_mk {ι : Type*} (ω₀ : ι → ℝ) (i : ι) :
    maxTropClosedSector (mk ω₀) i = mk '' maxTropClosedSectorVec ω₀ i :=
  quotSet_mk_eq_image (fun ω ↦ maxTropClosedSectorVec ω i)
    (fun ω x ↦ mk_mem_maxTropClosedSector_iff ω i x) ω₀

/-- The `i`-th min-tropical open sector with weight `ω` in `TropicalProjectiveTorus ι`. -/
def minTropOpenSector {ι : Type*} (ω : TropicalProjectiveTorus ι) (i : ι) :
    Set (TropicalProjectiveTorus ι) :=
  {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ minTropOpenSectorVec ω₀ i}

/-- Definitional unfolding of `PaperLib.TropicalProjective.minTropOpenSector`. -/
theorem minTropOpenSector_def {ι : Type*} (ω : TropicalProjectiveTorus ι) (i : ι) :
    minTropOpenSector ω i =
      {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ minTropOpenSectorVec ω₀ i} := by
  rw [minTropOpenSector]

/-- Membership characterization for `minTropOpenSector (mk ω₀) i` at `mk x₀`. -/
@[simp, grind =]
theorem mk_mem_minTropOpenSector_iff {ι : Type*} (ω₀ : ι → ℝ) (i : ι) (x₀ : ι → ℝ) :
    mk x₀ ∈ minTropOpenSector (mk ω₀) i ↔ x₀ ∈ minTropOpenSectorVec ω₀ i :=
  mk_mem_quotSet_iff (fun ω x ↦ x ∈ minTropOpenSectorVec ω i)
    (fun ω x c ↦ mem_minTropOpenSectorVec_add_const ω i x c)
    (fun ω x c ↦ by rw [minTropOpenSectorVec_add_const]) ω₀ x₀

/-- Preimage of `minTropOpenSector (mk ω₀) i` under `mk`. -/
theorem preimage_mk_minTropOpenSector {ι : Type*} (ω₀ : ι → ℝ) (i : ι) :
    mk ⁻¹' minTropOpenSector (mk ω₀) i = minTropOpenSectorVec ω₀ i := by
  ext x; exact mk_mem_minTropOpenSector_iff ω₀ i x

/-- Image characterization of `minTropOpenSector (mk ω₀) i`. -/
theorem minTropOpenSector_mk {ι : Type*} (ω₀ : ι → ℝ) (i : ι) :
    minTropOpenSector (mk ω₀) i = mk '' minTropOpenSectorVec ω₀ i :=
  quotSet_mk_eq_image (fun ω ↦ minTropOpenSectorVec ω i)
    (fun ω x ↦ mk_mem_minTropOpenSector_iff ω i x) ω₀

/-- The `i`-th min-tropical closed sector with weight `ω` in `TropicalProjectiveTorus ι`. -/
def minTropClosedSector {ι : Type*} (ω : TropicalProjectiveTorus ι) (i : ι) :
    Set (TropicalProjectiveTorus ι) :=
  {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ minTropClosedSectorVec ω₀ i}

/-- Definitional unfolding of `PaperLib.TropicalProjective.minTropClosedSector`. -/
theorem minTropClosedSector_def {ι : Type*} (ω : TropicalProjectiveTorus ι) (i : ι) :
    minTropClosedSector ω i =
      {x | ∃ ω₀ x₀ : ι → ℝ, mk ω₀ = ω ∧ mk x₀ = x ∧ x₀ ∈ minTropClosedSectorVec ω₀ i} := by
  rw [minTropClosedSector]

/-- Membership characterization for `minTropClosedSector (mk ω₀) i` at `mk x₀`. -/
@[simp, grind =]
theorem mk_mem_minTropClosedSector_iff {ι : Type*} (ω₀ : ι → ℝ) (i : ι) (x₀ : ι → ℝ) :
    mk x₀ ∈ minTropClosedSector (mk ω₀) i ↔ x₀ ∈ minTropClosedSectorVec ω₀ i :=
  mk_mem_quotSet_iff (fun ω x ↦ x ∈ minTropClosedSectorVec ω i)
    (fun ω x c ↦ mem_minTropClosedSectorVec_add_const ω i x c)
    (fun ω x c ↦ by rw [minTropClosedSectorVec_add_const]) ω₀ x₀

/-- Preimage of `minTropClosedSector (mk ω₀) i` under `mk`. -/
theorem preimage_mk_minTropClosedSector {ι : Type*} (ω₀ : ι → ℝ) (i : ι) :
    mk ⁻¹' minTropClosedSector (mk ω₀) i = minTropClosedSectorVec ω₀ i := by
  ext x; exact mk_mem_minTropClosedSector_iff ω₀ i x

/-- Image characterization of `minTropClosedSector (mk ω₀) i`. -/
theorem minTropClosedSector_mk {ι : Type*} (ω₀ : ι → ℝ) (i : ι) :
    minTropClosedSector (mk ω₀) i = mk '' minTropClosedSectorVec ω₀ i :=
  quotSet_mk_eq_image (fun ω ↦ minTropClosedSectorVec ω i)
    (fun ω x ↦ mk_mem_minTropClosedSector_iff ω i x) ω₀

end TorusHyperplanesAndSectors

section ConvexityTopologyAndPartition

section HyperplaneConvexity

/-- Every max-tropical hyperplane `maxTropHyperplaneVec ω` is max-tropically convex. -/
theorem isMaxTropConvex_maxTropHyperplaneVec {ι : Type*} (ω : ι → ℝ) :
    IsMaxTropConvex (maxTropHyperplaneVec ω) := by
  rw [isMaxTropConvex_def]
  intro x y hx hy a b
  rw [mem_maxTropHyperplaneVec_iff] at hx hy ⊢
  obtain ⟨i₁, j₁, hij₁, hmax₁, heq₁⟩ := hx
  obtain ⟨i₂, j₂, hij₂, hmax₂, heq₂⟩ := hy
  rcases le_total (a + (x i₁ + ω i₁)) (b + (y i₂ + ω i₂)) with hcmp | hcmp
  · refine ⟨i₂, j₂, hij₂, fun k ↦ ?_, ?_⟩
    · simp only [tropAdd_apply, tropSmul_apply]
      have h1 : a + x k + ω k ≤ b + y i₂ + ω i₂ := by linarith [hmax₁ k]
      have h2 : b + y k + ω k ≤ b + y i₂ + ω i₂ := by linarith [hmax₂ k]
      have hhi : max (a + x i₂) (b + y i₂) + ω i₂ = b + y i₂ + ω i₂ := by
        have hle : a + x i₂ ≤ b + y i₂ := by linarith [hmax₁ i₂]
        rw [max_eq_right hle]
      rw [hhi, ← max_add_add_right]
      exact max_le h1 h2
    · simp only [tropAdd_apply, tropSmul_apply]
      have hle₁ : a + x i₂ ≤ b + y i₂ := by linarith [hmax₁ i₂]
      have hle₂ : a + x j₂ ≤ b + y j₂ := by linarith [hmax₁ j₂, heq₂]
      rw [max_eq_right hle₁, max_eq_right hle₂]
      linarith
  · refine ⟨i₁, j₁, hij₁, fun k ↦ ?_, ?_⟩
    · simp only [tropAdd_apply, tropSmul_apply]
      have h1 : a + x k + ω k ≤ a + x i₁ + ω i₁ := by linarith [hmax₁ k]
      have h2 : b + y k + ω k ≤ a + x i₁ + ω i₁ := by linarith [hmax₂ k]
      have hhi : max (a + x i₁) (b + y i₁) + ω i₁ = a + x i₁ + ω i₁ := by
        have hle : b + y i₁ ≤ a + x i₁ := by linarith [hmax₂ i₁]
        rw [max_eq_left hle]
      rw [hhi, ← max_add_add_right]
      exact max_le h1 h2
    · simp only [tropAdd_apply, tropSmul_apply]
      have hle₁ : b + y i₁ ≤ a + x i₁ := by linarith [hmax₂ i₁]
      have hle₂ : b + y j₁ ≤ a + x j₁ := by linarith [hmax₂ j₁, heq₁]
      rw [max_eq_left hle₁, max_eq_left hle₂]
      linarith

/-- Every max-tropical hyperplane `maxTropHyperplane ω` in `TropicalProjectiveTorus ι` is
max-tropically convex. -/
theorem isMaxTropConvexTorus_maxTropHyperplane {ι : Type*} (ω : TropicalProjectiveTorus ι) :
    IsMaxTropConvexTorus (maxTropHyperplane ω) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [isMaxTropConvexTorus_def, preimage_mk_maxTropHyperplane]
  exact isMaxTropConvex_maxTropHyperplaneVec ω₀

private lemma isMinTropConvex_preimage_neg {ι : Type*} {T : Set (ι → ℝ)}
    (hT : IsMaxTropConvex T) : IsMinTropConvex (Neg.neg ⁻¹' T) := by
  rw [isMinTropConvex_iff_isMaxTropConvex_neg]
  have heq : Neg.neg ⁻¹' (Neg.neg ⁻¹' T) = T := by ext x; simp
  rwa [heq]

/-- Every min-tropical hyperplane `minTropHyperplaneVec ω` is min-tropically convex. -/
theorem isMinTropConvex_minTropHyperplaneVec {ι : Type*} (ω : ι → ℝ) :
    IsMinTropConvex (minTropHyperplaneVec ω) := by
  rw [minTropHyperplaneVec_eq_preimage_neg]
  exact isMinTropConvex_preimage_neg (isMaxTropConvex_maxTropHyperplaneVec (-ω))

/-- Every min-tropical hyperplane `minTropHyperplane ω` in `TropicalProjectiveTorus ι` is
min-tropically convex. -/
theorem isMinTropConvexTorus_minTropHyperplane {ι : Type*} (ω : TropicalProjectiveTorus ι) :
    IsMinTropConvexTorus (minTropHyperplane ω) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [isMinTropConvexTorus_def, preimage_mk_minTropHyperplane]
  exact isMinTropConvex_minTropHyperplaneVec ω₀

/-- Negative witness on `Fin 3`: the min-tropical hyperplane `minTropHyperplane 0` is not
max-tropically convex, witnessed by `x = ![0, 0, 1]`, `y = ![2, 0, 0]`, and
`0 ⊙ x ⊕ 0 ⊙ y = ![2, 0, 1]`. -/
theorem exists_not_isMaxTropConvex_minTropHyperplane_fin3 :
    ¬ IsMaxTropConvexTorus (minTropHyperplane (0 : TropicalProjectiveTorus (Fin 3))) := by
  intro hconv
  rw [← mk_zero (Fin 3), isMaxTropConvexTorus_def, preimage_mk_minTropHyperplane,
    isMaxTropConvex_def] at hconv
  let x : Fin 3 → ℝ := ![0, 0, 1]
  let y : Fin 3 → ℝ := ![2, 0, 0]
  have hx : x ∈ minTropHyperplaneVec (0 : Fin 3 → ℝ) := by
    refine ⟨0, 1, Fin.zero_ne_one, fun k ↦ ?_, by norm_num [x]⟩
    fin_cases k <;> norm_num [x]
  have hy : y ∈ minTropHyperplaneVec (0 : Fin 3 → ℝ) := by
    refine ⟨1, 2, by simp, fun k ↦ ?_, by norm_num [y]⟩
    fin_cases k <;> norm_num [y]
  have hz := hconv hx hy 0 0
  rw [mem_minTropHyperplaneVec_iff] at hz
  obtain ⟨i, j, hij, hmin, heq⟩ := hz
  have hi1 : tropAdd (tropSmul 0 x) (tropSmul 0 y) i + 0 ≤
      tropAdd (tropSmul 0 x) (tropSmul 0 y) 1 + 0 := hmin 1
  have hi_eq : i = 1 := by
    fin_cases i
    · simp [tropAdd_apply, x, y] at hi1; norm_num at hi1
    · rfl
    · simp [tropAdd_apply, x, y] at hi1; norm_num at hi1
  have hj_eq : j = 1 := by
    subst hi_eq
    fin_cases j
    · simp [tropAdd_apply, x, y] at heq
    · rfl
    · simp [tropAdd_apply, x, y] at heq
  exact hij (hi_eq.trans hj_eq.symm)

end HyperplaneConvexity

section SectorConvexity

/-- Every max-tropical open sector `maxTropOpenSectorVec ω i` is max-tropically convex. -/
theorem isMaxTropConvex_maxTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    IsMaxTropConvex (maxTropOpenSectorVec ω i) := by
  rw [isMaxTropConvex_def]
  intro x y hx hy a b
  rw [mem_maxTropOpenSectorVec_iff] at hx hy ⊢
  intro j hj
  simp only [tropAdd_apply, tropSmul_apply]
  have hx' : a + (ω j + x j) < a + (ω i + x i) := by linarith [hx j hj]
  have hy' : b + (ω j + y j) < b + (ω i + y i) := by linarith [hy j hj]
  calc ω j + max (a + x j) (b + y j)
      = max (a + (ω j + x j)) (b + (ω j + y j)) := by rw [add_max]; congr 1 <;> ring
    _ < max (a + (ω i + x i)) (b + (ω i + y i)) := max_lt_max hx' hy'
    _ = ω i + max (a + x i) (b + y i) := by rw [add_max]; congr 1 <;> ring

/-- Every max-tropical closed sector `maxTropClosedSectorVec ω i` is max-tropically convex. -/
theorem isMaxTropConvex_maxTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    IsMaxTropConvex (maxTropClosedSectorVec ω i) := by
  rw [isMaxTropConvex_def]
  intro x y hx hy a b
  rw [mem_maxTropClosedSectorVec_iff] at hx hy ⊢
  intro j hj
  simp only [tropAdd_apply, tropSmul_apply]
  have hx' : a + (ω j + x j) ≤ a + (ω i + x i) := by linarith [hx j hj]
  have hy' : b + (ω j + y j) ≤ b + (ω i + y i) := by linarith [hy j hj]
  calc ω j + max (a + x j) (b + y j)
      = max (a + (ω j + x j)) (b + (ω j + y j)) := by rw [add_max]; congr 1 <;> ring
    _ ≤ max (a + (ω i + x i)) (b + (ω i + y i)) := max_le_max hx' hy'
    _ = ω i + max (a + x i) (b + y i) := by rw [add_max]; congr 1 <;> ring

/-- Every min-tropical open sector `minTropOpenSectorVec ω i` is min-tropically convex. -/
theorem isMinTropConvex_minTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    IsMinTropConvex (minTropOpenSectorVec ω i) := by
  rw [minTropOpenSectorVec_eq_preimage_neg]
  exact isMinTropConvex_preimage_neg (isMaxTropConvex_maxTropOpenSectorVec (-ω) i)

/-- Every min-tropical closed sector `minTropClosedSectorVec ω i` is min-tropically convex. -/
theorem isMinTropConvex_minTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    IsMinTropConvex (minTropClosedSectorVec ω i) := by
  rw [minTropClosedSectorVec_eq_preimage_neg]
  exact isMinTropConvex_preimage_neg (isMaxTropConvex_maxTropClosedSectorVec (-ω) i)

/-- Every max-tropical open sector in `TropicalProjectiveTorus ι` is max-tropically convex. -/
theorem isMaxTropConvexTorus_maxTropOpenSector {ι : Type*} (ω : TropicalProjectiveTorus ι)
    (i : ι) : IsMaxTropConvexTorus (maxTropOpenSector ω i) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [isMaxTropConvexTorus_def, preimage_mk_maxTropOpenSector]
  exact isMaxTropConvex_maxTropOpenSectorVec ω₀ i

/-- Every max-tropical closed sector in `TropicalProjectiveTorus ι` is max-tropically convex. -/
theorem isMaxTropConvexTorus_maxTropClosedSector {ι : Type*} (ω : TropicalProjectiveTorus ι)
    (i : ι) : IsMaxTropConvexTorus (maxTropClosedSector ω i) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [isMaxTropConvexTorus_def, preimage_mk_maxTropClosedSector]
  exact isMaxTropConvex_maxTropClosedSectorVec ω₀ i

/-- Every min-tropical open sector in `TropicalProjectiveTorus ι` is min-tropically convex. -/
theorem isMinTropConvexTorus_minTropOpenSector {ι : Type*} (ω : TropicalProjectiveTorus ι)
    (i : ι) : IsMinTropConvexTorus (minTropOpenSector ω i) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [isMinTropConvexTorus_def, preimage_mk_minTropOpenSector]
  exact isMinTropConvex_minTropOpenSectorVec ω₀ i

/-- Every min-tropical closed sector in `TropicalProjectiveTorus ι` is min-tropically convex. -/
theorem isMinTropConvexTorus_minTropClosedSector {ι : Type*} (ω : TropicalProjectiveTorus ι)
    (i : ι) : IsMinTropConvexTorus (minTropClosedSector ω i) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [isMinTropConvexTorus_def, preimage_mk_minTropClosedSector]
  exact isMinTropConvex_minTropClosedSectorVec ω₀ i

private lemma convex_add_lt_add {ι : Type*} (a b : ℝ) (j i : ι) :
    Convex ℝ {x : ι → ℝ | a + x j < b + x i} := by
  intro x hx y hy c d hc hd hcd
  dsimp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  by_cases hc0 : c = 0
  · subst hc0
    have hd1 : d = 1 := by linarith
    subst hd1
    simpa using hy
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 : c * (a + x j) < c * (b + x i) := mul_lt_mul_of_pos_left hx hcpos
    have h2 : d * (a + y j) ≤ d * (b + y i) := mul_le_mul_of_nonneg_left hy.le hd
    have hcomb : (c + d) * a + (c * x j + d * y j) < (c + d) * b + (c * x i + d * y i) := by
      linarith
    rwa [hcd, one_mul, one_mul] at hcomb

private lemma convex_add_le_add {ι : Type*} (a b : ℝ) (j i : ι) :
    Convex ℝ {x : ι → ℝ | a + x j ≤ b + x i} := by
  intro x hx y hy c d hc hd hcd
  dsimp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have h1 : c * (a + x j) ≤ c * (b + x i) := mul_le_mul_of_nonneg_left hx hc
  have h2 : d * (a + y j) ≤ d * (b + y i) := mul_le_mul_of_nonneg_left hy hd
  have hcomb : (c + d) * a + (c * x j + d * y j) ≤ (c + d) * b + (c * x i + d * y i) := by
    linarith
  rwa [hcd, one_mul, one_mul] at hcomb

/-- Every max-tropical open sector `maxTropOpenSectorVec ω i` is classically convex. -/
theorem convex_maxTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    Convex ℝ (maxTropOpenSectorVec ω i) := by
  have heq : maxTropOpenSectorVec ω i =
      ⋂ (j : ι) (_ : j ≠ i), {x : ι → ℝ | ω j + x j < ω i + x i} := by
    ext x; simp [mem_maxTropOpenSectorVec_iff]
  rw [heq]
  exact convex_iInter fun j ↦ convex_iInter fun _ ↦ convex_add_lt_add (ω j) (ω i) j i

/-- Every max-tropical closed sector `maxTropClosedSectorVec ω i` is classically convex. -/
theorem convex_maxTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    Convex ℝ (maxTropClosedSectorVec ω i) := by
  have heq : maxTropClosedSectorVec ω i =
      ⋂ (j : ι) (_ : j ≠ i), {x : ι → ℝ | ω j + x j ≤ ω i + x i} := by
    ext x; simp [mem_maxTropClosedSectorVec_iff]
  rw [heq]
  exact convex_iInter fun j ↦ convex_iInter fun _ ↦ convex_add_le_add (ω j) (ω i) j i

/-- Every min-tropical open sector `minTropOpenSectorVec ω i` is classically convex. -/
theorem convex_minTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    Convex ℝ (minTropOpenSectorVec ω i) := by
  have heq : minTropOpenSectorVec ω i =
      ⋂ (j : ι) (_ : j ≠ i), {x : ι → ℝ | ω i + x i < ω j + x j} := by
    ext x; simp [mem_minTropOpenSectorVec_iff]
  rw [heq]
  exact convex_iInter fun j ↦ convex_iInter fun _ ↦ convex_add_lt_add (ω i) (ω j) i j

/-- Every min-tropical closed sector `minTropClosedSectorVec ω i` is classically convex. -/
theorem convex_minTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    Convex ℝ (minTropClosedSectorVec ω i) := by
  have heq : minTropClosedSectorVec ω i =
      ⋂ (j : ι) (_ : j ≠ i), {x : ι → ℝ | ω i + x i ≤ ω j + x j} := by
    ext x; simp [mem_minTropClosedSectorVec_iff]
  rw [heq]
  exact convex_iInter fun j ↦ convex_iInter fun _ ↦ convex_add_le_add (ω i) (ω j) i j

end SectorConvexity

section TopologyAndWalls

/-- Every max-tropical open sector is contained in the corresponding closed sector. -/
theorem maxTropOpenSectorVec_subset_maxTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    maxTropOpenSectorVec ω i ⊆ maxTropClosedSectorVec ω i :=
  fun _ hx j hj ↦ (hx j hj).le

/-- Every min-tropical open sector is contained in the corresponding closed sector. -/
theorem minTropOpenSectorVec_subset_minTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    minTropOpenSectorVec ω i ⊆ minTropClosedSectorVec ω i :=
  fun _ hx j hj ↦ (hx j hj).le

/-- The max-tropical hyperplane equals the union of pairwise intersections of distinct max-tropical
closed sectors. -/
theorem maxTropHyperplaneVec_eq_iUnion_inter_closedSectorVec {ι : Type*} (ω : ι → ℝ) :
    maxTropHyperplaneVec ω =
      ⋃ p : {p : ι × ι // p.1 ≠ p.2},
        maxTropClosedSectorVec ω p.1.1 ∩ maxTropClosedSectorVec ω p.1.2 := by
  ext x
  simp only [mem_maxTropHyperplaneVec_iff, Set.mem_iUnion, Set.mem_inter_iff,
    mem_maxTropClosedSectorVec_iff, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨i, j, hij, hmax, heq⟩
    exact ⟨i, j, hij, fun k _ ↦ by linarith [hmax k], fun k _ ↦ by linarith [hmax k]⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    have h1 : x j + ω j ≤ x i + ω i := by linarith [hi j hij.symm]
    have h2 : x i + ω i ≤ x j + ω j := by linarith [hj i hij]
    refine ⟨i, j, hij, fun k ↦ ?_, le_antisymm h2 h1⟩
    by_cases hki : k = i
    · subst hki; exact le_rfl
    · linarith [hi k hki]

/-- The min-tropical hyperplane equals the union of pairwise intersections of distinct min-tropical
closed sectors. -/
theorem minTropHyperplaneVec_eq_iUnion_inter_closedSectorVec {ι : Type*} (ω : ι → ℝ) :
    minTropHyperplaneVec ω =
      ⋃ p : {p : ι × ι // p.1 ≠ p.2},
        minTropClosedSectorVec ω p.1.1 ∩ minTropClosedSectorVec ω p.1.2 := by
  ext x
  simp only [mem_minTropHyperplaneVec_iff, Set.mem_iUnion, Set.mem_inter_iff,
    mem_minTropClosedSectorVec_iff, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨i, j, hij, hmin, heq⟩
    exact ⟨i, j, hij, fun k _ ↦ by linarith [hmin k], fun k _ ↦ by linarith [hmin k]⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    have h1 : x i + ω i ≤ x j + ω j := by linarith [hi j hij.symm]
    have h2 : x j + ω j ≤ x i + ω i := by linarith [hj i hij]
    refine ⟨i, j, hij, fun k ↦ ?_, le_antisymm h1 h2⟩
    by_cases hki : k = i
    · subst hki; exact le_rfl
    · linarith [hi k hki]

/-- Every max-tropical open sector `maxTropOpenSectorVec ω i` is open when `ι` is finite. -/
theorem isOpen_maxTropOpenSectorVec {ι : Type*} [Finite ι] (ω : ι → ℝ) (i : ι) :
    IsOpen (maxTropOpenSectorVec ω i) := by
  have heq : maxTropOpenSectorVec ω i =
      ⋂ j : {j : ι // j ≠ i}, {x : ι → ℝ | ω j.1 + x j.1 < ω i + x i} := by
    ext x; simp [mem_maxTropOpenSectorVec_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt
    (continuous_const.add (continuous_apply j.1)) (continuous_const.add (continuous_apply i))

/-- Every min-tropical open sector `minTropOpenSectorVec ω i` is open when `ι` is finite. -/
theorem isOpen_minTropOpenSectorVec {ι : Type*} [Finite ι] (ω : ι → ℝ) (i : ι) :
    IsOpen (minTropOpenSectorVec ω i) := by
  rw [minTropOpenSectorVec_eq_preimage_neg]
  exact (isOpen_maxTropOpenSectorVec (-ω) i).preimage continuous_neg

/-- Every max-tropical closed sector `maxTropClosedSectorVec ω i` is closed. -/
theorem isClosed_maxTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    IsClosed (maxTropClosedSectorVec ω i) := by
  have heq : maxTropClosedSectorVec ω i =
      ⋂ (j : ι) (_ : j ≠ i), {x : ι → ℝ | ω j + x j ≤ ω i + x i} := by
    ext x; simp [mem_maxTropClosedSectorVec_iff]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_le
    (continuous_const.add (continuous_apply j)) (continuous_const.add (continuous_apply i))

/-- Every min-tropical closed sector `minTropClosedSectorVec ω i` is closed. -/
theorem isClosed_minTropClosedSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    IsClosed (minTropClosedSectorVec ω i) := by
  rw [minTropClosedSectorVec_eq_preimage_neg]
  exact (isClosed_maxTropClosedSectorVec (-ω) i).preimage continuous_neg

/-- Every max-tropical hyperplane `maxTropHyperplaneVec ω` is closed when `ι` is finite. -/
theorem isClosed_maxTropHyperplaneVec {ι : Type*} [Finite ι] (ω : ι → ℝ) :
    IsClosed (maxTropHyperplaneVec ω) := by
  rw [maxTropHyperplaneVec_eq_iUnion_inter_closedSectorVec]
  exact isClosed_iUnion_of_finite fun p ↦
    (isClosed_maxTropClosedSectorVec ω p.1.1).inter (isClosed_maxTropClosedSectorVec ω p.1.2)

/-- Every min-tropical hyperplane `minTropHyperplaneVec ω` is closed when `ι` is finite. -/
theorem isClosed_minTropHyperplaneVec {ι : Type*} [Finite ι] (ω : ι → ℝ) :
    IsClosed (minTropHyperplaneVec ω) := by
  rw [minTropHyperplaneVec_eq_preimage_neg]
  exact (isClosed_maxTropHyperplaneVec (-ω)).preimage continuous_neg

end TopologyAndWalls

section DisjointnessAndPartition

/-- Distinct max-tropical open sectors in `ι → ℝ` are disjoint. -/
theorem disjoint_maxTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    Disjoint (maxTropOpenSectorVec ω i) (maxTropOpenSectorVec ω j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have h1 := hxi j hij.symm
  have h2 := hxj i hij
  linarith

/-- Pairwise disjointness of max-tropical open sectors in `ι → ℝ`. -/
theorem pairwise_disjoint_maxTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) :
    Pairwise (Function.onFun Disjoint (maxTropOpenSectorVec ω)) :=
  fun _ _ hij ↦ disjoint_maxTropOpenSectorVec ω hij

/-- Distinct min-tropical open sectors in `ι → ℝ` are disjoint. -/
theorem disjoint_minTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    Disjoint (minTropOpenSectorVec ω i) (minTropOpenSectorVec ω j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have h1 := hxi j hij.symm
  have h2 := hxj i hij
  linarith

/-- Pairwise disjointness of min-tropical open sectors in `ι → ℝ`. -/
theorem pairwise_disjoint_minTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) :
    Pairwise (Function.onFun Disjoint (minTropOpenSectorVec ω)) :=
  fun _ _ hij ↦ disjoint_minTropOpenSectorVec ω hij

/-- A max-tropical hyperplane is disjoint from every max-tropical open sector in `ι → ℝ`. -/
theorem disjoint_maxTropHyperplaneVec_maxTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    Disjoint (maxTropHyperplaneVec ω) (maxTropOpenSectorVec ω i) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, b, hab, hmax, heq⟩ hsec
  by_cases hai : a = i
  · subst hai
    have hbi : b ≠ a := hab.symm
    have hlt := hsec b hbi
    linarith
  · have hlt := hsec a hai
    linarith [hmax i]

/-- A min-tropical hyperplane is disjoint from every min-tropical open sector in `ι → ℝ`. -/
theorem disjoint_minTropHyperplaneVec_minTropOpenSectorVec {ι : Type*} (ω : ι → ℝ) (i : ι) :
    Disjoint (minTropHyperplaneVec ω) (minTropOpenSectorVec ω i) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, b, hab, hmin, heq⟩ hsec
  by_cases hai : a = i
  · subst hai
    have hbi : b ≠ a := hab.symm
    have hlt := hsec b hbi
    linarith
  · have hlt := hsec a hai
    linarith [hmin i]

/-- Partition of `ι → ℝ` into the max-tropical hyperplane and the open max-tropical sectors. -/
theorem maxTropHyperplaneVec_union_iUnion_openSectorVec {ι : Type*} [Finite ι] [Nonempty ι]
    (ω : ι → ℝ) :
    maxTropHyperplaneVec ω ∪ (⋃ i, maxTropOpenSectorVec ω i) = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Finite.exists_max (fun k ↦ x k + ω k)
  by_cases hsec : ∀ j ≠ i, ω j + x j < ω i + x i
  · exact Or.inr ⟨i, hsec⟩
  · push Not at hsec
    obtain ⟨j, hji, hle⟩ := hsec
    refine Or.inl ⟨i, j, hji.symm, hi, le_antisymm ?_ (hi j)⟩
    linarith

/-- Partition of `ι → ℝ` into the min-tropical hyperplane and the open min-tropical sectors. -/
theorem minTropHyperplaneVec_union_iUnion_openSectorVec {ι : Type*} [Finite ι] [Nonempty ι]
    (ω : ι → ℝ) :
    minTropHyperplaneVec ω ∪ (⋃ i, minTropOpenSectorVec ω i) = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Finite.exists_min (fun k ↦ x k + ω k)
  by_cases hsec : ∀ j ≠ i, ω i + x i < ω j + x j
  · exact Or.inr ⟨i, hsec⟩
  · push Not at hsec
    obtain ⟨j, hji, hle⟩ := hsec
    refine Or.inl ⟨i, j, hji.symm, hi, le_antisymm (hi j) ?_⟩
    linarith

/-- The max-tropical closed sectors cover `ι → ℝ`. -/
theorem iUnion_maxTropClosedSectorVec {ι : Type*} [Finite ι] [Nonempty ι] (ω : ι → ℝ) :
    (⋃ i, maxTropClosedSectorVec ω i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_maxTropClosedSectorVec_iff, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Finite.exists_max (fun k ↦ x k + ω k)
  exact ⟨i, fun j _ ↦ by linarith [hi j]⟩

/-- The min-tropical closed sectors cover `ι → ℝ`. -/
theorem iUnion_minTropClosedSectorVec {ι : Type*} [Finite ι] [Nonempty ι] (ω : ι → ℝ) :
    (⋃ i, minTropClosedSectorVec ω i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_minTropClosedSectorVec_iff, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Finite.exists_min (fun k ↦ x k + ω k)
  exact ⟨i, fun j _ ↦ by linarith [hi j]⟩

/-- Distinct max-tropical open sectors in `TropicalProjectiveTorus ι` are disjoint. -/
theorem disjoint_maxTropOpenSector {ι : Type*} (ω : TropicalProjectiveTorus ι) {i j : ι}
    (hij : i ≠ j) :
    Disjoint (maxTropOpenSector ω i) (maxTropOpenSector ω j) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  rw [mk_mem_maxTropOpenSector_iff] at hxi hxj
  exact Set.disjoint_left.mp (disjoint_maxTropOpenSectorVec ω₀ hij) hxi hxj

/-- Pairwise disjointness of max-tropical open sectors in `TropicalProjectiveTorus ι`. -/
theorem pairwise_disjoint_maxTropOpenSector {ι : Type*} (ω : TropicalProjectiveTorus ι) :
    Pairwise (Function.onFun Disjoint (maxTropOpenSector ω)) :=
  fun _ _ hij ↦ disjoint_maxTropOpenSector ω hij

/-- Distinct min-tropical open sectors in `TropicalProjectiveTorus ι` are disjoint. -/
theorem disjoint_minTropOpenSector {ι : Type*} (ω : TropicalProjectiveTorus ι) {i j : ι}
    (hij : i ≠ j) :
    Disjoint (minTropOpenSector ω i) (minTropOpenSector ω j) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  rw [mk_mem_minTropOpenSector_iff] at hxi hxj
  exact Set.disjoint_left.mp (disjoint_minTropOpenSectorVec ω₀ hij) hxi hxj

/-- Pairwise disjointness of min-tropical open sectors in `TropicalProjectiveTorus ι`. -/
theorem pairwise_disjoint_minTropOpenSector {ι : Type*} (ω : TropicalProjectiveTorus ι) :
    Pairwise (Function.onFun Disjoint (minTropOpenSector ω)) :=
  fun _ _ hij ↦ disjoint_minTropOpenSector ω hij

/-- A max-tropical hyperplane is disjoint from every max-tropical open sector in
`TropicalProjectiveTorus ι`. -/
theorem disjoint_maxTropHyperplane_maxTropOpenSector {ι : Type*}
    (ω : TropicalProjectiveTorus ι) (i : ι) :
    Disjoint (maxTropHyperplane ω) (maxTropOpenSector ω i) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [Set.disjoint_left]
  intro x hxh hxs
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  rw [mk_mem_maxTropHyperplane_iff] at hxh
  rw [mk_mem_maxTropOpenSector_iff] at hxs
  exact Set.disjoint_left.mp (disjoint_maxTropHyperplaneVec_maxTropOpenSectorVec ω₀ i) hxh hxs

/-- A min-tropical hyperplane is disjoint from every min-tropical open sector in
`TropicalProjectiveTorus ι`. -/
theorem disjoint_minTropHyperplane_minTropOpenSector {ι : Type*}
    (ω : TropicalProjectiveTorus ι) (i : ι) :
    Disjoint (minTropHyperplane ω) (minTropOpenSector ω i) := by
  refine ω.induction_on fun ω₀ ↦ ?_
  rw [Set.disjoint_left]
  intro x hxh hxs
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  rw [mk_mem_minTropHyperplane_iff] at hxh
  rw [mk_mem_minTropOpenSector_iff] at hxs
  exact Set.disjoint_left.mp (disjoint_minTropHyperplaneVec_minTropOpenSectorVec ω₀ i) hxh hxs

/-- Partition of `TropicalProjectiveTorus ι` into the max-tropical hyperplane and the open
max-tropical sectors. -/
theorem maxTropHyperplane_union_iUnion_openSector {ι : Type*} [Finite ι] [Nonempty ι]
    (ω : TropicalProjectiveTorus ι) :
    maxTropHyperplane ω ∪ (⋃ i, maxTropOpenSector ω i) = Set.univ := by
  refine ω.induction_on fun ω₀ ↦ ?_
  ext x
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  simp only [Set.mem_union, Set.mem_iUnion, mk_mem_maxTropHyperplane_iff,
    mk_mem_maxTropOpenSector_iff, Set.mem_univ, iff_true]
  have hmem := Set.eq_univ_iff_forall.mp (maxTropHyperplaneVec_union_iUnion_openSectorVec ω₀) x₀
  simpa only [Set.mem_union, Set.mem_iUnion] using hmem

/-- Partition of `TropicalProjectiveTorus ι` into the min-tropical hyperplane and the open
min-tropical sectors. -/
theorem minTropHyperplane_union_iUnion_openSector {ι : Type*} [Finite ι] [Nonempty ι]
    (ω : TropicalProjectiveTorus ι) :
    minTropHyperplane ω ∪ (⋃ i, minTropOpenSector ω i) = Set.univ := by
  refine ω.induction_on fun ω₀ ↦ ?_
  ext x
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  simp only [Set.mem_union, Set.mem_iUnion, mk_mem_minTropHyperplane_iff,
    mk_mem_minTropOpenSector_iff, Set.mem_univ, iff_true]
  have hmem := Set.eq_univ_iff_forall.mp (minTropHyperplaneVec_union_iUnion_openSectorVec ω₀) x₀
  simpa only [Set.mem_union, Set.mem_iUnion] using hmem

/-- The max-tropical closed sectors cover `TropicalProjectiveTorus ι`. -/
theorem iUnion_maxTropClosedSector {ι : Type*} [Finite ι] [Nonempty ι]
    (ω : TropicalProjectiveTorus ι) :
    (⋃ i, maxTropClosedSector ω i) = Set.univ := by
  refine ω.induction_on fun ω₀ ↦ ?_
  ext x
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  simp only [Set.mem_iUnion, mk_mem_maxTropClosedSector_iff, Set.mem_univ, iff_true]
  have hmem := Set.eq_univ_iff_forall.mp (iUnion_maxTropClosedSectorVec ω₀) x₀
  simpa only [Set.mem_iUnion] using hmem

/-- The min-tropical closed sectors cover `TropicalProjectiveTorus ι`. -/
theorem iUnion_minTropClosedSector {ι : Type*} [Finite ι] [Nonempty ι]
    (ω : TropicalProjectiveTorus ι) :
    (⋃ i, minTropClosedSector ω i) = Set.univ := by
  refine ω.induction_on fun ω₀ ↦ ?_
  ext x
  obtain ⟨x₀, rfl⟩ := mk_surjective ι x
  simp only [Set.mem_iUnion, mk_mem_minTropClosedSector_iff, Set.mem_univ, iff_true]
  have hmem := Set.eq_univ_iff_forall.mp (iUnion_minTropClosedSectorVec ω₀) x₀
  simpa only [Set.mem_iUnion] using hmem

end DisjointnessAndPartition

end ConvexityTopologyAndPartition

section FrechetDerivatives

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- On the closed max-tropical sector `maxTropClosedSectorVec (-p) t`, the coordinate supremum
`max_j (y j - p j)` equals `y t - p t`. -/
theorem sup'_sub_eq_of_mem_maxTropClosedSectorVec {p y : ι → ℝ} {t : ι}
    (hy : y ∈ maxTropClosedSectorVec (-p) t) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j - p j) = y t - p t := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    by_cases hjt : j = t
    · subst hjt; exact le_rfl
    · have hle := hy j hjt
      simp only [Pi.neg_apply] at hle
      linarith
  · exact Finset.le_sup' (fun j ↦ y j - p j) (Finset.mem_univ t)

/-- On the open max-tropical sector `maxTropOpenSectorVec (-p) t`, the coordinate supremum
`max_j (y j - p j)` equals `y t - p t`. -/
theorem sup'_sub_eq_of_mem_maxTropOpenSectorVec {p y : ι → ℝ} {t : ι}
    (hy : y ∈ maxTropOpenSectorVec (-p) t) :
    Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j - p j) = y t - p t :=
  sup'_sub_eq_of_mem_maxTropClosedSectorVec
    (maxTropOpenSectorVec_subset_maxTropClosedSectorVec (-p) t hy)

/-- On the closed min-tropical sector `minTropClosedSectorVec (-p) t'`, the coordinate infimum
`min_j (y j - p j)` equals `y t' - p t'`. -/
theorem inf'_sub_eq_of_mem_minTropClosedSectorVec {p y : ι → ℝ} {t' : ι}
    (hy : y ∈ minTropClosedSectorVec (-p) t') :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j - p j) = y t' - p t' := by
  apply le_antisymm
  · exact Finset.inf'_le (fun j ↦ y j - p j) (Finset.mem_univ t')
  · refine Finset.le_inf' _ _ fun j _ ↦ ?_
    by_cases hjt : j = t'
    · subst hjt; exact le_rfl
    · have hle := hy j hjt
      simp only [Pi.neg_apply] at hle
      linarith

/-- On the open min-tropical sector `minTropOpenSectorVec (-p) t'`, the coordinate infimum
`min_j (y j - p j)` equals `y t' - p t'`. -/
theorem inf'_sub_eq_of_mem_minTropOpenSectorVec {p y : ι → ℝ} {t' : ι}
    (hy : y ∈ minTropOpenSectorVec (-p) t') :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j - p j) = y t' - p t' :=
  inf'_sub_eq_of_mem_minTropClosedSectorVec
    (minTropOpenSectorVec_subset_minTropClosedSectorVec (-p) t' hy)

/-- Exact formula for `tropVecDist p x` when `x` lies in `maxTropOpenSectorVec (-p) t` and
`minTropOpenSectorVec (-p) t'`. -/
theorem tropVecDist_eq_of_mem_openSectors {p x : ι → ℝ} {t t' : ι}
    (ht : x ∈ maxTropOpenSectorVec (-p) t) (ht' : x ∈ minTropOpenSectorVec (-p) t') :
    tropVecDist p x = (x t - p t) - (x t' - p t') := by
  rw [tropVecDist_comm, tropVecDist_def, sup'_sub_eq_of_mem_maxTropOpenSectorVec ht,
    inf'_sub_eq_of_mem_minTropOpenSectorVec ht']

/-- Exact Fréchet derivative of `y ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j - p j)`
on the open max-tropical sector `maxTropOpenSectorVec (-p) t`. -/
theorem hasFDerivAt_sup'_sub {p x : ι → ℝ} {t : ι} (hx : x ∈ maxTropOpenSectorVec (-p) t) :
    HasFDerivAt (fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j - p j))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t) x := by
  have hlin : HasFDerivAt (fun y : ι → ℝ ↦ y t - p t)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t).hasFDerivAt.sub_const (p t)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_maxTropOpenSectorVec (-p) t).mem_nhds hx] with y hy
  exact sup'_sub_eq_of_mem_maxTropOpenSectorVec hy

/-- Exact Fréchet derivative of `y ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j - p j)`
on the open min-tropical sector `minTropOpenSectorVec (-p) t'`. -/
theorem hasFDerivAt_inf'_sub {p x : ι → ℝ} {t' : ι} (hx : x ∈ minTropOpenSectorVec (-p) t') :
    HasFDerivAt (fun y ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j - p j))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t') x := by
  have hlin : HasFDerivAt (fun y : ι → ℝ ↦ y t' - p t')
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t') x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t').hasFDerivAt.sub_const (p t')
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_minTropOpenSectorVec (-p) t').mem_nhds hx] with y hy
  exact inf'_sub_eq_of_mem_minTropOpenSectorVec hy

/-- Exact Fréchet derivative of `y ↦ tropVecDist p y` at `x` lying in both the open max-tropical
sector `maxTropOpenSectorVec (-p) t` and the open min-tropical sector
`minTropOpenSectorVec (-p) t'`. -/
theorem hasFDerivAt_tropVecDist {p x : ι → ℝ} {t t' : ι}
    (ht : x ∈ maxTropOpenSectorVec (-p) t) (ht' : x ∈ minTropOpenSectorVec (-p) t') :
    HasFDerivAt (fun y ↦ tropVecDist p y)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t') x := by
  have heq : (fun y ↦ tropVecDist p y) =
      fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j - p j) -
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j - p j) :=
    funext fun y ↦ by rw [tropVecDist_comm, tropVecDist_def]
  rw [heq]
  exact (hasFDerivAt_sup'_sub ht).sub (hasFDerivAt_inf'_sub ht')

/-- Exact coordinatewise partial derivative of `tropVecDist p` at `x` along coordinate `l'` when
`x ∈ maxTropOpenSectorVec (-p) t` and `x ∈ minTropOpenSectorVec (-p) t'`. -/
theorem hasDerivAt_tropVecDist_update [DecidableEq ι] {p x : ι → ℝ} {t t' : ι}
    (ht : x ∈ maxTropOpenSectorVec (-p) t) (ht' : x ∈ minTropOpenSectorVec (-p) t')
    (l' : ι) :
    HasDerivAt (fun s : ℝ ↦ tropVecDist p (Function.update x l' s))
      ((if l' = t then (1 : ℝ) else 0) - (if l' = t' then (1 : ℝ) else 0)) (x l') := by
  have hupd : HasDerivAt (Function.update x l') (Pi.single l' (1 : ℝ)) (x l') := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hjl : j = l'
    · subst hjl
      simpa using hasDerivAt_id' (x j)
    · simpa [hjl] using hasDerivAt_const (x l') (x j)
  have hcomp := (hasFDerivAt_tropVecDist ht ht').comp_hasDerivAt_of_eq (x l') hupd
    (Function.update_eq_self l' x).symm
  have hderiv :
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) t')
        (Pi.single l' (1 : ℝ)) =
        (if l' = t then (1 : ℝ) else 0) - (if l' = t' then (1 : ℝ) else 0) := by
    simp [Pi.single_apply, eq_comm]
  simpa [Function.comp_def, hderiv] using hcomp

end FrechetDerivatives

section Witnesses

/-- Concrete `Fin 3` witness verifying non-vacuity of the open-sector Fréchet and partial
derivative formulas for `p = ![0, 0, 0]` and `x = ![3, 1, 0]` (`t = 0`, `t' = 2`). -/
private theorem hasFDerivAt_tropVecDist_witness_fin3 :
    let p : Fin 3 → ℝ := ![0, 0, 0]
    let x : Fin 3 → ℝ := ![3, 1, 0]
    HasFDerivAt (fun y ↦ tropVecDist p y)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) x ∧
    HasDerivAt (fun s : ℝ ↦ tropVecDist p (Function.update x 0 s)) 1 (x 0) ∧
    HasDerivAt (fun s : ℝ ↦ tropVecDist p (Function.update x 1 s)) 0 (x 1) ∧
    HasDerivAt (fun s : ℝ ↦ tropVecDist p (Function.update x 2 s)) (-1) (x 2) := by
  intro p x
  have ht : x ∈ maxTropOpenSectorVec (-p) 0 := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · norm_num [p, x]
    · norm_num [p, x]
  have ht' : x ∈ minTropOpenSectorVec (-p) 2 := by
    intro j hj
    fin_cases j
    · norm_num [p, x]
    · norm_num [p, x]
    · exact absurd rfl hj
  refine ⟨hasFDerivAt_tropVecDist ht ht', ?_, ?_, ?_⟩
  · simpa using hasDerivAt_tropVecDist_update ht ht' 0
  · simpa using hasDerivAt_tropVecDist_update ht ht' 1
  · simpa using hasDerivAt_tropVecDist_update ht ht' 2

end Witnesses

end PaperLib.TropicalProjective
