/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Barrier Bound Repulsion and Uniform Slack Positivity in Filter Line-Search Methods

Abstract trajectory-level persistence of strict primal bound positivity for interior-point filter
line-search methods with feasibility restoration. Given a family of positive bound-distance
sequences `u : ℕ → ι → ℝ`, an infeasibility measure `θ : ℕ → ℝ` converging to zero, a restoration
iteration set `ℛ : Set ℕ`, and a fraction-to-the-boundary parameter `τ ∈ (0, 1)`, this module
establishes a uniform positive lower bound `εu > 0` across all iterations `k : ℕ` and coordinates
`i : ι` on any finite index type `ι` whenever three structural properties hold:

1. **Regular-step fraction-to-the-boundary** (`PaperLib.Optimization.HasFractionToBoundary`): on
   every non-restoration step `k ∉ ℛ`, `(1 - τ) * u k i ≤ u (k + 1) i`.
2. **Active-bound barrier repulsion** (`PaperLib.Optimization.HasActiveBoundRepulsion`): for every
   subset `S : Set ι` of nearly active coordinates and every inactive lower bound `δl > 0`,
   sufficiently small infeasibility `θ k ≤ δθ` and active slacks `u k i ≤ δs` (`i ∈ S`) with
   inactive slacks `δl ≤ u k i` (`i ∉ S`) force every `i ∈ S` to be nondecreasing
   (`u k i ≤ u (k + 1) i`) on regular steps `k ∉ ℛ`.
3. **Safeguarded restoration floor** (`PaperLib.Optimization.HasSafeguardedRestorationFloor`): for
   sufficiently small infeasibility `θ k ≤ δθ`, every restoration step `k ∈ ℛ` satisfies
   `min (u k i) ((1 - τ) * δu) ≤ u (k + 1) i` for a threshold `δu > 0`.

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Optimization.HasFractionToBoundary`: regular-step fraction-to-the-boundary condition
  `(1 - τ) * u k i ≤ u (k + 1) i` for `k ∉ ℛ`.
* `PaperLib.Optimization.HasActiveBoundRepulsion`: partitioned active-bound barrier repulsion
  condition outside `ℛ` relative to `θ`.
* `PaperLib.Optimization.HasSafeguardedRestorationFloor`: safeguarded restoration floor
  `min (u k i) ((1 - τ) * δu) ≤ u (k + 1) i` on restoration steps `k ∈ ℛ`.

## Main results

* `PaperLib.Optimization.HasFractionToBoundary.le_succ`,
  `PaperLib.Optimization.HasFractionToBoundary.mono_restoration`,
  `PaperLib.Optimization.HasFractionToBoundary.mono_param`,
  `PaperLib.Optimization.HasFractionToBoundary.comp_index`,
  `PaperLib.Optimization.hasFractionToBoundary_equiv_iff`,
  `PaperLib.Optimization.HasFractionToBoundary.shift`,
  `PaperLib.Optimization.hasFractionToBoundary_univ`,
  `PaperLib.Optimization.HasFractionToBoundary.of_nondecreasing`:
  projection, monotonicity, reindexing, shift invariance, and sufficient criteria for
  `HasFractionToBoundary`.
* `PaperLib.Optimization.HasActiveBoundRepulsion.mono_restoration`,
  `PaperLib.Optimization.HasActiveBoundRepulsion.mono_infeasibility`,
  `PaperLib.Optimization.HasActiveBoundRepulsion.equiv`,
  `PaperLib.Optimization.hasActiveBoundRepulsion_equiv_iff`,
  `PaperLib.Optimization.HasActiveBoundRepulsion.shift`,
  `PaperLib.Optimization.hasActiveBoundRepulsion_univ`,
  `PaperLib.Optimization.hasActiveBoundRepulsion_of_coord_repulsion`:
  monotonicity, equivalence/shift invariance, and coordinatewise threshold criterion for
  `HasActiveBoundRepulsion`.
* `PaperLib.Optimization.hasSafeguardedRestorationFloor_of_fractionToBoundary`,
  `PaperLib.Optimization.hasSafeguardedRestorationFloor_empty`,
  `PaperLib.Optimization.HasSafeguardedRestorationFloor.anti_restoration`,
  `PaperLib.Optimization.HasSafeguardedRestorationFloor.mono_infeasibility`,
  `PaperLib.Optimization.HasSafeguardedRestorationFloor.mono_param`,
  `PaperLib.Optimization.HasSafeguardedRestorationFloor.comp_index`,
  `PaperLib.Optimization.hasSafeguardedRestorationFloor_equiv_iff`,
  `PaperLib.Optimization.HasSafeguardedRestorationFloor.shift`:
  derivation of the safeguarded restoration floor from local restoration repulsion plus a
  restoration fraction-to-the-boundary rule, and structural APIs.
* `PaperLib.Optimization.exists_pos_lower_bound_of_activeBoundRepulsion`,
  `PaperLib.Optimization.exists_pos_lower_bound_of_activeBoundRepulsion_empty`,
  `PaperLib.Optimization.exists_inv_upper_bound_of_activeBoundRepulsion`:
  uniform positive lower bound `εu > 0` on `u k i` and dual inverse-slack upper bound
  `(u k i)⁻¹ ≤ M` across all iterations and coordinates on finite index types.
* `PaperLib.Optimization.exists_unbounded_close_to_zero_without_restoration_floor`,
  `PaperLib.Optimization.exists_unbounded_close_to_zero_without_activeBoundRepulsion`,
  `PaperLib.Optimization.exists_unbounded_close_to_zero_infinite_index`:
  sharpness counterexamples showing the necessity of the safeguarded restoration floor, active-bound
  repulsion, and index finiteness hypotheses.

## Implementation notes

Persistence of positive bound distances across restoration phases requires not merely that
already-small slacks `u k i ≤ δu` are nondecreasing on `k ∈ ℛ`, but also that slacks starting above
`δu` cannot jump arbitrarily close to zero in a single restoration phase.
`PaperLib.Optimization.HasSafeguardedRestorationFloor` captures the exact safeguarded floor
`min (u k i) ((1 - τ) * δu) ≤ u (k + 1) i`, which follows from combining local restoration
repulsion with a restoration fraction-to-the-boundary rule
(`PaperLib.Optimization.hasSafeguardedRestorationFloor_of_fractionToBoundary`) and is shown
indispensable by `PaperLib.Optimization.exists_unbounded_close_to_zero_without_restoration_floor`.

## References

* A. Wächter and L. T. Biegler, *Line Search Filter Methods for Nonlinear Programming: Motivation
  and Global Convergence*, SIAM J. Optim. **16** (2005), no. 1, 1–31 (Section 4.3, Lemma 11 and
  Theorem 3).
* A. Wächter and L. T. Biegler, *On the implementation of an interior-point filter line-search
  algorithm for large-scale nonlinear programming*, Math. Program. **106** (2006), no. 1, 25–57,
  `doi:10.1007/s10107-004-0559-y`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer Series in Operations
  Research and Financial Engineering, Springer, New York, 2006, `doi:10.1007/978-0-387-40065-5`.

## Tags

filter line search, interior-point method, barrier method, fraction to the boundary,
bound repulsion
-/

public section

namespace PaperLib.Optimization

/-! ### Barrier fraction-to-the-boundary, repulsion, and restoration predicates -/

section Predicates

/-- Regular-step fraction-to-the-boundary rule for a family of bound-distance sequences
`u : ℕ → ι → ℝ` outside a restoration index set `ℛ : Set ℕ` with parameter `τ : ℝ`: on every
non-restoration iteration `k ∉ ℛ`, each component satisfies `(1 - τ) * u k i ≤ u (k + 1) i`. -/
@[expose]
def HasFractionToBoundary {ι : Type*} (u : ℕ → ι → ℝ) (ℛ : Set ℕ) (τ : ℝ) : Prop :=
  ∀ k ∉ ℛ, ∀ i, (1 - τ) * u k i ≤ u (k + 1) i

/-- Definitional unfolding of `HasFractionToBoundary`. -/
theorem hasFractionToBoundary_def {ι : Type*} (u : ℕ → ι → ℝ) (ℛ : Set ℕ) (τ : ℝ) :
    HasFractionToBoundary u ℛ τ = ∀ k ∉ ℛ, ∀ i, (1 - τ) * u k i ≤ u (k + 1) i :=
  rfl

/-- Equivalence characterization of `HasFractionToBoundary`. -/
theorem hasFractionToBoundary_iff {ι : Type*} {u : ℕ → ι → ℝ} {ℛ : Set ℕ} {τ : ℝ} :
    HasFractionToBoundary u ℛ τ ↔ ∀ k ∉ ℛ, ∀ i, (1 - τ) * u k i ≤ u (k + 1) i :=
  Iff.rfl

/-- Applying `HasFractionToBoundary` at a regular iteration `k ∉ ℛ` and coordinate `i`. -/
theorem HasFractionToBoundary.le_succ {ι : Type*} {u : ℕ → ι → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (h : HasFractionToBoundary u ℛ τ) {k : ℕ} (hk : k ∉ ℛ) (i : ι) :
    (1 - τ) * u k i ≤ u (k + 1) i :=
  h k hk i

/-- When all steps are restoration steps (`ℛ = Set.univ`), `HasFractionToBoundary` holds
vacuously. -/
@[simp]
theorem hasFractionToBoundary_univ {ι : Type*} (u : ℕ → ι → ℝ) (τ : ℝ) :
    HasFractionToBoundary u Set.univ τ :=
  fun _ hk ↦ False.elim (hk (Set.mem_univ _))

/-- Any nondecreasing nonnegative sequence outside `ℛ` satisfies `HasFractionToBoundary` for every
parameter `τ ≥ 0`. -/
theorem HasFractionToBoundary.of_nondecreasing {ι : Type*} {u : ℕ → ι → ℝ} {ℛ : Set ℕ}
    {τ : ℝ} (hu : ∀ k ∉ ℛ, ∀ i, 0 ≤ u k i) (hτ : 0 ≤ τ)
    (hmono : ∀ k ∉ ℛ, ∀ i, u k i ≤ u (k + 1) i) :
    HasFractionToBoundary u ℛ τ := by
  intro k hk i
  have hle : (1 - τ) * u k i ≤ u k i := by nlinarith [hu k hk i]
  exact hle.trans (hmono k hk i)

/-- Enlarging the restoration set preserves `HasFractionToBoundary`. -/
theorem HasFractionToBoundary.mono_restoration {ι : Type*} {u : ℕ → ι → ℝ}
    {ℛ₁ ℛ₂ : Set ℕ} {τ : ℝ} (hsub : ℛ₁ ⊆ ℛ₂) (h : HasFractionToBoundary u ℛ₁ τ) :
    HasFractionToBoundary u ℛ₂ τ :=
  fun k hk i ↦ h k (fun hk₁ ↦ hk (hsub hk₁)) i

/-- Increasing the fraction parameter `τ` on nonnegative iterates weakens `(1 - τ) * u k i` and
therefore preserves `HasFractionToBoundary`. -/
theorem HasFractionToBoundary.mono_param {ι : Type*} {u : ℕ → ι → ℝ} {ℛ : Set ℕ}
    {τ₁ τ₂ : ℝ} (hu : ∀ k ∉ ℛ, ∀ i, 0 ≤ u k i) (hτ : τ₁ ≤ τ₂)
    (h : HasFractionToBoundary u ℛ τ₁) :
    HasFractionToBoundary u ℛ τ₂ := by
  intro k hk i
  have hle : (1 - τ₂) * u k i ≤ (1 - τ₁) * u k i :=
    mul_le_mul_of_nonneg_right (by linarith) (hu k hk i)
  exact hle.trans (h k hk i)

/-- Precomposing the coordinate index with any map preserves `HasFractionToBoundary`. -/
theorem HasFractionToBoundary.comp_index {ι ι' : Type*} {u : ℕ → ι → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (f : ι' → ι) (h : HasFractionToBoundary u ℛ τ) :
    HasFractionToBoundary (fun k j ↦ u k (f j)) ℛ τ :=
  fun k hk j ↦ h k hk (f j)

/-- Reindexing coordinates along an equivalence preserves `HasFractionToBoundary`. -/
theorem hasFractionToBoundary_equiv_iff {ι ι' : Type*} (e : ι' ≃ ι)
    {u : ℕ → ι → ℝ} {ℛ : Set ℕ} {τ : ℝ} :
    HasFractionToBoundary (fun k j ↦ u k (e j)) ℛ τ ↔ HasFractionToBoundary u ℛ τ :=
  ⟨fun h k hk i ↦ by simpa only [Equiv.apply_symm_apply] using h k hk (e.symm i),
    HasFractionToBoundary.comp_index e⟩

/-- Time-shifting an iterate sequence and restoration set by `N : ℕ` preserves
`HasFractionToBoundary`. -/
theorem HasFractionToBoundary.shift {ι : Type*} {u : ℕ → ι → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (N : ℕ) (h : HasFractionToBoundary u ℛ τ) :
    HasFractionToBoundary (fun k ↦ u (k + N)) {k | k + N ∈ ℛ} τ := by
  intro k hk i
  simpa only [Nat.add_right_comm] using h (k + N) hk i

/-- Active-bound barrier repulsion away from zero outside a restoration index set `ℛ : Set ℕ`
relative to an infeasibility sequence `θ : ℕ → ℝ`: for every candidate active index subset
`S : Set ι` and every inactive lower bound `δl > 0`, there exist thresholds `δs > 0` and `δθ > 0`
such that on any regular step `k ∉ ℛ` with `θ k ≤ δθ`, `u k i ≤ δs` for all `i ∈ S`, and
`δl ≤ u k i` for all `i ∉ S`, every coordinate `i ∈ S` satisfies `u k i ≤ u (k + 1) i`. -/
@[expose]
def HasActiveBoundRepulsion {ι : Type*} (u : ℕ → ι → ℝ) (θ : ℕ → ℝ) (ℛ : Set ℕ) : Prop :=
  ∀ (S : Set ι) {δl : ℝ}, 0 < δl → ∃ δs > 0, ∃ δθ > 0,
    ∀ k ∉ ℛ, θ k ≤ δθ →
      (∀ i ∈ S, u k i ≤ δs) → (∀ i ∉ S, δl ≤ u k i) → ∀ i ∈ S, u k i ≤ u (k + 1) i

/-- Definitional unfolding of `HasActiveBoundRepulsion`. -/
theorem hasActiveBoundRepulsion_def {ι : Type*} (u : ℕ → ι → ℝ) (θ : ℕ → ℝ) (ℛ : Set ℕ) :
    HasActiveBoundRepulsion u θ ℛ =
      ∀ (S : Set ι) {δl : ℝ}, 0 < δl → ∃ δs > 0, ∃ δθ > 0,
        ∀ k ∉ ℛ, θ k ≤ δθ →
          (∀ i ∈ S, u k i ≤ δs) → (∀ i ∉ S, δl ≤ u k i) → ∀ i ∈ S, u k i ≤ u (k + 1) i :=
  rfl

/-- Equivalence characterization of `HasActiveBoundRepulsion`. -/
theorem hasActiveBoundRepulsion_iff {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} :
    HasActiveBoundRepulsion u θ ℛ ↔
      ∀ (S : Set ι) {δl : ℝ}, 0 < δl → ∃ δs > 0, ∃ δθ > 0,
        ∀ k ∉ ℛ, θ k ≤ δθ →
          (∀ i ∈ S, u k i ≤ δs) → (∀ i ∉ S, δl ≤ u k i) → ∀ i ∈ S, u k i ≤ u (k + 1) i :=
  Iff.rfl

/-- When all steps are restoration steps (`ℛ = Set.univ`), `HasActiveBoundRepulsion` holds
vacuously. -/
@[simp]
theorem hasActiveBoundRepulsion_univ {ι : Type*} (u : ℕ → ι → ℝ) (θ : ℕ → ℝ) :
    HasActiveBoundRepulsion u θ Set.univ :=
  fun _ _ _ ↦ ⟨1, zero_lt_one, 1, zero_lt_one, fun _ hk ↦ False.elim (hk (Set.mem_univ _))⟩

/-- Enlarging the restoration set preserves `HasActiveBoundRepulsion`. -/
theorem HasActiveBoundRepulsion.mono_restoration {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ₁ ℛ₂ : Set ℕ} (hsub : ℛ₁ ⊆ ℛ₂)
    (h : HasActiveBoundRepulsion u θ ℛ₁) :
    HasActiveBoundRepulsion u θ ℛ₂ := by
  intro S δl hδl
  rcases h S hδl with ⟨δs, hδs, δθ, hδθ, hstep⟩
  exact ⟨δs, hδs, δθ, hδθ, fun k hk ↦ hstep k (fun hk₁ ↦ hk (hsub hk₁))⟩

/-- Replacing `θ₁` by a pointwise larger infeasibility measure `θ₂` outside `ℛ` strengthens the
premise `θ₂ k ≤ δθ` and therefore preserves `HasActiveBoundRepulsion`. -/
theorem HasActiveBoundRepulsion.mono_infeasibility {ι : Type*}
    {u : ℕ → ι → ℝ} {θ₁ θ₂ : ℕ → ℝ} {ℛ : Set ℕ}
    (hle : ∀ k ∉ ℛ, θ₁ k ≤ θ₂ k) (h : HasActiveBoundRepulsion u θ₁ ℛ) :
    HasActiveBoundRepulsion u θ₂ ℛ := by
  intro S δl hδl
  rcases h S hδl with ⟨δs, hδs, δθ, hδθ, hstep⟩
  exact ⟨δs, hδs, δθ, hδθ, fun k hk hθk ↦ hstep k hk ((hle k hk).trans hθk)⟩

/-- Reindexing coordinates along a bijection `e : ι' ≃ ι` preserves `HasActiveBoundRepulsion`. -/
theorem HasActiveBoundRepulsion.equiv {ι ι' : Type*} (e : ι' ≃ ι)
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} (h : HasActiveBoundRepulsion u θ ℛ) :
    HasActiveBoundRepulsion (fun k j ↦ u k (e j)) θ ℛ := by
  intro S δl hδl
  rcases h (e.symm ⁻¹' S) hδl with ⟨δs, hδs, δθ, hδθ, hstep⟩
  refine ⟨δs, hδs, δθ, hδθ, fun k hk hθk hS hSc j hj ↦ ?_⟩
  have hS' : ∀ i ∈ e.symm ⁻¹' S, u k i ≤ δs := fun i hi ↦ by
    simpa only [Equiv.apply_symm_apply] using hS (e.symm i) hi
  have hSc' : ∀ i ∉ e.symm ⁻¹' S, δl ≤ u k i := fun i hi ↦ by
    simpa only [Equiv.apply_symm_apply] using hSc (e.symm i) hi
  have hj' : e j ∈ e.symm ⁻¹' S := by simpa only [Set.mem_preimage, Equiv.symm_apply_apply] using hj
  exact hstep k hk hθk hS' hSc' (e j) hj'

/-- Equivalence characterization of `HasActiveBoundRepulsion` under coordinate reindexing. -/
theorem hasActiveBoundRepulsion_equiv_iff {ι ι' : Type*} (e : ι' ≃ ι)
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} :
    HasActiveBoundRepulsion (fun k j ↦ u k (e j)) θ ℛ ↔ HasActiveBoundRepulsion u θ ℛ :=
  ⟨fun h ↦ by simpa only [Equiv.apply_symm_apply] using h.equiv e.symm,
    HasActiveBoundRepulsion.equiv e⟩

/-- Time-shifting an iterate sequence, infeasibility sequence, and restoration set by `N : ℕ`
preserves `HasActiveBoundRepulsion`. -/
theorem HasActiveBoundRepulsion.shift {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} (N : ℕ)
    (h : HasActiveBoundRepulsion u θ ℛ) :
    HasActiveBoundRepulsion (fun k ↦ u (k + N)) (fun k ↦ θ (k + N)) {k | k + N ∈ ℛ} := by
  intro S δl hδl
  rcases h S hδl with ⟨δs, hδs, δθ, hδθ, hstep⟩
  refine ⟨δs, hδs, δθ, hδθ, fun k hk hθk hS hSc i hi ↦ ?_⟩
  simpa only [Nat.add_right_comm] using hstep (k + N) hk hθk hS hSc i hi

/-- Sufficient condition for `HasActiveBoundRepulsion` when each coordinate is repelled uniformly
below a threshold `δs > 0` once `θ k ≤ δθ`, independently of inactive coordinates. -/
theorem hasActiveBoundRepulsion_of_coord_repulsion {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ}
    (h : ∃ δs > 0, ∃ δθ > 0, ∀ k ∉ ℛ, θ k ≤ δθ → ∀ i, u k i ≤ δs → u k i ≤ u (k + 1) i) :
    HasActiveBoundRepulsion u θ ℛ := by
  rcases h with ⟨δs, hδs, δθ, hδθ, hcoord⟩
  intro S _ _
  exact ⟨δs, hδs, δθ, hδθ, fun k hk hθk hS _ i hi ↦ hcoord k hk hθk i (hS i hi)⟩

/-- Safeguarded restoration-step floor on a restoration index set `ℛ : Set ℕ` with fraction
parameter `τ : ℝ` and infeasibility sequence `θ : ℕ → ℝ`: there exist thresholds `δθ > 0` and
`δu > 0` such that on every restoration step `k ∈ ℛ` with `θ k ≤ δθ`, every component satisfies
`min (u k i) ((1 - τ) * δu) ≤ u (k + 1) i`. For `τ < 1`, `(1 - τ) * δu` acts as a positive floor
(while for `τ ≥ 1` the condition holds trivially on nonnegative sequences). -/
@[expose]
def HasSafeguardedRestorationFloor {ι : Type*}
    (u : ℕ → ι → ℝ) (θ : ℕ → ℝ) (ℛ : Set ℕ) (τ : ℝ) : Prop :=
  ∃ δθ > 0, ∃ δu > 0, ∀ k ∈ ℛ, θ k ≤ δθ →
    ∀ i, min (u k i) ((1 - τ) * δu) ≤ u (k + 1) i

/-- Definitional unfolding of `HasSafeguardedRestorationFloor`. -/
theorem hasSafeguardedRestorationFloor_def {ι : Type*}
    (u : ℕ → ι → ℝ) (θ : ℕ → ℝ) (ℛ : Set ℕ) (τ : ℝ) :
    HasSafeguardedRestorationFloor u θ ℛ τ =
      ∃ δθ > 0, ∃ δu > 0, ∀ k ∈ ℛ, θ k ≤ δθ →
        ∀ i, min (u k i) ((1 - τ) * δu) ≤ u (k + 1) i :=
  rfl

/-- Equivalence characterization of `HasSafeguardedRestorationFloor`. -/
theorem hasSafeguardedRestorationFloor_iff {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ} :
    HasSafeguardedRestorationFloor u θ ℛ τ ↔
      ∃ δθ > 0, ∃ δu > 0, ∀ k ∈ ℛ, θ k ≤ δθ →
        ∀ i, min (u k i) ((1 - τ) * δu) ≤ u (k + 1) i :=
  Iff.rfl

/-- If restoration steps with `θ k ≤ δθ` both repel coordinates below a threshold `δu > 0`
(`u k i ≤ δu → u k i ≤ u (k + 1) i`) and enforce a fraction-to-the-boundary rule
(`(1 - τ) * u k i ≤ u (k + 1) i`) for `τ < 1`, then `HasSafeguardedRestorationFloor u θ ℛ τ`
holds. -/
theorem hasSafeguardedRestorationFloor_of_fractionToBoundary {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ} (hτ₁ : τ < 1)
    (h : ∃ δθ > 0, ∃ δu > 0, ∀ k ∈ ℛ, θ k ≤ δθ →
      (∀ i, u k i ≤ δu → u k i ≤ u (k + 1) i) ∧
      (∀ i, (1 - τ) * u k i ≤ u (k + 1) i)) :
    HasSafeguardedRestorationFloor u θ ℛ τ := by
  rcases h with ⟨δθ, hδθ, δu, hδu, hℛ⟩
  refine ⟨δθ, hδθ, δu, hδu, fun k hk hθk i ↦ ?_⟩
  rcases le_or_gt (u k i) δu with hle | hgt
  · exact (min_le_left _ _).trans ((hℛ k hk hθk).1 i hle)
  · have h1τ : 0 ≤ 1 - τ := by linarith
    calc
      min (u k i) ((1 - τ) * δu) ≤ (1 - τ) * δu := min_le_right _ _
      _ ≤ (1 - τ) * u k i := mul_le_mul_of_nonneg_left hgt.le h1τ
      _ ≤ u (k + 1) i := (hℛ k hk hθk).2 i

/-- When no restoration steps occur (`ℛ = ∅`), `HasSafeguardedRestorationFloor` holds
unconditionally. -/
@[simp]
theorem hasSafeguardedRestorationFloor_empty {ι : Type*}
    (u : ℕ → ι → ℝ) (θ : ℕ → ℝ) (τ : ℝ) :
    HasSafeguardedRestorationFloor u θ ∅ τ :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun _ hk ↦ False.elim hk⟩

/-- Shrinking the restoration set preserves `HasSafeguardedRestorationFloor`. -/
theorem HasSafeguardedRestorationFloor.anti_restoration {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ₁ ℛ₂ : Set ℕ} {τ : ℝ} (hsub : ℛ₁ ⊆ ℛ₂)
    (h : HasSafeguardedRestorationFloor u θ ℛ₂ τ) :
    HasSafeguardedRestorationFloor u θ ℛ₁ τ := by
  rcases h with ⟨δθ, hδθ, δu, hδu, hℛ⟩
  exact ⟨δθ, hδθ, δu, hδu, fun k hk ↦ hℛ k (hsub hk)⟩

/-- Replacing `θ₁` by a pointwise larger infeasibility measure `θ₂` on `ℛ` strengthens the premise
`θ₂ k ≤ δθ` and therefore preserves `HasSafeguardedRestorationFloor`. -/
theorem HasSafeguardedRestorationFloor.mono_infeasibility {ι : Type*}
    {u : ℕ → ι → ℝ} {θ₁ θ₂ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (hle : ∀ k ∈ ℛ, θ₁ k ≤ θ₂ k) (h : HasSafeguardedRestorationFloor u θ₁ ℛ τ) :
    HasSafeguardedRestorationFloor u θ₂ ℛ τ := by
  rcases h with ⟨δθ, hδθ, δu, hδu, hℛ⟩
  exact ⟨δθ, hδθ, δu, hδu, fun k hk hθk ↦ hℛ k hk ((hle k hk).trans hθk)⟩

/-- Increasing the fraction parameter `τ` lowers `(1 - τ) * δu` and therefore preserves
`HasSafeguardedRestorationFloor` (note that for `τ₂ ≥ 1` this weakens the floor to `≤ 0`). -/
theorem HasSafeguardedRestorationFloor.mono_param {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (h : HasSafeguardedRestorationFloor u θ ℛ τ₁) :
    HasSafeguardedRestorationFloor u θ ℛ τ₂ := by
  rcases h with ⟨δθ, hδθ, δu, hδu, hℛ⟩
  refine ⟨δθ, hδθ, δu, hδu, fun k hk hθk i ↦ ?_⟩
  have hle : (1 - τ₂) * δu ≤ (1 - τ₁) * δu :=
    mul_le_mul_of_nonneg_right (by linarith) hδu.le
  exact (min_le_min le_rfl hle).trans (hℛ k hk hθk i)

/-- Precomposing the coordinate index with any map preserves `HasSafeguardedRestorationFloor`. -/
theorem HasSafeguardedRestorationFloor.comp_index {ι ι' : Type*} (f : ι' → ι)
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (h : HasSafeguardedRestorationFloor u θ ℛ τ) :
    HasSafeguardedRestorationFloor (fun k j ↦ u k (f j)) θ ℛ τ := by
  rcases h with ⟨δθ, hδθ, δu, hδu, hℛ⟩
  exact ⟨δθ, hδθ, δu, hδu, fun k hk hθk j ↦ hℛ k hk hθk (f j)⟩

/-- Reindexing coordinates along an equivalence preserves `HasSafeguardedRestorationFloor`. -/
theorem hasSafeguardedRestorationFloor_equiv_iff {ι ι' : Type*} (e : ι' ≃ ι)
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ} :
    HasSafeguardedRestorationFloor (fun k j ↦ u k (e j)) θ ℛ τ ↔
      HasSafeguardedRestorationFloor u θ ℛ τ :=
  ⟨fun h ↦ by simpa only [Equiv.apply_symm_apply] using h.comp_index e.symm,
    HasSafeguardedRestorationFloor.comp_index e⟩

/-- Time-shifting an iterate sequence, infeasibility sequence, and restoration set by `N : ℕ`
preserves `HasSafeguardedRestorationFloor`. -/
theorem HasSafeguardedRestorationFloor.shift {ι : Type*}
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ} (N : ℕ)
    (h : HasSafeguardedRestorationFloor u θ ℛ τ) :
    HasSafeguardedRestorationFloor (fun k ↦ u (k + N)) (fun k ↦ θ (k + N))
      {k | k + N ∈ ℛ} τ := by
  rcases h with ⟨δθ, hδθ, δu, hδu, hℛ⟩
  refine ⟨δθ, hδθ, δu, hδu, fun k hk hθk i ↦ ?_⟩
  simpa only [Nat.add_right_comm] using hℛ (k + N) hk hθk i

end Predicates

/-! ### Uniform lower-bound persistence on finite index types -/

section Persistence

private lemma exists_uniform_repulsion_step {ι : Type*} [Finite ι]
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hrep : HasActiveBoundRepulsion u θ ℛ)
    {δl : ℝ} (hδl : 0 < δl) :
    ∃ δs > 0, ∃ δθ > 0, δs ≤ (1 - τ) * δl ∧ δs < δl ∧
      ∀ (S : Set ι), ∀ k ∉ ℛ, θ k ≤ δθ →
        (∀ i ∈ S, u k i ≤ δs) → (∀ i ∉ S, δl ≤ u k i) → ∀ i ∈ S, u k i ≤ u (k + 1) i := by
  classical
  cases nonempty_fintype (Set ι)
  choose δsFn hδsPos δθFn hδθPos hStep using fun (S : Set ι) ↦ hrep S hδl
  let δs : ℝ := min ((1 - τ) * δl) (Finset.univ.inf' Finset.univ_nonempty δsFn)
  let δθ : ℝ := Finset.univ.inf' Finset.univ_nonempty δθFn
  have h1τ : 0 < 1 - τ := by linarith
  have hδs : 0 < δs :=
    lt_min (mul_pos h1τ hδl) ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun S _ ↦ hδsPos S)
  have hδθ : 0 < δθ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun S _ ↦ hδθPos S
  have hδs_le : δs ≤ (1 - τ) * δl := min_le_left _ _
  have hτδl : 0 < τ * δl := mul_pos hτ₀ hδl
  have hδs_lt : δs < δl := by linarith
  refine ⟨δs, hδs, δθ, hδθ, hδs_le, hδs_lt, fun S k hk hθk hS hSc i hi ↦ ?_⟩
  have hθS : θ k ≤ δθFn S := hθk.trans (Finset.inf'_le _ (Finset.mem_univ S))
  have hδsS : δs ≤ δsFn S :=
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ S))
  exact hStep S k hk hθS (fun j hj ↦ (hS j hj).trans hδsS) hSc i hi

private lemma exists_repulsion_scale_chain {ι : Type*} [Finite ι]
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hrep : HasActiveBoundRepulsion u θ ℛ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (δhat θhat : ℕ → ℝ),
      δhat 0 = δ₀ ∧
      (∀ r, 0 < δhat r) ∧
      (∀ r, 0 < θhat r) ∧
      StrictAnti δhat ∧
      (∀ r, δhat (r + 1) ≤ (1 - τ) * δhat r) ∧
      ∀ r (S : Set ι), ∀ k ∉ ℛ, θ k ≤ θhat r →
        (∀ i ∈ S, u k i ≤ δhat (r + 1)) →
        (∀ i ∉ S, δhat r ≤ u k i) →
        ∀ i ∈ S, u k i ≤ u (k + 1) i := by
  let step (d : {δ : ℝ // 0 < δ}) := exists_uniform_repulsion_step hτ₀ hτ₁ hrep d.2
  let next : {δ : ℝ // 0 < δ} → {δ : ℝ // 0 < δ} :=
    fun d ↦ ⟨(step d).choose, (step d).choose_spec.1⟩
  let seq : ℕ → {δ : ℝ // 0 < δ} := fun r ↦ next^[r] ⟨δ₀, hδ₀⟩
  let δhat : ℕ → ℝ := fun r ↦ (seq r).1
  let θhat : ℕ → ℝ := fun r ↦ (step (seq r)).choose_spec.2.choose
  have hnext : ∀ r, δhat (r + 1) = (next (seq r)).1 := fun r ↦
    congrArg Subtype.val (Function.iterate_succ_apply' next r ⟨δ₀, hδ₀⟩)
  have hspec := fun r ↦ (step (seq r)).choose_spec.2.choose_spec
  refine ⟨δhat, θhat, rfl, fun r ↦ (seq r).2, fun r ↦ (hspec r).1, ?_, ?_, ?_⟩
  · refine strictAnti_nat_of_succ_lt fun r ↦ ?_
    rw [hnext r]
    exact (hspec r).2.2.1
  · intro r
    rw [hnext r]
    exact (hspec r).2.1
  · intro r S k hk hθk hS hSc i hi
    have hS' : ∀ j ∈ S, u k j ≤ (next (seq r)).1 := fun j hj ↦ by
      rw [← hnext r]
      exact hS j hj
    exact (hspec r).2.2.2 S k hk hθk hS' hSc i hi

private lemma exists_gap_interval_of_strictAnti {ι : Type*} [Fintype ι]
    {δhat : ℕ → ℝ} (hδ : StrictAnti δhat) {v : ι → ℝ}
    (hmin : ∃ i₀ : ι, v i₀ ≤ δhat (Fintype.card ι)) :
    ∃ r < Fintype.card ι, ∀ i : ι, ¬ (δhat (r + 1) < v i ∧ v i ≤ δhat r) := by
  let M : ℕ := Fintype.card ι
  rcases hmin with ⟨i₀, hi₀⟩
  by_contra! h
  choose f hf using fun (r : Fin M) ↦ h r.1 r.2
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | hval | hgt
    · have hle : δhat r₂.1 ≤ δhat (r₁.1 + 1) := hδ.antitone (Nat.succ_le_of_lt hlt)
      have h1 : δhat (r₁.1 + 1) < v (f r₁) := (hf r₁).1
      have h2 : v (f r₁) ≤ δhat r₂.1 := heq ▸ (hf r₂).2
      linarith
    · exact Fin.ext hval
    · have hle : δhat r₁.1 ≤ δhat (r₂.1 + 1) := hδ.antitone (Nat.succ_le_of_lt hgt)
      have h1 : δhat (r₂.1 + 1) < v (f r₂) := (hf r₂).1
      have h2 : v (f r₂) ≤ δhat r₁.1 := heq ▸ (hf r₁).2
      linarith
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, Fintype.card_fin M⟩
  rcases hf_bij.2 i₀ with ⟨r₀, hr₀⟩
  have hle : δhat M ≤ δhat (r₀.1 + 1) := hδ.antitone (Nat.succ_le_of_lt r₀.2)
  have hlt : δhat (r₀.1 + 1) < v i₀ := hr₀ ▸ (hf r₀).1
  linarith

private lemma min_coord_floor_step {ι : Type*} [Fintype ι] [Nonempty ι]
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ δθr δur : ℝ}
    {δhat θhat : ℕ → ℝ} (hτ₁ : τ < 1)
    (hftb : HasFractionToBoundary u ℛ τ)
    (hδ0 : δhat 0 = δur) (hδanti : StrictAnti δhat)
    (hδftb : ∀ r, δhat (r + 1) ≤ (1 - τ) * δhat r)
    (hrepStep : ∀ r (S : Set ι), ∀ k ∉ ℛ, θ k ≤ θhat r →
      (∀ i ∈ S, u k i ≤ δhat (r + 1)) →
      (∀ i ∉ S, δhat r ≤ u k i) → ∀ i ∈ S, u k i ≤ u (k + 1) i)
    (hrestoStep : ∀ k ∈ ℛ, θ k ≤ δθr → ∀ i, min (u k i) ((1 - τ) * δur) ≤ u (k + 1) i)
    {k : ℕ} (hθk_r : θ k ≤ δθr)
    (hθk_hat : ∀ r < Fintype.card ι, θ k ≤ θhat r) :
    let μ : ℕ → ℝ := fun n ↦ Finset.univ.inf' Finset.univ_nonempty (u n)
    min (μ k) ((1 - τ) * δhat (Fintype.card ι)) ≤
      min (μ (k + 1)) ((1 - τ) * δhat (Fintype.card ι)) := by
  intro μ
  let M : ℕ := Fintype.card ι
  let c : ℝ := (1 - τ) * δhat M
  have h1τ_pos : 0 < 1 - τ := by linarith
  have hμ_le : ∀ n i, μ n ≤ u n i := fun n i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  refine le_min ((Finset.le_inf'_iff Finset.univ_nonempty (u (k + 1))).2 fun i _ ↦ ?_)
    (min_le_right _ _)
  by_cases hkℛ : k ∈ ℛ
  · have hδM_le : δhat M ≤ δur := hδ0 ▸ hδanti.antitone (Nat.zero_le M)
    have hc_le : c ≤ (1 - τ) * δur := mul_le_mul_of_nonneg_left hδM_le h1τ_pos.le
    exact (min_le_min (hμ_le k i) hc_le).trans (hrestoStep k hkℛ hθk_r i)
  · rcases lt_or_ge (δhat M) (μ k) with hgt | hle
    · have hδM_le_uki : δhat M ≤ u k i := hgt.le.trans (hμ_le k i)
      calc
        min (μ k) c ≤ c := min_le_right _ _
        _ ≤ (1 - τ) * u k i := mul_le_mul_of_nonneg_left hδM_le_uki h1τ_pos.le
        _ ≤ u (k + 1) i := hftb k hkℛ i
    · rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (u k) with ⟨i₀, _, hi₀⟩
      have hi₀_le : u k i₀ ≤ δhat M := hi₀ ▸ hle
      rcases exists_gap_interval_of_strictAnti hδanti ⟨i₀, hi₀_le⟩ with ⟨r, hrM, hgap⟩
      let S : Set ι := {j | u k j ≤ δhat (r + 1)}
      have hSc : ∀ j ∉ S, δhat r ≤ u k j := by
        intro j hj
        have hj_gt : δhat (r + 1) < u k j := not_le.1 hj
        have hj_not_le : ¬ u k j ≤ δhat r := fun hle_r ↦ hgap j ⟨hj_gt, hle_r⟩
        exact (not_le.1 hj_not_le).le
      have hS_rep : ∀ j ∈ S, u k j ≤ u (k + 1) j :=
        hrepStep r S k hkℛ (hθk_hat r hrM) (fun j hj ↦ hj) hSc
      by_cases hiS : i ∈ S
      · exact (min_le_left _ _).trans ((hμ_le k i).trans (hS_rep i hiS))
      · have hδM_le_ftb : δhat M ≤ (1 - τ) * δhat r :=
          (hδanti.antitone (Nat.succ_le_of_lt hrM)).trans (hδftb r)
        calc
          min (μ k) c ≤ μ k := min_le_left _ _
          _ ≤ δhat M := hle
          _ ≤ (1 - τ) * δhat r := hδM_le_ftb
          _ ≤ (1 - τ) * u k i := mul_le_mul_of_nonneg_left (hSc i hiS) h1τ_pos.le
          _ ≤ u (k + 1) i := hftb k hkℛ i

/-- Uniform positive lower bound for positive bound-distance iterates `u : ℕ → ι → ℝ` on a finite
index type `ι` under fraction-to-the-boundary steps (`HasFractionToBoundary`), active-bound
barrier repulsion (`HasActiveBoundRepulsion`), a safeguarded restoration floor
(`HasSafeguardedRestorationFloor`), and asymptotically vanishing infeasibility `θ k → 0`. -/
theorem exists_pos_lower_bound_of_activeBoundRepulsion {ι : Type*} [Finite ι]
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (hpos : ∀ k i, 0 < u k i) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hθ : Filter.Tendsto θ Filter.atTop (nhds 0))
    (hftb : HasFractionToBoundary u ℛ τ)
    (hrep : HasActiveBoundRepulsion u θ ℛ)
    (hresto : HasSafeguardedRestorationFloor u θ ℛ τ) :
    ∃ εu > 0, ∀ k i, εu ≤ u k i := by
  -- Step 1: Handle empty `ι`; otherwise build the decreasing repulsion scale chain on `ι`.
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨1, zero_lt_one, fun _ i ↦ hEmpty.elim i⟩
  · classical
    cases nonempty_fintype ι
    rcases hresto with ⟨δθr, hδθr, δur, hδur, hrestoStep⟩
    rcases exists_repulsion_scale_chain hτ₀ hτ₁ hrep hδur with
      ⟨δhat, θhat, hδ0, hδpos, hθpos, hδanti, hδftb, hrepStep⟩
    -- Step 2: Choose tail cutoff `K₀` where `θ k ≤ θbar` and propagate the step floor.
    let M : ℕ := Fintype.card ι
    have hrangeM : (Finset.range M).Nonempty := Finset.nonempty_range_iff.2 Fintype.card_pos.ne'
    let θbar : ℝ := min δθr ((Finset.range M).inf' hrangeM θhat)
    have hθbar : 0 < θbar :=
      lt_min hδθr ((Finset.lt_inf'_iff hrangeM).2 fun r _ ↦ hθpos r)
    rcases Filter.eventually_atTop.1 (hθ.eventually (Iic_mem_nhds hθbar)) with ⟨K₀, hK₀⟩
    let μ : ℕ → ℝ := fun k ↦ Finset.univ.inf' Finset.univ_nonempty (u k)
    have hμ_pos : ∀ k, 0 < μ k :=
      fun k ↦ (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hpos k i
    have hμ_le : ∀ k i, μ k ≤ u k i := fun k i ↦ Finset.inf'_le _ (Finset.mem_univ i)
    let c : ℝ := (1 - τ) * δhat M
    have h1τ_pos : 0 < 1 - τ := by linarith
    have hc_pos : 0 < c := mul_pos h1τ_pos (hδpos M)
    have hind : ∀ n, min (μ K₀) c ≤ min (μ (K₀ + n)) c := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hθk_bar : θ (K₀ + n) ≤ θbar := hK₀ (K₀ + n) (Nat.le_add_right K₀ n)
        have hstep := min_coord_floor_step hτ₁ hftb hδ0 hδanti hδftb hrepStep hrestoStep
          (hθk_bar.trans (min_le_left _ _))
          fun r hrM ↦ (hθk_bar.trans (min_le_right _ _)).trans
            (Finset.inf'_le _ (Finset.mem_range.2 hrM))
        exact ih.trans hstep
    -- Step 3: Combine the finite prefix minimum over `[0, K₀]` with the tail floor `min (μ K₀) c`.
    let εinit : ℝ := (Finset.range (K₀ + 1)).inf' Finset.nonempty_range_add_one μ
    have hεinit_pos : 0 < εinit :=
      (Finset.lt_inf'_iff Finset.nonempty_range_add_one).2 fun k _ ↦ hμ_pos k
    let εu : ℝ := min εinit (min (μ K₀) c)
    have hεu_pos : 0 < εu := lt_min hεinit_pos (lt_min (hμ_pos K₀) hc_pos)
    refine ⟨εu, hεu_pos, fun k i ↦ ?_⟩
    rcases le_or_gt k K₀ with hk_le | hk_gt
    · have hk_mem : k ∈ Finset.range (K₀ + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk_le)
      exact (min_le_left _ _).trans ((Finset.inf'_le _ hk_mem).trans (hμ_le k i))
    · have htail : min (μ K₀) c ≤ min (μ k) c := by
        simpa only [Nat.add_sub_cancel' hk_gt.le] using hind (k - K₀)
      exact (min_le_right _ _).trans (htail.trans ((min_le_left _ _).trans (hμ_le k i)))

/-- Specialization of `exists_pos_lower_bound_of_activeBoundRepulsion` to restoration-free
trajectories (`ℛ = ∅`), requiring only fraction-to-the-boundary steps and active-bound barrier
repulsion. -/
theorem exists_pos_lower_bound_of_activeBoundRepulsion_empty {ι : Type*} [Finite ι]
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {τ : ℝ}
    (hpos : ∀ k i, 0 < u k i) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hθ : Filter.Tendsto θ Filter.atTop (nhds 0))
    (hftb : HasFractionToBoundary u ∅ τ)
    (hrep : HasActiveBoundRepulsion u θ ∅) :
    ∃ εu > 0, ∀ k i, εu ≤ u k i :=
  exists_pos_lower_bound_of_activeBoundRepulsion hpos hτ₀ hτ₁ hθ hftb hrep
    (hasSafeguardedRestorationFloor_empty u θ τ)

/-- Uniform upper bound on inverse bound distances `(u k i)⁻¹` across all iterations and
coordinates on a finite index type `ι`, ensuring boundedness of primal-dual barrier scaling factors
under `HasFractionToBoundary`, `HasActiveBoundRepulsion`, and `HasSafeguardedRestorationFloor`. -/
theorem exists_inv_upper_bound_of_activeBoundRepulsion {ι : Type*} [Finite ι]
    {u : ℕ → ι → ℝ} {θ : ℕ → ℝ} {ℛ : Set ℕ} {τ : ℝ}
    (hpos : ∀ k i, 0 < u k i) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hθ : Filter.Tendsto θ Filter.atTop (nhds 0))
    (hftb : HasFractionToBoundary u ℛ τ)
    (hrep : HasActiveBoundRepulsion u θ ℛ)
    (hresto : HasSafeguardedRestorationFloor u θ ℛ τ) :
    ∃ M > 0, ∀ k i, (u k i)⁻¹ ≤ M := by
  rcases exists_pos_lower_bound_of_activeBoundRepulsion hpos hτ₀ hτ₁ hθ hftb hrep hresto with
    ⟨εu, hεu, hbound⟩
  refine ⟨εu⁻¹, inv_pos.2 hεu, fun k i ↦ ?_⟩
  exact inv_anti₀ hεu (hbound k i)

end Persistence

/-! ### Sharpness counterexamples -/

section Witnesses

private lemma tendsto_inv_nat_add_one :
    Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  rcases exists_nat_gt ε⁻¹ with ⟨N, hN⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
  have hkpos : 0 < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.2 hkpos)]
  exact inv_lt_of_inv_lt₀ hε (by linarith)

private noncomputable def noFloorSeq : ℕ → Fin 1 → ℝ
  | 0 => fun _ ↦ 2
  | k + 1 => fun _ ↦ if 2 ≤ noFloorSeq k 0 then (1 / 2 : ℝ) ^ (k + 1) else 2 * noFloorSeq k 0

private lemma noFloorSeq_pos : ∀ k i, 0 < noFloorSeq k i
  | 0, _ => by
      dsimp only [noFloorSeq]
      norm_num
  | k + 1, _ => by
      dsimp only [noFloorSeq]
      split_ifs
      · positivity
      · have ih := noFloorSeq_pos k 0
        linarith

private lemma noFloorSeq_succ_of_not_ge {k : ℕ} (hk : ¬ 2 ≤ noFloorSeq k 0) (i : Fin 1) :
    noFloorSeq (k + 1) i = 2 * noFloorSeq k 0 := by
  dsimp only [noFloorSeq]
  exact ite_eq_right hk

/-- Sharpness of `HasSafeguardedRestorationFloor` in
`exists_pos_lower_bound_of_activeBoundRepulsion`: on `Fin 1`, if the safeguarded restoration floor
is weakened to local restoration repulsion
`∀ k ∈ ℛ, θ k ≤ δθ → ∀ i, u k i ≤ δu → u k i ≤ u (k + 1) i`
(allowing iterates with `u k 0 ≥ 2 * δu > δu` on `k ∈ ℛ` to jump to `(1 / 2) ^ (k + 1)` while
regular steps double `u` back above `2 * δu`), all remaining hypotheses hold with `τ = 1 / 2` and
`θ k = 0`, yet `u` is not bounded away from zero. -/
theorem exists_unbounded_close_to_zero_without_restoration_floor :
    ∃ (u : ℕ → Fin 1 → ℝ) (θ : ℕ → ℝ) (ℛ : Set ℕ),
      (∀ k i, 0 < u k i) ∧
      Filter.Tendsto θ Filter.atTop (nhds 0) ∧
      HasFractionToBoundary u ℛ (1 / 2) ∧
      HasActiveBoundRepulsion u θ ℛ ∧
      (∃ δθ > 0, ∃ δu > 0, ∀ k ∈ ℛ, θ k ≤ δθ → ∀ i, u k i ≤ δu → u k i ≤ u (k + 1) i) ∧
      ¬ ∃ εu > 0, ∀ k i, εu ≤ u k i := by
  classical
  let ℛ : Set ℕ := {k : ℕ | 2 ≤ noFloorSeq k 0}
  let θ : ℕ → ℝ := fun _ ↦ 0
  refine ⟨noFloorSeq, θ, ℛ, noFloorSeq_pos, tendsto_const_nhds, ?_, ?_, ?_, ?_⟩
  · intro k hk i
    rw [Fin.eq_zero i, noFloorSeq_succ_of_not_ge hk]
    have hpos_k : 0 < noFloorSeq k 0 := noFloorSeq_pos k 0
    linarith
  · apply hasActiveBoundRepulsion_of_coord_repulsion
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k hk _ i _ ↦ ?_⟩
    rw [Fin.eq_zero i, noFloorSeq_succ_of_not_ge hk]
    have hpos_k : 0 < noFloorSeq k 0 := noFloorSeq_pos k 0
    linarith
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k hk _ i hui ↦ ?_⟩
    rw [Fin.eq_zero i] at hui
    have hk' : 2 ≤ noFloorSeq k 0 := hk
    linarith
  · rintro ⟨εu, hεu, hbound⟩
    have hunb : ∀ K : ℕ, ∃ k ≥ K, 2 ≤ noFloorSeq k 0 := by
      intro K
      by_contra! hlt
      have hdouble : ∀ n : ℕ, noFloorSeq (K + n) 0 = (2 : ℝ) ^ n * noFloorSeq K 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hlt_n : ¬ 2 ≤ noFloorSeq (K + n) 0 := not_le.2 (hlt (K + n) (Nat.le_add_right K n))
          have hstep : noFloorSeq (K + (n + 1)) 0 = noFloorSeq (K + n + 1) 0 := by
            rw [Nat.add_assoc]
          rw [hstep, noFloorSeq_succ_of_not_ge hlt_n, ih, pow_succ]
          ring
      have hposK : 0 < noFloorSeq K 0 := noFloorSeq_pos K 0
      rcases pow_unbounded_of_one_lt (2 / noFloorSeq K 0) (by norm_num : (1 : ℝ) < 2) with ⟨n, hn2⟩
      have hmul : 2 < (2 : ℝ) ^ n * noFloorSeq K 0 := (div_lt_iff₀ hposK).1 hn2
      have hge2 : 2 ≤ noFloorSeq (K + n) 0 := by linarith [hdouble n]
      exact (not_le.2 (hlt (K + n) (Nat.le_add_right K n))) hge2
    rcases exists_pow_lt_of_lt_one hεu (by norm_num : (1 / 2 : ℝ) < 1) with ⟨K, hK⟩
    rcases hunb K with ⟨k, hkK, hk2⟩
    have hu_next : noFloorSeq (k + 1) 0 = (1 / 2 : ℝ) ^ (k + 1) := by
      dsimp only [noFloorSeq]
      rw [ite_eq_left hk2]
    have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hu_next, hpow_le, hK, hbound (k + 1) 0]

/-- Sharpness of `HasActiveBoundRepulsion` in `exists_pos_lower_bound_of_activeBoundRepulsion`:
on `Fin 1` with `ℛ = ∅`, geometric decay `u k _ = (1 / 2) ^ k` satisfies `HasFractionToBoundary`
with `τ = 1 / 2` and `HasSafeguardedRestorationFloor`, yet approaches zero. -/
theorem exists_unbounded_close_to_zero_without_activeBoundRepulsion :
    ∃ (u : ℕ → Fin 1 → ℝ) (θ : ℕ → ℝ),
      (∀ k i, 0 < u k i) ∧
      Filter.Tendsto θ Filter.atTop (nhds 0) ∧
      HasFractionToBoundary u ∅ (1 / 2) ∧
      HasSafeguardedRestorationFloor u θ ∅ (1 / 2) ∧
      ¬ ∃ εu > 0, ∀ k i, εu ≤ u k i := by
  refine ⟨fun k _ ↦ (1 / 2 : ℝ) ^ k, fun _ ↦ 0, ?_, tendsto_const_nhds, ?_,
    hasSafeguardedRestorationFloor_empty _ _ _, ?_⟩
  · intro k _
    positivity
  · intro k _ _
    have hpow : (1 - 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) := by ring
    exact hpow.le
  · rintro ⟨εu, hεu, hbound⟩
    rcases exists_pow_lt_of_lt_one hεu (by norm_num : (1 / 2 : ℝ) < 1) with ⟨k, hk⟩
    linarith [hk, hbound k 0]

/-- Sharpness of `[Finite ι]` in `exists_pos_lower_bound_of_activeBoundRepulsion`: on the infinite
index type `ι = ℕ` with `ℛ = ∅`, the stationary positive family `u k i = (i + 1)⁻¹` satisfies
`HasFractionToBoundary`, `HasActiveBoundRepulsion`, and `HasSafeguardedRestorationFloor` with
`τ = 1 / 2`, yet admits no uniform positive lower bound across all coordinates. -/
theorem exists_unbounded_close_to_zero_infinite_index :
    ∃ (u : ℕ → ℕ → ℝ) (θ : ℕ → ℝ),
      (∀ k i, 0 < u k i) ∧
      Filter.Tendsto θ Filter.atTop (nhds 0) ∧
      HasFractionToBoundary u ∅ (1 / 2) ∧
      HasActiveBoundRepulsion u θ ∅ ∧
      HasSafeguardedRestorationFloor u θ ∅ (1 / 2) ∧
      ¬ ∃ εu > 0, ∀ k i, εu ≤ u k i := by
  refine ⟨fun _ i ↦ ((i : ℝ) + 1)⁻¹, fun _ ↦ 0, ?_, tendsto_const_nhds, ?_, ?_,
    hasSafeguardedRestorationFloor_empty _ _ _, ?_⟩
  · intro _ i
    positivity
  · intro _ _ i
    have hpos : 0 < ((i : ℝ) + 1)⁻¹ := by positivity
    linarith
  · exact hasActiveBoundRepulsion_of_coord_repulsion
      ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ ↦ le_rfl⟩
  · rintro ⟨εu, hεu, hbound⟩
    rcases Filter.eventually_atTop.1 (tendsto_inv_nat_add_one.eventually (Iio_mem_nhds hεu)) with
      ⟨i, hi⟩
    linarith [hi i le_rfl, hbound 0 i]

end Witnesses

end PaperLib.Optimization

end
