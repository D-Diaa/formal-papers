/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StableSemilinear.MovingPlaneHyperplane

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Moving-Planes Symmetry on Unit Cubes and Sharpness Counterexamples

This module defines the canonical open and closed unit cubes in `EuclideanSpace ℝ (Fin d)`
together with coordinate reflections and coordinate permutations, proves their topological, convex,
and hyperplane-reflection geometry, deduces coordinate reflection symmetry, strict coordinatewise
increase toward the center, unique center maximization, and permutation symmetry for positive
Dirichlet solutions of `Δ u + f(u) = 0`, and provides hypothesis-sharpness counterexamples.

## Main declarations

### Unit cubes (`openUnitCube d`, `closedUnitCube d`)
* `MovingPlaneSymmetry.openUnitCube`, `MovingPlaneSymmetry.closedUnitCube`,
  `MovingPlaneSymmetry.unitCubeCenter`, `MovingPlaneSymmetry.cubeReflectCoord`,
  `MovingPlaneSymmetry.cubePermute`: canonical unit-cube objects with `_def` and `@[simp, grind =]`
  APIs.
* `MovingPlaneSymmetry.isOpen_openUnitCube`, `MovingPlaneSymmetry.isCompact_closedUnitCube`,
  `MovingPlaneSymmetry.closure_openUnitCube_eq`, `MovingPlaneSymmetry.frontier_openUnitCube_eq`,
  `MovingPlaneSymmetry.convex_openUnitCube`, `MovingPlaneSymmetry.isBounded_openUnitCube`,
  `MovingPlaneSymmetry.unitCubeCenter_mem_openUnitCube`: topological and convex geometry of unit
  cubes.
* `MovingPlaneSymmetry.comp_cubeReflectCoord_eq_on_closedUnitCube`,
  `MovingPlaneSymmetry.lt_add_single_of_mem_openUnitCube`,
  `MovingPlaneSymmetry.lt_unitCubeCenter_on_closedUnitCube`,
  `MovingPlaneSymmetry.sSup_image_closedUnitCube_eq`,
  `MovingPlaneSymmetry.comp_cubePermute_eq_on_closedUnitCube`: coordinate symmetry, strict
  increase, unique center maximization, and permutation symmetry on unit cubes.

### Sharpness counterexamples
* `MovingPlaneSymmetry.exists_signChanging_solution_openUnitCube_not_symmetric`: sign-changing
  Dirichlet eigenfunction on `openUnitCube 1` violating coordinate reflection symmetry.
* `MovingPlaneSymmetry.exists_inhomogeneousBoundary_solution_openUnitCube_not_symmetric`: positive
  affine harmonic function on `openUnitCube 1` with nonzero boundary values violating symmetry.
-/

public section

noncomputable section

namespace MovingPlaneSymmetry

open Filter InnerProductSpace Metric Set TauCeti.PDE Topology
open scoped ContDiff InnerProductSpace Laplacian

section UnitCube

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo 0 1}

/-- Unfolding equation for `TauCeti.PDE.openUnitCube`. -/
theorem openUnitCube_def (d : ℕ) :
    openUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo 0 1} := by
  ext x; rw [openUnitCube]

/-- Membership characterization for `TauCeti.PDE.openUnitCube`. -/
@[simp, grind =]
theorem mem_openUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openUnitCube d ↔ ∀ i, x i ∈ Set.Ioo 0 1 := by
  rw [openUnitCube_def]; rfl

/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc 0 1}

/-- Unfolding equation for `TauCeti.PDE.closedUnitCube`. -/
theorem closedUnitCube_def (d : ℕ) :
    closedUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1} := by
  ext x; rw [closedUnitCube]

/-- Membership characterization for `TauCeti.PDE.closedUnitCube`. -/
@[simp, grind =]
theorem mem_closedUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedUnitCube d ↔ ∀ i, x i ∈ Set.Icc 0 1 := by
  rw [closedUnitCube_def]; rfl

/-- The center `(1/2, ..., 1/2)` of the unit cube in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ (1 / 2 : ℝ))

/-- Unfolding equation for `TauCeti.PDE.unitCubeCenter`. -/
theorem unitCubeCenter_def (d : ℕ) :
    unitCubeCenter d = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ (1 / 2 : ℝ)) := by
  rw [unitCubeCenter]

/-- Coordinate evaluation of `TauCeti.PDE.unitCubeCenter`. -/
@[simp, grind =]
theorem unitCubeCenter_apply (d : ℕ) (i : Fin d) :
    unitCubeCenter d i = 1 / 2 := by
  rw [unitCubeCenter_def]; rfl

/-- Reflection of coordinate `i` across `1 / 2`: replaces `x i` with `1 - x i`. -/
def cubeReflectCoord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ if j = i then 1 - x i else x j)

/-- Unfolding equation for `TauCeti.PDE.cubeReflectCoord`. -/
theorem cubeReflectCoord_def {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    cubeReflectCoord i x =
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ if j = i then 1 - x i else x j) := by
  rw [cubeReflectCoord]

/-- Coordinate evaluation of `TauCeti.PDE.cubeReflectCoord`. -/
@[simp, grind =]
theorem cubeReflectCoord_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    cubeReflectCoord i x j = if j = i then 1 - x i else x j := by
  rw [cubeReflectCoord_def]; rfl

/-- Coordinate reflection preserves the closed unit cube. -/
theorem cubeReflectCoord_mem_closedUnitCube {d : ℕ} (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUnitCube d) :
    cubeReflectCoord i x ∈ closedUnitCube d :=
  mem_closedUnitCube_iff.mpr fun j ↦ by
    rw [cubeReflectCoord_apply]
    split_ifs
    · have hi := mem_closedUnitCube_iff.mp hx i
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    · exact mem_closedUnitCube_iff.mp hx j

/-- Coordinate permutation on `EuclideanSpace ℝ (Fin d)`: `(cubePermute σ x) i = x (σ i)`. -/
def cubePermute {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ x (σ i))

/-- Unfolding equation for `TauCeti.PDE.cubePermute`. -/
theorem cubePermute_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    cubePermute σ x = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ x (σ i)) := by
  rw [cubePermute]

/-- Coordinate evaluation of `TauCeti.PDE.cubePermute`. -/
@[simp, grind =]
theorem cubePermute_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    cubePermute σ x i = x (σ i) := by
  rw [cubePermute_def]; rfl

/-- Identity permutation fixes every point under `cubePermute`. -/
@[simp]
theorem cubePermute_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    cubePermute (1 : Equiv.Perm (Fin d)) x = x := by
  ext i; simp

/-- Composition law for `cubePermute`. -/
theorem cubePermute_mul {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    cubePermute (σ * τ) x = cubePermute τ (cubePermute σ x) := by
  ext i; simp

/-- Coordinate permutation preserves the closed unit cube. -/
theorem cubePermute_mem_closedUnitCube {d : ℕ} (σ : Equiv.Perm (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUnitCube d) :
    cubePermute σ x ∈ closedUnitCube d :=
  mem_closedUnitCube_iff.mpr fun i ↦ by
    rw [cubePermute_apply]; exact mem_closedUnitCube_iff.mp hx (σ i)

/-- The open unit cube is open. -/
theorem isOpen_openUnitCube (d : ℕ) : IsOpen (openUnitCube d) := by
  have heq : openUnitCube d = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Ioo 0 1} := by
    ext x; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  exact isOpen_Ioo.preimage hc

/-- The closed unit cube is closed. -/
theorem isClosed_closedUnitCube (d : ℕ) : IsClosed (closedUnitCube d) := by
  have heq : closedUnitCube d =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Icc 0 1} := by
    ext x; simp
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  exact isClosed_Icc.preimage hc

/-- The closed unit cube is compact. -/
theorem isCompact_closedUnitCube (d : ℕ) : IsCompact (closedUnitCube d) := by
  have hbdd : Bornology.IsBounded (closedUnitCube d) := by
    rw [isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
    refine ⟨Real.sqrt d, fun x hx ↦ ?_⟩
    rw [EuclideanSpace.closedBall_zero_eq _ (Real.sqrt_nonneg d)]
    have hsum : ∑ i : Fin d, x i ^ 2 ≤ (Real.sqrt d) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ i : Fin d, x i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := mem_closedUnitCube_iff.mp hx i
            nlinarith [hi.1, hi.2]
        _ = d := by simp
    exact hsum
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_closedUnitCube d) hbdd

/-- The open unit cube is bounded. -/
theorem isBounded_openUnitCube (d : ℕ) : Bornology.IsBounded (openUnitCube d) :=
  (isCompact_closedUnitCube d).isBounded.subset fun _ hx ↦
    mem_closedUnitCube_iff.mpr fun i ↦ Ioo_subset_Icc_self (mem_openUnitCube_iff.mp hx i)

/-- The open unit cube is convex. -/
theorem convex_openUnitCube (d : ℕ) : Convex ℝ (openUnitCube d) := by
  have heq : openUnitCube d = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Ioo 0 1} := by
    ext x; simp
  rw [heq]
  refine convex_iInter fun i x hx y hy a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy
  · exact ⟨by linarith [mul_pos ha_pos hx.1, mul_nonneg hb hy.1.le],
      by linarith [mul_lt_mul_of_pos_left hx.2 ha_pos, mul_le_mul_of_nonneg_left hy.2.le hb]⟩

/-- The unit cube center lies in the open unit cube. -/
theorem unitCubeCenter_mem_openUnitCube (d : ℕ) : unitCubeCenter d ∈ openUnitCube d :=
  mem_openUnitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- The closure of the open unit cube is the closed unit cube. -/
theorem closure_openUnitCube_eq (d : ℕ) : closure (openUnitCube d) = closedUnitCube d := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal (fun _ hx ↦ mem_closedUnitCube_iff.mpr fun i ↦
      Ioo_subset_Icc_self (mem_openUnitCube_iff.mp hx i)) (isClosed_closedUnitCube d)
  · intro x hx
    let seq : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun k ↦ (1 - 1 / ((k : ℝ) + 2)) • x + (1 / ((k : ℝ) + 2)) • unitCubeCenter d
    have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    have hseq_tend : Tendsto seq atTop (𝓝 x) := by
      simpa [seq] using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).smul
        (tendsto_const_nhds (x := x))).add
        (ht.smul (tendsto_const_nhds (x := unitCubeCenter d)))
    refine mem_closure_of_tendsto hseq_tend (Eventually.of_forall fun k ↦ ?_)
    refine mem_openUnitCube_iff.mpr fun i ↦ ?_
    have hi := mem_closedUnitCube_iff.mp hx i
    let t : ℝ := 1 / ((k : ℝ) + 2)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / 2 := by dsimp [t]; rw [div_le_iff₀ (by positivity)]; linarith
    simp only [seq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitCubeCenter_apply]
    exact ⟨by nlinarith [hi.1, ht_pos, ht_le], by nlinarith [hi.2, ht_pos, ht_le]⟩

/-- The frontier of the open unit cube is `closedUnitCube d \ openUnitCube d`. -/
theorem frontier_openUnitCube_eq (d : ℕ) :
    frontier (openUnitCube d) = closedUnitCube d \ openUnitCube d := by
  rw [(isOpen_openUnitCube d).frontier_eq, closure_openUnitCube_eq]

private lemma infInner_openUnitCube_single {d : ℕ} (i : Fin d) :
    infInner (openUnitCube d) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  refine infInner_eq_of_forall_mem_closure (isBounded_openUnitCube d) ?_ ?_
  · rw [closure_openUnitCube_eq]
    intro x hx
    rw [real_inner_comm, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
    exact (mem_closedUnitCube_iff.mp hx i).1
  · exact ⟨0, by rw [closure_openUnitCube_eq]; exact mem_closedUnitCube_iff.mpr fun _ ↦
      ⟨le_rfl, zero_le_one⟩, by simp⟩

private lemma reflectPlane_single_half_eq {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    reflectPlane (EuclideanSpace.single i (1 : ℝ)) (1 / 2) x = cubeReflectCoord i x := by
  ext j
  rw [reflectPlane_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, real_inner_comm,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, cubeReflectCoord_apply]
  by_cases hji : j = i
  · subst hji; simp; ring
  · simp [hji]

private lemma reflectPlane_single_mem_openUnitCube {d : ℕ} (i : Fin d)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cap (openUnitCube d) (EuclideanSpace.single i 1) lam) :
    reflectPlane (EuclideanSpace.single i (1 : ℝ)) lam x ∈ openUnitCube d := by
  rcases mem_cap_iff.mp hx with ⟨hxQ, hx_lt⟩
  rw [real_inner_comm, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul] at hx_lt
  refine mem_openUnitCube_iff.mpr fun j ↦ ?_
  rw [reflectPlane_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, real_inner_comm,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  by_cases hji : j = i
  · subst hji; simp only [PiLp.single_apply, ↓reduceIte, mul_one]
    have hi := mem_openUnitCube_iff.mp hxQ j
    exact ⟨by linarith [hi.1], by linarith [hi.1, hlam.2]⟩
  · simp only [PiLp.single_apply, hji, ↓reduceIte, mul_zero, add_zero]
    exact mem_openUnitCube_iff.mp hxQ j

private def diagUnitVec {d : ℕ} (i j : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (1 / Real.sqrt 2 : ℝ) • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))

private lemma diagUnitVec_inner {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, diagUnitVec i j⟫_ℝ = (1 / Real.sqrt 2) * (x i - x j) := by
  dsimp [diagUnitVec]
  rw [inner_smul_right, inner_sub_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, RCLike.conj_to_real, one_mul, one_mul]

private lemma diagUnitVec_norm {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ‖diagUnitVec i j‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, norm_one, one_pow,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, PiLp.single_apply]
    simp [hij]
    norm_num
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hnorm :
      ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  dsimp [diagUnitVec]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm, one_div, inv_mul_cancel₀ hpos.ne']

private lemma infInner_openUnitCube_diag {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    infInner (openUnitCube d) (diagUnitVec i j) = -1 / Real.sqrt 2 := by
  refine infInner_eq_of_forall_mem_closure (isBounded_openUnitCube d) ?_ ?_
  · rw [closure_openUnitCube_eq]
    intro x hx
    rw [diagUnitVec_inner]
    have hi := mem_closedUnitCube_iff.mp hx i
    have hj := mem_closedUnitCube_iff.mp hx j
    calc -1 / Real.sqrt 2 = (1 / Real.sqrt 2) * (-1) := by ring
      _ ≤ (1 / Real.sqrt 2) * (x i - x j) :=
          mul_le_mul_of_nonneg_left (by linarith [hi.1, hj.2]) (by positivity)
  · refine ⟨EuclideanSpace.single j (1 : ℝ), ?_, ?_⟩
    · rw [closure_openUnitCube_eq]
      exact mem_closedUnitCube_iff.mpr fun k ↦ by
        by_cases hkj : k = j <;> simp [PiLp.single_apply, hkj]
    · rw [diagUnitVec_inner]
      simp [hij]
      ring

private lemma reflectPlane_diag_zero_eq {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectPlane (diagUnitVec i j) 0 x = cubePermute (Equiv.swap i j) x := by
  ext k
  rw [reflectPlane_apply, cubePermute_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change x k + (2 * (0 - ⟪x, diagUnitVec i j⟫_ℝ)) * diagUnitVec i j k = x (Equiv.swap i j k)
  rw [diagUnitVec_inner]
  have hek : diagUnitVec i j k = (1 / Real.sqrt 2) * ((if k = i then (1 : ℝ) else 0) -
      (if k = j then (1 : ℝ) else 0)) := by
    simp [diagUnitVec, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply]
  rw [hek]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul zero_le_two, Real.sqrt_mul_self zero_le_two]
  have hmul : 2 * (0 - 1 / Real.sqrt 2 * (x i - x j)) *
      (1 / Real.sqrt 2 * ((if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0))) =
      -(x i - x j) * ((if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)) := by
    calc _ = -(2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2))) * (x i - x j) *
          ((if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)) := by ring
      _ = _ := by rw [hsq]; ring
  rw [hmul]
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

private lemma reflectPlane_diag_mem_openUnitCube {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (-1 / Real.sqrt 2) 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cap (openUnitCube d) (diagUnitVec i j) lam) :
    reflectPlane (diagUnitVec i j) lam x ∈ openUnitCube d := by
  rcases mem_cap_iff.mp hx with ⟨hxQ, hx_lt⟩
  let c : ℝ := Real.sqrt 2 * lam
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hc_neg : c < 0 := mul_neg_of_pos_of_neg hsqrt_pos hlam.2
  have hdiff_lt : x i - x j < c := by
    have hmul := mul_lt_mul_of_pos_left ((diagUnitVec_inner i j x) ▸ hx_lt) hsqrt_pos
    simpa [c, hsqrt_pos.ne'] using hmul
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul zero_le_two, Real.sqrt_mul_self zero_le_two]
  refine mem_openUnitCube_iff.mpr fun k ↦ ?_
  rw [reflectPlane_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change x k + (2 * (lam - ⟪x, diagUnitVec i j⟫_ℝ)) * diagUnitVec i j k ∈ Set.Ioo 0 1
  rw [diagUnitVec_inner]
  have hek : diagUnitVec i j k = (1 / Real.sqrt 2) * ((if k = i then (1 : ℝ) else 0) -
      (if k = j then (1 : ℝ) else 0)) := by
    simp [diagUnitVec, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply]
  rw [hek]
  have hcoeff : 2 * (lam - (1 / Real.sqrt 2) * (x i - x j)) * (1 / Real.sqrt 2) =
      c - (x i - x j) := by
    calc 2 * (lam - (1 / Real.sqrt 2) * (x i - x j)) * (1 / Real.sqrt 2)
        = (2 / Real.sqrt 2) * lam - 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * (x i - x j) := by
            ring
      _ = (Real.sqrt 2) * lam - (x i - x j) := by
            rw [hsq, show (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 from by
              rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt zero_le_two]]
            ring
  have hmul' : 2 * (lam - 1 / Real.sqrt 2 * (x i - x j)) *
      (1 / Real.sqrt 2 * ((if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0))) =
      (c - (x i - x j)) * ((if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0)) := by
    rw [← hcoeff]; ring
  rw [hmul']
  have hi := mem_openUnitCube_iff.mp hxQ i
  have hj := mem_openUnitCube_iff.mp hxQ j
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, hij, sub_zero, mul_one]
    exact ⟨by linarith [hi.1], by linarith [hj.2]⟩
  · by_cases hkj : k = j
    · subst hkj; simp only [hij.symm, ↓reduceIte, zero_sub, mul_neg, mul_one]
      exact ⟨by linarith [hi.1], by linarith [hj.2]⟩
    · simp only [hki, hkj, ↓reduceIte, sub_self, mul_zero, add_zero]
      exact mem_openUnitCube_iff.mp hxQ k

private def cubeReflVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun i ↦ if (i : ℕ) < k ∧ 1 / 2 < x i then 1 - x i else x i)

private lemma cubeReflVec_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    cubeReflVec x k i = if (i : ℕ) < k ∧ 1 / 2 < x i then 1 - x i else x i := rfl

private lemma cubeReflVec_succ_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    cubeReflVec x (k + 1) =
      if 1 / 2 < x ⟨k, hk⟩ then cubeReflectCoord ⟨k, hk⟩ (cubeReflVec x k)
      else cubeReflVec x k := by
  by_cases hgt : 1 / 2 < x ⟨k, hk⟩
  · simp only [hgt, ↓reduceIte]
    ext j
    rw [cubeReflVec_apply, cubeReflectCoord_apply, cubeReflVec_apply]
    by_cases hji : j = ⟨k, hk⟩
    · subst hji
      have hgt' : (2 : ℝ)⁻¹ < x ⟨k, hk⟩ := by simpa using hgt
      simp [hgt']
    · have hlt_iff : ((j : ℕ) < k + 1) ↔ (j : ℕ) < k :=
        ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun heq ↦ hji (Fin.ext heq)),
          fun h ↦ Nat.lt_succ_of_lt h⟩
      simp [hji, hlt_iff, cubeReflVec_apply]
  · simp only [hgt, ↓reduceIte]
    ext j
    rw [cubeReflVec_apply, cubeReflVec_apply]
    by_cases hji : j = ⟨k, hk⟩
    · subst hji
      have hgt' : ¬((2 : ℝ)⁻¹ < x ⟨k, hk⟩) := by simpa using hgt
      simp [hgt']
    · have hlt_iff : ((j : ℕ) < k + 1) ↔ (j : ℕ) < k :=
        ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun heq ↦ hji (Fin.ext heq)),
          fun h ↦ Nat.lt_succ_of_lt h⟩
      simp [hlt_iff]

private def cubeStepVec {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ if (i : ℕ) < k then 1 / 2 else y i)

private lemma cubeStepVec_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin d) :
    cubeStepVec y k i = if (i : ℕ) < k then 1 / 2 else y i := rfl

private lemma cubeStepVec_succ_eq {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    cubeStepVec y (k + 1) =
      cubeStepVec y k + (1 / 2 - y ⟨k, hk⟩) • EuclideanSpace.single ⟨k, hk⟩ 1 := by
  ext j
  rw [cubeStepVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeStepVec_apply,
    PiLp.single_apply]
  by_cases hji : j = ⟨k, hk⟩
  · subst hji; simp
  · have hlt_iff : ((j : ℕ) < k + 1) ↔ (j : ℕ) < k :=
      ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun heq ↦ hji (Fin.ext heq)),
        fun h ↦ Nat.lt_succ_of_lt h⟩
    simp [hji, hlt_iff]

end UnitCube

section UnitCubeSymmetry

variable {d : ℕ} [NeZero d]

/-- **Coordinate reflection symmetry on the unit cube.** Every positive `C²(openUnitCube d) ∩
C(closedUnitCube d)` Dirichlet solution of `Δ u + f(u) = 0` is invariant under `cubeReflectCoord i`
for every `i : Fin d` on all of `closedUnitCube d`. -/
theorem comp_cubeReflectCoord_eq_on_closedUnitCube
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closedUnitCube d))
    (hu_cd : ContDiffOn ℝ 2 u (openUnitCube d))
    (hu_pos : ∀ x ∈ openUnitCube d, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (openUnitCube d), u x = 0)
    (hu_pde : ∀ x ∈ openUnitCube d, Δ u x + f (u x) = 0)
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUnitCube d) :
    u (cubeReflectCoord i x) = u x := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have hsymm := comp_reflectPlane_eq_of_symm (isOpen_openUnitCube d)
    ⟨unitCubeCenter d, unitCubeCenter_mem_openUnitCube d⟩
    (isBounded_openUnitCube d) (convex_openUnitCube d) he
    (by rw [infInner_openUnitCube_single]; norm_num)
    (fun _ hμ _ hz ↦ reflectPlane_single_mem_openUnitCube i
      ⟨(infInner_openUnitCube_single i) ▸ hμ.1, hμ.2⟩ hz)
    (fun z hz ↦ by
      rw [reflectPlane_single_half_eq]
      refine mem_openUnitCube_iff.mpr fun j ↦ ?_
      rw [cubeReflectCoord_apply]
      split_ifs
      · have hi := mem_openUnitCube_iff.mp hz i; exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
      · exact mem_openUnitCube_iff.mp hz j)
    hf (by rwa [closure_openUnitCube_eq]) hu_cd hu_pos hu_fr hu_pde
  rw [← reflectPlane_single_half_eq i x]
  exact hsymm x (by rwa [closure_openUnitCube_eq])

/-- **Strict coordinatewise increase toward the center on the unit cube.** If `x ∈ openUnitCube d`
and `0 < t` satisfies `x i + t ≤ 1 / 2`, then `u x < u (x + t • EuclideanSpace.single i 1)`. -/
theorem lt_add_single_of_mem_openUnitCube
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closedUnitCube d))
    (hu_cd : ContDiffOn ℝ 2 u (openUnitCube d))
    (hu_pos : ∀ x ∈ openUnitCube d, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (openUnitCube d), u x = 0)
    (hu_pde : ∀ x ∈ openUnitCube d, Δ u x + f (u x) = 0)
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openUnitCube d)
    {t : ℝ} (ht : 0 < t) (ht_le : x i + t ≤ 1 / 2) :
    u x < u (x + t • EuclideanSpace.single i 1) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have hinner : ⟪x, e⟫_ℝ + t ≤ 1 / 2 := by
    rwa [real_inner_comm, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  exact lt_add_smul_of_reflectPlane_mem (isOpen_openUnitCube d)
    ⟨unitCubeCenter d, unitCubeCenter_mem_openUnitCube d⟩
    (isBounded_openUnitCube d) (convex_openUnitCube d) he
    (by rw [infInner_openUnitCube_single]; norm_num)
    (fun _ hμ _ hz ↦ reflectPlane_single_mem_openUnitCube i
      ⟨(infInner_openUnitCube_single i) ▸ hμ.1, hμ.2⟩ hz)
    hf (by rwa [closure_openUnitCube_eq]) hu_cd hu_pos hu_fr hu_pde hx ht hinner

/-- **Unique center maximizer on the unit cube.** Any positive `C²(openUnitCube d) ∩
C(closedUnitCube d)` Dirichlet solution of `Δ u + f(u) = 0` attains its strict global maximum on
`closedUnitCube d` uniquely at `unitCubeCenter d`. -/
theorem lt_unitCubeCenter_on_closedUnitCube
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closedUnitCube d))
    (hu_cd : ContDiffOn ℝ 2 u (openUnitCube d))
    (hu_pos : ∀ x ∈ openUnitCube d, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (openUnitCube d), u x = 0)
    (hu_pde : ∀ x ∈ openUnitCube d, Δ u x + f (u x) = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUnitCube d) (hne : x ≠ unitCubeCenter d) :
    u x < u (unitCubeCenter d) := by
  by_cases hx_open : x ∈ openUnitCube d
  · have hrefl_mem : ∀ k, cubeReflVec x k ∈ openUnitCube d := fun k ↦
      mem_openUnitCube_iff.mpr fun i ↦ by
        rw [cubeReflVec_apply]
        split_ifs
        · have hi := mem_openUnitCube_iff.mp hx_open i
          exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
        · exact mem_openUnitCube_iff.mp hx_open i
    have hrefl_eq : ∀ k ≤ d, u (cubeReflVec x k) = u x := fun k hk ↦ by
      induction k with
      | zero => exact congrArg u (by ext i; simp [cubeReflVec_apply])
      | succ k ih =>
        have hk_lt : k < d := hk
        rw [cubeReflVec_succ_eq x hk_lt]
        by_cases hgt : 1 / 2 < x ⟨k, hk_lt⟩
        · simp only [hgt, ↓reduceIte]
          rw [comp_cubeReflectCoord_eq_on_closedUnitCube hf hu_cont hu_cd hu_pos hu_fr
            hu_pde ⟨k, hk_lt⟩ (mem_closedUnitCube_iff.mpr fun j ↦
              Ioo_subset_Icc_self (mem_openUnitCube_iff.mp (hrefl_mem k) j))]
          exact ih (Nat.le_of_lt hk_lt)
        · simp only [hgt, ↓reduceIte]
          exact ih (Nat.le_of_lt hk_lt)
    let y : EuclideanSpace ℝ (Fin d) := cubeReflVec x d
    have hy_open : y ∈ openUnitCube d := hrefl_mem d
    have hy_eq : u y = u x := hrefl_eq d le_rfl
    have hy_le : ∀ i : Fin d, y i ≤ 1 / 2 := fun i ↦ by
      dsimp [y]; rw [cubeReflVec_apply]
      split_ifs with hgt
      · linarith
      · exact not_lt.mp (fun hc ↦ hgt ⟨i.isLt, hc⟩)
    have hy_ne : y ≠ unitCubeCenter d := by
      intro hyc; apply hne; ext i
      have hci : y i = 1 / 2 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hyc
      dsimp [y] at hci; rw [cubeReflVec_apply] at hci
      simp only [i.isLt, true_and] at hci
      rw [unitCubeCenter_apply]
      split_ifs at hci <;> linarith
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin d, y i₁ < 1 / 2 := by
      by_contra hnot; push Not at hnot
      exact hy_ne (by ext i; rw [unitCubeCenter_apply]; exact le_antisymm (hy_le i) (hnot i))
    have hstep_open : ∀ k, cubeStepVec y k ∈ openUnitCube d := fun k ↦
      mem_openUnitCube_iff.mpr fun i ↦ by
        rw [cubeStepVec_apply]
        split_ifs
        · exact ⟨by norm_num, by norm_num⟩
        · exact mem_openUnitCube_iff.mp hy_open i
    have hstep_mono : ∀ {k : ℕ} (hk : k < d),
        u (cubeStepVec y k) ≤ u (cubeStepVec y (k + 1)) :=
      fun {k} hk ↦ by
        let i₀ : Fin d := ⟨k, hk⟩
        rcases (hy_le i₀).eq_or_lt with h_eq | h_lt
        · have heq : cubeStepVec y (k + 1) = cubeStepVec y k := by
            rw [cubeStepVec_succ_eq y hk, h_eq, sub_self, zero_smul, add_zero]
          rw [heq]
        · rw [cubeStepVec_succ_eq y hk]
          exact (lt_add_single_of_mem_openUnitCube hf hu_cont hu_cd hu_pos hu_fr hu_pde
            i₀ (hstep_open k) (sub_pos.mpr h_lt) (by
              rw [cubeStepVec_apply]; simp [i₀])).le
    have hstep_le : ∀ k ≤ d, u y ≤ u (cubeStepVec y k) := fun k hk ↦ by
      induction k with
      | zero => exact (congrArg u (by ext i; simp [cubeStepVec_apply])).le
      | succ k ih => exact (ih (Nat.le_of_lt hk)).trans (hstep_mono hk)
    have hstrict : u (cubeStepVec y (i₁ : ℕ)) < u (cubeStepVec y ((i₁ : ℕ) + 1)) := by
      rw [cubeStepVec_succ_eq y i₁.isLt]
      exact lt_add_single_of_mem_openUnitCube hf hu_cont hu_cd hu_pos hu_fr hu_pde
        i₁ (hstep_open (i₁ : ℕ)) (sub_pos.mpr hi₁) (by
          rw [cubeStepVec_apply]; simp)
    have htail : ∀ m ≤ d, (i₁ : ℕ) + 1 ≤ m →
        u (cubeStepVec y ((i₁ : ℕ) + 1)) ≤ u (cubeStepVec y m) :=
      fun m hm hge ↦ by
        induction m with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hge) with heq | hlt
          · exact heq ▸ le_rfl
          · exact (ih (Nat.le_of_lt hm) hlt).trans (hstep_mono hm)
    have hend : cubeStepVec y d = unitCubeCenter d := by
      ext i; rw [cubeStepVec_apply, ite_eq_left_iff.mpr (fun h ↦ (h i.isLt).elim),
        unitCubeCenter_apply]
    rw [← hy_eq, ← hend]
    exact ((hstep_le (i₁ : ℕ) i₁.isLt.le).trans_lt hstrict).trans_le (htail d le_rfl i₁.isLt)
  · have hx_fr : x ∈ frontier (openUnitCube d) := by
      rw [frontier_openUnitCube_eq]; exact ⟨hx, hx_open⟩
    rw [hu_fr x hx_fr]
    exact hu_pos _ (unitCubeCenter_mem_openUnitCube d)

/-- The supremum of `u` over `closedUnitCube d` equals `u (unitCubeCenter d)`. -/
theorem sSup_image_closedUnitCube_eq
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closedUnitCube d))
    (hu_cd : ContDiffOn ℝ 2 u (openUnitCube d))
    (hu_pos : ∀ x ∈ openUnitCube d, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (openUnitCube d), u x = 0)
    (hu_pde : ∀ x ∈ openUnitCube d, Δ u x + f (u x) = 0) :
    sSup (u '' closedUnitCube d) = u (unitCubeCenter d) := by
  have hc_mem : unitCubeCenter d ∈ closedUnitCube d :=
    mem_closedUnitCube_iff.mpr fun i ↦ Ioo_subset_Icc_self
      (mem_openUnitCube_iff.mp (unitCubeCenter_mem_openUnitCube d) i)
  have hle : ∀ y ∈ u '' closedUnitCube d, y ≤ u (unitCubeCenter d) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne x (unitCubeCenter d) with rfl | hne
    · exact le_rfl
    · exact (lt_unitCubeCenter_on_closedUnitCube hf hu_cont hu_cd hu_pos hu_fr hu_pde hx hne).le
  exact le_antisymm (csSup_le ⟨u (unitCubeCenter d), unitCubeCenter d, hc_mem, rfl⟩ hle)
    (le_csSup ⟨u (unitCubeCenter d), hle⟩ ⟨unitCubeCenter d, hc_mem, rfl⟩)

/-- **Coordinate permutation symmetry on the unit cube.** Every positive `C²(openUnitCube d) ∩
C(closedUnitCube d)` Dirichlet solution of `Δ u + f(u) = 0` is invariant under arbitrary coordinate
permutations on `closedUnitCube d`. -/
theorem comp_cubePermute_eq_on_closedUnitCube
    {f : ℝ → ℝ}
    (hf : ∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (closedUnitCube d))
    (hu_cd : ContDiffOn ℝ 2 u (openUnitCube d))
    (hu_pos : ∀ x ∈ openUnitCube d, 0 < u x)
    (hu_fr : ∀ x ∈ frontier (openUnitCube d), u x = 0)
    (hu_pde : ∀ x ∈ openUnitCube d, Δ u x + f (u x) = 0)
    (σ : Equiv.Perm (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedUnitCube d) :
    u (cubePermute σ x) = u x := by
  have hswap : ∀ (i j : Fin d), i ≠ j → ∀ z ∈ closedUnitCube d,
      u (cubePermute (Equiv.swap i j) z) = u z := fun i j hij z hz ↦ by
    have hsymm := comp_reflectPlane_eq_of_symm (isOpen_openUnitCube d)
      ⟨unitCubeCenter d, unitCubeCenter_mem_openUnitCube d⟩
      (isBounded_openUnitCube d) (convex_openUnitCube d) (diagUnitVec_norm hij)
      (by rw [infInner_openUnitCube_diag hij, neg_div]
          exact neg_lt_zero.mpr (div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)))
      (fun _ hμ _ hw ↦ reflectPlane_diag_mem_openUnitCube hij
        ⟨(infInner_openUnitCube_diag hij) ▸ hμ.1, hμ.2⟩ hw)
      (fun w hw ↦ by
        rw [reflectPlane_diag_zero_eq hij w]
        exact mem_openUnitCube_iff.mpr fun k ↦ mem_openUnitCube_iff.mp hw (Equiv.swap i j k))
      hf (by rwa [closure_openUnitCube_eq]) hu_cd hu_pos hu_fr hu_pde
    rw [← reflectPlane_diag_zero_eq hij z]
    exact hsymm z (by rwa [closure_openUnitCube_eq])
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => simp
  | swap_mul σ i j hij ih =>
    rw [cubePermute_mul, ih (cubePermute_mem_closedUnitCube (Equiv.swap i j) hx),
      hswap i j hij x hx]

end UnitCubeSymmetry

section SharpnessCounterexamples

/-- **Sharpness counterexample 1 (positivity is indispensable).** On `openUnitCube 1`,
`u(x) = sin(2π x₀)` is a smooth Dirichlet solution of `Δ u + (2π)² u = 0` that changes sign and
violates coordinate reflection symmetry across `1 / 2`. -/
theorem exists_signChanging_solution_openUnitCube_not_symmetric :
    ∃ (u : EuclideanSpace ℝ (Fin 1) → ℝ) (f : ℝ → ℝ),
      (∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
        ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|) ∧
      ContinuousOn u (closedUnitCube 1) ∧
      ContDiffOn ℝ 2 u (openUnitCube 1) ∧
      (∀ x ∈ frontier (openUnitCube 1), u x = 0) ∧
      (∀ x ∈ openUnitCube 1, Δ u x + f (u x) = 0) ∧
      (∃ x ∈ openUnitCube 1, u (cubeReflectCoord 0 x) ≠ u x) ∧
      (∃ x ∈ openUnitCube 1, u x < 0) := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (2 * Real.pi * x 0)
  let f : ℝ → ℝ := fun s ↦ (2 * Real.pi) ^ 2 * s
  refine ⟨u, f, lipschitzOn_Icc_of_contDiff (contDiff_const.mul contDiff_id), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact (Real.continuous_sin.comp
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))).continuousOn
  · have hcoord : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap |>.contDiff.of_le le_top
    exact (Real.contDiff_sin.of_le le_top |>.comp (contDiff_const.mul hcoord)).contDiffOn
  · intro x hx
    rw [frontier_openUnitCube_eq] at hx
    have hcc := mem_closedUnitCube_iff.mp hx.1 0
    have hnot : ¬(x 0 ∈ Set.Ioo 0 1) := fun h0 ↦
      hx.2 (mem_openUnitCube_iff.mpr fun i ↦ by fin_cases i; exact h0)
    rcases lt_or_eq_of_le hcc.1 with hpos | h0
    · have h1 : x 0 = 1 := le_antisymm hcc.2 (not_lt.mp fun hlt ↦ hnot ⟨hpos, hlt⟩)
      simp [u, h1, Real.sin_two_pi]
    · simp [u, ← h0]
  · intro x _
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    have hL : ∀ y : EuclideanSpace ℝ (Fin 1), L y = y 0 := fun _ ↦ rfl
    have hfst : ∀ y : EuclideanSpace ℝ (Fin 1),
        HasFDerivAt u ((2 * Real.pi * Real.cos (2 * Real.pi * y 0)) • L) y := fun y ↦ by
      have hcos := (Real.hasDerivAt_sin (2 * Real.pi * y 0)).comp_hasFDerivAt y
        (L.hasFDerivAt.const_mul (2 * Real.pi))
      exact hcos.congr_fderiv (by ext v; simp [hL]; ring)
    have hsnd : HasFDerivAt (fderiv ℝ u)
        ((-(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * x 0)) • L.smulRight L) x := by
      rw [show fderiv ℝ u = fun y ↦ (2 * Real.pi * Real.cos (2 * Real.pi * y 0)) • L from
        funext fun y ↦ (hfst y).fderiv]
      have hderiv_cos : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ 2 * Real.pi * Real.cos (2 * Real.pi * y 0))
          ((-(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * x 0)) • L) x :=
        (((Real.hasDerivAt_cos (2 * Real.pi * x 0)).comp_hasFDerivAt x
          (L.hasFDerivAt.const_mul (2 * Real.pi))).const_mul (2 * Real.pi)).congr_fderiv (by
            ext v; simp [hL]; ring)
      exact (hderiv_cos.smul_const L).congr_fderiv (by ext v w; simp [hL]; ring)
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
        (EuclideanSpace.basisFun (Fin 1) ℝ)) x,
      Fin.sum_univ_one, iteratedFDeriv_two_apply, hsnd.fderiv]
    simp [u, f, EuclideanSpace.basisFun_apply, hL]
  · let x : EuclideanSpace ℝ (Fin 1) := (1 / 4 : ℝ) • EuclideanSpace.single 0 1
    refine ⟨x, mem_openUnitCube_iff.mpr fun i ↦ by fin_cases i; norm_num [x], ?_⟩
    have hx0 : x 0 = 1 / 4 := by simp [x]
    have hrx0 : cubeReflectCoord 0 x 0 = 3 / 4 := by simp [cubeReflectCoord_apply, hx0]; norm_num
    have hu1 : u x = 1 := by
      dsimp [u]; rw [hx0, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hu2 : u (cubeReflectCoord 0 x) = -1 := by
      dsimp [u]
      rw [hrx0, show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.cos_pi]
    rw [hu1, hu2]
    norm_num
  · let x : EuclideanSpace ℝ (Fin 1) := (3 / 4 : ℝ) • EuclideanSpace.single 0 1
    refine ⟨x, mem_openUnitCube_iff.mpr fun i ↦ by fin_cases i; norm_num [x], ?_⟩
    have hx0 : x 0 = 3 / 4 := by simp [x]
    dsimp [u]
    rw [hx0, show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_pi]
    norm_num

/-- **Sharpness counterexample 2 (homogeneous boundary condition `u = 0` is indispensable).**
On `openUnitCube 1`, `u(x) = 1 + x₀` is positive, smooth, and harmonic (`Δ u + 0 = 0`), yet fails
coordinate reflection symmetry across `1 / 2`. -/
theorem exists_inhomogeneousBoundary_solution_openUnitCube_not_symmetric :
    ∃ (u : EuclideanSpace ℝ (Fin 1) → ℝ) (f : ℝ → ℝ),
      (∀ M : ℝ, 0 ≤ M → ∃ L : ℝ, 0 ≤ L ∧
        ∀ s ∈ Set.Icc 0 M, ∀ t ∈ Set.Icc 0 M, |f s - f t| ≤ L * |s - t|) ∧
      ContinuousOn u (closedUnitCube 1) ∧
      ContDiffOn ℝ 2 u (openUnitCube 1) ∧
      (∀ x ∈ openUnitCube 1, 0 < u x) ∧
      (∀ x ∈ openUnitCube 1, Δ u x + f (u x) = 0) ∧
      (∃ x ∈ openUnitCube 1, u (cubeReflectCoord 0 x) ≠ u x) := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + x 0
  let f : ℝ → ℝ := fun _ ↦ 0
  refine ⟨u, f, lipschitzOn_Icc_of_contDiff contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).continuousOn
  · have hcoord : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap |>.contDiff.of_le le_top
    exact (contDiff_const.add hcoord).contDiffOn
  · intro x hx; linarith [(mem_openUnitCube_iff.mp hx 0).1]
  · intro x _
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    have hfst : ∀ y : EuclideanSpace ℝ (Fin 1), HasFDerivAt u L y := fun y ↦
      ((hasFDerivAt_const (1 : ℝ) y).add L.hasFDerivAt).congr_fderiv (by simp)
    have hsnd : HasFDerivAt (fderiv ℝ u)
        (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
      rw [show fderiv ℝ u = fun _ ↦ L from funext fun y ↦ (hfst y).fderiv]
      exact hasFDerivAt_const L x
    rw [TauCeti.laplacian_eq_traceL, hsnd.fderiv]; simp [f]
  · let x : EuclideanSpace ℝ (Fin 1) := (1 / 4 : ℝ) • EuclideanSpace.single 0 1
    refine ⟨x, mem_openUnitCube_iff.mpr fun i ↦ by fin_cases i; norm_num [x], ?_⟩
    have hx0 : x 0 = 1 / 4 := by simp [x]
    have hrx0 : cubeReflectCoord 0 x 0 = 3 / 4 := by simp [cubeReflectCoord_apply, hx0]; norm_num
    dsimp [u]; rw [hx0, hrx0]; norm_num

end SharpnessCounterexamples

end MovingPlaneSymmetry

end
