/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.LinearMinimization.Basic
public import PaperLib.Analysis.Normed.DualNorm.ConicCombination

/-!
# Linear Minimization Oracles on Minkowski Sums and Conic Dual Balls

Minkowski-sum decomposition of linear minimization oracle (LMO) solution sets, conic-combination
LMO characterization on dual norm balls
`PaperLib.NormedSpace.normUnitBall (PaperLib.NormedSpace.dualNorm q)` where
`q x = ∑ i ∈ s, α i * PaperLib.NormedSpace.dualNorm (p i) x`, binary specializations, and
conic-combination LMO optimization trajectories (`PaperLib.Optimization.IsLmoTrajectory`).

## Main declarations

* `PaperLib.Optimization.lmoSolutionSet_add`,
  `PaperLib.Optimization.lmoSolutionSet_finset_sum_smul`,
  `PaperLib.Optimization.lmoSolutionSet_finset_sum_smul_pos`: Minkowski-sum and weighted finite-sum
  decompositions of `PaperLib.Optimization.lmoSolutionSet`.
* `PaperLib.Optimization.lmoSolutionSet_dualNorm_finset_sum`,
  `PaperLib.Optimization.sum_smul_mem_lmoSolutionSet_dualNorm_finset_sum`,
  `PaperLib.Optimization.lmoSolutionSet_dualNorm_add_smul`,
  `PaperLib.Optimization.add_smul_mem_lmoSolutionSet_dualNorm`: LMO sets and membership for conic
  combinations of dual norm balls.
* `PaperLib.Optimization.isLmoTrajectory_sum_smul`: lifting component-wise norm-ball LMO
  trajectories to a `PaperLib.Optimization.IsLmoTrajectory` on the conic dual norm ball.
-/

public section

noncomputable section

open Set
open scoped Pointwise

namespace PaperLib.Optimization

/-! ### 1. Minkowski-sum LMO decomposition -/

section MinkowskiLmo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Binary Minkowski-sum decomposition of LMO sets:
`lmoSolutionSet (A + B) m = lmoSolutionSet A m + lmoSolutionSet B m`. -/
theorem lmoSolutionSet_add (A B : Set E) (m : E) :
    lmoSolutionSet (A + B) m = lmoSolutionSet A m + lmoSolutionSet B m := by
  ext d
  simp only [mem_lmoSolutionSet_iff, Set.mem_add]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hmin⟩
    refine ⟨a, ⟨ha, fun x hx ↦ ?_⟩, b, ⟨hb, fun y hy ↦ ?_⟩, rfl⟩
    · have h := hmin (x + b) ⟨x, hx, b, hb, rfl⟩
      rw [inner_add_right, inner_add_right] at h
      linarith
    · have h := hmin (a + y) ⟨a, ha, y, hy, rfl⟩
      rw [inner_add_right, inner_add_right] at h
      linarith
  · rintro ⟨a, ⟨ha, hmina⟩, b, ⟨hb, hminb⟩, rfl⟩
    refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_right, inner_add_right]
    exact add_le_add (hmina x hx) (hminb y hy)

/-- Finite Minkowski-sum LMO decomposition with nonnegative weights when each component LMO set is
nonempty (`∀ i ∈ s, 0 ≤ α i` and `∀ i ∈ s, (lmoSolutionSet (S i) m).Nonempty`):
`lmoSolutionSet (∑ i ∈ s, α i • S i) m = ∑ i ∈ s, α i • lmoSolutionSet (S i) m`. -/
theorem lmoSolutionSet_finset_sum_smul {ι : Type*} (s : Finset ι) (α : ι → ℝ) (S : ι → Set E)
    (m : E) (hα : ∀ i ∈ s, 0 ≤ α i) (hlmo : ∀ i ∈ s, (lmoSolutionSet (S i) m).Nonempty) :
    lmoSolutionSet (∑ i ∈ s, α i • S i) m = ∑ i ∈ s, α i • lmoSolutionSet (S i) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change lmoSolutionSet ({0} : Set E) m = {0}
    exact lmoSolutionSet_singleton 0 m
  | insert a t hat ih =>
    have hαa : 0 ≤ α a := hα a (Finset.mem_insert_self a t)
    have hαt : ∀ i ∈ t, 0 ≤ α i := fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    have hlmoa : (lmoSolutionSet (S a) m).Nonempty := hlmo a (Finset.mem_insert_self a t)
    have hlmot : ∀ i ∈ t, (lmoSolutionSet (S i) m).Nonempty :=
      fun i hi ↦ hlmo i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [lmoSolutionSet_add, lmoSolutionSet_smul_nonneg hαa hlmoa, ih hαt hlmot]

/-- Finite Minkowski-sum LMO decomposition with strictly positive weights (without requiring
nonemptiness of component LMO sets):
`lmoSolutionSet (∑ i ∈ s, α i • S i) m = ∑ i ∈ s, α i • lmoSolutionSet (S i) m`. -/
theorem lmoSolutionSet_finset_sum_smul_pos {ι : Type*} (s : Finset ι) (α : ι → ℝ) (S : ι → Set E)
    (m : E) (hα : ∀ i ∈ s, 0 < α i) :
    lmoSolutionSet (∑ i ∈ s, α i • S i) m = ∑ i ∈ s, α i • lmoSolutionSet (S i) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change lmoSolutionSet ({0} : Set E) m = {0}
    exact lmoSolutionSet_singleton 0 m
  | insert a t hat ih =>
    have hαa : 0 < α a := hα a (Finset.mem_insert_self a t)
    have hαt : ∀ i ∈ t, 0 < α i := fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [lmoSolutionSet_add, lmoSolutionSet_smul_pos _ m hαa, ih hαt]

end MinkowskiLmo

/-! ### 2. Conic-combination LMO theorems on dual norm balls -/

section ConicNormLmo

private lemma sum_mem_finset_sum {ι E : Type*} [AddCommMonoid E]
    (s : Finset ι) {f : ι → E} {T : ι → Set E} (hf : ∀ i ∈ s, f i ∈ T i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, T i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Set.mem_zero.mpr rfl
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact Set.add_mem_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Conic-combination LMO decomposition**: for norms `p i` on `s : Finset ι` and nonnegative
weights `α i` with at least one `0 < α i`, putting `q x := ∑ i ∈ s, α i * NormedSpace.dualNorm
(p i) x`, the LMO set of `NormedSpace.normUnitBall (NormedSpace.dualNorm q)` equals the
Minkowski sum `∑ i ∈ s, α i • lmoSolutionSet (NormedSpace.normUnitBall (p i)) m`. -/
theorem lmoSolutionSet_dualNorm_finset_sum {ι : Type*} (s : Finset ι) {α : ι → ℝ} {p : ι → E → ℝ}
    (hp : ∀ i ∈ s, NormedSpace.IsNormFun (p i)) (hα : ∀ i ∈ s, 0 ≤ α i)
    (hpos : ∃ i ∈ s, 0 < α i) (m : E) :
    lmoSolutionSet (NormedSpace.normUnitBall (NormedSpace.dualNorm
        (fun x ↦ ∑ i ∈ s, α i * NormedSpace.dualNorm (p i) x))) m =
      ∑ i ∈ s, α i • lmoSolutionSet (NormedSpace.normUnitBall (p i)) m := by
  have hdual : ∀ i ∈ s, NormedSpace.IsNormFun (NormedSpace.dualNorm (p i)) :=
    fun i hi ↦ (hp i hi).isNormFun_dualNorm
  have hball : NormedSpace.normUnitBall (NormedSpace.dualNorm
      (fun x ↦ ∑ i ∈ s, α i * NormedSpace.dualNorm (p i) x)) =
      ∑ i ∈ s, α i • NormedSpace.normUnitBall (p i) := by
    rw [NormedSpace.normUnitBall_dualNorm_finset_sum s hdual hα hpos]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(hp i hi).normUnitBall_dualNorm_dualNorm]
  rw [hball]
  exact lmoSolutionSet_finset_sum_smul s α (fun i ↦ NormedSpace.normUnitBall (p i)) m hα
    fun i hi ↦ lmoSolutionSet_normUnitBall_nonempty (hp i hi) m

/-- Membership corollary of `PaperLib.Optimization.lmoSolutionSet_dualNorm_finset_sum`: any
weighted combination `∑ i ∈ s, α i • d i` of component norm-ball LMO witnesses `d i` belongs to the
LMO set of the conic dual norm ball `NormedSpace.normUnitBall (NormedSpace.dualNorm q)`. -/
theorem sum_smul_mem_lmoSolutionSet_dualNorm_finset_sum {ι : Type*} (s : Finset ι) {α : ι → ℝ}
    {p : ι → E → ℝ} (hp : ∀ i ∈ s, NormedSpace.IsNormFun (p i)) (hα : ∀ i ∈ s, 0 ≤ α i)
    (hpos : ∃ i ∈ s, 0 < α i) {m : E} {d : ι → E}
    (hd : ∀ i ∈ s, d i ∈ lmoSolutionSet (NormedSpace.normUnitBall (p i)) m) :
    (∑ i ∈ s, α i • d i) ∈
      lmoSolutionSet (NormedSpace.normUnitBall (NormedSpace.dualNorm
        (fun x ↦ ∑ i ∈ s, α i * NormedSpace.dualNorm (p i) x))) m := by
  rw [lmoSolutionSet_dualNorm_finset_sum s hp hα hpos m]
  exact sum_mem_finset_sum s fun i hi ↦ Set.smul_mem_smul_set (hd i hi)

/-- Binary conic-combination LMO decomposition for `α ≥ 0`, `β ≥ 0`, and `0 < α ∨ 0 < β`. -/
theorem lmoSolutionSet_dualNorm_add_smul {p₁ p₂ : E → ℝ} (hp₁ : NormedSpace.IsNormFun p₁)
    (hp₂ : NormedSpace.IsNormFun p₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hpos : 0 < α ∨ 0 < β) (m : E) :
    lmoSolutionSet (NormedSpace.normUnitBall (NormedSpace.dualNorm
        (fun x ↦ α * NormedSpace.dualNorm p₁ x + β * NormedSpace.dualNorm p₂ x))) m =
      α • lmoSolutionSet (NormedSpace.normUnitBall p₁) m +
        β • lmoSolutionSet (NormedSpace.normUnitBall p₂) m := by
  have hball : NormedSpace.normUnitBall (NormedSpace.dualNorm
      (fun x ↦ α * NormedSpace.dualNorm p₁ x + β * NormedSpace.dualNorm p₂ x)) =
      α • NormedSpace.normUnitBall p₁ + β • NormedSpace.normUnitBall p₂ := by
    rw [NormedSpace.normUnitBall_dualNorm_add_smul hp₁.isNormFun_dualNorm
      hp₂.isNormFun_dualNorm hα hβ hpos,
      hp₁.normUnitBall_dualNorm_dualNorm, hp₂.normUnitBall_dualNorm_dualNorm]
  rw [hball, lmoSolutionSet_add,
    lmoSolutionSet_smul_nonneg hα (lmoSolutionSet_normUnitBall_nonempty hp₁ m),
    lmoSolutionSet_smul_nonneg hβ (lmoSolutionSet_normUnitBall_nonempty hp₂ m)]

/-- Binary conic-combination LMO membership corollary for `α ≥ 0`, `β ≥ 0`, and `0 < α ∨ 0 < β`.
-/
theorem add_smul_mem_lmoSolutionSet_dualNorm {p₁ p₂ : E → ℝ} (hp₁ : NormedSpace.IsNormFun p₁)
    (hp₂ : NormedSpace.IsNormFun p₂) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hpos : 0 < α ∨ 0 < β) {m d₁ d₂ : E}
    (hd₁ : d₁ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) m)
    (hd₂ : d₂ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₂) m) :
    α • d₁ + β • d₂ ∈
      lmoSolutionSet (NormedSpace.normUnitBall (NormedSpace.dualNorm
        (fun x ↦ α * NormedSpace.dualNorm p₁ x + β * NormedSpace.dualNorm p₂ x))) m := by
  rw [lmoSolutionSet_dualNorm_add_smul hp₁ hp₂ hα hβ hpos m]
  exact Set.add_mem_add (Set.smul_mem_smul_set hd₁) (Set.smul_mem_smul_set hd₂)

/-- **Conic-combination LMO trajectory lifting**: if `X : ℕ → E` evolves via
`X (t + 1) = X t + γ t • ∑ i ∈ s, α i • d t i` where each `d t i` belongs to the component
LMO set `lmoSolutionSet (NormedSpace.normUnitBall (p i)) (m t)` along the momentum-aggregated
direction `m t`, then `X` is a `PaperLib.Optimization.IsLmoTrajectory` on the conic dual norm ball
`NormedSpace.normUnitBall (NormedSpace.dualNorm q)`. -/
theorem isLmoTrajectory_sum_smul {ι : Type*} (s : Finset ι) {p : ι → E → ℝ}
    (hp : ∀ i ∈ s, NormedSpace.IsNormFun (p i)) {α : ι → ℝ} (hα : ∀ i ∈ s, 0 ≤ α i)
    (hpos : ∃ i ∈ s, 0 < α i) (mode : MomentumMode) (β : ℝ) (γ : ℕ → ℝ) (g : ℕ → E → E)
    (b₀ : E) (X : ℕ → E) (d : ℕ → ι → E)
    (hX : ∀ t : ℕ, X (t + 1) = X t + γ t • ∑ i ∈ s, α i • d t i)
    (hd : ∀ t : ℕ, ∀ i ∈ s, d t i ∈ lmoSolutionSet (NormedSpace.normUnitBall (p i))
      (effectiveDirection mode β (momentumBuffer β b₀ (fun k ↦ g k (X k)) t) (g t (X t)))) :
    IsLmoTrajectory mode β γ
      (NormedSpace.normUnitBall (NormedSpace.dualNorm
        (fun x ↦ ∑ i ∈ s, α i * NormedSpace.dualNorm (p i) x))) g b₀ X := by
  rw [isLmoTrajectory_iff]
  intro t
  exact ⟨∑ i ∈ s, α i • d t i, sum_smul_mem_lmoSolutionSet_dualNorm_finset_sum s hp hα hpos (hd t),
    hX t⟩

end ConicNormLmo

end PaperLib.Optimization

end
