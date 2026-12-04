/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.DualNorm.Basic

/-!
# Linear Minimization Oracles, Norm-Ball Duality, and Momentum Buffers

Linear minimization oracle (LMO) solution sets `PaperLib.Optimization.lmoSolutionSet`, algebraic
set operations (empty set, singletons, negation, positive/nonnegative scaling), dual-norm
attainment characterizations on closed norm balls `PaperLib.NormedSpace.normUnitBall p`, Euclidean
uniqueness away from zero, and discrete momentum-buffer / LMO optimization trajectories
(`PaperLib.Optimization.MomentumMode`, `PaperLib.Optimization.momentumStep`,
`PaperLib.Optimization.momentumBuffer`, `PaperLib.Optimization.effectiveDirection`,
`PaperLib.Optimization.IsLmoTrajectory`).

## Main declarations

* `PaperLib.Optimization.lmoSolutionSet`, `PaperLib.Optimization.lmoSolutionSet_def`,
  `PaperLib.Optimization.mem_lmoSolutionSet_iff`, `PaperLib.Optimization.lmoSolutionSet_subset`,
  `PaperLib.Optimization.linearModel_le_of_mem_lmoSolutionSet`,
  `PaperLib.Optimization.lmoSolutionSet_empty`, `PaperLib.Optimization.lmoSolutionSet_singleton`,
  `PaperLib.Optimization.lmoSolutionSet_zero`, `PaperLib.Optimization.lmoSolutionSet_neg`,
  `PaperLib.Optimization.lmoSolutionSet_neg_dir`, `PaperLib.Optimization.lmoSolutionSet_smul_pos`,
  `PaperLib.Optimization.lmoSolutionSet_smul_nonneg`,
  `PaperLib.Optimization.lmoSolutionSet_smul_dir_pos`.
* `PaperLib.Optimization.lmoSolutionSet_normUnitBall`,
  `PaperLib.Optimization.mem_lmoSolutionSet_normUnitBall_iff`,
  `PaperLib.Optimization.lmoSolutionSet_normUnitBall_nonempty`,
  `PaperLib.Optimization.lmoSolutionSet_const_mul_normUnitBall`,
  `PaperLib.Optimization.mem_lmoSolutionSet_normUnitBall_self`,
  `PaperLib.Optimization.eq_neg_inv_norm_smul_of_mem_lmoSolutionSet_norm`,
  `PaperLib.Optimization.lmoSolutionSet_normUnitBall_self_of_ne_zero`.
* `PaperLib.Optimization.MomentumMode`, `PaperLib.Optimization.momentumStep`,
  `PaperLib.Optimization.momentumStep_def`, `PaperLib.Optimization.momentumBuffer`,
  `PaperLib.Optimization.momentumBuffer_def`, `PaperLib.Optimization.momentumBuffer_zero`,
  `PaperLib.Optimization.momentumBuffer_succ`, `PaperLib.Optimization.effectiveDirection`,
  `PaperLib.Optimization.effectiveDirection_def`, `PaperLib.Optimization.effectiveDirection_none`,
  `PaperLib.Optimization.effectiveDirection_heavyBall`,
  `PaperLib.Optimization.effectiveDirection_approxNesterov`,
  `PaperLib.Optimization.IsLmoTrajectory`, `PaperLib.Optimization.isLmoTrajectory_def`,
  `PaperLib.Optimization.isLmoTrajectory_iff`, `PaperLib.Optimization.IsLmoTrajectory.exists_step`.
* `PaperLib.Optimization.exists_lmo_witness_euclidean_fin_two`: concrete
  `EuclideanSpace ℝ (Fin 2)` witness verifying `lmoSolutionSet`, negation duality, Euclidean
  uniqueness (and `m = 0` sharpness), non-uniqueness of the $\ell_1$-ball LMO, nonemptiness
  sharpness in `lmoSolutionSet_smul_nonneg`, and a two-step heavy-ball `IsLmoTrajectory`.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace RealInnerProductSpace Pointwise

namespace PaperLib.Optimization

/-! ### 1. Linear minimization oracle sets and basic algebra -/

section LmoBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear minimization oracle (LMO) solution set of a constraint set `S : Set E` along
direction `m : E`: `{d ∈ S | ∀ y ∈ S, ⟪m, d⟫_ℝ ≤ ⟪m, y⟫_ℝ}`. -/
@[expose] def lmoSolutionSet (S : Set E) (m : E) : Set E :=
  {d ∈ S | ∀ y ∈ S, ⟪m, d⟫_ℝ ≤ ⟪m, y⟫_ℝ}

/-- Definitional expansion of `PaperLib.Optimization.lmoSolutionSet`. -/
theorem lmoSolutionSet_def (S : Set E) (m : E) :
    lmoSolutionSet S m = {d ∈ S | ∀ y ∈ S, ⟪m, d⟫_ℝ ≤ ⟪m, y⟫_ℝ} := rfl

/-- Membership characterization for `PaperLib.Optimization.lmoSolutionSet`. -/
@[grind =]
theorem mem_lmoSolutionSet_iff {S : Set E} {m d : E} :
    d ∈ lmoSolutionSet S m ↔ d ∈ S ∧ ∀ y ∈ S, ⟪m, d⟫_ℝ ≤ ⟪m, y⟫_ℝ := Iff.rfl

/-- Every LMO solution lies in the constraint set `S`. -/
theorem lmoSolutionSet_subset (S : Set E) (m : E) : lmoSolutionSet S m ⊆ S :=
  fun _ hd ↦ hd.1

/-- Any LMO solution `d ∈ lmoSolutionSet S m` minimizes the linear model `⟪m, ·⟫_ℝ` over `S`. -/
theorem linearModel_le_of_mem_lmoSolutionSet {S : Set E} {m d y : E}
    (hd : d ∈ lmoSolutionSet S m) (hy : y ∈ S) : ⟪m, d⟫_ℝ ≤ ⟪m, y⟫_ℝ :=
  hd.2 y hy

/-- The LMO set of the empty set is empty. -/
@[simp]
theorem lmoSolutionSet_empty (m : E) : lmoSolutionSet (∅ : Set E) m = ∅ := by
  ext d; simp [mem_lmoSolutionSet_iff]

/-- The LMO set of a singleton `{x}` is `{x}`. -/
@[simp]
theorem lmoSolutionSet_singleton (x m : E) : lmoSolutionSet ({x} : Set E) m = {x} := by
  ext d
  simp only [mem_lmoSolutionSet_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun y hy ↦ by rw [h, hy]⟩⟩

/-- At the zero direction `0`, every feasible point belongs to `lmoSolutionSet S 0`. -/
@[simp]
theorem lmoSolutionSet_zero (S : Set E) : lmoSolutionSet S 0 = S := by
  ext d; simp [mem_lmoSolutionSet_iff]

/-- Negating the constraint set flips the sign of both the direction and the LMO set:
`lmoSolutionSet (-S) m = -lmoSolutionSet S (-m)`. -/
theorem lmoSolutionSet_neg (S : Set E) (m : E) :
    lmoSolutionSet (-S) m = -lmoSolutionSet S (-m) := by
  ext d
  simp only [mem_lmoSolutionSet_iff, Set.mem_neg]
  refine ⟨fun ⟨hd, hmin⟩ ↦ ⟨hd, fun y hy ↦ ?_⟩, fun ⟨hd, hmin⟩ ↦ ⟨hd, fun y hy ↦ ?_⟩⟩
  · have h := hmin (-y) (by simpa only [Set.mem_neg, neg_neg] using hy)
    simp only [inner_neg_left, inner_neg_right, neg_neg] at h ⊢
    linarith
  · have h := hmin (-y) hy
    simp only [inner_neg_left, inner_neg_right, neg_neg] at h
    exact h

/-- Negating the direction negates the LMO of the negated constraint set:
`lmoSolutionSet S (-m) = -lmoSolutionSet (-S) m`. -/
theorem lmoSolutionSet_neg_dir (S : Set E) (m : E) :
    lmoSolutionSet S (-m) = -lmoSolutionSet (-S) m := by
  have h := congrArg (- ·) (lmoSolutionSet_neg S m)
  rw [neg_neg] at h
  exact h.symm

/-- Positive scaling of the constraint set commutes with `lmoSolutionSet`:
`lmoSolutionSet (c • S) m = c • lmoSolutionSet S m` for `0 < c`. -/
theorem lmoSolutionSet_smul_pos (S : Set E) (m : E) {c : ℝ} (hc : 0 < c) :
    lmoSolutionSet (c • S) m = c • lmoSolutionSet S m := by
  ext d
  simp only [mem_lmoSolutionSet_iff, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  refine ⟨fun ⟨hd, hmin⟩ ↦ ⟨hd, fun y hy ↦ ?_⟩, fun ⟨hd, hmin⟩ ↦ ⟨hd, fun y hy ↦ ?_⟩⟩
  · have h := hmin (c • y) (by simpa only [inv_smul_smul₀ hc.ne'] using hy)
    rw [inner_smul_right] at h
    rw [inner_smul_right, inv_mul_le_iff₀ hc]
    exact h
  · have h := mul_le_mul_of_nonneg_left (hmin (c⁻¹ • y) hy) hc.le
    rw [← inner_smul_right, ← inner_smul_right, smul_inv_smul₀ hc.ne',
      smul_inv_smul₀ hc.ne'] at h
    exact h

/-- Nonnegative scaling of the constraint set commutes with `lmoSolutionSet` whenever
`lmoSolutionSet S m` is nonempty
(`0 ≤ c → (lmoSolutionSet S m).Nonempty → lmoSolutionSet (c • S) m = c • lmoSolutionSet S m`).
-/
theorem lmoSolutionSet_smul_nonneg {S : Set E} {m : E} {c : ℝ} (hc : 0 ≤ c)
    (hne : (lmoSolutionSet S m).Nonempty) : lmoSolutionSet (c • S) m = c • lmoSolutionSet S m := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · obtain ⟨d, hd⟩ := hne
    have hS : S.Nonempty := ⟨d, hd.1⟩
    rw [Set.zero_smul_set hS, Set.zero_smul_set ⟨d, hd⟩, ← Set.singleton_zero,
      lmoSolutionSet_singleton]
  · exact lmoSolutionSet_smul_pos S m hc_pos

/-- Positive scaling of the linear direction leaves `lmoSolutionSet S m` invariant. -/
theorem lmoSolutionSet_smul_dir_pos (S : Set E) (m : E) {c : ℝ} (hc : 0 < c) :
    lmoSolutionSet S (c • m) = lmoSolutionSet S m := by
  ext d
  simp only [mem_lmoSolutionSet_iff, inner_smul_left, RCLike.conj_to_real]
  exact and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hc

end LmoBasic

/-! ### 2. Norm-ball LMO characterization and Euclidean uniqueness -/

section NormBallLmo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive scaling of a norm functional scales the norm-ball LMO set inversely:
`lmoSolutionSet (NormedSpace.normUnitBall (fun x ↦ c * p x)) m =
  c⁻¹ • lmoSolutionSet (NormedSpace.normUnitBall p) m` for `0 < c`. -/
theorem lmoSolutionSet_const_mul_normUnitBall {p : E → ℝ} (hp : NormedSpace.IsNormFun p) {c : ℝ}
    (hc : 0 < c) (m : E) :
    lmoSolutionSet (NormedSpace.normUnitBall (fun x ↦ c * p x)) m =
      c⁻¹ • lmoSolutionSet (NormedSpace.normUnitBall p) m := by
  have hball : NormedSpace.normUnitBall (fun x ↦ c * p x) =
      c⁻¹ • NormedSpace.normUnitBall p := by
    ext x
    simp only [NormedSpace.mem_normUnitBall_iff,
      Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv, hp.smul, abs_of_pos hc]
  rw [hball, lmoSolutionSet_smul_pos _ m (inv_pos.mpr hc)]

/-- For the ambient Euclidean norm `norm`, `-(‖m‖⁻¹ • m)` always belongs to
`lmoSolutionSet (NormedSpace.normUnitBall norm) m` (reducing to `0` at `m = 0`). -/
theorem mem_lmoSolutionSet_normUnitBall_self (m : E) :
    -(‖m‖⁻¹ • m) ∈ lmoSolutionSet (NormedSpace.normUnitBall (norm : E → ℝ)) m := by
  rw [mem_lmoSolutionSet_iff, NormedSpace.mem_normUnitBall_iff]
  by_cases hm : m = 0
  · subst hm; simp
  · have hnm : 0 < ‖m‖ := norm_pos_iff.mpr hm
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnm.le),
        inv_mul_cancel₀ hnm.ne']
    · have hy1 : ‖y‖ ≤ 1 := NormedSpace.mem_normUnitBall_iff.mp hy
      have hcs : -⟪m, y⟫_ℝ ≤ ‖m‖ := by
        calc -⟪m, y⟫_ℝ = ⟪m, -y⟫_ℝ := (inner_neg_right m y).symm
          _ ≤ ‖m‖ * ‖-y‖ := real_inner_le_norm m (-y)
          _ = ‖m‖ * ‖y‖ := by rw [norm_neg]
          _ ≤ ‖m‖ * 1 := mul_le_mul_of_nonneg_left hy1 hnm.le
          _ = ‖m‖ := mul_one _
      have hself : ⟪m, -(‖m‖⁻¹ • m)⟫_ℝ = -‖m‖ := by
        rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hnm.ne', one_mul]
      linarith

/-- Uniqueness of the Euclidean norm-ball LMO when `m ≠ 0`: any element of
`lmoSolutionSet (NormedSpace.normUnitBall norm) m` equals `-(‖m‖⁻¹ • m)`. -/
theorem eq_neg_inv_norm_smul_of_mem_lmoSolutionSet_norm {m d : E} (hm : m ≠ 0)
    (hd : d ∈ lmoSolutionSet (NormedSpace.normUnitBall (norm : E → ℝ)) m) :
    d = -(‖m‖⁻¹ • m) := by
  have hnm : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hd1 : ‖d‖ ≤ 1 := NormedSpace.mem_normUnitBall_iff.mp hd.1
  have hself : -(‖m‖⁻¹ • m) ∈ NormedSpace.normUnitBall (norm : E → ℝ) :=
    (mem_lmoSolutionSet_normUnitBall_self m).1
  have hmin := hd.2 (-(‖m‖⁻¹ • m)) hself
  rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hnm.ne', one_mul] at hmin
  have hsq_le : ‖d + ‖m‖⁻¹ • m‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnm.le),
      inv_mul_cancel₀ hnm.ne', inner_smul_right, real_inner_comm]
    have hd_sq : ‖d‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg d]
    have hinv_le : ‖m‖⁻¹ * ⟪m, d⟫_ℝ ≤ -1 := by
      calc ‖m‖⁻¹ * ⟪m, d⟫_ℝ ≤ ‖m‖⁻¹ * (-‖m‖) :=
            mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hnm.le)
        _ = -1 := by rw [mul_neg, inv_mul_cancel₀ hnm.ne']
    nlinarith
  have hzero : d + ‖m‖⁻¹ • m = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  exact eq_neg_of_add_eq_zero_left hzero

/-- For nonzero `m`, the Euclidean norm-ball LMO set is the singleton `{-(‖m‖⁻¹ • m)}`. -/
theorem lmoSolutionSet_normUnitBall_self_of_ne_zero {m : E} (hm : m ≠ 0) :
    lmoSolutionSet (NormedSpace.normUnitBall (norm : E → ℝ)) m = {-(‖m‖⁻¹ • m)} := by
  ext d
  exact ⟨fun hd ↦ eq_neg_inv_norm_smul_of_mem_lmoSolutionSet_norm hm hd,
    fun hd ↦ hd ▸ mem_lmoSolutionSet_normUnitBall_self m⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Membership characterization for the LMO set of a norm ball `NormedSpace.normUnitBall p`:
`d ∈ lmoSolutionSet (NormedSpace.normUnitBall p) m` iff
`p d ≤ 1 ∧ ⟪m, -d⟫_ℝ = NormedSpace.dualNorm p m`. -/
theorem mem_lmoSolutionSet_normUnitBall_iff {p : E → ℝ} (hp : NormedSpace.IsNormFun p)
    {m d : E} :
    d ∈ lmoSolutionSet (NormedSpace.normUnitBall p) m ↔
      p d ≤ 1 ∧ ⟪m, -d⟫_ℝ = NormedSpace.dualNorm p m := by
  rw [mem_lmoSolutionSet_iff, NormedSpace.mem_normUnitBall_iff]
  refine ⟨fun ⟨hd, hmin⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, heq⟩ ↦ ⟨hd, fun y hy ↦ ?_⟩⟩
  · have hd_ball : d ∈ NormedSpace.normUnitBall p := NormedSpace.mem_normUnitBall_iff.mpr hd
    have hle : ⟪m, -d⟫_ℝ ≤ NormedSpace.dualNorm p m :=
      hp.le_dualNorm_of_mem_normUnitBall m (hp.neg_mem_normUnitBall_iff.mpr hd_ball)
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := hp.exists_mem_normUnitBall_inner_eq_dualNorm m
    have hge := hmin (-y₀) (hp.neg_mem_normUnitBall_iff.mpr hy₀)
    rw [inner_neg_right] at hge hle ⊢
    linarith
  · have hle := hp.le_dualNorm_of_mem_normUnitBall m (hp.neg_mem_normUnitBall_iff.mpr hy)
    rw [inner_neg_right, ← heq, inner_neg_right] at hle
    linarith

/-- Characterization of the LMO set of a norm unit ball via negated dual-norm maximizers:
`lmoSolutionSet (NormedSpace.normUnitBall p) m =
  - {d ∈ NormedSpace.normUnitBall p | ⟪m, d⟫_ℝ = NormedSpace.dualNorm p m}`. -/
theorem lmoSolutionSet_normUnitBall {p : E → ℝ} (hp : NormedSpace.IsNormFun p) (m : E) :
    lmoSolutionSet (NormedSpace.normUnitBall p) m =
      - {d ∈ NormedSpace.normUnitBall p | ⟪m, d⟫_ℝ = NormedSpace.dualNorm p m} := by
  ext d
  rw [mem_lmoSolutionSet_normUnitBall_iff hp, Set.mem_neg, Set.mem_ofPred_eq]
  simp only [NormedSpace.mem_normUnitBall_iff, hp.neg]

/-- The LMO set of any finite-dimensional norm unit ball is nonempty. -/
theorem lmoSolutionSet_normUnitBall_nonempty {p : E → ℝ} (hp : NormedSpace.IsNormFun p) (m : E) :
    (lmoSolutionSet (NormedSpace.normUnitBall p) m).Nonempty := by
  obtain ⟨y, hy, hy_eq⟩ := hp.exists_mem_normUnitBall_inner_eq_dualNorm m
  refine ⟨-y, (mem_lmoSolutionSet_normUnitBall_iff hp).mpr ⟨?_, ?_⟩⟩
  · exact NormedSpace.mem_normUnitBall_iff.mp (hp.neg_mem_normUnitBall_iff.mpr hy)
  · simpa only [neg_neg] using hy_eq

end FiniteDimensional

end NormBallLmo

/-! ### 3. Momentum buffers and LMO optimization trajectories -/

/-- Momentum aggregation mode used to form the LMO search direction from the buffer `b` and current
gradient `g`. -/
inductive MomentumMode
  /-- Standard gradient without momentum (`m = g`). -/
  | none
  /-- Heavy-ball exponential moving average direction (`m = b`). -/
  | heavyBall
  /-- Approximate Nesterov extrapolation direction (`m = g + β • b`). -/
  | approxNesterov
  deriving DecidableEq, Repr

section Momentum

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Single exponential moving average update `β • b + (1 - β) • g` for a momentum buffer. -/
@[expose] def momentumStep (β : ℝ) (b g : E) : E :=
  β • b + (1 - β) • g

/-- Definitional expansion of `PaperLib.Optimization.momentumStep`. -/
theorem momentumStep_def (β : ℝ) (b g : E) :
    momentumStep β b g = β • b + (1 - β) • g := rfl

/-- At `β = 0`, `momentumStep` reduces to the current gradient `g`. -/
@[simp, grind =]
theorem momentumStep_zero (b g : E) : momentumStep 0 b g = g := by
  simp [momentumStep_def]

/-- At `β = 1`, `momentumStep` preserves the previous buffer `b`. -/
@[simp, grind =]
theorem momentumStep_one (b g : E) : momentumStep 1 b g = b := by
  simp [momentumStep_def]

/-- Recursive momentum buffer sequence generated from initial buffer `b₀` and gradient stream
`g : ℕ → E`: `b 0 = momentumStep β b₀ (g 0)` and
`b (t + 1) = momentumStep β (b t) (g (t + 1))`. -/
@[expose] def momentumBuffer (β : ℝ) (b₀ : E) (g : ℕ → E) : ℕ → E
  | 0 => momentumStep β b₀ (g 0)
  | t + 1 => momentumStep β (momentumBuffer β b₀ g t) (g (t + 1))

/-- Recursive characterization of `PaperLib.Optimization.momentumBuffer`. -/
theorem momentumBuffer_def (β : ℝ) (b₀ : E) (g : ℕ → E) (t : ℕ) :
    momentumBuffer β b₀ g t =
      match t with
      | 0 => momentumStep β b₀ (g 0)
      | k + 1 => momentumStep β (momentumBuffer β b₀ g k) (g (k + 1)) := by
  cases t <;> rfl

/-- Initial step `t = 0` of `PaperLib.Optimization.momentumBuffer`. -/
@[simp, grind =]
theorem momentumBuffer_zero (β : ℝ) (b₀ : E) (g : ℕ → E) :
    momentumBuffer β b₀ g 0 = momentumStep β b₀ (g 0) := rfl

/-- Inductive step `t + 1` of `PaperLib.Optimization.momentumBuffer`. -/
@[simp, grind =]
theorem momentumBuffer_succ (β : ℝ) (b₀ : E) (g : ℕ → E) (t : ℕ) :
    momentumBuffer β b₀ g (t + 1) =
      momentumStep β (momentumBuffer β b₀ g t) (g (t + 1)) := rfl

/-- Effective search direction passed to the LMO oracle under `mode : MomentumMode`. -/
@[expose] def effectiveDirection (mode : MomentumMode) (β : ℝ) (b g : E) : E :=
  match mode with
  | .none => g
  | .heavyBall => b
  | .approxNesterov => g + β • b

/-- Definitional expansion of `PaperLib.Optimization.effectiveDirection`. -/
theorem effectiveDirection_def (mode : MomentumMode) (β : ℝ) (b g : E) :
    effectiveDirection mode β b g =
      match mode with
      | .none => g
      | .heavyBall => b
      | .approxNesterov => g + β • b := rfl

/-- Evaluation of `PaperLib.Optimization.effectiveDirection` in mode `MomentumMode.none`. -/
@[simp, grind =]
theorem effectiveDirection_none (β : ℝ) (b g : E) :
    effectiveDirection .none β b g = g := rfl

/-- Evaluation of `PaperLib.Optimization.effectiveDirection` in mode `MomentumMode.heavyBall`. -/
@[simp, grind =]
theorem effectiveDirection_heavyBall (β : ℝ) (b g : E) :
    effectiveDirection .heavyBall β b g = b := rfl

/-- Evaluation of `PaperLib.Optimization.effectiveDirection` in mode
`MomentumMode.approxNesterov`. -/
@[simp, grind =]
theorem effectiveDirection_approxNesterov (β : ℝ) (b g : E) :
    effectiveDirection .approxNesterov β b g = g + β • b := rfl

end Momentum

section Trajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate asserting that `X : ℕ → E` is a valid LMO optimization trajectory on `S : Set E`
under momentum mode `mode`, decay `β`, step sizes `γ : ℕ → ℝ`, gradient map `g : ℕ → E → E`, and
initial buffer `b₀`: at each step `t`, `X (t + 1) = X t + γ t • d` for some
`d ∈ lmoSolutionSet S (m t)`, where `m t = effectiveDirection mode β (b t) (g t (X t))` and
`b t = momentumBuffer β b₀ (fun k ↦ g k (X k)) t`. -/
@[expose] def IsLmoTrajectory (mode : MomentumMode) (β : ℝ) (γ : ℕ → ℝ) (S : Set E)
    (g : ℕ → E → E) (b₀ : E) (X : ℕ → E) : Prop :=
  ∀ t : ℕ, ∃ d ∈ lmoSolutionSet S
    (effectiveDirection mode β (momentumBuffer β b₀ (fun k ↦ g k (X k)) t) (g t (X t))),
    X (t + 1) = X t + γ t • d

/-- Definitional expansion of `PaperLib.Optimization.IsLmoTrajectory`. -/
theorem isLmoTrajectory_def (mode : MomentumMode) (β : ℝ) (γ : ℕ → ℝ) (S : Set E)
    (g : ℕ → E → E) (b₀ : E) (X : ℕ → E) :
    IsLmoTrajectory mode β γ S g b₀ X =
      ∀ t : ℕ, ∃ d ∈ lmoSolutionSet S
        (effectiveDirection mode β (momentumBuffer β b₀ (fun k ↦ g k (X k)) t) (g t (X t))),
        X (t + 1) = X t + γ t • d := rfl

/-- Characterization of `PaperLib.Optimization.IsLmoTrajectory`. -/
@[grind =]
theorem isLmoTrajectory_iff {mode : MomentumMode} {β : ℝ} {γ : ℕ → ℝ} {S : Set E}
    {g : ℕ → E → E} {b₀ : E} {X : ℕ → E} :
    IsLmoTrajectory mode β γ S g b₀ X ↔
      ∀ t : ℕ, ∃ d ∈ lmoSolutionSet S
        (effectiveDirection mode β (momentumBuffer β b₀ (fun k ↦ g k (X k)) t) (g t (X t))),
        X (t + 1) = X t + γ t • d := Iff.rfl

/-- Extraction of the step `t` LMO witness from `IsLmoTrajectory`. -/
theorem IsLmoTrajectory.exists_step {mode : MomentumMode} {β : ℝ} {γ : ℕ → ℝ} {S : Set E}
    {g : ℕ → E → E} {b₀ : E} {X : ℕ → E}
    (h : IsLmoTrajectory mode β γ S g b₀ X) (t : ℕ) :
    ∃ d ∈ lmoSolutionSet S
      (effectiveDirection mode β (momentumBuffer β b₀ (fun k ↦ g k (X k)) t) (g t (X t))),
      X (t + 1) = X t + γ t • d :=
  h t

end Trajectory

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 2)` witnesses -/

section Witnesses

private noncomputable def twoStepHeavyBallState
    (g : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => (0, momentumStep (1 / 2) 0 (g 0 0))
  | t + 1 =>
    let st := twoStepHeavyBallState g t
    let x' := st.1 + (-(‖st.2‖⁻¹ • st.2))
    (x', momentumStep (1 / 2) st.2 (g (t + 1) x'))

private lemma twoStepHeavyBallState_snd
    (g : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    (twoStepHeavyBallState g t).2 =
      momentumBuffer (1 / 2) 0 (fun k ↦ g k (twoStepHeavyBallState g k).1) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change momentumStep (1 / 2) (twoStepHeavyBallState g k).2
        (g (k + 1) (twoStepHeavyBallState g (k + 1)).1) =
      momentumStep (1 / 2)
        (momentumBuffer (1 / 2) 0 (fun j ↦ g j (twoStepHeavyBallState g j).1) k)
        (g (k + 1) (twoStepHeavyBallState g (k + 1)).1)
    rw [ih]

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witnesses for linear minimization sets:
1. For the $\ell_1$ norm `p₁ x = |x 0| + |x 1|`, `lmoSolutionSet` at `(1, 1)` contains both
   `(-1, 0)` and `(0, -1)` (non-uniqueness), and at `m₁ = (2, -1)` obeys negation duality
   `(-1, 0) ∈ lmoSolutionSet (normUnitBall p₁) m₁` and
   `(1, 0) ∈ lmoSolutionSet (normUnitBall p₁) (-m₁)`.
2. For the Euclidean norm `norm` at `m₂ = (3, 4)`, `lmoSolutionSet (normUnitBall norm) m₂` equals
   the singleton `{(-3/5, -4/5)}`, whereas at `m = 0` both `(1, 0)` and `(0, 1)` lie in
   `lmoSolutionSet (normUnitBall norm) 0` (sharpness of `m ≠ 0`).
3. On `Set.univ` with `m₁`, `lmoSolutionSet_smul_nonneg` fails at `c = 0` because
   `lmoSolutionSet Set.univ m₁ = ∅` (sharpness of `(lmoSolutionSet S m).Nonempty`).
4. A two-step heavy-ball `IsLmoTrajectory` on `normUnitBall norm` with autonomous gradient
   `g _ x = (3 * (1 + x 0), -2 * x 0)` satisfies `X 0 = (0, 0)`, `X 1 = (-1, 0)`, and
   `X 2 = (-8/5, -4/5)`. -/
theorem exists_lmo_witness_euclidean_fin_two :
    let p₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
    let m₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    let m₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (-e₀ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) (WithLp.toLp 2 ![1, 1]) ∧
        -e₁ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) (WithLp.toLp 2 ![1, 1])) ∧
      (-e₀ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) m₁ ∧
        e₀ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) (-m₁) ∧
        lmoSolutionSet (-NormedSpace.normUnitBall p₁) m₁ =
          -lmoSolutionSet (NormedSpace.normUnitBall p₁) (-m₁)) ∧
      (lmoSolutionSet (NormedSpace.normUnitBall (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) m₂ =
          {WithLp.toLp 2 ![-(3 / 5 : ℝ), -(4 / 5 : ℝ)]} ∧
        e₀ ∈ lmoSolutionSet (NormedSpace.normUnitBall (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) 0 ∧
        e₁ ∈ lmoSolutionSet (NormedSpace.normUnitBall (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) 0) ∧
      lmoSolutionSet ((0 : ℝ) • (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) m₁ ≠
        (0 : ℝ) • lmoSolutionSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) m₁ ∧
      ∃ X : ℕ → EuclideanSpace ℝ (Fin 2),
        IsLmoTrajectory .heavyBall (1 / 2) (fun _ ↦ 1)
          (NormedSpace.normUnitBall (norm : EuclideanSpace ℝ (Fin 2) → ℝ))
          (fun _ x ↦ WithLp.toLp 2 ![3 * (1 + x 0), -2 * x 0]) 0 X ∧
          X 0 = 0 ∧ X 1 = -e₀ ∧ X 2 = WithLp.toLp 2 ![-(8 / 5 : ℝ), -(4 / 5 : ℝ)] := by
  let p₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
  let m₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
  let m₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp₁ : NormedSpace.IsNormFun p₁ := NormedSpace.exists_dualNorm_witness_euclidean_fin_two.1
  have hdual₁ : ∀ x : EuclideanSpace ℝ (Fin 2), NormedSpace.dualNorm p₁ x = max |x 0| |x 1| :=
    NormedSpace.exists_dualNorm_witness_euclidean_fin_two.2.1
  have hl₁_11_0 : -e₀ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) (WithLp.toLp 2 ![1, 1]) := by
    rw [mem_lmoSolutionSet_normUnitBall_iff hp₁, hdual₁]
    refine ⟨by simp [p₁, e₀], ?_⟩
    rw [neg_neg, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  have hl₁_11_1 : -e₁ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) (WithLp.toLp 2 ![1, 1]) := by
    rw [mem_lmoSolutionSet_normUnitBall_iff hp₁, hdual₁]
    refine ⟨by simp [p₁, e₁], ?_⟩
    rw [neg_neg, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁]
  have hl₁_m1 : -e₀ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) m₁ := by
    rw [mem_lmoSolutionSet_normUnitBall_iff hp₁, hdual₁]
    refine ⟨by simp [p₁, e₀], ?_⟩
    rw [neg_neg, PiLp.inner_apply, Fin.sum_univ_two]
    simp [m₁, e₀]
  have hl₁_neg_m1 : e₀ ∈ lmoSolutionSet (NormedSpace.normUnitBall p₁) (-m₁) := by
    rw [mem_lmoSolutionSet_normUnitBall_iff hp₁, hdual₁]
    refine ⟨by simp [p₁, e₀], ?_⟩
    rw [inner_neg_left, inner_neg_right, neg_neg, PiLp.inner_apply, Fin.sum_univ_two]
    simp [m₁, e₀]
  have hm₂_ne : m₂ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [m₂] at h0
  have hm₂_norm : ‖m₂‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [m₂, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heuc_sing :
      lmoSolutionSet (NormedSpace.normUnitBall (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) m₂ =
        {WithLp.toLp 2 ![-(3 / 5 : ℝ), -(4 / 5 : ℝ)]} := by
    rw [lmoSolutionSet_normUnitBall_self_of_ne_zero hm₂_ne, hm₂_norm]
    congr 1; ext i; fin_cases i <;> simp [m₂] <;> ring
  have heuc_zero_0 :
      e₀ ∈ lmoSolutionSet (NormedSpace.normUnitBall (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) 0 := by
    rw [lmoSolutionSet_zero, NormedSpace.mem_normUnitBall_iff, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp [e₀]
  have heuc_zero_1 :
      e₁ ∈ lmoSolutionSet (NormedSpace.normUnitBall (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) 0 := by
    rw [lmoSolutionSet_zero, NormedSpace.mem_normUnitBall_iff, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp [e₁]
  have hsmul_fail :
      lmoSolutionSet ((0 : ℝ) • (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) m₁ ≠
        (0 : ℝ) • lmoSolutionSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) m₁ := by
    have hL : lmoSolutionSet ((0 : ℝ) • (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) m₁ = {0} := by
      rw [Set.zero_smul_set ⟨0, Set.mem_univ _⟩, ← Set.singleton_zero, lmoSolutionSet_singleton]
    have hR_empty : lmoSolutionSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) m₁ = ∅ := by
      ext d
      simp only [mem_lmoSolutionSet_iff, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
      intro hmin
      have hle := hmin (d - m₁) trivial
      rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_add_neg,
        le_add_iff_nonneg_right, neg_nonneg] at hle
      have hm₁_sq : ‖m₁‖ ^ 2 = 5 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [m₁]; norm_num
      linarith
    rw [hL, hR_empty, Set.smul_set_empty]
    exact Set.singleton_ne_empty 0
  let g : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ x ↦ WithLp.toLp 2 ![3 * (1 + x 0), -2 * x 0]
  let X : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (twoStepHeavyBallState g t).1
  have htraj : IsLmoTrajectory .heavyBall (1 / 2) (fun _ ↦ 1)
      (NormedSpace.normUnitBall (norm : EuclideanSpace ℝ (Fin 2) → ℝ)) g 0 X := by
    rw [isLmoTrajectory_iff]
    intro t
    refine ⟨-(‖(twoStepHeavyBallState g t).2‖⁻¹ • (twoStepHeavyBallState g t).2), ?_, ?_⟩
    · rw [effectiveDirection_heavyBall, ← twoStepHeavyBallState_snd g t]
      exact mem_lmoSolutionSet_normUnitBall_self _
    · change (twoStepHeavyBallState g (t + 1)).1 =
        (twoStepHeavyBallState g t).1 + (1 : ℝ) • (-(‖(twoStepHeavyBallState g t).2‖⁻¹ •
          (twoStepHeavyBallState g t).2))
      rw [one_smul]
      rfl
  have hX0 : X 0 = 0 := rfl
  have hb0 : (twoStepHeavyBallState g 0).2 = WithLp.toLp 2 ![3 / 2, 0] := by
    ext i; fin_cases i <;> simp [twoStepHeavyBallState, momentumStep_def, g]; norm_num
  have hb0_norm : ‖(twoStepHeavyBallState g 0).2‖ = 3 / 2 := by
    rw [hb0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (by norm_num)]
  have hX1 : X 1 = -e₀ := by
    change (twoStepHeavyBallState g 0).1 + (-(‖(twoStepHeavyBallState g 0).2‖⁻¹ •
        (twoStepHeavyBallState g 0).2)) = -e₀
    rw [show (twoStepHeavyBallState g 0).1 = 0 from rfl, zero_add, hb0_norm, hb0]
    ext i; fin_cases i <;> simp [e₀]
  have hb1 : (twoStepHeavyBallState g 1).2 = WithLp.toLp 2 ![3 / 4, 1] := by
    change momentumStep (1 / 2) (twoStepHeavyBallState g 0).2 (g 1 (X 1)) = _
    rw [hb0, hX1]
    ext i; fin_cases i <;> simp [momentumStep_def, g, e₀] <;> norm_num
  have hb1_norm : ‖(twoStepHeavyBallState g 1).2‖ = 5 / 4 := by
    rw [hb1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    rw [show (3 / 4 : ℝ) ^ 2 + (1 : ℝ) = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hX2 : X 2 = WithLp.toLp 2 ![-(8 / 5 : ℝ), -(4 / 5 : ℝ)] := by
    change X 1 + (-(‖(twoStepHeavyBallState g 1).2‖⁻¹ • (twoStepHeavyBallState g 1).2)) = _
    rw [hX1, hb1_norm, hb1]
    ext i; fin_cases i <;> simp [e₀]; norm_num
  exact ⟨⟨hl₁_11_0, hl₁_11_1⟩, ⟨hl₁_m1, hl₁_neg_m1, lmoSolutionSet_neg _ m₁⟩,
    ⟨heuc_sing, heuc_zero_0, heuc_zero_1⟩, hsmul_fail, ⟨X, htraj, hX0, hX1, hX2⟩⟩

end Witnesses

end PaperLib.Optimization

end
