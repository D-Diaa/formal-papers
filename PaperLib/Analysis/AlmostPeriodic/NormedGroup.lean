/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.UniformSpace.Compact

/-!
# Bohr Almost Periodic Functions on Normed Additive Groups

Foundational theory of relatively dense subsets, Bohr almost periodic functions `G → X` on a
normed additive commutative group `G` taking values in a metric space `X`, Bochner's
precompactness criterion on proper normed additive groups (such as Euclidean spaces `ℝ^d`),
common almost periods of finite families, algebraic closure properties, and almost periodicity of
absolutely convergent trigonometric series on real inner product spaces.

## Main declarations

* **Relative density and almost periods**: `AlmostPeriodic.IsRelativelyDense`,
  `AlmostPeriodic.almostPeriods`, `AlmostPeriodic.IsAlmostPeriodic`.
* **Shift operator**: `AlmostPeriodic.shift`, `AlmostPeriodic.shift_apply`,
  `AlmostPeriodic.dist_shift`, `AlmostPeriodic.continuous_shift_of_uniformContinuous`.
* **Basic properties on proper groups**: `AlmostPeriodic.IsAlmostPeriodic.uniformContinuous`,
  `AlmostPeriodic.IsAlmostPeriodic.totallyBounded_range`,
  `AlmostPeriodic.IsAlmostPeriodic.toBoundedContinuousFunction`,
  `AlmostPeriodic.IsAlmostPeriodic.of_tendstoUniformly`.
* **Bochner's criterion and finite families**:
  `AlmostPeriodic.bochner_almostPeriodic_iff_totallyBounded`,
  `AlmostPeriodic.bochner_almostPeriodic_iff`, `AlmostPeriodic.IsAlmostPeriodic.pi`,
  `AlmostPeriodic.IsAlmostPeriodic.isRelativelyDense_iInter_almostPeriods`,
  `AlmostPeriodic.IsAlmostPeriodic.add`, `AlmostPeriodic.IsAlmostPeriodic.sub`,
  `AlmostPeriodic.IsAlmostPeriodic.smul`.
* **Trigonometric series on inner product spaces**:
  `AlmostPeriodic.isAlmostPeriodic_exp_two_pi_I_inner`,
  `AlmostPeriodic.isAlmostPeriodic_tsum_exp_inner`.

## Source correspondence

Classical theory of Bohr (1934) and Levitan--Zhikov (1982), *Almost Periodic Functions and
Differential Equations*, Cambridge University Press.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction RealInnerProductSpace

namespace AlmostPeriodic

/-! ### 1. Relative Density and Almost Periods -/

section Basic

variable {G : Type*} [NormedAddCommGroup G]

/-- A subset `D ⊆ G` of a normed additive group is **relatively dense** if there exists `R > 0`
such that every open ball `Metric.ball x R` meets `D`. -/
def IsRelativelyDense (D : Set G) : Prop :=
  ∃ R > 0, ∀ x : G, (D ∩ Metric.ball x R).Nonempty

/-- Definitional unfolding of `AlmostPeriodic.IsRelativelyDense`. -/
theorem isRelativelyDense_def (D : Set G) :
    IsRelativelyDense D = (∃ R > 0, ∀ x : G, (D ∩ Metric.ball x R).Nonempty) := by rfl

/-- Characterization of `AlmostPeriodic.IsRelativelyDense`. -/
@[simp, grind =]
theorem isRelativelyDense_iff {D : Set G} :
    IsRelativelyDense D ↔ ∃ R > 0, ∀ x : G, (D ∩ Metric.ball x R).Nonempty := by rfl

/-- `Set.univ` is relatively dense in any normed additive group. -/
theorem isRelativelyDense_univ : IsRelativelyDense (Set.univ : Set G) :=
  ⟨1, zero_lt_one, fun x ↦ ⟨x, Set.mem_univ x, Metric.mem_ball_self zero_lt_one⟩⟩

/-- Relative density is monotone with respect to set inclusion. -/
theorem IsRelativelyDense.mono {D₁ D₂ : Set G} (hD : IsRelativelyDense D₁) (hsub : D₁ ⊆ D₂) :
    IsRelativelyDense D₂ := by
  rcases hD with ⟨R, hR, hcov⟩
  exact ⟨R, hR, fun x ↦ (hcov x).mono (Set.inter_subset_inter_left _ hsub)⟩

/-- Every relatively dense set is nonempty. -/
theorem IsRelativelyDense.nonempty {D : Set G} (hD : IsRelativelyDense D) : D.Nonempty := by
  rcases hD with ⟨R, _, hcov⟩
  exact (hcov 0).mono Set.inter_subset_left

variable {X : Type*} [PseudoMetricSpace X]

/-- The set of `ε`-almost periods of `u : G → X`: elements `τ : G` such that
`dist (u (t + τ)) (u t) ≤ ε` for all `t : G`. -/
def almostPeriods (u : G → X) (ε : ℝ) : Set G :=
  {τ : G | ∀ t : G, dist (u (t + τ)) (u t) ≤ ε}

/-- Definitional unfolding of `AlmostPeriodic.almostPeriods`. -/
theorem almostPeriods_def (u : G → X) (ε : ℝ) :
    almostPeriods u ε = {τ : G | ∀ t : G, dist (u (t + τ)) (u t) ≤ ε} := by rfl

/-- Membership characterization for `AlmostPeriodic.almostPeriods`. -/
@[simp, grind =]
theorem mem_almostPeriods_iff {u : G → X} {ε : ℝ} {τ : G} :
    τ ∈ almostPeriods u ε ↔ ∀ t : G, dist (u (t + τ)) (u t) ≤ ε := by rfl

/-- `almostPeriods u ε` is monotone in `ε`. -/
theorem almostPeriods_mono {u : G → X} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    almostPeriods u ε₁ ⊆ almostPeriods u ε₂ :=
  fun _ hτ t ↦ (hτ t).trans h

/-- Zero is an `ε`-almost period for every `ε ≥ 0`. -/
theorem zero_mem_almostPeriods {u : G → X} {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : G) ∈ almostPeriods u ε := by
  intro t
  simpa using hε

/-- The set of `ε`-almost periods is symmetric under negation. -/
theorem neg_mem_almostPeriods {u : G → X} {ε : ℝ} {τ : G} (hτ : τ ∈ almostPeriods u ε) :
    -τ ∈ almostPeriods u ε := by
  intro t
  have h := hτ (t - τ)
  rw [sub_add_cancel] at h
  rw [dist_comm, ← sub_eq_add_neg]
  exact h

/-- A function `u : G → X` on a normed additive group is **Bohr almost periodic** if it is
continuous and for every `ε > 0` the set `almostPeriods u ε` is relatively dense in `G`. -/
def IsAlmostPeriodic (u : G → X) : Prop :=
  Continuous u ∧ ∀ ε > 0, IsRelativelyDense (almostPeriods u ε)

/-- Definitional unfolding of `AlmostPeriodic.IsAlmostPeriodic`. -/
theorem isAlmostPeriodic_def (u : G → X) :
    IsAlmostPeriodic u = (Continuous u ∧ ∀ ε > 0, IsRelativelyDense (almostPeriods u ε)) := by
  rfl

/-- Characterization of `AlmostPeriodic.IsAlmostPeriodic`. -/
@[grind =]
theorem isAlmostPeriodic_iff {u : G → X} :
    IsAlmostPeriodic u ↔ Continuous u ∧ ∀ ε > 0, IsRelativelyDense (almostPeriods u ε) := by
  rfl

/-- Every Bohr almost periodic function is continuous. -/
theorem IsAlmostPeriodic.continuous {u : G → X} (hu : IsAlmostPeriodic u) : Continuous u := hu.1

/-- Every constant function is Bohr almost periodic. -/
theorem isAlmostPeriodic_const (x : X) : IsAlmostPeriodic (fun _ : G ↦ x) := by
  refine ⟨continuous_const, fun ε hε ↦ ?_⟩
  refine isRelativelyDense_univ.mono fun τ _ t ↦ ?_
  simpa using hε.le

/-- Any translate of a Bohr almost periodic function is Bohr almost periodic. -/
theorem IsAlmostPeriodic.comp_add_right {u : G → X} (hu : IsAlmostPeriodic u) (a : G) :
    IsAlmostPeriodic (fun t : G ↦ u (t + a)) := by
  refine ⟨hu.1.comp (continuous_id.add continuous_const), fun ε hε ↦ ?_⟩
  rcases hu.2 ε hε with ⟨R, hR, hcov⟩
  refine ⟨R, hR, fun x ↦ ?_⟩
  rcases hcov x with ⟨τ, hτ, hτx⟩
  refine ⟨τ, fun t ↦ ?_, hτx⟩
  simpa [add_right_comm] using hτ (t + a)

/-- The pointwise negation of a Bohr almost periodic function into a normed additive group is
Bohr almost periodic. -/
theorem IsAlmostPeriodic.neg {E : Type*} [NormedAddCommGroup E] {u : G → E}
    (hu : IsAlmostPeriodic u) : IsAlmostPeriodic (fun t : G ↦ -u t) := by
  refine ⟨hu.1.neg, fun ε hε ↦ (hu.2 ε hε).mono fun τ hτ t ↦ ?_⟩
  simpa [dist_neg_neg] using hτ t

/-- Scalar multiple of a Bohr almost periodic function is Bohr almost periodic. -/
theorem IsAlmostPeriodic.smul {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {u : G → E} (c : 𝕜) (hu : IsAlmostPeriodic u) :
    IsAlmostPeriodic (fun t : G ↦ c • u t) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isAlmostPeriodic_const (G := G) (0 : E)
  · refine ⟨hu.1.const_smul c, fun ε hε ↦ ?_⟩
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine (hu.2 (ε / ‖c‖) (div_pos hε hcpos)).mono fun τ hτ t ↦ ?_
    rw [dist_smul₀]
    exact (mul_le_mul_of_nonneg_left (hτ t) hcpos.le).trans (by rw [mul_div_cancel₀ _ hcpos.ne'])

/-- The uniform limit of a net/sequence of Bohr almost periodic functions is Bohr almost
periodic. -/
theorem IsAlmostPeriodic.of_tendstoUniformly {ι : Type*} {F : ι → G → X} {u : G → X}
    {l : Filter ι} [l.NeBot] (hF : ∀ᶠ n in l, IsAlmostPeriodic (F n))
    (hu : TendstoUniformly F u l) : IsAlmostPeriodic u := by
  refine ⟨hu.continuous (hF.mono fun _ h ↦ h.1).frequently, fun ε hε ↦ ?_⟩
  have hε3 : 0 < ε / 3 := by linarith
  have hclose : ∀ᶠ n in l, ∀ t : G, dist (u t) (F n t) < ε / 3 :=
    (Metric.tendstoUniformly_iff.mp hu) (ε / 3) hε3
  obtain ⟨n, hnAP, hnClose⟩ := (hF.and hclose).exists
  rcases hnAP.2 (ε / 3) hε3 with ⟨R, hR, hcov⟩
  refine ⟨R, hR, fun x ↦ ?_⟩
  rcases hcov x with ⟨τ, hτ, hτx⟩
  refine ⟨τ, fun t ↦ ?_, hτx⟩
  have h1 := hnClose (t + τ)
  have h2 := hτ t
  have h3 := hnClose t
  have htri := dist_triangle4 (u (t + τ)) (F n (t + τ)) (F n t) (u t)
  rw [dist_comm (F n t) (u t)] at htri
  linarith

end Basic

/-! ### 2. Shift Operator on Bounded Continuous Functions -/

section Shift

variable {G : Type*} [NormedAddCommGroup G] {X : Type*} [PseudoMetricSpace X]

/-- The translation operator `(shift τ u) t = u (t + τ)` on `G →ᵇ X`. -/
def shift (τ : G) (u : G →ᵇ X) : G →ᵇ X :=
  u.compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩

/-- Definitional unfolding of `AlmostPeriodic.shift`. -/
theorem shift_def (τ : G) (u : G →ᵇ X) :
    shift τ u = u.compContinuous ⟨(· + τ), continuous_id.add continuous_const⟩ := by rfl

/-- Evaluation of `AlmostPeriodic.shift`. -/
@[simp, grind =]
theorem shift_apply (τ : G) (u : G →ᵇ X) (t : G) : shift τ u t = u (t + τ) := by rfl

/-- Shifting by `0` is the identity. -/
@[simp]
theorem shift_zero (u : G →ᵇ X) : shift (0 : G) u = u := by
  ext t; simp

/-- Composition law for shifts. -/
@[simp]
theorem shift_add (τ₁ τ₂ : G) (u : G →ᵇ X) : shift (τ₁ + τ₂) u = shift τ₁ (shift τ₂ u) := by
  ext t; simp [add_assoc]

/-- Translation invariance of the supremum distance between shifted bounded continuous functions. -/
theorem dist_shift (τ₁ τ₂ : G) (u : G →ᵇ X) :
    dist (shift τ₁ u) (shift τ₂ u) = dist (shift (τ₁ - τ₂) u) u := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro t
    have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := shift (τ₁ - τ₂) u) (g := u) (t + τ₂)
    simpa [shift_apply, add_assoc, sub_add_cancel] using h
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro t
    have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := shift τ₁ u) (g := shift τ₂ u) (t - τ₂)
    simpa [shift_apply, sub_add_cancel, sub_eq_add_neg, add_assoc, add_comm (-τ₂) τ₁] using h

/-- Translation invariance of the distance between two shifted functions. -/
theorem dist_shift_shift (τ : G) (u v : G →ᵇ X) :
    dist (shift τ u) (shift τ v) = dist u v := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro t
    exact BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) (t + τ)
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro t
    have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := shift τ u) (g := shift τ v) (t - τ)
    simpa [shift_apply, sub_add_cancel] using h

/-- For a bounded continuous function `u : G →ᵇ X`, `τ` is an `ε`-almost period iff
`dist (shift τ u) u ≤ ε`. -/
theorem mem_almostPeriods_coe_iff (u : G →ᵇ X) {ε : ℝ} (hε : 0 ≤ ε) (τ : G) :
    τ ∈ almostPeriods (u : G → X) ε ↔ dist (shift τ u) u ≤ ε := by
  rw [BoundedContinuousFunction.dist_le hε]
  rfl

/-- If `u : G →ᵇ X` is uniformly continuous, then `τ ↦ shift τ u` is continuous. -/
theorem continuous_shift_of_uniformContinuous {u : G →ᵇ X} (hu : UniformContinuous u) :
    Continuous (fun τ : G ↦ shift τ u) := by
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
  have hle : dist (shift τ u) (shift τ₀ u) ≤ ε / 2 := by
    rw [BoundedContinuousFunction.dist_le (half_pos hε).le]
    intro t
    have hdist : dist (t + τ) (t + τ₀) < δ := by simpa [dist_eq_norm] using hτ
    exact (huc hdist).le
  linarith

end Shift

/-! ### 3. Uniform Continuity, Boundedness, and Bochner's Criterion on Proper Groups -/

section ProperGroup

variable {G : Type*} [NormedAddCommGroup G] [ProperSpace G]
variable {X : Type*} [PseudoMetricSpace X]

/-- Every Bohr almost periodic function on a proper normed additive group is uniformly
continuous. -/
theorem IsAlmostPeriodic.uniformContinuous {u : G → X} (hu : IsAlmostPeriodic u) :
    UniformContinuous u := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  rcases hu.2 (ε / 3) hε3 with ⟨R, hR, hcov⟩
  have hK : IsCompact (Metric.closedBall (0 : G) (R + 1)) := isCompact_closedBall 0 (R + 1)
  have hucK : UniformContinuousOn u (Metric.closedBall (0 : G) (R + 1)) :=
    hK.uniformContinuousOn_of_continuous hu.1.continuousOn
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.mp hucK (ε / 3) hε3
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {x y} hxy ↦ ?_⟩
  rcases hcov (-x) with ⟨τ, hτ, hτball⟩
  have hxτ : x + τ ∈ Metric.closedBall (0 : G) (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] at hτball
    linarith
  have hyτ : y + τ ∈ Metric.closedBall (0 : G) (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] at hτball
    have hxy1 : ‖y - x‖ < 1 := by
      rw [dist_comm, dist_eq_norm] at hxy
      exact hxy.trans_le (min_le_right _ _)
    have hadd : (y - x) + (x + τ) = y + τ := by abel
    have hnorm : ‖y + τ‖ ≤ ‖y - x‖ + ‖x + τ‖ := by
      rw [← hadd]
      exact norm_add_le (y - x) (x + τ)
    linarith
  have hxyδ : dist (x + τ) (y + τ) < δ := by
    simpa [dist_eq_norm] using hxy.trans_le (min_le_left _ _)
  have hmid := hδK (x + τ) hxτ (y + τ) hyτ hxyδ
  have h1 := hτ x
  have h3 := hτ y
  have htri := dist_triangle4 (u x) (u (x + τ)) (u (y + τ)) (u y)
  rw [dist_comm (u x) (u (x + τ))] at htri
  linarith

/-- The range of a Bohr almost periodic function on a proper normed additive group is totally
bounded. -/
theorem IsAlmostPeriodic.totallyBounded_range {u : G → X} (hu : IsAlmostPeriodic u) :
    TotallyBounded (Set.range u) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases hu.2 (ε / 2) (half_pos hε) with ⟨R, _, hcov⟩
  have hK : IsCompact (u '' Metric.closedBall (0 : G) R) :=
    (isCompact_closedBall (0 : G) R).image hu.1
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, htfin, ?_⟩
  rintro _ ⟨x, rfl⟩
  rcases hcov (-x) with ⟨τ, hτ, hτball⟩
  have hxτ : x + τ ∈ Metric.closedBall (0 : G) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] at hτball
    exact hτball.le
  have hmem : u (x + τ) ∈ ⋃ y ∈ t, Metric.ball y (ε / 2) := htcov ⟨x + τ, hxτ, rfl⟩
  rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyt, hy⟩
  refine Set.mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hy ⊢
  calc dist (u x) y ≤ dist (u x) (u (x + τ)) + dist (u (x + τ)) y := dist_triangle _ _ _
    _ = dist (u (x + τ)) (u x) + dist (u (x + τ)) y := by rw [dist_comm (u x)]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hτ x) hy
    _ = ε := add_halves ε

/-- Every Bohr almost periodic function on a proper normed additive group is bounded. -/
theorem IsAlmostPeriodic.bddAbove_range_dist {u : G → X} (hu : IsAlmostPeriodic u) :
    ∃ C, ∀ t₁ t₂ : G, dist (u t₁) (u t₂) ≤ C := by
  obtain ⟨C, hC⟩ := hu.totallyBounded_range.isBounded.subset_closedBall (u 0)
  refine ⟨C + C, fun t₁ t₂ ↦ ?_⟩
  have h1 : dist (u t₁) (u 0) ≤ C := hC ⟨t₁, rfl⟩
  have h2 : dist (u t₂) (u 0) ≤ C := hC ⟨t₂, rfl⟩
  calc dist (u t₁) (u t₂) ≤ dist (u t₁) (u 0) + dist (u 0) (u t₂) := dist_triangle _ _ _
    _ = dist (u t₁) (u 0) + dist (u t₂) (u 0) := by rw [dist_comm (u 0)]
    _ ≤ C + C := add_le_add h1 h2

/-- Bundle a Bohr almost periodic function on a proper normed additive group as a
`BoundedContinuousFunction`. -/
noncomputable def IsAlmostPeriodic.toBoundedContinuousFunction {u : G → X}
    (hu : IsAlmostPeriodic u) : G →ᵇ X :=
  BoundedContinuousFunction.mkOfBound ⟨u, hu.1⟩ hu.bddAbove_range_dist.choose
    hu.bddAbove_range_dist.choose_spec

/-- Evaluation of `IsAlmostPeriodic.toBoundedContinuousFunction`. -/
@[simp]
theorem IsAlmostPeriodic.toBoundedContinuousFunction_apply {u : G → X}
    (hu : IsAlmostPeriodic u) (t : G) : hu.toBoundedContinuousFunction t = u t := by rfl

/-- **Bochner's criterion (total boundedness form)** on a proper normed additive group:
a bounded continuous function `u : G →ᵇ X` is Bohr almost periodic if and only if its
translation orbit `{shift τ u | τ : G}` is totally bounded in `G →ᵇ X`. -/
theorem bochner_almostPeriodic_iff_totallyBounded (u : G →ᵇ X) :
    IsAlmostPeriodic (u : G → X) ↔ TotallyBounded (Set.range fun τ : G ↦ shift τ u) := by
  constructor
  · intro hu
    rw [Metric.totallyBounded_iff]
    intro ε hε
    rcases hu.2 (ε / 2) (half_pos hε) with ⟨R, _, hcov⟩
    have hcont : Continuous (fun τ : G ↦ shift τ u) :=
      continuous_shift_of_uniformContinuous hu.uniformContinuous
    have hK : IsCompact ((fun τ : G ↦ shift τ u) '' Metric.closedBall (0 : G) R) :=
      (isCompact_closedBall (0 : G) R).image hcont
    obtain ⟨t, htfin, htcov⟩ :=
      Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨t, htfin, ?_⟩
    rintro _ ⟨τ, rfl⟩
    rcases hcov (-τ) with ⟨p, hp, hpball⟩
    have hτp : τ + p ∈ Metric.closedBall (0 : G) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm] at hpball
      exact hpball.le
    have hmem : shift (τ + p) u ∈ ⋃ y ∈ t, Metric.ball y (ε / 2) := htcov ⟨τ + p, hτp, rfl⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyt, hy⟩
    refine Set.mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
    rw [Metric.mem_ball] at hy ⊢
    have hdist : dist (shift τ u) (shift (τ + p) u) ≤ ε / 2 := by
      rw [dist_comm, dist_shift, add_sub_cancel_left]
      exact (mem_almostPeriods_coe_iff u (half_pos hε).le p).mp hp
    calc dist (shift τ u) y ≤ dist (shift τ u) (shift (τ + p) u) + dist (shift (τ + p) u) y :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdist hy
      _ = ε := add_halves ε
  · intro htb
    refine ⟨u.continuous, fun ε hε ↦ ?_⟩
    obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
    classical
    let s : Finset (G →ᵇ X) :=
      htfin.toFinset.filter (fun v ↦ ∃ τ : G, shift τ u ∈ Metric.ball v (ε / 2))
    let pick : (G →ᵇ X) → G := fun v ↦
      if h : ∃ τ : G, shift τ u ∈ Metric.ball v (ε / 2) then h.choose else 0
    let R : ℝ := 1 + ∑ v ∈ s, ‖pick v‖
    have hR : 0 < R := by
      have hsum : 0 ≤ ∑ v ∈ s, ‖pick v‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    refine ⟨R, hR, fun x ↦ ?_⟩
    have hxmem : shift x u ∈ ⋃ v ∈ t, Metric.ball v (ε / 2) := htcov ⟨x, rfl⟩
    rcases Set.mem_iUnion₂.mp hxmem with ⟨v, hvt, hxv⟩
    have hex : ∃ τ : G, shift τ u ∈ Metric.ball v (ε / 2) := ⟨x, hxv⟩
    have hvs : v ∈ s := Finset.mem_filter.mpr ⟨htfin.mem_toFinset.mpr hvt, hex⟩
    have hpick : shift (pick v) u ∈ Metric.ball v (ε / 2) := by
      have hpeq : pick v = hex.choose := by simp only [pick, hex, ↓reduceDIte]
      rw [hpeq]
      exact hex.choose_spec
    refine ⟨x - pick v, ?_, ?_⟩
    · rw [mem_almostPeriods_coe_iff u hε.le, ← dist_shift x (pick v) u]
      rw [Metric.mem_ball] at hxv hpick
      calc dist (shift x u) (shift (pick v) u)
          ≤ dist (shift x u) v + dist v (shift (pick v) u) := dist_triangle _ _ _
        _ = dist (shift x u) v + dist (shift (pick v) u) v := by rw [dist_comm v]
        _ ≤ ε / 2 + ε / 2 := add_le_add hxv.le hpick.le
        _ = ε := add_halves ε
    · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have hle : ‖pick v‖ ≤ ∑ w ∈ s, ‖pick w‖ :=
        Finset.single_le_sum (fun w _ ↦ norm_nonneg (pick w)) hvs
      linarith

/-- **Bochner's criterion (compactness form)** on a proper normed additive group with complete
codomain: `u : G →ᵇ Y` is Bohr almost periodic iff the closure of its translation orbit is
compact in `G →ᵇ Y`. -/
theorem bochner_almostPeriodic_iff {Y : Type*} [MetricSpace Y] [CompleteSpace Y] (u : G →ᵇ Y) :
    IsAlmostPeriodic (u : G → Y) ↔
      IsCompact (closure (Set.range fun τ : G ↦ shift τ u)) := by
  rw [bochner_almostPeriodic_iff_totallyBounded, isCompact_iff_totallyBounded_isComplete]
  constructor
  · intro htb
    exact ⟨htb.closure, isClosed_closure.isComplete⟩
  · intro ⟨htb, _⟩
    exact htb.subset subset_closure

end ProperGroup

/-! ### 4. Finite Families, Common Almost Periods, and Algebraic Closure -/

section Families

variable {G : Type*} [NormedAddCommGroup G] [ProperSpace G]

/-- A finite family of Bohr almost periodic functions `f : ι → G → X` defines a Bohr almost
periodic map `G → (ι → X)`. -/
theorem IsAlmostPeriodic.pi {ι : Type*} [Fintype ι] {X : Type*} [PseudoMetricSpace X]
    {f : ι → G → X} (hf : ∀ i, IsAlmostPeriodic (f i)) :
    IsAlmostPeriodic (fun t : G ↦ fun i : ι ↦ f i t) := by
  let b : ι → G →ᵇ X := fun i ↦ (hf i).toBoundedContinuousFunction
  let C : ℝ := ∑ i : ι, max (0 : ℝ) (hf i).bddAbove_range_dist.choose
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ le_max_left (0 : ℝ) _
  let F : G →ᵇ (ι → X) :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun t i ↦ b i t, continuous_pi fun i ↦ (b i).continuous⟩ C
      (fun t₁ t₂ ↦ by
        rw [dist_pi_le_iff hC0]
        intro i
        have hi := (hf i).bddAbove_range_dist.choose_spec t₁ t₂
        have hle : max (0 : ℝ) (hf i).bddAbove_range_dist.choose ≤ C :=
          Finset.single_le_sum (f := fun j ↦ max (0 : ℝ) (hf j).bddAbove_range_dist.choose)
            (fun j _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_univ i)
        exact hi.trans ((le_max_right (0 : ℝ) _).trans hle))
  have hF_coe : (F : G → ι → X) = fun t i ↦ f i t := rfl
  rw [← hF_coe, bochner_almostPeriodic_iff_totallyBounded]
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have htb : ∀ i, TotallyBounded (Set.range fun τ : G ↦ shift τ (b i)) := fun i ↦
    (bochner_almostPeriodic_iff_totallyBounded (b i)).mp (hf i)
  choose t htfin htcov using fun i ↦ Metric.totallyBounded_iff.mp (htb i) (ε / 2) (half_pos hε)
  classical
  let prodSet : Set (ι → G →ᵇ X) := Set.univ.pi t
  have hprodfin : prodSet.Finite := Set.Finite.pi fun i ↦ htfin i
  let pick : (ι → G →ᵇ X) → G →ᵇ (ι → X) := fun g ↦
    if h : ∃ τ : G, ∀ i, shift τ (b i) ∈ Metric.ball (g i) (ε / 2) then shift h.choose F else F
  refine ⟨pick '' prodSet, hprodfin.image pick, ?_⟩
  rintro _ ⟨τ, rfl⟩
  have hmem : ∀ i, ∃ v ∈ t i, shift τ (b i) ∈ Metric.ball v (ε / 2) := fun i ↦ by
    simpa [Set.mem_iUnion] using htcov i ⟨τ, rfl⟩
  choose g hg_mem hg_ball using hmem
  have hg_prod : g ∈ prodSet := fun i _ ↦ hg_mem i
  refine Set.mem_iUnion₂.mpr ⟨pick g, ⟨g, hg_prod, rfl⟩, ?_⟩
  have hex : ∃ τ' : G, ∀ i, shift τ' (b i) ∈ Metric.ball (g i) (ε / 2) := ⟨τ, hg_ball⟩
  have hpick_eq : pick g = shift hex.choose F := by simp only [pick, hex, ↓reduceDIte]
  rw [hpick_eq, Metric.mem_ball]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have heq : shift τ F = shift hex.choose F := by
      ext x i; exact isEmptyElim i
    simpa [heq] using hε
  · have hlt' : ∀ i, dist (shift τ (b i)) (shift hex.choose (b i)) < ε := fun i ↦ by
      have h1 : dist (shift τ (b i)) (g i) < ε / 2 := hg_ball i
      have h2 : dist (shift hex.choose (b i)) (g i) < ε / 2 := hex.choose_spec i
      calc dist (shift τ (b i)) (shift hex.choose (b i))
          ≤ dist (shift τ (b i)) (g i) + dist (g i) (shift hex.choose (b i)) :=
            dist_triangle _ _ _
        _ = dist (shift τ (b i)) (g i) + dist (shift hex.choose (b i)) (g i) := by
            rw [dist_comm (g i)]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    obtain ⟨M, hMlt, hMge⟩ : ∃ M < ε, ∀ i, dist (shift τ (b i)) (shift hex.choose (b i)) ≤ M := by
      refine ⟨Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩
        (fun i ↦ dist (shift τ (b i)) (shift hex.choose (b i))), ?_, fun i ↦ ?_⟩
      · exact (Finset.sup'_lt_iff _).mpr fun i _ ↦ hlt' i
      · exact Finset.le_sup' (fun i ↦ dist (shift τ (b i)) (shift hex.choose (b i)))
          (Finset.mem_univ i)
    have hM0 : 0 ≤ M := le_trans dist_nonneg (hMge i₀)
    have hdistM : dist (shift τ F) (shift hex.choose F) ≤ M := by
      rw [BoundedContinuousFunction.dist_le hM0]
      intro x
      rw [dist_pi_le_iff hM0]
      intro i
      exact (BoundedContinuousFunction.dist_coe_le_dist
        (f := shift τ (b i)) (g := shift hex.choose (b i)) x).trans (hMge i)
    exact lt_of_le_of_lt hdistM hMlt

/-- **Common almost periods**: every finite family of Bohr almost periodic functions on a proper
normed additive group has a relatively dense set of common `ε`-almost periods for every `ε > 0`. -/
theorem IsAlmostPeriodic.isRelativelyDense_iInter_almostPeriods {ι : Type*} [Finite ι]
    {X : Type*} [PseudoMetricSpace X] {f : ι → G → X} (hf : ∀ i, IsAlmostPeriodic (f i))
    {ε : ℝ} (hε : 0 < ε) :
    IsRelativelyDense (⋂ i : ι, almostPeriods (f i) ε) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hpi := IsAlmostPeriodic.pi hf
  refine (hpi.2 ε hε).mono fun τ hτ ↦ ?_
  rw [Set.mem_iInter]
  intro i t
  exact (dist_le_pi_dist (fun j ↦ f j (t + τ)) (fun j ↦ f j t) i).trans (hτ t)

/-- The pointwise sum of two Bohr almost periodic functions into a normed additive group is Bohr
almost periodic. -/
theorem IsAlmostPeriodic.add {E : Type*} [NormedAddCommGroup E] {u v : G → E}
    (hu : IsAlmostPeriodic u) (hv : IsAlmostPeriodic v) :
    IsAlmostPeriodic (fun t : G ↦ u t + v t) := by
  refine ⟨hu.1.add hv.1, fun ε hε ↦ ?_⟩
  let f : Fin 2 → G → E := ![u, v]
  have hf : ∀ i, IsAlmostPeriodic (f i) := Fin.forall_fin_two.mpr ⟨hu, hv⟩
  refine (IsAlmostPeriodic.isRelativelyDense_iInter_almostPeriods hf (half_pos hε)).mono ?_
  intro τ hτ t
  have h0 : dist (u (t + τ)) (u t) ≤ ε / 2 := (Set.mem_iInter.mp hτ 0) t
  have h1 : dist (v (t + τ)) (v t) ≤ ε / 2 := (Set.mem_iInter.mp hτ 1) t
  calc dist (u (t + τ) + v (t + τ)) (u t + v t)
      ≤ dist (u (t + τ)) (u t) + dist (v (t + τ)) (v t) := dist_add_add_le _ _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h0 h1
    _ = ε := add_halves ε

/-- The pointwise difference of two Bohr almost periodic functions into a normed additive group is
Bohr almost periodic. -/
theorem IsAlmostPeriodic.sub {E : Type*} [NormedAddCommGroup E] {u v : G → E}
    (hu : IsAlmostPeriodic u) (hv : IsAlmostPeriodic v) :
    IsAlmostPeriodic (fun t : G ↦ u t - v t) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- Finite sum of Bohr almost periodic functions is Bohr almost periodic. -/
theorem IsAlmostPeriodic.finset_sum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → G → E} (hf : ∀ i ∈ s, IsAlmostPeriodic (f i)) :
    IsAlmostPeriodic (fun t : G ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlmostPeriodic_const (G := G) (0 : E)
  | insert a s ha ih =>
    have hfa : IsAlmostPeriodic (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : IsAlmostPeriodic (fun t : G ↦ ∑ i ∈ s, f i t) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using hfa.add hfs

end Families

/-! ### 5. Exponential Characters and Absolutely Convergent Trigonometric Series -/

section TrigonometricSeries

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Every unitary character `t ↦ exp (2πi ⟨t, s⟩)` on a real inner product space is Bohr almost
periodic. -/
theorem isAlmostPeriodic_exp_two_pi_I_inner (s : G) :
    IsAlmostPeriodic (fun t : G ↦ Complex.exp (2 * Real.pi * Complex.I * ⟪t, s⟫)) := by
  have hinner_cont : Continuous (fun t : G ↦ ⟪t, s⟫) := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖s‖₊) fun t₁ t₂ ↦ ?_).continuous
    rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm, coe_nnNorm, mul_comm]
    exact abs_real_inner_le_norm (t₁ - t₂) s
  have hcont : Continuous (fun t : G ↦ Complex.exp (2 * Real.pi * Complex.I * ⟪t, s⟫)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hinner_cont))
  refine ⟨hcont, fun ε hε ↦ ?_⟩
  rcases eq_or_ne s 0 with rfl | hs
  · refine isRelativelyDense_univ.mono fun τ _ t ↦ ?_
    simpa using hε.le
  · have hsnorm : 0 < ‖s‖ := norm_pos_iff.mpr hs
    refine ⟨‖s‖⁻¹ + 1, by positivity, fun x ↦ ?_⟩
    let k : ℤ := ⌊⟪x, s⟫⌋
    let α : ℝ := (k : ℝ) - ⟪x, s⟫
    let τ : G := x + (α / ‖s‖ ^ 2) • s
    have hinner : ⟪τ, s⟫ = (k : ℝ) := by
      simp only [τ, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hsnorm.ne')]
      simp [α]
    have hα : |α| ≤ 1 := by
      have h1 : (k : ℝ) ≤ ⟪x, s⟫ := Int.floor_le ⟪x, s⟫
      have h2 : ⟪x, s⟫ < (k : ℝ) + 1 := Int.lt_floor_add_one ⟪x, s⟫
      rw [abs_le]
      constructor <;> linarith
    refine ⟨τ, fun t ↦ ?_, ?_⟩
    · have hexp : Complex.exp (2 * Real.pi * Complex.I * ⟪t + τ, s⟫) =
          Complex.exp (2 * Real.pi * Complex.I * ⟪t, s⟫) := by
        rw [inner_add_left, hinner, Complex.ofReal_add, mul_add, Complex.exp_add]
        have hper : Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) : ℂ)) = 1 := by
          have := Complex.exp_int_mul_two_pi_mul_I k
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        have hcast : ((k : ℝ) : ℂ) = (k : ℂ) := by norm_cast
        rw [hcast, hper, mul_one]
      dsimp only
      rw [hexp, dist_self]
      exact hε.le
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : τ - x = (α / ‖s‖ ^ 2) • s := by simp [τ]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hsnorm]
      have hle : |α| / ‖s‖ ^ 2 * ‖s‖ ≤ ‖s‖⁻¹ := by
        calc |α| / ‖s‖ ^ 2 * ‖s‖ = |α| * ‖s‖⁻¹ := by field_simp
          _ ≤ 1 * ‖s‖⁻¹ := mul_le_mul_of_nonneg_right hα (inv_nonneg.mpr hsnorm.le)
          _ = ‖s‖⁻¹ := one_mul _
      linarith

/-- Every absolutely convergent trigonometric series
`t ↦ ∑' i, a i * exp (2πi ⟨t, s i⟩)` on a proper real inner product space is Bohr almost
periodic. -/
theorem isAlmostPeriodic_tsum_exp_inner [ProperSpace G] {ι : Type*} {a : ι → ℂ} {s : ι → G}
    (ha : Summable (fun i ↦ ‖a i‖)) :
    IsAlmostPeriodic
      (fun t : G ↦ ∑' i, a i * Complex.exp (2 * Real.pi * Complex.I * ⟪t, s i⟫)) := by
  let term : G → ι → ℂ := fun t i ↦ a i * Complex.exp (2 * Real.pi * Complex.I * ⟪t, s i⟫)
  have hnorm_term : ∀ (t : G) (i : ι), ‖term t i‖ = ‖a i‖ := fun t i ↦ by
    have hmul : (2 * Real.pi * Complex.I * (⟪t, s i⟫ : ℂ)) =
        ((2 * Real.pi * ⟪t, s i⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [term]
    rw [norm_mul, hmul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum : ∀ t : G, Summable (term t) :=
    fun t ↦ .of_norm <| by simpa [hnorm_term] using ha
  have hF : ∀ F : Finset ι, IsAlmostPeriodic (fun t : G ↦ ∑ i ∈ F, term t i) :=
    fun F ↦ IsAlmostPeriodic.finset_sum F fun i _ ↦
      (isAlmostPeriodic_exp_two_pi_I_inner (s i)).smul (a i)
  have htend : TendstoUniformly (fun F : Finset ι ↦ fun t : G ↦ ∑ i ∈ F, term t i)
      (fun t : G ↦ ∑' i, term t i) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have htail : ∀ᶠ F : Finset ι in atTop, |(∑ i ∈ F, ‖a i‖) - ∑' i, ‖a i‖| < ε := by
      have hmem := ha.hasSum (Metric.ball_mem_nhds (∑' i, ‖a i‖) hε)
      filter_upwards [hmem] with F hF
      simpa [Metric.mem_ball, Real.dist_eq] using hF
    refine htail.mono fun F hF t ↦ ?_
    rw [dist_eq_norm]
    have hsub : (∑' i, term t i) - (∑ i ∈ F, term t i) = ∑' i : {i // i ∉ F}, term t i.1 := by
      have hsplit := (hsum t).sum_add_tsum_subtype_compl F
      exact (eq_sub_of_add_eq' hsplit).symm
    rw [hsub]
    have hnorm_sum : Summable (fun i : {i // i ∉ F} ↦ ‖term t i.1‖) := by
      simpa [hnorm_term, Function.comp_def] using ha.subtype (· ∉ F)
    have hle : ‖∑' i : {i // i ∉ F}, term t i.1‖ ≤ ∑' i : {i // i ∉ F}, ‖a i.1‖ := by
      calc _ ≤ ∑' i : {i // i ∉ F}, ‖term t i.1‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ = ∑' i : {i // i ∉ F}, ‖a i.1‖ := by simp [hnorm_term]
    have htsplit : (∑ i ∈ F, ‖a i‖) + (∑' i : {i // i ∉ F}, ‖a i.1‖) = ∑' i, ‖a i‖ :=
      ha.sum_add_tsum_subtype_compl F
    have hnonneg : 0 ≤ ∑' i : {i // i ∉ F}, ‖a i.1‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    have habs : ∑' i : {i // i ∉ F}, ‖a i.1‖ = |(∑ i ∈ F, ‖a i‖) - ∑' i, ‖a i‖| := by
      have heq : (∑ i ∈ F, ‖a i‖) - ∑' i, ‖a i‖ = -(∑' i : {i // i ∉ F}, ‖a i.1‖) := by linarith
      rw [heq, abs_neg, abs_of_nonneg hnonneg]
    linarith
  exact IsAlmostPeriodic.of_tendstoUniformly (Filter.Eventually.of_forall hF) htend

end TrigonometricSeries

end AlmostPeriodic

end
