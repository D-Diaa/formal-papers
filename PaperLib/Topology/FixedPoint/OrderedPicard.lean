module

public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Picard Operators and Ordered Comparison Principles

This module develops topological Picard operators (`IsPicardOperator`), connects Banach
contractions (`ContractingWith`) on nonempty complete metric spaces to Picard operators, proves
sharp order-comparison theorems for monotone Picard operators using closed upper and lower
order-intervals (as well as the `[OrderClosedTopology]` specialization), and provides both a
positive `[OrderClosedTopology]` witness on $[0, 1]$ and a metric-complete sharpness counterexample
demonstrating that closedness of $[u, \infty)$ is essential.

## Main declarations

- `FixedPoint.IsPicardOperator`, `FixedPoint.isPicardOperator_iff`,
  `FixedPoint.IsPicardOperator.existsUnique_fixedPt`, `FixedPoint.IsPicardOperator.fixedPoint`,
  `FixedPoint.IsPicardOperator.fixedPoint_def`,
  `FixedPoint.IsPicardOperator.isFixedPt_fixedPoint`,
  `FixedPoint.IsPicardOperator.mem_fixedPoints_fixedPoint`,
  `FixedPoint.IsPicardOperator.eq_fixedPoint_of_isFixedPt`,
  `FixedPoint.IsPicardOperator.fixedPoints_eq_singleton`,
  `FixedPoint.IsPicardOperator.tendsto_iterate_fixedPoint`: definition and core API for Picard
  operators on topological spaces.
- `ContractingWith.isPicardOperator`, `ContractingWith.fixedPoint_eq_contractingFixedPoint`:
  bridge from Banach contractions on nonempty complete metric spaces to
  `FixedPoint.IsPicardOperator`.
- `FixedPoint.IsPicardOperator.le_fixedPoint_of_le_apply`,
  `FixedPoint.IsPicardOperator.le_of_le_apply_of_isFixedPt`,
  `FixedPoint.IsPicardOperator.le_fixedPoint_of_le_apply'`,
  `FixedPoint.IsPicardOperator.le_of_le_apply_of_isFixedPt'`,
  `FixedPoint.IsPicardOperator.fixedPoint_le_of_apply_le`,
  `FixedPoint.IsPicardOperator.le_of_apply_le_of_isFixedPt`,
  `FixedPoint.IsPicardOperator.fixedPoint_le_of_apply_le'`,
  `FixedPoint.IsPicardOperator.le_of_apply_le_of_isFixedPt'`,
  `FixedPoint.IsPicardOperator.fixedPoint_mem_Icc_of_le_apply_of_apply_le`,
  `FixedPoint.IsPicardOperator.fixedPoint_mem_Icc_of_le_apply_of_apply_le'`: sharp ordered Picard
  comparison theorems and their `[OrderClosedTopology]` specializations.
- `FixedPoint.unitIntervalAffineMap`, `FixedPoint.contractingWith_unitIntervalAffineMap`,
  `FixedPoint.isPicardOperator_unitIntervalAffineMap`, `FixedPoint.monotone_unitIntervalAffineMap`,
  `FixedPoint.zero_le_fixedPoint_unitIntervalAffineMap`,
  `FixedPoint.fixedPoint_mem_Icc_unitIntervalAffineMap`,
  `FixedPoint.fixedPoint_unitIntervalAffineMap`: positive `[OrderClosedTopology]` witness on
  `Set.Icc (0 : ℝ) 1`.
- `FixedPoint.DetachedTopUnitInterval`, `FixedPoint.DetachedTopUnitInterval.affineMap`,
  `FixedPoint.DetachedTopUnitInterval.contractingWith_affineMap`,
  `FixedPoint.DetachedTopUnitInterval.isPicardOperator_affineMap`,
  `FixedPoint.DetachedTopUnitInterval.fixedPoint_affineMap`,
  `FixedPoint.DetachedTopUnitInterval.monotone_affineMap`,
  `FixedPoint.DetachedTopUnitInterval.zero_le_affineMap_zero`,
  `FixedPoint.DetachedTopUnitInterval.not_zero_le_fixedPoint_affineMap`,
  `FixedPoint.DetachedTopUnitInterval.not_isClosed_Ici_zero`,
  `FixedPoint.exists_ordered_picard_sharpness_witness`: sharpness counterexample on $[0, 1]$ with
  $1$ detached from the partial order.
-/

@[expose] public section

open Filter Function Set
open scoped NNReal Topology

namespace FixedPoint

/-! ### 1. Picard Operators and Banach Contractions -/

section PicardOperator

/-- A self-mapping $T : X \to X$ on a topological space is a *Picard operator* if it admits a
unique fixed point $u \in X$ (i.e., $\mathrm{Fix}(T) = \{u\}$) and every Picard orbit
$(T^{[n]}(x_0))_{n \ge 0}$ converges to $u$. -/
def IsPicardOperator {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∃ u : X, Function.fixedPoints T = {u} ∧ ∀ x₀ : X, Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 u)

/-- Unfolding characterization of `IsPicardOperator T`. -/
@[grind =]
lemma isPicardOperator_iff {X : Type*} [TopologicalSpace X] {T : X → X} :
    IsPicardOperator T ↔
      ∃ u : X, Function.fixedPoints T = {u} ∧ ∀ x₀ : X, Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 u) :=
  Iff.rfl

namespace IsPicardOperator

variable {X : Type*} [TopologicalSpace X] {T : X → X}

/-- A Picard operator admits a unique fixed point in $X$. -/
theorem existsUnique_fixedPt (hT : IsPicardOperator T) : ∃! u : X, Function.IsFixedPt T u := by
  obtain ⟨u, hfix, _⟩ := hT
  refine ⟨u, ?_, fun v hv ↦ ?_⟩
  · change u ∈ Function.fixedPoints T
    rw [hfix]
    exact Set.mem_singleton u
  · have hv' : v ∈ Function.fixedPoints T := hv
    rw [hfix] at hv'
    exact hv'

/-- Distinguished unique fixed point of a Picard operator $T : X \to X$. -/
noncomputable def fixedPoint (hT : IsPicardOperator T) : X :=
  hT.existsUnique_fixedPt.choose

/-- Explicit definition of `IsPicardOperator.fixedPoint`. -/
lemma fixedPoint_def (hT : IsPicardOperator T) :
    hT.fixedPoint = hT.existsUnique_fixedPt.choose :=
  rfl

/-- `IsPicardOperator.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsPicardOperator T) : Function.IsFixedPt T hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.1

/-- `IsPicardOperator.fixedPoint` belongs to `Function.fixedPoints T`. -/
theorem mem_fixedPoints_fixedPoint (hT : IsPicardOperator T) :
    hT.fixedPoint ∈ Function.fixedPoints T :=
  hT.isFixedPt_fixedPoint

/-- Uniqueness characterization of `IsPicardOperator.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsPicardOperator T) {q : X}
    (hq : Function.IsFixedPt T q) : q = hT.fixedPoint :=
  hT.existsUnique_fixedPt.choose_spec.2 q hq

/-- The fixed-point set of a Picard operator is the singleton `{hT.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (hT : IsPicardOperator T) :
    Function.fixedPoints T = {hT.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ hT.eq_fixedPoint_of_isFixedPt hq, fun hq ↦ hq.symm ▸ hT.isFixedPt_fixedPoint⟩

/-- Every Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ converges to `IsPicardOperator.fixedPoint`. -/
theorem tendsto_iterate_fixedPoint (hT : IsPicardOperator T) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 hT.fixedPoint) := by
  have ⟨u, hfix, htend⟩ := hT
  have hu : Function.IsFixedPt T u := by
    change u ∈ Function.fixedPoints T
    rw [hfix]
    exact Set.mem_singleton u
  simpa only [hT.eq_fixedPoint_of_isFixedPt hu] using htend x₀

end IsPicardOperator

end PicardOperator

end FixedPoint

namespace ContractingWith

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {K : ℝ≥0} {T : X → X}

/-- Every Banach contraction (`ContractingWith`) on a nonempty complete metric space is a Picard
operator. -/
theorem isPicardOperator (hT : ContractingWith K T) : FixedPoint.IsPicardOperator T := by
  refine ⟨hT.fixedPoint T, Set.ext fun x ↦ ?_, hT.tendsto_iterate_fixedPoint⟩
  exact ⟨fun hx ↦ hT.fixedPoint_unique hx, fun hx ↦ hx ▸ hT.fixedPoint_isFixedPt⟩

/-- The distinguished Picard fixed point of a Banach contraction coincides with
`ContractingWith.fixedPoint`. -/
theorem fixedPoint_eq_contractingFixedPoint (hT : ContractingWith K T) :
    hT.isPicardOperator.fixedPoint = hT.fixedPoint T :=
  hT.fixedPoint_unique hT.isPicardOperator.isFixedPt_fixedPoint

end ContractingWith

namespace FixedPoint

/-! ### 2. Ordered Picard Comparison Principles -/

section OrderedPicardComparison

namespace IsPicardOperator

private lemma le_iterate_of_le_apply {X : Type*} [Preorder X] {T : X → X}
    (hmono : Monotone T) {u : X} (hu : u ≤ T u) : ∀ n : ℕ, u ≤ T^[n] u
  | 0 => le_rfl
  | n + 1 => hu.trans <| by
    rw [Function.iterate_succ_apply']
    exact hmono (le_iterate_of_le_apply hmono hu n)

private lemma iterate_le_of_apply_le {X : Type*} [Preorder X] {T : X → X}
    (hmono : Monotone T) {v : X} (hv : T v ≤ v) : ∀ n : ℕ, T^[n] v ≤ v
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hmono (iterate_le_of_apply_le hmono hv n)).trans hv

variable {X : Type*} [Preorder X] [TopologicalSpace X] {T : X → X}

/-- Sharp lower comparison principle for monotone Picard operators: if $u \le T u$ and the upper
interval $[u, \infty)$ is closed, then $u \le u^*$ for the unique fixed point $u^*$ of $T$. -/
theorem le_fixedPoint_of_le_apply (hT : IsPicardOperator T) (hmono : Monotone T)
    {u : X} (hu : u ≤ T u) (hclosed : IsClosed (Set.Ici u)) : u ≤ hT.fixedPoint :=
  hclosed.mem_of_tendsto (hT.tendsto_iterate_fixedPoint u)
    (Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (le_iterate_of_le_apply hmono hu n))

/-- Lower comparison principle against any fixed point $u^*$ of a monotone Picard operator when
$[u, \infty)$ is closed. -/
theorem le_of_le_apply_of_isFixedPt (hT : IsPicardOperator T) (hmono : Monotone T)
    {u u_star : X} (hu : u ≤ T u) (hclosed : IsClosed (Set.Ici u))
    (hu_star : Function.IsFixedPt T u_star) : u ≤ u_star :=
  (hT.eq_fixedPoint_of_isFixedPt hu_star).symm ▸ hT.le_fixedPoint_of_le_apply hmono hu hclosed

/-- Lower comparison principle for monotone Picard operators in an `OrderClosedTopology`. -/
theorem le_fixedPoint_of_le_apply' [OrderClosedTopology X] (hT : IsPicardOperator T)
    (hmono : Monotone T) {u : X} (hu : u ≤ T u) : u ≤ hT.fixedPoint :=
  hT.le_fixedPoint_of_le_apply hmono hu isClosed_Ici

/-- Lower comparison principle against any fixed point in an `OrderClosedTopology`. -/
theorem le_of_le_apply_of_isFixedPt' [OrderClosedTopology X] (hT : IsPicardOperator T)
    (hmono : Monotone T) {u u_star : X} (hu : u ≤ T u)
    (hu_star : Function.IsFixedPt T u_star) : u ≤ u_star :=
  hT.le_of_le_apply_of_isFixedPt hmono hu isClosed_Ici hu_star

/-- Sharp upper comparison principle for monotone Picard operators: if $T v \le v$ and the lower
interval $(-\infty, v]$ is closed, then $u^* \le v$ for the unique fixed point $u^*$ of $T$. -/
theorem fixedPoint_le_of_apply_le (hT : IsPicardOperator T) (hmono : Monotone T)
    {v : X} (hv : T v ≤ v) (hclosed : IsClosed (Set.Iic v)) : hT.fixedPoint ≤ v :=
  hclosed.mem_of_tendsto (hT.tendsto_iterate_fixedPoint v)
    (Eventually.of_forall fun n ↦ Set.mem_Iic.mpr (iterate_le_of_apply_le hmono hv n))

/-- Upper comparison principle against any fixed point $u^*$ of a monotone Picard operator when
$(-\infty, v]$ is closed. -/
theorem le_of_apply_le_of_isFixedPt (hT : IsPicardOperator T) (hmono : Monotone T)
    {v u_star : X} (hv : T v ≤ v) (hclosed : IsClosed (Set.Iic v))
    (hu_star : Function.IsFixedPt T u_star) : u_star ≤ v :=
  (hT.eq_fixedPoint_of_isFixedPt hu_star).symm ▸ hT.fixedPoint_le_of_apply_le hmono hv hclosed

/-- Upper comparison principle for monotone Picard operators in an `OrderClosedTopology`. -/
theorem fixedPoint_le_of_apply_le' [OrderClosedTopology X] (hT : IsPicardOperator T)
    (hmono : Monotone T) {v : X} (hv : T v ≤ v) : hT.fixedPoint ≤ v :=
  hT.fixedPoint_le_of_apply_le hmono hv isClosed_Iic

/-- Upper comparison principle against any fixed point in an `OrderClosedTopology`. -/
theorem le_of_apply_le_of_isFixedPt' [OrderClosedTopology X] (hT : IsPicardOperator T)
    (hmono : Monotone T) {v u_star : X} (hv : T v ≤ v)
    (hu_star : Function.IsFixedPt T u_star) : u_star ≤ v :=
  hT.le_of_apply_le_of_isFixedPt hmono hv isClosed_Iic hu_star

/-- Two-sided interval trapping for monotone Picard operators: if $u \le T u$, $T v \le v$, and
both $[u, \infty)$ and $(-\infty, v]$ are closed, then $u^* \in [u, v]$. -/
theorem fixedPoint_mem_Icc_of_le_apply_of_apply_le (hT : IsPicardOperator T) (hmono : Monotone T)
    {u v : X} (hu : u ≤ T u) (hv : T v ≤ v) (hclosed_u : IsClosed (Set.Ici u))
    (hclosed_v : IsClosed (Set.Iic v)) : hT.fixedPoint ∈ Set.Icc u v :=
  ⟨hT.le_fixedPoint_of_le_apply hmono hu hclosed_u,
    hT.fixedPoint_le_of_apply_le hmono hv hclosed_v⟩

/-- Two-sided interval trapping for monotone Picard operators in an `OrderClosedTopology`. -/
theorem fixedPoint_mem_Icc_of_le_apply_of_apply_le' [OrderClosedTopology X]
    (hT : IsPicardOperator T) (hmono : Monotone T) {u v : X} (hu : u ≤ T u) (hv : T v ≤ v) :
    hT.fixedPoint ∈ Set.Icc u v :=
  hT.fixedPoint_mem_Icc_of_le_apply_of_apply_le hmono hu hv isClosed_Ici isClosed_Iic

end IsPicardOperator

end OrderedPicardComparison

/-! ### 3. Positive Witness on `[0, 1]` -/

section PositiveWitness

/-- The affine contraction $T(x) = (1 + x) / 2$ on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitIntervalAffineMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 + x.1) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- Explicit unfolding formula for `unitIntervalAffineMap`. -/
lemma unitIntervalAffineMap_def :
    unitIntervalAffineMap =
      fun x : Set.Icc (0 : ℝ) 1 ↦ ⟨(1 + x.1) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩ :=
  rfl

/-- Underlying real value of `unitIntervalAffineMap x`. -/
@[simp, grind =]
lemma coe_unitIntervalAffineMap (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalAffineMap x : ℝ) = (1 + x.1) / 2 :=
  rfl

/-- `unitIntervalAffineMap` is a Banach contraction with constant $1 / 2$ on `[0, 1]`. -/
theorem contractingWith_unitIntervalAffineMap :
    ContractingWith (1 / 2) unitIntervalAffineMap := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, coe_unitIntervalAffineMap, coe_unitIntervalAffineMap, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq,
    show (1 + x.1) / 2 - (1 + y.1) / 2 = (1 / 2 : ℝ) * (x.1 - y.1) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- `unitIntervalAffineMap` is a Picard operator on `[0, 1]`. -/
theorem isPicardOperator_unitIntervalAffineMap : IsPicardOperator unitIntervalAffineMap := by
  have : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  exact contractingWith_unitIntervalAffineMap.isPicardOperator

/-- `unitIntervalAffineMap` is monotone for the standard order on `[0, 1]`. -/
theorem monotone_unitIntervalAffineMap : Monotone unitIntervalAffineMap := by
  intro x y hxy
  change (unitIntervalAffineMap x : ℝ) ≤ (unitIntervalAffineMap y : ℝ)
  simp only [coe_unitIntervalAffineMap]
  linarith [show (x : ℝ) ≤ (y : ℝ) from hxy]

/-- Lower comparison application on `[0, 1]`: $0 \le u^*$ for `unitIntervalAffineMap`. -/
theorem zero_le_fixedPoint_unitIntervalAffineMap :
    (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ≤
      isPicardOperator_unitIntervalAffineMap.fixedPoint :=
  isPicardOperator_unitIntervalAffineMap.le_fixedPoint_of_le_apply'
    monotone_unitIntervalAffineMap (by change (0 : ℝ) ≤ (1 + 0) / 2; norm_num)

/-- Two-sided interval containment on `[0, 1]`: $u^* \in [0, 1]$ via `OrderClosedTopology`. -/
theorem fixedPoint_mem_Icc_unitIntervalAffineMap :
    isPicardOperator_unitIntervalAffineMap.fixedPoint ∈
      Set.Icc (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)
        ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ :=
  isPicardOperator_unitIntervalAffineMap.fixedPoint_mem_Icc_of_le_apply_of_apply_le'
    monotone_unitIntervalAffineMap (by change (0 : ℝ) ≤ (1 + 0) / 2; norm_num)
    (by change (1 + (1 : ℝ)) / 2 ≤ 1; norm_num)

/-- The unique fixed point of `unitIntervalAffineMap` on `[0, 1]` is $1$. -/
theorem fixedPoint_unitIntervalAffineMap :
    isPicardOperator_unitIntervalAffineMap.fixedPoint = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ :=
  (isPicardOperator_unitIntervalAffineMap.eq_fixedPoint_of_isFixedPt
    (Subtype.ext (by simp))).symm

end PositiveWitness

/-! ### 4. Sharpness Counterexample on `DetachedTopUnitInterval` -/

/-- Wrapper over `Set.Icc (0 : ℝ) 1` equipped with the Euclidean metric and the partial order
$x \preceq y \iff x = y \lor (x < y \land y < 1)$, which isolates the top endpoint $1$. -/
@[ext]
structure DetachedTopUnitInterval where
  /-- Underlying point in `Set.Icc (0 : ℝ) 1`. -/
  val : Set.Icc (0 : ℝ) 1

namespace DetachedTopUnitInterval

/-- Unfolding projection lemma for `DetachedTopUnitInterval.mk`. -/
@[simp]
lemma val_mk (x : Set.Icc (0 : ℝ) 1) : (DetachedTopUnitInterval.mk x).val = x := rfl

instance : Zero DetachedTopUnitInterval := ⟨⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩⟩

instance : One DetachedTopUnitInterval := ⟨⟨⟨1, Set.right_mem_Icc.mpr zero_le_one⟩⟩⟩

/-- Real value of `0 : DetachedTopUnitInterval`. -/
@[simp, grind =]
lemma val_zero : ((0 : DetachedTopUnitInterval).val : ℝ) = 0 := rfl

/-- Real value of `1 : DetachedTopUnitInterval`. -/
@[simp, grind =]
lemma val_one : ((1 : DetachedTopUnitInterval).val : ℝ) = 1 := rfl

instance : Nonempty DetachedTopUnitInterval := ⟨0⟩

instance : Nontrivial DetachedTopUnitInterval :=
  ⟨⟨0, 1, fun h ↦ by
    have hv := congr_arg (fun z : DetachedTopUnitInterval ↦ (z.val : ℝ)) h
    norm_num at hv⟩⟩

instance : MetricSpace DetachedTopUnitInterval :=
  MetricSpace.induced DetachedTopUnitInterval.val
    (fun _ _ h ↦ DetachedTopUnitInterval.ext h) inferInstance

/-- Distance on `DetachedTopUnitInterval` coincides with the subspace Euclidean distance. -/
@[simp, grind =]
lemma dist_eq (x y : DetachedTopUnitInterval) : dist x y = dist x.val y.val := rfl

instance : CompleteSpace DetachedTopUnitInterval := by
  have : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hval : CauchySeq (fun n ↦ (u n).val) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hval
  have hl' : Tendsto (fun n ↦ dist (u n).val l) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hl
  exact ⟨⟨l⟩, tendsto_iff_dist_tendsto_zero.mpr hl'⟩

instance : PartialOrder DetachedTopUnitInterval where
  le x y := x.val = y.val ∨ (x.val < y.val ∧ (y.val : ℝ) < 1)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with hxy | ⟨hxy, hy1⟩
    · simpa [DetachedTopUnitInterval.ext hxy] using hyz
    · rcases hyz with hyz | ⟨hyz, hz1⟩
      · exact Or.inr ⟨hyz ▸ hxy, hyz ▸ hy1⟩
      · exact Or.inr ⟨hxy.trans hyz, hz1⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | ⟨hxy, _⟩
    · exact DetachedTopUnitInterval.ext hxy
    · rcases hyx with hyx | ⟨hyx, _⟩
      · exact DetachedTopUnitInterval.ext hyx.symm
      · exact absurd (hxy.trans hyx) (lt_irrefl _)

/-- Characterization of the detached-top partial order on `DetachedTopUnitInterval`. -/
@[grind =]
lemma le_iff (x y : DetachedTopUnitInterval) :
    x ≤ y ↔ x.val = y.val ∨ (x.val < y.val ∧ (y.val : ℝ) < 1) :=
  Iff.rfl

/-- The affine contraction $T(x) = (1 + x) / 2$ lifted to `DetachedTopUnitInterval`. -/
noncomputable def affineMap (x : DetachedTopUnitInterval) : DetachedTopUnitInterval :=
  ⟨unitIntervalAffineMap x.val⟩

/-- Explicit unfolding formula for `DetachedTopUnitInterval.affineMap`. -/
lemma affineMap_def :
    affineMap = fun x : DetachedTopUnitInterval ↦ ⟨unitIntervalAffineMap x.val⟩ :=
  rfl

/-- Underlying `Set.Icc (0 : ℝ) 1` value of `DetachedTopUnitInterval.affineMap x`. -/
@[simp, grind =]
lemma val_affineMap (x : DetachedTopUnitInterval) :
    (affineMap x).val = unitIntervalAffineMap x.val :=
  rfl

/-- `DetachedTopUnitInterval.affineMap` is a Banach contraction with constant $1 / 2$. -/
theorem contractingWith_affineMap : ContractingWith (1 / 2) affineMap :=
  ⟨contractingWith_unitIntervalAffineMap.1, fun x y ↦
    contractingWith_unitIntervalAffineMap.2 x.val y.val⟩

/-- `DetachedTopUnitInterval.affineMap` is a Picard operator on `DetachedTopUnitInterval`. -/
theorem isPicardOperator_affineMap : IsPicardOperator affineMap :=
  contractingWith_affineMap.isPicardOperator

/-- The unique fixed point of `DetachedTopUnitInterval.affineMap` is `1`. -/
theorem fixedPoint_affineMap : isPicardOperator_affineMap.fixedPoint = 1 :=
  (isPicardOperator_affineMap.eq_fixedPoint_of_isFixedPt
    (by ext; norm_num [Subtype.ext_iff])).symm

/-- `DetachedTopUnitInterval.affineMap` is monotone for the detached-top partial order. -/
theorem monotone_affineMap : Monotone affineMap := by
  intro x y hxy
  rw [le_iff] at hxy ⊢
  rcases hxy with hxy | ⟨hxy, hy1⟩
  · exact Or.inl (by simp [DetachedTopUnitInterval.ext hxy])
  · refine Or.inr ⟨?_, ?_⟩
    · change (1 + (x.val : ℝ)) / 2 < (1 + (y.val : ℝ)) / 2
      linarith [show (x.val : ℝ) < (y.val : ℝ) from hxy]
    · change (1 + (y.val : ℝ)) / 2 < 1
      linarith

/-- At $0$, the comparison hypothesis $0 \le T(0)$ holds in `DetachedTopUnitInterval`. -/
theorem zero_le_affineMap_zero : (0 : DetachedTopUnitInterval) ≤ affineMap 0 := by
  rw [le_iff]
  exact Or.inr ⟨by change (0 : ℝ) < (1 + 0) / 2; norm_num,
    by change (1 + (0 : ℝ)) / 2 < 1; norm_num⟩

/-- Yet $0 \le u^*$ fails in `DetachedTopUnitInterval` because $u^* = 1$ is order-isolated. -/
theorem not_zero_le_fixedPoint_affineMap :
    ¬ ((0 : DetachedTopUnitInterval) ≤ isPicardOperator_affineMap.fixedPoint) := by
  rw [fixedPoint_affineMap, le_iff]
  rintro (h | ⟨_, h1⟩)
  · have hv := congr_arg Subtype.val h
    norm_num at hv
  · norm_num at h1

/-- Consequently, the upper interval `Set.Ici (0 : DetachedTopUnitInterval)` is not closed. -/
theorem not_isClosed_Ici_zero : ¬ IsClosed (Set.Ici (0 : DetachedTopUnitInterval)) :=
  fun hclosed ↦ not_zero_le_fixedPoint_affineMap
    (isPicardOperator_affineMap.le_fixedPoint_of_le_apply monotone_affineMap
      zero_le_affineMap_zero hclosed)

end DetachedTopUnitInterval

/-- Sharpness witness: on a nontrivial complete metric partially ordered space, a monotone Banach
contraction with $u \le T u$ can still satisfy $\neg (u \le u^*)$ when $[u, \infty)$ fails to be
closed. -/
theorem exists_ordered_picard_sharpness_witness :
    ∃ (X : Type) (m : MetricSpace X) (po : PartialOrder X) (T : X → X) (u : X)
      (hT : @IsPicardOperator X m.toUniformSpace.toTopologicalSpace T),
      @CompleteSpace X m.toUniformSpace ∧ Nonempty X ∧ Nontrivial X ∧
        @ContractingWith X m.toEMetricSpace (1 / 2) T ∧
        @Monotone X X po.toPreorder po.toPreorder T ∧ @LE.le X po.toLE u (T u) ∧
        ¬ @LE.le X po.toLE u hT.fixedPoint ∧
        ¬ @IsClosed X m.toUniformSpace.toTopologicalSpace (@Set.Ici X po.toPreorder u) :=
  ⟨DetachedTopUnitInterval, inferInstance, inferInstance, DetachedTopUnitInterval.affineMap, 0,
    DetachedTopUnitInterval.isPicardOperator_affineMap, inferInstance, inferInstance, inferInstance,
    DetachedTopUnitInterval.contractingWith_affineMap, DetachedTopUnitInterval.monotone_affineMap,
    DetachedTopUnitInterval.zero_le_affineMap_zero,
    DetachedTopUnitInterval.not_zero_le_fixedPoint_affineMap,
    DetachedTopUnitInterval.not_isClosed_Ici_zero⟩

end FixedPoint
