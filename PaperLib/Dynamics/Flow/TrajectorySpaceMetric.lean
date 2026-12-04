/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted Integral Metric on Bounded Continuous Forward Trajectories

This module equips the space `Dynamics.BoundedTraj M := BoundedContinuousFunction ℝ≥0 M` of
bounded continuous forward trajectories in a pseudometric or metric space `M` with the discounted
$L^1$ integral metric
$$d(f, g) = \sum_{i=0}^{\infty} 2^{-i} \int_i^{i+1} d_M(f(t), g(t))\,dt,$$
whose induced topology is coarser than or equal to the uniform supremum metric on
`BoundedContinuousFunction ℝ≥0 M` (since $d(f, g) \le 2\,d_\infty(f, g)$), and strictly
coarser in general (for instance on $\mathbb{R}$, where it is a discounted $L^1_{\mathrm{loc}}$-type
metric). Because `BoundedTraj M` is an abbreviation for
`BoundedContinuousFunction ℝ≥0 M`, which already carries the uniform supremum metric in Mathlib,
the discounted integral pseudometric and metric structures `Dynamics.weightedTrajPseudoMetricSpace`
and `Dynamics.weightedTrajMetricSpace` are provided as explicit definitions rather than global
typeclass instances.

We also define the time-one forward shift `Dynamics.timeOneShift` sending $f$ to
$t \mapsto f(t + 1)$, prove that it is $2$-Lipschitz (and hence continuous) with respect to
`Dynamics.weightedTrajPseudoMetricSpace`, and exhibit a non-degenerate witness on $\mathbb{R}$.
All declarations use standard Lean axioms.

## Main definitions

* `Dynamics.BoundedTraj`: bounded continuous forward trajectories `ℝ≥0 →ᵇ M`.
* `Dynamics.weightedTrajInterval`: the `i`-th dyadically discounted unit-interval integral
  `2⁻¹ ^ i * ∫ t in i..i+1, dist (f t) (g t)`.
* `Dynamics.weightedTrajDist`: the discounted $L^1$ trajectory distance
  `∑' i, weightedTrajInterval f g i`.
* `Dynamics.weightedTrajPseudoMetricSpace`, `Dynamics.weightedTrajMetricSpace`: explicit
  pseudometric and metric structures on `Dynamics.BoundedTraj M`.
* `Dynamics.timeOneShift`: the time-one forward shift `t ↦ f (t + 1)`.

## Main results

* `Dynamics.summable_weightedTrajInterval`: summability of the dyadically weighted interval
  integrals for bounded continuous trajectories.
* `Dynamics.eq_of_weightedTrajDist_eq_zero`: definiteness of `Dynamics.weightedTrajDist` when
  `M` is a metric space.
* `Dynamics.weightedTrajDist_timeOneShift_le`, `Dynamics.lipschitzWith_timeOneShift`,
  `Dynamics.continuous_timeOneShift`: $2$-Lipschitz continuity of the time-one shift.
* `Dynamics.exists_nontrivial_weightedTrajDist_pos`: non-degenerate positive distance witness
  on `ℝ`.

## References

* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6,
  Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, New York, 1987,
  ISBN 0-07-100276-6.
* C. Chicone, *Ordinary Differential Equations with Applications*, Texts in Applied
  Mathematics 34, Springer, New York, 1999, DOI `10.1007/b97645`.
-/

open MeasureTheory Set Filter
open scoped NNReal Topology

public section

namespace Dynamics

universe u

/-- A bounded continuous forward trajectory in a pseudometric space `M`, modeled as a bounded
continuous map `BoundedContinuousFunction ℝ≥0 M`. -/
abbrev BoundedTraj (M : Type u) [PseudoMetricSpace M] := BoundedContinuousFunction ℝ≥0 M

/-- The `i`-th dyadically discounted unit-interval integral contributing to `weightedTrajDist`. -/
@[expose]
noncomputable def weightedTrajInterval {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) (i : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ i * ∫ t in (i : ℝ)..((i : ℝ) + 1),
    dist (f (Real.toNNReal t)) (g (Real.toNNReal t))

/-- Definitional expansion of `weightedTrajInterval`. -/
@[simp]
theorem weightedTrajInterval_def {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) (i : ℕ) :
    weightedTrajInterval f g i =
      (1 / 2 : ℝ) ^ i * ∫ t in (i : ℝ)..((i : ℝ) + 1),
        dist (f (Real.toNNReal t)) (g (Real.toNNReal t)) :=
  rfl

private theorem continuous_trajDist {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) :
    Continuous fun t : ℝ ↦ dist (f (Real.toNNReal t)) (g (Real.toNNReal t)) :=
  (f.continuous.comp continuous_real_toNNReal).dist (g.continuous.comp continuous_real_toNNReal)

private theorem intervalIntegrable_trajDist {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ dist (f (Real.toNNReal t)) (g (Real.toNNReal t))) volume a b :=
  (continuous_trajDist f g).intervalIntegrable a b

/-- Each interval contribution `weightedTrajInterval f g i` is nonnegative. -/
theorem weightedTrajInterval_nonneg {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) (i : ℕ) :
    0 ≤ weightedTrajInterval f g i := by
  rw [weightedTrajInterval_def]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ dist_nonneg

/-- The `i`-th interval contribution vanishes for identical trajectories. -/
theorem weightedTrajInterval_self {M : Type u} [PseudoMetricSpace M]
    (f : BoundedTraj M) (i : ℕ) :
    weightedTrajInterval f f i = 0 := by
  simp [weightedTrajInterval_def]

/-- Symmetry of each interval contribution `weightedTrajInterval`. -/
theorem weightedTrajInterval_comm {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) (i : ℕ) :
    weightedTrajInterval f g i = weightedTrajInterval g f i := by
  simp only [weightedTrajInterval_def, dist_comm]

/-- Triangle inequality for each interval contribution `weightedTrajInterval`. -/
theorem weightedTrajInterval_triangle {M : Type u} [PseudoMetricSpace M]
    (f g h : BoundedTraj M) (i : ℕ) :
    weightedTrajInterval f h i ≤ weightedTrajInterval f g i + weightedTrajInterval g h i := by
  simp only [weightedTrajInterval_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmono :
      (∫ t in (i : ℝ)..((i : ℝ) + 1), dist (f (Real.toNNReal t)) (h (Real.toNNReal t))) ≤
        ∫ t in (i : ℝ)..((i : ℝ) + 1),
          (dist (f (Real.toNNReal t)) (g (Real.toNNReal t)) +
            dist (g (Real.toNNReal t)) (h (Real.toNNReal t))) :=
    intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_trajDist f h _ _)
      ((intervalIntegrable_trajDist f g _ _).add (intervalIntegrable_trajDist g h _ _))
      fun t _ ↦ dist_triangle _ _ _
  rwa [intervalIntegral.integral_add (intervalIntegrable_trajDist f g _ _)
    (intervalIntegrable_trajDist g h _ _)] at hmono

private theorem exists_trajDist_bound {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) :
    ∃ C : ℝ, ∀ s : ℝ≥0, dist (f s) (g s) ≤ C := by
  obtain ⟨Cf, hCf⟩ := Metric.isBounded_iff.mp f.isBounded_range
  obtain ⟨Cg, hCg⟩ := Metric.isBounded_iff.mp g.isBounded_range
  refine ⟨Cf + dist (f 0) (g 0) + Cg, fun s ↦ ?_⟩
  have h1 : dist (f s) (f 0) ≤ Cf := hCf (Set.mem_range_self s) (Set.mem_range_self 0)
  have h2 : dist (g 0) (g s) ≤ Cg := hCg (Set.mem_range_self 0) (Set.mem_range_self s)
  calc
    dist (f s) (g s) ≤ dist (f s) (f 0) + dist (f 0) (g s) := dist_triangle _ _ _
    _ ≤ dist (f s) (f 0) + (dist (f 0) (g 0) + dist (g 0) (g s)) :=
      add_le_add_right (dist_triangle _ _ _) _
    _ ≤ Cf + (dist (f 0) (g 0) + Cg) := add_le_add h1 (add_le_add_right h2 _)
    _ = Cf + dist (f 0) (g 0) + Cg := by ring

/-- Summability of the dyadically weighted interval integrals for any two bounded continuous
trajectories. -/
theorem summable_weightedTrajInterval {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) :
    Summable (weightedTrajInterval f g) := by
  obtain ⟨C, hC⟩ := exists_trajDist_bound f g
  have hgeom : Summable fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * C :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C
  refine Summable.of_nonneg_of_le (weightedTrajInterval_nonneg f g) (fun i ↦ ?_) hgeom
  rw [weightedTrajInterval_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint :
      (∫ t in (i : ℝ)..((i : ℝ) + 1), dist (f (Real.toNNReal t)) (g (Real.toNNReal t))) ≤
        ∫ _ in (i : ℝ)..((i : ℝ) + 1), C :=
    intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_trajDist f g _ _) intervalIntegrable_const fun t _ ↦ hC _
  simpa using hint

/-- The discounted $L^1$ integral distance between two bounded continuous forward trajectories. -/
@[expose]
noncomputable def weightedTrajDist {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) : ℝ :=
  ∑' i : ℕ, weightedTrajInterval f g i

/-- Definitional expansion of `weightedTrajDist`. -/
theorem weightedTrajDist_def {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) :
    weightedTrajDist f g = ∑' i : ℕ, weightedTrajInterval f g i :=
  rfl

/-- Nonnegativity of `weightedTrajDist`. -/
theorem weightedTrajDist_nonneg {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) :
    0 ≤ weightedTrajDist f g :=
  tsum_nonneg (weightedTrajInterval_nonneg f g)

/-- The discounted integral distance from a trajectory to itself is zero. -/
theorem weightedTrajDist_self {M : Type u} [PseudoMetricSpace M]
    (f : BoundedTraj M) :
    weightedTrajDist f f = 0 := by
  simp [weightedTrajDist_def]

/-- Symmetry of `weightedTrajDist`. -/
theorem weightedTrajDist_comm {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) :
    weightedTrajDist f g = weightedTrajDist g f := by
  simp only [weightedTrajDist_def, weightedTrajInterval_comm]

/-- Triangle inequality for `weightedTrajDist`. -/
theorem weightedTrajDist_triangle {M : Type u} [PseudoMetricSpace M]
    (f g h : BoundedTraj M) :
    weightedTrajDist f h ≤ weightedTrajDist f g + weightedTrajDist g h := by
  rw [weightedTrajDist_def, weightedTrajDist_def, weightedTrajDist_def,
    ← (summable_weightedTrajInterval f g).tsum_add (summable_weightedTrajInterval g h)]
  exact (summable_weightedTrajInterval f h).tsum_le_tsum
    (weightedTrajInterval_triangle f g h)
    ((summable_weightedTrajInterval f g).add (summable_weightedTrajInterval g h))

private theorem eq_zero_of_intervalIntegral_eq_zero
    {φ : ℝ → ℝ} (hcont : Continuous φ) (hnonneg : ∀ s, 0 ≤ φ s)
    {a b : ℝ} (hab : a < b) (hint : ∫ s in a..b, φ s = 0)
    {t : ℝ} (hat : a ≤ t) (htb : t < b) :
    φ t = 0 := by
  have hae : φ =ᵐ[volume.restrict (Ioc a b ∪ Ioc b a)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hnonneg) (hcont.intervalIntegrable a b)).mp hint
  have hae_ioo : ∀ᵐ s ∂volume, s ∈ Ioo a b → φ s = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioc.union measurableSet_Ioc)] at hae
    filter_upwards [hae] with s hs hmem
    exact hs (Or.inl ⟨hmem.1, hmem.2.le⟩)
  by_contra hne
  have hpos : 0 < φ t := lt_of_le_of_ne (hnonneg t) (Ne.symm hne)
  have hopen : IsOpen {s : ℝ | 0 < φ s} := isOpen_lt continuous_const hcont
  have hopen_inter : IsOpen ({s : ℝ | 0 < φ s} ∩ Ioo a b) := hopen.inter isOpen_Ioo
  have hne_empty : ({s : ℝ | 0 < φ s} ∩ Ioo a b).Nonempty := by
    rcases eq_or_lt_of_le hat with rfl | hlt
    · obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen a hpos
      have hm_pos : 0 < min (δ / 2) ((b - a) / 2) :=
        lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hab))
      refine ⟨a + min (δ / 2) ((b - a) / 2), hδ_ball ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq]
        simp only [add_sub_cancel_left, abs_of_pos hm_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      · exact ⟨by linarith, by linarith [min_le_right (δ / 2) ((b - a) / 2)]⟩
    · exact ⟨t, hpos, hlt, htb⟩
  have hmeas_pos : 0 < volume ({s : ℝ | 0 < φ s} ∩ Ioo a b) :=
    hopen_inter.measure_pos volume hne_empty
  have hsub : {s : ℝ | 0 < φ s} ∩ Ioo a b ⊆ {s : ℝ | ¬(s ∈ Ioo a b → φ s = 0)} :=
    fun _ hs h0 ↦ (h0 hs.2).not_gt hs.1
  exact hmeas_pos.ne' (measure_mono_null hsub hae_ioo)

/-- Definiteness of `weightedTrajDist` when `M` is a metric space: zero discounted integral
distance forces equality of trajectories. -/
theorem eq_of_weightedTrajDist_eq_zero {M : Type u} [MetricSpace M]
    {f g : BoundedTraj M} (h : weightedTrajDist f g = 0) :
    f = g := by
  -- Step 1: Each nonnegative interval contribution vanishes.
  have hterm : ∀ i : ℕ, weightedTrajInterval f g i = 0 := fun i ↦
    le_antisymm
      (h ▸ (summable_weightedTrajInterval f g).le_tsum i fun j _ ↦
        weightedTrajInterval_nonneg f g j)
      (weightedTrajInterval_nonneg f g i)
  -- Step 2: For each `t`, localize to the unit interval `[⌊t⌋, ⌊t⌋ + 1)` and apply continuity.
  ext t
  set i : ℕ := ⌊(t : ℝ)⌋₊
  have hint_zero :
      ∫ s in (i : ℝ)..((i : ℝ) + 1), dist (f (Real.toNNReal s)) (g (Real.toNNReal s)) = 0 := by
    have hi0 := hterm i
    rw [weightedTrajInterval_def] at hi0
    exact (mul_eq_zero.mp hi0).resolve_left (by positivity)
  have hφ_zero : dist (f (Real.toNNReal (t : ℝ))) (g (Real.toNNReal (t : ℝ))) = 0 :=
    eq_zero_of_intervalIntegral_eq_zero (continuous_trajDist f g) (fun _ ↦ dist_nonneg)
      (by linarith) hint_zero (Nat.floor_le t.coe_nonneg) (Nat.lt_floor_add_one (t : ℝ))
  have hdist0 : dist (f t) (g t) = 0 := by
    simpa [Real.toNNReal_coe] using hφ_zero
  exact eq_of_dist_eq_zero hdist0

/-- The pseudometric space structure on `BoundedTraj M` induced by `weightedTrajDist`. Not
registered as a global instance to avoid conflicting with Mathlib's uniform norm structure on
`BoundedContinuousFunction ℝ≥0 M`. -/
@[expose, instance_reducible]
noncomputable def weightedTrajPseudoMetricSpace (M : Type u) [PseudoMetricSpace M] :
    PseudoMetricSpace (BoundedTraj M) where
  dist := weightedTrajDist
  dist_self := weightedTrajDist_self
  dist_comm := weightedTrajDist_comm
  dist_triangle := weightedTrajDist_triangle

/-- Distance evaluation under `weightedTrajPseudoMetricSpace`. -/
theorem weightedTrajPseudoMetricSpace_dist_eq (M : Type u) [PseudoMetricSpace M]
    (f g : BoundedTraj M) :
    @dist (BoundedTraj M) (weightedTrajPseudoMetricSpace M).toDist f g = weightedTrajDist f g :=
  rfl

/-- The metric space structure on `BoundedTraj M` induced by `weightedTrajDist` when `M` is a
metric space. Not registered as a global instance to avoid conflicting with Mathlib's uniform
norm structure on `BoundedContinuousFunction ℝ≥0 M`. -/
@[expose, instance_reducible]
noncomputable def weightedTrajMetricSpace (M : Type u) [MetricSpace M] :
    MetricSpace (BoundedTraj M) where
  toPseudoMetricSpace := weightedTrajPseudoMetricSpace M
  eq_of_dist_eq_zero := eq_of_weightedTrajDist_eq_zero

/-- Distance evaluation under `weightedTrajMetricSpace`. -/
theorem weightedTrajMetricSpace_dist_eq (M : Type u) [MetricSpace M]
    (f g : BoundedTraj M) :
    @dist (BoundedTraj M) (weightedTrajMetricSpace M).toDist f g = weightedTrajDist f g :=
  rfl

/-- The time-one forward shift on bounded continuous trajectories, sending `f` to
`t ↦ f (t + 1)`. -/
@[expose]
def timeOneShift {M : Type u} [PseudoMetricSpace M] (f : BoundedTraj M) : BoundedTraj M :=
  f.compContinuous ⟨fun t : ℝ≥0 ↦ t + 1, by fun_prop⟩

/-- Pointwise evaluation of `timeOneShift`. -/
@[simp]
theorem timeOneShift_apply {M : Type u} [PseudoMetricSpace M]
    (f : BoundedTraj M) (t : ℝ≥0) :
    timeOneShift f t = f (t + 1) :=
  rfl

private theorem weightedTrajInterval_timeOneShift {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) (i : ℕ) :
    weightedTrajInterval (timeOneShift f) (timeOneShift g) i =
      2 * weightedTrajInterval f g (i + 1) := by
  rw [weightedTrajInterval_def, weightedTrajInterval_def]
  have hcongr :
      (∫ t in (i : ℝ)..((i : ℝ) + 1),
        dist (timeOneShift f (Real.toNNReal t)) (timeOneShift g (Real.toNNReal t))) =
      ∫ t in (i : ℝ)..((i : ℝ) + 1),
        dist (f (Real.toNNReal (t + 1))) (g (Real.toNNReal (t + 1))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht_nonneg : 0 ≤ t := le_trans (Nat.cast_nonneg i) ht.1
    have hnn : Real.toNNReal t + 1 = Real.toNNReal (t + 1) := by
      ext
      simp [Real.coe_toNNReal _ ht_nonneg, Real.coe_toNNReal _ (add_nonneg ht_nonneg zero_le_one)]
    simp only [timeOneShift_apply, hnn]
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun u : ℝ ↦ dist (f (Real.toNNReal u)) (g (Real.toNNReal u)))
    (a := (i : ℝ)) (b := (i : ℝ) + 1) (1 : ℝ)
  rw [hcongr, hshift]
  push_cast
  have hpow : (1 / 2 : ℝ) ^ i = 2 * (1 / 2 : ℝ) ^ (i + 1) := by
    rw [pow_succ']
    ring
  rw [hpow]
  ring

/-- The time-one shift expands `weightedTrajDist` by at most a factor of `2`. -/
theorem weightedTrajDist_timeOneShift_le {M : Type u} [PseudoMetricSpace M]
    (f g : BoundedTraj M) :
    weightedTrajDist (timeOneShift f) (timeOneShift g) ≤ 2 * weightedTrajDist f g := by
  have hshift_eq :
      weightedTrajDist (timeOneShift f) (timeOneShift g) =
        2 * ∑' i : ℕ, weightedTrajInterval f g (i + 1) := by
    rw [weightedTrajDist_def]
    simp_rw [weightedTrajInterval_timeOneShift]
    rw [tsum_mul_left]
  rw [hshift_eq, weightedTrajDist_def,
    ← (summable_weightedTrajInterval f g).sum_add_tsum_nat_add 1]
  simp only [Finset.range_one, Finset.sum_singleton]
  linarith [weightedTrajInterval_nonneg f g 0]

/-- The time-one shift is `2`-Lipschitz with respect to `weightedTrajPseudoMetricSpace`. -/
theorem lipschitzWith_timeOneShift (M : Type u) [PseudoMetricSpace M] :
    @LipschitzWith (BoundedTraj M) (BoundedTraj M)
      (weightedTrajPseudoMetricSpace M).toPseudoEMetricSpace
      (weightedTrajPseudoMetricSpace M).toPseudoEMetricSpace 2 timeOneShift := by
  let _ : PseudoMetricSpace (BoundedTraj M) := weightedTrajPseudoMetricSpace M
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  simpa [weightedTrajPseudoMetricSpace_dist_eq] using weightedTrajDist_timeOneShift_le f g

/-- The time-one shift is continuous in the topology induced by
`weightedTrajPseudoMetricSpace`. -/
theorem continuous_timeOneShift (M : Type u) [PseudoMetricSpace M] :
    @Continuous (BoundedTraj M) (BoundedTraj M)
      (weightedTrajPseudoMetricSpace M).toUniformSpace.toTopologicalSpace
      (weightedTrajPseudoMetricSpace M).toUniformSpace.toTopologicalSpace timeOneShift := by
  let _ : PseudoMetricSpace (BoundedTraj M) := weightedTrajPseudoMetricSpace M
  exact (lipschitzWith_timeOneShift M).continuous

/-- Non-degenerate witness on `ℝ`: the constant trajectories `0` and `1` have strictly positive
weighted trajectory distance. -/
theorem exists_nontrivial_weightedTrajDist_pos :
    ∃ f g : BoundedTraj ℝ, 0 < weightedTrajDist f g := by
  refine ⟨BoundedContinuousFunction.const ℝ≥0 0, BoundedContinuousFunction.const ℝ≥0 1, ?_⟩
  have hterm :
      ∀ i : ℕ,
        weightedTrajInterval (BoundedContinuousFunction.const ℝ≥0 (0 : ℝ))
          (BoundedContinuousFunction.const ℝ≥0 (1 : ℝ)) i = (1 / 2 : ℝ) ^ i := by
    intro i
    simp [weightedTrajInterval_def]
  rw [weightedTrajDist_def]
  simp_rw [hterm]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end Dynamics
