/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.BouschMane
public import PaperLib.Dynamics.SymbolicDynamics.BressaudQuas
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.Topology.MetricSpace.PiNat

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Shift Metric, Bousch Mañé Lemma, and Bressaud–Quas Approximation on Markov Shifts

This module equips the one-sided full shift `ℕ → A` with the canonical ultrametric
$d_\alpha(x, y) = \alpha^{\mathrm{firstDiff}(x, y)}$ ($0 < \alpha < 1$) and develops the two
analytic–combinatorial pillars underlying Contreras's (2016) Typical Periodic Optimization theorem
on one-sided topological Markov shifts:

1. **Shift ultrametric $d_\alpha$**: `shiftDist`, `shiftMetricSpace` (via
   `MetricSpace.replaceTopology`, whose topology is definitionally `Pi.topologicalSpace`), and
   `lipschitzWith_shift_one` showing `shift 1` is `α⁻¹`-Lipschitz.
2. **Bousch's Lipschitz Mañé Lemma on one-sided Markov shifts**: `isRectifiableWith_iterate_markov`
   and `exists_coboundary_oneSidedMarkovShift`, producing a calibrated Lipschitz sub-action `w`
   with `f - β + w - w ∘ T ≤ 0` on any nonempty `oneSidedMarkovShift M`.
3. **Bressaud–Quas super-exponential periodic orbit approximation**: `kBlockMatrix` and
   `exists_periodicPt_superexp_approx`, finding periodic orbits `z` of period `q ≥ 1` with
   `q ^ D * ∑ i < q, (-g (T^[i] z)) ≤ η` for every `D : ℕ` and `η > 0`.

## Main declarations

* `SymbolicDynamics.FullShift.shiftDist`, `SymbolicDynamics.FullShift.shiftMetricSpace`,
  `SymbolicDynamics.FullShift.lipschitzWith_shift_one`.
* `SymbolicDynamics.FullShift.infDistHolder`, `SymbolicDynamics.FullShift.infDistHolder_apply`,
  `SymbolicDynamics.FullShift.norm_infDistHolder_le_two`.
* `SymbolicDynamics.FullShift.isRectifiableWith_iterate_markov`,
  `SymbolicDynamics.FullShift.exists_coboundary_oneSidedMarkovShift`.
* `SymbolicDynamics.FullShift.kBlockMatrix`,
  `SymbolicDynamics.FullShift.exists_periodicPt_superexp_approx`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal

namespace SymbolicDynamics.FullShift

/-! ### 1. Shift Metric `d_α` on `ℕ → A` for `0 < α < 1` -/

section ShiftMetric
variable {A : Type*}

/-- The shift distance `d_α(x, y) = α ^ PiNat.firstDiff x y` for `x ≠ y` and `0` for `x = y`. -/
noncomputable def shiftDist (α : ℝ) (x y : ℕ → A) : ℝ := by
  classical exact if x = y then 0 else α ^ PiNat.firstDiff x y

/-- Definitional expansion of `shiftDist`. -/
theorem shiftDist_def (α : ℝ) (x y : ℕ → A) :
    shiftDist α x y = by classical exact if x = y then 0 else α ^ PiNat.firstDiff x y := rfl

/-- `shiftDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem shiftDist_self (α : ℝ) (x : ℕ → A) : shiftDist α x x = 0 := by classical simp [shiftDist]

/-- `shiftDist` for distinct sequences equals `α ^ PiNat.firstDiff x y`. -/
theorem shiftDist_of_ne (α : ℝ) {x y : ℕ → A} (h : x ≠ y) :
    shiftDist α x y = α ^ PiNat.firstDiff x y := by classical simp [shiftDist, h]

/-- `shiftDist` is symmetric. -/
theorem shiftDist_comm (α : ℝ) (x y : ℕ → A) : shiftDist α x y = shiftDist α y x := by
  classical simp [shiftDist, eq_comm, PiNat.firstDiff_comm]

/-- `shiftDist` is nonnegative whenever `0 ≤ α`. -/
theorem shiftDist_nonneg {α : ℝ} (hα : 0 ≤ α) (x y : ℕ → A) : 0 ≤ shiftDist α x y := by
  rcases eq_or_ne x y with rfl | h; · simp
  rw [shiftDist_of_ne α h]; exact pow_nonneg hα _

/-- For `0 < α`, `shiftDist α x y = 0` iff `x = y`. -/
@[simp] theorem shiftDist_eq_zero {α : ℝ} (hα : 0 < α) {x y : ℕ → A} :
    shiftDist α x y = 0 ↔ x = y := by
  rcases eq_or_ne x y with rfl | h; · simp
  rw [shiftDist_of_ne α h]; exact iff_of_false (pow_ne_zero _ hα.ne') h

/-- For `0 ≤ α ≤ 1`, `shiftDist α x y ≤ 1`. -/
theorem shiftDist_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : ℕ → A) :
    shiftDist α x y ≤ 1 := by
  rcases eq_or_ne x y with rfl | h; · simp
  rw [shiftDist_of_ne α h]; exact pow_le_one₀ hα0 hα1

/-- Ultrametric inequality for `shiftDist` when `0 < α < 1`. -/
theorem shiftDist_triangle_le_max {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x y z : ℕ → A) :
    shiftDist α x z ≤ max (shiftDist α x y) (shiftDist α y z) := by
  rcases eq_or_ne x z with rfl | hxz; · simp [shiftDist_nonneg hα0.le]
  rcases eq_or_ne x y with rfl | hxy; · simp
  rcases eq_or_ne y z with rfl | hyz; · simp
  rw [shiftDist_of_ne α hxz, shiftDist_of_ne α hxy, shiftDist_of_ne α hyz, le_max_iff]
  rcases min_le_iff.mp (PiNat.min_firstDiff_le x y z hxz) with h | h
  · exact Or.inl (pow_le_pow_of_le_one hα0.le hα1.le h)
  · exact Or.inr (pow_le_pow_of_le_one hα0.le hα1.le h)

/-- Triangle inequality for `shiftDist` when `0 < α < 1`. -/
theorem shiftDist_triangle {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x y z : ℕ → A) :
    shiftDist α x z ≤ shiftDist α x y + shiftDist α y z :=
  (shiftDist_triangle_le_max hα0 hα1 x y z).trans
    (max_le_add_of_nonneg (shiftDist_nonneg hα0.le x y) (shiftDist_nonneg hα0.le y z))

/-- For `0 < α < 1`, `shiftDist α x y ≤ α ^ n` iff `x` and `y` agree on all indices `< n`. -/
theorem shiftDist_le_pow_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {x y : ℕ → A} {n : ℕ} :
    shiftDist α x y ≤ α ^ n ↔ ∀ i < n, x i = y i := by
  rcases eq_or_ne x y with rfl | hne; · simp [pow_nonneg hα0.le]
  rw [shiftDist_of_ne α hne, pow_le_pow_iff_right_of_lt_one₀ hα0 hα1]
  exact ⟨fun h i hi ↦ PiNat.apply_eq_of_lt_firstDiff (hi.trans_le h),
    fun h ↦ by_contra fun hlt ↦ PiNat.apply_firstDiff_ne hne (h _ (not_le.mp hlt))⟩

/-- If `prefixWord x n = prefixWord y n`, then `shiftDist α x y ≤ α ^ n`. -/
theorem shiftDist_le_pow_of_prefixWord_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x y : ℕ → A} {n : ℕ} (h : prefixWord x n = prefixWord y n) : shiftDist α x y ≤ α ^ n :=
  (shiftDist_le_pow_iff hα0 hα1).mpr fun i hi ↦ by
    rw [← getElem_prefixWord x n i (by simpa using hi),
      ← getElem_prefixWord y n i (by simpa using hi)]; congr 1

/-- Strict inequality `shiftDist α x y < α ^ n` implies agreement on all `i ≤ n`. -/
theorem apply_eq_of_shiftDist_lt_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x y : ℕ → A} {n : ℕ} (h : shiftDist α x y < α ^ n) {i : ℕ} (hi : i ≤ n) : x i = y i := by
  rcases eq_or_ne x y with rfl | hne; · rfl
  rw [shiftDist_of_ne α hne, pow_lt_pow_iff_right_of_lt_one₀ hα0 hα1] at h
  exact PiNat.apply_eq_of_lt_firstDiff (hi.trans_lt h)

/-- One-step shift expansion: `shiftDist α (shift 1 x) (shift 1 y) ≤ α⁻¹ * shiftDist α x y`. -/
theorem shiftDist_shift_one_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x y : ℕ → A) :
    shiftDist α (shift (1 : ℕ) x) (shift (1 : ℕ) y) ≤ α⁻¹ * shiftDist α x y := by
  rcases eq_or_ne x y with rfl | hne; · simp
  rcases eq_or_ne (shift (1 : ℕ) x) (shift (1 : ℕ) y) with hs | hsne
  · rw [hs, shiftDist_self]; exact mul_nonneg (inv_nonneg.mpr hα0.le) (shiftDist_nonneg hα0.le _ _)
  · rw [shiftDist_of_ne α hsne, shiftDist_of_ne α hne]
    have hfd : PiNat.firstDiff x y ≤ PiNat.firstDiff (shift (1 : ℕ) x) (shift (1 : ℕ) y) + 1 := by
      by_contra! hgt; have h := PiNat.apply_eq_of_lt_firstDiff (x := x) (y := y) hgt
      exact PiNat.apply_firstDiff_ne hsne (by simpa [shift_apply, add_comm] using h)
    calc α ^ PiNat.firstDiff (shift (1 : ℕ) x) (shift (1 : ℕ) y)
        = α⁻¹ * α ^ (PiNat.firstDiff (shift (1 : ℕ) x) (shift (1 : ℕ) y) + 1) := by
          rw [pow_succ']; field_simp [hα0.ne']
      _ ≤ α⁻¹ * α ^ PiNat.firstDiff x y := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hα0.le hα1.le hfd) (inv_nonneg.mpr hα0.le)

/-- Exact scaling of `shiftDist` when two sequences agree on the first `k` coordinates. -/
theorem shiftDist_prepend_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x y : ℕ → A} {k : ℕ} (hpre : ∀ i < k, x i = y i) :
    shiftDist α x y = α ^ k * shiftDist α (shift k x) (shift k y) := by
  rcases eq_or_ne x y with rfl | hne; · simp
  have hsne : shift k x ≠ shift k y := fun heq ↦ hne <| funext fun n ↦ by
    by_cases hn : n < k; · exact hpre n hn
    simpa [shift_apply, Nat.add_sub_cancel' (not_lt.mp hn)] using congrFun heq (n - k)
  rw [shiftDist_of_ne α hne, shiftDist_of_ne α hsne, ← pow_add]; congr 1
  have hge : k ≤ PiNat.firstDiff x y := (pow_le_pow_iff_right_of_lt_one₀ hα0 hα1).mp <| by
    rw [← shiftDist_of_ne α hne]; exact (shiftDist_le_pow_iff hα0 hα1).mpr hpre
  refine le_antisymm (by_contra fun hlt ↦ PiNat.apply_firstDiff_ne hsne ?_)
    (by_contra fun hlt ↦ PiNat.apply_firstDiff_ne hne ?_)
  · simpa [shift_apply] using PiNat.apply_eq_of_lt_firstDiff (x := x) (y := y) (not_le.mp hlt)
  · simpa [shift_apply, Nat.add_sub_cancel' hge] using
      PiNat.apply_eq_of_lt_firstDiff (x := shift k x) (y := shift k y)
        (n := PiNat.firstDiff x y - k) (by omega)

/-- `shiftDist α` metrizes `Pi.topologicalSpace` on `ℕ → A` when `A` is discrete (`0 < α < 1`). -/
theorem isOpen_iff_shiftDist [TopologicalSpace A] [DiscreteTopology A]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s : Set (ℕ → A)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, shiftDist α x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨v, ⟨y, n, rfl⟩, h'x, h's⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ A)).exists_subset_of_mem_open hx hs
    rw [← PiNat.mem_cylinder_iff_eq.mp h'x] at h's
    exact ⟨α ^ n, pow_pos hα0 n, fun y hy ↦
      h's fun i hi ↦ (apply_eq_of_shiftDist_lt_pow hα0 hα1 hy hi.le).symm⟩
  · intro h
    refine (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ A)).isOpen_iff.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := h x hx; obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hα1
    refine ⟨PiNat.cylinder x n, ⟨x, n, rfl⟩, PiNat.self_mem_cylinder x n, fun y hy ↦ hball y ?_⟩
    rw [shiftDist_comm]; exact ((shiftDist_le_pow_iff hα0 hα1).mpr fun i hi ↦ hy i hi).trans_lt hn

/-- The shift metric space `(ℕ → A, d_α)` (`0 < α < 1`) on discrete `A`, with topology
definitionally `Pi.topologicalSpace` via `MetricSpace.replaceTopology`. -/
@[instance_reducible]
noncomputable def shiftMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : MetricSpace (ℕ → A) :=
  let m : MetricSpace (ℕ → A) :=
    { dist := shiftDist α, dist_self := shiftDist_self α, dist_comm := shiftDist_comm α
      dist_triangle := shiftDist_triangle hα0 hα1
      eq_of_dist_eq_zero := (shiftDist_eq_zero hα0).mp }
  m.replaceTopology <| by
    ext s; rw [isOpen_iff_shiftDist hα0 hα1 s]
    refine Iff.trans ?_ (@Metric.isOpen_iff (ℕ → A) m.toPseudoMetricSpace s).symm
    refine forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
    change (∀ y, shiftDist α x y < ε → y ∈ s) ↔ ∀ y, shiftDist α y x < ε → y ∈ s
    exact forall_congr' fun y ↦ by rw [shiftDist_comm]

/-- Distance in `shiftMetricSpace A hα0 hα1` is definitionally `shiftDist α`. -/
theorem dist_shiftMetricSpace [TopologicalSpace A] [DiscreteTopology A]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x y : ℕ → A) :
    @dist (ℕ → A) (shiftMetricSpace A hα0 hα1).toDist x y = shiftDist α x y := rfl

/-- The unit left shift `shift 1` is `α⁻¹`-Lipschitz in `shiftMetricSpace A hα0 hα1`. -/
theorem lipschitzWith_shift_one [TopologicalSpace A] [DiscreteTopology A]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    LipschitzWith ⟨α⁻¹, inv_nonneg.mpr hα0.le⟩ (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) := by
  intro _; exact LipschitzWith.of_dist_le_mul fun x y ↦ shiftDist_shift_one_le hα0 hα1 x y

end ShiftMetric

section SharedHelpers

private lemma lipschitzWith_finsetSum {X ι : Type*} [PseudoMetricSpace X] (s : Finset ι)
    {K : ι → ℝ≥0} {f : ι → X → ℝ} (hf : ∀ i ∈ s, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x ↦ ∑ i ∈ s, f i x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (∑ i ∈ s, f i x) (∑ i ∈ s, f i y)
        = |∑ i ∈ s, (f i x - f i y)| := by rw [Real.dist_eq, Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ s, |f i x - f i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, (K i : ℝ) * dist x y := Finset.sum_le_sum fun i hi ↦ by
          rw [← Real.dist_eq]; exact (hf i hi).dist_le_mul x y
      _ = ((∑ i ∈ s, K i : ℝ≥0) : ℝ) * dist x y := by push_cast; rw [Finset.sum_mul]

/-- Continuous real-valued functions on a compact Borel space are integrable for any finite
measure. -/
lemma integrable_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : X → ℝ} (hF : Continuous F) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- Precomposition with `T` preserves the integral against any `T`-invariant probability measure. -/
lemma integral_comp_inv {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {μ : ProbabilityMeasure X} (hμ : μ ∈ Dynamics.invariantProbMeasures T)
    {F : X → ℝ} (hF : Continuous F) :
    ∫ x, F (T x) ∂(μ : Measure X) = ∫ x, F x ∂(μ : Measure X) := by
  have := integral_map hμ.measurable.aemeasurable hF.aestronglyMeasurable (μ := (μ : Measure X))
  rw [hμ.map_eq] at this; exact this.symm

/-- Adding a continuous coboundary `W - W ∘ T` and subtracting `c` shifts the integral against
any `T`-invariant probability measure by `-c`. -/
lemma integral_coboundary_sub {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ Dynamics.invariantProbMeasures T) {F W : X → ℝ} (hF : Continuous F)
    (hW : Continuous W) (c : ℝ) :
    ∫ x, (F x - c + W x - W (T x)) ∂(μ : Measure X) = ∫ x, F x ∂(μ : Measure X) - c := by
  have hiF : Integrable F (μ : Measure X) := integrable_of_cont hF _
  have hiFc : Integrable (fun x ↦ F x - c) (μ : Measure X) := hiF.sub (integrable_const c)
  have hiW : Integrable W (μ : Measure X) := integrable_of_cont hW _
  have hiFcW : Integrable (fun x ↦ F x - c + W x) (μ : Measure X) := hiFc.add hiW
  have hiWT : Integrable (fun x ↦ W (T x)) (μ : Measure X) := integrable_of_cont (hW.comp hT) _
  rw [integral_sub hiFcW hiWT, integral_add hiFc hiW, integral_sub hiF (integrable_const c),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_comp_inv hμ hW]; ring

/-- A `p`-periodic point is fixed by every multiple iterate `T^[a * p]`. -/
lemma isPeriodicPt_mul {X : Type*} {T : X → X} {z : X} {p : ℕ}
    (hper : Function.IsPeriodicPt T p z) (a : ℕ) : T^[a * p] z = z := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper.eq, ih]

/-- Basic orbit properties of a periodic point in terms of its `Function.minimalPeriod`. -/
lemma minimalPeriod_orbit_facts {X : Type*} {T : X → X} {z : X} {q : ℕ}
    (hq : 1 ≤ q) (hper : Function.IsPeriodicPt T q z) :
    let p := Function.minimalPeriod T z
    1 ≤ p ∧ Function.IsPeriodicPt T p z ∧ p ∣ q ∧ (∀ n : ℕ, T^[n] z = T^[n % p] z) ∧
      (∀ r₁ r₂ : ℕ, r₁ < p → r₂ < p → T^[r₁] z = T^[r₂] z → r₁ = r₂) := by
  intro p; have hp_pos : 1 ≤ p := Function.minimalPeriod_pos_of_mem_periodicPts ⟨q, hq, hper⟩
  have hp_per : Function.IsPeriodicPt T p z := Function.isPeriodicPt_minimalPeriod T z
  have hmod : ∀ n : ℕ, T^[n] z = T^[n % p] z := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod' n p]
    rw [add_comm, Function.iterate_add_apply, isPeriodicPt_mul hp_per]
  refine ⟨hp_pos, hp_per, hper.minimalPeriod_dvd, hmod, fun r₁ r₂ hr₁ hr₂ heq ↦ ?_⟩
  by_contra hne
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ r₁ hr₂ hr₁ heq.symm (Ne.symm hne) (by omega)
  have hsub : T^[r₂ - r₁] z = z := by
    have h1 := congrArg (T^[p - r₁]) heq.symm
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show p - r₁ + r₁ = p by omega, hp_per.eq, show p - r₁ + r₂ = p + (r₂ - r₁) by omega,
      add_comm p, Function.iterate_add_apply, hp_per.eq] at h1; exact h1
  have := Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd hsub); omega

/-- Integrals of a bounded Lipschitz observable over invariant probability measures are bounded
above by `‖f‖`. -/
lemma bddAbove_holder_integrals {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X) (f : TauCeti.HolderSpace 1 X ℝ) :
    BddAbove ((fun ρ : ProbabilityMeasure X ↦ ∫ x, f x ∂(ρ : Measure X)) ''
      Dynamics.invariantProbMeasures T) := ⟨‖f‖, by
  rintro _ ⟨ρ, -, rfl⟩
  simpa using integral_mono (integrable_of_cont f.continuous (ρ : Measure X)) (integrable_const ‖f‖)
    fun x ↦ (le_abs_self _).trans (by simpa using f.norm_apply_le x)⟩

/-- The `1`-Lipschitz distance-to-set function `x ↦ Metric.infDist x O` as an element of
`TauCeti.HolderSpace 1 X ℝ`. -/
noncomputable def infDistHolder {X : Type*} [MetricSpace X] [CompactSpace X] (O : Set X) :
    TauCeti.HolderSpace 1 X ℝ :=
  let b : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ Metric.infDist x O, Metric.continuous_infDist_pt O⟩
  TauCeti.HolderSpace.ofBoundedContinuousFunction b (by
    have h : (b : X → ℝ) = fun x ↦ Metric.infDist x O := by ext x; simp [b]
    rw [h]; exact (holderWith_one.mpr (Metric.lipschitz_infDist_pt O)).memHolder)

/-- Pointwise evaluation of `infDistHolder`. -/
lemma infDistHolder_apply {X : Type*} [MetricSpace X] [CompactSpace X] (O : Set X) (x : X) :
    infDistHolder O x = Metric.infDist x O := by simp [infDistHolder]

/-- On a space of diameter at most `1`, `infDistHolder O` for nonempty `O` has Lipschitz norm at
most `2`. -/
lemma norm_infDistHolder_le_two {X : Type*} [MetricSpace X] [CompactSpace X]
    {O : Set X} (hOne : O.Nonempty) (hdiam : ∀ x y : X, dist x y ≤ 1) : ‖infDistHolder O‖ ≤ 2 := by
  have hh : HolderWith 1 1 (infDistHolder O : X → ℝ) := by
    convert holderWith_one.mpr (Metric.lipschitz_infDist_pt O) using 1
    ext x; exact infDistHolder_apply O x
  refine (TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (M := 1) (K := 1) zero_le_one
    (fun x ↦ ?_) hh).trans (by norm_num)
  rw [infDistHolder_apply, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
  obtain ⟨u, hu⟩ := hOne; exact (Metric.infDist_le_dist_of_mem hu).trans (hdiam x u)

end SharedHelpers

/-! ### 2. Bousch's Lipschitz Mañé Lemma on One-Sided Topological Markov Shifts -/

section BouschManeMarkov
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- **Iterate rectifiability on one-sided topological Markov shifts**: if `α ^ k ≤ 1 / 2`, then
`(id, (Z.restrictShift 1)^[k])` on `Z = oneSidedMarkovShift M` is `ENNReal.ofReal α`-rectifiable
in the shift metric `d_α`. -/
theorem isRectifiableWith_iterate_markov (M : Matrix A A ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hαk : α ^ k ≤ 1 / 2) :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let Z : Subshift A ℕ := oneSidedMarkovShift M
    Dynamics.IsRectifiableWith (ENNReal.ofReal α) (id : Z → Z) ((Z.restrictShift 1)^[k]) := by
  intro _ Z x y hed
  have hlt : shiftDist α (shift k x.1) y.1 < α := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hα0] at hed
    simpa [Z, Subtype.dist_eq, Subshift.iterate_restrictShift_one, dist_shiftMetricSpace] using hed
  have h0 : x.1 k = y.1 0 := by
    simpa [shift_apply] using apply_eq_of_shiftDist_lt_pow hα0 hα1
      (by simpa using hlt : shiftDist α (shift k x.1) y.1 < α ^ 1) (i := 0) (by omega)
  let x'val : ℕ → A := fun n ↦ if n < k then x.1 n else y.1 (n - k)
  have hx'mem : x'val ∈ Z := fun n ↦ by
    dsimp only [x'val]; by_cases h1 : n + 1 < k
    · have h0' : n < k := by omega
      simp only [h0', h1, ↓reduceIte]; exact x.2 n
    · by_cases h0' : n < k
      · have hnk : n + 1 = k := by omega
        simp only [h0', ↓reduceIte, hnk, Nat.sub_self, ← h0]; simpa [hnk] using x.2 n
      · simp only [h0', h1, ↓reduceIte]; rw [show n + 1 - k = (n - k) + 1 by omega]; exact y.2 _
  let x' : Z := ⟨x'val, hx'mem⟩
  have hshift_x' : (Z.restrictShift 1)^[k] x' = y := Subtype.ext <| by
    rw [Subshift.iterate_restrictShift_one, Subshift.coe_restrictShift]
    ext n; simp [x', x'val, shift_apply]
  have hdx : shiftDist α x.1 x'val = α ^ k * shiftDist α (shift k x.1) y.1 := by
    have hpre : ∀ i < k, x.1 i = x'val i := fun i hi ↦ by simp [x'val, hi]
    have hsx' : shift k x'val = y.1 := by
      simpa [x', Subshift.iterate_restrictShift_one] using congrArg Subtype.val hshift_x'
    rw [shiftDist_prepend_eq hα0 hα1 hpre, hsx']
  refine ⟨x', y, hshift_x', ?_⟩; simp only [id_eq, dist_self, add_zero]
  rw [Subtype.dist_eq, Subtype.dist_eq, Subshift.iterate_restrictShift_one,
    Subshift.coe_restrictShift, dist_shiftMetricSpace, dist_shiftMetricSpace, hdx]
  nlinarith [shiftDist_nonneg hα0.le (shift k x.1) y.1]

/-- **Bousch's Lipschitz Mañé Lemma on one-sided topological Markov shifts**: every Lipschitz
`f : TauCeti.HolderSpace 1 Z ℝ` on nonempty `Z = oneSidedMarkovShift M` admits a Lipschitz
sub-action `w` with `f x - β + w x - w (T x) ≤ 0`, where `β = sup_{μ ∈ I(T)} ∫ f dμ`. -/
theorem exists_coboundary_oneSidedMarkovShift [Finite A] (M : Matrix A A ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [Nonempty (oneSidedMarkovShift M)]
    [MeasurableSpace (oneSidedMarkovShift M)] [BorelSpace (oneSidedMarkovShift M)] :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let Z : Subshift A ℕ := oneSidedMarkovShift M
    let T : Z → Z := Z.restrictShift 1
    ∀ f : TauCeti.HolderSpace 1 Z ℝ,
      let β : ℝ := sSup ((fun μ : ProbabilityMeasure Z ↦ ∫ x, f x ∂(μ : Measure Z)) ''
        Dynamics.invariantProbMeasures T)
      ∃ w : TauCeti.HolderSpace 1 Z ℝ, ∀ x : Z, f x - β + w x - w (T x) ≤ 0 := by
  intro _ Z T f β
  have hT_cont : Continuous T := Z.continuous_restrictShift 1
  let L_T : ℝ≥0 := ⟨α⁻¹, inv_nonneg.mpr hα0.le⟩
  have hT_lip : LipschitzWith L_T T :=
    LipschitzWith.of_dist_le_mul fun x y ↦ shiftDist_shift_one_le hα0 hα1 x.1 y.1
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hα1
  let k : ℕ := k₀ + 1
  have hαk : α ^ k ≤ 1 / 2 := (pow_le_pow_of_le_one hα0.le hα1.le (Nat.le_succ k₀)).trans hk₀.le
  obtain ⟨K_b, -, hBousch⟩ := Dynamics.exists_coboundary_lipschitz_sub_minErgodicAvg
    (ENNReal.ofReal_pos.mpr hα0) (hT_cont.iterate k)
    (isRectifiableWith_iterate_markov M hα0 hα1 hαk)
  let u : Z → ℝ := fun x ↦ β - f x
  have hu_lip : LipschitzWith (nnHolderNorm 1 (f : Z → ℝ)) u :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have : dist (u x) (u y) = dist (f x) (f y) := by
        simp only [u, Real.dist_eq]; rw [show β - f x - (β - f y) = -(f x - f y) by ring, abs_neg]
      rw [this]; exact (holderWith_one.mp f.holderWith).dist_le_mul x y
  let uk : Z → ℝ := fun x ↦ ∑ j ∈ Finset.range k, u (T^[j] x)
  have huk := lipschitzWith_finsetSum (Finset.range k) fun j _ ↦ hu_lip.comp (hT_lip.iterate j)
  have hmin_ge : 0 ≤ Dynamics.minErgodicAvg (T^[k]) uk := by
    rw [Dynamics.minErgodicAvg_def]
    refine le_csInf ((Dynamics.nonempty_invariantProbMeasures (hT_cont.iterate k)).image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    let ν_meas : Measure Z := ((k : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range k, (μ : Measure Z).map (T^[j])
    have hν_prob : IsProbabilityMeasure ν_meas := ⟨by
      simp only [ν_meas, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
      rw [Finset.sum_congr rfl fun j _ ↦ by
          rw [Measure.map_apply (hT_cont.iterate j).measurable MeasurableSet.univ, preimage_univ,
            measure_univ], Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top k)⟩
    let ν : ProbabilityMeasure Z := ⟨ν_meas, hν_prob⟩
    have hν_inv : ν ∈ Dynamics.invariantProbMeasures T := ⟨hT_cont.measurable, by
      ext s hs; rw [Measure.map_apply hT_cont.measurable hs]
      change (((k : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range k, (μ : Measure Z).map (T^[j])) (T ⁻¹' s) =
        (((k : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range k, (μ : Measure Z).map (T^[j])) s
      simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]; congr 1
      simp_rw [show ∀ j : ℕ, (μ : Measure Z).map (T^[j]) (T ⁻¹' s) =
          (μ : Measure Z).map (T^[j + 1]) s from fun j ↦ by
        rw [Measure.map_apply (hT_cont.iterate j).measurable (hT_cont.measurable hs),
          Measure.map_apply (hT_cont.iterate (j + 1)).measurable hs]
        congr 1; ext z; change T (T^[j] z) ∈ s ↔ T^[j + 1] z ∈ s; rw [Function.iterate_succ_apply']]
      have h1 := Finset.sum_range_succ (fun j ↦ (μ : Measure Z).map (T^[j]) s) k
      have h2 := Finset.sum_range_succ' (fun j ↦ (μ : Measure Z).map (T^[j]) s) k
      rw [show (μ : Measure Z).map (T^[k]) s = (μ : Measure Z).map (T^[0]) s by
        rw [hμ.map_eq, Function.iterate_zero, Measure.map_id]] at h1
      exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp (h1.symm.trans h2).symm⟩
    have hf_int_ν : ∫ x, f x ∂(ν : Measure Z) =
        ((k : ℝ)⁻¹) * ∑ j ∈ Finset.range k, ∫ x, f (T^[j] x) ∂(μ : Measure Z) := by
      have hint_j : ∀ j ∈ Finset.range k,
          Integrable (f : Z → ℝ) ((μ : Measure Z).map (T^[j])) := fun j _ ↦ by
        have : IsFiniteMeasure ((μ : Measure Z).map (T^[j])) :=
          Measure.isFiniteMeasure_map (μ : Measure Z) (T^[j])
        exact integrable_of_cont f.continuous _
      change ∫ x, f x ∂(((k : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range k, (μ : Measure Z).map (T^[j])) = _
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
        integral_finsetSum_measure hint_j]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦
        integral_map (hT_cont.iterate j).measurable.aemeasurable f.continuous.aestronglyMeasurable
    have huk_int : ∫ x, uk x ∂(μ : Measure Z) = (k : ℝ) * (β - ∫ x, f x ∂(ν : Measure Z)) := by
      have hsum := integral_finsetSum (Finset.range k) fun j _ ↦
        integrable_of_cont (hu_lip.continuous.comp (hT_cont.iterate j)) (μ : Measure Z)
      have h2 : ∀ j ∈ Finset.range k,
          ∫ x, u (T^[j] x) ∂(μ : Measure Z) = β - ∫ x, f (T^[j] x) ∂(μ : Measure Z) := fun j _ ↦ by
        have hfj : Integrable (fun x ↦ f (T^[j] x)) (μ : Measure Z) :=
          integrable_of_cont (f.continuous.comp (hT_cont.iterate j)) _
        rw [show (fun x ↦ u (T^[j] x)) = fun x ↦ β - f (T^[j] x) from rfl,
          integral_sub (integrable_const β) hfj, integral_const, probReal_univ, smul_eq_mul,
          one_mul]
      rw [show ∫ x, uk x ∂(μ : Measure Z) = ∑ j ∈ Finset.range k, ∫ x, u (T^[j] x) ∂(μ : Measure Z)
        from hsum, Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, hf_int_ν]
      have hk_r : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hk_r]
    dsimp only; rw [huk_int]
    exact mul_nonneg (Nat.cast_nonneg k)
      (sub_nonneg.mpr (le_csSup (bddAbove_holder_integrals T f) ⟨ν, hν_inv, rfl⟩))
  obtain ⟨v₀, hv₀_lip, -, hv₀_cob⟩ := hBousch uk huk (Classical.arbitrary Z)
  let w_fun : Z → ℝ := fun y ↦
    ((k : ℝ)⁻¹) * ∑ r ∈ Finset.range k, (v₀ (T^[r] y) + ∑ j ∈ Finset.range r, u (T^[j] y))
  have hCw_sum := lipschitzWith_finsetSum (Finset.range k) fun r _ ↦
    (hv₀_lip.comp (hT_lip.iterate r)).add
      (lipschitzWith_finsetSum (Finset.range r) fun j _ ↦ hu_lip.comp (hT_lip.iterate j))
  let C_sum : ℝ≥0 := ∑ r ∈ Finset.range k,
    ((K_b * ∑ j ∈ Finset.range k, nnHolderNorm 1 (f : Z → ℝ) * L_T ^ j) * L_T ^ r +
      ∑ j ∈ Finset.range r, nnHolderNorm 1 (f : Z → ℝ) * L_T ^ j)
  have hCw : LipschitzWith ((k : ℝ≥0)⁻¹ * C_sum) w_fun :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
      have h1 : |∑ r ∈ Finset.range k, (v₀ (T^[r] a) + ∑ j ∈ Finset.range r, u (T^[j] a)) -
            ∑ r ∈ Finset.range k, (v₀ (T^[r] b) + ∑ j ∈ Finset.range r, u (T^[j] b))| ≤
          (C_sum : ℝ) * dist a b := by
        simpa only [Real.dist_eq, Function.comp_apply, C_sum] using hCw_sum.dist_le_mul a b
      calc dist (w_fun a) (w_fun b)
          = (k : ℝ)⁻¹ * |∑ r ∈ Finset.range k, (v₀ (T^[r] a) + ∑ j ∈ Finset.range r, u (T^[j] a)) -
              ∑ r ∈ Finset.range k, (v₀ (T^[r] b) + ∑ j ∈ Finset.range r, u (T^[j] b))| := by
            simp only [w_fun, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hk_nn]
        _ ≤ (k : ℝ)⁻¹ * ((C_sum : ℝ) * dist a b) := mul_le_mul_of_nonneg_left h1 hk_nn
        _ = (((k : ℝ≥0)⁻¹ * C_sum : ℝ≥0) : ℝ) * dist a b := by
            simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, mul_assoc]
  let w : TauCeti.HolderSpace 1 Z ℝ := TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨w_fun, hCw.continuous⟩)
    (holderWith_one.mpr hCw).memHolder
  refine ⟨w, fun y ↦ ?_⟩
  have hv_tel : ∑ r ∈ Finset.range k, v₀ (T^[r] (T y)) - ∑ r ∈ Finset.range k, v₀ (T^[r] y) =
      v₀ (T^[k] y) - v₀ y := by
    have h1 : ∑ r ∈ Finset.range k, v₀ (T^[r] (T y)) = ∑ r ∈ Finset.range k, v₀ (T^[r + 1] y) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [← Function.iterate_succ_apply T r y]
    rw [h1]; simpa [Function.iterate_zero_apply] using Finset.sum_range_sub (fun r ↦ v₀ (T^[r] y)) k
  have hu_tel : ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range r, u (T^[j] (T y)) -
      ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range r, u (T^[j] y) = uk y - (k : ℝ) * u y := by
    have h1 : ∀ r : ℕ, ∑ j ∈ Finset.range r, u (T^[j] (T y)) =
        (∑ j ∈ Finset.range (r + 1), u (T^[j] y)) - u y := fun r ↦ by
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_zero_apply, ← Function.iterate_succ_apply T _ y,
        add_sub_cancel_right]
    have h2 := Finset.sum_range_sub (fun r ↦ ∑ j ∈ Finset.range r, u (T^[j] y)) k
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Finset.sum_sub_distrib] at h2
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [uk]; linarith
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : w (T y) - w y = ((k : ℝ)⁻¹) * (uk y - (k : ℝ) * u y + (v₀ (T^[k] y) - v₀ y)) := by
    simp only [w, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
      BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, w_fun,
      Finset.sum_add_distrib]
    calc _ = ((k : ℝ)⁻¹) * ((∑ r ∈ Finset.range k, v₀ (T^[r] (T y)) -
            ∑ r ∈ Finset.range k, v₀ (T^[r] y)) +
          (∑ r ∈ Finset.range k, ∑ j ∈ Finset.range r, u (T^[j] (T y)) -
            ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range r, u (T^[j] y))) := by ring
      _ = _ := by rw [hv_tel, hu_tel]; ring
  have hge0 : 0 ≤ u y + w (T y) - w y := by
    rw [add_sub_assoc, hdiff]
    calc 0 ≤ ((k : ℝ)⁻¹) * (uk y + v₀ (T^[k] y) - v₀ y) :=
          mul_nonneg (by positivity) (hmin_ge.trans (hv₀_cob y))
      _ = u y + ((k : ℝ)⁻¹) * (uk y - (k : ℝ) * u y + (v₀ (T^[k] y) - v₀ y)) := by
          field_simp [hk_ne]; ring
  dsimp only [u] at hge0; linarith

end BouschManeMarkov

/-! ### 3. Bressaud--Quas Super-Exponential Periodic Orbit Approximation -/

section BressaudQuasApprox
variable {A : Type*} [TopologicalSpace A]

/-- The `k`-block transition matrix on length-`k` prefix blocks of `K ⊆ Z`: entry `(u, v)` is `1`
iff the concatenation `u ++ v` occurs as a length-`(2 * k)` prefix in `K`. -/
noncomputable def kBlockMatrix {Z : Subshift A ℕ} (K : Set Z) (k : ℕ) :
    Matrix (prefixBlocks (Subtype.val '' K) k) (prefixBlocks (Subtype.val '' K) k) ℕ := by
  classical
  exact Matrix.of fun u v ↦
    if ∃ x ∈ K, (∀ i : Fin k, x.1 i.1 = u.1 i) ∧ (∀ i : Fin k, x.1 (k + i.1) = v.1 i)
    then 1 else 0

/-- Definitional expansion of `kBlockMatrix`. -/
theorem kBlockMatrix_def {Z : Subshift A ℕ} (K : Set Z) (k : ℕ) :
    kBlockMatrix K k = Matrix.of fun u v ↦ by
      classical
      exact if ∃ x ∈ K, (∀ i : Fin k, x.1 i.1 = u.1 i) ∧ (∀ i : Fin k, x.1 (k + i.1) = v.1 i)
        then 1 else 0 := rfl

/-- Characterization of `kBlockMatrix K k u v = 1`. -/
@[simp, grind =]
theorem kBlockMatrix_apply_eq_one_iff {Z : Subshift A ℕ} {K : Set Z} {k : ℕ}
    {u v : prefixBlocks (Subtype.val '' K) k} :
    kBlockMatrix K k u v = 1 ↔
      ∃ x ∈ K, (∀ i : Fin k, x.1 i.1 = u.1 i) ∧ (∀ i : Fin k, x.1 (k + i.1) = v.1 i) := by
  classical change (if _ then (1 : ℕ) else 0) = 1 ↔ _
  split_ifs with h; exacts [iff_of_true rfl h, iff_of_false (by decide) h]

/-- **Bressaud--Quas super-exponential periodic orbit approximation**: for any nonempty closed
forward-invariant subset `K` of `Z = oneSidedMarkovShift M`, any `D : ℕ`, `η > 0`, `L ≥ 0`, and
`L`-Lipschitz `g : Z → ℝ` with `g ≤ 0` on `Z` and `g = 0` on `K`, there exists a periodic point
`z : Z` of period `q ≥ 1` with `q ^ D * ∑ i < q, (-g (T^[i] z)) ≤ η`. -/
theorem exists_periodicPt_superexp_approx [Finite A] [DiscreteTopology A]
    (M : Matrix A A ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : MetricSpace (ℕ → A) := shiftMetricSpace A hα0 hα1
    let Z : Subshift A ℕ := oneSidedMarkovShift M
    let T : Z → Z := Z.restrictShift 1
    ∀ {K : Set Z}, K.Nonempty → IsClosed K → MapsTo T K K →
      ∀ (D : ℕ) {η : ℝ}, 0 < η → ∀ {L : ℝ}, 0 ≤ L →
        ∀ {g : Z → ℝ}, LipschitzWith L.toNNReal g → (∀ x : Z, g x ≤ 0) → (∀ x ∈ K, g x = 0) →
          ∃ z : Z, ∃ q : ℕ, 1 ≤ q ∧ Function.IsPeriodicPt T q z ∧
            (q : ℝ) ^ D * (∑ i ∈ Finset.range q, (-g (T^[i] z))) ≤ η := by
  intro _ Z T K hKne _hKclosed hKinv D η hη L hL g hg_lip hg_le hg_K
  cases nonempty_fintype A
  let K_amb : Set (ℕ → A) := Subtype.val '' K
  have hK_amb_ne : K_amb.Nonempty := hKne.image _
  have hK_amb_inv : MapsTo (shift (1 : ℕ)) K_amb K_amb := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, hKinv hx, rfl⟩
  let h : ℝ := sInf ((fun n : ℕ ↦ Real.log (wordComplexity K_amb n) / n) '' Ici 1)
  have hlog_ge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * h ≤ Real.log (wordComplexity K_amb n) := fun n hn ↦ by
    have hbdd : BddBelow ((fun m : ℕ ↦ Real.log (wordComplexity K_amb m) / m) '' Ici 1) := by
      refine ⟨0, ?_⟩; rintro _ ⟨m, _, rfl⟩
      exact div_nonneg (log_wordComplexity_nonneg hK_amb_ne m) (Nat.cast_nonneg m)
    rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (csInf_le hbdd ⟨n, mem_Ici.mpr hn, rfl⟩)
  let ε : ℝ := (-Real.log α) / (2 * ((D + 1 : ℕ) : ℝ))
  have hlogα_neg : Real.log α < 0 := Real.log_neg hα0 hα1
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hlogα_neg) (by positivity)
  let r : ℝ := Real.exp (((D + 1 : ℕ) : ℝ) * ε) * α
  have hr_eq : r = Real.exp (Real.log α / 2) := by
    have hD1 : (((D + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
    have hexp : ((D + 1 : ℕ) : ℝ) * ε = -Real.log α / 2 := by dsimp only [ε]; field_simp [hD1]
    calc r = Real.exp (-Real.log α / 2) * Real.exp (Real.log α) := by
          dsimp only [r]; rw [hexp, Real.exp_log hα0]
      _ = Real.exp (Real.log α / 2) := by rw [← Real.exp_add]; congr 1; ring
  let C₀ : ℝ := L * (2 * Real.exp 1) ^ (D + 1)
  have hev1 := (tendsto_log_wordComplexity_div hK_amb_ne hK_amb_inv).eventually
    (gt_mem_nhds (lt_add_of_pos_right h hε_pos))
  have hev2 : ∀ᶠ k : ℕ in atTop, C₀ * ((k : ℝ) ^ (D + 1) * r ^ k) < η := by
    have ht0 : Tendsto (fun k : ℕ ↦ C₀ * ((k : ℝ) ^ (D + 1) * r ^ k)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (D + 1)
        (by rw [hr_eq]; exact (Real.exp_pos _).le)
        (by rw [hr_eq, Real.exp_lt_one_iff]; linarith)).const_mul C₀
    exact ht0.eventually (gt_mem_nhds hη)
  obtain ⟨k, hk1, hk_log, hk_small⟩ := ((eventually_ge_atTop 1).and (hev1.and hev2)).exists
  have hpk_le : (wordComplexity K_amb k : ℝ) ≤ Real.exp ((k : ℝ) * (h + ε)) := by
    have hpos : (0 : ℝ) < wordComplexity K_amb k := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_wordComplexity hK_amb_ne k)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hk1)).mp hk_log])
  let W := prefixBlocks K_amb k; cases nonempty_fintype W; let _ : UniformSpace W := ⊥
  let Mk := kBlockMatrix K k; let S : Set (ℕ → W) := (oneSidedMarkovShift Mk : Set (ℕ → W))
  have hblock : ∀ x ∈ K, ∀ j : ℕ, (fun i : Fin k ↦ x.1 (j * k + i.1)) ∈ W := fun x hx j ↦
    ⟨(T^[j * k] x).1, ⟨T^[j * k] x, hKinv.iterate (j * k) hx, rfl⟩, by
      ext i; simp [T, Subshift.iterate_restrictShift_one, shift_apply]⟩
  have hmemS : ∀ (x : Z) (hx : x ∈ K),
      (fun j ↦ (⟨fun i ↦ x.1 (j * k + i.1), hblock x hx j⟩ : W)) ∈ S :=
    fun x hx j ↦ kBlockMatrix_apply_eq_one_iff.mpr
      ⟨T^[j * k] x, hKinv.iterate (j * k) hx,
        fun i ↦ by simp [T, Subshift.iterate_restrictShift_one, shift_apply], fun i ↦ by
          simp only [T, Subshift.iterate_restrictShift_one, Subshift.coe_restrictShift, shift_apply]
          exact congrArg x.1 (by ring)⟩
  have hS_ne : S.Nonempty := let ⟨x₀, hx₀⟩ := hKne; ⟨_, hmemS x₀ hx₀⟩
  have hcomp_ge : ∀ m : ℕ, 1 ≤ m → wordComplexity K_amb (m * k) ≤ wordComplexity S m := fun m _ ↦ by
    have hlt_mk : ∀ (j : Fin m) (i : Fin k), j.1 * k + i.1 < m * k := fun j i ↦ by
      have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.isLt); rw [Nat.succ_mul] at this; omega
    let φ : prefixBlocks K_amb (m * k) → prefixBlocks S m := fun u ↦
      ⟨fun j : Fin m ↦ ⟨fun i : Fin k ↦ u.1 ⟨j.1 * k + i.1, hlt_mk j i⟩, by
          obtain ⟨_, ⟨x, hxK, rfl⟩, hxu⟩ := u.2
          have heq : (fun i : Fin k ↦ u.1 ⟨j.1 * k + i.1, hlt_mk j i⟩) =
              fun i : Fin k ↦ x.1 (j.1 * k + i.1) := by ext i; rw [← hxu]
          rw [heq]; exact hblock x hxK j.1⟩, by
        obtain ⟨_, ⟨x, hxK, rfl⟩, hxu⟩ := u.2; refine ⟨_, hmemS x hxK, ?_⟩
        ext j i; exact congrFun hxu ⟨j.1 * k + i.1, hlt_mk j i⟩⟩
    exact Nat.card_le_card_of_injective φ fun u₁ u₂ h12 ↦ Subtype.ext <| funext fun ⟨t, ht⟩ ↦ by
      have hj : t / k < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hval := congrArg
        (fun p : prefixBlocks S m ↦ (p.1 ⟨t / k, hj⟩).1 ⟨t % k, Nat.mod_lt t hk1⟩) h12
      dsimp only [φ] at hval
      have hidx : (⟨(t / k) * k + t % k, hlt_mk ⟨t / k, hj⟩ ⟨t % k, Nat.mod_lt t hk1⟩⟩ :
          Fin (m * k)) = ⟨t, ht⟩ := Fin.ext (by dsimp only; linarith [Nat.div_add_mod' t k])
      rwa [hidx] at hval
  have hent_ge : (k : ℝ) * h ≤ (Dynamics.coverEntropy (shift (1 : ℕ)) S).toReal := by
    rw [coverEntropy_shift_eq_sInf_log_wordComplexity hS_ne ((oneSidedMarkovShift Mk).mapsTo 1),
      EReal.toReal_coe]
    refine le_csInf (nonempty_Ici.image _) ?_; rintro _ ⟨m, hm, rfl⟩
    have hm1 : 1 ≤ m := mem_Ici.mp hm
    have hmk_pos : (0 : ℝ) < wordComplexity K_amb (m * k) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_wordComplexity hK_amb_ne (m * k))
    have hle1 := hlog_ge (m * k) (Nat.mul_pos hm1 hk1)
    have hle2 := Real.log_le_log hmk_pos (Nat.cast_le.mpr (hcomp_ge m hm1))
    rw [le_div_iff₀ (Nat.cast_pos.mpr hm1)]; push_cast at hle1; linarith
  obtain ⟨w, hwS, p, hp_pos, hp_le, hw_per⟩ :=
    exists_periodicPt_oneSidedMarkovShift_le_card_mul_exp hS_ne
  have hp_bound : (p : ℝ) ≤ 2 * Real.exp (1 + (k : ℝ) * ε) := by
    rw [show Fintype.card W = wordComplexity K_amb k by
      rw [wordComplexity_def, Nat.card_eq_fintype_card]] at hp_le
    have h1 : (p : ℝ) ≤ 1 + (wordComplexity K_amb k : ℝ) * Real.exp (1 - (k : ℝ) * h) :=
      hp_le.trans (by gcongr; exact hent_ge)
    have h2 : (wordComplexity K_amb k : ℝ) * Real.exp (1 - (k : ℝ) * h) ≤
        Real.exp (1 + (k : ℝ) * ε) :=
      (mul_le_mul_of_nonneg_right hpk_le (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ) * ε)]
  let z_val : ℕ → A := fun n ↦ (w (n / k)).1 ⟨n % k, Nat.mod_lt n hk1⟩
  have hseg : ∀ j : ℕ, ∃ x ∈ K, ∀ t < 2 * k, z_val (j * k + t) = x.1 t := fun j ↦ by
    obtain ⟨x, hxK, hx1, hx2⟩ := kBlockMatrix_apply_eq_one_iff.mp (hwS j)
    refine ⟨x, hxK, fun t ht ↦ ?_⟩; dsimp only [z_val]
    by_cases htk : t < k
    · have hdiv : (j * k + t) / k = j := by
        rw [mul_comm j k, Nat.mul_add_div hk1, Nat.div_eq_of_lt htk, add_zero]
      have hmod : (j * k + t) % k = t := by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt htk]
      simp only [hdiv, hmod]; exact (hx1 ⟨t, htk⟩).symm
    · have htk' : t - k < k := by omega
      have hdiv : (j * k + t) / k = j + 1 := by
        rw [show j * k + t = k * (j + 1) + (t - k) by rw [Nat.mul_succ, mul_comm k j]; omega,
          Nat.mul_add_div hk1, Nat.div_eq_of_lt htk', add_zero]
      have hmod : (j * k + t) % k = t - k := by
        rw [show j * k + t = (j + 1) * k + (t - k) by rw [Nat.succ_mul]; omega,
          Nat.mul_add_mod', Nat.mod_eq_of_lt htk']
      simp only [hdiv, hmod]; simpa [show k + (t - k) = t by omega] using (hx2 ⟨t - k, htk'⟩).symm
  have hz_mem : z_val ∈ Z := fun n ↦ by
    obtain ⟨x, -, hx⟩ := hseg (n / k); have hs := Nat.mod_lt n hk1
    have h0 := hx (n % k) (by omega); have h1 := hx (n % k + 1) (by omega)
    rw [show (n / k) * k + n % k = n by linarith [Nat.div_add_mod' n k]] at h0
    rw [show (n / k) * k + (n % k + 1) = n + 1 by linarith [Nat.div_add_mod' n k]] at h1
    rw [h0, h1]; exact x.2 (n % k)
  let z : Z := ⟨z_val, hz_mem⟩; let q : ℕ := p * k; have hq1 : 1 ≤ q := Nat.mul_pos hp_pos hk1
  have hz_per : Function.IsPeriodicPt T q z := Subtype.ext <| by
    rw [Subshift.iterate_restrictShift_one, Subshift.coe_restrictShift]; ext n
    have hw_eq : ∀ m : ℕ, w (p + m) = w m := fun m ↦ by
      have h1 : (shift (1 : ℕ))^[p] w = w := hw_per
      rw [iterate_shift_one] at h1; exact congrFun h1 m
    change z_val (p * k + n) = z_val n; dsimp only [z_val]
    have hw' : w ((p * k + n) / k) = w (n / k) := by
      rw [show (p * k + n) / k = p + n / k by rw [mul_comm p k, Nat.mul_add_div hk1], hw_eq]
    have hf' : (⟨(p * k + n) % k, Nat.mod_lt _ hk1⟩ : Fin k) = ⟨n % k, Nat.mod_lt _ hk1⟩ :=
      Fin.ext (Nat.mul_add_mod' p k n)
    rw [hw', hf']
  have hterm_le : ∀ i : ℕ, -g (T^[i] z) ≤ L * α ^ k := fun i ↦ by
    obtain ⟨x, hxK, hx⟩ := hseg (i / k); let s := i % k; have hs := Nat.mod_lt i hk1
    have hdist : dist (T^[i] z) (T^[s] x) ≤ α ^ k := by
      rw [Subtype.dist_eq, Subshift.iterate_restrictShift_one, Subshift.iterate_restrictShift_one,
        Subshift.coe_restrictShift, Subshift.coe_restrictShift, dist_shiftMetricSpace,
        shiftDist_le_pow_iff hα0 hα1]
      intro t ht; simp only [shift_apply, show i + t = (i / k) * k + (s + t) by
        dsimp only [s]; linarith [Nat.div_add_mod' i k]]; exact hx (s + t) (by omega)
    have hlip := hg_lip.dist_le_mul (T^[i] z) (T^[s] x)
    rw [Real.coe_toNNReal L hL, Real.dist_eq, hg_K (T^[s] x) (hKinv.iterate s hxK), sub_zero,
      abs_of_nonpos (hg_le _)] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hdist hL)
  refine ⟨z, q, hq1, hz_per, ?_⟩
  have hsum_le : ∑ i ∈ Finset.range q, (-g (T^[i] z)) ≤ (q : ℝ) * (L * α ^ k) :=
    (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans (by simp)
  have hq_bound : (q : ℝ) ≤ (2 * Real.exp (1 + (k : ℝ) * ε)) * (k : ℝ) := by
    change ((p * k : ℕ) : ℝ) ≤ _; push_cast
    exact mul_le_mul_of_nonneg_right hp_bound (Nat.cast_nonneg k)
  calc (q : ℝ) ^ D * (∑ i ∈ Finset.range q, (-g (T^[i] z)))
      ≤ (q : ℝ) ^ D * ((q : ℝ) * (L * α ^ k)) :=
        mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (Nat.cast_nonneg q) D)
    _ = L * (q : ℝ) ^ (D + 1) * α ^ k := by rw [pow_succ]; ring
    _ ≤ L * ((2 * Real.exp (1 + (k : ℝ) * ε)) * (k : ℝ)) ^ (D + 1) * α ^ k := by gcongr
    _ = C₀ * ((k : ℝ) ^ (D + 1) * r ^ k) := by
        dsimp only [C₀, r]
        have hexp_eq : (Real.exp ((k : ℝ) * ε)) ^ (D + 1) =
            (Real.exp (((D + 1 : ℕ) : ℝ) * ε)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
        rw [Real.exp_add, mul_pow, mul_pow, mul_pow, hexp_eq]; ring
    _ ≤ η := hk_small.le

end BressaudQuasApprox

end SymbolicDynamics.FullShift
