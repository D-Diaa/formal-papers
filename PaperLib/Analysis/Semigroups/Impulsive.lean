module

public import PaperLib.Analysis.Semigroups.Impulsive.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Impulsive Abstract Cauchy Problems and Semigroup Well-Posedness

This module applies the piecewise-continuous regulated framework from
`PaperLib.Analysis.Semigroups.Impulsive.Basic` to the impulsive abstract Cauchy problem on
`[0, T]` with jump instants `τ : Fin n → ℝ` and jump vectors `d : Fin n → X`:

`u'(t) = A u(t)` (`t ∈ (0, T) \ {τ₀, ..., τ_{n-1}}`), `u(0) = x₀`,
`u(τₖ⁻) = u(τₖ)`, `u(τₖ⁺) = u(τₖ) + dₖ`.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.impulsiveOrbit`: impulsive semigroup variation-of-
  constants trajectory `t ↦ S(t) x₀ + ∑ k, 1_{τₖ < t} S(t - τₖ) dₖ`.
* `TauCeti.Semigroups.IsImpulsiveClassicalSolution`: classical solution predicate on `[0, T]`
  with interior domain regularity and prescribed right-hand jump conditions.
* `TauCeti.Semigroups.IsImpulsiveMildSolution`: integrated mild solution predicate across jump-free
  subintervals `(a, b]`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isPiecewiseContinuousOn_impulsiveOrbit`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.tendsto_impulsiveOrbit_nhdsLT`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.tendsto_impulsiveOrbit_nhdsGT`: regularity and
  one-sided jump limits of `impulsiveOrbit`.
* `TauCeti.Semigroups.IsImpulsiveClassicalSolution.isImpulsiveMildSolution`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.isClassicalSolution_impulsiveOrbit`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.isMildSolution_impulsiveOrbit`,
  `TauCeti.Semigroups.IsImpulsiveClassicalSolution.eq_impulsiveOrbit`,
  `TauCeti.Semigroups.IsImpulsiveClassicalSolution.unique`,
  `TauCeti.Semigroups.IsImpulsiveMildSolution.eq_impulsiveOrbit`,
  `TauCeti.Semigroups.IsImpulsiveMildSolution.unique`: well-posedness and exact representation
  theorems for impulsive classical and mild solutions.
* `TauCeti.Semigroups.impulsiveWitness_closedForm_and_not_differentiableAt`,
  `TauCeti.Semigroups.impulsiveWitness_sharpness_without_jump_or_leftContinuity`: positive and
  sharpness witnesses on `ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Semigroups

private lemma eventuallyEq_nhdsGT_of_eqOn {X : Type*} {a b : ℝ} {y₁ y₂ : ℝ → X}
    (heq : Set.EqOn y₁ y₂ (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Ico a b) :
    y₁ =ᶠ[𝓝[>] t] y₂ := by
  have hmem : Set.Ioo t b ∈ 𝓝[>] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))
  filter_upwards [hmem] with s hs
  exact heq ⟨ht.1.trans hs.1.le, hs.2.le⟩

/-! ### Impulsive semigroup orbit and regularity -/

namespace StronglyContinuousSemigroup

section ImpulsiveOrbit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The impulsive variation-of-constants orbit of a strongly continuous semigroup `S` starting at
`x₀ : X` with jump instants `τ : Fin n → ℝ` and jump vectors `d : Fin n → X`:
`S.impulsiveOrbit τ d x₀ t = S(t) x₀ + ∑ k, 1_{τₖ < t} S(t - τₖ) dₖ`. -/
def impulsiveOrbit {n : ℕ} (S : StronglyContinuousSemigroup X) (τ : Fin n → ℝ)
    (d : Fin n → X) (x₀ : X) (t : ℝ) : X :=
  S.realOperator t x₀ + ∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (d k) else 0

/-- Function-level unfolding of `StronglyContinuousSemigroup.impulsiveOrbit`. -/
theorem impulsiveOrbit_def {n : ℕ} (S : StronglyContinuousSemigroup X) (τ : Fin n → ℝ)
    (d : Fin n → X) (x₀ : X) :
    S.impulsiveOrbit τ d x₀ = fun t =>
      S.realOperator t x₀ +
        ∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (d k) else 0 := by
  ext t; rw [impulsiveOrbit]

/-- Pointwise evaluation of `StronglyContinuousSemigroup.impulsiveOrbit`. -/
@[simp, grind =]
theorem impulsiveOrbit_apply {n : ℕ} (S : StronglyContinuousSemigroup X) (τ : Fin n → ℝ)
    (d : Fin n → X) (x₀ : X) (t : ℝ) :
    S.impulsiveOrbit τ d x₀ t =
      S.realOperator t x₀ +
        ∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (d k) else 0 := by
  rw [impulsiveOrbit]

/-- At `t = 0`, the impulsive orbit reduces to `x₀` provided every jump instant is nonnegative. -/
theorem impulsiveOrbit_zero {n : ℕ} (S : StronglyContinuousSemigroup X) {τ : Fin n → ℝ}
    (hτ : ∀ k, 0 ≤ τ k) (d : Fin n → X) (x₀ : X) :
    S.impulsiveOrbit τ d x₀ 0 = x₀ := by
  simp [impulsiveOrbit_apply, not_lt.mpr (hτ _)]

/-- At nonpositive time `t ≤ 0`, the impulsive orbit reduces to `x₀` when all jump instants are
nonnegative. -/
theorem impulsiveOrbit_of_nonpos {n : ℕ} (S : StronglyContinuousSemigroup X) {τ : Fin n → ℝ}
    (hτ : ∀ k, 0 ≤ τ k) (d : Fin n → X) (x₀ : X) {t : ℝ} (ht : t ≤ 0) :
    S.impulsiveOrbit τ d x₀ t = x₀ := by
  have hno : ∀ k : Fin n, ¬ (τ k < t) := fun k => not_lt.mpr (ht.trans (hτ k))
  simp [impulsiveOrbit_apply, S.realOperator_of_nonpos_apply ht, hno]

/-- Specialization of `impulsiveOrbit` to a single impulse (`n = 1`). -/
theorem impulsiveOrbit_single (S : StronglyContinuousSemigroup X) (τ : Fin 1 → ℝ)
    (d : Fin 1 → X) (x₀ : X) (t : ℝ) :
    S.impulsiveOrbit τ d x₀ t =
      S.realOperator t x₀ + if τ 0 < t then S.realOperator (t - τ 0) (d 0) else 0 := by
  simp [impulsiveOrbit_apply]

/-- Specialization of `impulsiveOrbit` to zero impulses (`n = 0`). -/
theorem impulsiveOrbit_zero_pulses (S : StronglyContinuousSemigroup X) (τ : Fin 0 → ℝ)
    (d : Fin 0 → X) (x₀ : X) (t : ℝ) :
    S.impulsiveOrbit τ d x₀ t = S.realOperator t x₀ := by
  simp [impulsiveOrbit_apply]

/-- Additivity of the impulsive orbit jointly in initial state and jump vectors. -/
theorem impulsiveOrbit_add {n : ℕ} (S : StronglyContinuousSemigroup X) (τ : Fin n → ℝ)
    (d₁ d₂ : Fin n → X) (x₁ x₂ : X) (t : ℝ) :
    S.impulsiveOrbit τ (d₁ + d₂) (x₁ + x₂) t =
      S.impulsiveOrbit τ d₁ x₁ t + S.impulsiveOrbit τ d₂ x₂ t := by
  simp only [impulsiveOrbit_apply, Pi.add_apply, _root_.map_add]
  have hsum : (∑ k : Fin n, if τ k < t then
        S.realOperator (t - τ k) (d₁ k) + S.realOperator (t - τ k) (d₂ k) else 0) =
      (∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (d₁ k) else 0) +
        ∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (d₂ k) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hsum]; abel

/-- Real scalar homogeneity of the impulsive orbit jointly in initial state and jump vectors. -/
theorem impulsiveOrbit_smul {n : ℕ} (S : StronglyContinuousSemigroup X) (c : ℝ) (τ : Fin n → ℝ)
    (d : Fin n → X) (x₀ : X) (t : ℝ) :
    S.impulsiveOrbit τ (c • d) (c • x₀) t = c • S.impulsiveOrbit τ d x₀ t := by
  simp only [impulsiveOrbit_apply, map_smul, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

section CompleteSpace

variable [CompleteSpace X]

/-- Every impulsive semigroup orbit is piecewise-continuous on any compact interval `[a, b]` with
jump set `Finset.univ.image τ`. -/
theorem isPiecewiseContinuousOn_impulsiveOrbit {n : ℕ} (S : StronglyContinuousSemigroup X)
    (a b : ℝ) (τ : Fin n → ℝ) (d : Fin n → X) (x₀ : X) :
    IsPiecewiseContinuousOn a b (Finset.univ.image τ) (S.impulsiveOrbit τ d x₀) := by
  have h0 := (S.continuous_realOperator_apply x₀).isPiecewiseContinuousOn a b
    (Finset.univ.image τ)
  have hsum : IsPiecewiseContinuousOn a b (Finset.univ.image τ)
      (∑ k : Fin n, fun t => if τ k < t then S.realOperator (t - τ k) (d k) else 0) :=
    isPiecewiseContinuousOn_sum Finset.univ fun k _ =>
      isPiecewiseContinuousOn_ite_gt (Or.inl (Finset.mem_image_of_mem τ (Finset.mem_univ k)))
        ((S.continuous_realOperator_apply (d k)).comp
          (continuous_id.sub continuous_const)).continuousOn
  exact (h0.add hsum).congr fun t _ => by simp [impulsiveOrbit_apply]

/-- Left-hand limit of `S.impulsiveOrbit τ d x₀` at every jump instant `τ k`. -/
theorem tendsto_impulsiveOrbit_nhdsLT {n : ℕ} (S : StronglyContinuousSemigroup X)
    (τ : Fin n → ℝ) (d : Fin n → X) (x₀ : X) (k : Fin n) :
    Filter.Tendsto (S.impulsiveOrbit τ d x₀) (𝓝[<] (τ k))
      (𝓝 (S.impulsiveOrbit τ d x₀ (τ k))) := by
  have h0 : Filter.Tendsto (fun t => S.realOperator t x₀) (𝓝[<] (τ k))
      (𝓝 (S.realOperator (τ k) x₀)) :=
    (S.continuous_realOperator_apply x₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Filter.Tendsto
      (fun t => ∑ j : Fin n, if τ j < t then S.realOperator (t - τ j) (d j) else 0)
      (𝓝[<] (τ k))
      (𝓝 (∑ j : Fin n, if τ j < τ k then S.realOperator (τ k - τ j) (d j) else 0)) := by
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    rcases lt_or_ge (τ j) (τ k) with hlt | hle
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
      refine ((((S.continuous_realOperator_apply (d j)).comp
          (continuous_id.sub continuous_const)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with t ht
      exact (ite_eq_left_iff.mpr fun h => absurd ht h).symm
    · rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hle)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (ht.le.trans hle))).symm
  convert h0.add hsum using 1 <;> simp [impulsiveOrbit_def]

/-- Right-hand limit of `S.impulsiveOrbit τ d x₀` at every jump instant `τ k` when `τ` is
injective, yielding the jump relation `u(τₖ⁺) = u(τₖ) + dₖ`. -/
theorem tendsto_impulsiveOrbit_nhdsGT {n : ℕ} (S : StronglyContinuousSemigroup X)
    {τ : Fin n → ℝ} (hτ : Function.Injective τ) (d : Fin n → X) (x₀ : X) (k : Fin n) :
    Filter.Tendsto (S.impulsiveOrbit τ d x₀) (𝓝[>] (τ k))
      (𝓝 (S.impulsiveOrbit τ d x₀ (τ k) + d k)) := by
  have h0 : Filter.Tendsto (fun t => S.realOperator t x₀) (𝓝[>] (τ k))
      (𝓝 (S.realOperator (τ k) x₀)) :=
    (S.continuous_realOperator_apply x₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsplit : (∑ j : Fin n, if τ j < τ k then S.realOperator (τ k - τ j) (d j) else 0) + d k =
      ∑ j : Fin n, if j = k then d k else
        if τ j < τ k then S.realOperator (τ k - τ j) (d j) else 0 := by
    conv_rhs =>
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => if τ j < τ k then S.realOperator (τ k - τ j) (d j) else 0) (Finset.mem_univ k)]
    simp only [lt_irrefl, ↓reduceIte, zero_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.mem_erase.mp hj).1]
  have hsum : Filter.Tendsto
      (fun t => ∑ j : Fin n, if τ j < t then S.realOperator (t - τ j) (d j) else 0)
      (𝓝[>] (τ k))
      (𝓝 ((∑ j : Fin n, if τ j < τ k then S.realOperator (τ k - τ j) (d j) else 0) + d k)) := by
    rw [hsplit]
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left_iff.mpr (by tauto)]
      have hcont : Filter.Tendsto (fun t => S.realOperator (t - τ j) (d j)) (𝓝[>] (τ j))
          (𝓝 (S.realOperator (τ j - τ j) (d j))) :=
        (((S.continuous_realOperator_apply (d j)).comp
          (continuous_id.sub continuous_const)).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
      rw [sub_self, S.realOperator_zero_apply] at hcont
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_left_iff.mpr fun h => absurd ht h).symm
    · rw [ite_eq_right_iff.mpr fun h => absurd h hjk]
      rcases lt_or_gt_of_ne (hτ.ne hjk) with hlt | hgt
      · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
        refine ((((S.continuous_realOperator_apply (d j)).comp
          (continuous_id.sub continuous_const)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (ite_eq_left_iff.mpr fun h => absurd (hlt.trans ht) h).symm
      · rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hgt.le)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)] with t ht
        exact (ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (le_of_lt ht))).symm
  convert h0.add hsum using 1 <;> simp [impulsiveOrbit_def, add_assoc]

/-- Semigroup propagation of `impulsiveOrbit` across a jump-free interval `(a, t]`. -/
theorem impulsiveOrbit_eq_realOperator_of_disjoint {n : ℕ} (S : StronglyContinuousSemigroup X)
    {τ : Fin n → ℝ} (hτ_inj : Function.Injective τ) (d : Fin n → X) (x₀ : X) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a < t)
    (hdisj : Disjoint (Set.Ioo a t) (Finset.univ.image τ : Set ℝ))
    {uR : X} (huR : Filter.Tendsto (S.impulsiveOrbit τ d x₀) (𝓝[>] a) (𝓝 uR)) :
    S.impulsiveOrbit τ d x₀ t = S.realOperator (t - a) uR := by
  have huR_eq : uR = S.realOperator a x₀ +
      ∑ k : Fin n, if τ k ≤ a then S.realOperator (a - τ k) (d k) else 0 := by
    by_cases ha_jump : ∃ k : Fin n, τ k = a
    · obtain ⟨k, rfl⟩ := ha_jump
      rw [tendsto_nhds_unique huR (S.tendsto_impulsiveOrbit_nhdsGT hτ_inj d x₀ k),
        impulsiveOrbit_apply, add_assoc]
      congr 1
      conv_rhs =>
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      rw [← Finset.add_sum_erase Finset.univ
        (fun j => if τ j < τ k then S.realOperator (τ k - τ j) (d j) else 0) (Finset.mem_univ k)]
      simp only [lt_irrefl, ↓reduceIte, zero_add, le_refl, sub_self, S.realOperator_zero_apply,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [lt_iff_le_and_ne, hτ_inj.ne (Finset.mem_erase.mp hj).1]
    · push Not at ha_jump
      have hcont := (S.isPiecewiseContinuousOn_impulsiveOrbit a t τ d x₀).tendsto_nhdsGT_of_notMem
        ⟨le_rfl, hat⟩ (by simpa [Finset.mem_image] using ha_jump)
      rw [tendsto_nhds_unique huR hcont, impulsiveOrbit_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [lt_iff_le_and_ne, ha_jump j]
  rw [huR_eq, _root_.map_add, map_sum,
    ← S.realOperator_add_apply (t - a) a (sub_nonneg.mpr hat.le) ha,
    sub_add_cancel, impulsiveOrbit_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnot_oo : τ k ∉ Set.Ioo a t := fun hk => Set.disjoint_left.mp hdisj hk
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem τ (Finset.mem_univ k)))
  rcases le_or_gt (τ k) a with hle | hgt
  · have hkt : τ k < t := hle.trans_lt hat
    rw [ite_eq_left_iff.mpr fun h => absurd hkt h, ite_eq_left_iff.mpr fun h => absurd hle h,
      ← S.realOperator_add_apply (t - a) (a - τ k) (sub_nonneg.mpr hat.le) (sub_nonneg.mpr hle)]
    ring_nf
  · have htk : t ≤ τ k := not_lt.mp fun hlt => hnot_oo ⟨hgt, hlt⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr htk),
      ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr hgt), _root_.map_zero]

end CompleteSpace

end ImpulsiveOrbit

end StronglyContinuousSemigroup

/-! ### Impulsive classical and mild solutions -/

section ImpulsiveSolutions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A classical solution of the impulsive abstract Cauchy problem `u'(t) = A u(t)` on `(0, T) \ J`,
`u(0) = x₀`, `u(τₖ⁺) = u(τₖ) + dₖ` with left-continuity at each jump instant `τₖ`. -/
def IsImpulsiveClassicalSolution {n : ℕ} (A : X →ₗ.[ℝ] X) (T : ℝ) (τ : Fin n → ℝ)
    (d : Fin n → X) (x₀ : X) (u : ℝ → X) : Prop :=
  0 < T ∧ IsPiecewiseContinuousOn 0 T (Finset.univ.image τ) u ∧ u 0 = x₀ ∧
    (∃ u' : ℝ → X, ContinuousOn u' (Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ)) ∧
      ∀ t ∈ Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ), ∃ hut : u t ∈ A.domain,
        HasDerivAt u (u' t) t ∧ u' t = A ⟨u t, hut⟩) ∧
    ∀ k : Fin n, Filter.Tendsto u (𝓝[>] (τ k)) (𝓝 (u (τ k) + d k))

/-- Equational unfolding of `IsImpulsiveClassicalSolution`. -/
theorem isImpulsiveClassicalSolution_def {n : ℕ} (A : X →ₗ.[ℝ] X) (T : ℝ) (τ : Fin n → ℝ)
    (d : Fin n → X) (x₀ : X) (u : ℝ → X) :
    IsImpulsiveClassicalSolution A T τ d x₀ u =
      (0 < T ∧ IsPiecewiseContinuousOn 0 T (Finset.univ.image τ) u ∧ u 0 = x₀ ∧
        (∃ u' : ℝ → X, ContinuousOn u' (Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ)) ∧
          ∀ t ∈ Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ), ∃ hut : u t ∈ A.domain,
            HasDerivAt u (u' t) t ∧ u' t = A ⟨u t, hut⟩) ∧
        ∀ k : Fin n, Filter.Tendsto u (𝓝[>] (τ k)) (𝓝 (u (τ k) + d k))) := by
  rw [IsImpulsiveClassicalSolution]

/-- Logical unfolding of `IsImpulsiveClassicalSolution`. -/
@[simp, grind =]
theorem isImpulsiveClassicalSolution_iff {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ} {τ : Fin n → ℝ}
    {d : Fin n → X} {x₀ : X} {u : ℝ → X} :
    IsImpulsiveClassicalSolution A T τ d x₀ u ↔
      0 < T ∧ IsPiecewiseContinuousOn 0 T (Finset.univ.image τ) u ∧ u 0 = x₀ ∧
        (∃ u' : ℝ → X, ContinuousOn u' (Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ)) ∧
          ∀ t ∈ Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ), ∃ hut : u t ∈ A.domain,
            HasDerivAt u (u' t) t ∧ u' t = A ⟨u t, hut⟩) ∧
        ∀ k : Fin n, Filter.Tendsto u (𝓝[>] (τ k)) (𝓝 (u (τ k) + d k)) :=
  Iff.rfl

/-- An impulsive classical solution has positive time horizon `0 < T`. -/
theorem IsImpulsiveClassicalSolution.pos {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ} {τ : Fin n → ℝ}
    {d : Fin n → X} {x₀ : X} {u : ℝ → X} (hu : IsImpulsiveClassicalSolution A T τ d x₀ u) :
    0 < T := hu.1

/-- An impulsive classical solution is piecewise-continuous on `[0, T]`. -/
theorem IsImpulsiveClassicalSolution.isPiecewiseContinuousOn {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveClassicalSolution A T τ d x₀ u) :
    IsPiecewiseContinuousOn 0 T (Finset.univ.image τ) u := hu.2.1

/-- An impulsive classical solution starts at `x₀`. -/
theorem IsImpulsiveClassicalSolution.apply_zero {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveClassicalSolution A T τ d x₀ u) : u 0 = x₀ := hu.2.2.1

/-- Jump condition of an impulsive classical solution at `τ k`. -/
theorem IsImpulsiveClassicalSolution.tendsto_nhdsGT {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveClassicalSolution A T τ d x₀ u) (k : Fin n) :
    Filter.Tendsto u (𝓝[>] (τ k)) (𝓝 (u (τ k) + d k)) := hu.2.2.2.2 k

/-- A mild solution of the impulsive abstract Cauchy problem on `[0, T]` in integrated form over
every jump-free subinterval `(a, b]`. -/
def IsImpulsiveMildSolution {n : ℕ} (A : X →ₗ.[ℝ] X) (T : ℝ) (τ : Fin n → ℝ)
    (d : Fin n → X) (x₀ : X) (u : ℝ → X) : Prop :=
  0 < T ∧ CompleteSpace X ∧ IsPiecewiseContinuousOn 0 T (Finset.univ.image τ) u ∧ u 0 = x₀ ∧
    (∀ k : Fin n, Filter.Tendsto u (𝓝[>] (τ k)) (𝓝 (u (τ k) + d k))) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
      Disjoint (Set.Ioo a b) (Finset.univ.image τ : Set ℝ) →
      ∀ uR : X, Filter.Tendsto u (𝓝[>] a) (𝓝 uR) →
      ∃ hut : (∫ s in Set.Ioc a b, u s) ∈ A.domain,
        A ⟨∫ s in Set.Ioc a b, u s, hut⟩ = u b - uR

/-- Equational unfolding of `IsImpulsiveMildSolution`. -/
theorem isImpulsiveMildSolution_def {n : ℕ} (A : X →ₗ.[ℝ] X) (T : ℝ) (τ : Fin n → ℝ)
    (d : Fin n → X) (x₀ : X) (u : ℝ → X) :
    IsImpulsiveMildSolution A T τ d x₀ u =
      (0 < T ∧ CompleteSpace X ∧ IsPiecewiseContinuousOn 0 T (Finset.univ.image τ) u ∧ u 0 = x₀ ∧
        (∀ k : Fin n, Filter.Tendsto u (𝓝[>] (τ k)) (𝓝 (u (τ k) + d k))) ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
          Disjoint (Set.Ioo a b) (Finset.univ.image τ : Set ℝ) →
          ∀ uR : X, Filter.Tendsto u (𝓝[>] a) (𝓝 uR) →
          ∃ hut : (∫ s in Set.Ioc a b, u s) ∈ A.domain,
            A ⟨∫ s in Set.Ioc a b, u s, hut⟩ = u b - uR) := by
  rw [IsImpulsiveMildSolution]

/-- Logical unfolding of `IsImpulsiveMildSolution`. -/
@[simp, grind =]
theorem isImpulsiveMildSolution_iff {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ} {τ : Fin n → ℝ}
    {d : Fin n → X} {x₀ : X} {u : ℝ → X} :
    IsImpulsiveMildSolution A T τ d x₀ u ↔
      0 < T ∧ CompleteSpace X ∧ IsPiecewiseContinuousOn 0 T (Finset.univ.image τ) u ∧ u 0 = x₀ ∧
        (∀ k : Fin n, Filter.Tendsto u (𝓝[>] (τ k)) (𝓝 (u (τ k) + d k))) ∧
        ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
          Disjoint (Set.Ioo a b) (Finset.univ.image τ : Set ℝ) →
          ∀ uR : X, Filter.Tendsto u (𝓝[>] a) (𝓝 uR) →
          ∃ hut : (∫ s in Set.Ioc a b, u s) ∈ A.domain,
            A ⟨∫ s in Set.Ioc a b, u s, hut⟩ = u b - uR :=
  Iff.rfl

/-- An impulsive mild solution has positive time horizon `0 < T`. -/
theorem IsImpulsiveMildSolution.pos {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ} {τ : Fin n → ℝ}
    {d : Fin n → X} {x₀ : X} {u : ℝ → X} (hu : IsImpulsiveMildSolution A T τ d x₀ u) :
    0 < T := hu.1

/-- Extracting `CompleteSpace X` from an impulsive mild solution witness. -/
theorem IsImpulsiveMildSolution.completeSpace {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ} {τ : Fin n → ℝ}
    {d : Fin n → X} {x₀ : X} {u : ℝ → X} (hu : IsImpulsiveMildSolution A T τ d x₀ u) :
    CompleteSpace X := hu.2.1

/-- An impulsive mild solution is piecewise-continuous on `[0, T]`. -/
theorem IsImpulsiveMildSolution.isPiecewiseContinuousOn {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveMildSolution A T τ d x₀ u) :
    IsPiecewiseContinuousOn 0 T (Finset.univ.image τ) u := hu.2.2.1

/-- An impulsive mild solution starts at `x₀`. -/
theorem IsImpulsiveMildSolution.apply_zero {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ} {τ : Fin n → ℝ}
    {d : Fin n → X} {x₀ : X} {u : ℝ → X} (hu : IsImpulsiveMildSolution A T τ d x₀ u) :
    u 0 = x₀ := hu.2.2.2.1

/-- Jump condition of an impulsive mild solution at `τ k`. -/
theorem IsImpulsiveMildSolution.tendsto_nhdsGT {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveMildSolution A T τ d x₀ u) (k : Fin n) :
    Filter.Tendsto u (𝓝[>] (τ k)) (𝓝 (u (τ k) + d k)) := hu.2.2.2.2.1 k

/-- Integrated evolution identity of an impulsive mild solution over a jump-free subinterval
`(a, b]`. -/
theorem IsImpulsiveMildSolution.map_integral_eq_sub {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveMildSolution A T τ d x₀ u) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ T) (hdisj : Disjoint (Set.Ioo a b) (Finset.univ.image τ : Set ℝ)) {uR : X}
    (huR : Filter.Tendsto u (𝓝[>] a) (𝓝 uR)) :
    ∃ hut : (∫ s in Set.Ioc a b, u s) ∈ A.domain,
      A ⟨∫ s in Set.Ioc a b, u s, hut⟩ = u b - uR :=
  hu.2.2.2.2.2 a b ha hab hb hdisj uR huR

/-- Integrated evolution identity on `(0, b]` when `0 ∉ image τ`. -/
theorem IsImpulsiveMildSolution.map_integral_eq_sub_of_zero {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveMildSolution A T τ d x₀ u) {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T)
    (h0 : (0 : ℝ) ∉ Finset.univ.image τ)
    (hdisj : Disjoint (Set.Ioo 0 b) (Finset.univ.image τ : Set ℝ)) :
    ∃ hut : (∫ s in Set.Ioc 0 b, u s) ∈ A.domain,
      A ⟨∫ s in Set.Ioc 0 b, u s, hut⟩ = u b - x₀ := by
  have hlim : Filter.Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    rw [← hu.apply_zero]
    exact hu.isPiecewiseContinuousOn.tendsto_nhdsGT_of_notMem ⟨le_rfl, hu.pos⟩ h0
  exact hu.map_integral_eq_sub le_rfl hb0 hbT hdisj hlim

/-- Congruence of `IsImpulsiveClassicalSolution` under agreement on `[0, T]` when all jump
instants lie in `[0, T)`. -/
theorem IsImpulsiveClassicalSolution.congr {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ} {τ : Fin n → ℝ}
    {d : Fin n → X} {x₀ : X} {u₁ u₂ : ℝ → X} (hu : IsImpulsiveClassicalSolution A T τ d x₀ u₁)
    (heq : Set.EqOn u₁ u₂ (Set.Icc 0 T)) (hτ : ∀ k, τ k ∈ Set.Ico 0 T) :
    IsImpulsiveClassicalSolution A T τ d x₀ u₂ := by
  obtain ⟨hT, hpc, h0, ⟨u', hu'_cont, hderiv⟩, hjumps⟩ := hu
  refine ⟨hT, hpc.congr heq, (heq ⟨le_rfl, hT.le⟩).symm.trans h0, ⟨u', hu'_cont, fun t ht => ?_⟩,
    fun k => ?_⟩
  · obtain ⟨hut, hd, hAu⟩ := hderiv t ht
    have hmem : Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ) ∈ 𝓝 t :=
      (isOpen_Ioo.sdiff (Finset.finite_toSet _).isClosed).mem_nhds ht
    have hev : u₁ =ᶠ[𝓝 t] u₂ := by
      filter_upwards [hmem] with s hs
      exact heq (Set.Ioo_subset_Icc_self hs.1)
    have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht.1
    refine ⟨heq htIcc ▸ hut, hd.congr_of_eventuallyEq hev.symm, ?_⟩
    rw [hAu]
    exact congrArg A (Subtype.ext (heq htIcc))
  · rw [← heq (Set.Ico_subset_Icc_self (hτ k))]
    exact (hjumps k).congr' (eventuallyEq_nhdsGT_of_eqOn heq (hτ k))

/-- Congruence of `IsImpulsiveMildSolution` under agreement on `[0, T]` when all jump instants
lie in `[0, T)`. -/
theorem IsImpulsiveMildSolution.congr {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ} {τ : Fin n → ℝ}
    {d : Fin n → X} {x₀ : X} {u₁ u₂ : ℝ → X} (hu : IsImpulsiveMildSolution A T τ d x₀ u₁)
    (heq : Set.EqOn u₁ u₂ (Set.Icc 0 T)) (hτ : ∀ k, τ k ∈ Set.Ico 0 T) :
    IsImpulsiveMildSolution A T τ d x₀ u₂ := by
  have : CompleteSpace X := hu.completeSpace
  refine ⟨hu.pos, hu.completeSpace, hu.isPiecewiseContinuousOn.congr heq,
    (heq ⟨le_rfl, hu.pos.le⟩).symm.trans hu.apply_zero, fun k => ?_,
    fun a b ha hab hb hdisj uR huR => ?_⟩
  · rw [← heq (Set.Ico_subset_Icc_self (hτ k))]
    exact (hu.tendsto_nhdsGT k).congr' (eventuallyEq_nhdsGT_of_eqOn heq (hτ k))
  · obtain ⟨hut, hmap⟩ := hu.map_integral_eq_sub ha hab hb hdisj
      (huR.congr' (eventuallyEq_nhdsGT_of_eqOn heq ⟨ha, hab.trans_le hb⟩).symm)
    have hint : ∫ s in Set.Ioc a b, u₁ s = ∫ s in Set.Ioc a b, u₂ s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => heq ⟨ha.trans hs.1.le, hs.2.trans hb⟩
    refine ⟨hint ▸ hut, ?_⟩
    rw [← heq ⟨ha.trans hab.le, hb⟩, ← hmap]
    exact congrArg A (Subtype.ext hint.symm)

/-! ### Classical-to-mild upgrading, existence, and uniqueness -/

section ClosedOperator

variable [CompleteSpace X]

private lemma closed_integral_mem_domain_aux {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {φ ψ : ι → X}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) (hmem : ∀ s, (φ s, ψ s) ∈ A.graph) :
    ∃ hdom : (∫ s, φ s ∂μ) ∈ A.domain, A ⟨∫ s, φ s ∂μ, hdom⟩ = ∫ s, ψ s ∂μ := by
  have : CompleteSpace A.graph := hA.isComplete.completeSpace_coe
  let g : ι → A.graph := fun s => ⟨(φ s, ψ s), hmem s⟩
  have hiso : Isometry (Subtype.val : A.graph → X × X) := isometry_subtype_coe
  have hg : Integrable g μ := by
    rw [← hiso.lipschitzWith.integrable_comp_iff_of_antilipschitz hiso.antilipschitzWith rfl]
    exact hφ.prodMk hψ
  have hp : (∫ s, (φ s, ψ s) ∂μ) ∈ A.graph :=
    (A.graph.subtypeL.integral_comp_comm hg) ▸ (∫ s, g s ∂μ).property
  rw [integral_pair hφ hψ] at hp
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff A).mp hp
  dsimp only at hz1 hz2
  exact ⟨hz1 ▸ z.property, hz2 ▸ congrArg A (Subtype.ext hz1.symm)⟩

/-- On a Banach space, every impulsive classical solution for a closed operator `A` is an impulsive
mild solution. -/
theorem IsImpulsiveClassicalSolution.isImpulsiveMildSolution {n : ℕ} {A : X →ₗ.[ℝ] X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveClassicalSolution A T τ d x₀ u) (hA : A.IsClosed) :
    IsImpulsiveMildSolution A T τ d x₀ u := by
  obtain ⟨hT, hpc, hu0, ⟨u', hu'_cont, hderiv⟩, hjumps⟩ := hu
  refine ⟨hT, inferInstance, hpc, hu0, hjumps, fun a b ha hab hb hdisj uR huR => ?_⟩
  have hsub_oo : Set.Ioo a b ⊆ Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ) := fun s hs =>
    ⟨⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩, Set.disjoint_left.mp hdisj hs⟩
  have hu_int : IntegrableOn u (Set.Ioc a b) volume :=
    (hpc.mono_interval (Set.Icc_subset_Icc ha hb)).integrableOn_Ioc
  have hgraph_eps : ∀ ε : ℝ, 0 < ε → ε < (b - a) / 2 →
      ∃ hdom : (∫ s in Set.Ioc (a + ε) (b - ε), u s) ∈ A.domain,
        A ⟨∫ s in Set.Ioc (a + ε) (b - ε), u s, hdom⟩ = u (b - ε) - u (a + ε) := by
    intro ε hε0 hε1
    have hlt : a + ε < b - ε := by linarith
    have hIcc_clean : Set.Icc (a + ε) (b - ε) ⊆
        Set.Ioo 0 T \ (Finset.univ.image τ : Set ℝ) :=
      fun s (hs : s ∈ Set.Icc (a + ε) (b - ε)) =>
        hsub_oo ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcont_u : ContinuousOn u (Set.Icc (a + ε) (b - ε)) :=
      hpc.continuousOn_diff.mono fun s hs =>
        ⟨Set.Ioo_subset_Icc_self (hIcc_clean hs).1, (hIcc_clean hs).2⟩
    have hcont_u' : ContinuousOn u' (Set.Icc (a + ε) (b - ε)) := hu'_cont.mono hIcc_clean
    let u₀ : ℝ → X := fun s => if s ∈ Set.Icc (a + ε) (b - ε) then u s else 0
    let u'₀ : ℝ → X := fun s => if s ∈ Set.Icc (a + ε) (b - ε) then u' s else 0
    have hu_eq : Set.EqOn u u₀ (Set.Ioc (a + ε) (b - ε)) := fun s hs =>
      (ite_eq_left_iff.mpr fun h => absurd ⟨hs.1.le, hs.2⟩ h).symm
    have hu'_eq : Set.EqOn u' u'₀ (Set.Ioc (a + ε) (b - ε)) := fun s hs =>
      (ite_eq_left_iff.mpr fun h => absurd ⟨hs.1.le, hs.2⟩ h).symm
    have hmem : ∀ s, (u₀ s, u'₀ s) ∈ A.graph := fun s => by
      by_cases hs : s ∈ Set.Icc (a + ε) (b - ε)
      · obtain ⟨hsdom, _, hsAu⟩ := hderiv s (hIcc_clean hs)
        simp only [u₀, u'₀, ite_eq_left_iff.mpr fun h => absurd hs h, hsAu]
        exact A.mem_graph ⟨u s, hsdom⟩
      · simp only [u₀, u'₀, ite_eq_right_iff.mpr fun h => absurd h hs]
        exact A.graph.zero_mem
    have hu_int_eps : IntegrableOn u₀ (Set.Ioc (a + ε) (b - ε)) volume :=
      ((hcont_u.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self).congr_fun hu_eq measurableSet_Ioc
    have hu'_int_eps : IntegrableOn u'₀ (Set.Ioc (a + ε) (b - ε)) volume :=
      ((hcont_u'.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self).congr_fun hu'_eq measurableSet_Ioc
    obtain ⟨hdom₀, hmap₀⟩ := closed_integral_mem_domain_aux hA hu_int_eps hu'_int_eps hmem
    have hftc : ∫ s in Set.Ioc (a + ε) (b - ε), u' s = u (b - ε) - u (a + ε) := by
      rw [← intervalIntegral.integral_of_le hlt.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => (hderiv s (hIcc_clean (Set.uIcc_of_le hlt.le ▸ hs))).choose_spec.1)
        ((Set.uIcc_of_le hlt.le ▸ hcont_u').intervalIntegrable)
    have hcu : ∫ s in Set.Ioc (a + ε) (b - ε), u₀ s = ∫ s in Set.Ioc (a + ε) (b - ε), u s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => (hu_eq hs).symm
    have hcu' : ∫ s in Set.Ioc (a + ε) (b - ε), u'₀ s = ∫ s in Set.Ioc (a + ε) (b - ε), u' s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => (hu'_eq hs).symm
    exact ⟨hcu ▸ hdom₀, (congrArg A (Subtype.ext hcu.symm)).trans (hmap₀.trans (hcu'.trans hftc))⟩
  let ε : ℕ → ℝ := fun m => ((b - a) / 4) / ((m : ℝ) + 1)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m => by dsimp [ε]; positivity
  have hε_lt : ∀ m : ℕ, ε m < (b - a) / 2 := fun m => by
    dsimp [ε]
    have hdiv : (b - a) / 4 / ((m : ℝ) + 1) ≤ (b - a) / 4 :=
      div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith
  have hε_lim : Filter.Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let xSeq : ℕ → X := fun m => ∫ s in Set.Ioc (a + ε m) (b - ε m), u s
  let ySeq : ℕ → X := fun m => u (b - ε m) - u (a + ε m)
  have hmemSeq : ∀ m : ℕ, (xSeq m, ySeq m) ∈ A.graph := fun m => by
    obtain ⟨hdom, heq⟩ := hgraph_eps (ε m) (hε_pos m) (hε_lt m)
    exact (LinearPMap.mem_graph_iff A).mpr ⟨⟨xSeq m, hdom⟩, rfl, heq⟩
  have hxSeq_lim : Filter.Tendsto xSeq atTop (𝓝 (∫ s in Set.Ioc a b, u s)) := by
    have hind : ∀ m : ℕ, xSeq m =
        ∫ s in Set.Ioc a b, (Set.Ioc (a + ε m) (b - ε m)).indicator u s := fun m => by
      dsimp [xSeq]
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc (by linarith [hε_pos m])
          (by linarith [hε_pos m]))]
    change Filter.Tendsto (fun m => xSeq m) atTop (𝓝 (∫ s in Set.Ioc a b, u s))
    simp_rw [hind]
    refine tendsto_integral_of_dominated_convergence (fun s => ‖u s‖)
      (fun m => (hu_int.indicator measurableSet_Ioc).aestronglyMeasurable) hu_int.norm
      (fun m => ae_restrict_of_forall_mem measurableSet_Ioc fun s _ =>
        norm_indicator_le_norm_self u s) ?_
    have hnull : volume (Set.Ioc a b \ Set.Ioo a b) = 0 :=
      measure_mono_null (fun s hs =>
        eq_of_le_of_not_lt hs.1.2 fun hlt => hs.2 ⟨hs.1.1, hlt⟩) (measure_singleton b)
    have hae : ∀ᵐ s ∂volume, s ∉ Set.Ioc a b \ Set.Ioo a b := by
      rw [ae_iff]
      rwa [show {s | ¬ (s ∉ Set.Ioc a b \ Set.Ioo a b)} = Set.Ioc a b \ Set.Ioo a b from
        Set.ext fun _ => not_not]
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with s hs hsIoc
    have hs_oo : s ∈ Set.Ioo a b := by by_contra hnot; exact hs ⟨hsIoc, hnot⟩
    have h1 : ∀ᶠ m in atTop, a + ε m < s :=
      (by simpa using tendsto_const_nhds.add hε_lim :
        Filter.Tendsto (fun m => a + ε m) atTop (𝓝 a)).eventually (gt_mem_nhds hs_oo.1)
    have h2 : ∀ᶠ m in atTop, s ≤ b - ε m :=
      ((by simpa using tendsto_const_nhds.sub hε_lim :
        Filter.Tendsto (fun m => b - ε m) atTop (𝓝 b)).eventually
          (lt_mem_nhds hs_oo.2)).mono fun _ h => h.le
    refine (tendsto_const_nhds (x := u s)).congr' ?_
    filter_upwards [h1, h2] with m hm1 hm2
    exact (Set.indicator_of_mem (show s ∈ Set.Ioc (a + ε m) (b - ε m) from ⟨hm1, hm2⟩) u).symm
  have hySeq_lim : Filter.Tendsto ySeq atTop (𝓝 (u b - uR)) := by
    have hb_lim : Filter.Tendsto (fun m => b - ε m) atTop (𝓝[<] b) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.sub hε_lim,
        Filter.Eventually.of_forall fun m => sub_lt_self b (hε_pos m)⟩
    have ha_lim : Filter.Tendsto (fun m => a + ε m) atTop (𝓝[>] a) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hε_lim,
        Filter.Eventually.of_forall fun m => lt_add_of_pos_right a (hε_pos m)⟩
    exact ((hpc.tendsto_nhdsLT ⟨ha.trans_lt hab, hb⟩).comp hb_lim).sub (huR.comp ha_lim)
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff A).mp
    (hA.mem_of_tendsto (hxSeq_lim.prodMk_nhds hySeq_lim) (Filter.Eventually.of_forall hmemSeq))
  dsimp only at hz1 hz2
  exact ⟨hz1 ▸ z.property, hz2 ▸ congrArg A (Subtype.ext hz1.symm)⟩

end ClosedOperator

end ImpulsiveSolutions

/-! ### Existence and uniqueness for semigroup generators -/

section WellPosedness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If `x₀ ∈ S.domain` and every jump vector `d k ∈ S.domain`, then `S.impulsiveOrbit τ d x₀`
is an impulsive classical solution for `S.generator`. -/
theorem StronglyContinuousSemigroup.isClassicalSolution_impulsiveOrbit {n : ℕ}
    (S : StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 < T) {τ : Fin n → ℝ}
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Set.Ioo 0 T) {d : Fin n → X} {x₀ : X}
    (hx₀ : x₀ ∈ S.domain) (hd : ∀ k, d k ∈ S.domain) :
    IsImpulsiveClassicalSolution S.generator T τ d x₀ (S.impulsiveOrbit τ d x₀) := by
  have hτ_pos : ∀ k, 0 ≤ τ k := fun k => (hτ_mem k).1.le
  refine ⟨hT, S.isPiecewiseContinuousOn_impulsiveOrbit 0 T τ d x₀,
    S.impulsiveOrbit_zero hτ_pos d x₀, ?_, S.tendsto_impulsiveOrbit_nhdsGT hτ_mono.injective d x₀⟩
  let gx₀ : X := S.generator ⟨x₀, by rw [S.generator_domain]; exact hx₀⟩
  let gd : Fin n → X := fun k => S.generator ⟨d k, by rw [S.generator_domain]; exact hd k⟩
  let u' : ℝ → X := S.impulsiveOrbit τ gd gx₀
  refine ⟨u', (S.isPiecewiseContinuousOn_impulsiveOrbit 0 T τ gd gx₀).continuousOn_diff.mono
    (Set.sdiff_subset_sdiff_left Set.Ioo_subset_Icc_self), fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1.1
  have hnot : ∀ k : Fin n, t ≠ τ k := fun k heq =>
    ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq.symm⟩))
  have hdom0 : S.realOperator t x₀ ∈ S.generator.domain :=
    S.generator_domain.symm ▸ S.realOperator_mem_domain hx₀
  have hdomk : ∀ k : Fin n,
      (if τ k < t then S.realOperator (t - τ k) (d k) else 0) ∈ S.generator.domain := fun k => by
    split_ifs
    · exact S.generator_domain.symm ▸ S.realOperator_mem_domain (hd k)
    · exact S.generator.domain.zero_mem
  have hut : S.impulsiveOrbit τ d x₀ t ∈ S.generator.domain :=
    S.generator.domain.add_mem hdom0 (S.generator.domain.sum_mem fun k _ => hdomk k)
  refine ⟨hut, ?_, ?_⟩
  · have hd0 : HasDerivAt (fun s => S.realOperator s x₀) (S.realOperator t gx₀) t := by
      have h := S.realOperator_hasDerivWithinAt_Ici ⟨x₀, hx₀⟩ ht0.le
      rw [S.realOperator_generator_map ⟨x₀, hx₀⟩] at h
      exact h.hasDerivAt (Ici_mem_nhds ht0)
    have hdk : ∀ k : Fin n,
        HasDerivAt (fun s => if τ k < s then S.realOperator (s - τ k) (d k) else 0)
          (if τ k < t then S.realOperator (t - τ k) (gd k) else 0) t := fun k => by
      rcases lt_or_gt_of_ne (hnot k) with hlt | hgt
      · rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hlt.le)]
        refine (hasDerivAt_const t (0 : X)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (le_of_lt hs))
      · rw [ite_eq_left_iff.mpr fun h => absurd hgt h]
        have hpos : 0 < t - τ k := sub_pos.mpr hgt
        have h1 : HasDerivAt (fun s => S.realOperator s (d k))
            (S.realOperator (t - τ k) (gd k)) (t - τ k) := by
          have h := S.realOperator_hasDerivWithinAt_Ici ⟨d k, hd k⟩ hpos.le
          rw [S.realOperator_generator_map ⟨d k, hd k⟩] at h
          exact h.hasDerivAt (Ici_mem_nhds hpos)
        refine (h1.comp_sub_const t (τ k)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact ite_eq_left_iff.mpr fun h => absurd hs h
    exact hd0.fun_add (HasDerivAt.fun_sum fun k _ => hdk k)
  · have hsum_gen :
        S.generator ⟨∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (d k) else 0,
          S.generator.domain.sum_mem fun k _ => hdomk k⟩ =
          ∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (gd k) else 0 := by
      have heq_sub : (⟨∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (d k) else 0,
          S.generator.domain.sum_mem fun k _ => hdomk k⟩ : S.generator.domain) =
          ∑ k : Fin n,
            (⟨if τ k < t then S.realOperator (t - τ k) (d k) else 0, hdomk k⟩ :
              S.generator.domain) := by ext; simp
      rw [heq_sub, ← LinearPMap.toFun_eq_coe, map_sum]
      simp_rw [LinearPMap.toFun_eq_coe]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hkt
      · exact S.realOperator_generator_map ⟨d k, hd k⟩
      · exact S.generator.map_zero
    have hsplit : (⟨S.impulsiveOrbit τ d x₀ t, hut⟩ : S.generator.domain) =
        ⟨S.realOperator t x₀, hdom0⟩ +
          ⟨∑ k : Fin n, if τ k < t then S.realOperator (t - τ k) (d k) else 0,
            S.generator.domain.sum_mem fun k _ => hdomk k⟩ := by ext; rfl
    rw [hsplit, S.generator.map_add, S.realOperator_generator_map ⟨x₀, hx₀⟩, hsum_gen]
    rfl

/-- For arbitrary `x₀ : X` and `d : Fin n → X`, `S.impulsiveOrbit τ d x₀` is an impulsive mild
solution for `S.generator`. -/
theorem StronglyContinuousSemigroup.isMildSolution_impulsiveOrbit {n : ℕ}
    (S : StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 < T) {τ : Fin n → ℝ}
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Set.Ioo 0 T) (d : Fin n → X) (x₀ : X) :
    IsImpulsiveMildSolution S.generator T τ d x₀ (S.impulsiveOrbit τ d x₀) := by
  refine ⟨hT, inferInstance, S.isPiecewiseContinuousOn_impulsiveOrbit 0 T τ d x₀,
    S.impulsiveOrbit_zero (fun k => (hτ_mem k).1.le) d x₀,
    S.tendsto_impulsiveOrbit_nhdsGT hτ_mono.injective d x₀,
    fun a b ha hab hb hdisj uR huR => ?_⟩
  have hint_eq : ∫ s in Set.Ioc a b, S.impulsiveOrbit τ d x₀ s =
      ∫ r in Set.Ioc 0 (b - a), S.realOperator r uR := by
    have hcongr : ∫ s in Set.Ioc a b, S.impulsiveOrbit τ d x₀ s =
        ∫ s in Set.Ioc a b, S.realOperator (s - a) uR :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        S.impulsiveOrbit_eq_realOperator_of_disjoint hτ_mono.injective d x₀ ha hs.1
          (hdisj.mono_left (Set.Ioo_subset_Ioo_right hs.2)) huR
    rw [hcongr, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_sub_right (fun r => S.realOperator r uR) a, sub_self,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hab.le)]
  have hm := S.isMildSolution_realOperator uR
  have hb_eq := S.impulsiveOrbit_eq_realOperator_of_disjoint hτ_mono.injective d x₀ ha hab hdisj huR
  refine ⟨hint_eq ▸ hm.integral_mem_domain (sub_nonneg.mpr hab.le), ?_⟩
  exact (congrArg S.generator (Subtype.ext hint_eq)).trans
    ((hm.map_integral_eq_sub (sub_nonneg.mpr hab.le)).trans (by rw [hb_eq]))

private theorem IsImpulsiveMildSolution.eq_realOperator_on_Ioc {n : ℕ}
    {S : StronglyContinuousSemigroup X} {T : ℝ} {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X}
    {u : ℝ → X} (hu : IsImpulsiveMildSolution S.generator T τ d x₀ u) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ T) (hdisj : Disjoint (Set.Ioo a b) (Finset.univ.image τ : Set ℝ))
    {uR : X} (huR : Filter.Tendsto u (𝓝[>] a) (𝓝 uR)) :
    ∀ t ∈ Set.Ioc a b, u t = S.realOperator (t - a) uR := by
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let v : ℝ → X := fun s =>
    if s ≤ 0 then uR else if s ≤ L then u (a + s) else S.realOperator (s - L) (u b)
  have hv_cont : ContinuousOn v (Set.Ici 0) := by
    have hv_Icc : ContinuousOn v (Set.Icc 0 L) := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · have hv0 : v 0 = uR := by simp [v]
        rw [ContinuousWithinAt, hv0]
        have hlim : Filter.Tendsto (fun r => u (a + r)) (𝓝[>] (0 : ℝ)) (𝓝 uR) :=
          huR.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using
            ((continuous_const_add a).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hr => lt_add_of_pos_right a hr⟩)
        have heq_nhds : 𝓝[Set.Icc 0 L] (0 : ℝ) = 𝓝[Set.Ioc 0 L] 0 ⊔ pure 0 := by
          rw [← Set.insert_left_Ioc hL.le, nhdsWithin_insert, sup_comm]
        rw [heq_nhds, tendsto_sup]
        refine ⟨((hlim.mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Ioi_self)).congr' ?_),
          by simpa [hv0] using tendsto_pure_nhds v 0⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp [v, not_le.mpr hr.1, hr.2]
      · rcases eq_or_lt_of_le hs.2 with rfl | hsL
        · have hvL : v L = u b := by
            dsimp [v, L]
            rw [ite_eq_right (not_le.mpr hL), ite_eq_left le_rfl]
            congr 1; ring
          rw [ContinuousWithinAt, hvL]
          have hlt_b : Filter.Tendsto (fun r => a + r) (𝓝[<] L) (𝓝[<] b) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_,
              eventually_nhdsWithin_of_forall fun r (hr : r < L) =>
                lt_sub_iff_add_lt'.mp (by dsimp [L] at hr; exact hr)⟩
            convert ((continuous_const_add a).continuousAt (x := L)).tendsto.mono_left
              nhdsWithin_le_nhds
            dsimp [L]; ring
          have hlim_lt : Filter.Tendsto (fun r => u (a + r)) (𝓝[<] L) (𝓝 (u b)) :=
            (hu.isPiecewiseContinuousOn.tendsto_nhdsLT ⟨ha.trans_lt hab, hb⟩).comp hlt_b
          have heq_nhds : 𝓝[Set.Icc 0 L] L = 𝓝[Set.Ioo 0 L] L ⊔ pure L := by
            have hlt_set : Set.Icc 0 L = insert L (Set.Ioo 0 L ∪ {0}) := by
              ext r; simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_Ioo,
                Set.mem_singleton_iff, Set.mem_Icc]; constructor
              · rintro ⟨hr0, hrL⟩
                rcases eq_or_lt_of_le hrL with rfl | hrL'
                · exact Or.inl rfl
                · rcases eq_or_lt_of_le hr0 with rfl | hr0'
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inr (Or.inl ⟨hr0', hrL'⟩)
              · rintro (rfl | (⟨hr0, hrL⟩ | rfl)) <;> [exact ⟨hL.le, le_rfl⟩;
                  exact ⟨hr0.le, hrL.le⟩; exact ⟨le_rfl, hL.le⟩]
            have h0_nhds : 𝓝[Set.Ioo 0 L ∪ {0}] L = 𝓝[Set.Ioo 0 L] L := by
              rw [nhdsWithin_union]
              have : 𝓝[{0}] L = ⊥ := by
                rw [← notMem_closure_iff_nhdsWithin_eq_bot, closure_singleton]
                exact hL.ne'
              simp [this]
            rw [hlt_set, nhdsWithin_insert, h0_nhds, sup_comm]
          rw [heq_nhds, tendsto_sup]
          refine ⟨((hlim_lt.mono_left (nhdsWithin_mono L Set.Ioo_subset_Iio_self)).congr' ?_),
            by simpa [hvL] using tendsto_pure_nhds v L⟩
          filter_upwards [self_mem_nhdsWithin] with r hr
          simp [v, not_le.mpr hr.1, hr.2.le]
        · have has : a + s ∈ Set.Icc 0 T \ (Finset.univ.image τ : Set ℝ) :=
            ⟨⟨by linarith, by linarith⟩,
              fun hmem => Set.disjoint_left.mp hdisj ⟨by linarith, by linarith⟩ hmem⟩
          have hcont_at : ContinuousAt u (a + s) := by
            refine (hu.isPiecewiseContinuousOn.continuousOn_diff (a + s) has).continuousAt ?_
            filter_upwards [(isOpen_Ioo (a := a) (b := b)).mem_nhds
                ⟨by linarith, by dsimp [L] at hsL; linarith⟩,
              (Finset.finite_toSet _).isClosed.compl_mem_nhds has.2] with r hr1 hr2
            exact ⟨⟨ha.trans hr1.1.le, hr1.2.le.trans hb⟩, hr2⟩
          have hv_ev : v =ᶠ[𝓝 s] fun r => u (a + r) := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hs0, hsL⟩] with r hr
            simp [v, not_le.mpr hr.1, hr.2.le]
          exact ((hcont_at.comp (continuous_const_add a).continuousAt).congr_of_eventuallyEq
            hv_ev).continuousWithinAt
    have hv_Ici : ContinuousOn v (Set.Ici L) := by
      refine (((S.continuous_realOperator_apply (u b)).comp
          (continuous_sub_right L)).continuousOn).congr fun s hs => ?_
      rcases eq_or_lt_of_le hs with rfl | hsL
      · dsimp [v, L]
        rw [ite_eq_right (not_le.mpr hL), ite_eq_left le_rfl, sub_self,
          S.realOperator_zero_apply]
        congr 1; ring
      · dsimp [v]
        rw [ite_eq_right (not_le.mpr (hL.trans hsL)), ite_eq_right (not_le.mpr hsL)]
    rw [← Set.Icc_union_Ici_eq_Ici hL.le]
    exact hv_Icc.union_of_isClosed hv_Ici isClosed_Icc isClosed_Ici
  have hv_mild : IsMildSolution S.generator uR v := by
    rw [isMildSolution_iff]
    refine ⟨inferInstance, hv_cont, by simp [v], fun r hr => ?_⟩
    rcases le_or_gt r L with hrL | hrL
    · rcases hr.eq_or_lt with rfl | hr0
      · refine ⟨by simp, ?_⟩
        have hzero : (⟨∫ s in Set.Ioc 0 0, v s, by simp⟩ : S.generator.domain) = 0 := by
          ext; simp
        rw [hzero, S.generator.map_zero]
        simp [v]
      · have hint : ∫ s in Set.Ioc 0 r, v s = ∫ s in Set.Ioc a (a + r), u s := by
          have hv_eq : Set.EqOn v (fun s => u (a + s)) (Set.Ioc 0 r) := fun s hs => by
            simp [v, not_le.mpr hs.1, hs.2.trans hrL]
          rw [setIntegral_congr_fun measurableSet_Ioc hv_eq,
            ← intervalIntegral.integral_of_le hr0.le,
            intervalIntegral.integral_comp_add_left u a,
            add_zero, intervalIntegral.integral_of_le (by linarith)]
        obtain ⟨hdom, hmap⟩ := hu.map_integral_eq_sub (b := a + r) ha (by linarith)
          (by dsimp [L] at hrL; linarith)
          (hdisj.mono_left (Set.Ioo_subset_Ioo_right (by dsimp [L] at hrL; linarith))) huR
        have hvr : v r = u (a + r) := by simp [v, not_le.mpr hr0, hrL]
        exact ⟨hint ▸ hdom, (congrArg S.generator (Subtype.ext hint)).trans
          (hmap.trans (by rw [hvr]))⟩
    · have hint1 : ∫ s in Set.Ioc 0 L, v s = ∫ s in Set.Ioc a b, u s := by
        have hv_eq : Set.EqOn v (fun s => u (a + s)) (Set.Ioc 0 L) := fun s hs => by
          simp [v, not_le.mpr hs.1, hs.2]
        rw [setIntegral_congr_fun measurableSet_Ioc hv_eq,
          ← intervalIntegral.integral_of_le hL.le,
          intervalIntegral.integral_comp_add_left u a,
          add_zero, show a + L = b by dsimp [L]; ring, intervalIntegral.integral_of_le hab.le]
      have hint2 : ∫ s in Set.Ioc L r, v s = ∫ s in Set.Ioc 0 (r - L), S.realOperator s (u b) := by
        have hv_eq : Set.EqOn v (fun s => S.realOperator (s - L) (u b)) (Set.Ioc L r) :=
          fun s hs => by simp [v, not_le.mpr (hL.trans hs.1), not_le.mpr hs.1]
        rw [setIntegral_congr_fun measurableSet_Ioc hv_eq,
          ← intervalIntegral.integral_of_le hrL.le,
          intervalIntegral.integral_comp_sub_right (fun s => S.realOperator s (u b)) L,
          sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hrL.le)]
      have hsplit_int : ∫ s in Set.Ioc 0 r, v s =
          (∫ s in Set.Ioc 0 L, v s) + ∫ s in Set.Ioc L r, v s := by
        have h1 : IntegrableOn v (Set.Ioc 0 L) volume :=
          (hv_cont.mono Set.Icc_subset_Ici_self |>.integrableOn_compact isCompact_Icc).mono_set
            Set.Ioc_subset_Icc_self
        have h2 : IntegrableOn v (Set.Ioc L r) volume :=
          ((hv_cont.mono fun _ (hs : _ ∈ Set.Icc L r) => hL.le.trans hs.1).integrableOn_compact
            isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2,
          Set.Ioc_union_Ioc_eq_Ioc hL.le hrL.le]
      obtain ⟨hdom1, hmap1⟩ := hu.map_integral_eq_sub ha hab hb hdisj huR
      have hm2 := S.isMildSolution_realOperator (u b)
      have hdom2 := hm2.integral_mem_domain (sub_nonneg.mpr hrL.le)
      have hdom : (∫ s in Set.Ioc 0 r, v s) ∈ S.generator.domain := by
        rw [hsplit_int, hint1, hint2]; exact S.generator.domain.add_mem hdom1 hdom2
      have hmk : (⟨∫ s in Set.Ioc 0 r, v s, hdom⟩ : S.generator.domain) =
          ⟨∫ s in Set.Ioc a b, u s, hdom1⟩ +
            ⟨∫ s in Set.Ioc 0 (r - L), S.realOperator s (u b), hdom2⟩ := by
        ext; simp [hsplit_int, hint1, hint2]
      have hvr : v r = S.realOperator (r - L) (u b) := by
        simp [v, not_le.mpr (hL.trans hrL), not_le.mpr hrL]
      refine ⟨hdom, ?_⟩
      rw [hmk, S.generator.map_add, hmap1, hm2.map_integral_eq_sub (sub_nonneg.mpr hrL.le), ← hvr]
      abel
  intro t ht
  have hv_eval : v (t - a) = u t := by
    simp [v, not_le.mpr (sub_pos.mpr ht.1), (by dsimp [L]; linarith [ht.2] : t - a ≤ L),
      add_sub_cancel]
  exact hv_eval ▸ hv_mild.eq_realOperator (sub_nonneg.mpr ht.1.le)

/-- Every impulsive mild solution for `S.generator` on `[0, T]` coincides on `[0, T]` with the
impulsive semigroup orbit `S.impulsiveOrbit τ d x₀`. -/
theorem IsImpulsiveMildSolution.eq_impulsiveOrbit {n : ℕ} {S : StronglyContinuousSemigroup X}
    {T : ℝ} {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveMildSolution S.generator T τ d x₀ u) (hτ_mono : StrictMono τ)
    (hτ_mem : ∀ k, τ k ∈ Set.Ioo 0 T) :
    Set.EqOn u (S.impulsiveOrbit τ d x₀) (Set.Icc 0 T) := by
  have hT : 0 < T := hu.pos
  have hτ_pos : ∀ k, 0 ≤ τ k := fun k => (hτ_mem k).1.le
  let rightEnd : ℕ → ℝ := fun k => if hk : k < n then τ ⟨k, hk⟩ else T
  have hright_le : ∀ k : ℕ, k ≤ n → rightEnd k ≤ T := fun k _ => by
    dsimp [rightEnd]
    split_ifs with hk
    · exact (hτ_mem ⟨k, hk⟩).2.le
    · exact le_rfl
  have hind : ∀ k : ℕ, k ≤ n → Set.EqOn u (S.impulsiveOrbit τ d x₀) (Set.Icc 0 (rightEnd k)) := by
    intro k hk
    induction k with
    | zero =>
      have hr0_pos : 0 < rightEnd 0 := by
        dsimp [rightEnd]
        split_ifs with h0
        · exact (hτ_mem ⟨0, h0⟩).1
        · exact hT
      have hdisj : Disjoint (Set.Ioo 0 (rightEnd 0)) (Finset.univ.image τ : Set ℝ) := by
        rw [Set.disjoint_left]
        intro s hs hmem
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hmem
        obtain ⟨j, rfl⟩ := hmem
        dsimp [rightEnd] at hs
        split_ifs at hs with h0
        · exact absurd (hτ_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j))) (not_le.mpr hs.2)
        · exact absurd j.isLt (Nat.not_lt.mpr (Nat.le_of_not_lt h0 |>.trans (Nat.zero_le _)))
      have hnot0 : (0 : ℝ) ∉ Finset.univ.image τ := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun j heq => (hτ_mem j).1.ne heq.symm
      have huR : Filter.Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
        rw [← hu.apply_zero]
        exact hu.isPiecewiseContinuousOn.tendsto_nhdsGT_of_notMem ⟨le_rfl, hT⟩ hnot0
      have horb0 := S.impulsiveOrbit_zero hτ_pos d x₀
      have horbR : Filter.Tendsto (S.impulsiveOrbit τ d x₀) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
        have h := (S.isPiecewiseContinuousOn_impulsiveOrbit 0 T τ d x₀).tendsto_nhdsGT_of_notMem
          ⟨le_rfl, hT⟩ hnot0
        rwa [horb0] at h
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · exact hu.apply_zero.trans horb0.symm
      · exact (hu.eq_realOperator_on_Ioc le_rfl hr0_pos (hright_le 0 hk) hdisj huR t
          ⟨ht0, ht.2⟩).trans (S.impulsiveOrbit_eq_realOperator_of_disjoint hτ_mono.injective d x₀
            le_rfl ht0 (hdisj.mono_left (Set.Ioo_subset_Ioo_right ht.2)) horbR).symm
    | succ m ih =>
      have hm_lt : m < n := hk
      have ih' := ih hm_lt.le
      let a : ℝ := τ ⟨m, hm_lt⟩
      have ha_eq : rightEnd m = a := by simp [rightEnd, hm_lt, a]
      have ha_pos : 0 < a := (hτ_mem ⟨m, hm_lt⟩).1
      let b : ℝ := rightEnd (m + 1)
      have hab : a < b := by
        dsimp [b, rightEnd]; split_ifs with hm1
        · exact hτ_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        · exact (hτ_mem ⟨m, hm_lt⟩).2
      have hdisj : Disjoint (Set.Ioo a b) (Finset.univ.image τ : Set ℝ) := by
        rw [Set.disjoint_left]
        intro s hs hmem
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hmem
        obtain ⟨j, rfl⟩ := hmem
        rcases le_or_gt (j : ℕ) m with hjm | hmj
        · exact absurd hs.1 (not_lt.mpr (hτ_mono.monotone (Fin.mk_le_mk.mpr hjm)))
        · have hm1 : m + 1 < n := lt_of_le_of_lt hmj j.isLt
          have hle : b ≤ τ j := by
            dsimp [b, rightEnd]; rw [dite_eq_left hm1]
            exact hτ_mono.monotone (Fin.mk_le_mk.mpr hmj)
          exact absurd hs.2 (not_lt.mpr hle)
      intro t ht
      rcases le_or_gt t a with hta | hat
      · exact ih' ⟨ht.1, ha_eq ▸ hta⟩
      · have hua : u a = S.impulsiveOrbit τ d x₀ a := ih' ⟨ha_pos.le, ha_eq ▸ le_rfl⟩
        have horbR : Filter.Tendsto (S.impulsiveOrbit τ d x₀) (𝓝[>] a)
            (𝓝 (u a + d ⟨m, hm_lt⟩)) := by
          rw [hua]; exact S.tendsto_impulsiveOrbit_nhdsGT hτ_mono.injective d x₀ ⟨m, hm_lt⟩
        exact (hu.eq_realOperator_on_Ioc ha_pos.le hab (hright_le (m + 1) hk) hdisj
          (hu.tendsto_nhdsGT ⟨m, hm_lt⟩) t ⟨hat, ht.2⟩).trans
          (S.impulsiveOrbit_eq_realOperator_of_disjoint hτ_mono.injective d x₀ ha_pos.le hat
            (hdisj.mono_left (Set.Ioo_subset_Ioo_right ht.2)) horbR).symm
  have hrn : rightEnd n = T := by simp [rightEnd]
  exact hrn ▸ hind n le_rfl

/-- Impulsive mild solutions for `S.generator` are unique on `[0, T]`. -/
theorem IsImpulsiveMildSolution.unique {n : ℕ} {S : StronglyContinuousSemigroup X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u v : ℝ → X}
    (hu : IsImpulsiveMildSolution S.generator T τ d x₀ u)
    (hv : IsImpulsiveMildSolution S.generator T τ d x₀ v)
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Set.Ioo 0 T) :
    Set.EqOn u v (Set.Icc 0 T) := fun _ ht =>
  (hu.eq_impulsiveOrbit hτ_mono hτ_mem ht).trans (hv.eq_impulsiveOrbit hτ_mono hτ_mem ht).symm

/-- Every impulsive classical solution for `S.generator` on `[0, T]` coincides on `[0, T]` with
`S.impulsiveOrbit τ d x₀`. -/
theorem IsImpulsiveClassicalSolution.eq_impulsiveOrbit {n : ℕ} {S : StronglyContinuousSemigroup X}
    {T : ℝ} {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u : ℝ → X}
    (hu : IsImpulsiveClassicalSolution S.generator T τ d x₀ u) (hτ_mono : StrictMono τ)
    (hτ_mem : ∀ k, τ k ∈ Set.Ioo 0 T) :
    Set.EqOn u (S.impulsiveOrbit τ d x₀) (Set.Icc 0 T) :=
  (hu.isImpulsiveMildSolution S.isClosed_generator).eq_impulsiveOrbit hτ_mono hτ_mem

/-- Impulsive classical solutions for `S.generator` are unique on `[0, T]`. -/
theorem IsImpulsiveClassicalSolution.unique {n : ℕ} {S : StronglyContinuousSemigroup X} {T : ℝ}
    {τ : Fin n → ℝ} {d : Fin n → X} {x₀ : X} {u v : ℝ → X}
    (hu : IsImpulsiveClassicalSolution S.generator T τ d x₀ u)
    (hv : IsImpulsiveClassicalSolution S.generator T τ d x₀ v)
    (hτ_mono : StrictMono τ) (hτ_mem : ∀ k, τ k ∈ Set.Ioo 0 T) :
    Set.EqOn u v (Set.Icc 0 T) := fun _ ht =>
  (hu.eq_impulsiveOrbit hτ_mono hτ_mem ht).trans (hv.eq_impulsiveOrbit hτ_mono hτ_mem ht).symm

end WellPosedness

/-! ### Positive and sharpness witnesses on `ℝ` -/

section Witnesses

private theorem realOperator_id_real_of_nonneg (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    (StronglyContinuousSemigroup.ofBounded (ContinuousLinearMap.id ℝ ℝ)).realOperator t x =
      Real.exp t * x := by
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht,
    ← ContinuousLinearMap.one_def, ← Algebra.algebraMap_eq_smul_one,
    ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_eq_mul]

/-- Positive closed-form witness on `ℝ` for `S = ofBounded (id ℝ ℝ)`, `T = 1`, `n = 1`,
`τ = fun _ => 1/2`, `d = fun _ => 1`: the impulsive orbit equals
`t ↦ Real.exp t * x₀ + if 1/2 < t then Real.exp (t - 1/2) else 0` on `[0, 1]`, solves both the
classical and mild impulsive Cauchy problems, and is non-differentiable at `t = 1/2`. -/
theorem impulsiveWitness_closedForm_and_not_differentiableAt (x₀ : ℝ) :
    let S := StronglyContinuousSemigroup.ofBounded (ContinuousLinearMap.id ℝ ℝ)
    let τ : Fin 1 → ℝ := fun _ => 1 / 2
    let d : Fin 1 → ℝ := fun _ => 1
    let u : ℝ → ℝ := fun t => Real.exp t * x₀ + if (1 / 2 : ℝ) < t then Real.exp (t - 1 / 2) else 0
    IsImpulsiveClassicalSolution S.generator 1 τ d x₀ u ∧
      IsImpulsiveMildSolution S.generator 1 τ d x₀ u ∧
      Set.EqOn (S.impulsiveOrbit τ d x₀) u (Set.Icc 0 1) ∧
      ¬ DifferentiableAt ℝ u (1 / 2) := by
  intro S τ d u
  have hτ_mono : StrictMono τ := fun i j hij => by omega
  have hτ_mem : ∀ k : Fin 1, τ k ∈ Set.Ioo (0 : ℝ) 1 := fun _ => by norm_num
  have hdom : ∀ x : ℝ, x ∈ S.domain := fun x =>
    StronglyContinuousSemigroup.mem_ofBounded_domain _ x
  have heq : Set.EqOn (S.impulsiveOrbit τ d x₀) u (Set.Icc 0 1) := by
    intro t ht
    rw [S.impulsiveOrbit_single, realOperator_id_real_of_nonneg t ht.1 x₀]
    dsimp [τ, d, u]
    split_ifs with hgt
    · rw [realOperator_id_real_of_nonneg (t - 1 / 2) (by linarith) 1, mul_one]
    · rfl
  have hcl := (S.isClassicalSolution_impulsiveOrbit zero_lt_one hτ_mono hτ_mem
    (hdom x₀) (fun _ => hdom 1)).congr heq (fun k => Set.Ioo_subset_Ico_self (hτ_mem k))
  have hmild := hcl.isImpulsiveMildSolution S.isClosed_generator
  have hnot_diff : ¬ DifferentiableAt ℝ u (1 / 2) := fun hdiff => by
    have h1 : Filter.Tendsto u (𝓝[>] (1 / 2 : ℝ)) (𝓝 (u (1 / 2))) :=
      hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have heq_lim := tendsto_nhds_unique h1 (hcl.tendsto_nhdsGT 0)
    linarith
  exact ⟨hcl, hmild, heq, hnot_diff⟩

/-- Sharpness witness on `ℝ` for `S = ofBounded (id ℝ ℝ)`, `T = 1`, `n = 1`,
`τ = fun _ => 1/2`, `d = fun _ => 1`: dropping either the jump relation (`w(t) = exp(t) x₀`) or
left-continuity at the jump (`v(1/2) = exp(1/2) x₀ + 2`, `v(t) = exp(t) x₀ + 3 exp(t - 1/2)`
for `t > 1/2`) preserves the ODE on `(0, 1) \ {1/2}`, `v(0) = x₀`, and (for `v`) even the jump
identity `v(1/2⁺) = v(1/2) + 1`, yet produces trajectories distinct from `S.impulsiveOrbit` on
`[0, 1]`. -/
theorem impulsiveWitness_sharpness_without_jump_or_leftContinuity (x₀ : ℝ) :
    let S := StronglyContinuousSemigroup.ofBounded (ContinuousLinearMap.id ℝ ℝ)
    let τ : Fin 1 → ℝ := fun _ => 1 / 2
    let d : Fin 1 → ℝ := fun _ => 1
    let w : ℝ → ℝ := fun t => Real.exp t * x₀
    let v : ℝ → ℝ := fun t =>
      if t < 1 / 2 then Real.exp t * x₀
      else if t = 1 / 2 then Real.exp (1 / 2) * x₀ + 2
      else Real.exp t * x₀ + 3 * Real.exp (t - 1 / 2)
    (IsPiecewiseContinuousOn 0 1 (Finset.univ.image τ) w ∧ w 0 = x₀ ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ (Finset.univ.image τ : Set ℝ),
        ∃ hwt : w t ∈ S.generator.domain,
          HasDerivAt w (w t) t ∧ w t = S.generator ⟨w t, hwt⟩) ∧
      w 1 ≠ S.impulsiveOrbit τ d x₀ 1) ∧
    (ContinuousOn v (Set.Icc (0 : ℝ) 1 \ (Finset.univ.image τ : Set ℝ)) ∧ v 0 = x₀ ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ (Finset.univ.image τ : Set ℝ),
        ∃ hvt : v t ∈ S.generator.domain,
          HasDerivAt v (v t) t ∧ v t = S.generator ⟨v t, hvt⟩) ∧
      Filter.Tendsto v (𝓝[>] (τ 0)) (𝓝 (v (τ 0) + d 0)) ∧
      v 1 ≠ S.impulsiveOrbit τ d x₀ 1) := by
  intro S τ d w v
  have hgen_id : ∀ y : ℝ, ∃ hy : y ∈ S.generator.domain, y = S.generator ⟨y, hy⟩ := fun y => by
    have hy : y ∈ S.generator.domain :=
      S.generator_domain.symm ▸ StronglyContinuousSemigroup.mem_ofBounded_domain _ y
    refine ⟨hy, ?_⟩
    rw [LinearPMap.congr_fun (StronglyContinuousSemigroup.ofBounded_generator _) hy trivial]; simp
  have horb1 : S.impulsiveOrbit τ d x₀ 1 = Real.exp 1 * x₀ + Real.exp (1 - 1 / 2) := by
    rw [S.impulsiveOrbit_single, realOperator_id_real_of_nonneg 1 zero_le_one x₀,
      ite_eq_left (by norm_num [τ])]
    dsimp [τ, d]
    rw [realOperator_id_real_of_nonneg (1 - 1 / 2) (by norm_num) 1, mul_one]
  have hv_lt : ∀ {t : ℝ}, t < 1 / 2 → v =ᶠ[𝓝 t] w := fun {t} hlt => by
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact ite_eq_left_iff.mpr fun h => absurd hs h
  have hv_gt : ∀ {t : ℝ}, 1 / 2 < t →
      v =ᶠ[𝓝 t] fun s => Real.exp s * x₀ + 3 * Real.exp (s - 1 / 2) := fun {t} hgt => by
    filter_upwards [Ioi_mem_nhds hgt] with s (hs : 1 / 2 < s)
    dsimp [v]
    rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hs.le),
      ite_eq_right_iff.mpr fun h => absurd h hs.ne']
  have hv_cont_right : Continuous fun s => Real.exp s * x₀ + 3 * Real.exp (s - 1 / 2) :=
    (Real.continuous_exp.mul continuous_const).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
  have hw_ode : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ (Finset.univ.image τ : Set ℝ),
      ∃ hwt : w t ∈ S.generator.domain, HasDerivAt w (w t) t ∧ w t = S.generator ⟨w t, hwt⟩ :=
    fun t _ => let ⟨hwt, hgen⟩ := hgen_id (w t); ⟨hwt, by
      simpa [w] using (Real.hasDerivAt_exp t).mul_const x₀, hgen⟩
  have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1 \ (Finset.univ.image τ : Set ℝ)) := by
    intro t ht
    have htne : t ≠ 1 / 2 := fun heq =>
      ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, heq.symm⟩))
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · have hw_cont : Continuous w := Real.continuous_exp.mul continuous_const
      exact (hw_cont.continuousAt.congr_of_eventuallyEq (hv_lt hlt)).continuousWithinAt
    · exact (hv_cont_right.continuousAt.congr_of_eventuallyEq (hv_gt hgt)).continuousWithinAt
  have hv_ode : ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ (Finset.univ.image τ : Set ℝ),
      ∃ hvt : v t ∈ S.generator.domain, HasDerivAt v (v t) t ∧ v t = S.generator ⟨v t, hvt⟩ := by
    intro t ht
    have htne : t ≠ 1 / 2 := fun heq =>
      ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, heq.symm⟩))
    obtain ⟨hvt, hgen⟩ := hgen_id (v t)
    refine ⟨hvt, ?_, hgen⟩
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · rw [show v t = w t from (hv_lt hlt).eq_of_nhds]
      exact (by simpa [w] using (Real.hasDerivAt_exp t).mul_const x₀ :
        HasDerivAt w (w t) t).congr_of_eventuallyEq (hv_lt hlt)
    · have hvt_eq : v t = Real.exp t * x₀ + 3 * Real.exp (t - 1 / 2) := (hv_gt hgt).eq_of_nhds
      rw [hvt_eq]
      have hdr := ((Real.hasDerivAt_exp (t - 1 / 2)).comp_sub_const t (1 / 2)).const_mul 3
      exact (((Real.hasDerivAt_exp t).mul_const x₀).add hdr).congr_of_eventuallyEq (hv_gt hgt)
  have hv_jump : Filter.Tendsto v (𝓝[>] (τ 0)) (𝓝 (v (τ 0) + d 0)) := by
    have hv_val : v (1 / 2) + 1 = Real.exp (1 / 2) * x₀ + 3 := by
      dsimp [v]; norm_num; ring
    dsimp [τ, d]
    rw [hv_val]
    have hlim : Filter.Tendsto (fun s => Real.exp s * x₀ + 3 * Real.exp (s - 1 / 2))
        (𝓝[>] (1 / 2 : ℝ)) (𝓝 (Real.exp (1 / 2) * x₀ + 3)) := by
      convert (hv_cont_right.continuousAt (x := 1 / 2)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2 : ℝ)))
      norm_num
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 / 2 < s)
    dsimp [v]
    rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hs.le),
      ite_eq_right_iff.mpr fun h => absurd h hs.ne']
  refine ⟨⟨(Real.continuous_exp.mul continuous_const).isPiecewiseContinuousOn 0 1 _,
    by norm_num [w], hw_ode, ?_⟩, ⟨hv_cont, by norm_num [v], hv_ode, hv_jump, ?_⟩⟩
  · rw [horb1]; dsimp [w]; linarith [Real.exp_pos (1 - 1 / 2)]
  · rw [horb1]; have hv1 : v 1 = Real.exp 1 * x₀ + 3 * Real.exp (1 - 1 / 2) := by norm_num [v]
    rw [hv1]; linarith [Real.exp_pos (1 - 1 / 2)]

end Witnesses

end TauCeti.Semigroups

end
