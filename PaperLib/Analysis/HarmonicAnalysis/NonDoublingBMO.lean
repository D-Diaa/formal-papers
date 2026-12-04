module

public import PaperLib.MeasureTheory.Function.ExpLogOrlicz.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Support

/-!
# The Non-Doubling John–Nirenberg Inequality (MMNO00)

This module formalizes the Mateu–Mattila–Nicolau–Orobitg (MMNO00) non-doubling
John–Nirenberg inequality on `(ι → ℝ)` (`[Fintype ι] [Nonempty ι]`) equipped with a locally
finite Borel measure `μ` satisfying the hyperplane-null condition
`MeasureTheory.HasHyperplaneNull μ` (every axis-parallel hyperplane `{x | x i = t}` has
`μ`-measure zero), without any doubling assumption.

The proof proceeds in three stages:
1. **Hyperplane-null measures**: `MeasureTheory.HasHyperplaneNull`, closure under `withDensity`
   and scaling, satisfaction by Lebesgue `volume`, nullity of cube boundaries
   `closedBall c r \ ball c r`, equality of closed-ball and open-ball averages, continuity of
   `s ↦ μ (closedBall (c s) (r s))`, and nontrivial positive/negative witnesses.
2. **Clamped-cube Besicovitch covering theorem**: for a fixed cube `Q₀ = closedBall c₀ r₀`
   (`r₀ > 0`), `MeasureTheory.clampedCubeCenter c₀ x r₀ s` clamps `x` so that
   `closedBall (clampedCubeCenter c₀ x r₀ s) s` contains `x` and lies inside `Q₀`.
   Partitioning a subset `E ⊆ Q₀` into `3 ^ Fintype.card ι` coordinate-boundary types and
   applying `Besicovitch.TauPackage` on the interior coordinates produces at most
   `15 ^ Fintype.card ι` countable pairwise-disjoint subfamilies of clamped cubes inside `Q₀`
   covering `E`.
3. **Non-doubling John–Nirenberg inequality**: combining Lebesgue differentiation on
   `μ.restrict Q₀` (`Besicovitch.ae_tendsto_rnDeriv`), continuity of clamped-cube mean
   oscillations, and the intermediate value theorem yields a stopping family at height
   `2 * 15 ^ Fintype.card ι * M` with total measure at most `(1 / 2) * μ Q₀`. Iterating this
   stopping step gives the exponential level-set decay `(1 / 2) ^ k * μ Q₀`, the exponential
   tail bound, the `expYoung` Orlicz Luxemburg norm bound on both closed cubes and open cubes,
   and a direct bridge from `TauCeti.bmoSeminorm`.

## Main declarations

* `MeasureTheory.HasHyperplaneNull`, `MeasureTheory.hasHyperplaneNull_def`,
  `MeasureTheory.hasHyperplaneNull_iff`, `MeasureTheory.HasHyperplaneNull.withDensity`,
  `MeasureTheory.HasHyperplaneNull.smul`, `MeasureTheory.hasHyperplaneNull_volume`,
  `MeasureTheory.HasHyperplaneNull.measure_closedBall_sub_ball_eq_zero`,
  `MeasureTheory.HasHyperplaneNull.measure_closedBall_eq_ball`,
  `MeasureTheory.HasHyperplaneNull.closedBall_ae_eq_ball`,
  `MeasureTheory.HasHyperplaneNull.continuous_measure_closedBall`,
  `MeasureTheory.not_hasHyperplaneNull_dirac`, `MeasureTheory.exists_hasHyperplaneNull`,
  `MeasureTheory.exists_not_hasHyperplaneNull`.
* `MeasureTheory.clampedCubeCenter`, `MeasureTheory.clampedCubeCenter_def`,
  `MeasureTheory.clampedCubeCenter_apply`, `MeasureTheory.closedBall_clampedCubeCenter_subset`,
  `MeasureTheory.mem_closedBall_clampedCubeCenter`,
  `MeasureTheory.inter_closedBall_subset_closedBall_clampedCubeCenter`,
  `MeasureTheory.HasHyperplaneNull.continuous_measure_closedBall_clampedCubeCenter`,
  `MeasureTheory.exists_disjoint_clampedCube_covering`.
* `MeasureTheory.HasHyperplaneNull.setLAverage_closedBall_eq_ball`,
  `MeasureTheory.HasHyperplaneNull.setAverage_closedBall_eq_ball`,
  `MeasureTheory.exists_clampedCube_stopping_step`,
  `MeasureTheory.measure_lt_norm_sub_setAverage_closedBall_le_inv_two_pow`,
  `MeasureTheory.measure_lt_norm_sub_setAverage_closedBall_le`,
  `MeasureTheory.exists_eLuxemburgNorm_expYoung_sub_setAverage_closedBall_le`,
  `MeasureTheory.exists_eLuxemburgNorm_expYoung_sub_setAverage_ball_le`,
  `MeasureTheory.exists_eLuxemburgNorm_expYoung_sub_setAverage_closedBall_le_of_bmoSeminorm`,
  `MeasureTheory.exists_eLuxemburgNorm_expYoung_sub_setAverage_ball_le_of_bmoSeminorm`,
  `MeasureTheory.exists_nonDoubling_expWeight_witness`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace MeasureTheory

/-! ### 1. Hyperplane-Null Measures -/

section HyperplaneNull

/-- A measure `μ` on `ι → ℝ` is *hyperplane-null* if every axis-parallel hyperplane
`{x | x i = t}` has `μ`-measure zero. -/
def HasHyperplaneNull {ι : Type*} (μ : Measure (ι → ℝ)) : Prop :=
  ∀ (i : ι) (t : ℝ), μ {x | x i = t} = 0

/-- Definitional unfolding of `MeasureTheory.HasHyperplaneNull`. -/
theorem hasHyperplaneNull_def {ι : Type*} :
    HasHyperplaneNull (ι := ι) =
      fun μ : Measure (ι → ℝ) ↦ ∀ (i : ι) (t : ℝ), μ {x | x i = t} = 0 :=
  rfl

/-- Characterization of `MeasureTheory.HasHyperplaneNull`. -/
@[simp, grind =]
theorem hasHyperplaneNull_iff {ι : Type*} {μ : Measure (ι → ℝ)} :
    HasHyperplaneNull μ ↔ ∀ (i : ι) (t : ℝ), μ {x | x i = t} = 0 :=
  Iff.rfl

private lemma measurableSet_hyperplane {ι : Type*} (i : ι) (t : ℝ) :
    MeasurableSet {x : ι → ℝ | x i = t} :=
  (measurableSet_singleton t).preimage (measurable_pi_apply i)

/-- Hyperplane-nullity is preserved under taking a measure with density `f`. -/
theorem HasHyperplaneNull.withDensity {ι : Type*} {μ : Measure (ι → ℝ)}
    (hμ : HasHyperplaneNull μ) (f : (ι → ℝ) → ℝ≥0∞) :
    HasHyperplaneNull (μ.withDensity f) := by
  intro i t
  rw [withDensity_apply _ (measurableSet_hyperplane i t)]
  exact setLIntegral_measure_zero _ _ (hμ i t)

/-- Hyperplane-nullity is preserved under scalar multiplication of measures. -/
theorem HasHyperplaneNull.smul {ι : Type*} {μ : Measure (ι → ℝ)}
    (hμ : HasHyperplaneNull μ) (c : ℝ≥0∞) :
    HasHyperplaneNull (c • μ) := by
  intro i t
  simp [hμ i t]

/-- Lebesgue `volume` on `ι → ℝ` (`[Fintype ι]`) satisfies `HasHyperplaneNull`. -/
theorem hasHyperplaneNull_volume {ι : Type*} [Fintype ι] :
    HasHyperplaneNull (volume : Measure (ι → ℝ)) := by
  classical
  intro i t
  have hpi : {x : ι → ℝ | x i = t} =
      Set.univ.pi fun j ↦ if j = i then {t} else Set.univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro h j
      split_ifs with hji
      · subst hji; exact h
      · trivial
    · intro h
      simpa using h i
  rw [hpi, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Every Dirac measure on `ι → ℝ` (`[Nonempty ι]`) fails `HasHyperplaneNull`. -/
theorem not_hasHyperplaneNull_dirac {ι : Type*} [Nonempty ι] (x : ι → ℝ) :
    ¬ HasHyperplaneNull (Measure.dirac x) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 := h i (x i)
  rw [Measure.dirac_apply' _ (measurableSet_hyperplane i (x i)), Set.indicator_of_mem rfl] at h0
  exact one_ne_zero h0

/-- Positive non-vacuity witness for `HasHyperplaneNull` on `Fin 1 → ℝ`. -/
theorem exists_hasHyperplaneNull :
    ∃ μ : Measure (Fin 1 → ℝ), HasHyperplaneNull μ ∧ μ ≠ 0 :=
  ⟨volume, hasHyperplaneNull_volume, NeZero.ne _⟩

/-- Negative non-tautology witness for `HasHyperplaneNull` on `Fin 1 → ℝ`. -/
theorem exists_not_hasHyperplaneNull :
    ∃ μ : Measure (Fin 1 → ℝ), IsFiniteMeasure μ ∧ ¬ HasHyperplaneNull μ :=
  ⟨Measure.dirac 0, inferInstance, not_hasHyperplaneNull_dirac 0⟩

section HyperplaneNullBall

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Under `HasHyperplaneNull μ`, the cube boundary `closedBall c r \ ball c r` has
measure zero. -/
theorem HasHyperplaneNull.measure_closedBall_sub_ball_eq_zero {μ : Measure (ι → ℝ)}
    (hμ : HasHyperplaneNull μ) (c : ι → ℝ) (r : ℝ) :
    μ (closedBall c r \ ball c r) = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [closedBall_eq_empty.2 hr]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hsub : closedBall c 0 \ ball c 0 ⊆ {x : ι → ℝ | x i = c i} := by
      intro x hx
      have hx0 : x = c := dist_le_zero.1 (mem_closedBall.1 hx.1)
      simp [hx0]
    exact measure_mono_null hsub (hμ i (c i))
  have hsub : closedBall c r \ ball c r ⊆
      ⋃ i : ι, ({x : ι → ℝ | x i = c i + r} ∪ {x : ι → ℝ | x i = c i - r}) := by
    intro x ⟨hx1, hx2⟩
    have hle : ∀ i, |x i - c i| ≤ r := by
      have h1 := (dist_pi_le_iff hr).1 (mem_closedBall.1 hx1)
      simpa [Real.dist_eq] using h1
    have hnot : ¬ ∀ i, |x i - c i| < r := by
      intro hlt
      exact hx2 (mem_ball.2 ((dist_pi_lt_iff hr_pos).2 (by simpa [Real.dist_eq] using hlt)))
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have habs : |x i - c i| = r := le_antisymm (hle i) hi
    refine mem_iUnion.2 ⟨i, ?_⟩
    rcases (abs_eq hr).1 habs with h | h
    · left; change x i = c i + r; linarith
    · right; change x i = c i - r; linarith
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact measure_union_null (hμ i _) (hμ i _)

/-- Under `HasHyperplaneNull μ`, `closedBall c r` and `ball c r` are `μ`-a.e. equal. -/
theorem HasHyperplaneNull.closedBall_ae_eq_ball {μ : Measure (ι → ℝ)}
    (hμ : HasHyperplaneNull μ) (c : ι → ℝ) (r : ℝ) :
    (closedBall c r : Set (ι → ℝ)) =ᵐ[μ] ball c r := by
  rw [ae_eq_set]
  exact ⟨hμ.measure_closedBall_sub_ball_eq_zero c r,
    measure_mono_null (Set.sdiff_eq_empty.2 ball_subset_closedBall).subset (by simp)⟩

/-- Under `HasHyperplaneNull μ`, `μ (closedBall c r) = μ (ball c r)`. -/
theorem HasHyperplaneNull.measure_closedBall_eq_ball {μ : Measure (ι → ℝ)}
    (hμ : HasHyperplaneNull μ) (c : ι → ℝ) (r : ℝ) :
    μ (closedBall c r) = μ (ball c r) :=
  measure_congr (hμ.closedBall_ae_eq_ball c r)

private lemma ae_eventually_mem_closedBall_iff {μ : Measure (ι → ℝ)}
    (hμ : HasHyperplaneNull μ) {c : ℝ → (ι → ℝ)} {r : ℝ → ℝ} {s₀ : ℝ}
    (hc : ContinuousAt c s₀) (hr : ContinuousAt r s₀) :
    ∀ᵐ y ∂μ, ∀ᶠ s in 𝓝 s₀,
      (y ∈ closedBall (c s) (r s) ↔ y ∈ closedBall (c s₀) (r s₀)) := by
  have hnull : (closedBall (c s₀) (r s₀) \ ball (c s₀) (r s₀))ᶜ ∈ ae μ := by
    rw [mem_ae_iff, compl_compl]
    exact hμ.measure_closedBall_sub_ball_eq_zero (c s₀) (r s₀)
  filter_upwards [hnull] with y hy
  by_cases hyb : y ∈ closedBall (c s₀) (r s₀)
  · have hy_in : y ∈ ball (c s₀) (r s₀) := by_contra fun hnot ↦ hy ⟨hyb, hnot⟩
    have hcont : ContinuousAt (fun s ↦ r s - dist y (c s)) s₀ :=
      hr.sub (continuous_const.dist continuous_id |>.continuousAt.comp hc)
    filter_upwards [hcont.tendsto (Ioi_mem_nhds (sub_pos.2 (mem_ball.1 hy_in)))] with s hs
    have hs' : 0 < r s - dist y (c s) := hs
    exact iff_of_true (mem_closedBall.2 (by linarith)) hyb
  · have hlt : r s₀ < dist y (c s₀) := not_le.1 (mt mem_closedBall.2 hyb)
    have hcont : ContinuousAt (fun s ↦ dist y (c s) - r s) s₀ :=
      (continuous_const.dist continuous_id |>.continuousAt.comp hc).sub hr
    filter_upwards [hcont.tendsto (Ioi_mem_nhds (sub_pos.2 hlt))] with s hs
    have hs' : 0 < dist y (c s) - r s := hs
    exact iff_of_false (fun hmem ↦ by rw [mem_closedBall] at hmem; linarith) hyb

/-- Under `HasHyperplaneNull μ`, continuity of centers and radii implies continuity of
`s ↦ μ (closedBall (c s) (r s))` for any locally finite measure `μ`. -/
theorem HasHyperplaneNull.continuousAt_measure_closedBall {μ : Measure (ι → ℝ)}
    [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    {c : ℝ → (ι → ℝ)} {r : ℝ → ℝ} {s₀ : ℝ}
    (hc : ContinuousAt c s₀) (hr : ContinuousAt r s₀) :
    ContinuousAt (fun s ↦ μ (closedBall (c s) (r s))) s₀ := by
  have h1 : ∀ᶠ s in 𝓝 s₀, dist (c s) (c s₀) < 1 :=
    hc.tendsto (ball_mem_nhds _ zero_lt_one)
  have h2 : ∀ᶠ s in 𝓝 s₀, r s < r s₀ + 1 := hr.tendsto (Iio_mem_nhds (lt_add_one _))
  let R : ℝ := max 0 (r s₀) + 2
  let bound : (ι → ℝ) → ℝ≥0∞ := (closedBall (c s₀) R).indicator (fun _ ↦ 1)
  have h_meas : ∀ᶠ s in 𝓝 s₀,
      Measurable ((closedBall (c s) (r s)).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    Eventually.of_forall fun _ ↦ measurable_const.indicator measurableSet_closedBall
  have h_bound : ∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂μ,
      (closedBall (c s) (r s)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤ bound y := by
    filter_upwards [h1, h2] with s hs1 hs2
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ closedBall (c s) (r s)
    · have hyK : y ∈ closedBall (c s₀) R := by
        rw [mem_closedBall] at hy ⊢
        calc dist y (c s₀) ≤ dist y (c s) + dist (c s) (c s₀) := dist_triangle _ _ _
          _ ≤ r s + 1 := add_le_add hy hs1.le
          _ ≤ max 0 (r s₀) + 2 := by linarith [le_max_right 0 (r s₀)]
      simp [bound, hy, hyK]
    · simp [hy]
  have h_fin : ∫⁻ y, bound y ∂μ ≠ ∞ := by
    simp only [bound, lintegral_indicator_const measurableSet_closedBall, one_mul]
    exact measure_closedBall_lt_top.ne
  have h_lim : ∀ᵐ y ∂μ,
      Tendsto (fun s ↦ (closedBall (c s) (r s)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y)
        (𝓝 s₀)
        (𝓝 ((closedBall (c s₀) (r s₀)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y)) := by
    filter_upwards [ae_eventually_mem_closedBall_iff hμ hc hr] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy] with s hs
    by_cases hy0 : y ∈ closedBall (c s₀) (r s₀)
    · simp [hy0, hs.2 hy0]
    · simp [hy0, mt hs.1 hy0]
  have ht := tendsto_lintegral_filter_of_dominated_convergence bound h_meas h_bound h_fin h_lim
  simp only [lintegral_indicator_const measurableSet_closedBall, one_mul] at ht
  exact ht

/-- Under `HasHyperplaneNull μ`, `s ↦ μ (closedBall (c s) (r s))` is continuous when `c` and `r`
are continuous and `μ` is locally finite. -/
theorem HasHyperplaneNull.continuous_measure_closedBall {μ : Measure (ι → ℝ)}
    [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    {c : ℝ → (ι → ℝ)} {r : ℝ → ℝ} (hc : Continuous c) (hr : Continuous r) :
    Continuous (fun s ↦ μ (closedBall (c s) (r s))) :=
  continuous_iff_continuousAt.2 fun _ ↦
    hμ.continuousAt_measure_closedBall hc.continuousAt hr.continuousAt

end HyperplaneNullBall

end HyperplaneNull

/-! ### 2. Clamped Cubes and the Clamped-Cube Besicovitch Covering Theorem -/

section ClampedCube

/-- Center of the *clamped cube* of half-side `s` at `x` inside `closedBall c₀ r₀`:
`(clampedCubeCenter c₀ x r₀ s) i = max (c₀ i - r₀ + s) (min (c₀ i + r₀ - s) (x i))`. -/
def clampedCubeCenter {ι : Type*} (c₀ x : ι → ℝ) (r₀ s : ℝ) : ι → ℝ :=
  fun i ↦ max (c₀ i - r₀ + s) (min (c₀ i + r₀ - s) (x i))

/-- Definitional unfolding of `MeasureTheory.clampedCubeCenter`. -/
theorem clampedCubeCenter_def {ι : Type*} (c₀ x : ι → ℝ) (r₀ s : ℝ) :
    clampedCubeCenter c₀ x r₀ s =
      fun i ↦ max (c₀ i - r₀ + s) (min (c₀ i + r₀ - s) (x i)) :=
  rfl

/-- Coordinatewise evaluation of `MeasureTheory.clampedCubeCenter`. -/
@[simp, grind =]
theorem clampedCubeCenter_apply {ι : Type*} (c₀ x : ι → ℝ) (r₀ s : ℝ) (i : ι) :
    clampedCubeCenter c₀ x r₀ s i =
      max (c₀ i - r₀ + s) (min (c₀ i + r₀ - s) (x i)) :=
  rfl

/-- Clamping at the full radius `s = r₀` recovers the ambient center `c₀`. -/
@[simp]
theorem clampedCubeCenter_self_radius {ι : Type*} (c₀ x : ι → ℝ) (r₀ : ℝ) :
    clampedCubeCenter c₀ x r₀ r₀ = c₀ := by
  ext i
  simp [clampedCubeCenter_apply]

/-- Continuity of `s ↦ clampedCubeCenter c₀ x r₀ s`. -/
theorem continuous_clampedCubeCenter {ι : Type*} (c₀ x : ι → ℝ) (r₀ : ℝ) :
    Continuous (fun s ↦ clampedCubeCenter c₀ x r₀ s) := by
  refine continuous_pi fun i ↦ Continuous.max ?_ (Continuous.min ?_ continuous_const)
  · exact (continuous_const.sub continuous_const).add continuous_id
  · exact (continuous_const.add continuous_const).sub continuous_id

/-- Under `HasHyperplaneNull μ` and `[IsLocallyFiniteMeasure μ]`, the measure of the clamped cube
`closedBall (clampedCubeCenter c₀ x r₀ s) s` varies continuously with `s`. -/
theorem HasHyperplaneNull.continuous_measure_closedBall_clampedCubeCenter
    {ι : Type*} [Fintype ι] [Nonempty ι] {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    (hμ : HasHyperplaneNull μ) (c₀ x : ι → ℝ) (r₀ : ℝ) :
    Continuous (fun s ↦ μ (closedBall (clampedCubeCenter c₀ x r₀ s) s)) :=
  hμ.continuous_measure_closedBall (continuous_clampedCubeCenter c₀ x r₀) continuous_id

section ClampedCubeGeometry

variable {ι : Type*} [Fintype ι]

/-- Every clamped cube of radius `0 ≤ s ≤ r₀` lies inside the ambient cube
`closedBall c₀ r₀`. -/
theorem closedBall_clampedCubeCenter_subset {c₀ x : ι → ℝ} {r₀ s : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r₀) :
    closedBall (clampedCubeCenter c₀ x r₀ s) s ⊆ closedBall c₀ r₀ := by
  intro y hy
  rw [mem_closedBall, dist_pi_le_iff (hs.trans hsr)]
  have hy' : ∀ i, |y i - clampedCubeCenter c₀ x r₀ s i| ≤ s := by
    have h1 := (dist_pi_le_iff hs).1 (mem_closedBall.1 hy)
    simpa [Real.dist_eq] using h1
  intro i
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 : c₀ i - r₀ + s ≤ clampedCubeCenter c₀ x r₀ s i := le_max_left _ _
  have h2 : clampedCubeCenter c₀ x r₀ s i ≤ c₀ i + r₀ - s :=
    max_le (by linarith) (min_le_left _ _)
  have hi := abs_sub_le_iff.1 (hy' i)
  constructor <;> linarith

/-- Inside `closedBall c₀ r₀`, `closedBall c₀ r₀ ∩ closedBall x s` is contained
in the clamped cube `closedBall (clampedCubeCenter c₀ x r₀ s) s`. -/
theorem inter_closedBall_subset_closedBall_clampedCubeCenter {c₀ x : ι → ℝ} {r₀ s : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r₀) :
    closedBall c₀ r₀ ∩ closedBall x s ⊆ closedBall (clampedCubeCenter c₀ x r₀ s) s := by
  intro y ⟨hyQ, hyx⟩
  rw [mem_closedBall, dist_pi_le_iff hs]
  have hyQ' : ∀ i, |y i - c₀ i| ≤ r₀ := by
    have h1 := (dist_pi_le_iff (hs.trans hsr)).1 (mem_closedBall.1 hyQ)
    simpa [Real.dist_eq] using h1
  have hyx' : ∀ i, |y i - x i| ≤ s := by
    have h1 := (dist_pi_le_iff hs).1 (mem_closedBall.1 hyx)
    simpa [Real.dist_eq] using h1
  intro i
  rw [Real.dist_eq, abs_sub_le_iff, clampedCubeCenter_apply]
  have hQ := abs_sub_le_iff.1 (hyQ' i)
  have hx := abs_sub_le_iff.1 (hyx' i)
  rcases le_total (x i) (c₀ i - r₀ + s) with hlo | hlo
  · rw [min_eq_right (by linarith), max_eq_left hlo]
    constructor <;> linarith
  · rcases le_total (x i) (c₀ i + r₀ - s) with hmid | hhi
    · rw [min_eq_right hmid, max_eq_right hlo]
      constructor <;> linarith
    · rw [min_eq_left hhi, max_eq_right (by linarith)]
      constructor <;> linarith

/-- Any point `x ∈ closedBall c₀ r₀` belongs to its clamped cube of radius
`0 ≤ s ≤ r₀`. -/
theorem mem_closedBall_clampedCubeCenter {c₀ x : ι → ℝ} {r₀ s : ℝ}
    (hx : x ∈ closedBall c₀ r₀) (hs : 0 ≤ s) (hsr : s ≤ r₀) :
    x ∈ closedBall (clampedCubeCenter c₀ x r₀ s) s :=
  inter_closedBall_subset_closedBall_clampedCubeCenter hs hsr ⟨hx, mem_closedBall_self hs⟩

/-- When `x ∈ ball c₀ r₀` and `s ≤ r₀ - dist x c₀`, clamping is a no-op:
`clampedCubeCenter c₀ x r₀ s = x`. -/
theorem clampedCubeCenter_eq_self {c₀ x : ι → ℝ} {r₀ s : ℝ}
    (hx : x ∈ ball c₀ r₀) (hs : s ≤ r₀ - dist x c₀) :
    clampedCubeCenter c₀ x r₀ s = x := by
  have hmem : dist x c₀ < r₀ := mem_ball.1 hx
  have hx' : ∀ i, |x i - c₀ i| ≤ dist x c₀ := by
    have h1 := (dist_pi_le_iff (dist_nonneg (x := x) (y := c₀))).1 le_rfl
    simpa [Real.dist_eq] using h1
  ext i
  have hi := abs_sub_le_iff.1 (hx' i)
  rw [clampedCubeCenter_apply, min_eq_right (by linarith), max_eq_right (by linarith)]

end ClampedCubeGeometry

section ClampedBesicovitch

variable {ι : Type*} [Fintype ι]

private lemma clamped_cover_of_type_of_bound {c₀ : ι → ℝ} {r₀ : ℝ}
    (s : (ι → ℝ) → ℝ) (τ : ι → Fin 3)
    {x y : ι → ℝ}
    (hsx : 0 < s x ∧ s x ≤ r₀)
    (hyQ : y ∈ closedBall c₀ r₀)
    (hxτ : ∀ i, (τ i = 0 → x i < c₀ i - r₀ + s x) ∧
      (τ i = 1 → c₀ i - r₀ + s x ≤ x i ∧ x i ≤ c₀ i + r₀ - s x) ∧
      (τ i = 2 → c₀ i + r₀ - s x < x i))
    (hyτ : ∀ i, (τ i = 0 → y i < c₀ i - r₀ + s y) ∧
      (τ i = 1 → c₀ i - r₀ + s y ≤ y i ∧ y i ≤ c₀ i + r₀ - s y) ∧
      (τ i = 2 → c₀ i + r₀ - s y < y i))
    (hsy_le : s y ≤ 2 * s x)
    (hI₁ : ∀ i, τ i = 1 → |y i - x i| < s x) :
    y ∈ closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x) := by
  rw [mem_closedBall, dist_pi_le_iff hsx.1.le]
  have hyQ' : ∀ i, |y i - c₀ i| ≤ r₀ := by
    have h1 := (dist_pi_le_iff (hsx.1.trans_le hsx.2).le).1 (mem_closedBall.1 hyQ)
    simpa [Real.dist_eq] using h1
  intro i
  rw [Real.dist_eq, abs_sub_le_iff, clampedCubeCenter_apply]
  have hyi := abs_sub_le_iff.1 (hyQ' i)
  rcases (by omega : τ i = 0 ∨ τ i = 1 ∨ τ i = 2) with hτi | hτi | hτi
  · have hxm := (hxτ i).1 hτi
    have hym := (hyτ i).1 hτi
    rw [min_eq_right (by linarith), max_eq_left hxm.le]
    constructor <;> linarith
  · have hxm := (hxτ i).2.1 hτi
    have hi := abs_sub_le_iff.1 (hI₁ i hτi).le
    rw [min_eq_right hxm.2, max_eq_right hxm.1]
    exact hi
  · have hxm := (hxτ i).2.2 hτi
    have hym := (hyτ i).2.2 hτi
    rw [min_eq_left hxm.le, max_eq_right (by linarith)]
    constructor <;> linarith

private lemma goodτ_lt_five_fourths {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Besicovitch.goodτ E < 5 / 4 := by
  rw [Besicovitch.goodτ]
  linarith [Besicovitch.goodδ_lt_one E]

private lemma exists_disjoint_clampedCube_covering_type {c₀ : ι → ℝ} {r₀ : ℝ}
    {E : Set (ι → ℝ)} (hE : E ⊆ closedBall c₀ r₀)
    (s : (ι → ℝ) → ℝ) (hs : ∀ x ∈ E, 0 < s x ∧ s x ≤ r₀) (τ : ι → Fin 3) :
    let τOf := fun x : ι → ℝ ↦ fun i : ι ↦
      if x i < c₀ i - r₀ + s x then (0 : Fin 3)
      else if x i ≤ c₀ i + r₀ - s x then 1 else 2
    let Eτ := {x ∈ E | τOf x = τ}
    ∃ S : Fin (5 ^ Fintype.card ι) → Set (ι → ℝ),
      (∀ m, S m ⊆ Eτ) ∧
      (∀ m, (S m).PairwiseDisjoint
        fun x ↦ closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x)) ∧
      Eτ ⊆ ⋃ m, ⋃ x ∈ S m, closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x) := by
  classical
  intro τOf Eτ
  have hτ_spec : ∀ x, ∀ i, (τOf x i = 0 → x i < c₀ i - r₀ + s x) ∧
      (τOf x i = 1 → c₀ i - r₀ + s x ≤ x i ∧ x i ≤ c₀ i + r₀ - s x) ∧
      (τOf x i = 2 → c₀ i + r₀ - s x < x i) := by
    intro x i
    dsimp [τOf]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ h1, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ ⟨not_lt.1 h1, h2⟩, fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ ↦ not_le.1 h2⟩
  rcases eq_empty_or_nonempty Eτ with hEτ | hEτ
  · refine ⟨fun _ ↦ ∅, fun _ ↦ by simp [hEτ],
      fun _ ↦ pairwiseDisjoint_empty, by simp [hEτ]⟩
  have : Nonempty Eτ := hEτ.to_subtype
  let I₁ := {i : ι // τ i = 1}
  rcases isEmpty_or_nonempty I₁ with hI₁ | hI₁
  · have hbd : BddAbove (range fun x : Eτ ↦ s x.1) := ⟨r₀, by
      rintro _ ⟨x, rfl⟩; exact (hs x.1 x.2.1).2⟩
    let M : ℝ := ⨆ x : Eτ, s x.1
    obtain ⟨x₀⟩ := ‹Nonempty Eτ›
    have hMpos : 0 < M := lt_of_lt_of_le (hs x₀.1 x₀.2.1).1 (le_ciSup hbd x₀)
    obtain ⟨x₁, hx₁⟩ := exists_lt_of_lt_ciSup (by linarith : 4 / 5 * M < M)
    refine ⟨fun m ↦ if m.1 = 0 then {x₁.1} else ∅, ?_, ?_, ?_⟩
    · intro m; dsimp only
      split_ifs with hm
      · exact singleton_subset_iff.2 x₁.2
      · exact empty_subset _
    · intro m; dsimp only
      split_ifs with hm
      · exact pairwiseDisjoint_singleton _ _
      · exact pairwiseDisjoint_empty
    · intro y hy
      have hsy_le : s y ≤ 2 * s x₁.1 := by
        have hyM : s y ≤ M := le_ciSup hbd ⟨y, hy⟩
        linarith
      refine mem_iUnion.2
        ⟨⟨0, pow_pos (by norm_num) _⟩, mem_iUnion₂.2 ⟨x₁.1, by simp, ?_⟩⟩
      refine clamped_cover_of_type_of_bound s τ (hs x₁.1 x₁.2.1)
        (hE hy.1) ?_ ?_ hsy_le fun i hi ↦ ?_
      · simpa [x₁.2.2] using hτ_spec x₁.1
      · simpa [hy.2] using hτ_spec y
      · exact (hI₁.false ⟨i, hi⟩).elim
  · let p : Besicovitch.TauPackage Eτ (I₁ → ℝ) :=
      { c := fun x i ↦ x.1 i.1
        r := fun x ↦ s x.1
        rpos := fun x ↦ (hs x.1 x.2.1).1
        r_bound := r₀
        r_le := fun x ↦ (hs x.1 x.2.1).2
        τ := Besicovitch.goodτ (I₁ → ℝ)
        one_lt_tau := Besicovitch.one_lt_goodτ (I₁ → ℝ) }
    have hN : IsEmpty (Besicovitch.SatelliteConfig (I₁ → ℝ)
        (Besicovitch.multiplicity (I₁ → ℝ)) (Besicovitch.goodτ (I₁ → ℝ))) :=
      Besicovitch.isEmpty_satelliteConfig_multiplicity (I₁ → ℝ)
    have hmult : Besicovitch.multiplicity (I₁ → ℝ) ≤ 5 ^ Fintype.card ι := by
      refine (Besicovitch.multiplicity_le (E := I₁ → ℝ)).trans ?_
      rw [Module.finrank_pi]
      exact Nat.pow_le_pow_right (by norm_num) (Fintype.card_subtype_le _)
    let S : Fin (5 ^ Fintype.card ι) → Set (ι → ℝ) := fun m ↦
      Subtype.val '' ⋃ (j : Ordinal) (_ : j < p.lastStep) (_ : p.color j = m.1), {p.index j}
    have hdisj_lt : ∀ {jx jy : Ordinal}, jx < jy → jy < p.lastStep →
        p.color jx = p.color jy →
        Disjoint (closedBall (p.c (p.index jx)) (p.r (p.index jx)))
          (closedBall (p.c (p.index jy)) (p.r (p.index jy))) := by
      intro jx jy jxy jy_lt hcol_eq
      let A : Set ℕ := ⋃ (j : {j // j < jy})
        (_ : (closedBall (p.c (p.index j)) (p.r (p.index j)) ∩
          closedBall (p.c (p.index jy)) (p.r (p.index jy))).Nonempty), {p.color j}
      have hcol : p.color jy = sInf (univ \ A) := by rw [Besicovitch.TauPackage.color.eq_1]
      have hmem : p.color jy ∈ univ \ A := by
        rw [hcol]
        apply csInf_mem
        refine ⟨Besicovitch.multiplicity (I₁ → ℝ), ⟨mem_univ _, ?_⟩⟩
        simp only [A, mem_iUnion, mem_singleton_iff, exists_prop, not_exists, not_and,
          Subtype.exists]
        intro k hk _
        exact (p.color_lt (hk.trans jy_lt) hN).ne'
      simp only [A, Set.mem_sdiff, mem_univ, mem_iUnion, mem_singleton_iff, exists_prop,
        not_exists, not_and, true_and, Subtype.exists] at hmem
      have hnot := hmem jx jxy
      contrapose! hnot
      simpa [hcol_eq, not_disjoint_iff_nonempty_inter] using hnot
    refine ⟨S, ?_, ?_, ?_⟩
    · intro m x hx
      obtain ⟨⟨x', hx'⟩, _, rfl⟩ := hx
      exact hx'
    · intro m x hx y hy hxy
      obtain ⟨x', hx'mem, rfl⟩ := hx
      obtain ⟨y', hy'mem, rfl⟩ := hy
      have hx'y' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
      obtain ⟨jx, jx_lt, jxm, rfl⟩ :
          ∃ jx : Ordinal, jx < p.lastStep ∧ p.color jx = m.1 ∧ x' = p.index jx := by
        simpa only [mem_iUnion, mem_singleton_iff, exists_prop] using hx'mem
      obtain ⟨jy, jy_lt, jym, rfl⟩ :
          ∃ jy : Ordinal, jy < p.lastStep ∧ p.color jy = m.1 ∧ y' = p.index jy := by
        simpa only [mem_iUnion, mem_singleton_iff, exists_prop] using hy'mem
      have hdisj_I1 : Disjoint (closedBall (p.c (p.index jx)) (p.r (p.index jx)))
          (closedBall (p.c (p.index jy)) (p.r (p.index jy))) := by
        rcases lt_trichotomy jx jy with hlt | rfl | hgt
        · exact hdisj_lt hlt jy_lt (jxm.trans jym.symm)
        · exact (hx'y' rfl).elim
        · exact (hdisj_lt hgt jx_lt (jym.trans jxm.symm)).symm
      have h_in_I1 : ∀ (j : Ordinal) {z : ι → ℝ},
          z ∈ closedBall (clampedCubeCenter c₀ (p.index j).1 r₀ (s (p.index j).1))
            (s (p.index j).1) →
          (fun i : I₁ ↦ z i.1) ∈ closedBall (p.c (p.index j)) (p.r (p.index j)) := by
        intro j z hz
        rw [mem_closedBall, dist_pi_le_iff (p.rpos _).le]
        have hz' := (dist_pi_le_iff (p.rpos _).le).1 (mem_closedBall.1 hz)
        intro i
        have hci := (hτ_spec (p.index j).1 i.1).2.1 ((congrFun (p.index j).2.2 i.1).trans i.2)
        have hcenter : clampedCubeCenter c₀ (p.index j).1 r₀ (s (p.index j).1) i.1 =
            (p.index j).1 i.1 := by
          rw [clampedCubeCenter_apply, min_eq_right hci.2, max_eq_right hci.1]
        have hzi := hz' i.1
        rw [hcenter] at hzi
        exact hzi
      rw [Function.onFun, Set.disjoint_iff]
      intro z ⟨hz1, hz2⟩
      exact Set.disjoint_iff.1 hdisj_I1 ⟨h_in_I1 jx hz1, h_in_I1 jy hz2⟩
    · intro y hy
      let y' : Eτ := ⟨y, hy⟩
      have hcov := p.mem_iUnionUpTo_lastStep y'
      simp only [Besicovitch.TauPackage.iUnionUpTo, mem_iUnion, Subtype.exists] at hcov
      let J : Set Ordinal := {j | j < p.lastStep ∧
        p.c y' ∈ ball (p.c (p.index j)) (p.r (p.index j))}
      have hJne : J.Nonempty := by
        obtain ⟨j, hj1, hj2⟩ := hcov
        exact ⟨j, hj1, hj2⟩
      let j₀ : Ordinal := sInf J
      have hj₀ : j₀ ∈ J := csInf_mem hJne
      have hy_not_upTo : p.c y' ∉ p.iUnionUpTo j₀ := by
        simp only [Besicovitch.TauPackage.iUnionUpTo, mem_iUnion, Subtype.exists, not_exists]
        intro k hk hmem
        have hkJ : k ∈ J := ⟨hk.trans hj₀.1, hmem⟩
        exact (not_le_of_gt hk) (csInf_le (OrderBot.bddBelow J) hkJ)
      have hj₀_spec : p.c (p.index j₀) ∉ p.iUnionUpTo j₀ ∧
          p.R j₀ ≤ p.τ * p.r (p.index j₀) := by
        have hind : p.index j₀ = Classical.epsilon fun b : Eτ ↦
            p.c b ∉ p.iUnionUpTo j₀ ∧ p.R j₀ ≤ p.τ * p.r b := by
          rw [Besicovitch.TauPackage.index.eq_1]; rfl
        rw [hind]
        have hex : ∃ b : Eτ, p.c b ∉ p.iUnionUpTo j₀ ∧ p.R j₀ ≤ p.τ * p.r b := by
          simpa only [not_exists, exists_prop, not_and, not_lt, not_le, mem_ofPred_eq,
            not_forall] using notMem_of_lt_csInf hj₀.1 (OrderBot.bddBelow _)
        exact Classical.epsilon_spec hex
      have hry_le_R : p.r y' ≤ p.R j₀ := by
        refine le_ciSup (f := fun b : {b : Eτ // p.c b ∉ p.iUnionUpTo j₀} ↦ p.r b) ?_
          ⟨y', hy_not_upTo⟩
        exact ⟨p.r_bound, by rintro _ ⟨b, rfl⟩; exact p.r_le b.1⟩
      have hsy_le : s y ≤ 2 * s (p.index j₀).1 := by
        have h1 : p.r y' ≤ p.τ * p.r (p.index j₀) := hry_le_R.trans hj₀_spec.2
        have h2 : p.τ ≤ 2 := (goodτ_lt_five_fourths (E := I₁ → ℝ)).le.trans (by norm_num)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (p.rpos _).le)
      have hcol_lt : p.color j₀ < 5 ^ Fintype.card ι :=
        (p.color_lt hj₀.1 hN).trans_le hmult
      let m₀ : Fin (5 ^ Fintype.card ι) := ⟨p.color j₀, hcol_lt⟩
      refine mem_iUnion.2 ⟨m₀, mem_iUnion₂.2 ⟨(p.index j₀).1, ?_, ?_⟩⟩
      · refine ⟨p.index j₀, ?_, rfl⟩
        simp only [mem_iUnion, mem_singleton_iff, exists_prop]
        exact ⟨j₀, hj₀.1, rfl, rfl⟩
      · refine clamped_cover_of_type_of_bound s τ (hs _ (p.index j₀).2.1)
          (hE hy.1) ?_ ?_ hsy_le fun i hi ↦ ?_
        · simpa [(p.index j₀).2.2] using hτ_spec (p.index j₀).1
        · simpa [hy.2] using hτ_spec y
        · have hball := (dist_pi_lt_iff (p.rpos _)).1 (mem_ball.1 hj₀.2)
          simpa [p, Real.dist_eq] using hball ⟨i, hi⟩

/-- **Clamped-cube Besicovitch covering theorem inside a fixed cube `Q₀ = closedBall c₀ r₀`.**
Any subset `E ⊆ closedBall c₀ r₀` equipped with radii `s : (ι → ℝ) → ℝ` satisfying
`0 < s x ≤ r₀` on `E` is covered by at most `15 ^ Fintype.card ι` countable pairwise-disjoint
subfamilies of clamped cubes `closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x) ⊆ Q₀`. -/
theorem exists_disjoint_clampedCube_covering {c₀ : ι → ℝ} {r₀ : ℝ}
    {E : Set (ι → ℝ)} (hE : E ⊆ closedBall c₀ r₀)
    (s : (ι → ℝ) → ℝ) (hs : ∀ x ∈ E, 0 < s x ∧ s x ≤ r₀) :
    ∃ S : Fin (15 ^ Fintype.card ι) → Set (ι → ℝ),
      (∀ k, S k ⊆ E) ∧
      (∀ k, (S k).Countable) ∧
      (∀ k, (S k).PairwiseDisjoint
        fun x ↦ closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x)) ∧
      E ⊆ ⋃ k, ⋃ x ∈ S k, closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x) := by
  classical
  let τOf : (ι → ℝ) → (ι → Fin 3) := fun x i ↦
    if x i < c₀ i - r₀ + s x then 0
    else if x i ≤ c₀ i + r₀ - s x then 1 else 2
  have hcov : ∀ τ : ι → Fin 3, ∃ Sτ : Fin (5 ^ Fintype.card ι) → Set (ι → ℝ),
      (∀ m, Sτ m ⊆ {x ∈ E | τOf x = τ}) ∧
      (∀ m, (Sτ m).PairwiseDisjoint
        fun x ↦ closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x)) ∧
      {x ∈ E | τOf x = τ} ⊆
        ⋃ m, ⋃ x ∈ Sτ m, closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x) :=
    fun τ ↦ exists_disjoint_clampedCube_covering_type hE s hs τ
  choose Sτ hSτ_sub hSτ_disj hSτ_cov using hcov
  have hcard :
      Fintype.card ((ι → Fin 3) × Fin (5 ^ Fintype.card ι)) = 15 ^ Fintype.card ι := by
    simp [Fintype.card_prod, Fintype.card_fin, ← mul_pow]
  let e : Fin (15 ^ Fintype.card ι) ≃ (ι → Fin 3) × Fin (5 ^ Fintype.card ι) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let S : Fin (15 ^ Fintype.card ι) → Set (ι → ℝ) := fun k ↦ Sτ (e k).1 (e k).2
  have hS_sub : ∀ k, S k ⊆ E := fun k x hx ↦ (hSτ_sub (e k).1 (e k).2 hx).1
  have hS_disj : ∀ k,
      (S k).PairwiseDisjoint fun x ↦ closedBall (clampedCubeCenter c₀ x r₀ (s x)) (s x) :=
    fun k ↦ hSτ_disj (e k).1 (e k).2
  have hS_cnt : ∀ k, (S k).Countable := fun k ↦
    (hS_disj k).countable_of_nonempty_interior fun x hx ↦
      (nonempty_ball.2 (hs x (hS_sub k hx)).1).mono ball_subset_interior_closedBall
  refine ⟨S, hS_sub, hS_cnt, hS_disj, fun x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hSτ_cov (τOf x) ⟨hx, rfl⟩)
  obtain ⟨y, hym, hyx⟩ := mem_iUnion₂.1 hm
  refine mem_iUnion.2 ⟨e.symm (τOf x, m), mem_iUnion₂.2 ⟨y, ?_, hyx⟩⟩
  simpa [S] using hym

end ClampedBesicovitch

end ClampedCube

/-! ### 3. The Non-Doubling John–Nirenberg Inequality (`[MMNO00, Thm 1]`) -/

section NonDoublingJohnNirenberg

section BallAverages

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Under `HasHyperplaneNull μ`, the Bochner average on `closedBall c r` equals that on
`ball c r`. -/
theorem HasHyperplaneNull.setAverage_closedBall_eq_ball {μ : Measure (ι → ℝ)}
    (hμ : HasHyperplaneNull μ) (f : (ι → ℝ) → E) (c : ι → ℝ) (r : ℝ) :
    (⨍ y in closedBall c r, f y ∂μ) = ⨍ y in ball c r, f y ∂μ := by
  rw [setAverage_eq, setAverage_eq, Measure.restrict_congr_set (hμ.closedBall_ae_eq_ball c r),
    measureReal_def, measureReal_def, hμ.measure_closedBall_eq_ball]

/-- Under `HasHyperplaneNull μ`, the extended Lebesgue average on `closedBall c r` equals that on
`ball c r`. -/
theorem HasHyperplaneNull.setLAverage_closedBall_eq_ball {μ : Measure (ι → ℝ)}
    (hμ : HasHyperplaneNull μ) (g : (ι → ℝ) → ℝ≥0∞) (c : ι → ℝ) (r : ℝ) :
    (⨍⁻ y in closedBall c r, g y ∂μ) = ⨍⁻ y in ball c r, g y ∂μ := by
  rw [Measure.restrict_congr_set (hμ.closedBall_ae_eq_ball c r)]

/-- Under `HasHyperplaneNull μ`, the mean oscillation on `closedBall c r` equals that on
`ball c r`. -/
theorem HasHyperplaneNull.setLAverage_enorm_sub_setAverage_closedBall_eq_ball
    {μ : Measure (ι → ℝ)} (hμ : HasHyperplaneNull μ)
    (f : (ι → ℝ) → E) (c : ι → ℝ) (r : ℝ) :
    (⨍⁻ y in closedBall c r, ‖f y - ⨍ z in closedBall c r, f z ∂μ‖ₑ ∂μ) =
      ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ := by
  rw [hμ.setAverage_closedBall_eq_ball, hμ.setLAverage_closedBall_eq_ball]

/-- A bound on `TauCeti.bmoSeminorm f μ` immediately bounds mean oscillations on all closed cubes
`closedBall c r` under `HasHyperplaneNull μ`. -/
theorem HasHyperplaneNull.setLAverage_enorm_sub_setAverage_closedBall_le_of_bmoSeminorm
    {μ : Measure (ι → ℝ)} (hμ : HasHyperplaneNull μ) (f : (ι → ℝ) → E)
    (c : ι → ℝ) (r : ℝ) :
    ⨍⁻ y in closedBall c r, ‖f y - ⨍ z in closedBall c r, f z ∂μ‖ₑ ∂μ ≤
      TauCeti.bmoSeminorm f μ := by
  rw [hμ.setLAverage_enorm_sub_setAverage_closedBall_eq_ball]
  exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r

private lemma ball_subset_ball_of_closedBall_subset_closedBall
    {c₀ c : ι → ℝ} {r₀ s : ℝ} (hs : 0 < s)
    (hsub : closedBall c s ⊆ closedBall c₀ r₀) :
    ball c s ⊆ ball c₀ r₀ := by
  classical
  have hcc : ∀ i, |c i - c₀ i| + s ≤ r₀ := fun i ↦ by
    let δ : ℝ := if c i ≤ c₀ i then -s else s
    let z := Function.update c i (c i + δ)
    have hz : z ∈ closedBall c s := by
      rw [mem_closedBall, dist_pi_le_iff hs.le]
      intro j
      by_cases hji : j = i
      · subst hji; dsimp [δ, z]; simp only [Function.update_self, Real.dist_eq, add_sub_cancel_left]
        split_ifs <;> simp [abs_of_pos hs]
      · simp [z, hji, hs.le]
    have hz0 : |z i - c₀ i| ≤ r₀ := by
      simpa [Real.dist_eq] using (dist_le_pi_dist z c₀ i).trans (mem_closedBall.1 (hsub hz))
    have hz0' := abs_sub_le_iff.1 hz0
    dsimp [δ, z] at hz0'
    simp only [Function.update_self] at hz0'
    split_ifs at hz0' with hci
    · rw [abs_of_nonpos (sub_nonpos.2 hci)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.2 (le_of_not_ge hci))]; linarith
  have hr₀ : 0 < r₀ := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    linarith [abs_nonneg (c i₀ - c₀ i₀), hcc i₀]
  intro y hy
  rw [mem_ball, dist_pi_lt_iff hr₀]
  intro i
  have hyi : |y i - c i| < s := by
    simpa [Real.dist_eq] using (dist_le_pi_dist y c i).trans_lt (mem_ball.1 hy)
  rw [Real.dist_eq]
  linarith [abs_sub_le (y i) (c i) (c₀ i), hcc i]

end BallAverages

section StoppingAndDecay

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

omit [Fintype ι] [Nonempty ι] [NormedSpace ℝ E] [CompleteSpace E] in
private lemma setLIntegral_enorm_eq_ofReal_setIntegral
    {μ : Measure (ι → ℝ)} {S : Set (ι → ℝ)} {g : (ι → ℝ) → E}
    (hg : IntegrableOn (fun y ↦ ‖g y‖) S μ) :
    ∫⁻ y in S, ‖g y‖ₑ ∂μ = ENNReal.ofReal (∫ y in S, ‖g y‖ ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_congr fun y ↦ by simp [ofReal_norm]

omit [CompleteSpace E] in
private lemma continuousOn_setAverage_clampedCube
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    {c₀ x : ι → ℝ} {r₀ : ℝ} {g : (ι → ℝ) → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hg : IntegrableOn g (closedBall c₀ r₀) μ)
    (hpos : ∀ s ∈ Ioc 0 r₀, 0 < μ (closedBall (clampedCubeCenter c₀ x r₀ s) s)) :
    ContinuousOn (fun s ↦ ⨍ y in closedBall (clampedCubeCenter c₀ x r₀ s) s, g y ∂μ)
      (Ioc 0 r₀) := by
  let Q : ℝ → Set (ι → ℝ) := fun s ↦ closedBall (clampedCubeCenter c₀ x r₀ s) s
  have hc_cont : Continuous (fun s ↦ clampedCubeCenter c₀ x r₀ s) :=
    continuous_clampedCubeCenter c₀ x r₀
  have hint_cont : ContinuousOn (fun s ↦ ∫ y in Q s, g y ∂μ) (Ioc 0 r₀) := by
    have heq_int : (fun s ↦ ∫ y in Q s, g y ∂μ) =
        fun s ↦ ∫ y, (Q s).indicator g y ∂μ :=
      funext fun s ↦ (integral_indicator measurableSet_closedBall).symm
    rw [heq_int]
    intro s₀ hs₀
    let bound : (ι → ℝ) → ℝ := (closedBall c₀ r₀).indicator g
    have h_meas : ∀ᶠ s in 𝓝[Ioc 0 r₀] s₀,
        AEStronglyMeasurable ((Q s).indicator g) μ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hsub : Q s ⊆ closedBall c₀ r₀ := closedBall_clampedCubeCenter_subset hs.1.le hs.2
      have heq : (Q s).indicator g = (Q s).indicator ((closedBall c₀ r₀).indicator g) := by
        ext y; by_cases hy : y ∈ Q s <;> simp [hy, fun h ↦ hsub h]
      rw [heq]
      exact (hg.integrable_indicator measurableSet_closedBall).1.indicator
        measurableSet_closedBall
    have h_bound : ∀ᶠ s in 𝓝[Ioc 0 r₀] s₀,
        ∀ᵐ y ∂μ, ‖(Q s).indicator g y‖ ≤ bound y := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine Eventually.of_forall fun y ↦ ?_
      have hsub : Q s ⊆ closedBall c₀ r₀ := closedBall_clampedCubeCenter_subset hs.1.le hs.2
      by_cases hy : y ∈ Q s
      · simp [bound, hy, hsub hy, Real.norm_of_nonneg (hg_nn y)]
      · by_cases hy0 : y ∈ closedBall c₀ r₀
        · simp [bound, hy, hy0, hg_nn y]
        · simp [bound, hy, hy0]
    have h_int : Integrable bound μ := hg.integrable_indicator measurableSet_closedBall
    have h_lim : ∀ᵐ y ∂μ, Tendsto (fun s ↦ (Q s).indicator g y) (𝓝[Ioc 0 r₀] s₀)
        (𝓝 ((Q s₀).indicator g y)) := by
      filter_upwards [ae_eventually_mem_closedBall_iff hμ hc_cont.continuousAt continuousAt_id]
        with y hy
      refine tendsto_const_nhds.congr' (nhdsWithin_le_nhds ?_)
      filter_upwards [hy] with s hs
      dsimp only [id_eq] at hs
      by_cases hy0 : y ∈ Q s₀
      · simp [Q, hy0, hs.2 hy0]
      · simp [Q, hy0, mt hs.1 hy0]
    exact tendsto_integral_filter_of_dominated_convergence bound h_meas h_bound h_int h_lim
  have hmeas_cont : Continuous (fun s ↦ (μ (Q s)).toReal) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    have hcont : ContinuousAt (fun s ↦ μ (Q s)) s₀ :=
      (hμ.continuous_measure_closedBall_clampedCubeCenter c₀ x r₀).continuousAt (x := s₀)
    exact (ENNReal.continuousAt_toReal measure_closedBall_lt_top.ne).tendsto.comp hcont.tendsto
  have hdiv : ∀ s ∈ Ioc 0 r₀,
      (⨍ y in Q s, g y ∂μ) = (μ (Q s)).toReal⁻¹ * ∫ y in Q s, g y ∂μ := fun s _ ↦ by
    rw [setAverage_eq, smul_eq_mul, measureReal_def]
  refine ContinuousOn.congr (ContinuousOn.mul ?_ hint_cont) hdiv
  exact (hmeas_cont.continuousOn.inv₀ fun s hs ↦
    (ENNReal.toReal_pos (hpos s hs).ne' measure_closedBall_lt_top.ne).ne')

omit [CompleteSpace E] in
private lemma ae_clampedCube_diff_props
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    {c₀ : ι → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {f : (ι → ℝ) → E} (hf : IntegrableOn f (closedBall c₀ r₀) μ) :
    let Q₀ := closedBall c₀ r₀
    let f₀ := ⨍ y in Q₀, f y ∂μ
    ∀ᵐ x ∂μ.restrict Q₀,
      x ∈ ball c₀ r₀ ∧
      (∀ s ∈ Ioc 0 r₀, 0 < μ (closedBall (clampedCubeCenter c₀ x r₀ s) s)) ∧
      Tendsto (fun s ↦ ⨍ y in closedBall (clampedCubeCenter c₀ x r₀ s) s,
        ‖f y - f₀‖ ∂μ) (𝓝[>] 0) (𝓝 ‖f x - f₀‖) := by
  intro Q₀ f₀
  have hsub_ae : μ.restrict Q₀ = μ.restrict (ball c₀ r₀) :=
    Measure.restrict_congr_set (hμ.closedBall_ae_eq_ball c₀ r₀)
  have hball_mem : ∀ᵐ x ∂μ.restrict Q₀, x ∈ ball c₀ r₀ := by
    rw [hsub_ae]; exact ae_restrict_mem measurableSet_ball
  have hsupp : ∀ᵐ x ∂μ.restrict Q₀, x ∈ (μ.restrict Q₀).support :=
    Measure.support_mem_ae
  let g : (ι → ℝ) → ℝ≥0∞ := fun y ↦ ‖f y - f₀‖ₑ
  let ρ : Measure (ι → ℝ) := μ.withDensity (Q₀.indicator g)
  have hf_sub : IntegrableOn (fun y ↦ f y - f₀) Q₀ μ :=
    hf.sub (integrableOn_const measure_closedBall_lt_top.ne)
  have hρ_fin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator measurableSet_closedBall]
    exact hf_sub.2
  have hg_meas : AEMeasurable (Q₀.indicator g) μ :=
    (aemeasurable_indicator_iff measurableSet_closedBall).2 hf_sub.1.eNorm
  have hrn_eq : ρ.rnDeriv μ =ᵐ[μ] Q₀.indicator g := Measure.rnDeriv_withDensity₀ μ hg_meas
  have hrn_tendsto : ∀ᵐ x ∂μ.restrict Q₀,
      Tendsto (fun s ↦ ρ (closedBall x s) / μ (closedBall x s)) (𝓝[>] 0)
        (𝓝 (ρ.rnDeriv μ x)) :=
    ae_restrict_of_ae (Besicovitch.ae_tendsto_rnDeriv ρ μ)
  have hrn_val : ∀ᵐ x ∂μ.restrict Q₀, ρ.rnDeriv μ x = ‖f x - f₀‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hrn_eq]
      with x hx hxe
    simpa [g, hx] using hxe
  filter_upwards [hball_mem, hsupp, hrn_tendsto, hrn_val] with x hxb hxsupp ht_rn hval
  refine ⟨hxb, ?_, ?_⟩
  · intro s hs
    have hball_pos : 0 < (μ.restrict Q₀) (ball x s) :=
      (Measure.mem_support_iff_forall x).1 hxsupp _ (ball_mem_nhds x hs.1)
    rw [Measure.restrict_apply measurableSet_ball] at hball_pos
    refine hball_pos.trans_le (measure_mono ?_)
    exact (inter_subset_inter_left _ ball_subset_closedBall).trans
      (by rw [inter_comm]; exact inter_closedBall_subset_closedBall_clampedCubeCenter hs.1.le hs.2)
  · have hδ : 0 < min r₀ (r₀ - dist x c₀) := lt_min hr₀ (sub_pos.2 (mem_ball.1 hxb))
    have htoReal :
        Tendsto (fun s ↦ (ρ (closedBall x s)).toReal / (μ (closedBall x s)).toReal)
          (𝓝[>] 0) (𝓝 ‖f x - f₀‖) := by
      rw [hval] at ht_rn
      simpa [Function.comp_def, ENNReal.toReal_div] using
        (ENNReal.continuousAt_toReal eNorm_ne_top).tendsto.comp ht_rn
    refine htoReal.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    have hs0 : 0 < s := hs.1
    have hsr0 : s ≤ r₀ := hs.2.le.trans (min_le_left _ _)
    have hsd : s ≤ r₀ - dist x c₀ := hs.2.le.trans (min_le_right _ _)
    have hcenter : clampedCubeCenter c₀ x r₀ s = x := clampedCubeCenter_eq_self hxb hsd
    have hsubQ : closedBall x s ⊆ Q₀ := by
      rw [← hcenter]
      exact closedBall_clampedCubeCenter_subset hs0.le hsr0
    have hρ_val : ρ (closedBall x s) =
        ENNReal.ofReal (∫ y in closedBall x s, ‖f y - f₀‖ ∂μ) := by
      have hcongr : ∫⁻ y in closedBall x s, Q₀.indicator g y ∂μ =
          ∫⁻ y in closedBall x s, ‖f y - f₀‖ₑ ∂μ :=
        setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦ by simp [g, hsubQ hy]
      rw [withDensity_apply _ measurableSet_closedBall, hcongr]
      exact setLIntegral_enorm_eq_ofReal_setIntegral (hf_sub.mono_set hsubQ).norm
    rw [hcenter, hρ_val, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      div_eq_inv_mul, setAverage_eq, smul_eq_mul, measureReal_def]

/-- **MMNO00 Stopping Step at height `2 * 15 ^ Fintype.card ι * M`.**
Given `f` integrable on `Q₀ = closedBall c₀ r₀` (`0 < μ Q₀ < ∞`) with mean oscillation at
most `M` on every closed cube `closedBall c s ⊆ Q₀` (`s > 0`), there exists a countable
collection `S` of pairs `(c, s)` with `0 < s ≤ r₀`, `closedBall c s ⊆ Q₀`,
`0 < μ (closedBall c s)`,
`‖(⨍ y in closedBall c s, f y ∂μ) - ⨍ y in Q₀, f y ∂μ‖ ≤ 2 * 15 ^ Fintype.card ι * M`,
`∑' p : S, μ (closedBall p.1.1 p.1.2) ≤ (1 / 2) * μ Q₀`, and
`μ ({x ∈ Q₀ | 2 * 15^n * M < ‖f x - f_{Q₀}‖} \ ⋃ p ∈ S, closedBall p.1 p.2) = 0`. -/
theorem exists_clampedCube_stopping_step
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    {c₀ : ι → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hQ₀_pos : 0 < μ (closedBall c₀ r₀)) (hQ₀_top : μ (closedBall c₀ r₀) < ∞)
    {f : (ι → ℝ) → E} (hf : IntegrableOn f (closedBall c₀ r₀) μ)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ c s, 0 < s → closedBall c s ⊆ closedBall c₀ r₀ →
      ⨍⁻ y in closedBall c s,
        ‖f y - ⨍ z in closedBall c s, f z ∂μ‖ₑ ∂μ ≤ ENNReal.ofReal M) :
    ∃ S : Set ((ι → ℝ) × ℝ),
      S.Countable ∧
      (∀ p ∈ S, 0 < p.2 ∧ p.2 ≤ r₀ ∧ closedBall p.1 p.2 ⊆ closedBall c₀ r₀ ∧
        0 < μ (closedBall p.1 p.2) ∧
        ‖(⨍ y in closedBall p.1 p.2, f y ∂μ) -
          ⨍ y in closedBall c₀ r₀, f y ∂μ‖ ≤ 2 * (15 ^ Fintype.card ι : ℝ) * M) ∧
      (∑' p : S, μ (closedBall p.1.1 p.1.2)) ≤
        (1 / 2 : ℝ≥0∞) * μ (closedBall c₀ r₀) ∧
      μ ({x ∈ closedBall c₀ r₀ | 2 * (15 ^ Fintype.card ι : ℝ) * M <
          ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} \
        ⋃ p ∈ S, closedBall p.1 p.2) = 0 := by
  classical
  set Q₀ := closedBall c₀ r₀
  set f₀ := ⨍ y in Q₀, f y ∂μ
  set B : ℝ := 15 ^ Fintype.card ι
  have hB_ge : (1 : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast Nat.one_le_pow (Fintype.card ι) 15 (by norm_num)
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · refine ⟨∅, countable_empty, fun _ hp ↦ hp.elim, by simp, ?_⟩
    simp only [mul_zero, mem_empty_iff_false, iUnion_false, iUnion_empty, sdiff_empty]
    have h0 : ⨍⁻ y in Q₀, ‖f y - f₀‖ₑ ∂μ = 0 :=
      le_antisymm (by simpa using hM c₀ r₀ hr₀ subset_rfl) zero_le
    have hmeas0 : AEMeasurable (fun y ↦ ‖f y - f₀‖ₑ) (μ.restrict Q₀) :=
      (hf.sub (integrableOn_const hQ₀_top.ne)).1.eNorm
    rw [setLAverage_eq, ENNReal.div_eq_zero_iff, or_iff_left hQ₀_top.ne,
      lintegral_eq_zero_iff' hmeas0, Filter.EventuallyEq,
      ae_restrict_iff' measurableSet_closedBall] at h0
    have h0' : ∀ᵐ x ∂μ, x ∈ Q₀ → ‖f x - f₀‖ = 0 := by
      filter_upwards [h0] with x hx hxQ
      simpa using hx hxQ
    have hnull : μ {x | ¬(x ∈ Q₀ → ‖f x - f₀‖ = 0)} = 0 := ae_iff.1 h0'
    exact measure_mono_null (t := {x | ¬(x ∈ Q₀ → ‖f x - f₀‖ = 0)})
      (fun x ⟨hx1, hx2⟩ h ↦ hx2.ne' (h hx1)) hnull
  let lam : ℝ := 2 * B * M
  have hlam_pos : 0 < lam := by positivity
  have hf_sub : IntegrableOn (fun y ↦ f y - f₀) Q₀ μ :=
    hf.sub (integrableOn_const hQ₀_top.ne)
  have hg_int : IntegrableOn (fun y ↦ ‖f y - f₀‖) Q₀ μ := hf_sub.norm
  have havg_Q₀ : (⨍ y in Q₀, ‖f y - f₀‖ ∂μ) ≤ M := by
    have h1 := hM c₀ r₀ hr₀ subset_rfl
    rw [setLAverage_eq, setLIntegral_enorm_eq_ofReal_setIntegral hg_int] at h1
    have hdiv : ENNReal.ofReal (⨍ y in Q₀, ‖f y - f₀‖ ∂μ) =
        ENNReal.ofReal (∫ y in Q₀, ‖f y - f₀‖ ∂μ) / μ Q₀ := by
      rw [setAverage_eq, smul_eq_mul, measureReal_def,
        ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hQ₀_pos.ne' hQ₀_top.ne),
        ENNReal.ofReal_toReal hQ₀_top.ne, div_eq_mul_inv, mul_comm]
    rw [← hdiv] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hM_nn).1 h1
  let Q : (ι → ℝ) → ℝ → Set (ι → ℝ) :=
    fun x s ↦ closedBall (clampedCubeCenter c₀ x r₀ s) s
  let Good : Set (ι → ℝ) := {x ∈ Q₀ |
    x ∈ ball c₀ r₀ ∧
    (∀ s ∈ Ioc 0 r₀, 0 < μ (Q x s)) ∧
    Tendsto (fun s ↦ ⨍ y in Q x s, ‖f y - f₀‖ ∂μ) (𝓝[>] 0) (𝓝 ‖f x - f₀‖)}
  have hGood_ae : ∀ᵐ x ∂μ.restrict Q₀, x ∈ Good := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_clampedCube_diff_props hμ hr₀ hf] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  let E_bad : Set (ι → ℝ) := {x ∈ Good | lam < ‖f x - f₀‖}
  have hE_sub : E_bad ⊆ Q₀ := fun x hx ↦ hx.1.1
  have hs_ex : ∀ x ∈ E_bad, ∃ s ∈ Ioc 0 r₀, ⨍ y in Q x s, ‖f y - f₀‖ ∂μ = lam := by
    intro x hx
    obtain ⟨s₁, hs₁_gt, hs₁_mem⟩ :=
      (hx.1.2.2.2.eventually (Ioi_mem_nhds hx.2) |>.and (Ioo_mem_nhdsGT hr₀)).exists
    have hcont : ContinuousOn (fun s ↦ ⨍ y in Q x s, ‖f y - f₀‖ ∂μ) (Icc s₁ r₀) :=
      (continuousOn_setAverage_clampedCube hμ (fun _ ↦ norm_nonneg _) hg_int
        hx.1.2.2.1).mono (Icc_subset_Ioc hs₁_mem.1 le_rfl)
    have hval_r₀ : ⨍ y in Q x r₀, ‖f y - f₀‖ ∂μ ≤ lam := by
      have hQr₀ : Q x r₀ = Q₀ := by simp [Q, Q₀]
      rw [hQr₀]; exact havg_Q₀.trans (by nlinarith)
    obtain ⟨s, hsIcc, hseq⟩ :=
      intermediate_value_Icc' hs₁_mem.2.le hcont ⟨hval_r₀, hs₁_gt.le⟩
    exact ⟨s, ⟨hs₁_mem.1.trans_le hsIcc.1, hsIcc.2⟩, hseq⟩
  choose s_fn hs_mem hs_eq using hs_ex
  let s : (ι → ℝ) → ℝ := fun x ↦ if hx : x ∈ E_bad then s_fn x hx else r₀
  have hs_range : ∀ x ∈ E_bad, 0 < s x ∧ s x ≤ r₀ := fun x hx ↦ by
    simpa [s, hx] using hs_mem x hx
  have hs_avg : ∀ x ∈ E_bad, ⨍ y in Q x (s x), ‖f y - f₀‖ ∂μ = lam := fun x hx ↦ by
    simpa [s, hx] using hs_eq x hx
  obtain ⟨T, hT_sub, hT_cnt, hT_disj, hT_cov⟩ :=
    exists_disjoint_clampedCube_covering hE_sub s hs_range
  let toPair : (ι → ℝ) → (ι → ℝ) × ℝ :=
    fun x ↦ (clampedCubeCenter c₀ x r₀ (s x), s x)
  let S : Set ((ι → ℝ) × ℝ) := ⋃ k : Fin (15 ^ Fintype.card ι), toPair '' (T k)
  refine ⟨S, countable_iUnion fun k ↦ (hT_cnt k).image toPair, ?_, ?_, ?_⟩
  · intro p hp
    simp only [S, mem_iUnion, mem_image] at hp
    obtain ⟨k, x, hxT, rfl⟩ := hp
    have hxE : x ∈ E_bad := hT_sub k hxT
    have hsx := hs_range x hxE
    have hsubQ : Q x (s x) ⊆ Q₀ := closedBall_clampedCubeCenter_subset hsx.1.le hsx.2
    have hpos_x : 0 < μ (Q x (s x)) := hxE.1.2.2.1 (s x) hsx
    have htop_x : μ (Q x (s x)) < ∞ := (measure_mono hsubQ).trans_lt hQ₀_top
    refine ⟨hsx.1, hsx.2, hsubQ, hpos_x, ?_⟩
    have hfx_sub :
        (⨍ y in Q x (s x), f y ∂μ) - f₀ = ⨍ y in Q x (s x), (f y - f₀) ∂μ := by
      nth_rw 1 [← setAverage_const hpos_x.ne' htop_x.ne (c := f₀)]
      exact (setAverage_sub (hf.mono_set hsubQ) (integrableOn_const htop_x.ne)).symm
    rw [hfx_sub, setAverage_eq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
    calc (μ.real (Q x (s x)))⁻¹ * ‖∫ y in Q x (s x), (f y - f₀) ∂μ‖
        ≤ (μ.real (Q x (s x)))⁻¹ * ∫ y in Q x (s x), ‖f y - f₀‖ ∂μ := by
          gcongr; exact norm_integral_le_integral_norm _
      _ = ⨍ y in Q x (s x), ‖f y - f₀‖ ∂μ := by rw [setAverage_eq, smul_eq_mul]
      _ = lam := hs_avg x hxE
  · have hfam_le : ∀ k : Fin (15 ^ Fintype.card ι),
        ∑' x : T k, μ (Q x.1 (s x.1)) ≤
          (2 * (15 ^ Fintype.card ι : ℝ≥0∞))⁻¹ * μ Q₀ := by
      intro k
      have hterm : ∀ x : T k, ENNReal.ofReal lam * μ (Q x.1 (s x.1)) =
          ∫⁻ y in Q x.1 (s x.1), ‖f y - f₀‖ₑ ∂μ := fun x ↦ by
        have hxE : x.1 ∈ E_bad := hT_sub k x.2
        have hsx := hs_range x.1 hxE
        have hsubQ : Q x.1 (s x.1) ⊆ Q₀ := closedBall_clampedCubeCenter_subset hsx.1.le hsx.2
        have htop_x : μ (Q x.1 (s x.1)) < ∞ := (measure_mono hsubQ).trans_lt hQ₀_top
        have havg_eq := hs_avg x.1 hxE
        rw [setAverage_eq, smul_eq_mul, measureReal_def] at havg_eq
        have hpos_x : (μ (Q x.1 (s x.1))).toReal ≠ 0 :=
          (ENNReal.toReal_pos (hxE.1.2.2.1 (s x.1) hsx).ne' htop_x.ne).ne'
        have hint_eq :
            ∫ y in Q x.1 (s x.1), ‖f y - f₀‖ ∂μ = lam * (μ (Q x.1 (s x.1))).toReal := by
          rw [← havg_eq]; field_simp [hpos_x]
        rw [setLIntegral_enorm_eq_ofReal_setIntegral (hg_int.mono_set hsubQ), hint_eq,
          ENNReal.ofReal_mul hlam_pos.le, ENNReal.ofReal_toReal htop_x.ne]
      have hsum_eq : ENNReal.ofReal lam * ∑' x : T k, μ (Q x.1 (s x.1)) =
          ∑' x : T k, ∫⁻ y in Q x.1 (s x.1), ‖f y - f₀‖ₑ ∂μ := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr hterm
      have hbi : ∑' x : T k, ∫⁻ y in Q x.1 (s x.1), ‖f y - f₀‖ₑ ∂μ =
          ∫⁻ y in ⋃ x ∈ T k, Q x (s x), ‖f y - f₀‖ₑ ∂μ :=
        (lintegral_biUnion (hT_cnt k) (fun _ _ ↦ measurableSet_closedBall)
          (hT_disj k) fun y ↦ ‖f y - f₀‖ₑ).symm
      have hle_Q₀ :
          ∫⁻ y in ⋃ x ∈ T k, Q x (s x), ‖f y - f₀‖ₑ ∂μ ≤ ENNReal.ofReal M * μ Q₀ := by
        refine (lintegral_mono_set (t := Q₀) (iUnion₂_subset fun x hx ↦ ?_)).trans ?_
        · exact closedBall_clampedCubeCenter_subset (hs_range x (hT_sub k hx)).1.le
            (hs_range x (hT_sub k hx)).2
        · rw [← measure_mul_setLAverage _ hQ₀_top.ne, mul_comm (ENNReal.ofReal M)]
          exact mul_le_mul_right (hM c₀ r₀ hr₀ subset_rfl) _
      have hmul_le : ENNReal.ofReal lam * ∑' x : T k, μ (Q x.1 (s x.1)) ≤
          ENNReal.ofReal M * μ Q₀ := hsum_eq ▸ hbi ▸ hle_Q₀
      have hlam_ne0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam_pos).ne'
      calc ∑' x : T k, μ (Q x.1 (s x.1))
          = (ENNReal.ofReal lam)⁻¹ *
              (ENNReal.ofReal lam * ∑' x : T k, μ (Q x.1 (s x.1))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal M * μ Q₀) := mul_le_mul_right hmul_le _
        _ = ((ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal M) * μ Q₀ := by ring
        _ = (2 * (15 ^ Fintype.card ι : ℝ≥0∞))⁻¹ * μ Q₀ := by
            congr 1
            rw [← ENNReal.ofReal_inv_of_pos hlam_pos,
              ← ENNReal.ofReal_mul (inv_nonneg.2 hlam_pos.le)]
            have hreal : lam⁻¹ * M = (2 * (15 : ℝ) ^ Fintype.card ι)⁻¹ := by
              dsimp [lam, B]; field_simp
            rw [hreal, ENNReal.ofReal_inv_of_pos (by positivity)]; simp
    have hS_eq : (∑' p : S, μ (closedBall p.1.1 p.1.2)) ≤
        ∑ k : Fin (15 ^ Fintype.card ι), ∑' x : T k, μ (Q x.1 (s x.1)) := by
      let m : (ι → ℝ) × ℝ → ℝ≥0∞ := fun p ↦ μ (closedBall p.1 p.2)
      calc ∑' p : S, m p.1
          ≤ ∑ k : Fin (15 ^ Fintype.card ι), ∑' p : toPair '' (T k), m p.1 :=
            tsum_iUnion_le m (fun k ↦ toPair '' (T k))
        _ ≤ ∑ k : Fin (15 ^ Fintype.card ι), ∑' x : T k, μ (Q x.1 (s x.1)) :=
            Finset.sum_le_sum fun k _ ↦ tsum_image_le_tsum_comp m toPair (T k)
    refine hS_eq.trans ?_
    calc ∑ k : Fin (15 ^ Fintype.card ι), ∑' x : T k, μ (Q x.1 (s x.1))
        ≤ ∑ _k : Fin (15 ^ Fintype.card ι),
            (2 * (15 ^ Fintype.card ι : ℝ≥0∞))⁻¹ * μ Q₀ :=
          Finset.sum_le_sum fun k _ ↦ hfam_le k
      _ = (15 ^ Fintype.card ι : ℝ≥0∞) *
            ((2 * (15 ^ Fintype.card ι : ℝ≥0∞))⁻¹ * μ Q₀) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (1 / 2 : ℝ≥0∞) * μ Q₀ := by
          have h15_0 : (15 ^ Fintype.card ι : ℝ≥0∞) ≠ 0 := by positivity
          have h15_top : (15 ^ Fintype.card ι : ℝ≥0∞) ≠ ∞ := by finiteness
          rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
            show (15 ^ Fintype.card ι : ℝ≥0∞) *
              (2⁻¹ * (15 ^ Fintype.card ι : ℝ≥0∞)⁻¹ * μ Q₀) =
              ((15 ^ Fintype.card ι : ℝ≥0∞) * (15 ^ Fintype.card ι : ℝ≥0∞)⁻¹) *
                2⁻¹ * μ Q₀ by ring,
            ENNReal.mul_inv_cancel h15_0 h15_top, one_mul, one_div]
  · have hcov_S : E_bad ⊆ ⋃ p ∈ S, closedBall p.1 p.2 := by
      intro x hx
      obtain ⟨k, hm⟩ := mem_iUnion.1 (hT_cov hx)
      obtain ⟨y, hyT, hyx⟩ := mem_iUnion₂.1 hm
      exact mem_iUnion₂.2 ⟨toPair y, mem_iUnion.2 ⟨k, mem_image_of_mem _ hyT⟩, hyx⟩
    have hdiff_sub : {x ∈ Q₀ | lam < ‖f x - f₀‖} \ ⋃ p ∈ S, closedBall p.1 p.2 ⊆
        Q₀ ∩ Goodᶜ :=
      fun x ⟨⟨hxQ, hxf⟩, hnotS⟩ ↦ ⟨hxQ, fun hxG ↦ hnotS (hcov_S ⟨hxG, hxf⟩)⟩
    refine measure_mono_null hdiff_sub ?_
    rw [inter_comm, ← Measure.restrict_apply₀' measurableSet_closedBall.nullMeasurableSet]
    exact ae_iff.1 hGood_ae

/-- **Level-set decay in the MMNO00 non-doubling John–Nirenberg inequality.**
For every `k : ℕ`,
`μ {x ∈ Q₀ | 2 * 15^n * M * k < ‖f x - f_{Q₀}‖} ≤ (1 / 2)^k * μ Q₀`. -/
theorem measure_lt_norm_sub_setAverage_closedBall_le_inv_two_pow
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    {c₀ : ι → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hQ₀_pos : 0 < μ (closedBall c₀ r₀)) (hQ₀_top : μ (closedBall c₀ r₀) < ∞)
    {f : (ι → ℝ) → E} (hf : IntegrableOn f (closedBall c₀ r₀) μ)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ c s, 0 < s → closedBall c s ⊆ closedBall c₀ r₀ →
      ⨍⁻ y in closedBall c s,
        ‖f y - ⨍ z in closedBall c s, f z ∂μ‖ₑ ∂μ ≤ ENNReal.ofReal M)
    (k : ℕ) :
    μ {x ∈ closedBall c₀ r₀ | 2 * (15 ^ Fintype.card ι : ℝ) * M * k <
        ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} ≤
      (1 / 2 : ℝ≥0∞) ^ k * μ (closedBall c₀ r₀) := by
  induction k generalizing c₀ r₀ with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, pow_zero, one_mul]
    exact measure_mono fun x hx ↦ hx.1
  | succ k ih =>
    let a : ℝ := 2 * (15 ^ Fintype.card ι : ℝ) * M
    have ha_nn : 0 ≤ a := by positivity
    obtain ⟨S, hS_cnt, hS_prop, hS_sum, hS_null⟩ :=
      exists_clampedCube_stopping_step hμ hr₀ hQ₀_pos hQ₀_top hf hM_nn hM
    let f₀ := ⨍ y in closedBall c₀ r₀, f y ∂μ
    let A : Set (ι → ℝ) := {x ∈ closedBall c₀ r₀ | a * ↑(k + 1) < ‖f x - f₀‖}
    let A₀ : Set (ι → ℝ) := {x ∈ closedBall c₀ r₀ | a < ‖f x - f₀‖}
    have hA_sub : A ⊆ (A₀ \ ⋃ p ∈ S, closedBall p.1 p.2) ∪
        ⋃ p ∈ S, {x ∈ closedBall p.1 p.2 |
          a * k < ‖f x - ⨍ y in closedBall p.1 p.2, f y ∂μ‖} := by
      intro x ⟨hxQ, hxf⟩
      have hxA₀ : x ∈ A₀ := ⟨hxQ, by
        have hk : 0 ≤ a * (k : ℝ) := mul_nonneg ha_nn k.cast_nonneg
        have : a * ↑(k + 1) = a + a * k := by push_cast; ring
        linarith⟩
      by_cases hmem : x ∈ ⋃ p ∈ S, closedBall p.1 p.2
      · right
        obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.1 hmem
        refine mem_iUnion₂.2 ⟨p, hpS, hxp, ?_⟩
        have havg_p := (hS_prop p hpS).2.2.2.2
        have htri : ‖f x - f₀‖ ≤ ‖f x - ⨍ y in closedBall p.1 p.2, f y ∂μ‖ +
            ‖(⨍ y in closedBall p.1 p.2, f y ∂μ) - f₀‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub
            (f x) (⨍ y in closedBall p.1 p.2, f y ∂μ) f₀
        have : a * ↑(k + 1) = a + a * k := by push_cast; ring
        linarith
      · exact Or.inl ⟨hxA₀, hmem⟩
    have hstep : ∀ p : S,
        μ {x ∈ closedBall p.1.1 p.1.2 |
            a * k < ‖f x - ⨍ y in closedBall p.1.1 p.1.2, f y ∂μ‖} ≤
          (1 / 2 : ℝ≥0∞) ^ k * μ (closedBall p.1.1 p.1.2) := fun p ↦ by
      obtain ⟨hs_pos, _, hsub, hpos_p, _⟩ := hS_prop p.1 p.2
      exact ih hs_pos hpos_p ((measure_mono hsub).trans_lt hQ₀_top) (hf.mono_set hsub)
        fun c s hs hcs ↦ hM c s hs (hcs.trans hsub)
    calc μ A
        ≤ μ ((A₀ \ ⋃ p ∈ S, closedBall p.1 p.2) ∪
            ⋃ p ∈ S, {x ∈ closedBall p.1 p.2 |
              a * k < ‖f x - ⨍ y in closedBall p.1 p.2, f y ∂μ‖}) := measure_mono hA_sub
      _ ≤ μ (A₀ \ ⋃ p ∈ S, closedBall p.1 p.2) +
            μ (⋃ p ∈ S, {x ∈ closedBall p.1 p.2 |
              a * k < ‖f x - ⨍ y in closedBall p.1 p.2, f y ∂μ‖}) := measure_union_le _ _
      _ ≤ 0 + ∑' p : S, μ {x ∈ closedBall p.1.1 p.1.2 |
            a * k < ‖f x - ⨍ y in closedBall p.1.1 p.1.2, f y ∂μ‖} := by
          gcongr; exacts [hS_null.le, measure_biUnion_le μ hS_cnt _]
      _ ≤ ∑' p : S, (1 / 2 : ℝ≥0∞) ^ k * μ (closedBall p.1.1 p.1.2) := by
          rw [zero_add]; exact tsum_le_tsum hstep
      _ = (1 / 2 : ℝ≥0∞) ^ k * ∑' p : S, μ (closedBall p.1.1 p.1.2) :=
          ENNReal.tsum_mul_left
      _ ≤ (1 / 2 : ℝ≥0∞) ^ k * ((1 / 2 : ℝ≥0∞) * μ (closedBall c₀ r₀)) :=
          mul_le_mul_right hS_sum _
      _ = (1 / 2 : ℝ≥0∞) ^ (k + 1) * μ (closedBall c₀ r₀) := by rw [pow_succ, mul_assoc]

/-- **Exponential tail bound in the MMNO00 non-doubling John–Nirenberg inequality.**
For every `t ≥ 0`,
`μ {x ∈ Q₀ | t < ‖f x - f_{Q₀}‖} ≤ ofReal (2 * exp (-(log 2 * t / (2 * 15^n * M)))) * μ Q₀`.
-/
theorem measure_lt_norm_sub_setAverage_closedBall_le
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    {c₀ : ι → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hQ₀_pos : 0 < μ (closedBall c₀ r₀)) (hQ₀_top : μ (closedBall c₀ r₀) < ∞)
    {f : (ι → ℝ) → E} (hf : IntegrableOn f (closedBall c₀ r₀) μ)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ c s, 0 < s → closedBall c s ⊆ closedBall c₀ r₀ →
      ⨍⁻ y in closedBall c s,
        ‖f y - ⨍ z in closedBall c s, f z ∂μ‖ₑ ∂μ ≤ ENNReal.ofReal M)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {x ∈ closedBall c₀ r₀ | t < ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} ≤
      ENNReal.ofReal
          (2 * Real.exp (-(Real.log 2 * t / (2 * (15 ^ Fintype.card ι : ℝ) * M)))) *
        μ (closedBall c₀ r₀) := by
  let a : ℝ := 2 * (15 ^ Fintype.card ι : ℝ) * M
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · have h1 := measure_lt_norm_sub_setAverage_closedBall_le_inv_two_pow
      hμ hr₀ hQ₀_pos hQ₀_top hf le_rfl hM 1
    have hsub :
        {x ∈ closedBall c₀ r₀ | t < ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} ⊆
        {x ∈ closedBall c₀ r₀ | 2 * (15 ^ Fintype.card ι : ℝ) * 0 * (1 : ℕ) <
          ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} := fun x ⟨hx1, hx2⟩ ↦
      ⟨hx1, by simpa using ht.trans_lt hx2⟩
    refine (measure_mono hsub).trans (h1.trans ?_)
    simp only [mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one, pow_one, one_div]
    gcongr
    exact le_trans (ENNReal.inv_le_one.2 (by norm_num)) (by norm_num)
  have ha_pos : 0 < a := by positivity
  let k : ℕ := ⌊t / a⌋₊
  have hk_le : a * (k : ℝ) ≤ t :=
    (le_div_iff₀' ha_pos).1 (Nat.floor_le (div_nonneg ht ha_pos.le))
  have ht_lt : t / a < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / a)
  have hsub :
      {x ∈ closedBall c₀ r₀ | t < ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} ⊆
      {x ∈ closedBall c₀ r₀ |
        a * (k : ℝ) < ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, hk_le.trans_lt hx2⟩
  refine (measure_mono hsub).trans
    ((measure_lt_norm_sub_setAverage_closedBall_le_inv_two_pow
      hμ hr₀ hQ₀_pos hQ₀_top hf hM_nn hM k).trans ?_)
  gcongr
  have hpow : (1 / 2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity), one_div, one_div,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [hpow]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2_eq : (1 / 2 : ℝ) ^ k = Real.exp (-(Real.log 2 * k)) := by
    rw [mul_comm, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, ← inv_pow, ← one_div]
  have hk_ge : t / a - 1 ≤ (k : ℝ) := by linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  calc (1 / 2 : ℝ) ^ k
      = Real.exp (-(Real.log 2 * k)) := h2_eq
    _ ≤ Real.exp (Real.log 2 - Real.log 2 * t / a) := Real.exp_le_exp.2 (by
        nlinarith [show Real.log 2 * t / a = Real.log 2 * (t / a) by ring])
    _ = 2 * Real.exp (-(Real.log 2 * t / a)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma ofReal_exp_mul_norm_sub_one_le_tsum
    {a σ : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) (hσa : σ * a = Real.log (4 / 3)) (v : E) :
    ENNReal.ofReal (Real.exp (σ * ‖v‖) - 1) ≤
      ∑' k : ℕ, if a * (k : ℝ) < ‖v‖
        then ENNReal.ofReal ((1 / 3 : ℝ) * (4 / 3 : ℝ) ^ k) else 0 := by
  let N : ℕ := ⌈‖v‖ / a⌉₊
  have hN_ge : ‖v‖ ≤ a * N := (div_le_iff₀' ha).1 (Nat.le_ceil (‖v‖ / a))
  have hiff : ∀ k : ℕ, k < N ↔ a * (k : ℝ) < ‖v‖ := fun k ↦ by
    rw [Nat.lt_ceil, lt_div_iff₀' ha]
  have htsum_fin : (∑' k : ℕ,
      if a * (k : ℝ) < ‖v‖ then ENNReal.ofReal ((1 / 3 : ℝ) * (4 / 3 : ℝ) ^ k) else 0) =
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 3 : ℝ) * (4 / 3 : ℝ) ^ k) := by
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
      rw [Finset.mem_range, hiff] at hk; simp [hk]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range, hiff] at hk; simp [hk]
  rw [htsum_fin]
  have hsum_real :
      ∑ k ∈ Finset.range N, (1 / 3 : ℝ) * (4 / 3 : ℝ) ^ k = (4 / 3 : ℝ) ^ N - 1 := by
    rw [← Finset.mul_sum]; linarith [geom_sum_mul (4 / 3 : ℝ) N]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), hsum_real]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_N : Real.exp (σ * (a * N)) = (4 / 3 : ℝ) ^ N := by
    rw [← mul_assoc, hσa, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← hexp_N]
  exact sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hN_ge hσ)) 1

/-- **MMNO00 Non-Doubling John–Nirenberg Inequality (`expYoung` Orlicz norm on closed cubes).** -/
theorem exists_eLuxemburgNorm_expYoung_sub_setAverage_closedBall_le :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ], HasHyperplaneNull μ →
        ∀ {c₀ : ι → ℝ} {r₀ : ℝ}, 0 < r₀ →
          0 < μ (closedBall c₀ r₀) → μ (closedBall c₀ r₀) < ∞ →
          ∀ {f : (ι → ℝ) → E}, IntegrableOn f (closedBall c₀ r₀) μ →
            ∀ {M : ℝ}, 0 ≤ M →
              (∀ c s, 0 < s → closedBall c s ⊆ closedBall c₀ r₀ →
                ⨍⁻ y in closedBall c s,
                  ‖f y - ⨍ z in closedBall c s, f z ∂μ‖ₑ ∂μ ≤ ENNReal.ofReal M) →
              eLuxemburgNorm expYoung (fun x ↦ f x - ⨍ y in closedBall c₀ r₀, f y ∂μ)
                ((μ (closedBall c₀ r₀))⁻¹ • μ.restrict (closedBall c₀ r₀)) ≤
                (C : ℝ≥0∞) * ENNReal.ofReal M := by
  let C_real : ℝ := 2 * (15 ^ Fintype.card ι : ℝ) / Real.log (4 / 3)
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hC_pos_real : 0 < C_real := by positivity
  let C : ℝ≥0 := C_real.toNNReal
  refine ⟨C, Real.toNNReal_pos.2 hC_pos_real, ?_⟩
  intro μ _ hμ c₀ r₀ hr₀ hQ₀_pos hQ₀_top f hf M hM_nn hM
  let Q₀ := closedBall c₀ r₀
  let f₀ := ⨍ y in Q₀, f y ∂μ
  let ν : Measure (ι → ℝ) := (μ Q₀)⁻¹ • μ.restrict Q₀
  have hf_sub : IntegrableOn (fun y ↦ f y - f₀) Q₀ μ :=
    hf.sub (integrableOn_const hQ₀_top.ne)
  have hf_meas : AEStronglyMeasurable (fun y ↦ f y - f₀) ν := hf_sub.1.smul_measure _
  rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
  · simp only [ENNReal.ofReal_zero, mul_zero, nonpos_iff_eq_zero]
    rw [eLuxemburgNorm_eq_zero_iff isYoungFunction_expYoung hf_meas]
    have h0 : ⨍⁻ y in Q₀, ‖f y - f₀‖ₑ ∂μ = 0 :=
      le_antisymm (by simpa using hM c₀ r₀ hr₀ subset_rfl) zero_le
    rw [setLAverage_eq, ENNReal.div_eq_zero_iff, or_iff_left hQ₀_top.ne,
      lintegral_eq_zero_iff' hf_sub.1.eNorm] at h0
    have h0' : ∀ᵐ x ∂μ.restrict Q₀, ‖f x - f₀‖ = 0 := by
      filter_upwards [h0] with x hx; simpa using hx
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
    exact Or.inr (ae_iff.1 h0')
  let c : ℝ≥0 := C * M.toNNReal
  have hc_pos : 0 < c := mul_pos (Real.toNNReal_pos.2 hC_pos_real) (Real.toNNReal_pos.2 hM_pos)
  have hc_coe : (c : ℝ) = C_real * M := by
    simp [c, C, Real.coe_toNNReal _ hC_pos_real.le, Real.coe_toNNReal _ hM_nn]
  have hC_eq : (C : ℝ≥0∞) * ENNReal.ofReal M = (c : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hM_nn, ← ENNReal.coe_mul]
    simp [c, Real.toNNReal_of_nonneg hM_nn]
  rw [hC_eq, eLuxemburgNorm_le_coe_iff isYoungFunction_expYoung hf_meas hc_pos]
  let a : ℝ := 2 * (15 ^ Fintype.card ι : ℝ) * M
  have ha_pos : 0 < a := by positivity
  let σ : ℝ := (c : ℝ)⁻¹
  have hσ_nn : 0 ≤ σ := inv_nonneg.2 c.coe_nonneg
  have hσa : σ * a = Real.log (4 / 3) := by
    dsimp [σ, a]; rw [hc_coe]; dsimp [C_real]; field_simp
  let g : ℕ → (ι → ℝ) → ℝ≥0∞ := fun k x ↦
    {y | a * (k : ℝ) < ‖f y - f₀‖}.indicator
      (fun _ ↦ ENNReal.ofReal ((1 / 3 : ℝ) * (4 / 3 : ℝ) ^ k)) x
  have hpt : ∀ x, expYoung (‖f x - f₀‖₊ / c) ≤ ∑' k : ℕ, g k x := fun x ↦ by
    rw [expYoung_apply, NNReal.coe_div, coe_nnNorm, div_eq_inv_mul]
    exact ofReal_exp_mul_norm_sub_one_le_tsum ha_pos hσ_nn hσa (f x - f₀)
  have hg_meas : ∀ k : ℕ, AEMeasurable (g k) ν := fun k ↦
    aemeasurable_const.indicator₀
      (nullMeasurableSet_lt aemeasurable_const hf_meas.norm.aemeasurable)
  have hterm : ∀ k : ℕ, ∫⁻ x, g k x ∂ν ≤
      ENNReal.ofReal ((1 / 3 : ℝ) * (4 / 3 : ℝ) ^ k) * (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hnmeas : NullMeasurableSet {y | a * (k : ℝ) < ‖f y - f₀‖} ν :=
      nullMeasurableSet_lt aemeasurable_const hf_meas.norm.aemeasurable
    rw [lintegral_indicator₀ hnmeas, setLIntegral_const]
    refine mul_le_mul_right ?_ _
    have hν : ν {y | a * (k : ℝ) < ‖f y - f₀‖} =
        (μ Q₀)⁻¹ * μ {y ∈ Q₀ | a * (k : ℝ) < ‖f y - f₀‖} := by
      simp only [ν, smul_apply, smul_eq_mul]
      rw [Measure.restrict_apply₀' measurableSet_closedBall.nullMeasurableSet, inter_comm]; rfl
    rw [hν]
    have hdecay := measure_lt_norm_sub_setAverage_closedBall_le_inv_two_pow
      hμ hr₀ hQ₀_pos hQ₀_top hf hM_nn hM k
    calc (μ Q₀)⁻¹ * μ {y ∈ Q₀ | a * (k : ℝ) < ‖f y - f₀‖}
        ≤ (μ Q₀)⁻¹ * ((1 / 2 : ℝ≥0∞) ^ k * μ Q₀) := mul_le_mul_right hdecay _
      _ = (1 / 2 : ℝ≥0∞) ^ k * ((μ Q₀)⁻¹ * μ Q₀) := by ring
      _ = (1 / 2 : ℝ≥0∞) ^ k := by
          rw [ENNReal.inv_mul_cancel hQ₀_pos.ne' hQ₀_top.ne, mul_one]
  calc ∫⁻ x, expYoung (‖f x - f₀‖₊ / c) ∂ν
      ≤ ∫⁻ x, ∑' k : ℕ, g k x ∂ν := lintegral_mono hpt
    _ = ∑' k : ℕ, ∫⁻ x, g k x ∂ν := lintegral_tsum hg_meas
    _ ≤ ∑' k : ℕ,
          ENNReal.ofReal ((1 / 3 : ℝ) * (4 / 3 : ℝ) ^ k) * (1 / 2 : ℝ≥0∞) ^ k :=
        tsum_le_tsum hterm
    _ = (1 / 3 : ℝ≥0∞) * ∑' k : ℕ, (2 / 3 : ℝ≥0∞) ^ k := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
          mul_assoc, ← mul_pow]
        have h13 : ENNReal.ofReal (1 / 3) = (1 / 3 : ℝ≥0∞) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← one_div]
        have h23 : ENNReal.ofReal (4 / 3) * (1 / 2 : ℝ≥0∞) = (2 / 3 : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          norm_num [ENNReal.ofReal_div_of_pos]
        rw [h13, h23]
    _ = 1 := by
        rw [ENNReal.tsum_geometric]
        have hsub : (1 : ℝ≥0∞) - 2 / 3 = 3⁻¹ := by
          rw [← ENNReal.ofReal_one, show (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat,
              ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_sub _ (by norm_num), show (1 - 2 / 3 : ℝ) = 3⁻¹ by norm_num,
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [hsub, one_div, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- **MMNO00 Non-Doubling John–Nirenberg Inequality on open cubes (`ball c₀ r₀`).** -/
theorem exists_eLuxemburgNorm_expYoung_sub_setAverage_ball_le :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ], HasHyperplaneNull μ →
        ∀ {c₀ : ι → ℝ} {r₀ : ℝ}, 0 < r₀ →
          0 < μ (ball c₀ r₀) → μ (ball c₀ r₀) < ∞ →
          ∀ {f : (ι → ℝ) → E}, IntegrableOn f (ball c₀ r₀) μ →
            ∀ {M : ℝ}, 0 ≤ M →
              (∀ c s, 0 < s → ball c s ⊆ ball c₀ r₀ →
                ⨍⁻ y in ball c s,
                  ‖f y - ⨍ z in ball c s, f z ∂μ‖ₑ ∂μ ≤ ENNReal.ofReal M) →
              eLuxemburgNorm expYoung (fun x ↦ f x - ⨍ y in ball c₀ r₀, f y ∂μ)
                ((μ (ball c₀ r₀))⁻¹ • μ.restrict (ball c₀ r₀)) ≤
                (C : ℝ≥0∞) * ENNReal.ofReal M := by
  obtain ⟨C, hC_pos, hmain⟩ :=
    exists_eLuxemburgNorm_expYoung_sub_setAverage_closedBall_le (ι := ι) (E := E)
  refine ⟨C, hC_pos, fun {μ} _ hμ c₀ r₀ hr₀ hpos htop f hf M hM_nn hM ↦ ?_⟩
  have hae := hμ.closedBall_ae_eq_ball c₀ r₀
  have hmeas_eq : μ (closedBall c₀ r₀) = μ (ball c₀ r₀) :=
    hμ.measure_closedBall_eq_ball c₀ r₀
  have havg_eq : (⨍ y in closedBall c₀ r₀, f y ∂μ) = ⨍ y in ball c₀ r₀, f y ∂μ :=
    hμ.setAverage_closedBall_eq_ball f c₀ r₀
  have hres_eq : μ.restrict (closedBall c₀ r₀) = μ.restrict (ball c₀ r₀) :=
    Measure.restrict_congr_set hae
  have hbound := hmain hμ hr₀ (hmeas_eq ▸ hpos) (hmeas_eq ▸ htop) (hf.congr_set_ae hae)
    hM_nn fun c s hs hsub ↦ by
      rw [hμ.setLAverage_enorm_sub_setAverage_closedBall_eq_ball]
      exact hM c s hs (ball_subset_ball_of_closedBall_subset_closedBall hs hsub)
  simpa [hmeas_eq, havg_eq, hres_eq] using hbound

/-- **BMO seminorm corollary on closed cubes.** -/
theorem exists_eLuxemburgNorm_expYoung_sub_setAverage_closedBall_le_of_bmoSeminorm :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ], HasHyperplaneNull μ →
        ∀ {c₀ : ι → ℝ} {r₀ : ℝ}, 0 < r₀ →
          0 < μ (closedBall c₀ r₀) → μ (closedBall c₀ r₀) < ∞ →
          ∀ {f : (ι → ℝ) → E}, IntegrableOn f (closedBall c₀ r₀) μ →
            ∀ {M : ℝ}, 0 ≤ M → TauCeti.bmoSeminorm f μ ≤ ENNReal.ofReal M →
              eLuxemburgNorm expYoung (fun x ↦ f x - ⨍ y in closedBall c₀ r₀, f y ∂μ)
                ((μ (closedBall c₀ r₀))⁻¹ • μ.restrict (closedBall c₀ r₀)) ≤
                (C : ℝ≥0∞) * ENNReal.ofReal M := by
  obtain ⟨C, hC_pos, hmain⟩ :=
    exists_eLuxemburgNorm_expYoung_sub_setAverage_closedBall_le (ι := ι) (E := E)
  refine ⟨C, hC_pos, fun {μ} _ hμ c₀ r₀ hr₀ hpos htop f hf M hM_nn hbmo ↦ ?_⟩
  exact hmain hμ hr₀ hpos htop hf hM_nn fun c s _ _ ↦
    (hμ.setLAverage_enorm_sub_setAverage_closedBall_le_of_bmoSeminorm f c s).trans hbmo

/-- **BMO seminorm corollary on open cubes.** -/
theorem exists_eLuxemburgNorm_expYoung_sub_setAverage_ball_le_of_bmoSeminorm :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ], HasHyperplaneNull μ →
        ∀ {c₀ : ι → ℝ} {r₀ : ℝ}, 0 < r₀ →
          0 < μ (ball c₀ r₀) → μ (ball c₀ r₀) < ∞ →
          ∀ {f : (ι → ℝ) → E}, IntegrableOn f (ball c₀ r₀) μ →
            ∀ {M : ℝ}, 0 ≤ M → TauCeti.bmoSeminorm f μ ≤ ENNReal.ofReal M →
              eLuxemburgNorm expYoung (fun x ↦ f x - ⨍ y in ball c₀ r₀, f y ∂μ)
                ((μ (ball c₀ r₀))⁻¹ • μ.restrict (ball c₀ r₀)) ≤
                (C : ℝ≥0∞) * ENNReal.ofReal M := by
  obtain ⟨C, hC_pos, hmain⟩ :=
    exists_eLuxemburgNorm_expYoung_sub_setAverage_ball_le (ι := ι) (E := E)
  refine ⟨C, hC_pos, fun {μ} _ hμ c₀ r₀ hr₀ hpos htop f hf M hM_nn hbmo ↦ ?_⟩
  exact hmain hμ hr₀ hpos htop hf hM_nn fun c s _ _ ↦
    (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c s).trans hbmo

/-- Non-vacuity witness: the exponentially weighted measure `exp(x 0) dx` on `Fin 1 → ℝ` is
locally finite and hyperplane-null, hence satisfies the hypotheses of the non-doubling
John–Nirenberg inequality on `closedBall 0 1`. -/
theorem exists_nonDoubling_expWeight_witness :
    ∃ (μ : Measure (Fin 1 → ℝ)), IsLocallyFiniteMeasure μ ∧ HasHyperplaneNull μ ∧
      0 < μ (closedBall 0 1) ∧ μ (closedBall 0 1) < ∞ := by
  let w : (Fin 1 → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (x 0))
  let μ : Measure (Fin 1 → ℝ) := volume.withDensity w
  have hloc : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩⟩
    rw [withDensity_apply _ measurableSet_ball]
    have hle : ∫⁻ y in ball x 1, w y ∂volume ≤
        ENNReal.ofReal (Real.exp (x 0 + 1)) * volume (ball x 1) := by
      rw [← setLIntegral_const (ball x 1)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h := (dist_le_pi_dist y x 0).trans_lt (mem_ball.1 hy)
      rw [Real.dist_eq] at h
      linarith [le_abs_self (y 0 - x 0)]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  refine ⟨μ, hloc, hasHyperplaneNull_volume.withDensity w, ?_, measure_closedBall_lt_top⟩
  rw [withDensity_apply _ measurableSet_closedBall]
  have hge : ENNReal.ofReal (Real.exp (-1)) * volume (closedBall (0 : Fin 1 → ℝ) 1) ≤
      ∫⁻ y in closedBall (0 : Fin 1 → ℝ) 1, w y ∂volume := by
    rw [← setLIntegral_const (closedBall (0 : Fin 1 → ℝ) 1)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h := (dist_le_pi_dist y 0 0).trans (mem_closedBall.1 hy)
    rw [Pi.zero_apply, Real.dist_eq, sub_zero] at h
    linarith [neg_abs_le (y 0)]
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    (measure_closedBall_pos volume (0 : Fin 1 → ℝ) zero_lt_one).ne').trans_le hge

end StoppingAndDecay

end NonDoublingJohnNirenberg

end MeasureTheory
