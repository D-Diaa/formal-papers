module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Open-Ball Besicovitch Bounds and Planar Disc Averaging

This file develops two-measure open-ball Besicovitch covering inequalities on general metric spaces
and finite-dimensional real normed spaces, together with planar disc-averaging estimates on `ℂ`
equipped with normalized Lebesgue measure.

## Main declarations

- `Besicovitch.measure_le_mul_of_forall_exists_ball`,
  `Besicovitch.measure_le_multiplicity_mul_of_forall_exists_ball`,
  `Besicovitch.measure_le_multiplicity_mul_of_forall_exists_ball_one`,
  `Besicovitch.measureReal_le_multiplicity_mul_of_forall_exists_ball`: two-measure open-ball
  Besicovitch covering inequalities on bounded sets without requiring uniform upper bounds on the
  chosen radii, in both `ℝ≥0∞` and `Measure.real` forms.
- `MeasureTheory.unitDiscMeasure`: normalized planar Lebesgue measure `(ENNReal.ofReal Real.pi)⁻¹ •
  volume` on `ℂ`, together with `unitDiscMeasure_def`, `unitDiscMeasure_apply`,
  `unitDiscMeasure_ball`, `unitDiscMeasure_closedBall`, `unitDiscMeasure_ball_zero_one`,
  `isLocallyFiniteMeasure_unitDiscMeasure`, `isFiniteMeasure_unitDiscMeasure_restrict_ball`, and
  `isProbabilityMeasure_unitDiscMeasure_ball`.
- `MeasureTheory.exists_exceptional_set_unitDisc_le_of_forall_ball_le`,
  `MeasureTheory.exists_exceptional_set_unitDisc_le_six_of_forall_ball_le`: the planar disc
  averaging lemma transferring local disc inequalities `μ₂ (ball x r) ≤ μ₁ (ball x r)` off a
  measurable exceptional set `S` to global mass control off a controlled measurable exceptional set
  `E ⊆ ball 0 1`, without `[SigmaFinite]` hypotheses on `μ₁` or `μ₂`.
- `MeasureTheory.discBadLocus`, `MeasureTheory.discBadLocus_def`,
  `MeasureTheory.mem_discBadLocus_iff`, `MeasureTheory.discBadLocus_subset`,
  `MeasureTheory.measurableSet_discBadLocus`: the bad locus of points `x ∈ ball 0 1` whose
  `r / 2`-ball intersected with `ball 0 (1 - r)` lies inside `S`.
- `MeasureTheory.measure_diff_discBadLocus_le`,
  `MeasureTheory.exists_const_measure_diff_discBadLocus_le`,
  `MeasureTheory.exists_exceptional_set_diff_discBadLocus_le`,
  `MeasureTheory.exists_const_exceptional_set_diff_discBadLocus_le`: the combined Besicovitch and
  disc-averaging theorem with shared bad locus `discBadLocus S r`, with explicit universal constants
  `16 * Besicovitch.multiplicity ℂ` and `9 * Besicovitch.multiplicity ℂ + 1`.
- `MeasureTheory.exists_discAveraging_witness_empty`,
  `MeasureTheory.exists_discAveraging_witness_ball`,
  `MeasureTheory.exists_mem_discBadLocus_and_not`: concrete non-vacuity and non-tautology
  witnesses on `ℂ` with `unitDiscMeasure`.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Metric Set

/-! ### Two-measure open-ball Besicovitch covering inequalities -/

namespace Besicovitch

section GeneralMetric

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Two-measure open-ball Besicovitch covering inequality with explicit multiplicity `N`.**
On a second-countable metric space `(E, d)` with measurable open sets admitting no `(N + 1)`-point
`τ`-satellite configuration (`1 < τ`), let `Ω : Set E` be bounded, let `U : Set E`, let
`μ₁ μ₂ : Measure E`, and let `c : ℝ≥0∞`. If every `x ∈ Ω` admits a radius `r > 0` such that
`Metric.ball x r ⊆ U` and `μ₁ (Metric.ball x r) ≤ c * μ₂ (Metric.ball x r)`, then
`μ₁ Ω ≤ (N : ℝ≥0∞) * c * μ₂ U`. No uniform upper bound on the radii `r` is assumed. -/
theorem measure_le_mul_of_forall_exists_ball
    {N : ℕ} {τ : ℝ} (hτ : 1 < τ) (hN : IsEmpty (SatelliteConfig E N τ))
    {Ω U : Set E} (hΩ : Bornology.IsBounded Ω) {μ₁ μ₂ : Measure E} {c : ℝ≥0∞}
    (hball : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ μ₁ (ball x r) ≤ c * μ₂ (ball x r)) :
    μ₁ Ω ≤ (N : ℝ≥0∞) * c * μ₂ U := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    obtain ⟨x₀, _⟩ := hΩ_ne
    let _ : Inhabited E := ⟨x₀⟩
    exact hN.false default
  choose! r hr_pos hr_sub hr_le using hball
  by_cases hbig : ∃ x₀ ∈ Ω, Metric.diam Ω < r x₀
  · obtain ⟨x₀, hx₀, hr₀⟩ := hbig
    have hΩ_sub : Ω ⊆ ball x₀ (r x₀) := fun y hy ↦ by
      rw [mem_ball]
      exact (Metric.dist_le_diam_of_mem hΩ hy hx₀).trans_lt hr₀
    have hN1 : (1 : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hN_pos
    calc μ₁ Ω
        ≤ μ₁ (ball x₀ (r x₀)) := measure_mono hΩ_sub
      _ ≤ c * μ₂ (ball x₀ (r x₀)) := hr_le x₀ hx₀
      _ ≤ c * μ₂ U := by gcongr; exact hr_sub x₀ hx₀
      _ = 1 * c * μ₂ U := by simp
      _ ≤ (N : ℝ≥0∞) * c * μ₂ U := by gcongr
  · push Not at hbig
    let pkg : BallPackage Ω E :=
      { c := fun x ↦ x.1
        r := fun x ↦ r x.1
        rpos := fun x ↦ hr_pos x.1 x.2
        r_bound := Metric.diam Ω
        r_le := fun x ↦ hbig x.1 x.2 }
    obtain ⟨u, hdisj, hcov⟩ := exist_disjoint_covering_families hτ hN pkg
    have hcount : ∀ i : Fin N, (u i).Countable := fun i ↦
      (hdisj i).countable_of_nonempty_interior fun j _ ↦
        (nonempty_ball.2 (pkg.rpos j)).mono ball_subset_interior_closedBall
    have hΩ_cov : Ω ⊆ ⋃ i : Fin N, ⋃ j ∈ u i, ball j.1 (r j.1) := fun x hx ↦ by
      simpa only [pkg, mem_iUnion] using hcov ⟨⟨x, hx⟩, rfl⟩
    have hfam : ∀ i : Fin N,
        μ₁ (⋃ j ∈ u i, ball j.1 (r j.1)) ≤ c * μ₂ U := by
      intro i
      have : Countable (u i) := (hcount i).to_subtype
      have hdisj_ball : Pairwise (Function.onFun Disjoint fun j : u i ↦ ball j.1.1 (r j.1.1)) :=
        fun a b hab ↦
          (hdisj i a.2 b.2 (Subtype.coe_injective.ne hab)).mono
            ball_subset_closedBall ball_subset_closedBall
      calc μ₁ (⋃ j ∈ u i, ball j.1 (r j.1))
          = μ₁ (⋃ j : u i, ball j.1.1 (r j.1.1)) := by rw [biUnion_eq_iUnion]
        _ ≤ ∑' j : u i, μ₁ (ball j.1.1 (r j.1.1)) := measure_iUnion_le _
        _ ≤ ∑' j : u i, c * μ₂ (ball j.1.1 (r j.1.1)) :=
            tsum_le_tsum (fun j ↦ hr_le j.1.1 j.1.2)
        _ = c * ∑' j : u i, μ₂ (ball j.1.1 (r j.1.1)) := ENNReal.tsum_mul_left
        _ = c * μ₂ (⋃ j : u i, ball j.1.1 (r j.1.1)) := by
            rw [measure_iUnion hdisj_ball fun _ ↦ measurableSet_ball]
        _ ≤ c * μ₂ U := by
            gcongr
            exact iUnion_subset fun j ↦ hr_sub j.1.1 j.1.2
    calc μ₁ Ω
        ≤ μ₁ (⋃ i : Fin N, ⋃ j ∈ u i, ball j.1 (r j.1)) := measure_mono hΩ_cov
      _ ≤ ∑ i : Fin N, μ₁ (⋃ j ∈ u i, ball j.1 (r j.1)) := measure_iUnion_fintype_le μ₁ _
      _ ≤ ∑ _i : Fin N, c * μ₂ U := Finset.sum_le_sum fun i _ ↦ hfam i
      _ = (N : ℝ≥0∞) * (c * μ₂ U) := by simp
      _ = (N : ℝ≥0∞) * c * μ₂ U := (mul_assoc _ _ _).symm

end GeneralMetric

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Two-measure open-ball Besicovitch covering inequality on a finite-dimensional real normed
space.** For any bounded set `Ω : Set E`, any `U : Set E`, any two measures `μ₁ μ₂ : Measure E`,
and any `c : ℝ≥0∞`, if every `x ∈ Ω` admits `r > 0` with `Metric.ball x r ⊆ U` and
`μ₁ (Metric.ball x r) ≤ c * μ₂ (Metric.ball x r)`, then
`μ₁ Ω ≤ (Besicovitch.multiplicity E : ℝ≥0∞) * c * μ₂ U`. -/
theorem measure_le_multiplicity_mul_of_forall_exists_ball
    {Ω U : Set E} (hΩ : Bornology.IsBounded Ω) {μ₁ μ₂ : Measure E} {c : ℝ≥0∞}
    (hball : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ μ₁ (ball x r) ≤ c * μ₂ (ball x r)) :
    μ₁ Ω ≤ (Besicovitch.multiplicity E : ℝ≥0∞) * c * μ₂ U :=
  measure_le_mul_of_forall_exists_ball (one_lt_goodτ E)
    (isEmpty_satelliteConfig_multiplicity E) hΩ hball

/-- Specialization of `Besicovitch.measure_le_multiplicity_mul_of_forall_exists_ball` to `c = 1`. -/
theorem measure_le_multiplicity_mul_of_forall_exists_ball_one
    {Ω U : Set E} (hΩ : Bornology.IsBounded Ω) {μ₁ μ₂ : Measure E}
    (hball : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ μ₁ (ball x r) ≤ μ₂ (ball x r)) :
    μ₁ Ω ≤ (Besicovitch.multiplicity E : ℝ≥0∞) * μ₂ U := by
  simpa using measure_le_multiplicity_mul_of_forall_exists_ball (c := 1) hΩ
    (fun x hx ↦ by simpa using hball x hx)

/-- Real-valued (`Measure.real`) two-measure open-ball Besicovitch covering inequality when
`μ₂ U ≠ ∞`. -/
theorem measureReal_le_multiplicity_mul_of_forall_exists_ball
    {Ω U : Set E} (hΩ : Bornology.IsBounded Ω) {μ₁ μ₂ : Measure E}
    {c : ℝ} (hc : 0 ≤ c) (hU : μ₂ U ≠ ∞)
    (hball : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧
      μ₁ (ball x r) ≤ ENNReal.ofReal c * μ₂ (ball x r)) :
    μ₁.real Ω ≤ (Besicovitch.multiplicity E : ℝ) * c * μ₂.real U := by
  have hle := measure_le_multiplicity_mul_of_forall_exists_ball hΩ hball
  have htop : (Besicovitch.multiplicity E : ℝ≥0∞) * ENNReal.ofReal c * μ₂ U ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hU
  have hreal := ENNReal.toReal_mono htop hle
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hc] using hreal

end NormedSpace

end Besicovitch

/-! ### Normalized unit-disc Lebesgue measure on `ℂ` and planar disc averaging -/

namespace MeasureTheory

section UnitDiscMeasure

/-- Normalized planar Lebesgue measure on `ℂ`, scaled by `π⁻¹` so that the open ball of radius
`r ≥ 0` has measure `ENNReal.ofReal (r ^ 2)` and the unit disc `Metric.ball (0 : ℂ) 1` has
measure `1`. -/
noncomputable def unitDiscMeasure : Measure ℂ :=
  (ENNReal.ofReal Real.pi)⁻¹ • volume

/-- Definitional unfolding of `MeasureTheory.unitDiscMeasure`. -/
theorem unitDiscMeasure_def :
    unitDiscMeasure = (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ) :=
  rfl

@[grind =]
theorem unitDiscMeasure_apply (s : Set ℂ) :
    unitDiscMeasure s = (ENNReal.ofReal Real.pi)⁻¹ * volume s :=
  rfl

/-- On `ℂ`, the open ball `Metric.ball z r` has `unitDiscMeasure` equal to
`ENNReal.ofReal (r ^ 2)` whenever `0 ≤ r`. -/
theorem unitDiscMeasure_ball (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    unitDiscMeasure (ball z r) = ENNReal.ofReal (r ^ 2) := by
  rw [unitDiscMeasure_apply, Complex.volume_ball]
  have hpi_eq : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hpi_ne_zero : ENNReal.ofReal Real.pi ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  rw [hpi_eq, mul_left_comm, ENNReal.inv_mul_cancel hpi_ne_zero ENNReal.ofReal_ne_top, mul_one,
    ENNReal.ofReal_pow hr]

/-- On `ℂ`, the closed ball `Metric.closedBall z r` has `unitDiscMeasure` equal to
`ENNReal.ofReal (r ^ 2)` whenever `0 ≤ r`. -/
theorem unitDiscMeasure_closedBall (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    unitDiscMeasure (closedBall z r) = ENNReal.ofReal (r ^ 2) := by
  rw [unitDiscMeasure_apply, Complex.volume_closedBall]
  have hpi_eq : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hpi_ne_zero : ENNReal.ofReal Real.pi ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  rw [hpi_eq, mul_left_comm, ENNReal.inv_mul_cancel hpi_ne_zero ENNReal.ofReal_ne_top, mul_one,
    ENNReal.ofReal_pow hr]

@[simp, grind =]
theorem unitDiscMeasure_ball_zero_one :
    unitDiscMeasure (ball (0 : ℂ) 1) = 1 := by
  rw [unitDiscMeasure_ball (0 : ℂ) zero_le_one]
  norm_num

/-- `unitDiscMeasure` is locally finite (and hence `SigmaFinite` and `SFinite`). -/
instance isLocallyFiniteMeasure_unitDiscMeasure : IsLocallyFiniteMeasure unitDiscMeasure := by
  refine ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩⟩
  rw [unitDiscMeasure_ball z zero_le_one]
  exact ENNReal.ofReal_lt_top

/-- Restriction of `unitDiscMeasure` to any open ball `Metric.ball z r` is a finite measure. -/
instance isFiniteMeasure_unitDiscMeasure_restrict_ball (z : ℂ) (r : ℝ) :
    IsFiniteMeasure (unitDiscMeasure.restrict (ball z r)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  rcases le_or_gt 0 r with hr | hr
  · rw [unitDiscMeasure_ball z hr]
    exact ENNReal.ofReal_lt_top
  · rw [ball_eq_empty.mpr hr.le, measure_empty]
    exact ENNReal.zero_lt_top

/-- Restriction of `unitDiscMeasure` to the unit disc `Metric.ball (0 : ℂ) 1` is a probability
measure. -/
instance isProbabilityMeasure_unitDiscMeasure_ball :
    IsProbabilityMeasure (unitDiscMeasure.restrict (ball (0 : ℂ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, unitDiscMeasure_ball_zero_one]

/-- Annular bound: `unitDiscMeasure (ball 0 1 \ ball 0 (1 - t)) ≤ ENNReal.ofReal (2 * t)` for
`0 ≤ t`. -/
private lemma unitDiscMeasure_ball_diff_ball_le {t : ℝ} (ht : 0 ≤ t) :
    unitDiscMeasure (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - t)) ≤ ENNReal.ofReal (2 * t) := by
  by_cases ht1 : 1 ≤ t
  · calc unitDiscMeasure (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - t))
        ≤ unitDiscMeasure (ball (0 : ℂ) 1) := measure_mono sdiff_subset
      _ = ENNReal.ofReal 1 := by rw [unitDiscMeasure_ball_zero_one]; simp
      _ ≤ ENNReal.ofReal (2 * t) := ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at ht1
    have hsub : ball (0 : ℂ) (1 - t) ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by linarith)
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      (by rw [unitDiscMeasure_ball _ (by linarith)]; exact ENNReal.ofReal_ne_top)]
    rw [unitDiscMeasure_ball_zero_one, unitDiscMeasure_ball _ (by linarith),
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

end UnitDiscMeasure

/-! ### Planar disc averaging lemma -/

section PlanarDiscAveraging

/-- The ball-incidence set `{(z, x) : dist z x < r}` is Borel measurable in `ℂ × ℂ`. -/
private lemma measurableSet_dist_lt (r : ℝ) :
    MeasurableSet {p : ℂ × ℂ | dist p.1 p.2 < r} :=
  isOpen_lt continuous_dist continuous_const |>.measurableSet

/-- Jointly measurable indicator for `(z, x)` with `z ∈ A`, `x ∈ B`, and `dist z x < r`. -/
private lemma measurable_ball_incidence_indicator {A B : Set ℂ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (r : ℝ) :
    Measurable (fun p : ℂ × ℂ ↦
      ({q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B)).indicator (1 : ℂ × ℂ → ℝ≥0∞) p) :=
  measurable_const.indicator ((measurableSet_dist_lt r).inter (hA.prod hB))

/-- Right section integral of the ball-incidence indicator. -/
private lemma lintegral_ball_incidence_right (μ : Measure ℂ) {A B : Set ℂ} (hB : MeasurableSet B)
    (r : ℝ) (z : ℂ) :
    ∫⁻ x, ({q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B)).indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, x)
      ∂μ = A.indicator (fun w ↦ μ (ball w r ∩ B)) z := by
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    have hfun : (fun x ↦
        ({q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B)).indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, x)) =
        (ball z r ∩ B).indicator (1 : ℂ → ℝ≥0∞) := by
      ext x
      by_cases hx : x ∈ ball z r ∩ B
      · have hp : (z, x) ∈ {q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B) :=
          ⟨by simpa only [mem_ofPred_eq, dist_comm] using mem_ball.mp hx.1, hz, hx.2⟩
        simp [hx, hp]
      · have hp : (z, x) ∉ {q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B) := by
          rintro ⟨h1, _, h2⟩
          exact hx ⟨mem_ball.mpr (by simpa only [mem_ofPred_eq, dist_comm] using h1), h2⟩
        simp [hx, hp]
    rw [hfun]
    exact lintegral_indicator_one (measurableSet_ball.inter hB)
  · rw [indicator_of_notMem hz]
    have hfun : (fun x ↦
        ({q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B)).indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, x)) =
        fun _ ↦ 0 := by
      ext x
      have hp : (z, x) ∉ {q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B) := fun h ↦ hz h.2.1
      simp [hp]
    simp [hfun]

/-- Left section integral of the ball-incidence indicator. -/
private lemma lintegral_ball_incidence_left (μ : Measure ℂ) {A B : Set ℂ} (hA : MeasurableSet A)
    (r : ℝ) (x : ℂ) :
    ∫⁻ z, ({q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B)).indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, x)
      ∂μ = B.indicator (fun w ↦ μ (ball w r ∩ A)) x := by
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    have hfun : (fun z ↦
        ({q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B)).indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, x)) =
        (ball x r ∩ A).indicator (1 : ℂ → ℝ≥0∞) := by
      ext z
      by_cases hz : z ∈ ball x r ∩ A
      · have hp : (z, x) ∈ {q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B) :=
          ⟨by simpa only [mem_ofPred_eq] using mem_ball.mp hz.1, hz.2, hx⟩
        simp [hz, hp]
      · have hp : (z, x) ∉ {q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B) := by
          rintro ⟨h1, h2, _⟩
          exact hz ⟨mem_ball.mpr (by simpa only [mem_ofPred_eq] using h1), h2⟩
        simp [hz, hp]
    rw [hfun]
    exact lintegral_indicator_one (measurableSet_ball.inter hA)
  · rw [indicator_of_notMem hx]
    have hfun : (fun z ↦
        ({q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B)).indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, x)) =
        fun _ ↦ 0 := by
      ext z
      have hp : (z, x) ∉ {q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B) := fun h ↦ hx h.2.2
      simp [hp]
    simp [hfun]

/-- Tonelli identity for ball incidence:
`∫⁻ z in A, ν (ball z r ∩ B) ∂μ = ∫⁻ x in B, μ (ball x r ∩ A) ∂ν`. -/
private lemma setLIntegral_measure_ball_inter_comm {μ ν : Measure ℂ} [SFinite μ] [SFinite ν]
    {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) (r : ℝ) :
    ∫⁻ z in A, ν (ball z r ∩ B) ∂μ = ∫⁻ x in B, μ (ball x r ∩ A) ∂ν := by
  let f : ℂ → ℂ → ℝ≥0∞ := fun z x ↦
    ({q : ℂ × ℂ | dist q.1 q.2 < r} ∩ (A ×ˢ B)).indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, x)
  have hf : Measurable (Function.uncurry f) := measurable_ball_incidence_indicator hA hB r
  calc ∫⁻ z in A, ν (ball z r ∩ B) ∂μ
      = ∫⁻ z, A.indicator (fun w ↦ ν (ball w r ∩ B)) z ∂μ := (lintegral_indicator hA _).symm
    _ = ∫⁻ z, ∫⁻ x, f z x ∂ν ∂μ := by
        simp_rw [f, lintegral_ball_incidence_right ν hB r]
    _ = ∫⁻ x, ∫⁻ z, f z x ∂μ ∂ν := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ x, B.indicator (fun w ↦ μ (ball w r ∩ A)) x ∂ν := by
        simp_rw [f, lintegral_ball_incidence_left μ hA r]
    _ = ∫⁻ x in B, μ (ball x r ∩ A) ∂ν := lintegral_indicator hB _

/-- The map `z ↦ unitDiscMeasure (ball z r ∩ B)` is measurable for measurable `B`. -/
private lemma measurable_unitDiscMeasure_ball_inter {B : Set ℂ} (hB : MeasurableSet B) (r : ℝ) :
    Measurable (fun z : ℂ ↦ unitDiscMeasure (ball z r ∩ B)) := by
  have h := (measurable_ball_incidence_indicator MeasurableSet.univ hB r).lintegral_prod_right'
    (ν := unitDiscMeasure)
  simpa only [lintegral_ball_incidence_right unitDiscMeasure hB r, indicator_univ] using h

/-- Triangle-inequality helper: `ball x r ⊆ ball 0 1` whenever `x ∈ ball 0 (1 - r)`. -/
private lemma ball_subset_unitDisc_of_mem {x : ℂ} {r : ℝ} (hx : x ∈ ball (0 : ℂ) (1 - r)) :
    ball x r ⊆ ball (0 : ℂ) 1 := by
  intro y hy
  rw [mem_ball, dist_zero_right]
  have hyx : dist y x < r := mem_ball.mp hy
  have hx0 : ‖x‖ < 1 - r := by simpa only [mem_ball, dist_zero_right] using hx
  have htri : dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
  rw [dist_zero_right, dist_zero_right] at htri
  linarith

/-- Step 1 of planar disc averaging: Markov + Tonelli bound on the bad-coverage subset
`E' := {z ∈ ball 0 (1 - 2 * r) | unitDiscMeasure (ball z r \ S) < ofReal ((1 - ε) * r ^ 2)}`. -/
private lemma unitDiscMeasure_badCoverage_le
    {S : Set ℂ} (hS_meas : MeasurableSet S) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε1 : ε < 1) :
    let A : Set ℂ := ball (0 : ℂ) (1 - 2 * r)
    let E' : Set ℂ :=
      {z ∈ A | unitDiscMeasure (ball z r \ S) < ENNReal.ofReal ((1 - ε) * r ^ 2)}
    MeasurableSet E' ∧ unitDiscMeasure E' ≤ ENNReal.ofReal ε⁻¹ * unitDiscMeasure S := by
  intro A E'
  have hA_meas : MeasurableSet A := measurableSet_ball
  have hE'_meas : MeasurableSet E' := by
    have hfun : Measurable (fun z : ℂ ↦ unitDiscMeasure (ball z r \ S)) := by
      simpa only [sdiff_eq] using measurable_unitDiscMeasure_ball_inter hS_meas.compl r
    exact hA_meas.inter (measurableSet_lt hfun measurable_const)
  refine ⟨hE'_meas, ?_⟩
  have hlow : ∀ z ∈ E', ENNReal.ofReal (ε * r ^ 2) ≤ unitDiscMeasure (ball z r ∩ S) := by
    intro z hz
    have hadd : unitDiscMeasure (ball z r) =
        unitDiscMeasure (ball z r ∩ S) + unitDiscMeasure (ball z r \ S) := by
      rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (measurableSet_ball.diff hS_meas), inter_union_sdiff]
    have hball_eq : unitDiscMeasure (ball z r) =
        ENNReal.ofReal (ε * r ^ 2) + ENNReal.ofReal ((1 - ε) * r ^ 2) := by
      rw [unitDiscMeasure_ball z hr.le,
        ← ENNReal.ofReal_add (by positivity) (by nlinarith [sq_nonneg r])]
      congr 1; ring
    by_contra hnot
    push Not at hnot
    have hsum_lt := ENNReal.add_lt_add hnot hz.2
    rw [← hadd, hball_eq] at hsum_lt
    exact lt_irrefl _ hsum_lt
  have hint_le :
      ENNReal.ofReal (ε * r ^ 2) * unitDiscMeasure E' ≤
        ENNReal.ofReal (r ^ 2) * unitDiscMeasure S := by
    calc ENNReal.ofReal (ε * r ^ 2) * unitDiscMeasure E'
        = ∫⁻ _ in E', ENNReal.ofReal (ε * r ^ 2) ∂unitDiscMeasure := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in E', unitDiscMeasure (ball z r ∩ S) ∂unitDiscMeasure :=
          setLIntegral_mono' hE'_meas hlow
      _ ≤ ∫⁻ z in A, unitDiscMeasure (ball z r ∩ S) ∂unitDiscMeasure :=
          lintegral_mono_set (fun _ hz ↦ hz.1)
      _ = ∫⁻ x in S, unitDiscMeasure (ball x r ∩ A) ∂unitDiscMeasure :=
          setLIntegral_measure_ball_inter_comm hA_meas hS_meas r
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal (r ^ 2) ∂unitDiscMeasure := by
          refine setLIntegral_mono' hS_meas fun x _ ↦ ?_
          exact (measure_mono inter_subset_left).trans_eq (unitDiscMeasure_ball x hr.le)
      _ = ENNReal.ofReal (r ^ 2) * unitDiscMeasure S := setLIntegral_const S _
  have hr2_ne : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
  have hε_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hcancel : ENNReal.ofReal ε * unitDiscMeasure E' ≤ unitDiscMeasure S := by
    have hmul : ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ε * unitDiscMeasure E') ≤
        ENNReal.ofReal (r ^ 2) * unitDiscMeasure S := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 2)), ← ENNReal.ofReal_mul hε.le]
      exact hint_le
    exact (ENNReal.mul_le_mul_iff_right hr2_ne ENNReal.ofReal_ne_top).mp hmul
  calc unitDiscMeasure E'
      = (ENNReal.ofReal ε)⁻¹ * (ENNReal.ofReal ε * unitDiscMeasure E') := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε_ne ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal ε)⁻¹ * unitDiscMeasure S := by gcongr
    _ = ENNReal.ofReal ε⁻¹ * unitDiscMeasure S := by rw [ENNReal.ofReal_inv_of_pos hε]

/-- Step 2 of planar disc averaging: Tonelli comparison of `μ₂` on the good set `G = A \ E'`
against `μ₁ (ball 0 1)` without assuming `SigmaFinite μ₁` or `SigmaFinite μ₂`. -/
private lemma mul_measure_goodSet_le
    {S : Set ℂ} (hS_meas : MeasurableSet S) {r ε : ℝ} (hr : 0 < r) (hε1 : ε < 1)
    {μ₁ μ₂ : Measure ℂ} (htop : μ₁ (ball (0 : ℂ) 1) ≠ ∞)
    (hle : ∀ x ∈ ball (0 : ℂ) (1 - r) \ S, μ₂ (ball x r) ≤ μ₁ (ball x r))
    {G : Set ℂ} (hG_meas : MeasurableSet G) (hG_sub : G ⊆ ball (0 : ℂ) (1 - 2 * r))
    (hG_good : ∀ z ∈ G, ENNReal.ofReal ((1 - ε) * r ^ 2) ≤ unitDiscMeasure (ball z r \ S)) :
    ENNReal.ofReal (1 - ε) * μ₂ G ≤ μ₁ (ball (0 : ℂ) 1) := by
  let B : Set ℂ := ball (0 : ℂ) (1 - r) \ S
  have hB_meas : MeasurableSet B := measurableSet_ball.diff hS_meas
  have hball_sub_B : ∀ z ∈ G, ball z r \ S ⊆ B := by
    intro z hz x hx
    refine ⟨?_, hx.2⟩
    rw [mem_ball, dist_zero_right]
    have hxz : dist x z < r := mem_ball.mp hx.1
    have hz0 : ‖z‖ < 1 - 2 * r := by simpa only [mem_ball, dist_zero_right] using hG_sub hz
    have htri : dist x 0 ≤ dist x z + dist z 0 := dist_triangle x z 0
    rw [dist_zero_right, dist_zero_right] at htri
    linarith
  have hG_cover : ∀ z ∈ G, ∃ x ∈ B, z ∈ ball x r := by
    intro z hz
    have hpos : 0 < unitDiscMeasure (ball z r \ S) :=
      (ENNReal.ofReal_pos.mpr (by nlinarith [sq_pos_of_pos hr])).trans_le (hG_good z hz)
    have hne : (ball z r \ S).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hball_sub_B z hz hx, mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp hx.1)⟩
  let μ₂G : Measure ℂ := μ₂.restrict G
  have hSigmaFin : SigmaFinite μ₂G := by
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : B ↦ ball x.1 r) (fun _ ↦ isOpen_ball)
    refine Measure.sigmaFinite_of_countable (hT_count.image (fun x : B ↦ ball x.1 r) |>.insert Gᶜ)
      ?_ ?_
    · rintro s (rfl | ⟨x, _, rfl⟩)
      · rw [Measure.restrict_apply hG_meas.compl, compl_inter_self, measure_empty]
        exact ENNReal.zero_lt_top
      · calc μ₂G (ball x.1 r)
            = μ₂ (ball x.1 r ∩ G) := Measure.restrict_apply measurableSet_ball
          _ ≤ μ₂ (ball x.1 r) := measure_mono inter_subset_left
          _ ≤ μ₁ (ball x.1 r) := hle x.1 x.2
          _ ≤ μ₁ (ball (0 : ℂ) 1) := measure_mono (ball_subset_unitDisc_of_mem x.2.1)
          _ < ∞ := lt_top_iff_ne_top.mpr htop
    · ext z
      simp only [mem_sUnion, mem_univ, iff_true]
      by_cases hzG : z ∈ G
      · obtain ⟨x, hxB, hzx⟩ := hG_cover z hzG
        have hz_mem : z ∈ ⋃ i : B, ball i.1 r := mem_iUnion.mpr ⟨⟨x, hxB⟩, hzx⟩
        rw [← hT_eq] at hz_mem
        obtain ⟨i, hiT, hzi⟩ := mem_iUnion₂.mp hz_mem
        exact ⟨ball i.1 r, mem_insert_of_mem _ ⟨i, hiT, rfl⟩, hzi⟩
      · exact ⟨Gᶜ, mem_insert _ _, hzG⟩
  have hswap₁ : ∫⁻ x in B, μ₁ (ball x r ∩ ball (0 : ℂ) 1) ∂unitDiscMeasure =
      ∫⁻ z in ball (0 : ℂ) 1, unitDiscMeasure (ball z r ∩ B) ∂(μ₁.restrict (ball (0 : ℂ) 1)) := by
    have : IsFiniteMeasure (μ₁.restrict (ball (0 : ℂ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr htop⟩
    rw [setLIntegral_measure_ball_inter_comm (μ := μ₁.restrict (ball (0 : ℂ) 1))
      (ν := unitDiscMeasure) (A := ball (0 : ℂ) 1) measurableSet_ball hB_meas r]
    refine setLIntegral_congr_fun hB_meas fun x _ ↦ ?_
    rw [Measure.restrict_apply (measurableSet_ball.inter measurableSet_ball), inter_assoc,
      inter_self]
  have hstep2 :
      ENNReal.ofReal ((1 - ε) * r ^ 2) * μ₂ G ≤ ENNReal.ofReal (r ^ 2) * μ₁ (ball (0 : ℂ) 1) := by
    calc ENNReal.ofReal ((1 - ε) * r ^ 2) * μ₂ G
        = ENNReal.ofReal ((1 - ε) * r ^ 2) * μ₂G G := by
            rw [Measure.restrict_apply hG_meas, inter_self]
      _ = ∫⁻ _ in G, ENNReal.ofReal ((1 - ε) * r ^ 2) ∂μ₂G := (setLIntegral_const G _).symm
      _ ≤ ∫⁻ z in G, unitDiscMeasure (ball z r ∩ B) ∂μ₂G := by
          refine setLIntegral_mono' hG_meas fun z hz ↦ ?_
          exact (hG_good z hz).trans (measure_mono fun x hx ↦ ⟨hx.1, hball_sub_B z hz hx⟩)
      _ = ∫⁻ x in B, μ₂G (ball x r ∩ G) ∂unitDiscMeasure :=
          setLIntegral_measure_ball_inter_comm hG_meas hB_meas r
      _ ≤ ∫⁻ x in B, μ₁ (ball x r ∩ ball (0 : ℂ) 1) ∂unitDiscMeasure := by
          refine setLIntegral_mono' hB_meas fun x hx ↦ ?_
          calc μ₂G (ball x r ∩ G)
              = μ₂ (ball x r ∩ G) := by
                  rw [Measure.restrict_apply (measurableSet_ball.inter hG_meas), inter_assoc,
                    inter_self]
            _ ≤ μ₂ (ball x r) := measure_mono inter_subset_left
            _ ≤ μ₁ (ball x r) := hle x hx
            _ = μ₁ (ball x r ∩ ball (0 : ℂ) 1) := by
                rw [inter_eq_left.mpr (ball_subset_unitDisc_of_mem hx.1)]
      _ = ∫⁻ z in ball (0 : ℂ) 1,
            unitDiscMeasure (ball z r ∩ B) ∂(μ₁.restrict (ball (0 : ℂ) 1)) := hswap₁
      _ ≤ ∫⁻ _ in ball (0 : ℂ) 1,
            ENNReal.ofReal (r ^ 2) ∂(μ₁.restrict (ball (0 : ℂ) 1)) := by
          refine setLIntegral_mono' measurableSet_ball fun z _ ↦ ?_
          exact (measure_mono inter_subset_left).trans_eq (unitDiscMeasure_ball z hr.le)
      _ = ENNReal.ofReal (r ^ 2) * μ₁ (ball (0 : ℂ) 1) := by
          rw [setLIntegral_const, Measure.restrict_apply measurableSet_ball, inter_self]
  have hr2_ne : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'
  have hmul : ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (1 - ε) * μ₂ G) ≤
      ENNReal.ofReal (r ^ 2) * μ₁ (ball (0 : ℂ) 1) := by
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 2)), ← ENNReal.ofReal_mul (by linarith)]
    exact hstep2
  exact (ENNReal.mul_le_mul_iff_right hr2_ne ENNReal.ofReal_ne_top).mp hmul

/-- **Planar Disc Averaging Lemma.** Let `S : Set ℂ` be measurable, let `0 < r`, let `0 < ε`, and
let `μ₁ μ₂ : Measure ℂ` be arbitrary measures (with no `[SigmaFinite]` assumption). If
`μ₂ (Metric.ball x r) ≤ μ₁ (Metric.ball x r)` for every `x ∈ Metric.ball (0 : ℂ) (1 - r) \ S`,
then there exists a measurable set `E ⊆ Metric.ball (0 : ℂ) 1` such that:
1. `unitDiscMeasure E ≤ ENNReal.ofReal ε⁻¹ * (unitDiscMeasure S + ENNReal.ofReal (4 * r))`;
2. `ENNReal.ofReal (1 - ε) * μ₂ (Metric.ball (0 : ℂ) 1 \ E) ≤ μ₁ (Metric.ball (0 : ℂ) 1)`. -/
theorem exists_exceptional_set_unitDisc_le_of_forall_ball_le
    {S : Set ℂ} (hS_meas : MeasurableSet S)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {μ₁ μ₂ : Measure ℂ}
    (hle : ∀ x ∈ ball (0 : ℂ) (1 - r) \ S, μ₂ (ball x r) ≤ μ₁ (ball x r)) :
    ∃ E : Set ℂ, MeasurableSet E ∧ E ⊆ ball (0 : ℂ) 1 ∧
      unitDiscMeasure E ≤ ENNReal.ofReal ε⁻¹ * (unitDiscMeasure S + ENNReal.ofReal (4 * r)) ∧
      ENNReal.ofReal (1 - ε) * μ₂ (ball (0 : ℂ) 1 \ E) ≤ μ₁ (ball (0 : ℂ) 1) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, MeasurableSet.empty, empty_subset _, by simp, ?_⟩
    simp [ENNReal.ofReal_of_nonpos (show 1 - ε ≤ 0 by linarith)]
  push Not at hε1
  by_cases hr4 : 1 / 4 ≤ r
  · refine ⟨ball (0 : ℂ) 1, measurableSet_ball, Subset.rfl, ?_, by simp⟩
    have hε_inv_ge : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
    calc unitDiscMeasure (ball (0 : ℂ) 1)
        = ENNReal.ofReal 1 := by rw [unitDiscMeasure_ball_zero_one]; simp
      _ ≤ ENNReal.ofReal (ε⁻¹ * (4 * r)) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (4 * r) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)
      _ ≤ ENNReal.ofReal ε⁻¹ * (unitDiscMeasure S + ENNReal.ofReal (4 * r)) := by
          gcongr; exact le_add_self
  push Not at hr4
  by_cases htop : μ₁ (ball (0 : ℂ) 1) = ∞
  · exact ⟨∅, MeasurableSet.empty, empty_subset _, by simp, by rw [htop]; exact le_top⟩
  let A : Set ℂ := ball (0 : ℂ) (1 - 2 * r)
  let E' : Set ℂ := {z ∈ A | unitDiscMeasure (ball z r \ S) < ENNReal.ofReal ((1 - ε) * r ^ 2)}
  let E : Set ℂ := E' ∪ (ball (0 : ℂ) 1 \ A)
  have hA_sub : A ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by linarith)
  obtain ⟨hE'_meas, hE'_le⟩ := unitDiscMeasure_badCoverage_le hS_meas hr hε hε1
  have hE_meas : MeasurableSet E := hE'_meas.union (measurableSet_ball.diff measurableSet_ball)
  have hE_sub : E ⊆ ball (0 : ℂ) 1 := union_subset (fun _ hz ↦ hA_sub hz.1) sdiff_subset
  have hE_bound :
      unitDiscMeasure E ≤ ENNReal.ofReal ε⁻¹ * (unitDiscMeasure S + ENNReal.ofReal (4 * r)) := by
    have hann : unitDiscMeasure (ball (0 : ℂ) 1 \ A) ≤ ENNReal.ofReal (4 * r) := by
      simpa only [A, show 2 * (2 * r) = 4 * r by ring] using
        unitDiscMeasure_ball_diff_ball_le (t := 2 * r) (by linarith)
    have h1_le_inv : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε⁻¹ := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hε).mpr hε1.le)
    calc unitDiscMeasure E
        ≤ unitDiscMeasure E' + unitDiscMeasure (ball (0 : ℂ) 1 \ A) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ε⁻¹ * unitDiscMeasure S + ENNReal.ofReal (4 * r) :=
          add_le_add hE'_le hann
      _ ≤ ENNReal.ofReal ε⁻¹ * unitDiscMeasure S +
            ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (4 * r) := by
          gcongr
          calc ENNReal.ofReal (4 * r) = 1 * ENNReal.ofReal (4 * r) := (one_mul _).symm
            _ ≤ ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (4 * r) := by gcongr
      _ = ENNReal.ofReal ε⁻¹ * (unitDiscMeasure S + ENNReal.ofReal (4 * r)) :=
          (mul_add _ _ _).symm
  have hdiff_eq : ball (0 : ℂ) 1 \ E = A \ E' := by
    ext z
    simp only [E, mem_sdiff, mem_union, not_or, not_and, not_not]
    exact ⟨fun ⟨hz1, h1, h2⟩ ↦ ⟨h2 hz1, h1⟩, fun ⟨hzA, h1⟩ ↦ ⟨hA_sub hzA, h1, fun _ ↦ hzA⟩⟩
  refine ⟨E, hE_meas, hE_sub, hE_bound, ?_⟩
  rw [hdiff_eq]
  refine mul_measure_goodSet_le hS_meas hr hε1 htop hle (measurableSet_ball.diff hE'_meas)
    sdiff_subset fun z hz ↦ ?_
  have hnot : ¬ (z ∈ A ∧ unitDiscMeasure (ball z r \ S) < ENNReal.ofReal ((1 - ε) * r ^ 2)) :=
    hz.2
  push Not at hnot
  exact hnot hz.1

/-- Corollary of `exists_exceptional_set_unitDisc_le_of_forall_ball_le` with the relaxed `6 * r`
annular constant. -/
theorem exists_exceptional_set_unitDisc_le_six_of_forall_ball_le
    {S : Set ℂ} (hS_meas : MeasurableSet S)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {μ₁ μ₂ : Measure ℂ}
    (hle : ∀ x ∈ ball (0 : ℂ) (1 - r) \ S, μ₂ (ball x r) ≤ μ₁ (ball x r)) :
    ∃ E : Set ℂ, MeasurableSet E ∧ E ⊆ ball (0 : ℂ) 1 ∧
      unitDiscMeasure E ≤ ENNReal.ofReal ε⁻¹ * (unitDiscMeasure S + ENNReal.ofReal (6 * r)) ∧
      ENNReal.ofReal (1 - ε) * μ₂ (ball (0 : ℂ) 1 \ E) ≤ μ₁ (ball (0 : ℂ) 1) := by
  obtain ⟨E, hE_meas, hE_sub, hE_u, hE_μ⟩ :=
    exists_exceptional_set_unitDisc_le_of_forall_ball_le hS_meas hr hε hle
  refine ⟨E, hE_meas, hE_sub, hE_u.trans ?_, hE_μ⟩
  gcongr
  linarith

end PlanarDiscAveraging

/-! ### Combined Besicovitch and disc-averaging theorem with shared bad locus -/

section CombinedBesicovitchDiscAveraging

/-- The bad locus `discBadLocus S r` of points `x ∈ Metric.ball (0 : ℂ) 1` whose `r / 2`-ball
intersected with `Metric.ball (0 : ℂ) (1 - r)` lies entirely inside `S`. -/
def discBadLocus (S : Set ℂ) (r : ℝ) : Set ℂ :=
  {x ∈ ball (0 : ℂ) 1 | ball x (r / 2) ∩ ball (0 : ℂ) (1 - r) ⊆ S}

/-- Definitional unfolding of `MeasureTheory.discBadLocus`. -/
theorem discBadLocus_def (S : Set ℂ) (r : ℝ) :
    discBadLocus S r = {x ∈ ball (0 : ℂ) 1 | ball x (r / 2) ∩ ball (0 : ℂ) (1 - r) ⊆ S} :=
  rfl

@[simp, grind =]
theorem mem_discBadLocus_iff {S : Set ℂ} {r : ℝ} {x : ℂ} :
    x ∈ discBadLocus S r ↔
      x ∈ ball (0 : ℂ) 1 ∧ ball x (r / 2) ∩ ball (0 : ℂ) (1 - r) ⊆ S :=
  Iff.rfl

/-- `discBadLocus S r` is contained in the unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem discBadLocus_subset (S : Set ℂ) (r : ℝ) :
    discBadLocus S r ⊆ ball (0 : ℂ) 1 :=
  fun _ hx ↦ hx.1

/-- The complement of `discBadLocus S r` inside `ball 0 1` equals the open set
`ball 0 1 ∩ thickening (r / 2) (ball 0 (1 - r) \ S)`. -/
private lemma ball_diff_discBadLocus_eq (S : Set ℂ) (r : ℝ) :
    ball (0 : ℂ) 1 \ discBadLocus S r =
      ball (0 : ℂ) 1 ∩ Metric.thickening (r / 2) (ball (0 : ℂ) (1 - r) \ S) := by
  ext x
  simp only [mem_sdiff, mem_discBadLocus_iff, mem_inter_iff,
    Metric.mem_thickening_iff_exists_edist_lt]
  constructor
  · rintro ⟨hx1, hnot⟩
    refine ⟨hx1, ?_⟩
    have hnsub : ¬ (ball x (r / 2) ∩ ball (0 : ℂ) (1 - r) ⊆ S) := fun h ↦ hnot ⟨hx1, h⟩
    rw [not_subset] at hnsub
    obtain ⟨y, ⟨hyx, hy1r⟩, hyS⟩ := hnsub
    refine ⟨y, ⟨hy1r, hyS⟩, ?_⟩
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
    simpa only [mem_ball, dist_comm] using hyx
  · rintro ⟨hx1, y, ⟨hy1r, hyS⟩, hed⟩
    refine ⟨hx1, fun ⟨_, hsub⟩ ↦ hyS (hsub ⟨?_, hy1r⟩)⟩
    rw [mem_ball, dist_comm]
    rw [edist_dist] at hed
    have hr_pos : 0 < r / 2 := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hed
      exact not_lt_zero hed
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hed

/-- `discBadLocus S r` is Borel measurable for every subset `S : Set ℂ` (without requiring
`MeasurableSet S`) and every `r : ℝ`. -/
theorem measurableSet_discBadLocus (S : Set ℂ) (r : ℝ) :
    MeasurableSet (discBadLocus S r) := by
  have heq : discBadLocus S r =
      ball (0 : ℂ) 1 \ Metric.thickening (r / 2) (ball (0 : ℂ) (1 - r) \ S) := by
    have h := ball_diff_discBadLocus_eq S r
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, fun ht ↦ ?_⟩
      have hmem : x ∈ ball (0 : ℂ) 1 \ discBadLocus S r := by rw [h]; exact ⟨hx.1, ht⟩
      exact hmem.2 hx
    · rintro ⟨hx1, hnt⟩
      by_contra hnot
      have hmem : x ∈ ball (0 : ℂ) 1 ∩ Metric.thickening (r / 2) (ball (0 : ℂ) (1 - r) \ S) := by
        rw [← h]; exact ⟨hx1, hnot⟩
      exact hnt hmem.2
  rw [heq]
  exact measurableSet_ball.diff Metric.isOpen_thickening.measurableSet

/-- A `4 × 4` planar grid of 16 open discs of radius `r / 2` covers the open disc `ball y r` for
every `y : ℂ` and `r > 0`. -/
private lemma ball_subset_biUnion_grid (y : ℂ) {r : ℝ} (hr : 0 < r) :
    ball y r ⊆ ⋃ p : Fin 4 × Fin 4,
      ball (y + Complex.ofReal ((2 * (p.1 : ℝ) - 3) * (r / 4)) +
        Complex.ofReal ((2 * (p.2 : ℝ) - 3) * (r / 4)) * Complex.I) (r / 2) := by
  intro w hw
  have hdist : ‖w - y‖ < r := by simpa only [mem_ball, dist_eq_norm] using hw
  have hcoord : ∀ t : ℝ, |t| < r → ∃ k : Fin 4, |t - (2 * (k : ℝ) - 3) * (r / 4)| ≤ r / 4 := by
    intro t ht
    rw [abs_lt] at ht
    by_cases h1 : t < -r / 2
    · exact ⟨0, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
    · by_cases h2 : t < 0
      · exact ⟨1, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
      · by_cases h3 : t < r / 2
        · exact ⟨2, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
        · exact ⟨3, abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
  obtain ⟨k₁, hk₁⟩ := hcoord (w - y).re ((Complex.abs_re_le_norm (w - y)).trans_lt hdist)
  obtain ⟨k₂, hk₂⟩ := hcoord (w - y).im ((Complex.abs_im_le_norm (w - y)).trans_lt hdist)
  refine mem_iUnion.mpr ⟨(k₁, k₂), ?_⟩
  rw [mem_ball, dist_eq_norm]
  let z : ℂ := w - (y + Complex.ofReal ((2 * (k₁ : ℝ) - 3) * (r / 4)) +
    Complex.ofReal ((2 * (k₂ : ℝ) - 3) * (r / 4)) * Complex.I)
  change ‖z‖ < r / 2
  have hz_re : z.re = (w - y).re - (2 * (k₁ : ℝ) - 3) * (r / 4) := by simp [z]; ring
  have hz_im : z.im = (w - y).im - (2 * (k₂ : ℝ) - 3) * (r / 4) := by simp [z]; ring
  have hsq : ‖z‖ ^ 2 < (r / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hz_re, hz_im]
    have h1 : ((w - y).re - (2 * (k₁ : ℝ) - 3) * (r / 4)) ^ 2 ≤ (r / 4) ^ 2 := by
      simpa using sq_le_sq.mpr (hk₁.trans_eq (abs_of_nonneg (by linarith)).symm)
    have h2 : ((w - y).im - (2 * (k₂ : ℝ) - 3) * (r / 4)) ^ 2 ≤ (r / 4) ^ 2 := by
      simpa using sq_le_sq.mpr (hk₂.trans_eq (abs_of_nonneg (by linarith)).symm)
    nlinarith
  nlinarith [norm_nonneg z]

/-- **Combined Besicovitch–Disc Averaging, Part (1) (explicit constant).** For all
`r ∈ Set.Ioo (0 : ℝ) 1`, all `S : Set ℂ`, and all measures `μ₁ μ₂ : Measure ℂ`, if
`μ₁ (Metric.ball x r) ≤ μ₂ (Metric.ball x r)` for every `x ∈ Metric.ball (0 : ℂ) (1 - r) \ S`,
then `μ₁ (Metric.ball (0 : ℂ) 1 \ discBadLocus S r) ≤ (16 * Besicovitch.multiplicity ℂ : ℝ≥0∞) *
μ₂ (Metric.ball (0 : ℂ) 1)`. -/
theorem measure_diff_discBadLocus_le
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {S : Set ℂ} {μ₁ μ₂ : Measure ℂ}
    (hle : ∀ x ∈ ball (0 : ℂ) (1 - r) \ S, μ₁ (ball x r) ≤ μ₂ (ball x r)) :
    μ₁ (ball (0 : ℂ) 1 \ discBadLocus S r) ≤
      ((16 * Besicovitch.multiplicity ℂ : ℕ) : ℝ≥0∞) * μ₂ (ball (0 : ℂ) 1) := by
  let Ω : Set ℂ := ball (0 : ℂ) 1 \ discBadLocus S r
  let Ω' : Set ℂ := ball (0 : ℂ) (1 - r) \ S
  have hΩ_sub : Ω ⊆ ⋃ y ∈ Ω', ball y (r / 2) := by
    intro x hx
    change x ∈ ball (0 : ℂ) 1 \ discBadLocus S r at hx
    rw [ball_diff_discBadLocus_eq, mem_inter_iff,
      Metric.mem_thickening_iff_exists_edist_lt] at hx
    obtain ⟨_, y, hy, hed⟩ := hx
    refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    rw [mem_ball]
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr.1)).mp hed
  let pkg : Besicovitch.BallPackage Ω' ℂ :=
    { c := fun y ↦ y.1
      r := fun _ ↦ r / 2
      rpos := fun _ ↦ half_pos hr.1
      r_bound := r / 2
      r_le := fun _ ↦ le_rfl }
  obtain ⟨u, hdisj, hcov⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ ℂ) (Besicovitch.isEmpty_satelliteConfig_multiplicity ℂ) pkg
  have hcount : ∀ i : Fin (Besicovitch.multiplicity ℂ), (u i).Countable := fun i ↦
    (hdisj i).countable_of_nonempty_interior fun j _ ↦
      (nonempty_ball.2 (pkg.rpos j)).mono ball_subset_interior_closedBall
  have hΩ_cov : Ω ⊆ ⋃ i : Fin (Besicovitch.multiplicity ℂ), ⋃ y ∈ u i, ball y.1 r := by
    intro x hx
    obtain ⟨y, hyΩ', hxy⟩ := mem_iUnion₂.mp (hΩ_sub hx)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨⟨y, hyΩ'⟩, rfl⟩)
    obtain ⟨j, hj_mem, hyj⟩ := mem_iUnion₂.mp hi
    refine mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, hj_mem, ?_⟩⟩
    change dist y j.1 < r / 2 at hyj
    rw [mem_ball] at hxy ⊢
    exact (dist_triangle x y j.1).trans_lt (by linarith)
  let shift : Fin 4 × Fin 4 → ℂ := fun p ↦
    Complex.ofReal ((2 * (p.1 : ℝ) - 3) * (r / 4)) +
      Complex.ofReal ((2 * (p.2 : ℝ) - 3) * (r / 4)) * Complex.I
  have hfam : ∀ i : Fin (Besicovitch.multiplicity ℂ),
      μ₁ (⋃ y ∈ u i, ball y.1 r) ≤ (16 : ℝ≥0∞) * μ₂ (ball (0 : ℂ) 1) := by
    intro i
    have : Countable (u i) := (hcount i).to_subtype
    have hgrid_le : ∀ y : u i,
        μ₂ (ball y.1.1 r) ≤
          ∑ p : Fin 4 × Fin 4, μ₂ (ball y.1.1 r ∩ ball (y.1.1 + shift p) (r / 2)) := by
      intro y
      have hsub : ball y.1.1 r ⊆
          ⋃ p : Fin 4 × Fin 4, (ball y.1.1 r ∩ ball (y.1.1 + shift p) (r / 2)) := by
        intro w hw
        obtain ⟨p, hp⟩ := mem_iUnion.mp (ball_subset_biUnion_grid y.1.1 hr.1 hw)
        exact mem_iUnion.mpr ⟨p, hw, by simpa only [shift, add_assoc] using hp⟩
      exact (measure_mono hsub).trans (measure_iUnion_fintype_le μ₂ _)
    have hp_le : ∀ p : Fin 4 × Fin 4,
        ∑' y : u i, μ₂ (ball y.1.1 r ∩ ball (y.1.1 + shift p) (r / 2)) ≤ μ₂ (ball (0 : ℂ) 1) := by
      intro p
      have hdisj_p : Pairwise (Function.onFun Disjoint fun y : u i ↦
          ball y.1.1 r ∩ ball (y.1.1 + shift p) (r / 2)) := by
        intro a b hab
        have hcb : Disjoint (closedBall a.1.1 (r / 2)) (closedBall b.1.1 (r / 2)) :=
          hdisj i a.2 b.2 (Subtype.coe_injective.ne hab)
        have htrans :
            Disjoint (ball (a.1.1 + shift p) (r / 2)) (ball (b.1.1 + shift p) (r / 2)) := by
          rw [Set.disjoint_left]
          intro z hza hzb
          have hz'a : z - shift p ∈ closedBall a.1.1 (r / 2) := by
            rw [mem_closedBall, dist_eq_norm, sub_right_comm]
            exact (by simpa only [mem_ball, dist_eq_norm, sub_add_eq_sub_sub] using hza :
              ‖z - a.1.1 - shift p‖ < r / 2).le
          have hz'b : z - shift p ∈ closedBall b.1.1 (r / 2) := by
            rw [mem_closedBall, dist_eq_norm, sub_right_comm]
            exact (by simpa only [mem_ball, dist_eq_norm, sub_add_eq_sub_sub] using hzb :
              ‖z - b.1.1 - shift p‖ < r / 2).le
          exact Set.disjoint_left.mp hcb hz'a hz'b
        exact htrans.mono inter_subset_right inter_subset_right
      rw [← measure_iUnion hdisj_p (fun _ ↦ measurableSet_ball.inter measurableSet_ball)]
      exact measure_mono (iUnion_subset fun y ↦
        inter_subset_left.trans (ball_subset_unitDisc_of_mem y.1.2.1))
    calc μ₁ (⋃ y ∈ u i, ball y.1 r)
        = μ₁ (⋃ y : u i, ball y.1.1 r) := by rw [biUnion_eq_iUnion]
      _ ≤ ∑' y : u i, μ₁ (ball y.1.1 r) := measure_iUnion_le _
      _ ≤ ∑' y : u i, μ₂ (ball y.1.1 r) := tsum_le_tsum (fun y ↦ hle y.1.1 y.1.2)
      _ ≤ ∑' y : u i, ∑ p : Fin 4 × Fin 4,
            μ₂ (ball y.1.1 r ∩ ball (y.1.1 + shift p) (r / 2)) :=
          tsum_le_tsum hgrid_le
      _ = ∑ p : Fin 4 × Fin 4,
            ∑' y : u i, μ₂ (ball y.1.1 r ∩ ball (y.1.1 + shift p) (r / 2)) :=
          Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)
      _ ≤ ∑ _p : Fin 4 × Fin 4, μ₂ (ball (0 : ℂ) 1) := Finset.sum_le_sum fun p _ ↦ hp_le p
      _ = (16 : ℝ≥0∞) * μ₂ (ball (0 : ℂ) 1) := by norm_num
  calc μ₁ Ω
      ≤ μ₁ (⋃ i : Fin (Besicovitch.multiplicity ℂ), ⋃ y ∈ u i, ball y.1 r) :=
          measure_mono hΩ_cov
    _ ≤ ∑ i : Fin (Besicovitch.multiplicity ℂ), μ₁ (⋃ y ∈ u i, ball y.1 r) :=
        measure_iUnion_fintype_le μ₁ _
    _ ≤ ∑ _i : Fin (Besicovitch.multiplicity ℂ), (16 : ℝ≥0∞) * μ₂ (ball (0 : ℂ) 1) :=
        Finset.sum_le_sum fun i _ ↦ hfam i
    _ = ((16 * Besicovitch.multiplicity ℂ : ℕ) : ℝ≥0∞) * μ₂ (ball (0 : ℂ) 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_comm (Besicovitch.multiplicity ℂ : ℝ≥0∞)]
        norm_cast

/-- **Combined Besicovitch–Disc Averaging, Part (1) (existential universal constant).**
There exists an absolute constant `C₁ : ℝ≥0∞` with `0 < C₁` and `C₁ < ∞` such that for all
`r ∈ Set.Ioo (0 : ℝ) 1`, all `S ⊆ Metric.ball (0 : ℂ) 1`, and all measures `μ₁ μ₂ : Measure ℂ`,
if `μ₁ (Metric.ball x r) ≤ μ₂ (Metric.ball x r)` for all `x ∈ Metric.ball (0 : ℂ) (1 - r) \ S`,
then `μ₁ (Metric.ball (0 : ℂ) 1 \ discBadLocus S r) ≤ C₁ * μ₂ (Metric.ball (0 : ℂ) 1)`. -/
theorem exists_const_measure_diff_discBadLocus_le :
    ∃ C₁ : ℝ≥0∞, 0 < C₁ ∧ C₁ < ∞ ∧
      ∀ (r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      ∀ (S : Set ℂ), S ⊆ ball (0 : ℂ) 1 →
      ∀ (μ₁ μ₂ : Measure ℂ),
        (∀ x ∈ ball (0 : ℂ) (1 - r) \ S, μ₁ (ball x r) ≤ μ₂ (ball x r)) →
        μ₁ (ball (0 : ℂ) 1 \ discBadLocus S r) ≤ C₁ * μ₂ (ball (0 : ℂ) 1) := by
  have hmult_pos : 1 ≤ Besicovitch.multiplicity ℂ := by
    simpa using Besicovitch.card_le_multiplicity (E := ℂ) (s := {0}) (by simp) (by simp)
  refine ⟨((16 * Besicovitch.multiplicity ℂ : ℕ) : ℝ≥0∞), Nat.cast_pos.mpr (by omega),
    ENNReal.natCast_lt_top _, fun _ hr _ _ _ _ hle ↦ measure_diff_discBadLocus_le hr hle⟩

/-- Besicovitch measure bound for the `r`-thickening of the interior part of `discBadLocus S r`. -/
private lemma unitDiscMeasure_biUnion_ball_interior_badLocus_le
    {r : ℝ} (hr : 0 < r) {S : Set ℂ} :
    unitDiscMeasure (⋃ x ∈ discBadLocus S r ∩ ball (0 : ℂ) (1 - 3 * r / 2), ball x r) ≤
      ((9 * Besicovitch.multiplicity ℂ : ℕ) : ℝ≥0∞) * unitDiscMeasure S := by
  let B_in : Set ℂ := discBadLocus S r ∩ ball (0 : ℂ) (1 - 3 * r / 2)
  have hBin_sub_S : ∀ x ∈ B_in, ball x (r / 2) ⊆ S := by
    intro x hx y hy
    refine hx.1.2 ⟨hy, ?_⟩
    rw [mem_ball, dist_zero_right]
    have hyx : dist y x < r / 2 := mem_ball.mp hy
    have hx0 : ‖x‖ < 1 - 3 * r / 2 := by simpa only [mem_ball, dist_zero_right] using hx.2
    have htri : dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
    rw [dist_zero_right, dist_zero_right] at htri
    linarith
  let pkg : Besicovitch.BallPackage B_in ℂ :=
    { c := fun x ↦ x.1
      r := fun _ ↦ r / 2
      rpos := fun _ ↦ half_pos hr
      r_bound := r / 2
      r_le := fun _ ↦ le_rfl }
  obtain ⟨u, hdisj, hcov⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ ℂ) (Besicovitch.isEmpty_satelliteConfig_multiplicity ℂ) pkg
  have hcount : ∀ i : Fin (Besicovitch.multiplicity ℂ), (u i).Countable := fun i ↦
    (hdisj i).countable_of_nonempty_interior fun j _ ↦
      (nonempty_ball.2 (pkg.rpos j)).mono ball_subset_interior_closedBall
  have hU_sub : (⋃ x ∈ B_in, ball x r) ⊆
      ⋃ i : Fin (Besicovitch.multiplicity ℂ), ⋃ j ∈ u i, ball j.1 (3 * r / 2) := by
    intro z hz
    obtain ⟨x, hxBin, hzx⟩ := mem_iUnion₂.mp hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨⟨x, hxBin⟩, rfl⟩)
    obtain ⟨j, hj_mem, hxj⟩ := mem_iUnion₂.mp hi
    refine mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, hj_mem, ?_⟩⟩
    change dist x j.1 < r / 2 at hxj
    rw [mem_ball] at hzx ⊢
    exact (dist_triangle z x j.1).trans_lt (by linarith)
  have hfam : ∀ i : Fin (Besicovitch.multiplicity ℂ),
      unitDiscMeasure (⋃ j ∈ u i, ball j.1 (3 * r / 2)) ≤ (9 : ℝ≥0∞) * unitDiscMeasure S := by
    intro i
    have : Countable (u i) := (hcount i).to_subtype
    have hdisj_ball : Pairwise (Function.onFun Disjoint fun j : u i ↦ ball j.1.1 (r / 2)) :=
      fun a b hab ↦
        (hdisj i a.2 b.2 (Subtype.coe_injective.ne hab)).mono
          ball_subset_closedBall ball_subset_closedBall
    have h9 : ∀ z : ℂ,
        unitDiscMeasure (ball z (3 * r / 2)) = (9 : ℝ≥0∞) * unitDiscMeasure (ball z (r / 2)) := by
      intro z
      rw [unitDiscMeasure_ball z (by linarith), unitDiscMeasure_ball z (by linarith),
        show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    calc unitDiscMeasure (⋃ j ∈ u i, ball j.1 (3 * r / 2))
        = unitDiscMeasure (⋃ j : u i, ball j.1.1 (3 * r / 2)) := by rw [biUnion_eq_iUnion]
      _ ≤ ∑' j : u i, unitDiscMeasure (ball j.1.1 (3 * r / 2)) := measure_iUnion_le _
      _ = ∑' j : u i, (9 : ℝ≥0∞) * unitDiscMeasure (ball j.1.1 (r / 2)) := by simp_rw [h9]
      _ = (9 : ℝ≥0∞) * ∑' j : u i, unitDiscMeasure (ball j.1.1 (r / 2)) := ENNReal.tsum_mul_left
      _ = (9 : ℝ≥0∞) * unitDiscMeasure (⋃ j : u i, ball j.1.1 (r / 2)) := by
          rw [measure_iUnion hdisj_ball fun _ ↦ measurableSet_ball]
      _ ≤ (9 : ℝ≥0∞) * unitDiscMeasure S := by
          gcongr; exact iUnion_subset fun j ↦ hBin_sub_S j.1.1 j.1.2
  calc unitDiscMeasure (⋃ x ∈ B_in, ball x r)
      ≤ unitDiscMeasure
          (⋃ i : Fin (Besicovitch.multiplicity ℂ), ⋃ j ∈ u i, ball j.1 (3 * r / 2)) :=
        measure_mono hU_sub
    _ ≤ ∑ i : Fin (Besicovitch.multiplicity ℂ),
          unitDiscMeasure (⋃ j ∈ u i, ball j.1 (3 * r / 2)) :=
        measure_iUnion_fintype_le unitDiscMeasure _
    _ ≤ ∑ _i : Fin (Besicovitch.multiplicity ℂ), (9 : ℝ≥0∞) * unitDiscMeasure S :=
        Finset.sum_le_sum fun i _ ↦ hfam i
    _ = ((9 * Besicovitch.multiplicity ℂ : ℕ) : ℝ≥0∞) * unitDiscMeasure S := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_comm (Besicovitch.multiplicity ℂ : ℝ≥0∞)]
        norm_cast

/-- **Combined Besicovitch–Disc Averaging, Part (2) (explicit constant).** For all
`r ∈ Set.Ioo (0 : ℝ) 1`, all measurable `S : Set ℂ`, all `ε > 0`, and all measures
`μ₁ μ₂ : Measure ℂ`, if `μ₂ (Metric.ball x r) ≤ μ₁ (Metric.ball x r)` for every
`x ∈ Metric.ball (0 : ℂ) (1 - r) \ S`, then there exists a measurable set
`E ⊆ Metric.ball (0 : ℂ) 1` such that:
1. `unitDiscMeasure E ≤ ENNReal.ofReal ε⁻¹ * (((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞) *
   unitDiscMeasure S + ENNReal.ofReal (10 * r))`;
2. `ENNReal.ofReal (1 - ε) * μ₂ (Metric.ball (0 : ℂ) 1 \ E) ≤
   μ₁ (Metric.ball (0 : ℂ) 1 \ discBadLocus S r)`. -/
theorem exists_exceptional_set_diff_discBadLocus_le
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {S : Set ℂ} (hS_meas : MeasurableSet S)
    {ε : ℝ} (hε : 0 < ε) {μ₁ μ₂ : Measure ℂ}
    (hle : ∀ x ∈ ball (0 : ℂ) (1 - r) \ S, μ₂ (ball x r) ≤ μ₁ (ball x r)) :
    ∃ E : Set ℂ, MeasurableSet E ∧ E ⊆ ball (0 : ℂ) 1 ∧
      unitDiscMeasure E ≤ ENNReal.ofReal ε⁻¹ *
        (((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞) * unitDiscMeasure S +
          ENNReal.ofReal (10 * r)) ∧
      ENNReal.ofReal (1 - ε) * μ₂ (ball (0 : ℂ) 1 \ E) ≤
        μ₁ (ball (0 : ℂ) 1 \ discBadLocus S r) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, MeasurableSet.empty, empty_subset _, by simp, ?_⟩
    simp [ENNReal.ofReal_of_nonpos (show 1 - ε ≤ 0 by linarith)]
  push Not at hε1
  by_cases hr10 : 1 / 10 ≤ r
  · refine ⟨ball (0 : ℂ) 1, measurableSet_ball, Subset.rfl, ?_, by simp⟩
    have hε_inv_ge : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1.le
    calc unitDiscMeasure (ball (0 : ℂ) 1)
        = ENNReal.ofReal 1 := by rw [unitDiscMeasure_ball_zero_one]; simp
      _ ≤ ENNReal.ofReal (ε⁻¹ * (10 * r)) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (10 * r) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)
      _ ≤ ENNReal.ofReal ε⁻¹ *
            (((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞) * unitDiscMeasure S +
              ENNReal.ofReal (10 * r)) := by
          gcongr; exact le_add_self
  push Not at hr10
  let B : Set ℂ := discBadLocus S r
  let S' : Set ℂ := (⋃ x ∈ B, ball x r) ∩ ball (0 : ℂ) 1
  let S'' : Set ℂ := S ∪ S'
  have hS''_meas : MeasurableSet S'' :=
    hS_meas.union (((isOpen_biUnion fun _ _ ↦ isOpen_ball).inter isOpen_ball).measurableSet)
  have hS'_sub : S' ⊆ (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - 5 * r / 2)) ∪
      ⋃ x ∈ B ∩ ball (0 : ℂ) (1 - 3 * r / 2), ball x r := by
    rintro z ⟨hzU, hz1⟩
    obtain ⟨x, hxB, hzx⟩ := mem_iUnion₂.mp hzU
    by_cases hxin : x ∈ ball (0 : ℂ) (1 - 3 * r / 2)
    · exact Or.inr (mem_iUnion₂.mpr ⟨x, ⟨hxB, hxin⟩, hzx⟩)
    · refine Or.inl ⟨hz1, fun hz_in ↦ hxin ?_⟩
      rw [mem_ball, dist_zero_right] at hz_in ⊢
      have hxz : dist x z < r := by simpa only [mem_ball, dist_comm] using hzx
      have htri : dist x 0 ≤ dist x z + dist z 0 := dist_triangle x z 0
      rw [dist_zero_right, dist_zero_right] at htri
      linarith
  have hS''_bound :
      unitDiscMeasure S'' ≤
        ((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞) * unitDiscMeasure S +
          ENNReal.ofReal (5 * r) := by
    have hann : unitDiscMeasure (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - 5 * r / 2)) ≤
        ENNReal.ofReal (5 * r) := by
      simpa only [show 2 * (5 * r / 2) = 5 * r by ring] using
        unitDiscMeasure_ball_diff_ball_le (t := 5 * r / 2) (by linarith [hr.1])
    calc unitDiscMeasure S''
        ≤ unitDiscMeasure S + unitDiscMeasure S' := measure_union_le _ _
      _ ≤ unitDiscMeasure S +
            (unitDiscMeasure (ball (0 : ℂ) 1 \ ball (0 : ℂ) (1 - 5 * r / 2)) +
              unitDiscMeasure (⋃ x ∈ B ∩ ball (0 : ℂ) (1 - 3 * r / 2), ball x r)) :=
          add_le_add le_rfl ((measure_mono hS'_sub).trans (measure_union_le _ _))
      _ ≤ unitDiscMeasure S +
            (ENNReal.ofReal (5 * r) +
              ((9 * Besicovitch.multiplicity ℂ : ℕ) : ℝ≥0∞) * unitDiscMeasure S) := by
          gcongr
          exact unitDiscMeasure_biUnion_ball_interior_badLocus_le hr.1
      _ = ((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞) * unitDiscMeasure S +
            ENNReal.ofReal (5 * r) := by push_cast; ring
  let μ₁' : Measure ℂ := μ₁.restrict (ball (0 : ℂ) 1 \ B)
  have hle' : ∀ x ∈ ball (0 : ℂ) (1 - r) \ S'', μ₂ (ball x r) ≤ μ₁' (ball x r) := by
    intro x hx
    have hx_sub_one : ball x r ⊆ ball (0 : ℂ) 1 := ball_subset_unitDisc_of_mem hx.1
    have hdisj_B : Disjoint (ball x r) B := by
      rw [Set.disjoint_left]
      intro y hyx hyB
      exact hx.2 (Or.inr ⟨mem_iUnion₂.mpr ⟨y, hyB, by simpa only [mem_ball, dist_comm] using hyx⟩,
        hx_sub_one (mem_ball_self hr.1)⟩)
    calc μ₂ (ball x r)
        ≤ μ₁ (ball x r) := hle x ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
      _ = μ₁ (ball x r ∩ (ball (0 : ℂ) 1 \ B)) := by
          rw [inter_eq_left.mpr (subset_sdiff.mpr ⟨hx_sub_one, hdisj_B⟩)]
      _ = μ₁' (ball x r) := (Measure.restrict_apply measurableSet_ball).symm
  obtain ⟨E, hE_meas, hE_sub, hE_u, hE_μ⟩ :=
    exists_exceptional_set_unitDisc_le_of_forall_ball_le hS''_meas hr.1 hε hle'
  refine ⟨E, hE_meas, hE_sub, ?_, ?_⟩
  · calc unitDiscMeasure E
        ≤ ENNReal.ofReal ε⁻¹ * (unitDiscMeasure S'' + ENNReal.ofReal (4 * r)) := hE_u
      _ ≤ ENNReal.ofReal ε⁻¹ *
            ((((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞) * unitDiscMeasure S +
              ENNReal.ofReal (5 * r)) + ENNReal.ofReal (4 * r)) := by gcongr
      _ ≤ ENNReal.ofReal ε⁻¹ *
            (((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞) * unitDiscMeasure S +
              ENNReal.ofReal (10 * r)) := by
          rw [add_assoc, ← ENNReal.ofReal_add (by linarith [hr.1]) (by linarith [hr.1])]
          gcongr; linarith [hr.1]
  · calc ENNReal.ofReal (1 - ε) * μ₂ (ball (0 : ℂ) 1 \ E)
        ≤ μ₁' (ball (0 : ℂ) 1) := hE_μ
      _ = μ₁ (ball (0 : ℂ) 1 ∩ (ball (0 : ℂ) 1 \ B)) := Measure.restrict_apply measurableSet_ball
      _ = μ₁ (ball (0 : ℂ) 1 \ B) := by rw [inter_eq_right.mpr sdiff_subset]

/-- **Combined Besicovitch–Disc Averaging, Part (2) (existential universal constant).**
There exists an absolute constant `C₂ : ℝ≥0∞` with `0 < C₂` and `C₂ < ∞` such that for all
`r ∈ Set.Ioo (0 : ℝ) 1`, all measurable `S ⊆ Metric.ball (0 : ℂ) 1`, all `ε > 0`, and all measures
`μ₁ μ₂ : Measure ℂ`, if `μ₂ (Metric.ball x r) ≤ μ₁ (Metric.ball x r)` for all
`x ∈ Metric.ball (0 : ℂ) (1 - r) \ S`, then there exists a measurable `E ⊆ Metric.ball (0 : ℂ) 1`
satisfying `unitDiscMeasure E ≤ ENNReal.ofReal ε⁻¹ * (C₂ * unitDiscMeasure S +
ENNReal.ofReal (10 * r))` and `ENNReal.ofReal (1 - ε) * μ₂ (Metric.ball (0 : ℂ) 1 \ E) ≤
μ₁ (Metric.ball (0 : ℂ) 1 \ discBadLocus S r)`. -/
theorem exists_const_exceptional_set_diff_discBadLocus_le :
    ∃ C₂ : ℝ≥0∞, 0 < C₂ ∧ C₂ < ∞ ∧
      ∀ (r : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      ∀ (S : Set ℂ), MeasurableSet S → S ⊆ ball (0 : ℂ) 1 →
      ∀ (ε : ℝ), 0 < ε →
      ∀ (μ₁ μ₂ : Measure ℂ),
        (∀ x ∈ ball (0 : ℂ) (1 - r) \ S, μ₂ (ball x r) ≤ μ₁ (ball x r)) →
        ∃ E : Set ℂ, MeasurableSet E ∧ E ⊆ ball (0 : ℂ) 1 ∧
          unitDiscMeasure E ≤
            ENNReal.ofReal ε⁻¹ * (C₂ * unitDiscMeasure S + ENNReal.ofReal (10 * r)) ∧
          ENNReal.ofReal (1 - ε) * μ₂ (ball (0 : ℂ) 1 \ E) ≤
            μ₁ (ball (0 : ℂ) 1 \ discBadLocus S r) :=
  ⟨((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞), Nat.cast_pos.mpr (Nat.succ_pos _),
    ENNReal.natCast_lt_top _, fun _ hr _ hS _ _ hε _ _ hle ↦
      exists_exceptional_set_diff_discBadLocus_le hr hS hε hle⟩

end CombinedBesicovitchDiscAveraging

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℂ` with `unitDiscMeasure` and `S = ∅`: at `r = 1 / 16` and
`ε = 1 / 2`, the planar disc averaging lemma yields a measurable `E ⊆ ball 0 1` with
`unitDiscMeasure E ≤ 1 / 2` and `(1 / 2) * unitDiscMeasure (ball 0 1 \ E) ≤ 1`. -/
theorem exists_discAveraging_witness_empty :
    ∃ E : Set ℂ, MeasurableSet E ∧ E ⊆ ball (0 : ℂ) 1 ∧
      unitDiscMeasure E ≤ ENNReal.ofReal (1 / 2) ∧
      ENNReal.ofReal (1 / 2) * unitDiscMeasure (ball (0 : ℂ) 1 \ E) ≤
        unitDiscMeasure (ball (0 : ℂ) 1) := by
  obtain ⟨E, hE_meas, hE_sub, hE_u, hE_μ⟩ :=
    exists_exceptional_set_unitDisc_le_of_forall_ball_le (S := ∅) MeasurableSet.empty
      (r := 1 / 16) (ε := 1 / 2) (by norm_num) (by norm_num)
      (μ₁ := unitDiscMeasure) (μ₂ := unitDiscMeasure) (fun _ _ ↦ le_rfl)
  refine ⟨E, hE_meas, hE_sub, ?_, ?_⟩
  · refine hE_u.trans ?_
    rw [measure_empty, zero_add, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hE_μ

/-- Non-vacuity witness on `ℂ` with `unitDiscMeasure` and nontrivial disc `S = ball 0 (1 / 2)`:
at `r = 1 / 16` and `ε = 1 / 2`, the combined Besicovitch–disc averaging theorem holds with
nontrivial bad locus `discBadLocus (ball 0 (1 / 2)) (1 / 16)`. -/
theorem exists_discAveraging_witness_ball :
    ∃ E : Set ℂ, MeasurableSet E ∧ E ⊆ ball (0 : ℂ) 1 ∧
      unitDiscMeasure E ≤ ENNReal.ofReal 2 *
        (((9 * Besicovitch.multiplicity ℂ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 4) +
          ENNReal.ofReal (5 / 8)) ∧
      ENNReal.ofReal (1 / 2) * unitDiscMeasure (ball (0 : ℂ) 1 \ E) ≤
        unitDiscMeasure (ball (0 : ℂ) 1 \ discBadLocus (ball (0 : ℂ) (1 / 2)) (1 / 16)) := by
  obtain ⟨E, hE_meas, hE_sub, hE_u, hE_μ⟩ :=
    exists_exceptional_set_diff_discBadLocus_le (r := 1 / 16) (by norm_num)
      (S := ball (0 : ℂ) (1 / 2)) measurableSet_ball (ε := 1 / 2) (by norm_num)
      (μ₁ := unitDiscMeasure) (μ₂ := unitDiscMeasure) (fun _ _ ↦ le_rfl)
  refine ⟨E, hE_meas, hE_sub, ?_, ?_⟩
  · rw [unitDiscMeasure_ball (0 : ℂ) (by norm_num)] at hE_u
    simpa only [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
      show (10 : ℝ) * (1 / 16) = 5 / 8 by norm_num] using hE_u
  · simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hE_μ

/-- Positive and negative membership witness for `discBadLocus (ball 0 (1 / 2)) (1 / 16)`:
the origin `0` belongs to the bad locus whereas `3 / 4 : ℂ` lies in `ball 0 1` outside it. -/
theorem exists_mem_discBadLocus_and_not :
    (0 : ℂ) ∈ discBadLocus (ball (0 : ℂ) (1 / 2)) (1 / 16) ∧
      (3 / 4 : ℂ) ∈ ball (0 : ℂ) 1 \ discBadLocus (ball (0 : ℂ) (1 / 2)) (1 / 16) := by
  refine ⟨⟨by simp, fun z hz ↦ ?_⟩, ⟨?_, fun h ↦ ?_⟩⟩
  · have hz' : ‖z‖ < 1 / 16 / 2 := by simpa only [mem_ball, dist_zero_right] using hz.1
    rw [mem_ball, dist_zero_right]
    linarith
  · rw [mem_ball, dist_zero_right]
    norm_num
  · have hmem : (3 / 4 : ℂ) ∈ ball (3 / 4 : ℂ) (1 / 16 / 2) ∩ ball (0 : ℂ) (1 - 1 / 16) := by
      refine ⟨mem_ball_self (by norm_num), ?_⟩
      rw [mem_ball, dist_zero_right]
      norm_num
    have hlt : ‖(3 / 4 : ℂ)‖ < 1 / 2 := by
      simpa only [mem_ball, dist_zero_right] using h.2 hmem
    norm_num at hlt

end Witnesses

end MeasureTheory
