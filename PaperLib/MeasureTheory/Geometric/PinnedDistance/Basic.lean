module

public import PaperLib.Analysis.Fourier.DistanceSet.Basic
public import PaperLib.Geometry.Euclidean.DistanceSet.Basic
public import PaperLib.MeasureTheory.Geometric.PinnedDistance.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Structural Properties of Upper Ball Set Density

Finiteness, real-valued characterization, bounded-set vanishing, translation invariance,
one-dimensional Lebesgue specializations for `PaperLib.MeasureTheory.upperBallSetDensity` and
`PaperLib.MeasureTheory.upperBallSetDensityReal`, and compatibility bridges linking
`PaperLib.Metric.distanceSet`, `Set.distances`, `MeasureTheory.distanceSet`,
`MeasureTheory.RealizesAllLargeDistances`, and `MeasureTheory.HasPositiveUpperBallDensity`.

## Main results

- **Finiteness, bounds, and real-valued API**:
  `PaperLib.MeasureTheory.upperBallSetDensity_le_ball`,
  `PaperLib.MeasureTheory.upperBallSetDensity_lt_top`,
  `PaperLib.MeasureTheory.upperBallSetDensity_ne_top`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_pos_iff`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_union_le`,
  `PaperLib.MeasureTheory.upperBallSetDensity_eq_zero_of_isBounded`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_eq_zero_of_isBounded`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_eq_limsup`,
  `PaperLib.MeasureTheory.le_upperBallSetDensityReal_of_frequently`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_le_of_eventually`,
  `PaperLib.MeasureTheory.le_upperBallSetDensity_of_frequently`,
  `PaperLib.MeasureTheory.upperBallSetDensity_le_of_eventually`,
  `PaperLib.MeasureTheory.exists_seq_tendsto_upperBallSetDensityReal`.
- **Translation invariance**:
  `PaperLib.MeasureTheory.upperBallSetDensity_vadd`,
  `PaperLib.MeasureTheory.upperBallSetDensity_image_sub`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_image_sub`,
  `PaperLib.MeasureTheory.hasPositiveUpperBallSetDensity_image_sub_iff`.
- **One-dimensional specialization**:
  `PaperLib.MeasureTheory.upperBallSetDensity_real_eq_limsup_Ioo`,
  `PaperLib.MeasureTheory.upperBallSetDensityReal_real_le_one_of_subset_Ici`,
  `PaperLib.MeasureTheory.upperBallSetDensity_real_le_one_of_subset_Ici`.
- **Distance-set and upper-ball-density bridges**:
  `PaperLib.Set.distances_subset_metric_distanceSet`,
  `PaperLib.Set.distances_eq_metric_distanceSet_sdiff_zero`,
  `PaperLib.Metric.distanceSet_eq_distances_union_zero`,
  `PaperLib.Metric.Ioi_subset_distanceSet_iff_Ioi_subset_distances`,
  `PaperLib.MeasureTheory.distanceSet_eq_metric`,
  `PaperLib.MeasureTheory.realizesAllLargeDistances_iff_exists_Ioi_subset`,
  `PaperLib.MeasureTheory.HasPositiveUpperBallSetDensity.hasPositiveUpperBallDensity`.

## References

- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press (1995), `doi:10.1017/cbo9780511623813`,
  ISBN 0-521-46576-1.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, John Wiley & Sons
  (2003), `doi:10.1002/0470013850`.
- J. Bourgain, *A Szemerédi type theorem for sets of positive density in $\mathbb{R}^k$*,
  Israel J. Math. **54** (1986), 307–316, `doi:10.1007/bf02764959`.
- H. Furstenberg, Y. Katznelson, and B. Weiss, *Ergodic theory and configurations in sets of
  positive density*, Mathematics of Ramsey Theory (1990), `doi:10.1007/978-3-642-72905-8_13`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

namespace PaperLib.MeasureTheory

/-! ### Finiteness, bounds, and real-valued API -/

section BasicDensityAPI

private lemma isCoboundedUnder_ballDensityRatio {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] (μ : Measure E) (A : Set E) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun R : ℝ ↦ μ.real (Metric.ball (0 : E) R ∩ A) / R ^ Module.finrank ℝ E) := by
  refine Filter.IsCoboundedUnder.of_frequently_ge (a := 0) ?_
  refine (Filter.eventually_gt_atTop (0 : ℝ)).frequently.mono fun R hR ↦ ?_
  exact div_nonneg measureReal_nonneg (pow_nonneg hR.le _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] (μ : Measure E)

/-- Lower bound on `upperBallSetDensity μ A` from a frequent lower bound on the density ratios. -/
theorem le_upperBallSetDensity_of_frequently (A : Set E) {c : ℝ≥0∞}
    (hc : ∃ᶠ R : ℝ in Filter.atTop,
      c ≤ μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E)) :
    c ≤ upperBallSetDensity μ A := by
  rw [upperBallSetDensity_def]
  exact Filter.le_limsup_of_frequently_le hc (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)

/-- Upper bound on `upperBallSetDensity μ A` from an eventual upper bound on the density ratios. -/
theorem upperBallSetDensity_le_of_eventually (A : Set E) {c : ℝ≥0∞}
    (hc : ∀ᶠ R : ℝ in Filter.atTop,
      μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E) ≤ c) :
    upperBallSetDensity μ A ≤ c := by
  rw [upperBallSetDensity_def]
  exact Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le) hc

end BasicDensityAPI

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private lemma ball_density_ratio_le_ball (A : Set E) {R : ℝ} (hR : 0 < R) :
    μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E) ≤
      μ (Metric.ball (0 : E) 1) := by
  have hle : μ (Metric.ball (0 : E) R ∩ A) ≤
      ENNReal.ofReal (R ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1) := by
    calc μ (Metric.ball (0 : E) R ∩ A)
        ≤ μ (Metric.ball (0 : E) R) := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (R ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1) :=
          Measure.addHaar_ball_of_pos μ 0 hR
  exact ENNReal.div_le_of_le_mul' hle

/-- On a finite-dimensional real normed space equipped with an additive Haar measure `μ`,
`upperBallSetDensity μ A` is bounded above by `μ (Metric.ball (0 : E) 1)`. -/
theorem upperBallSetDensity_le_ball (A : Set E) :
    upperBallSetDensity μ A ≤ μ (Metric.ball (0 : E) 1) := by
  refine upperBallSetDensity_le_of_eventually μ A ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  exact ball_density_ratio_le_ball μ A hR

/-- On any finite-dimensional real normed space equipped with an additive Haar measure `μ`,
`upperBallSetDensity μ A` is finite. -/
theorem upperBallSetDensity_lt_top (A : Set E) :
    upperBallSetDensity μ A < ⊤ :=
  (upperBallSetDensity_le_ball μ A).trans_lt measure_ball_lt_top

/-- On any finite-dimensional real normed space equipped with an additive Haar measure `μ`,
`upperBallSetDensity μ A ≠ ⊤`. -/
theorem upperBallSetDensity_ne_top (A : Set E) :
    upperBallSetDensity μ A ≠ ⊤ :=
  (upperBallSetDensity_lt_top μ A).ne

/-- For an additive Haar measure on a finite-dimensional real normed space, positivity of
`upperBallSetDensityReal μ A` is equivalent to positivity of `upperBallSetDensity μ A`. -/
theorem upperBallSetDensityReal_pos_iff (A : Set E) :
    0 < upperBallSetDensityReal μ A ↔ 0 < upperBallSetDensity μ A := by
  rw [upperBallSetDensityReal_def, ENNReal.toReal_pos_iff]
  exact and_iff_left (upperBallSetDensity_lt_top μ A)

/-- `upperBallSetDensityReal` is subadditive under binary unions for any additive Haar measure on
a finite-dimensional real normed space. -/
theorem upperBallSetDensityReal_union_le (A B : Set E) :
    upperBallSetDensityReal μ (A ∪ B) ≤
      upperBallSetDensityReal μ A + upperBallSetDensityReal μ B := by
  rw [upperBallSetDensityReal_def, upperBallSetDensityReal_def, upperBallSetDensityReal_def,
    ← ENNReal.toReal_add (upperBallSetDensity_ne_top μ A) (upperBallSetDensity_ne_top μ B)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨upperBallSetDensity_ne_top μ A, upperBallSetDensity_ne_top μ B⟩)
    (upperBallSetDensity_union_le μ A B)

end Bounds

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Any bounded subset of a nontrivial finite-dimensional real normed space has zero upper ball
set density with respect to any additive Haar measure `μ`. -/
theorem upperBallSetDensity_eq_zero_of_isBounded [Nontrivial E] {A : Set E}
    (hA : Bornology.IsBounded A) :
    upperBallSetDensity μ A = 0 := by
  have hd_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hμA_lt : μ A < ⊤ := hA.measure_lt_top
  have hlim : Filter.Tendsto
      (fun R : ℝ ↦ μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E))
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
      (h := fun R : ℝ ↦ μ A / ENNReal.ofReal (R ^ Module.finrank ℝ E))
      tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
    · have hpow : Filter.Tendsto (fun R : ℝ ↦ R ^ Module.finrank ℝ E) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop hd_pos.ne'
      have hdiv : Filter.Tendsto (fun R : ℝ ↦ μ.real A / R ^ Module.finrank ℝ E)
          Filter.atTop (𝓝 0) :=
        hpow.const_div_atTop (μ.real A)
      have hev : (fun R : ℝ ↦ μ A / ENNReal.ofReal (R ^ Module.finrank ℝ E)) =ᶠ[Filter.atTop]
          fun R : ℝ ↦ ENNReal.ofReal (μ.real A / R ^ Module.finrank ℝ E) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        rw [ENNReal.ofReal_div_of_pos (pow_pos hR _), measureReal_def,
          ENNReal.ofReal_toReal hμA_lt.ne]
      exact ((ENNReal.tendsto_ofReal hdiv).congr' hev.symm).trans_eq (by simp)
    · filter_upwards with R
      exact ENNReal.div_le_div_right (measure_mono Set.inter_subset_right) _
  rw [upperBallSetDensity_def]
  exact hlim.limsup_eq

/-- Any bounded subset of a nontrivial finite-dimensional real normed space has zero real upper
ball set density with respect to any additive Haar measure `μ`. -/
theorem upperBallSetDensityReal_eq_zero_of_isBounded [Nontrivial E] {A : Set E}
    (hA : Bornology.IsBounded A) :
    upperBallSetDensityReal μ A = 0 := by
  rw [upperBallSetDensityReal_def, upperBallSetDensity_eq_zero_of_isBounded μ hA,
    ENNReal.toReal_zero]

end Bounded

section BoundsReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private lemma isBoundedUnder_ballDensityRatio (A : Set E) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun R : ℝ ↦ μ.real (Metric.ball (0 : E) R ∩ A) / R ^ Module.finrank ℝ E) := by
  refine Filter.isBoundedUnder_of_eventually_le (a := μ.real (Metric.ball (0 : E) 1)) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  have hle := ENNReal.toReal_mono measure_ball_lt_top.ne (ball_density_ratio_le_ball μ A hR)
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal (pow_nonneg hR.le _), ← measureReal_def] at hle

/-- Characterization of `upperBallSetDensityReal μ A` as a real `Filter.limsup`. -/
theorem upperBallSetDensityReal_eq_limsup (A : Set E) :
    upperBallSetDensityReal μ A =
      Filter.limsup
        (fun R : ℝ ↦ μ.real (Metric.ball (0 : E) R ∩ A) / R ^ Module.finrank ℝ E)
        Filter.atTop := by
  rw [upperBallSetDensityReal_def, upperBallSetDensity_def]
  have hfin : ∀ᶠ R : ℝ in Filter.atTop,
      μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E) ≠ ⊤ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact ((ball_density_ratio_le_ball μ A hR).trans_lt measure_ball_lt_top).ne
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun R : ℝ ↦ (μ (Metric.ball (0 : E) R ∩ A) /
        ENNReal.ofReal (R ^ Module.finrank ℝ E)).toReal) := by
    refine Filter.isBoundedUnder_of_eventually_le (a := μ.real (Metric.ball (0 : E) 1)) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (ball_density_ratio_le_ball μ A hR)
  rw [ENNReal.toReal_limsup hfin hbdd]
  refine Filter.limsup_congr ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  rw [ENNReal.toReal_div, measureReal_def, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]

/-- Lower bound on `upperBallSetDensityReal μ A` from a frequent real lower bound on the density
ratios. -/
theorem le_upperBallSetDensityReal_of_frequently (A : Set E) {c : ℝ}
    (hc : ∃ᶠ R : ℝ in Filter.atTop,
      c ≤ μ.real (Metric.ball (0 : E) R ∩ A) / R ^ Module.finrank ℝ E) :
    c ≤ upperBallSetDensityReal μ A := by
  rw [upperBallSetDensityReal_eq_limsup]
  exact Filter.le_limsup_of_frequently_le hc (isBoundedUnder_ballDensityRatio μ A)

/-- Upper bound on `upperBallSetDensityReal μ A` from an eventual real upper bound on the density
ratios. -/
theorem upperBallSetDensityReal_le_of_eventually (A : Set E) {c : ℝ}
    (hc : ∀ᶠ R : ℝ in Filter.atTop,
      μ.real (Metric.ball (0 : E) R ∩ A) / R ^ Module.finrank ℝ E ≤ c) :
    upperBallSetDensityReal μ A ≤ c := by
  rw [upperBallSetDensityReal_eq_limsup]
  exact Filter.limsup_le_of_le (isCoboundedUnder_ballDensityRatio μ A) hc

/-- For any subset `A` of a finite-dimensional real normed space, there exists a diverging sequence
`R : ℕ → ℝ` (`R n → ∞`) along which the density ratios converge to
`upperBallSetDensityReal μ A`. -/
theorem exists_seq_tendsto_upperBallSetDensityReal (A : Set E) :
    ∃ R : ℕ → ℝ, Filter.Tendsto R Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun n ↦ μ.real (Metric.ball (0 : E) (R n) ∩ A) / (R n) ^ Module.finrank ℝ E)
        Filter.atTop (𝓝 (upperBallSetDensityReal μ A)) := by
  rw [upperBallSetDensityReal_eq_limsup]
  obtain ⟨R, hlim, htop⟩ := exists_seq_tendsto_limsup
    (isCoboundedUnder_ballDensityRatio μ A) (isBoundedUnder_ballDensityRatio μ A)
  exact ⟨R, htop, hlim⟩

end BoundsReal

/-! ### Translation invariance -/

section TranslationInvariance

private lemma measure_vadd_eq {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) [μ.IsAddLeftInvariant] (x : E) (S : Set E) : μ (x +ᵥ S) = μ S := by
  have hpre : x +ᵥ S = (fun y : E ↦ -x + y) ⁻¹' S := by
    ext y
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [hpre]
  exact measure_preimage_add μ (-x) S

private lemma ennreal_limsup_add_tendsto_zero {u v : ℝ → ℝ≥0∞}
    (hv : Filter.Tendsto v Filter.atTop (𝓝 0)) :
    Filter.limsup (fun R ↦ u R + v R) Filter.atTop ≤ Filter.limsup u Filter.atTop := by
  by_cases hu : Filter.limsup u Filter.atTop = ⊤
  · simp [hu]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_half : (ε : ℝ≥0∞) / 2 ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨ENNReal.coe_ne_zero.mpr hε.ne', by simp⟩
  have hu_lt : Filter.limsup u Filter.atTop < Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right hu hε_half
  have hev_u : ∀ᶠ R in Filter.atTop, u R < Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2 :=
    Filter.eventually_lt_of_limsup_lt hu_lt (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  have hev_v : ∀ᶠ R in Filter.atTop, v R < (ε : ℝ≥0∞) / 2 :=
    hv.eventually (Iio_mem_nhds (bot_lt_iff_ne_bot.mpr hε_half))
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le) ?_
  filter_upwards [hev_u, hev_v] with R hRu hRv
  calc u R + v R
      ≤ (Filter.limsup u Filter.atTop + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 :=
        add_le_add hRu.le hRv.le
    _ = Filter.limsup u Filter.atTop + ε := by
        rw [add_assoc, ENNReal.add_halves]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private lemma upperBallSetDensity_vadd_le (x : E) (A : Set E) :
    upperBallSetDensity μ (x +ᵥ A) ≤ upperBallSetDensity μ A := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp
  have hball_fin : μ (Metric.ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have hshell_tendsto : Filter.Tendsto
      (fun R : ℝ ↦
        ENNReal.ofReal (((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) /
          R ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1))
      Filter.atTop (𝓝 0) := by
    have hdiv : Filter.Tendsto (fun R : ℝ ↦ ‖x‖ / R) Filter.atTop (𝓝 0) :=
      tendsto_id.const_div_atTop ‖x‖
    have hpow : Filter.Tendsto
        (fun R : ℝ ↦ (1 + ‖x‖ / R) ^ Module.finrank ℝ E - 1)
        Filter.atTop (𝓝 ((1 + 0) ^ Module.finrank ℝ E - 1)) :=
      ((tendsto_const_nhds.add hdiv).pow (Module.finrank ℝ E)).sub tendsto_const_nhds
    simp only [add_zero, one_pow, sub_self] at hpow
    have hev : (fun R : ℝ ↦ ((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) /
          R ^ Module.finrank ℝ E) =ᶠ[Filter.atTop]
        fun R : ℝ ↦ (1 + ‖x‖ / R) ^ Module.finrank ℝ E - 1 := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hR0 : R ≠ 0 := hR.ne'
      have hpow0 : R ^ Module.finrank ℝ E ≠ 0 := (pow_pos hR _).ne'
      rw [sub_div, div_self hpow0, ← div_pow, add_div, div_self hR0]
    have hofReal : Filter.Tendsto
        (fun R : ℝ ↦ ENNReal.ofReal
          (((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) /
            R ^ Module.finrank ℝ E))
        Filter.atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hpow.congr' hev.symm)
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hofReal (Or.inr hball_fin.ne)
  have hpoint : ∀ᶠ R : ℝ in Filter.atTop,
      μ (Metric.ball (0 : E) R ∩ (x +ᵥ A)) / ENNReal.ofReal (R ^ Module.finrank ℝ E) ≤
        μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E) +
          ENNReal.ofReal (((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) /
            R ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hpow_pos : 0 < R ^ Module.finrank ℝ E := pow_pos hR _
    have hball_sub : Metric.ball (-x) R ⊆ Metric.ball (0 : E) (R + ‖x‖) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hy
      calc ‖y‖ = ‖(y + x) - x‖ := by abel_nf
        _ ≤ ‖y + x‖ + ‖x‖ := norm_sub_le _ _
        _ < R + ‖x‖ := add_lt_add_left hy ‖x‖
    have hmeas_inter :
        μ (Metric.ball (0 : E) R ∩ (x +ᵥ A)) = μ (Metric.ball (-x) R ∩ A) := by
      have hset : Metric.ball (0 : E) R ∩ (x +ᵥ A) = x +ᵥ (Metric.ball (-x) R ∩ A) := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
          Metric.mem_ball, dist_eq_norm, sub_zero, sub_neg_eq_add, neg_add_eq_sub, sub_add_cancel]
      rw [hset, measure_vadd_eq]
    have hdecomp : Metric.ball (-x) R ∩ A ⊆
        (Metric.ball (0 : E) R ∩ A) ∪ (Metric.ball (0 : E) (R + ‖x‖) \ Metric.ball (0 : E) R) := by
      intro y ⟨hy1, hy2⟩
      by_cases hy0 : y ∈ Metric.ball (0 : E) R
      · exact Or.inl ⟨hy0, hy2⟩
      · exact Or.inr ⟨hball_sub hy1, hy0⟩
    have hshell_meas :
        μ (Metric.ball (0 : E) (R + ‖x‖) \ Metric.ball (0 : E) R) =
          ENNReal.ofReal ((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) *
            μ (Metric.ball (0 : E) 1) := by
      have hsub_ball : Metric.ball (0 : E) R ⊆ Metric.ball (0 : E) (R + ‖x‖) :=
        Metric.ball_subset_ball (by linarith [norm_nonneg x])
      rw [measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        Measure.addHaar_ball_of_pos μ 0 (by linarith [norm_nonneg x]),
        Measure.addHaar_ball_of_pos μ 0 hR, ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
        ← ENNReal.ofReal_sub _ (pow_nonneg hR.le _)]
    have hμ_le : μ (Metric.ball (0 : E) R ∩ (x +ᵥ A)) ≤
        μ (Metric.ball (0 : E) R ∩ A) +
          ENNReal.ofReal ((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) *
            μ (Metric.ball (0 : E) 1) := by
      rw [hmeas_inter]
      exact (measure_mono hdecomp).trans ((measure_union_le _ _).trans (by rw [hshell_meas]))
    calc μ (Metric.ball (0 : E) R ∩ (x +ᵥ A)) / ENNReal.ofReal (R ^ Module.finrank ℝ E)
        ≤ (μ (Metric.ball (0 : E) R ∩ A) +
            ENNReal.ofReal ((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) *
              μ (Metric.ball (0 : E) 1)) / ENNReal.ofReal (R ^ Module.finrank ℝ E) :=
          ENNReal.div_le_div_right hμ_le _
      _ = μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E) +
            (ENNReal.ofReal ((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) /
              ENNReal.ofReal (R ^ Module.finrank ℝ E)) * μ (Metric.ball (0 : E) 1) := by
          simp only [div_eq_mul_inv, add_mul, mul_right_comm]
      _ = μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E) +
            ENNReal.ofReal (((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) /
              R ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1) := by
          rw [ENNReal.ofReal_div_of_pos hpow_pos]
  rw [upperBallSetDensity_def, upperBallSetDensity_def]
  have hlim_le :
      Filter.limsup
        (fun R : ℝ ↦ μ (Metric.ball (0 : E) R ∩ (x +ᵥ A)) / ENNReal.ofReal (R ^ Module.finrank ℝ E))
        Filter.atTop ≤
      Filter.limsup
        (fun R : ℝ ↦
          μ (Metric.ball (0 : E) R ∩ A) / ENNReal.ofReal (R ^ Module.finrank ℝ E) +
            ENNReal.ofReal (((R + ‖x‖) ^ Module.finrank ℝ E - R ^ Module.finrank ℝ E) /
              R ^ Module.finrank ℝ E) * μ (Metric.ball (0 : E) 1))
        Filter.atTop :=
    Filter.limsup_le_limsup hpoint
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le)
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
  exact hlim_le.trans (ennreal_limsup_add_tendsto_zero hshell_tendsto)

/-- Upper ball set density is invariant under vector translation `x +ᵥ A`. -/
theorem upperBallSetDensity_vadd (x : E) (A : Set E) :
    upperBallSetDensity μ (x +ᵥ A) = upperBallSetDensity μ A := by
  refine le_antisymm (upperBallSetDensity_vadd_le μ x A) ?_
  have h := upperBallSetDensity_vadd_le μ (-x) (x +ᵥ A)
  simpa [vadd_vadd] using h

/-- Upper ball set density is invariant under translation `fun y ↦ y - x`. -/
theorem upperBallSetDensity_image_sub (x : E) (A : Set E) :
    upperBallSetDensity μ ((fun y : E ↦ y - x) '' A) = upperBallSetDensity μ A := by
  have himg : (fun y : E ↦ y - x) '' A = (-x) +ᵥ A := by
    ext y
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_neg_add, add_comm]
  rw [himg]
  exact upperBallSetDensity_vadd μ (-x) A

/-- Real upper ball set density is invariant under translation `fun y ↦ y - x`. -/
theorem upperBallSetDensityReal_image_sub (x : E) (A : Set E) :
    upperBallSetDensityReal μ ((fun y : E ↦ y - x) '' A) = upperBallSetDensityReal μ A := by
  rw [upperBallSetDensityReal_def, upperBallSetDensityReal_def,
    upperBallSetDensity_image_sub]

/-- Positive upper ball set density is invariant under translation `fun y ↦ y - x`. -/
theorem hasPositiveUpperBallSetDensity_image_sub_iff (x : E) (A : Set E) :
    HasPositiveUpperBallSetDensity μ ((fun y : E ↦ y - x) '' A) ↔
      HasPositiveUpperBallSetDensity μ A := by
  rw [hasPositiveUpperBallSetDensity_iff, hasPositiveUpperBallSetDensity_iff,
    upperBallSetDensity_image_sub]

end TranslationInvariance

/-! ### One-dimensional specialization on `ℝ` -/

section RealLine

/-- On `ℝ` equipped with Lebesgue measure, `upperBallSetDensity volume S` equals
`Filter.limsup (fun R : ℝ ↦ volume (S ∩ Set.Ioo (-R) R) / ENNReal.ofReal R) Filter.atTop`. -/
theorem upperBallSetDensity_real_eq_limsup_Ioo (S : Set ℝ) :
    upperBallSetDensity (volume : Measure ℝ) S =
      Filter.limsup (fun R : ℝ ↦ volume (S ∩ Set.Ioo (-R) R) / ENNReal.ofReal R) Filter.atTop := by
  rw [upperBallSetDensity_def]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  refine Filter.limsup_congr ?_
  filter_upwards with R
  rw [hfin, pow_one, Real.ball_zero_eq_Ioo, Set.inter_comm]

/-- If `S ⊆ Set.Ici 0` in `ℝ`, then `upperBallSetDensity (volume : Measure ℝ) S ≤ 1`. -/
theorem upperBallSetDensity_real_le_one_of_subset_Ici {S : Set ℝ} (hS : S ⊆ Set.Ici 0) :
    upperBallSetDensity (volume : Measure ℝ) S ≤ 1 := by
  rw [upperBallSetDensity_real_eq_limsup_Ioo]
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ zero_le) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R _
  have hsub : S ∩ Set.Ioo (-R) R ⊆ Set.Ico 0 R := fun x ⟨hxS, _, hxR⟩ ↦ ⟨hS hxS, hxR⟩
  have hmeas : volume (S ∩ Set.Ioo (-R) R) ≤ ENNReal.ofReal R := by
    calc volume (S ∩ Set.Ioo (-R) R) ≤ volume (Set.Ico 0 R) := measure_mono hsub
      _ = ENNReal.ofReal R := by rw [Real.volume_Ico, sub_zero]
  exact ENNReal.div_le_of_le_mul' (by simpa using hmeas)

/-- If `S ⊆ Set.Ici 0` in `ℝ`, then `upperBallSetDensityReal (volume : Measure ℝ) S ≤ 1`. -/
theorem upperBallSetDensityReal_real_le_one_of_subset_Ici {S : Set ℝ} (hS : S ⊆ Set.Ici 0) :
    upperBallSetDensityReal (volume : Measure ℝ) S ≤ 1 := by
  rw [upperBallSetDensityReal_def]
  exact (ENNReal.toReal_mono (by simp) (upperBallSetDensity_real_le_one_of_subset_Ici hS)).trans_eq
    ENNReal.toReal_one

end RealLine

/-! ### Distance-set and upper-ball-density bridges -/

section DistanceSetBridges

/-- On `EuclideanSpace ℝ (Fin d)`, `MeasureTheory.distanceSet` equals
`PaperLib.Metric.distanceSet`. -/
@[simp]
theorem distanceSet_eq_metric {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    _root_.MeasureTheory.distanceSet E = PaperLib.Metric.distanceSet E := by
  rw [_root_.MeasureTheory.distanceSet_def, PaperLib.Metric.distanceSet_def]

/-- Equivalence between `MeasureTheory.RealizesAllLargeDistances` and containment of an unbounded
open interval `(l, ∞) ⊆ PaperLib.Metric.distanceSet E` for some `l > 0`. -/
theorem realizesAllLargeDistances_iff_exists_Ioi_subset {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    RealizesAllLargeDistances E ↔
      ∃ l : ℝ, 0 < l ∧ Set.Ioi l ⊆ PaperLib.Metric.distanceSet E := by
  constructor
  · rintro ⟨R₀, hR₀⟩
    refine ⟨max R₀ 1, by positivity, fun t ht ↦ ?_⟩
    rw [← distanceSet_eq_metric]
    exact hR₀ t (le_trans (le_max_left _ _) ht.le)
  · rintro ⟨l, _, hsub⟩
    refine ⟨l + 1, fun t ht ↦ ?_⟩
    rw [distanceSet_eq_metric]
    exact hsub (Set.mem_Ioi.mpr (by linarith))

/-- Any subset `A ⊆ ℝ^d` with positive origin-centered upper ball set density has positive
arbitrary-center upper ball density `MeasureTheory.HasPositiveUpperBallDensity A`. -/
theorem HasPositiveUpperBallSetDensity.hasPositiveUpperBallDensity {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : HasPositiveUpperBallSetDensity volume A) :
    HasPositiveUpperBallDensity A := by
  have hpos : 0 < upperBallSetDensityReal volume A :=
    (upperBallSetDensityReal_pos_iff volume A).mpr (hasPositiveUpperBallSetDensity_iff.mp hA)
  set δ : ℝ := upperBallSetDensityReal volume A
  set ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω : 0 < ω := volume_toReal_ball_pos 0 zero_lt_one
  refine ⟨δ / (2 * ω), by positivity, fun R₀ ↦ ?_⟩
  obtain ⟨R, hRtop, hRlim⟩ := exists_seq_tendsto_upperBallSetDensityReal volume A
  have hev_ge : ∀ᶠ n : ℕ in Filter.atTop, max R₀ 1 ≤ R n :=
    hRtop.eventually_ge_atTop (max R₀ 1)
  have hev_ratio : ∀ᶠ n : ℕ in Filter.atTop,
      δ / 2 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 (R n) ∩ A) /
        (R n) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    hRlim.eventually (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨n, hn_ge, hn_ratio⟩ := (hev_ge.and hev_ratio).exists
  have hRn_pos : 0 < R n := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hn_ge)
  refine ⟨R n, (le_max_left R₀ 1).trans hn_ge, hRn_pos, 0, ?_⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hpow_pos : 0 < (R n) ^ d := pow_pos hRn_pos d
  rw [hfin] at hn_ratio
  have hmul : (δ / 2) * (R n) ^ d ≤
      (volume (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R n))).toReal := by
    rw [Set.inter_comm, ← measureReal_def]
    exact ((lt_div_iff₀ hpow_pos).mp hn_ratio).le
  rw [volume_toReal_ball_eq 0 hRn_pos]
  calc (δ / (2 * ω)) * ((R n) ^ d * ω)
      = (δ / 2) * (R n) ^ d := by field_simp [hω.ne']
    _ ≤ (volume (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R n))).toReal := hmul

end DistanceSetBridges

end PaperLib.MeasureTheory

namespace PaperLib.Set

/-- Distinct-point distances `A.distances` are always contained in
`PaperLib.Metric.distanceSet A`. -/
theorem distances_subset_metric_distanceSet {α : Type*} [PseudoMetricSpace α] (A : Set α) :
    A.distances ⊆ PaperLib.Metric.distanceSet A := by
  rintro r ⟨x, hx, y, hy, _, rfl⟩
  exact PaperLib.Metric.mem_distanceSet.mpr ⟨x, hx, y, hy, rfl⟩

/-- In a metric space, removing `0` from `PaperLib.Metric.distanceSet A` recovers the distinct-point
distance set `A.distances`. -/
theorem distances_eq_metric_distanceSet_sdiff_zero {α : Type*} [MetricSpace α] (A : Set α) :
    A.distances = PaperLib.Metric.distanceSet A \ {0} := by
  ext r
  simp only [Set.mem_distances_iff, Set.mem_sdiff, PaperLib.Metric.mem_distanceSet,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨⟨x, hx, y, hy, rfl⟩, dist_ne_zero.mpr hxy⟩
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hne⟩
    exact ⟨x, hx, y, hy, dist_ne_zero.mp hne, rfl⟩

end PaperLib.Set

namespace PaperLib.Metric

/-- In a metric space, the full distance set of a nonempty set `A` is `A.distances ∪ {0}`. -/
theorem distanceSet_eq_distances_union_zero {α : Type*} [MetricSpace α]
    {A : Set α} (hA : A.Nonempty) :
    PaperLib.Metric.distanceSet A = A.distances ∪ {0} := by
  rw [PaperLib.Set.distances_eq_metric_distanceSet_sdiff_zero A, Set.sdiff_union_self,
    Set.union_eq_self_of_subset_right]
  exact Set.singleton_subset_iff.mpr (PaperLib.Metric.zero_mem_distanceSet_iff.mpr hA)

/-- In a metric space, for any `l ≥ 0`, `(l, ∞) ⊆ PaperLib.Metric.distanceSet A` if and only if
`(l, ∞) ⊆ A.distances`. -/
theorem Ioi_subset_distanceSet_iff_Ioi_subset_distances {α : Type*} [MetricSpace α]
    {A : Set α} {l : ℝ} (hl : 0 ≤ l) :
    Set.Ioi l ⊆ PaperLib.Metric.distanceSet A ↔ Set.Ioi l ⊆ A.distances := by
  rw [PaperLib.Set.distances_eq_metric_distanceSet_sdiff_zero A]
  refine ⟨fun h r hr ↦ ⟨h hr, ?_⟩, fun h r hr ↦ (h hr).1⟩
  intro hr0
  subst hr0
  exact absurd hl (not_le_of_gt hr)

end PaperLib.Metric
