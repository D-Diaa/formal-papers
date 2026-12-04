module

public import PaperLib.Analysis.PDE.GrushinOperator.Basic

import PaperLib.Analysis.MetricMeasure.MaximalFunction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Poincaré Inequality and Box Maximal Bound for the Grushin Operator

On `EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)` with degeneracy parameter `0 ≤ s`,
the anisotropic quasi-metric
`d_s((x₁, y₁), (x₂, y₂)) = max ‖x₁ - x₂‖ (‖y₁ - y₂‖ ^ (1 / (1 + s)))`
satisfies the triangle inequality (since `0 < 1 / (1 + s) ≤ 1`), and its metric balls coincide
with the shifted Grushin boxes `z₀ + Q_s(r)`. Consequently, Lebesgue measure is globally doubling
on `d_s`-balls with doubling constant `2 ^ (2 * N_s)`, yielding `L²` boundedness of the centered
Grushin box Hardy–Littlewood maximal operator.

Combining horizontal segments with non-degenerate vertical segments at `‖x‖ ≥ r / 2` when
`1 ≤ N₁` (or direct product convexity when `s = 0`) yields the uniform `(1, 1)`-Poincaré
inequality on shifted Grushin boxes `z₀ + Q_s(r)` for `C¹` functions.

## Main definitions

* `PaperLib.PDE.grushinBoxMaximal`: centered Hardy–Littlewood maximal function on shifted Grushin
  boxes `z₀ + Q_s(r)`.

## Main results

* `PaperLib.PDE.setAverage_abs_le_grushinBoxMaximal`: pointwise domination of shifted-box averages
  `(vol(Q_s(r)))⁻¹ ∫_{z₀ + Q_s(r)} |g(w)| dw` by `grushinBoxMaximal s g z₀`.
* `PaperLib.PDE.exists_grushinBoxMaximal_l2_const`: strong-type `(2, 2)` bound
  `∫ z, (grushinBoxMaximal s g z) ^ 2 ≤ C * ∫ z, (g z) ^ 2` for continuous compactly supported
  functions when `0 ≤ s`.
* `PaperLib.PDE.exists_grushinBox_poincare_const`: uniform `(1, 1)`-Poincaré inequality on shifted
  Grushin boxes `z₀ + Q_s(r)` for `C¹` functions when `0 ≤ s` and `s = 0 ∨ 1 ≤ N₁`.

## References

* B. Franchi, C. E. Gutiérrez, and R. L. Wheeden, *Weighted Sobolev-Poincaré inequalities for
  Grushin type operators*, Comm. Partial Differential Equations 19 (1994).
* R. Monti and D. Morbidelli, *Isoperimetric inequality in the Grushin plane*, J. Geom. Anal. 14
  (2004), DOI: `10.1007/bf02922077`.
* M. Bramanti, *An Invitation to Hypoelliptic Operators and Hörmander's Vector Fields*,
  Springer, Cham, 2014, DOI: `10.1007/978-3-319-02087-7`.
* B. O. Turesson, *Nonlinear Potential Theory and Weighted Sobolev Spaces*, Springer, Berlin, 2000.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

/-- Centered Hardy–Littlewood maximal function on shifted Grushin boxes:
`M_s g(z₀) = sup_{r > 0} (vol(Q_s(r)))⁻¹ ∫_{z₀ + Q_s(r)} |g(w)| dw`. -/
@[expose] def grushinBoxMaximal {N₁ N₂ : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) : ℝ :=
  (⨆ (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal ((volume.real (grushinBox N₁ N₂ s r))⁻¹ *
      ∫ w in (fun z ↦ (z₀.1 + z.1, z₀.2 + z.2)) '' grushinBox N₁ N₂ s r, |g w|)).toReal

/-! ### Anisotropic quasi-metric, doubling measure, and `L²` maximal bound -/

section MaximalBound

/-- Wrapper type carrying the anisotropic Grushin metric on
`EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)`. -/
private structure GrushinPoint (N₁ N₂ : ℕ) (s : ℝ) where
  val : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)

private def GrushinPoint.distVal {N₁ N₂ : ℕ} {s : ℝ} (p q : GrushinPoint N₁ N₂ s) : ℝ :=
  max ‖p.val.1 - q.val.1‖ (‖p.val.2 - q.val.2‖ ^ (1 / (1 + max 0 s)))

private theorem GrushinPoint.distVal_nonneg {N₁ N₂ : ℕ} {s : ℝ} (p q : GrushinPoint N₁ N₂ s) :
    0 ≤ GrushinPoint.distVal p q :=
  le_max_of_le_left (norm_nonneg _)

private theorem GrushinPoint.distVal_self {N₁ N₂ : ℕ} {s : ℝ}
    (p : GrushinPoint N₁ N₂ s) : GrushinPoint.distVal p p = 0 := by
  have _hs : 0 ≤ max 0 s := le_max_left 0 s
  rw [GrushinPoint.distVal, sub_self, sub_self, norm_zero, norm_zero,
    Real.zero_rpow (by positivity), max_self]

private theorem GrushinPoint.distVal_comm {N₁ N₂ : ℕ} {s : ℝ} (p q : GrushinPoint N₁ N₂ s) :
    GrushinPoint.distVal p q = GrushinPoint.distVal q p := by
  simp only [GrushinPoint.distVal, norm_sub_rev]

private theorem GrushinPoint.distVal_triangle {N₁ N₂ : ℕ} {s : ℝ}
    (p q r : GrushinPoint N₁ N₂ s) :
    GrushinPoint.distVal p r ≤ GrushinPoint.distVal p q + GrushinPoint.distVal q r := by
  have hs : 0 ≤ max 0 s := le_max_left 0 s
  have hα0 : 0 ≤ (1 : ℝ) / (1 + max 0 s) := by positivity
  have hα1 : (1 : ℝ) / (1 + max 0 s) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have htri1 : ‖p.val.1 - r.val.1‖ ≤ ‖p.val.1 - q.val.1‖ + ‖q.val.1 - r.val.1‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (p.val.1 - q.val.1) (q.val.1 - r.val.1)
  have htri2 : ‖p.val.2 - r.val.2‖ ≤ ‖p.val.2 - q.val.2‖ + ‖q.val.2 - r.val.2‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (p.val.2 - q.val.2) (q.val.2 - r.val.2)
  refine max_le (htri1.trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
  calc ‖p.val.2 - r.val.2‖ ^ (1 / (1 + max 0 s))
    _ ≤ (‖p.val.2 - q.val.2‖ + ‖q.val.2 - r.val.2‖) ^ (1 / (1 + max 0 s)) :=
      Real.rpow_le_rpow (norm_nonneg _) htri2 hα0
    _ ≤ ‖p.val.2 - q.val.2‖ ^ (1 / (1 + max 0 s)) +
          ‖q.val.2 - r.val.2‖ ^ (1 / (1 + max 0 s)) :=
      Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hα0 hα1
    _ ≤ GrushinPoint.distVal p q + GrushinPoint.distVal q r :=
      add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem GrushinPoint.eq_of_distVal_eq_zero {N₁ N₂ : ℕ} {s : ℝ}
    {p q : GrushinPoint N₁ N₂ s} (h : GrushinPoint.distVal p q = 0) : p = q := by
  have _hs : 0 ≤ max 0 s := le_max_left 0 s
  have h1 : ‖p.val.1 - q.val.1‖ = 0 :=
    le_antisymm ((le_max_left _ _).trans_eq h) (norm_nonneg _)
  have h2 : ‖p.val.2 - q.val.2‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) (by positivity)).mp <|
    le_antisymm ((le_max_right _ _).trans_eq h) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨vp⟩ := p; obtain ⟨vq⟩ := q
  exact congrArg GrushinPoint.mk
    (Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp h1)) (sub_eq_zero.mp (norm_eq_zero.mp h2)))

private instance instMetricSpaceGrushinPoint {N₁ N₂ : ℕ} {s : ℝ} :
    MetricSpace (GrushinPoint N₁ N₂ s) where
  dist := GrushinPoint.distVal
  dist_self := GrushinPoint.distVal_self
  dist_comm := GrushinPoint.distVal_comm
  dist_triangle := GrushinPoint.distVal_triangle
  edist_dist p q := (ENNReal.ofReal_eq_coe_nnreal (GrushinPoint.distVal_nonneg p q)).symm
  eq_of_dist_eq_zero := GrushinPoint.eq_of_distVal_eq_zero

private instance instMeasurableSpaceGrushinPoint {N₁ N₂ : ℕ} {s : ℝ} :
    MeasurableSpace (GrushinPoint N₁ N₂ s) :=
  MeasurableSpace.comap GrushinPoint.val inferInstance

private def GrushinPoint.toProdHomeomorph (N₁ N₂ : ℕ) (s : ℝ) :
    GrushinPoint N₁ N₂ s ≃ₜ (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) := by
  have hs : 0 ≤ max 0 s := le_max_left 0 s
  have h1s : (0 : ℝ) < 1 + max 0 s := by linarith
  have hα : (0 : ℝ) < 1 / (1 + max 0 s) := by positivity
  refine
    { toFun := GrushinPoint.val
      invFun := GrushinPoint.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Metric.continuous_iff.mpr fun p ε hε ↦ ?_
      continuous_invFun := Metric.continuous_iff.mpr fun z ε hε ↦ ?_ }
  · refine ⟨min ε (ε ^ (1 / (1 + max 0 s))), lt_min hε (Real.rpow_pos_of_pos hε _), fun q hq ↦ ?_⟩
    have hq1 : ‖q.val.1 - p.val.1‖ < ε :=
      (le_max_left _ _).trans_lt (hq.trans_le (min_le_left _ _))
    have hq2a : ‖q.val.2 - p.val.2‖ ^ (1 / (1 + max 0 s)) < ε ^ (1 / (1 + max 0 s)) :=
      (le_max_right _ _).trans_lt (hq.trans_le (min_le_right _ _))
    have hq2 : ‖q.val.2 - p.val.2‖ < ε := by
      have hp := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hq2a h1s
      rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel h1s.ne', Real.rpow_one,
        ← Real.rpow_mul hε.le, one_div_mul_cancel h1s.ne', Real.rpow_one] at hp
    rw [Prod.dist_eq]
    exact max_lt hq1 hq2
  · refine ⟨min ε (ε ^ (1 + max 0 s)), lt_min hε (Real.rpow_pos_of_pos hε _), fun w hw ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hw
    have hw1 : ‖w.1 - z.1‖ < ε := hw.1.trans_le (min_le_left _ _)
    have hw2a : ‖w.2 - z.2‖ < ε ^ (1 + max 0 s) := hw.2.trans_le (min_le_right _ _)
    have hw2 : ‖w.2 - z.2‖ ^ (1 / (1 + max 0 s)) < ε := by
      have hp := Real.rpow_lt_rpow (norm_nonneg _) hw2a hα
      rwa [← Real.rpow_mul hε.le, mul_one_div_cancel h1s.ne', Real.rpow_one] at hp
    change max ‖w.1 - z.1‖ (‖w.2 - z.2‖ ^ (1 / (1 + max 0 s))) < ε
    exact max_lt hw1 hw2

private instance instSeparableSpaceGrushinPoint {N₁ N₂ : ℕ} {s : ℝ} :
    TopologicalSpace.SeparableSpace (GrushinPoint N₁ N₂ s) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense
    (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂))
  refine ⟨⟨GrushinPoint.mk '' D, hDc.image _, ?_⟩⟩
  exact ((GrushinPoint.toProdHomeomorph N₁ N₂ s).symm.surjective.denseRange.dense_image
    (GrushinPoint.toProdHomeomorph N₁ N₂ s).symm.continuous hDd)

private instance instSecondCountableTopologyGrushinPoint {N₁ N₂ : ℕ} {s : ℝ} :
    SecondCountableTopology (GrushinPoint N₁ N₂ s) :=
  (GrushinPoint.toProdHomeomorph N₁ N₂ s).isInducing.secondCountableTopology

private instance instOpensMeasurableSpaceGrushinPoint {N₁ N₂ : ℕ} {s : ℝ} :
    OpensMeasurableSpace (GrushinPoint N₁ N₂ s) where
  borel_le := MeasurableSpace.generateFrom_le fun U hU ↦
    ⟨GrushinPoint.mk ⁻¹' U,
      ((GrushinPoint.toProdHomeomorph N₁ N₂ s).symm.isOpen_preimage.mpr hU).measurableSet,
      by ext p; simp⟩

/-- Shifted anisotropic Grushin box `z₀ + Q_s(r)` centered at `z₀`. -/
private def grushinBoxAt {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :=
  (fun w ↦ (z₀.1 + w.1, z₀.2 + w.2)) '' grushinBox N₁ N₂ s r

private theorem mem_grushinBoxAt_iff {N₁ N₂ : ℕ} {s r : ℝ}
    {z₀ z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} :
    z ∈ grushinBoxAt s z₀ r ↔ ‖z.1 - z₀.1‖ < r ∧ ‖z.2 - z₀.2‖ < r ^ (1 + s) := by
  simp only [grushinBoxAt, mem_image, mem_grushinBox]
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    simpa [add_sub_cancel_left] using ⟨hw1, hw2⟩
  · rintro ⟨hz1, hz2⟩
    refine ⟨(z.1 - z₀.1, z.2 - z₀.2), ⟨hz1, hz2⟩, ?_⟩
    ext <;> simp

private theorem grushinBoxAt_eq_prod {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    grushinBoxAt s z₀ r = Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s)) := by
  ext z
  simp [mem_grushinBoxAt_iff, dist_eq_norm]

private theorem GrushinPoint.preimage_mk_ball_eq_grushinBoxAt {N₁ N₂ : ℕ} {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    GrushinPoint.mk ⁻¹' Metric.ball (⟨z₀⟩ : GrushinPoint N₁ N₂ s) r = grushinBoxAt s z₀ r := by
  have h1s : (0 : ℝ) < 1 + s := by linarith
  have hα : (0 : ℝ) < 1 / (1 + s) := by positivity
  ext z
  simp only [mem_preimage, Metric.mem_ball, mem_grushinBoxAt_iff]
  change max ‖z.1 - z₀.1‖ (‖z.2 - z₀.2‖ ^ (1 / (1 + max 0 s))) < r ↔
    ‖z.1 - z₀.1‖ < r ∧ ‖z.2 - z₀.2‖ < r ^ (1 + s)
  rw [max_eq_right hs, max_lt_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) h h1s
    rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel h1s.ne', Real.rpow_one] at hp
  · have hp := Real.rpow_lt_rpow (norm_nonneg _) h hα
    rwa [← Real.rpow_mul hr.le, mul_one_div_cancel h1s.ne', Real.rpow_one] at hp

private def grushinMeasure (N₁ N₂ : ℕ) (s : ℝ) : Measure (GrushinPoint N₁ N₂ s) :=
  Measure.map GrushinPoint.mk volume

private theorem measurable_grushinPoint_mk (N₁ N₂ : ℕ) (s : ℝ) :
    Measurable (GrushinPoint.mk :
      EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → GrushinPoint N₁ N₂ s) := by
  rintro _ ⟨V, hV, rfl⟩
  exact hV

private theorem grushinMeasure_ball_eq_volume_grushinBox {N₁ N₂ : ℕ} {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 < r)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinMeasure N₁ N₂ s (Metric.ball ⟨z₀⟩ r) = volume (grushinBox N₁ N₂ s r) := by
  rw [grushinMeasure, Measure.map_apply (measurable_grushinPoint_mk N₁ N₂ s) measurableSet_ball,
    GrushinPoint.preimage_mk_ball_eq_grushinBoxAt hs hr z₀, grushinBoxAt_eq_prod, grushinBox_def,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
  congr 1 <;> exact Measure.addHaar_ball_center _ _ _

private theorem isDoublingMeasureWith_grushinMeasure {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ≥0, IsDoublingMeasureWith C (grushinMeasure N₁ N₂ s) := by
  let Ns := grushinHomogeneousDim N₁ N₂ s
  let K : ℝ≥0 := Real.toNNReal ((2 : ℝ) ^ Ns)
  refine ⟨K ^ 2, isDoublingMeasureWith_of_ball_two_mul_le fun p r hr ↦ ?_⟩
  cases p with
  | mk z₀ =>
    rw [grushinMeasure_ball_eq_volume_grushinBox hs (by positivity) z₀,
      grushinMeasure_ball_eq_volume_grushinBox hs hr z₀]
    have hvol_lt (ρ : ℝ) : volume (grushinBox N₁ N₂ s ρ) < ⊤ := by
      rw [grushinBox_def, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
    have hreal : volume.real (grushinBox N₁ N₂ s (2 * r)) =
        (2 : ℝ) ^ Ns * volume.real (grushinBox N₁ N₂ s r) := by
      rw [volume_real_grushinBox_eq (by positivity), volume_real_grushinBox_eq hr,
        Real.mul_rpow zero_le_two hr.le]
      ring
    have henn : volume (grushinBox N₁ N₂ s (2 * r)) =
        ENNReal.ofReal ((2 : ℝ) ^ Ns) * volume (grushinBox N₁ N₂ s r) := by
      rw [← ENNReal.ofReal_toReal (hvol_lt (2 * r)).ne, ← ENNReal.ofReal_toReal (hvol_lt r).ne,
        ← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal hreal
    have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ Ns) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact congrArg ENNReal.ofReal (Real.coe_toNNReal _ (by positivity))
    rw [henn, hK_eq]

private theorem integrableOn_compact_of_continuous {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    [IsLocallyFiniteMeasure μ]
    {K : Set α} (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) :
    IntegrableOn f K μ :=
  hf.locallyIntegrable.integrableOn_isCompact hK

private theorem integrableOn_prod_ball {α β : Type*} [NormedAddCommGroup α]
    [ProperSpace α] [MeasureSpace α] [OpensMeasurableSpace α]
    [IsLocallyFiniteMeasure (volume : Measure α)]
    [NormedAddCommGroup β]
    [ProperSpace β] [MeasureSpace β] [OpensMeasurableSpace β]
    [IsLocallyFiniteMeasure (volume : Measure β)]
    {c₁ : α} {r₁ : ℝ} {c₂ : β} {r₂ : ℝ} {f : α × β → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball c₁ r₁ ×ˢ Metric.ball c₂ r₂) :=
  (integrableOn_compact_of_continuous
    ((isCompact_closedBall (x := c₁) (r := r₁)).prod (isCompact_closedBall (x := c₂) (r := r₂)))
    hf).mono_set (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)

private theorem setIntegral_prod' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} {f : α × β → ℝ} (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    ∫ z in s ×ˢ t, f z ∂(μ.prod ν) = ∫ x in s, ∫ y in t, f (x, y) ∂ν ∂μ :=
  setIntegral_prod f hf

private theorem setIntegral_prod_symm' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} {f : α × β → ℝ} (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    ∫ z in s ×ˢ t, f z ∂(μ.prod ν) = ∫ y in t, ∫ x in s, f (x, y) ∂μ ∂ν := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hf
  rw [← Measure.prod_restrict]
  exact integral_prod_symm f hf

private theorem setIntegral_prod_vol {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    {s : Set α} {t : Set β} {f : α × β → ℝ} (hf : IntegrableOn f (s ×ˢ t)) :
    ∫ z in s ×ˢ t, f z = ∫ x in s, ∫ y in t, f (x, y) := by
  rw [Measure.volume_eq_prod] at hf ⊢
  exact setIntegral_prod f hf

private theorem setIntegral_prod_symm_vol {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    {s : Set α} {t : Set β} {f : α × β → ℝ} (hf : IntegrableOn f (s ×ˢ t)) :
    ∫ z in s ×ˢ t, f z = ∫ y in t, ∫ x in s, f (x, y) := by
  rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hf
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_symm f hf

private theorem integrableOn_prod_left' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} {f : α × β → ℝ} (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    IntegrableOn (fun x ↦ ∫ y in t, f (x, y) ∂ν) s μ := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hf
  exact hf.integral_prod_left

private theorem integrableOn_prod_right' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} {f : α × β → ℝ} (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    IntegrableOn (fun y ↦ ∫ x in s, f (x, y) ∂μ) t ν := by
  rw [IntegrableOn, ← Measure.prod_restrict] at hf
  exact hf.integral_prod_right

private theorem integrableOn_grushinBoxAt_of_continuous {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hf : Continuous f) :
    IntegrableOn f (grushinBoxAt s z₀ r) := by
  rw [grushinBoxAt_eq_prod]
  exact integrableOn_prod_ball hf

private theorem grushinBoxAt_measure_lt_top {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    volume (grushinBoxAt s z₀ r) < ⊤ := by
  rw [grushinBoxAt_eq_prod, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

private theorem grushinBoxMaximal_eq_maximalFunction {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {g : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hg : Continuous g)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinBoxMaximal s g z₀ =
      (TauCeti.maximalFunction (grushinMeasure N₁ N₂ s)
        (fun p : GrushinPoint N₁ N₂ s ↦ ENNReal.ofReal |g p.val|) ⟨z₀⟩).toReal := by
  dsimp [grushinBoxMaximal]
  rw [TauCeti.maximalFunction_def]
  congr 2
  ext r
  congr 1
  ext hr
  have hvol_pos : 0 < volume.real (grushinBox N₁ N₂ s r) := volume_real_grushinBox_pos hr
  have hvol_lt : volume (grushinBox N₁ N₂ s r) < ⊤ := by
    rw [grushinBox_def, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have hbox_int : IntegrableOn (fun w ↦ |g w|) (grushinBoxAt s z₀ r) :=
    integrableOn_grushinBoxAt_of_continuous s z₀ r hg.abs
  have hf_meas : Measurable (fun p : GrushinPoint N₁ N₂ s ↦ ENNReal.ofReal |g p.val|) :=
    ENNReal.measurable_ofReal.comp
      (hg.abs.comp (GrushinPoint.toProdHomeomorph N₁ N₂ s).continuous).measurable
  have hball_eq : (⨍⁻ p in Metric.ball (⟨z₀⟩ : GrushinPoint N₁ N₂ s) r,
      ‖ENNReal.ofReal |g p.val|‖ₑ ∂(grushinMeasure N₁ N₂ s)) =
      (volume (grushinBox N₁ N₂ s r))⁻¹ *
        ∫⁻ w in grushinBoxAt s z₀ r, ENNReal.ofReal |g w| := by
    rw [laverage_eq, Measure.restrict_apply_univ,
      grushinMeasure_ball_eq_volume_grushinBox hs hr z₀, grushinMeasure,
      Measure.restrict_map (measurable_grushinPoint_mk N₁ N₂ s) measurableSet_ball,
      lintegral_map hf_meas.eNorm (measurable_grushinPoint_mk N₁ N₂ s),
      GrushinPoint.preimage_mk_ball_eq_grushinBoxAt hs hr z₀]
    simp [div_eq_mul_inv, mul_comm]
  change ENNReal.ofReal ((volume.real (grushinBox N₁ N₂ s r))⁻¹ *
      ∫ w in grushinBoxAt s z₀ r, |g w|) = _
  rw [hball_eq, ← ENNReal.ofReal_toReal hvol_lt.ne, ← Measure.real,
    ← ENNReal.ofReal_inv_of_pos hvol_pos,
    ← ofReal_integral_eq_lintegral_ofReal hbox_int (.of_forall fun _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le)]

/-- Domination of shifted-box averages by the centered Grushin box maximal operator for continuous
compactly supported functions. -/
theorem setAverage_abs_le_grushinBoxMaximal {N₁ N₂ : ℕ} {s r : ℝ}
    (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
      ∫ w in (fun z ↦ (z₀.1 + z.1, z₀.2 + z.2)) '' grushinBox N₁ N₂ s r, |g w| ≤
      grushinBoxMaximal s g z₀ := by
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  let M : ℝ := max B 0
  have _hM_nonneg : 0 ≤ M := le_max_right B 0
  have hbound_all : ∀ (ρ : ℝ), 0 < ρ →
      ENNReal.ofReal ((volume.real (grushinBox N₁ N₂ s ρ))⁻¹ *
        ∫ w in grushinBoxAt s z₀ ρ, |g w|) ≤ ENNReal.ofReal M := by
    intro ρ hρ
    refine ENNReal.ofReal_le_ofReal ?_
    have hvol_pos : 0 < volume.real (grushinBox N₁ N₂ s ρ) := volume_real_grushinBox_pos hρ
    have hbox_meas : MeasurableSet (grushinBoxAt s z₀ ρ) := by
      rw [grushinBoxAt_eq_prod]
      exact measurableSet_ball.prod measurableSet_ball
    have hbox_int : IntegrableOn (fun w ↦ |g w|) (grushinBoxAt s z₀ ρ) :=
      integrableOn_grushinBoxAt_of_continuous s z₀ ρ hg.abs
    calc (volume.real (grushinBox N₁ N₂ s ρ))⁻¹ * ∫ w in grushinBoxAt s z₀ ρ, |g w|
      _ ≤ (volume.real (grushinBox N₁ N₂ s ρ))⁻¹ * ∫ _w in grushinBoxAt s z₀ ρ, M := by
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hbox_int
            (integrableOn_const (grushinBoxAt_measure_lt_top s z₀ ρ).ne) hbox_meas
            fun w _ ↦ (hB w).trans (le_max_left B 0))
          (inv_nonneg.mpr hvol_pos.le)
      _ = (volume.real (grushinBox N₁ N₂ s ρ))⁻¹ * (volume.real (grushinBoxAt s z₀ ρ) * M) := by
        rw [setIntegral_const, smul_eq_mul]
      _ = M := by
        have hvol_eq : volume.real (grushinBoxAt s z₀ ρ) = volume.real (grushinBox N₁ N₂ s ρ) := by
          rw [Measure.real, Measure.real, grushinBoxAt_eq_prod, grushinBox_def,
            Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
          congr 2 <;> exact Measure.addHaar_ball_center _ _ _
        rw [hvol_eq, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
  have hsup_lt : (⨆ (ρ : ℝ) (_ : 0 < ρ),
      ENNReal.ofReal ((volume.real (grushinBox N₁ N₂ s ρ))⁻¹ *
        ∫ w in grushinBoxAt s z₀ ρ, |g w|)) < ⊤ :=
    (iSup₂_le hbound_all).trans_lt ENNReal.ofReal_lt_top
  have hle_sup : ENNReal.ofReal ((volume.real (grushinBox N₁ N₂ s r))⁻¹ *
      ∫ w in grushinBoxAt s z₀ r, |g w|) ≤
      ⨆ (ρ : ℝ) (_ : 0 < ρ),
        ENNReal.ofReal ((volume.real (grushinBox N₁ N₂ s ρ))⁻¹ *
          ∫ w in grushinBoxAt s z₀ ρ, |g w|) :=
    le_iSup₂_of_le r hr le_rfl
  have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hsup_lt.ne).mpr hle_sup
  have hnn : 0 ≤ (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ w in grushinBoxAt s z₀ r, |g w| := by
    have hbox_meas : MeasurableSet (grushinBoxAt s z₀ r) := by
      rw [grushinBoxAt_eq_prod]
      exact measurableSet_ball.prod measurableSet_ball
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg hbox_meas fun _ _ ↦ abs_nonneg _)
  rwa [ENNReal.toReal_ofReal hnn] at hreal

/-- Strong-type `(2, 2)` boundedness of the centered Grushin box maximal operator on continuous
compactly supported functions when `0 ≤ s`. -/
theorem exists_grushinBoxMaximal_l2_const {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∃ C > 0, ∀ (g : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ),
      Continuous g → HasCompactSupport g →
      Integrable (fun z ↦ (grushinBoxMaximal s g z) ^ 2) ∧
      ∫ z, (grushinBoxMaximal s g z) ^ 2 ≤ C * ∫ z, (g z) ^ 2 := by
  obtain ⟨Cd, hCd⟩ := isDoublingMeasureWith_grushinMeasure (N₁ := N₁) (N₂ := N₂) hs
  refine ⟨8 * (Cd : ℝ) ^ 3 + 1, by positivity, fun g hg hgc ↦ ?_⟩
  let hmk_meas := measurable_grushinPoint_mk N₁ N₂ s
  let f : GrushinPoint N₁ N₂ s → ℝ≥0∞ := fun p ↦ ENNReal.ofReal |g p.val|
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp
    (hg.abs.comp (GrushinPoint.toProdHomeomorph N₁ N₂ s).continuous).measurable
  have hg_abs_int : Integrable (fun z ↦ |g z|) := hg.abs.integrable_of_hasCompactSupport hgc.abs
  have hf_lint : ∫⁻ p, f p ∂(grushinMeasure N₁ N₂ s) ≠ ⊤ := by
    rw [grushinMeasure, lintegral_map hf_meas hmk_meas]
    exact hg_abs_int.lintegral_lt_top.ne
  have hae_fin_p : ∀ᵐ p ∂(grushinMeasure N₁ N₂ s),
      TauCeti.maximalFunction (grushinMeasure N₁ N₂ s) f p < ⊤ :=
    hCd.ae_maximalFunction_lt_top hf_lint
  have hae_fin : ∀ᵐ z, TauCeti.maximalFunction (grushinMeasure N₁ N₂ s) f ⟨z⟩ < ⊤ := by
    have hpred : MeasurableSet {p : GrushinPoint N₁ N₂ s |
        TauCeti.maximalFunction (grushinMeasure N₁ N₂ s) f p < ⊤} :=
      measurableSet_lt (hCd.measurable_maximalFunction hf_meas.eNorm.aemeasurable) measurable_const
    rw [ae_iff] at hae_fin_p ⊢
    have hcompl : {a : GrushinPoint N₁ N₂ s |
        ¬TauCeti.maximalFunction (grushinMeasure N₁ N₂ s) f a < ⊤} =
        {p : GrushinPoint N₁ N₂ s |
          TauCeti.maximalFunction (grushinMeasure N₁ N₂ s) f p < ⊤}ᶜ := rfl
    rw [hcompl] at hae_fin_p
    exact (Measure.map_apply hmk_meas hpred.compl).symm.trans hae_fin_p
  have hl2 := hCd.lintegral_rpow_maximalFunction_ennreal_le hf_meas.aemeasurable one_lt_two
  have hg2_eq : (fun z ↦ (g z) ^ 2) = g * g := funext fun z ↦ sq (g z)
  have hg2_supp : HasCompactSupport (fun z ↦ (g z) ^ 2) := hg2_eq ▸ hgc.mul_right
  have hg2_int : Integrable (fun z ↦ (g z) ^ 2) :=
    (hg.pow 2).integrable_of_hasCompactSupport hg2_supp
  have hrhs_lint : ∫⁻ p, f p ^ (2 : ℝ) ∂(grushinMeasure N₁ N₂ s) =
      ENNReal.ofReal (∫ z, (g z) ^ 2) := by
    rw [grushinMeasure, lintegral_map (hf_meas.pow_const (2 : ℝ)) hmk_meas,
      ofReal_integral_eq_lintegral_ofReal hg2_int (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    dsimp [f]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hlhs_lint : ∫⁻ p, TauCeti.maximalFunction (grushinMeasure N₁ N₂ s) f p ^ (2 : ℝ)
        ∂(grushinMeasure N₁ N₂ s) =
      ∫⁻ z, ENNReal.ofReal ((grushinBoxMaximal s g z) ^ 2) := by
    nth_rw 1 [grushinMeasure]
    have hM_meas := hCd.measurable_maximalFunction hf_meas.eNorm.aemeasurable
    rw [lintegral_map (hM_meas.pow_const (2 : ℝ)) hmk_meas]
    refine lintegral_congr_ae (hae_fin.mono fun z hz ↦ ?_)
    dsimp only
    rw [grushinBoxMaximal_eq_maximalFunction hs hg z, ENNReal.rpow_two,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]
  rw [hlhs_lint, hrhs_lint] at hl2
  have hconst_eq : ENNReal.ofReal ((2 : ℝ) * 2 ^ (2 : ℝ) / ((2 : ℝ) - 1)) *
      (Cd : ℝ≥0∞) ^ 3 = ENNReal.ofReal (8 * (Cd : ℝ) ^ 3) := by
    have h8 : (2 : ℝ) * 2 ^ (2 : ℝ) / ((2 : ℝ) - 1) = 8 := by norm_num
    rw [h8, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num), NNReal.coe_pow]
  rw [hconst_eq, ← ENNReal.ofReal_mul (by positivity)] at hl2
  have hm_meas : Measurable (fun z ↦ (grushinBoxMaximal s g z) ^ 2) := by
    have heq : (fun z ↦ (grushinBoxMaximal s g z) ^ 2) =
        fun z ↦ ((TauCeti.maximalFunction (grushinMeasure N₁ N₂ s) f ⟨z⟩).toReal) ^ 2 :=
      funext fun z ↦ by rw [grushinBoxMaximal_eq_maximalFunction hs hg z]
    rw [heq]
    exact (((hCd.measurable_maximalFunction hf_meas.eNorm.aemeasurable).comp
      hmk_meas).ennreal_toReal).pow_const 2
  have hm_int : Integrable (fun z ↦ (grushinBoxMaximal s g z) ^ 2) := by
    refine ⟨hm_meas.aestronglyMeasurable, ?_⟩
    have hnn : (fun z ↦ ‖(grushinBoxMaximal s g z) ^ 2‖ₑ) =
        fun z ↦ ENNReal.ofReal ((grushinBoxMaximal s g z) ^ 2) := by
      ext z
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [HasFiniteIntegral, hnn]
    exact hl2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm_int, ?_⟩
  have hnonneg_rhs : 0 ≤ 8 * (Cd : ℝ) ^ 3 * ∫ z, (g z) ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hint_le : ∫ z, (grushinBoxMaximal s g z) ^ 2 ≤
      8 * (Cd : ℝ) ^ 3 * ∫ z, (g z) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff hnonneg_rhs,
      ofReal_integral_eq_lintegral_ofReal hm_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact hl2
  have hgrad_nonneg : 0 ≤ ∫ z, (g z) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith

end MaximalBound

/-! ### `(1, 1)`-Poincaré inequality on shifted Grushin boxes -/

section PoincareHelpers

private theorem affine_setIntegral_ball_le {d : ℕ} (c u : EuclideanSpace ℝ (Fin d))
    {ρ a : ℝ} (_hρ : 0 < ρ) (ha_lo : 1 / 2 ≤ a) (_ha_hi : a ≤ 1)
    (hsub : ∀ w ∈ Metric.ball c ρ, a • w + u ∈ Metric.ball c ρ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Continuous h) (hh_nonneg : ∀ w, 0 ≤ h w) :
    ∫ w in Metric.ball c ρ, h (a • w + u) ≤ (2 : ℝ) ^ d * ∫ w in Metric.ball c ρ, h w := by
  have ha_pos : 0 < a := by linarith
  let B := Metric.ball c ρ
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    ((Homeomorph.smul (Units.mk0 a ha_pos.ne')).trans (Homeomorph.addRight u)).toMeasurableEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal ((a ^ d)⁻¹) • volume := by
    have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (fun w ↦ w + u) ∘ (fun w ↦ a • w) := rfl
    rw [he_eq, ← Measure.map_map (measurable_add_const u) (measurable_const_smul a)]
    have hm1 : Measure.map (fun w : EuclideanSpace ℝ (Fin d) ↦ a • w) volume =
        ENNReal.ofReal |(a ^ d)⁻¹| • volume := by
      simpa [finrank_euclideanSpace, Fintype.card_fin] using
        Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) ha_pos.ne'
    rw [hm1, abs_of_pos (inv_pos.mpr (pow_pos ha_pos d)), Measure.map_smul,
      map_add_right_eq_self]
    exact (measurable_add_const u).aemeasurable
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hint_B : IntegrableOn h B :=
    (integrableOn_compact_of_continuous (isCompact_closedBall (x := c) (r := ρ)) hh).mono_set
      ball_subset_closedBall
  have himg_sub : e '' B ⊆ B := by
    rintro _ ⟨w, hw, rfl⟩
    exact hsub w hw
  have heq_int : ∫ w in B, h (a • w + u) = (a ^ d)⁻¹ * ∫ y in e '' B, h y := by
    rw [← integral_indicator hB_meas]
    have hind : B.indicator (fun w ↦ h (a • w + u)) = fun w ↦ (e '' B).indicator h (e w) := by
      funext w
      rw [Set.indicator_image e.injective]
      rfl
    rw [hind, ← integral_map_equiv e ((e '' B).indicator h), hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha_pos.le d)), smul_eq_mul,
      integral_indicator (e.measurableEmbedding.measurableSet_image.mpr hB_meas)]
  have hmono_int : ∫ y in e '' B, h y ≤ ∫ y in B, h y :=
    setIntegral_mono_set hint_B (.of_forall hh_nonneg) himg_sub.eventuallySubset
  have ha_inv_le : (a ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ?_ d
    rw [inv_le_comm₀ ha_pos zero_lt_two]
    linarith
  rw [heq_int]
  exact mul_le_mul ha_inv_le hmono_int
    (setIntegral_nonneg (e.measurableEmbedding.measurableSet_image.mpr hB_meas)
      fun y _ ↦ hh_nonneg y)
    (by positivity)

private theorem euclidean_ball_double_integral_sub_le {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ w₁ in Metric.ball c ρ, ∫ w₂ in Metric.ball c ρ, |g w₂ - g w₁| ≤
      (2 : ℝ) ^ (d + 1) * ρ * volume.real (Metric.ball c ρ) *
        ∫ w in Metric.ball c ρ, ‖∇ g w‖ := by
  let B := Metric.ball c ρ
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hg_grad_cont : Continuous (gradient g) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hpt : ∀ w₁ ∈ B, ∀ w₂ ∈ B,
      |g w₂ - g w₁| ≤ (2 * ρ) * ∫ t in Set.Ioc (0 : ℝ) 1, ‖∇ g ((1 - t) • w₁ + t • w₂)‖ := by
    intro w₁ hw₁ w₂ hw₂
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • w₁ + t • w₂
    have hγ_cont : Continuous γ := by continuity
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w₂ - w₁) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) • w₁) ((-1 : ℝ) • w₁) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const w₁
      have h2 : HasDerivAt (fun u : ℝ ↦ u • w₂) ((1 : ℝ) • w₂) t := by
        simpa using (hasDerivAt_id t).smul_const w₂
      convert h1.add h2 using 1
      rw [neg_one_smul, one_smul]
      abel
    have hftc : ∫ t in (0 : ℝ)..1, ⟪∇ g (γ t), w₂ - w₁⟫_ℝ = g w₂ - g w₁ := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (g ∘ γ) (⟪∇ g (γ t), w₂ - w₁⟫_ℝ) t := by
        intro t _
        have hc := (hgd (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        have hinner : fderiv ℝ g (γ t) (w₂ - w₁) = ⟪∇ g (γ t), w₂ - w₁⟫_ℝ := by
          rw [gradient, toDual_symm_apply]
        rwa [hinner] at hc
      have hint : IntervalIntegrable (fun t ↦ ⟪∇ g (γ t), w₂ - w₁⟫_ℝ) volume 0 1 :=
        ((hg_grad_cont.comp hγ_cont).inner continuous_const).intervalIntegrable 0 1
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have hγ0 : γ 0 = w₁ := by simp [γ]
      have hγ1 : γ 1 = w₂ := by simp [γ]
      simpa [Function.comp_apply, hγ0, hγ1] using heq
    have hnorm_sub : ‖w₂ - w₁‖ ≤ 2 * ρ := by
      rw [Metric.mem_ball, dist_eq_norm] at hw₁ hw₂
      have htri : ‖w₂ - w₁‖ ≤ ‖w₂ - c‖ + ‖c - w₁‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w₂ - c) (c - w₁)
      rw [norm_sub_rev c w₁] at htri
      linarith
    have habs_le : |g w₂ - g w₁| ≤ ∫ t in (0 : ℝ)..1, (2 * ρ) * ‖∇ g (γ t)‖ := by
      rw [← hftc]
      refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hg_grad_cont.comp hγ_cont).inner continuous_const).abs.intervalIntegrable 0 1)
        (((hg_grad_cont.comp hγ_cont).norm.const_mul (2 * ρ)).intervalIntegrable 0 1)
        fun t _ ↦ ?_
      calc |⟪∇ g (γ t), w₂ - w₁⟫_ℝ|
        _ ≤ ‖∇ g (γ t)‖ * ‖w₂ - w₁‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖∇ g (γ t)‖ * (2 * ρ) :=
          mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg _)
        _ = (2 * ρ) * ‖∇ g (γ t)‖ := mul_comm _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one] at habs_le
    exact habs_le
  set I : Set ℝ := Set.Ioc (0 : ℝ) 1
  set F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ → ℝ :=
    fun q ↦ ‖∇ g ((1 - q.2) • q.1.1 + q.2 • q.1.2)‖
  have hF_cont : Continuous F := by
    refine hg_grad_cont.norm.comp ?_
    exact ((continuous_const.sub continuous_snd).smul (continuous_fst.comp continuous_fst)).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))
  have hFt_cont : ∀ t : ℝ, Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖∇ g ((1 - t) • p.1 + t • p.2)‖) := fun t ↦
    hg_grad_cont.norm.comp ((continuous_fst.const_smul (1 - t)).add (continuous_snd.const_smul t))
  have hBB_comp : IsCompact (Metric.closedBall c ρ ×ˢ Metric.closedBall c ρ) :=
    (isCompact_closedBall (x := c) (r := ρ)).prod (isCompact_closedBall (x := c) (r := ρ))
  have hBB_sub : B ×ˢ B ⊆ Metric.closedBall c ρ ×ˢ Metric.closedBall c ρ :=
    Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hF_int : IntegrableOn F ((B ×ˢ B) ×ˢ I) (volume.prod volume) :=
    (integrableOn_compact_of_continuous (hBB_comp.prod isCompact_Icc) hF_cont).mono_set
      (Set.prod_mono hBB_sub Ioc_subset_Icc_self)
  have hsub_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |g p.2 - g p.1|) (B ×ˢ B) :=
    integrableOn_prod_ball ((hg.continuous.comp continuous_snd).sub
      (hg.continuous.comp continuous_fst)).abs
  have hrhs_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (2 * ρ) * ∫ t in I, F (p, t)) (B ×ˢ B) :=
    (integrableOn_prod_left' hF_int).const_mul (2 * ρ)
  have hstep1 : ∫ w₁ in B, ∫ w₂ in B, |g w₂ - g w₁| ≤
      (2 * ρ) * ∫ t in I, ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖ := by
    rw [← setIntegral_prod_vol hsub_int]
    calc ∫ p in B ×ˢ B, |g p.2 - g p.1|
      _ ≤ ∫ p in B ×ˢ B, (2 * ρ) * ∫ t in I, F (p, t) :=
        setIntegral_mono_on hsub_int hrhs_int (hB_meas.prod hB_meas)
          fun p hp ↦ hpt p.1 hp.1 p.2 hp.2
      _ = (2 * ρ) * ∫ p in B ×ˢ B, ∫ t in I, F (p, t) := integral_const_mul _ _
      _ = (2 * ρ) * ∫ q in (B ×ˢ B) ×ˢ I, F q ∂(volume.prod volume) := by
        rw [← setIntegral_prod F hF_int]
      _ = (2 * ρ) * ∫ t in I, ∫ p in B ×ˢ B, F (p, t) := by
        rw [← Measure.prod_restrict, integral_prod_symm F
          (by rwa [IntegrableOn, ← Measure.prod_restrict] at hF_int)]
      _ = (2 * ρ) * ∫ t in I, ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖ := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        exact setIntegral_prod_vol (integrableOn_prod_ball (hFt_cont t))
  have hslice : ∀ t ∈ I, ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖ ≤
      (2 : ℝ) ^ d * volume.real B * ∫ w in B, ‖∇ g w‖ := by
    rintro t ⟨ht0, ht1⟩
    have hFt_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖∇ g ((1 - t) • p.1 + t • p.2)‖) (B ×ˢ B) :=
      integrableOn_prod_ball (hFt_cont t)
    by_cases ht_half : t ≤ 1 / 2
    · rw [← setIntegral_prod_vol hFt_int, setIntegral_prod_symm_vol hFt_int]
      have hinner : ∀ w₂ ∈ B, ∫ w₁ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖ ≤
          (2 : ℝ) ^ d * ∫ w in B, ‖∇ g w‖ := by
        intro w₂ hw₂
        refine affine_setIntegral_ball_le c (t • w₂) hρ (by linarith) (by linarith)
          (fun w₁ hw₁ ↦ (convex_ball c ρ) hw₁ hw₂ (by linarith) ht0.le (by ring))
          hg_grad_cont.norm fun _ ↦ norm_nonneg _
      calc ∫ w₂ in B, ∫ w₁ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖
        _ ≤ ∫ _w₂ in B, (2 : ℝ) ^ d * ∫ w in B, ‖∇ g w‖ :=
          setIntegral_mono_on (integrableOn_prod_right' hFt_int)
            (integrableOn_const measure_ball_lt_top.ne) hB_meas hinner
        _ = volume.real B * ((2 : ℝ) ^ d * ∫ w in B, ‖∇ g w‖) := by
          rw [setIntegral_const, smul_eq_mul]
        _ = (2 : ℝ) ^ d * volume.real B * ∫ w in B, ‖∇ g w‖ := by ring
    · push Not at ht_half
      have hinner : ∀ w₁ ∈ B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖ ≤
          (2 : ℝ) ^ d * ∫ w in B, ‖∇ g w‖ := by
        intro w₁ hw₁
        have heq : (fun w₂ ↦ ‖∇ g ((1 - t) • w₁ + t • w₂)‖) =
            fun w₂ ↦ ‖∇ g (t • w₂ + (1 - t) • w₁)‖ := funext fun w₂ ↦ by rw [add_comm]
        rw [heq]
        refine affine_setIntegral_ball_le c ((1 - t) • w₁) hρ ht_half.le ht1
          (fun w₂ hw₂ ↦ ?_) hg_grad_cont.norm fun _ ↦ norm_nonneg _
        rw [add_comm]
        exact (convex_ball c ρ) hw₁ hw₂ (by linarith) ht0.le (by ring)
      calc ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖
        _ ≤ ∫ _w₁ in B, (2 : ℝ) ^ d * ∫ w in B, ‖∇ g w‖ :=
          setIntegral_mono_on (integrableOn_prod_left' hFt_int)
            (integrableOn_const measure_ball_lt_top.ne) hB_meas hinner
        _ = volume.real B * ((2 : ℝ) ^ d * ∫ w in B, ‖∇ g w‖) := by
          rw [setIntegral_const, smul_eq_mul]
        _ = (2 : ℝ) ^ d * volume.real B * ∫ w in B, ‖∇ g w‖ := by ring
  have houter : ∫ t in I, ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖ ≤
      (2 : ℝ) ^ d * volume.real B * ∫ w in B, ‖∇ g w‖ := by
    have hinner_int : IntegrableOn (fun t ↦ ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖)
        I := by
      have heq : (fun t ↦ ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖) =
          fun t ↦ ∫ p in B ×ˢ B, F (p, t) :=
        funext fun t ↦ (setIntegral_prod_vol (integrableOn_prod_ball (hFt_cont t))).symm
      rw [heq]
      exact integrableOn_prod_right' hF_int
    calc ∫ t in I, ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖
      _ ≤ ∫ _t in I, (2 : ℝ) ^ d * volume.real B * ∫ w in B, ‖∇ g w‖ :=
        setIntegral_mono_on hinner_int
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hslice
      _ = volume.real I * ((2 : ℝ) ^ d * volume.real B * ∫ w in B, ‖∇ g w‖) := by
        rw [setIntegral_const, smul_eq_mul]
      _ = (2 : ℝ) ^ d * volume.real B * ∫ w in B, ‖∇ g w‖ := by simp [I, Real.volume_real_Ioc]
  calc ∫ w₁ in B, ∫ w₂ in B, |g w₂ - g w₁|
    _ ≤ (2 * ρ) * ∫ t in I, ∫ w₁ in B, ∫ w₂ in B, ‖∇ g ((1 - t) • w₁ + t • w₂)‖ := hstep1
    _ ≤ (2 * ρ) * ((2 : ℝ) ^ d * volume.real B * ∫ w in B, ‖∇ g w‖) :=
      mul_le_mul_of_nonneg_left houter (show 0 ≤ 2 * ρ by positivity)
    _ = (2 : ℝ) ^ (d + 1) * ρ * volume.real B * ∫ w in B, ‖∇ g w‖ := by
      rw [pow_succ']
      ring

private theorem norm_grad_fst_le_sqrt_grushinGradSq {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    ‖∇ (fun x ↦ u (x, z.2)) z.1‖ ≤ Real.sqrt (grushinGradSq s u z) := by
  rw [grushinGradSq_def]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))

private theorem rpow_mul_norm_grad_snd_le_sqrt_grushinGradSq {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    ‖z.1‖ ^ s * ‖∇ (fun y ↦ u (z.1, y)) z.2‖ ≤ Real.sqrt (grushinGradSq s u z) := by
  rw [grushinGradSq_def]
  have hsq : (‖z.1‖ ^ s * ‖∇ (fun y ↦ u (z.1, y)) z.2‖) ^ 2 =
      ‖z.1‖ ^ (2 * s) * ‖∇ (fun y ↦ u (z.1, y)) z.2‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (‖z.1‖ ^ s) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 2; push_cast; ring
  exact (Real.sqrt_sq (by positivity)).symm.trans_le
    (Real.sqrt_le_sqrt (hsq.le.trans (le_add_of_nonneg_left (sq_nonneg _))))

private theorem grushinBoxAt_volume_real_eq {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r : ℝ) :
    volume.real (grushinBoxAt s z₀ r) = volume.real (grushinBox N₁ N₂ s r) := by
  rw [Measure.real, Measure.real, grushinBoxAt_eq_prod, grushinBox_def,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
  congr 2 <;> exact Measure.addHaar_ball_center _ _ _

private theorem grushinBoxAt_horiz_double_integral_le {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ z₁ in grushinBoxAt s z₀ r, ∫ z₂ in grushinBoxAt s z₀ r, |u (z₂.1, z₁.2) - u z₁| ≤
      (2 : ℝ) ^ (N₁ + 1) * r * volume.real (grushinBox N₁ N₂ s r) *
        ∫ z in grushinBoxAt s z₀ r, Real.sqrt (grushinGradSq s u z) := by
  let B₁ := Metric.ball z₀.1 r
  let B₂ := Metric.ball z₀.2 (r ^ (1 + s))
  have hB_eq : grushinBoxAt s z₀ r = B₁ ×ˢ B₂ := grushinBoxAt_eq_prod s z₀ r
  have hvol_eq : volume.real (grushinBox N₁ N₂ s r) = volume.real B₁ * volume.real B₂ := by
    rw [← grushinBoxAt_volume_real_eq s z₀ r, hB_eq, Measure.real, Measure.volume_eq_prod,
      Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real]
  have hu_cont : Continuous u := hu.continuous
  have hg_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ‖∇ (fun x ↦ u (x, z.2)) z.1‖) := by
    have hgrad : Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
        ∇ (fun x ↦ u (x, z.2)) z.1) := by
      have hfun : (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
          ∇ (fun x ↦ u (x, z.2)) z.1) = fun z ↦ (grushinGrad s u z).1 :=
        funext fun z ↦ (grushinGrad_fst s u z).symm
      rw [hfun]
      exact continuous_fst.comp (continuous_grushinGrad hs hu)
    exact hgrad.norm
  rw [hB_eq]
  have hstep1 : ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u (z₂.1, z₁.2) - u z₁| =
      volume.real B₂ * ∫ z₁ in B₁ ×ˢ B₂, ∫ x₂ in B₁, |u (x₂, z₁.2) - u z₁| := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun z₁ _ ↦ ?_
    have hinner_int : IntegrableOn (fun z₂ :
        EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
        |u (z₂.1, z₁.2) - u z₁|) (B₁ ×ˢ B₂) :=
      integrableOn_prod_ball
        ((hu_cont.comp (continuous_fst.prodMk continuous_const)).sub continuous_const).abs
    rw [setIntegral_prod_symm_vol hinner_int]
    simp [smul_eq_mul]
  have hF_int : IntegrableOn (fun z₁ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ∫ x₂ in B₁, |u (x₂, z₁.2) - u z₁|) (B₁ ×ˢ B₂) :=
    integrableOn_prod_left' <|
      (integrableOn_compact_of_continuous
        (((isCompact_closedBall (x := z₀.1) (r := r)).prod
          (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s)))).prod
          (isCompact_closedBall (x := z₀.1) (r := r)))
        ((hu_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).sub
          (hu_cont.comp continuous_fst)).abs).mono_set
        (Set.prod_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
          ball_subset_closedBall)
  have hslice_y : ∀ y₁ ∈ B₂, ∫ x₁ in B₁, ∫ x₂ in B₁, |u (x₂, y₁) - u (x₁, y₁)| ≤
      (2 : ℝ) ^ (N₁ + 1) * r * volume.real B₁ * ∫ x in B₁, ‖∇ (fun x' ↦ u (x', y₁)) x‖ :=
    fun y₁ _ ↦ euclidean_ball_double_integral_sub_le z₀.1 hr
      (hu.comp (contDiff_id.prodMk (contDiff_const (c := y₁))))
  have hg_int_B : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ‖∇ (fun x ↦ u (x, z.2)) z.1‖) (B₁ ×ˢ B₂) := integrableOn_prod_ball hg_cont
  have hsq_int : IntegrableOn (fun z ↦ Real.sqrt (grushinGradSq s u z)) (B₁ ×ˢ B₂) :=
    integrableOn_prod_ball (continuous_grushinGradSq hs hu).sqrt
  rw [hstep1, setIntegral_prod_symm_vol hF_int]
  calc volume.real B₂ * ∫ y₁ in B₂, ∫ x₁ in B₁, ∫ x₂ in B₁, |u (x₂, y₁) - u (x₁, y₁)|
    _ ≤ volume.real B₂ * ∫ y₁ in B₂,
          ((2 : ℝ) ^ (N₁ + 1) * r * volume.real B₁ * ∫ x in B₁, ‖∇ (fun x' ↦ u (x', y₁)) x‖) :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrableOn_prod_right' hF_int)
          ((integrableOn_prod_right' hg_int_B).const_mul _) measurableSet_ball hslice_y)
        ENNReal.toReal_nonneg
    _ = (2 : ℝ) ^ (N₁ + 1) * r * (volume.real B₁ * volume.real B₂) *
          ∫ y₁ in B₂, ∫ x in B₁, ‖∇ (fun x' ↦ u (x', y₁)) x‖ := by rw [integral_const_mul]; ring
    _ = (2 : ℝ) ^ (N₁ + 1) * r * volume.real (grushinBox N₁ N₂ s r) *
          ∫ z in B₁ ×ˢ B₂, ‖∇ (fun x ↦ u (x, z.2)) z.1‖ := by
      rw [hvol_eq, setIntegral_prod_symm_vol hg_int_B]
    _ ≤ (2 : ℝ) ^ (N₁ + 1) * r * volume.real (grushinBox N₁ N₂ s r) *
          ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_on hg_int_B hsq_int
        (measurableSet_ball.prod measurableSet_ball)
        fun z _ ↦ norm_grad_fst_le_sqrt_grushinGradSq s u z) (by positivity)

private theorem grushinBoxAt_vert_double_integral_le {N₁ N₂ : ℕ} (s : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) {r : ℝ} (hr : 0 < r)
    (x_mid : EuclideanSpace ℝ (Fin N₁))
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ z₁ in grushinBoxAt s z₀ r, ∫ z₂ in grushinBoxAt s z₀ r, |u (x_mid, z₂.2) - u (x_mid, z₁.2)| ≤
      (2 : ℝ) ^ (N₂ + 1) * r ^ (1 + s) * volume.real (Metric.ball z₀.1 r) *
        volume.real (grushinBox N₁ N₂ s r) *
        ∫ y in Metric.ball z₀.2 (r ^ (1 + s)), ‖∇ (fun y' ↦ u (x_mid, y')) y‖ := by
  let B₁ := Metric.ball z₀.1 r
  let B₂ := Metric.ball z₀.2 (r ^ (1 + s))
  have hB_eq : grushinBoxAt s z₀ r = B₁ ×ˢ B₂ := grushinBoxAt_eq_prod s z₀ r
  have hvol_eq : volume.real (grushinBox N₁ N₂ s r) = volume.real B₁ * volume.real B₂ := by
    rw [← grushinBoxAt_volume_real_eq s z₀ r, hB_eq, Measure.real, Measure.volume_eq_prod,
      Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real]
  have hu_cont : Continuous u := hu.continuous
  rw [hB_eq]
  have hstep1 : ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u (x_mid, z₂.2) - u (x_mid, z₁.2)| =
      volume.real B₁ * ∫ z₁ in B₁ ×ˢ B₂, ∫ y₂ in B₂, |u (x_mid, y₂) - u (x_mid, z₁.2)| := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun z₁ _ ↦ ?_
    have hinner_int : IntegrableOn (fun z₂ :
        EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
        |u (x_mid, z₂.2) - u (x_mid, z₁.2)|) (B₁ ×ˢ B₂) :=
      integrableOn_prod_ball
        ((hu_cont.comp (continuous_const.prodMk continuous_snd)).sub continuous_const).abs
    rw [setIntegral_prod_vol hinner_int]
    simp [smul_eq_mul]
  have hF_int : IntegrableOn (fun z₁ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ∫ y₂ in B₂, |u (x_mid, y₂) - u (x_mid, z₁.2)|) (B₁ ×ˢ B₂) :=
    integrableOn_prod_left' <|
      (integrableOn_compact_of_continuous
        (((isCompact_closedBall (x := z₀.1) (r := r)).prod
          (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s)))).prod
          (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s))))
        ((hu_cont.comp (continuous_const.prodMk continuous_snd)).sub
          (hu_cont.comp
            (continuous_const.prodMk (continuous_snd.comp continuous_fst)))).abs).mono_set
        (Set.prod_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
          ball_subset_closedBall)
  have hstep2 : ∫ z₁ in B₁ ×ˢ B₂, ∫ y₂ in B₂, |u (x_mid, y₂) - u (x_mid, z₁.2)| =
      volume.real B₁ * ∫ y₁ in B₂, ∫ y₂ in B₂, |u (x_mid, y₂) - u (x_mid, y₁)| := by
    rw [setIntegral_prod_vol hF_int]
    simp [smul_eq_mul]
  rw [hstep1, hstep2]
  have heuc := euclidean_ball_double_integral_sub_le z₀.2 (ρ := r ^ (1 + s))
    (Real.rpow_pos_of_pos hr _) (hu.comp ((contDiff_const (c := x_mid)).prodMk contDiff_id))
  calc volume.real B₁ * (volume.real B₁ * ∫ y₁ in B₂, ∫ y₂ in B₂, |u (x_mid, y₂) - u (x_mid, y₁)|)
    _ ≤ volume.real B₁ * (volume.real B₁ * ((2 : ℝ) ^ (N₂ + 1) * r ^ (1 + s) * volume.real B₂ *
          ∫ y in B₂, ‖∇ (fun y' ↦ u (x_mid, y')) y‖)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heuc ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg
    _ = (2 : ℝ) ^ (N₂ + 1) * r ^ (1 + s) * volume.real B₁ * (volume.real B₁ * volume.real B₂) *
          ∫ y in B₂, ‖∇ (fun y' ↦ u (x_mid, y')) y‖ := by ring
    _ = (2 : ℝ) ^ (N₂ + 1) * r ^ (1 + s) * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
          ∫ y in B₂, ‖∇ (fun y' ↦ u (x_mid, y')) y‖ := by rw [hvol_eq]

private theorem integrableOn_two_box {N₁ N₂ : ℕ}
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r s : ℝ)
    {f : (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ×
      (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) → ℝ}
    (hf : Continuous f) :
    IntegrableOn f
      ((Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s))) ×ˢ
        (Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s)))) :=
  let c₁ := isCompact_closedBall (x := z₀.1) (r := r)
  let c₂ := isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s))
  (integrableOn_compact_of_continuous ((c₁.prod c₂).prod (c₁.prod c₂)) hf).mono_set
    (Set.prod_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
      (Set.prod_mono ball_subset_closedBall ball_subset_closedBall))

private theorem integrableOn_three_box {N₁ N₂ : ℕ}
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r s : ℝ)
    {f : EuclideanSpace ℝ (Fin N₁) ×
      ((EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ×
        (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂))) → ℝ}
    (hf : Continuous f) :
    IntegrableOn f
      ((Metric.ball z₀.1 r \ Metric.ball 0 (r / 2)) ×ˢ
        ((Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s))) ×ˢ
          (Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s))))) := by
  let c₁ := isCompact_closedBall (x := z₀.1) (r := r)
  let c₂ := isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s))
  exact (integrableOn_compact_of_continuous
    (c₁.prod ((c₁.prod c₂).prod (c₁.prod c₂))) hf).mono_set
    (Set.prod_mono (Set.sdiff_subset.trans ball_subset_closedBall)
      (Set.prod_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)))

private theorem integrableOn_three_box_double_integral {N₁ N₂ : ℕ}
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) (r s : ℝ)
    {f : EuclideanSpace ℝ (Fin N₁) →
      (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) →
      (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) → ℝ}
    (hf : Continuous fun q : EuclideanSpace ℝ (Fin N₁) ×
      ((EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ×
        (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂))) ↦ f q.1 q.2.1 q.2.2) :
    IntegrableOn (fun x_mid ↦
      ∫ z₁ in Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s)),
      ∫ z₂ in Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s)), f x_mid z₁ z₂)
      (Metric.ball z₀.1 r \ Metric.ball 0 (r / 2)) := by
  have hp := integrableOn_three_box z₀ r s hf
  have heq : (fun x_mid ↦
      ∫ z₁ in Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s)),
      ∫ z₂ in Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s)), f x_mid z₁ z₂) =
      fun x_mid ↦ ∫ p in (Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s))) ×ˢ
        (Metric.ball z₀.1 r ×ˢ Metric.ball z₀.2 (r ^ (1 + s))), f x_mid p.1 p.2 :=
    funext fun x_mid ↦ (setIntegral_prod'
      (integrableOn_two_box z₀ r s (hf.comp (continuous_const.prodMk continuous_id)))).symm
  rw [heq]
  exact integrableOn_prod_left' hp

private theorem grushinBoxAt_double_integral_sub_le_zero {N₁ N₂ : ℕ}
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ z₁ in grushinBoxAt 0 z₀ r, ∫ z₂ in grushinBoxAt 0 z₀ r, |u z₂ - u z₁| ≤
      ((2 : ℝ) ^ (N₁ + 1) + (2 : ℝ) ^ (N₂ + 1)) * r * volume.real (grushinBox N₁ N₂ 0 r) *
        ∫ z in grushinBoxAt 0 z₀ r, Real.sqrt (grushinGradSq 0 u z) := by
  let B₁ := Metric.ball z₀.1 r
  let B₂ := Metric.ball z₀.2 (r ^ (1 + (0 : ℝ)))
  have hB₂_eq : B₂ = Metric.ball z₀.2 r := by simp [B₂]
  have hB_eq : grushinBoxAt 0 z₀ r = B₁ ×ˢ B₂ := grushinBoxAt_eq_prod 0 z₀ r
  have hvol_eq : volume.real (grushinBox N₁ N₂ 0 r) = volume.real B₁ * volume.real B₂ := by
    rw [← grushinBoxAt_volume_real_eq 0 z₀ r, hB_eq, Measure.real, Measure.volume_eq_prod,
      Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real]
  have hu_cont : Continuous u := hu.continuous
  have hg_cont : Continuous (fun z ↦ Real.sqrt (grushinGradSq 0 u z)) :=
    (continuous_grushinGradSq le_rfl hu).sqrt
  have hg_int : IntegrableOn (fun z ↦ Real.sqrt (grushinGradSq 0 u z)) (B₁ ×ˢ B₂) :=
    integrableOn_prod_ball hg_cont
  let mk2 := fun (g : (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ×
      (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) → ℝ) (hg : Continuous g) ↦
    integrableOn_two_box z₀ r 0 (f := g) hg
  have hsub_int := mk2 (fun p ↦ |u p.2 - u p.1|)
    ((hu_cont.comp continuous_snd).sub (hu_cont.comp continuous_fst)).abs
  have ht1_int := mk2 (fun p ↦ |u (p.2.1, p.1.2) - u p.1|)
    (((hu_cont.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))).sub (hu_cont.comp continuous_fst)).abs)
  have ht2_int := mk2 (fun p ↦ |u p.2 - u (p.2.1, p.1.2)|)
    (((hu_cont.comp continuous_snd).sub
      (hu_cont.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)))).abs)
  have hsplit : ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u z₁| ≤
      (∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u (z₂.1, z₁.2) - u z₁|) +
        ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u (z₂.1, z₁.2)| := by
    rw [← setIntegral_prod_vol hsub_int, ← setIntegral_prod_vol ht1_int,
      ← setIntegral_prod_vol ht2_int]
    exact (setIntegral_mono_on hsub_int (ht1_int.add ht2_int)
      ((measurableSet_ball.prod measurableSet_ball).prod
        (measurableSet_ball.prod measurableSet_ball)) fun p _ ↦ by
        simpa [sub_add_sub_cancel] using
          abs_add_le (u (p.2.1, p.1.2) - u p.1) (u p.2 - u (p.2.1, p.1.2))).trans_eq
      (integral_add ht1_int ht2_int)
  have h1 := grushinBoxAt_horiz_double_integral_le le_rfl z₀ hr hu
  rw [hB_eq] at h1
  have h2 : ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u (z₂.1, z₁.2)| ≤
      (2 : ℝ) ^ (N₂ + 1) * r * volume.real (grushinBox N₁ N₂ 0 r) *
        ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq 0 u z) := by
    have h2a : ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u (z₂.1, z₁.2)| =
        volume.real B₁ * ∫ z₂ in B₁ ×ˢ B₂, ∫ y₁ in B₂, |u z₂ - u (z₂.1, y₁)| := by
      rw [← setIntegral_prod' ht2_int, setIntegral_prod_symm' ht2_int, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun z₂ _ ↦ ?_
      have hinner : IntegrableOn (fun z₁ :
          EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
          |u z₂ - u (z₂.1, z₁.2)|) (B₁ ×ˢ B₂) :=
        integrableOn_prod_ball
          (continuous_const.sub (hu_cont.comp (continuous_const.prodMk continuous_snd))).abs
      rw [setIntegral_prod_vol hinner]
      simp [smul_eq_mul]
    have hF2 : IntegrableOn (fun z₂ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
        ∫ y₁ in B₂, |u z₂ - u (z₂.1, y₁)|) (B₁ ×ˢ B₂) := by
      have h4 : IntegrableOn (fun p :
          (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) × EuclideanSpace ℝ (Fin N₂) ↦
          |u p.1 - u (p.1.1, p.2)|) ((B₁ ×ˢ B₂) ×ˢ B₂) :=
        (integrableOn_compact_of_continuous
          (((isCompact_closedBall (x := z₀.1) (r := r)).prod
            (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + 0)))).prod
            (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + 0))))
          ((hu_cont.comp continuous_fst).sub
            (hu_cont.comp
              ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).abs).mono_set
          (Set.prod_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
            ball_subset_closedBall)
      exact integrableOn_prod_left' h4
    have hslice_x : ∀ x₂ ∈ B₁, ∫ y₂ in B₂, ∫ y₁ in B₂, |u (x₂, y₂) - u (x₂, y₁)| ≤
        (2 : ℝ) ^ (N₂ + 1) * r * volume.real B₂ *
          ∫ y in B₂, Real.sqrt (grushinGradSq 0 u (x₂, y)) := by
      intro x₂ _
      have heuc := euclidean_ball_double_integral_sub_le z₀.2 hr
        (hu.comp ((contDiff_const (c := x₂)).prodMk contDiff_id))
      rw [← hB₂_eq] at heuc
      have hswap : ∫ y₂ in B₂, ∫ y₁ in B₂, |u (x₂, y₂) - u (x₂, y₁)| =
          ∫ y₁ in B₂, ∫ y₂ in B₂, |u (x₂, y₂) - u (x₂, y₁)| := by
        have hp : IntegrableOn (fun q :
            EuclideanSpace ℝ (Fin N₂) × EuclideanSpace ℝ (Fin N₂) ↦
            |u (x₂, q.2) - u (x₂, q.1)|) (B₂ ×ˢ B₂) :=
          integrableOn_prod_ball
            ((hu_cont.comp (continuous_const.prodMk continuous_snd)).sub
              (hu_cont.comp (continuous_const.prodMk continuous_fst))).abs
        rw [← setIntegral_prod' hp, setIntegral_prod_symm' hp]
      rw [hswap]
      refine heuc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine setIntegral_mono_on ?_
        ((integrableOn_compact_of_continuous (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + 0)))
          (hg_cont.comp ((continuous_const (y := x₂)).prodMk continuous_id))).mono_set
          ball_subset_closedBall)
        measurableSet_ball fun y _ ↦ ?_
      · have hg2_cont : Continuous (fun y : EuclideanSpace ℝ (Fin N₂) ↦
            ‖∇ (fun y' ↦ u (x₂, y')) y‖) := by
          have hfun : (fun y : EuclideanSpace ℝ (Fin N₂) ↦ ‖∇ (fun y' ↦ u (x₂, y')) y‖) =
              fun y ↦ ‖(toDual ℝ (EuclideanSpace ℝ (Fin N₂))).symm
                (fderiv ℝ (fun y' ↦ u (x₂, y')) y)‖ := funext fun _ ↦ rfl
          rw [hfun]
          exact ((toDual ℝ _).symm.continuous.comp
            ((hu.comp ((contDiff_const (c := x₂)).prodMk contDiff_id)).continuous_fderiv
              one_ne_zero)).norm
        exact (integrableOn_compact_of_continuous
          (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + 0))) hg2_cont).mono_set
          ball_subset_closedBall
      · have h0 := rpow_mul_norm_grad_snd_le_sqrt_grushinGradSq 0 u (x₂, y)
        rw [Real.rpow_zero, one_mul] at h0; exact h0
    rw [h2a, setIntegral_prod_vol hF2]
    calc volume.real B₁ * ∫ x₂ in B₁, ∫ y₂ in B₂, ∫ y₁ in B₂, |u (x₂, y₂) - u (x₂, y₁)|
      _ ≤ volume.real B₁ * ∫ x₂ in B₁,
            ((2 : ℝ) ^ (N₂ + 1) * r * volume.real B₂ *
              ∫ y in B₂, Real.sqrt (grushinGradSq 0 u (x₂, y))) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on (integrableOn_prod_left' hF2)
            ((integrableOn_prod_left' hg_int).const_mul _) measurableSet_ball hslice_x)
          ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ (N₂ + 1) * r * (volume.real B₁ * volume.real B₂) *
            ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq 0 u z) := by
        rw [integral_const_mul, setIntegral_prod_vol hg_int]; ring
      _ = (2 : ℝ) ^ (N₂ + 1) * r * volume.real (grushinBox N₁ N₂ 0 r) *
            ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq 0 u z) := by rw [hvol_eq]
  rw [hB_eq]
  calc ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u z₁|
    _ ≤ ((2 : ℝ) ^ (N₁ + 1) * r * volume.real (grushinBox N₁ N₂ 0 r) *
          ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq 0 u z)) +
        ((2 : ℝ) ^ (N₂ + 1) * r * volume.real (grushinBox N₁ N₂ 0 r) *
          ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq 0 u z)) :=
      hsplit.trans (add_le_add h1 h2)
    _ = ((2 : ℝ) ^ (N₁ + 1) + (2 : ℝ) ^ (N₂ + 1)) * r * volume.real (grushinBox N₁ N₂ 0 r) *
          ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq 0 u z) := by ring

private theorem grushinBoxAt_double_integral_sub_le_pos_dim {N₁ N₂ : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hN₁ : 1 ≤ N₁)
    (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ z₁ in grushinBoxAt s z₀ r, ∫ z₂ in grushinBoxAt s z₀ r, |u z₂ - u z₁| ≤
      ((2 : ℝ) ^ (N₁ + 3) + 2 * (2 : ℝ) ^ (N₂ + s + 1)) * r *
        volume.real (grushinBox N₁ N₂ s r) *
        ∫ z in grushinBoxAt s z₀ r, Real.sqrt (grushinGradSq s u z) := by
  let B₁ := Metric.ball z₀.1 r
  let B₂ := Metric.ball z₀.2 (r ^ (1 + s))
  let A := B₁ \ Metric.ball 0 (r / 2)
  have hB_eq : grushinBoxAt s z₀ r = B₁ ×ˢ B₂ := grushinBoxAt_eq_prod s z₀ r
  have hvol_eq : volume.real (grushinBox N₁ N₂ s r) = volume.real B₁ * volume.real B₂ := by
    rw [← grushinBoxAt_volume_real_eq s z₀ r, hB_eq, Measure.real, Measure.volume_eq_prod,
      Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real]
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hfinA : volume A ≠ ⊤ := (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top |>.ne
  have hvol_half : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2)) ≤
      (1 / 2 : ℝ) * volume.real B₁ := by
    have hb_half : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2)) =
        (1 / 2 : ℝ) ^ N₁ *
          (r ^ N₁ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) 1)) := by
      rw [Measure.real, Measure.addHaar_ball_of_pos _ _ (half_pos hr), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (half_pos hr).le _), finrank_euclideanSpace,
        Fintype.card_fin, Measure.real]; ring
    have hb_full : volume.real B₁ =
        r ^ N₁ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) 1) := by
      rw [Measure.real, Measure.addHaar_ball_center, Measure.addHaar_ball_of_pos _ _ hr,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), finrank_euclideanSpace,
        Fintype.card_fin, Measure.real]
    have hpow_le : (1 / 2 : ℝ) ^ N₁ ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hN₁
    rw [hb_half, hb_full]
    exact mul_le_mul_of_nonneg_right hpow_le
      (mul_nonneg (pow_nonneg hr.le _) ENNReal.toReal_nonneg)
  have hvol_A : (1 / 2 : ℝ) * volume.real B₁ ≤ volume.real A := by
    have hdiff : volume.real B₁ -
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2)) ≤ volume.real A := by
      rw [Measure.real, Measure.real, Measure.real]
      have hsub_le : volume B₁ ≤
          volume A + volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2)) := by
        calc volume B₁ ≤ volume (A ∪ Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2)) :=
              measure_mono fun x hx ↦ by
                by_cases hx0 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2)
                · exact Or.inr hx0
                · exact Or.inl ⟨hx, hx0⟩
          _ ≤ volume A + volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2)) :=
            measure_union_le _ _
      have hfin0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2)) ≠ ⊤ :=
        measure_ball_lt_top.ne
      have hreal_le := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinA, hfin0⟩) hsub_le
      rw [ENNReal.toReal_add hfinA hfin0] at hreal_le
      linarith
    linarith
  have hB1_pos : 0 < volume.real B₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z₀.1 hr).ne' measure_ball_lt_top.ne
  have hvol_A_pos : 0 < volume.real A := by linarith
  have hu_cont : Continuous u := hu.continuous
  have hg_cont : Continuous (fun z ↦ Real.sqrt (grushinGradSq s u z)) :=
    (continuous_grushinGradSq hs hu).sqrt
  have hg_int : IntegrableOn (fun z ↦ Real.sqrt (grushinGradSq s u z)) (B₁ ×ˢ B₂) :=
    integrableOn_prod_ball hg_cont
  let mk2 := fun (g : (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ×
      (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) → ℝ) (hg : Continuous g) ↦
    integrableOn_two_box z₀ r s (f := g) hg
  have hsub_int := mk2 (fun p ↦ |u p.2 - u p.1|)
    ((hu_cont.comp continuous_snd).sub (hu_cont.comp continuous_fst)).abs
  let T₁ : EuclideanSpace ℝ (Fin N₁) → ℝ :=
    fun x_mid ↦ ∫ z₁ in B₁ ×ˢ B₂, ∫ _z₂ in B₁ ×ˢ B₂, |u (x_mid, z₁.2) - u z₁|
  let T₂ : EuclideanSpace ℝ (Fin N₁) → ℝ :=
    fun x_mid ↦ ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u (x_mid, z₂.2) - u (x_mid, z₁.2)|
  let T₃ : EuclideanSpace ℝ (Fin N₁) → ℝ :=
    fun x_mid ↦ ∫ _z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u (x_mid, z₂.2)|
  have hT2_int : IntegrableOn T₂ A :=
    integrableOn_three_box_double_integral z₀ r s
      (((hu_cont.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))).sub
        (hu_cont.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_snd))))).abs)
  have havg_A : volume.real A * ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u z₁| ≤
      (∫ x_mid in A, T₁ x_mid) + (∫ x_mid in A, T₂ x_mid) + (∫ x_mid in A, T₃ x_mid) := by
    have hT1_int : IntegrableOn T₁ A :=
      integrableOn_three_box_double_integral z₀ r s
        (((hu_cont.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_snd)))).sub
          (hu_cont.comp (continuous_fst.comp continuous_snd))).abs)
    have hT3_int : IntegrableOn T₃ A :=
      integrableOn_three_box_double_integral z₀ r s
        (((hu_cont.comp (continuous_snd.comp continuous_snd)).sub
          (hu_cont.comp (continuous_fst.prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))).abs)
    have hpt_A : ∀ x_mid ∈ A,
        (∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u z₁|) ≤ T₁ x_mid + T₂ x_mid + T₃ x_mid := by
      intro x_mid _
      dsimp [T₁, T₂, T₃]
      have hi1 := mk2 (fun p ↦ |u (x_mid, p.1.2) - u p.1|)
        (((hu_cont.comp (continuous_const.prodMk (continuous_snd.comp continuous_fst))).sub
          (hu_cont.comp continuous_fst)).abs)
      have hi2 := mk2 (fun p ↦ |u (x_mid, p.2.2) - u (x_mid, p.1.2)|)
        (((hu_cont.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))).sub
          (hu_cont.comp (continuous_const.prodMk (continuous_snd.comp continuous_fst)))).abs)
      have hi3 := mk2 (fun p ↦ |u p.2 - u (x_mid, p.2.2)|)
        (((hu_cont.comp continuous_snd).sub
          (hu_cont.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd)))).abs)
      rw [← setIntegral_prod_vol hsub_int, ← setIntegral_prod_vol hi1,
        ← setIntegral_prod_vol hi2, ← setIntegral_prod_vol hi3]
      refine (setIntegral_mono_on hsub_int ((hi1.add hi2).add hi3)
        ((measurableSet_ball.prod measurableSet_ball).prod
          (measurableSet_ball.prod measurableSet_ball)) fun p _ ↦ ?_).trans_eq
        ((integral_add (hi1.add hi2) hi3).trans (congrArg (· + _) (integral_add hi1 hi2)))
      have h12 := abs_sub_le (u (x_mid, p.2.2)) (u (x_mid, p.1.2)) (u p.1)
      have h123 := abs_sub_le (u p.2) (u (x_mid, p.2.2)) (u p.1)
      dsimp only [Pi.add_apply]; linarith
    calc volume.real A * ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u z₁|
      _ = ∫ _x_mid in A, ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u z₁| := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x_mid in A, (T₁ x_mid + T₂ x_mid + T₃ x_mid) :=
        setIntegral_mono_on (integrableOn_const hfinA) ((hT1_int.add hT2_int).add hT3_int)
          hA_meas hpt_A
      _ = (∫ x_mid in A, T₁ x_mid) + (∫ x_mid in A, T₂ x_mid) + (∫ x_mid in A, T₃ x_mid) :=
        (integral_add (hT1_int.add hT2_int) hT3_int).trans
          (congrArg (· + _) (integral_add hT1_int hT2_int))
  have hhor1 : ∫ x_mid in A, T₁ x_mid ≤
      (2 : ℝ) ^ (N₁ + 1) * r * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
        ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z) := by
    have hconst_z2 : ∀ x_mid, T₁ x_mid =
        volume.real (grushinBox N₁ N₂ s r) * ∫ z₁ in B₁ ×ˢ B₂, |u (x_mid, z₁.2) - u z₁| := by
      intro x_mid; dsimp [T₁]; rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun z₁ _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul, ← hB_eq, grushinBoxAt_volume_real_eq]
    simp_rw [hconst_z2]; rw [integral_const_mul]
    have hA_le_B1 : (∫ x_mid in A, ∫ z₁ in B₁ ×ˢ B₂, |u (x_mid, z₁.2) - u z₁|) ≤
        ∫ x_mid in B₁, ∫ z₁ in B₁ ×ˢ B₂, |u (x_mid, z₁.2) - u z₁| := by
      have hp : IntegrableOn (fun q : EuclideanSpace ℝ (Fin N₁) ×
          (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ↦
          |u (q.1, q.2.2) - u q.2|) (B₁ ×ˢ (B₁ ×ˢ B₂)) :=
        (integrableOn_compact_of_continuous
          ((isCompact_closedBall (x := z₀.1) (r := r)).prod
            ((isCompact_closedBall (x := z₀.1) (r := r)).prod
              (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s)))))
          ((hu_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).sub
            (hu_cont.comp continuous_snd)).abs).mono_set
          (Set.prod_mono ball_subset_closedBall
            (Set.prod_mono ball_subset_closedBall ball_subset_closedBall))
      exact setIntegral_mono_set (integrableOn_prod_left' hp)
        (.of_forall fun _ ↦ setIntegral_nonneg (measurableSet_ball.prod measurableSet_ball)
          fun _ _ ↦ abs_nonneg _) Set.sdiff_subset.eventuallySubset
    have hB1_eq_hor : volume.real (grushinBox N₁ N₂ s r) *
        (∫ x_mid in B₁, ∫ z₁ in B₁ ×ˢ B₂, |u (x_mid, z₁.2) - u z₁|) =
        volume.real B₁ * ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u (z₂.1, z₁.2) - u z₁| := by
      have hp := mk2 (fun p ↦ |u (p.2.1, p.1.2) - u p.1|)
        (((hu_cont.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_fst))).sub (hu_cont.comp continuous_fst)).abs)
      rw [← setIntegral_prod' hp, setIntegral_prod_symm' hp]
      have hdrop_y2 : ∫ z₂ in B₁ ×ˢ B₂, ∫ z₁ in B₁ ×ˢ B₂, |u (z₂.1, z₁.2) - u z₁| =
          volume.real B₂ * ∫ x_mid in B₁, ∫ z₁ in B₁ ×ˢ B₂, |u (x_mid, z₁.2) - u z₁| := by
        rw [setIntegral_prod_vol (integrableOn_prod_right' hp)]
        simp [smul_eq_mul, integral_const_mul]
        rfl
      rw [hdrop_y2, hvol_eq]; ring
    have hhor_base := grushinBoxAt_horiz_double_integral_le hs z₀ hr hu
    rw [hB_eq] at hhor_base
    calc volume.real (grushinBox N₁ N₂ s r) *
          ∫ x_mid in A, ∫ z₁ in B₁ ×ˢ B₂, |u (x_mid, z₁.2) - u z₁|
      _ ≤ volume.real (grushinBox N₁ N₂ s r) *
            ∫ x_mid in B₁, ∫ z₁ in B₁ ×ˢ B₂, |u (x_mid, z₁.2) - u z₁| :=
        mul_le_mul_of_nonneg_left hA_le_B1 ENNReal.toReal_nonneg
      _ = volume.real B₁ * ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u (z₂.1, z₁.2) - u z₁| :=
        hB1_eq_hor
      _ ≤ volume.real B₁ * ((2 : ℝ) ^ (N₁ + 1) * r * volume.real (grushinBox N₁ N₂ s r) *
            ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z)) :=
        mul_le_mul_of_nonneg_left hhor_base ENNReal.toReal_nonneg
      _ = (2 : ℝ) ^ (N₁ + 1) * r * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
            ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z) := by ring
  have hhor3 : ∫ x_mid in A, T₃ x_mid ≤
      (2 : ℝ) ^ (N₁ + 1) * r * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
        ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z) := by
    have hswap_inner : ∀ x_mid, T₃ x_mid = T₁ x_mid := by
      intro x_mid; dsimp [T₁, T₃]
      have hp := mk2 (fun p ↦ |u p.2 - u (x_mid, p.2.2)|)
        (((hu_cont.comp continuous_snd).sub
          (hu_cont.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd)))).abs)
      rw [← setIntegral_prod' hp, setIntegral_prod_symm' hp]
      refine setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun z₁ _ ↦
        setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) fun z₂ _ ↦ ?_
      exact abs_sub_comm _ _
    simp_rw [hswap_inner]; exact hhor1
  have hvert2 : ∫ x_mid in A, T₂ x_mid ≤
      (2 : ℝ) ^ (N₂ + s + 1) * r * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
        ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z) := by
    have hslice_A : ∀ x_mid ∈ A, T₂ x_mid ≤
        (2 : ℝ) ^ (N₂ + s + 1) * r * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
          ∫ y in B₂, Real.sqrt (grushinGradSq s u (x_mid, y)) := by
      intro x_mid hx_mid; dsimp [T₂]
      have hnorm_ge : r / 2 ≤ ‖x_mid‖ := by
        have hnot : x_mid ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N₁)) (r / 2) := hx_mid.2
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot; exact hnot
      have hr1s_le : r ^ (1 + s) ≤ (2 : ℝ) ^ s * r * ‖x_mid‖ ^ s := by
        have h2x : r ≤ 2 * ‖x_mid‖ := by linarith
        calc r ^ (1 + s) = r ^ (1 : ℝ) * r ^ s := Real.rpow_add hr 1 s
          _ = r * r ^ s := by rw [Real.rpow_one]
          _ ≤ r * (2 * ‖x_mid‖) ^ s :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le h2x hs) hr.le
          _ = (2 : ℝ) ^ s * r * ‖x_mid‖ ^ s := by
            rw [Real.mul_rpow zero_le_two (norm_nonneg _)]; ring
      have hv := grushinBoxAt_vert_double_integral_le s z₀ hr x_mid hu
      rw [hB_eq] at hv
      have hy_int1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N₂) ↦
          ‖∇ (fun y' ↦ u (x_mid, y')) y‖) B₂ := by
        have hg2_cont : Continuous (fun y : EuclideanSpace ℝ (Fin N₂) ↦
            ‖∇ (fun y' ↦ u (x_mid, y')) y‖) := by
          have hfun : (fun y : EuclideanSpace ℝ (Fin N₂) ↦
              ‖∇ (fun y' ↦ u (x_mid, y')) y‖) =
              fun y ↦ ‖(toDual ℝ (EuclideanSpace ℝ (Fin N₂))).symm
                (fderiv ℝ (fun y' ↦ u (x_mid, y')) y)‖ := funext fun _ ↦ rfl
          rw [hfun]
          exact ((toDual ℝ _).symm.continuous.comp
            ((hu.comp (contDiff_const.prodMk contDiff_id)).continuous_fderiv one_ne_zero)).norm
        exact (integrableOn_compact_of_continuous
          (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s))) hg2_cont).mono_set
          ball_subset_closedBall
      have hy_int2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N₂) ↦
          Real.sqrt (grushinGradSq s u (x_mid, y))) B₂ :=
        (integrableOn_compact_of_continuous
          (isCompact_closedBall (x := z₀.2) (r := r ^ (1 + s)))
          (hg_cont.comp (continuous_const.prodMk continuous_id))).mono_set ball_subset_closedBall
      have hgrad_y : r ^ (1 + s) * ∫ y in B₂, ‖∇ (fun y' ↦ u (x_mid, y')) y‖ ≤
          (2 : ℝ) ^ s * r * ∫ y in B₂, Real.sqrt (grushinGradSq s u (x_mid, y)) := by
        calc r ^ (1 + s) * ∫ y in B₂, ‖∇ (fun y' ↦ u (x_mid, y')) y‖
          _ ≤ ((2 : ℝ) ^ s * r * ‖x_mid‖ ^ s) * ∫ y in B₂, ‖∇ (fun y' ↦ u (x_mid, y')) y‖ :=
            mul_le_mul_of_nonneg_right hr1s_le
              (setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _)
          _ = (2 : ℝ) ^ s * r * ∫ y in B₂, ‖x_mid‖ ^ s * ‖∇ (fun y' ↦ u (x_mid, y')) y‖ := by
            rw [integral_const_mul]; ring
          _ ≤ (2 : ℝ) ^ s * r * ∫ y in B₂, Real.sqrt (grushinGradSq s u (x_mid, y)) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on (hy_int1.const_mul _) hy_int2 measurableSet_ball fun y _ ↦
                rpow_mul_norm_grad_snd_le_sqrt_grushinGradSq s u (x_mid, y))
              (by positivity)
      have hpow_eq : (2 : ℝ) ^ (N₂ + 1) * ((2 : ℝ) ^ s * r) = (2 : ℝ) ^ (N₂ + s + 1) * r := by
        have h2e : (2 : ℝ) ^ (N₂ + 1) * (2 : ℝ) ^ s = (2 : ℝ) ^ (N₂ + s + 1) := by
          rw [← Real.rpow_natCast (2 : ℝ) (N₂ + 1), ← Real.rpow_add zero_lt_two]
          congr 1; push_cast; ring
        linear_combination r * h2e
      calc T₂ x_mid
        _ ≤ (2 : ℝ) ^ (N₂ + 1) * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
              (r ^ (1 + s) * ∫ y in B₂, ‖∇ (fun y' ↦ u (x_mid, y')) y‖) := by
          dsimp [T₂]; linarith [hv]
        _ ≤ (2 : ℝ) ^ (N₂ + 1) * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
              ((2 : ℝ) ^ s * r * ∫ y in B₂, Real.sqrt (grushinGradSq s u (x_mid, y))) :=
          mul_le_mul_of_nonneg_left hgrad_y (by positivity)
        _ = (2 : ℝ) ^ (N₂ + s + 1) * r * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
              ∫ y in B₂, Real.sqrt (grushinGradSq s u (x_mid, y)) := by
          rw [← hpow_eq]; ring
    calc ∫ x_mid in A, T₂ x_mid
      _ ≤ ∫ x_mid in A, (2 : ℝ) ^ (N₂ + s + 1) * r * volume.real B₁ *
            volume.real (grushinBox N₁ N₂ s r) *
            ∫ y in B₂, Real.sqrt (grushinGradSq s u (x_mid, y)) :=
        setIntegral_mono_on hT2_int
          (((integrableOn_prod_left' hg_int).mono_set Set.sdiff_subset).const_mul _)
          hA_meas hslice_A
      _ = (2 : ℝ) ^ (N₂ + s + 1) * r * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
            ∫ x_mid in A, ∫ y in B₂, Real.sqrt (grushinGradSq s u (x_mid, y)) :=
        integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ (N₂ + s + 1) * r * volume.real B₁ * volume.real (grushinBox N₁ N₂ s r) *
            ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [setIntegral_prod_vol hg_int]
        exact setIntegral_mono_set (integrableOn_prod_left' hg_int)
          (.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.sqrt_nonneg _)
          Set.sdiff_subset.eventuallySubset
  have hgrad_nonneg : 0 ≤ ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z) :=
    setIntegral_nonneg (measurableSet_ball.prod measurableSet_ball) fun _ _ ↦ Real.sqrt_nonneg _
  have hsum_A : volume.real A * ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u z₁| ≤
      volume.real A * (((2 : ℝ) ^ (N₁ + 3) + 2 * (2 : ℝ) ^ (N₂ + s + 1)) * r *
        volume.real (grushinBox N₁ N₂ s r) *
        ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z)) := by
    have hpow_N1 : 2 * (2 : ℝ) ^ (N₁ + 1) = (2 : ℝ) ^ (N₁ + 2) := by rw [pow_succ']; ring
    have hpow_N1' : 2 * (2 : ℝ) ^ (N₁ + 2) = (2 : ℝ) ^ (N₁ + 3) := by rw [pow_succ']; ring
    have h3 : (∫ x_mid in A, T₁ x_mid) + (∫ x_mid in A, T₂ x_mid) + (∫ x_mid in A, T₃ x_mid) ≤
        volume.real B₁ * (((2 : ℝ) ^ (N₁ + 2) + (2 : ℝ) ^ (N₂ + s + 1)) * r *
          volume.real (grushinBox N₁ N₂ s r) *
          ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z)) := by
      have h123_sum :
          (∫ x_mid in A, T₁ x_mid) + (∫ x_mid in A, T₂ x_mid) + (∫ x_mid in A, T₃ x_mid) ≤
          volume.real B₁ * ((2 * (2 : ℝ) ^ (N₁ + 1) + (2 : ℝ) ^ (N₂ + s + 1)) * r *
            volume.real (grushinBox N₁ N₂ s r) *
            ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z)) := by
        linarith [hhor1, hvert2, hhor3]
      rw [hpow_N1] at h123_sum; exact h123_sum
    have hB1_mul : volume.real B₁ * (((2 : ℝ) ^ (N₁ + 2) + (2 : ℝ) ^ (N₂ + s + 1)) * r *
          volume.real (grushinBox N₁ N₂ s r) *
          ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z)) ≤
        (2 * volume.real A) * (((2 : ℝ) ^ (N₁ + 2) + (2 : ℝ) ^ (N₂ + s + 1)) * r *
          volume.real (grushinBox N₁ N₂ s r) *
          ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) hgrad_nonneg)
    calc volume.real A * ∫ z₁ in B₁ ×ˢ B₂, ∫ z₂ in B₁ ×ˢ B₂, |u z₂ - u z₁|
      _ ≤ (∫ x_mid in A, T₁ x_mid) + (∫ x_mid in A, T₂ x_mid) + (∫ x_mid in A, T₃ x_mid) := havg_A
      _ ≤ (2 * volume.real A) * (((2 : ℝ) ^ (N₁ + 2) + (2 : ℝ) ^ (N₂ + s + 1)) * r *
            volume.real (grushinBox N₁ N₂ s r) *
            ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z)) := h3.trans hB1_mul
      _ = volume.real A * (((2 : ℝ) ^ (N₁ + 3) + 2 * (2 : ℝ) ^ (N₂ + s + 1)) * r *
            volume.real (grushinBox N₁ N₂ s r) *
            ∫ z in B₁ ×ˢ B₂, Real.sqrt (grushinGradSq s u z)) := by rw [← hpow_N1']; ring
  rw [hB_eq]; exact le_of_mul_le_mul_left hsum_A hvol_A_pos

private theorem grushinBoxAt_double_integral_sub_le {N₁ N₂ : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hN₁ : s = 0 ∨ 1 ≤ N₁) :
    ∃ C_P > 0, ∀ (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂))
      {r : ℝ} (_ : 0 < r)
      (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ) (_ : ContDiff ℝ 1 u),
      ∫ z₁ in grushinBoxAt s z₀ r, ∫ z₂ in grushinBoxAt s z₀ r, |u z₂ - u z₁| ≤
        C_P * r * volume.real (grushinBox N₁ N₂ s r) *
          ∫ z in grushinBoxAt s z₀ r, Real.sqrt (grushinGradSq s u z) := by
  rcases hN₁ with rfl | hN₁
  · exact ⟨(2 : ℝ) ^ (N₁ + 1) + (2 : ℝ) ^ (N₂ + 1), by positivity,
      fun z₀ _ hr u hu ↦ grushinBoxAt_double_integral_sub_le_zero z₀ hr hu⟩
  · exact ⟨(2 : ℝ) ^ (N₁ + 3) + 2 * (2 : ℝ) ^ (N₂ + s + 1), by positivity,
      fun z₀ _ hr u hu ↦ grushinBoxAt_double_integral_sub_le_pos_dim hs hN₁ z₀ hr hu⟩

/-- Uniform `(1, 1)`-Poincaré inequality on shifted Grushin boxes `z₀ + Q_s(r)` for `C¹`
functions when `0 ≤ s` and `s = 0 ∨ 1 ≤ N₁`. -/
theorem exists_grushinBox_poincare_const {N₁ N₂ : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hdeg : s = 0 ∨ 1 ≤ N₁) :
    ∃ C > 0, ∀ (z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) {r : ℝ}
      (_hr : 0 < r) {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
      (_hu : ContDiff ℝ 1 u),
      ∫ z₁ in (fun z ↦ (z₀.1 + z.1, z₀.2 + z.2)) '' grushinBox N₁ N₂ s r,
        |u z₁ - (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
          ∫ z in (fun z ↦ (z₀.1 + z.1, z₀.2 + z.2)) '' grushinBox N₁ N₂ s r, u z| ≤
      C * r * ∫ z in (fun z ↦ (z₀.1 + z.1, z₀.2 + z.2)) '' grushinBox N₁ N₂ s r,
        Real.sqrt (grushinGradSq s u z) := by
  obtain ⟨C_P, hCP, hbox⟩ := grushinBoxAt_double_integral_sub_le (N₁ := N₁) (N₂ := N₂) hs hdeg
  refine ⟨C_P, hCP, fun z₀ r hr u hu ↦ ?_⟩
  change ∫ z₁ in grushinBoxAt s z₀ r,
      |u z₁ - (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z₂ in grushinBoxAt s z₀ r, u z₂| ≤
    C_P * r * ∫ z in grushinBoxAt s z₀ r, Real.sqrt (grushinGradSq s u z)
  have hvol_pos : 0 < volume.real (grushinBox N₁ N₂ s r) := volume_real_grushinBox_pos hr
  have hQ_meas : MeasurableSet (grushinBoxAt s z₀ r) := by
    rw [grushinBoxAt_eq_prod]; exact measurableSet_ball.prod measurableSet_ball
  have hu_int : IntegrableOn u (grushinBoxAt s z₀ r) :=
    integrableOn_grushinBoxAt_of_continuous s z₀ r hu.continuous
  have hpt : ∀ z₁ ∈ grushinBoxAt s z₀ r,
      |u z₁ - (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z₂ in grushinBoxAt s z₀ r, u z₂| ≤
      (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z₂ in grushinBoxAt s z₀ r, |u z₂ - u z₁| := by
    intro z₁ _
    have hconst : u z₁ = (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
        ∫ _z₂ in grushinBoxAt s z₀ r, u z₁ := by
      rw [setIntegral_const, smul_eq_mul, grushinBoxAt_volume_real_eq, ← mul_assoc,
        inv_mul_cancel₀ hvol_pos.ne', one_mul]
    have hdiff : u z₁ - (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z₂ in grushinBoxAt s z₀ r, u z₂ =
        (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z₂ in grushinBoxAt s z₀ r, (u z₁ - u z₂) := by
      conv_lhs => rw [hconst]
      rw [← mul_sub,
        ← integral_sub (integrableOn_const (grushinBoxAt_measure_lt_top s z₀ r).ne) hu_int]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun hQ_meas fun z₂ _ ↦ abs_sub_comm _ _)
  have hpair_int : IntegrableOn (fun p :
      (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ×
      (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ↦ |u p.2 - u p.1|)
      (grushinBoxAt s z₀ r ×ˢ grushinBoxAt s z₀ r) := by
    rw [grushinBoxAt_eq_prod]
    exact integrableOn_two_box z₀ r s
      ((hu.continuous.comp continuous_snd).sub (hu.continuous.comp continuous_fst)).abs
  have hlhs_int : IntegrableOn (fun z₁ ↦
      |u z₁ - (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z₂ in grushinBoxAt s z₀ r, u z₂|)
      (grushinBoxAt s z₀ r) :=
    (hu_int.sub (integrableOn_const (grushinBoxAt_measure_lt_top s z₀ r).ne)).norm
  calc ∫ z₁ in grushinBoxAt s z₀ r,
        |u z₁ - (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z₂ in grushinBoxAt s z₀ r, u z₂|
    _ ≤ ∫ z₁ in grushinBoxAt s z₀ r,
          (volume.real (grushinBox N₁ N₂ s r))⁻¹ * ∫ z₂ in grushinBoxAt s z₀ r, |u z₂ - u z₁| :=
      setIntegral_mono_on hlhs_int ((integrableOn_prod_left' hpair_int).const_mul _) hQ_meas hpt
    _ = (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
          ∫ z₁ in grushinBoxAt s z₀ r, ∫ z₂ in grushinBoxAt s z₀ r, |u z₂ - u z₁| :=
      integral_const_mul _ _
    _ ≤ (volume.real (grushinBox N₁ N₂ s r))⁻¹ *
          (C_P * r * volume.real (grushinBox N₁ N₂ s r) *
            ∫ z in grushinBoxAt s z₀ r, Real.sqrt (grushinGradSq s u z)) :=
      mul_le_mul_of_nonneg_left (hbox z₀ hr u hu) (inv_nonneg.mpr hvol_pos.le)
    _ = C_P * r * ∫ z in grushinBoxAt s z₀ r, Real.sqrt (grushinGradSq s u z) := by
      have hinv : (volume.real (grushinBox N₁ N₂ s r))⁻¹ * volume.real (grushinBox N₁ N₂ s r) = 1 :=
        inv_mul_cancel₀ hvol_pos.ne'
      linear_combination (C_P * r *
        ∫ z in grushinBoxAt s z₀ r, Real.sqrt (grushinGradSq s u z)) * hinv

end PoincareHelpers

end PaperLib.PDE
