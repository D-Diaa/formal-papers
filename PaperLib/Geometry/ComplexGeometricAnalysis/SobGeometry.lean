module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Topology.Path.Variation

/-!
# Metric Annuli, Hein's SOB Geometry, and Weighted Sobolev Inequalities

Geometric analysis infrastructure on complete metric measure spaces for Hein's $\mathrm{SOB}(\nu)$
condition, relative connected annuli, and weighted $L^2$-to-$L^\beta$ Sobolev inequalities:

1. **Metric annuli**: open and closed metric annuli `Metric.metricAnnulus` and
   `Metric.closedMetricAnnulus`, membership characterizations, openness and closedness, inclusion
   and monotonicity laws, degenerate-radius emptiness, and identification with
   `Metric.ball p r₂ \ Metric.closedBall p r₁`.
2. **Relative connected annuli (RCA)**: `Metric.HasRelativeConnectedAnnuli` joining equidistant
   points at scale $D > C$ by rectifiable paths of variation $\le C D$ inside
   `Metric.metricAnnulus p (D / C) (C * D)`, together with bi-Lipschitz invariance on geodesic
   metric spaces `Metric.HasRelativeConnectedAnnuli.of_biLipschitz` and the one-dimensional
   counterexample `Metric.not_hasRelativeConnectedAnnuli_real` on `ℝ`.
3. **Hein's $\mathrm{SOB}(\nu)$ condition**: `MeasureTheory.IsSOB` combining polynomial upper volume
   growth, quadratic Ricci lower decay, local ball volume non-collapsing, and relative connected
   annuli, together with projections, Ricci monotonicity (`MeasureTheory.IsSOB.mono_ricci`), global
   volume lower growth (`MeasureTheory.IsSOB.volume_lower`), uniqueness of the volume exponent
   (`MeasureTheory.IsSOB.exponent_unique`), stability under two-sided measure comparability
   (`MeasureTheory.IsSOB.of_measure_equiv`), and bi-Lipschitz invariance on geodesic spaces
   (`MeasureTheory.IsSOB.of_biLipschitz`).
4. **Weighted Sobolev inequalities and `[Nontrivial]` witnesses**:
   `MeasureTheory.HasWeightedSobolevInequality` with measure-rescaling and weight-monotonicity
   closure, the flat Euclidean plane witness `MeasureTheory.isSOB_complex_volume` for $\nu = 2$,
   exponent sharpness `MeasureTheory.not_isSOB_complex_volume_of_ne_two` for $\nu \ne 2$, and the
   real-line obstruction `MeasureTheory.not_isSOB_real`.

## Main declarations

- `Metric.metricAnnulus`, `Metric.closedMetricAnnulus`, `Metric.isOpen_metricAnnulus`,
  `Metric.isClosed_closedMetricAnnulus`, `Metric.metricAnnulus_eq_diff_closedBall`.
- `Metric.HasRelativeConnectedAnnuli`, `Metric.HasRelativeConnectedAnnuli.of_biLipschitz`,
  `Metric.not_hasRelativeConnectedAnnuli_real`.
- `MeasureTheory.IsSOB`, `MeasureTheory.IsSOB.mono_ricci`, `MeasureTheory.IsSOB.volume_lower`,
  `MeasureTheory.IsSOB.exponent_unique`, `MeasureTheory.IsSOB.of_measure_equiv`,
  `MeasureTheory.IsSOB.of_biLipschitz`.
- `MeasureTheory.HasWeightedSobolevInequality`,
  `MeasureTheory.HasWeightedSobolevInequality.const_mul_measure`,
  `MeasureTheory.HasWeightedSobolevInequality.mono_weight`.
- `MeasureTheory.isSOB_complex_volume`, `MeasureTheory.not_isSOB_complex_volume_of_ne_two`,
  `MeasureTheory.not_isSOB_real`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology unitInterval

/-! ### Metric Annuli and Relative Connected Annuli -/

namespace Metric

section Annulus

variable {X : Type*} [MetricSpace X]

/-- The open metric annulus $\{x \in X \mid r_1 < d(x, p) < r_2\}$ centered at `p`. -/
def metricAnnulus (p : X) (r₁ r₂ : ℝ) : Set X :=
  {x | r₁ < dist x p ∧ dist x p < r₂}

/-- The closed metric annulus $\{x \in X \mid r_1 \le d(x, p) \le r_2\}$ centered at `p`. -/
def closedMetricAnnulus (p : X) (r₁ r₂ : ℝ) : Set X :=
  {x | r₁ ≤ dist x p ∧ dist x p ≤ r₂}

/-- Definitional expansion of `Metric.metricAnnulus`. -/
theorem metricAnnulus_def (p : X) (r₁ r₂ : ℝ) :
    metricAnnulus p r₁ r₂ = {x | r₁ < dist x p ∧ dist x p < r₂} := rfl

/-- Definitional expansion of `Metric.closedMetricAnnulus`. -/
theorem closedMetricAnnulus_def (p : X) (r₁ r₂ : ℝ) :
    closedMetricAnnulus p r₁ r₂ = {x | r₁ ≤ dist x p ∧ dist x p ≤ r₂} := rfl

/-- Membership in `Metric.metricAnnulus p r₁ r₂` means `r₁ < dist x p ∧ dist x p < r₂`. -/
@[simp, grind =]
theorem mem_metricAnnulus {p x : X} {r₁ r₂ : ℝ} :
    x ∈ metricAnnulus p r₁ r₂ ↔ r₁ < dist x p ∧ dist x p < r₂ := Iff.rfl

/-- Membership in `Metric.closedMetricAnnulus` means `r₁ ≤ dist x p ∧ dist x p ≤ r₂`. -/
@[simp, grind =]
theorem mem_closedMetricAnnulus {p x : X} {r₁ r₂ : ℝ} :
    x ∈ closedMetricAnnulus p r₁ r₂ ↔ r₁ ≤ dist x p ∧ dist x p ≤ r₂ := Iff.rfl

/-- Every open metric annulus is open in `X`. -/
theorem isOpen_metricAnnulus (p : X) (r₁ r₂ : ℝ) : IsOpen (metricAnnulus p r₁ r₂) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

/-- Every closed metric annulus is closed in `X`. -/
theorem isClosed_closedMetricAnnulus (p : X) (r₁ r₂ : ℝ) :
    IsClosed (closedMetricAnnulus p r₁ r₂) :=
  (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)

/-- The open metric annulus is contained in the closed metric annulus with the same radii. -/
theorem metricAnnulus_subset_closedMetricAnnulus (p : X) (r₁ r₂ : ℝ) :
    metricAnnulus p r₁ r₂ ⊆ closedMetricAnnulus p r₁ r₂ :=
  fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩

/-- The open metric annulus is contained in the outer open ball `Metric.ball p r₂`. -/
theorem metricAnnulus_subset_ball (p : X) (r₁ r₂ : ℝ) :
    metricAnnulus p r₁ r₂ ⊆ ball p r₂ := fun _ hx ↦ hx.2

/-- The closed metric annulus is contained in the outer closed ball `Metric.closedBall p r₂`. -/
theorem closedMetricAnnulus_subset_closedBall (p : X) (r₁ r₂ : ℝ) :
    closedMetricAnnulus p r₁ r₂ ⊆ closedBall p r₂ := fun _ hx ↦ hx.2

/-- Decreasing the inner radius and increasing the outer radius enlarges
`Metric.metricAnnulus`. -/
theorem metricAnnulus_mono {p : X} {r₁ r₁' r₂ r₂' : ℝ}
    (h₁ : r₁' ≤ r₁) (h₂ : r₂ ≤ r₂') :
    metricAnnulus p r₁ r₂ ⊆ metricAnnulus p r₁' r₂' :=
  fun _ hx ↦ ⟨h₁.trans_lt hx.1, hx.2.trans_le h₂⟩

/-- Decreasing the inner radius and increasing the outer radius enlarges
`Metric.closedMetricAnnulus`. -/
theorem closedMetricAnnulus_mono {p : X} {r₁ r₁' r₂ r₂' : ℝ}
    (h₁ : r₁' ≤ r₁) (h₂ : r₂ ≤ r₂') :
    closedMetricAnnulus p r₁ r₂ ⊆ closedMetricAnnulus p r₁' r₂' :=
  fun _ hx ↦ ⟨h₁.trans hx.1, hx.2.trans h₂⟩

/-- An open metric annulus with `r₂ ≤ r₁` is empty. -/
theorem metricAnnulus_eq_empty_of_le {p : X} {r₁ r₂ : ℝ} (h : r₂ ≤ r₁) :
    metricAnnulus p r₁ r₂ = ∅ := by
  ext x; simp only [mem_metricAnnulus, mem_empty_iff_false, iff_false, not_and]
  exact fun hx₁ hx₂ ↦ (hx₁.trans hx₂).not_ge h

/-- A closed metric annulus with `r₂ < r₁` is empty. -/
theorem closedMetricAnnulus_eq_empty_of_lt {p : X} {r₁ r₂ : ℝ} (h : r₂ < r₁) :
    closedMetricAnnulus p r₁ r₂ = ∅ := by
  ext x; simp only [mem_closedMetricAnnulus, mem_empty_iff_false, iff_false, not_and]
  exact fun hx₁ hx₂ ↦ (hx₁.trans hx₂).not_gt h

/-- The open metric annulus equals `Metric.ball p r₂ \ Metric.closedBall p r₁`. -/
theorem metricAnnulus_eq_diff_closedBall (p : X) (r₁ r₂ : ℝ) :
    metricAnnulus p r₁ r₂ = ball p r₂ \ closedBall p r₁ := by
  ext x; simp only [mem_metricAnnulus, Set.mem_sdiff, mem_ball, mem_closedBall, not_le, and_comm]

end Annulus

section RCA

/-- **Relative connected annuli (RCA)** centered at `p : X`: there exists `C > 1` such that for
every scale `D > C`, any two points at distance `D` from `p` can be joined by a continuous path
`γ : [0, 1] → X` lying in `Metric.metricAnnulus p (D / C) (C * D)` of total variation at most
`C * D`. -/
def HasRelativeConnectedAnnuli {X : Type*} [MetricSpace X] (p : X) : Prop :=
  ∃ C : ℝ, 1 < C ∧
    ∀ D : ℝ, C < D → ∀ x y : X, dist x p = D → dist y p = D →
      ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ metricAnnulus p (D / C) (C * D)) ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * D)

/-- Definitional characterization of `Metric.HasRelativeConnectedAnnuli`. -/
theorem hasRelativeConnectedAnnuli_def {X : Type*} [MetricSpace X] (p : X) :
    HasRelativeConnectedAnnuli p ↔
      ∃ C : ℝ, 1 < C ∧
        ∀ D : ℝ, C < D → ∀ x y : X, dist x p = D → dist y p = D →
          ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
            (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ metricAnnulus p (D / C) (C * D)) ∧
            eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * D) := Iff.rfl

/-- Logical equivalence unfolding `Metric.HasRelativeConnectedAnnuli`. -/
@[simp, grind =]
theorem hasRelativeConnectedAnnuli_iff {X : Type*} [MetricSpace X] {p : X} :
    HasRelativeConnectedAnnuli p ↔
      ∃ C : ℝ, 1 < C ∧
        ∀ D : ℝ, C < D → ∀ x y : X, dist x p = D → dist y p = D →
          ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
            (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ metricAnnulus p (D / C) (C * D)) ∧
            eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * D) := Iff.rfl

/-- Convert a joining curve `γ : ℝ → X` on `[0, 1]` to a bundled `Path x y`. -/
private def curveToPath {X : Type*} [TopologicalSpace X] {x y : X} {γ : ℝ → X}
    (hcont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = x) (h1 : γ 1 = y) : Path x y where
  toFun := (Icc (0 : ℝ) 1).domRestrict γ
  continuous_toFun := hcont.domRestrict
  source' := h0
  target' := h1

private lemma curveToPath_eVariationOn {X : Type*} [PseudoMetricSpace X] {x y : X} {γ : ℝ → X}
    (hcont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = x) (h1 : γ 1 = y) :
    eVariationOn (curveToPath hcont h0 h1) univ = eVariationOn γ (Icc 0 1) := by
  have heq : (curveToPath hcont h0 h1 : I → X) = γ ∘ Subtype.val := rfl
  rw [heq, eVariationOn.comp_eq_of_monotoneOn γ Subtype.val (fun _ _ _ _ h ↦ h)]
  congr 1; ext t; simp [unitInterval]

private lemma curveToPath_range {X : Type*} [TopologicalSpace X] {x y : X} {γ : ℝ → X}
    (hcont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = x) (h1 : γ 1 = y) :
    range (curveToPath hcont h0 h1) = γ '' Icc 0 1 := by
  ext z; simp only [mem_range, Subtype.exists, unitInterval, mem_Icc, mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- **Bi-Lipschitz invariance of `Metric.HasRelativeConnectedAnnuli`** on geodesic metric spaces:
if `X` is a geodesic space satisfying `HasRelativeConnectedAnnuli p` and `e : X ≃ Y` is an
`L`-bi-Lipschitz equivalence sending `p` to `q` (`1 ≤ L`), then `Y` satisfies
`HasRelativeConnectedAnnuli q`. -/
theorem HasRelativeConnectedAnnuli.of_biLipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [TauCeti.IsGeodesicSpace X] {p : X} {q : Y}
    (e : X ≃ Y) (hpq : e p = q) {L : ℝ} (hL : 1 ≤ L)
    (hdist_low : ∀ x y : X, L⁻¹ * dist x y ≤ dist (e x) (e y))
    (hdist_upp : ∀ x y : X, dist (e x) (e y) ≤ L * dist x y)
    (h : HasRelativeConnectedAnnuli p) :
    HasRelativeConnectedAnnuli q := by
  obtain ⟨C, hC, hRCA⟩ := h
  have hL_pos : 0 < L := by linarith
  have hC_pos : 0 < C := by linarith
  have hLip : LipschitzWith L.toNNReal e :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.coe_toNNReal L hL_pos.le]; exact hdist_upp a b
  let C' : ℝ := max (2 * L ^ 2 * C) (L ^ 2 * (C + 2))
  have hC'_ge1 : 2 * L ^ 2 * C ≤ C' := le_max_left _ _
  have hC'_ge2 : L ^ 2 * (C + 2) ≤ C' := le_max_right _ _
  have hC'_gt : 1 < C' := by
    have : 1 ≤ L ^ 2 := by nlinarith
    have : 2 < 2 * L ^ 2 * C := by nlinarith
    linarith
  refine ⟨C', hC'_gt, fun D hD y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  have hD_pos : 0 < D := by linarith
  let x₁ : X := e.symm y₁; let x₂ : X := e.symm y₂
  have hex₁ : e x₁ = y₁ := e.apply_symm_apply y₁
  have hex₂ : e x₂ = y₂ := e.apply_symm_apply y₂
  have hx_bounds : ∀ z : X, dist (e z) q = D → D / L ≤ dist z p ∧ dist z p ≤ L * D :=
    fun z hz ↦ by
      have hupp : D ≤ L * dist z p := by simpa [hpq, hz] using hdist_upp z p
      have hlow : L⁻¹ * dist z p ≤ D := by simpa [hpq, hz] using hdist_low z p
      refine ⟨(div_le_iff₀ hL_pos).mpr (by linarith), ?_⟩
      have := mul_le_mul_of_nonneg_left hlow hL_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at this
  obtain ⟨hx₁_low, hx₁_upp⟩ := hx_bounds x₁ (by rw [hex₁, hy₁])
  obtain ⟨hx₂_low, hx₂_upp⟩ := hx_bounds x₂ (by rw [hex₂, hy₂])
  let D₀ : ℝ := D / L
  have hD₀_gt_C : C < D₀ := by
    have : 2 * L ^ 2 * C < D := hC'_ge1.trans_lt hD
    have : L ≤ 2 * L ^ 2 := by nlinarith
    have hLC : L * C < D := by nlinarith
    rwa [lt_div_iff₀ hL_pos, mul_comm]
  have hD₀_pos : 0 < D₀ := hC_pos.trans hD₀_gt_C
  obtain ⟨σ₁, hσ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p x₁
  obtain ⟨σ₂, hσ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p x₂
  have hx₁_pos : 0 < dist p x₁ := by rw [dist_comm]; exact hD₀_pos.trans_le hx₁_low
  have hx₂_pos : 0 < dist p x₂ := by rw [dist_comm]; exact hD₀_pos.trans_le hx₂_low
  let s₁ : ℝ := D₀ / dist p x₁; let s₂ : ℝ := D₀ / dist p x₂
  have hs₁_mem : s₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hD₀_pos.le hx₁_pos.le, (div_le_one hx₁_pos).mpr (by rwa [dist_comm])⟩
  have hs₂_mem : s₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hD₀_pos.le hx₂_pos.le, (div_le_one hx₂_pos).mpr (by rwa [dist_comm])⟩
  let x₁' : X := σ₁ s₁; let x₂' : X := σ₂ s₂
  have hx₁'_dist : dist x₁' p = D₀ := by
    rw [dist_comm, hσ₁.dist_source_apply hs₁_mem, div_mul_cancel₀ _ hx₁_pos.ne']
  have hx₂'_dist : dist x₂' p = D₀ := by
    rw [dist_comm, hσ₂.dist_source_apply hs₂_mem, div_mul_cancel₀ _ hx₂_pos.ne']
  let η₁ : ℝ → X := fun t ↦ σ₁ (AffineMap.lineMap (1 : ℝ) s₁ t)
  let η₃ : ℝ → X := fun t ↦ σ₂ (AffineMap.lineMap s₂ (1 : ℝ) t)
  have hη₁_geod : TauCeti.IsGeodesicSegment η₁ x₁ x₁' := by
    simpa [η₁, x₁', hσ₁.target] using
      hσ₁.comp_lineMap (right_mem_Icc.2 zero_le_one) hs₁_mem
  have hη₃_geod : TauCeti.IsGeodesicSegment η₃ x₂' x₂ := by
    simpa [η₃, x₂', hσ₂.target] using
      hσ₂.comp_lineMap hs₂_mem (right_mem_Icc.2 zero_le_one)
  obtain ⟨η₂, hη₂_cont, hη₂0, hη₂1, hη₂_ann, hη₂_var⟩ :=
    hRCA D₀ hD₀_gt_C x₁' x₂' hx₁'_dist hx₂'_dist
  let P₁ : Path x₁ x₁' :=
    curveToPath hη₁_geod.continuousOn hη₁_geod.source hη₁_geod.target
  let P₂ : Path x₁' x₂' := curveToPath hη₂_cont hη₂0 hη₂1
  let P₃ : Path x₂' x₂ :=
    curveToPath hη₃_geod.continuousOn hη₃_geod.source hη₃_geod.target
  let PX : Path x₁ x₂ := (P₁.trans P₂).trans P₃
  let γX : ℝ → X := PX.extend
  let γY : ℝ → Y := e ∘ γX
  refine ⟨γY, (hLip.continuous.comp PX.continuous_extend).continuousOn,
    by simp [γY, γX, hex₁], by simp [γY, γX, hex₂], fun t ht ↦ ?_, ?_⟩
  · have hmem_range : γX t ∈ η₁ '' Icc 0 1 ∪ η₂ '' Icc 0 1 ∪ η₃ '' Icc 0 1 := by
      have h1 : γX t ∈ range PX := by
        let tI : I := ⟨t, ht⟩; change PX.extend tI.val ∈ range PX
        rw [PX.extend_extends']; exact mem_range_self tI
      simpa [PX, P₁, P₂, P₃, Path.trans_range, curveToPath_range] using h1
    have hrad (x : X) (seg : ℝ → X) (u : ℝ)
        (hσ : TauCeti.IsGeodesicSegment seg p x) (hx_pos : 0 < dist p x)
        (hx_upp : dist x p ≤ L * D) (hu_low : D₀ / dist p x ≤ u) (hu_upp : u ≤ 1) :
        D₀ / C < dist (seg u) p ∧ dist (seg u) p ≤ max (C * D₀) (L * D) := by
      have hu_mem : u ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_nonneg hD₀_pos.le hx_pos.le).trans hu_low, hu_upp⟩
      have hdist_u : dist (seg u) p = u * dist p x := by
        rw [dist_comm, hσ.dist_source_apply hu_mem]
      have hge : D₀ ≤ dist (seg u) p := by
        rw [hdist_u]
        exact (div_mul_cancel₀ D₀ hx_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right hu_low hx_pos.le)
      have hle : dist (seg u) p ≤ L * D := by
        rw [hdist_u]
        calc u * dist p x ≤ 1 * dist p x := mul_le_mul_of_nonneg_right hu_upp hx_pos.le
          _ = dist x p := by rw [one_mul, dist_comm]
          _ ≤ L * D := hx_upp
      exact ⟨(div_lt_self hD₀_pos hC).trans_le hge, hle.trans (le_max_right _ _)⟩
    have hγXt_bounds :
        D₀ / C < dist (γX t) p ∧ dist (γX t) p ≤ max (C * D₀) (L * D) := by
      rcases hmem_range with (⟨r, hr, hηr⟩ | ⟨r, hr, hηr⟩) | ⟨r, hr, hηr⟩
      · rw [← hηr]; dsimp only [η₁]
        have hu : AffineMap.lineMap (1 : ℝ) s₁ r = (1 - r) * 1 + r * s₁ := by
          simp [AffineMap.lineMap_apply_ring']; ring
        exact hrad x₁ σ₁ (AffineMap.lineMap (1 : ℝ) s₁ r) hσ₁ hx₁_pos hx₁_upp
          (by change s₁ ≤ _; rw [hu]; nlinarith [hr.1, hr.2, hs₁_mem.2])
          (by rw [hu]; nlinarith [hr.1, hr.2, hs₁_mem.2])
      · rw [← hηr]
        exact ⟨(hη₂_ann r hr).1, (hη₂_ann r hr).2.le.trans (le_max_left _ _)⟩
      · rw [← hηr]; dsimp only [η₃]
        have hu : AffineMap.lineMap s₂ (1 : ℝ) r = (1 - r) * s₂ + r * 1 := by
          simp [AffineMap.lineMap_apply_ring']; ring
        exact hrad x₂ σ₂ (AffineMap.lineMap s₂ (1 : ℝ) r) hσ₂ hx₂_pos hx₂_upp
          (by change s₂ ≤ _; rw [hu]; nlinarith [hr.1, hr.2, hs₂_mem.2])
          (by rw [hu]; nlinarith [hr.1, hr.2, hs₂_mem.2])
    rw [mem_metricAnnulus]; dsimp [γY]; rw [← hpq]
    refine ⟨?_, ?_⟩
    · have hL2C_le : L ^ 2 * C ≤ C' :=
        (by have : 0 < L ^ 2 * C := by positivity
            linarith : L ^ 2 * C ≤ 2 * L ^ 2 * C).trans hC'_ge1
      have hinner : D / C' ≤ L⁻¹ * (D₀ / C) :=
        (div_le_div_of_nonneg_left hD_pos.le (by positivity) hL2C_le).trans_eq
          (by dsimp [D₀]; field_simp)
      exact (hinner.trans_lt (mul_lt_mul_of_pos_left hγXt_bounds.1 (inv_pos.mpr hL_pos))).trans_le
        (hdist_low (γX t) p)
    · have hmax_lt : L * max (C * D₀) (L * D) < C' * D := by
        have h1 : L * (C * D₀) < C' * D := by
          have h_eq : L * (C * D₀) = C * D := by dsimp [D₀]; field_simp
          have hC_lt_C' : C < C' :=
            (by have : 1 ≤ L ^ 2 := by nlinarith
                nlinarith : C < 2 * L ^ 2 * C).trans_le hC'_ge1
          rw [h_eq]; exact mul_lt_mul_of_pos_right hC_lt_C' hD_pos
        have h2 : L * (L * D) < C' * D := by
          have hL2_lt : L ^ 2 < C' :=
            (by have : 0 < L ^ 2 := by positivity
                nlinarith : L ^ 2 < L ^ 2 * (C + 2)).trans_le hC'_ge2
          calc L * (L * D) = L ^ 2 * D := by ring
            _ < C' * D := mul_lt_mul_of_pos_right hL2_lt hD_pos
        rcases max_choice (C * D₀) (L * D) with hmax | hmax <;> rwa [hmax]
      exact ((hdist_upp (γX t) p).trans
        (mul_le_mul_of_nonneg_left hγXt_bounds.2 hL_pos.le)).trans_lt hmax_lt
  · have hvar_γX : eVariationOn γX (Icc 0 1) ≤ ENNReal.ofReal (L * D + C * D₀ + L * D) := by
      have htri : eVariationOn γX (Icc 0 1) =
          eVariationOn η₁ (Icc 0 1) + eVariationOn η₂ (Icc 0 1) +
            eVariationOn η₃ (Icc 0 1) := by
        simp [γX, PX, P₁, P₂, P₃, Path.eVariationOn_extend, Path.eVariationOn_trans,
          curveToPath_eVariationOn]
      have hvar1 : eVariationOn η₁ (Icc 0 1) ≤ ENNReal.ofReal (L * D) := by
        rw [hη₁_geod.eVariationOn_eq, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
        have hd1 : dist x₁ x₁' = (1 - s₁) * dist p x₁ := by
          have := hσ₁.dist_apply_target hs₁_mem; rwa [dist_comm] at this
        exact (hd1 ▸ mul_le_of_le_one_left hx₁_pos.le (by linarith [hs₁_mem.1])).trans
          (by rwa [dist_comm])
      have hvar3 : eVariationOn η₃ (Icc 0 1) ≤ ENNReal.ofReal (L * D) := by
        rw [hη₃_geod.eVariationOn_eq, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
        have hd3 : dist x₂' x₂ = (1 - s₂) * dist p x₂ := hσ₂.dist_apply_target hs₂_mem
        exact (hd3 ▸ mul_le_of_le_one_left hx₂_pos.le (by linarith [hs₂_mem.1])).trans
          (by rwa [dist_comm])
      rw [htri]
      exact (add_le_add (add_le_add hvar1 hη₂_var) hvar3).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)])
    have hcomp := hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ γX (Icc 0 1))
    calc eVariationOn γY (Icc 0 1)
        ≤ (L.toNNReal : ℝ≥0∞) * eVariationOn γX (Icc 0 1) := hcomp
      _ = ENNReal.ofReal L * eVariationOn γX (Icc 0 1) := by rw [ENNReal.ofNNReal_toNNReal]
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal (L * D + C * D₀ + L * D) :=
          mul_le_mul_right hvar_γX _
      _ = ENNReal.ofReal (L * (L * D + C * D₀ + L * D)) := (ENNReal.ofReal_mul hL_pos.le).symm
      _ ≤ ENNReal.ofReal (C' * D) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hLD_ge : C * D₀ ≤ L * C * D :=
            (mul_le_mul_of_nonneg_left (div_le_self hD_pos.le hL) hC_pos.le).trans
              (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC_pos.le hL) hD_pos.le)
          calc L * (L * D + C * D₀ + L * D)
              ≤ L * (L * D + L * C * D + L * D) :=
                mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
            _ = (L ^ 2 * (C + 2)) * D := by ring
            _ ≤ C' * D := mul_le_mul_of_nonneg_right hC'_ge2 hD_pos.le

/-- The Euclidean real line `ℝ` fails `Metric.HasRelativeConnectedAnnuli` at `0`, because any
continuous path joining `-D` to `D` must cross `0` by the intermediate value theorem. -/
theorem not_hasRelativeConnectedAnnuli_real : ¬ HasRelativeConnectedAnnuli (0 : ℝ) := by
  rintro ⟨C, hC, hRCA⟩
  have hD : C < C + 1 := lt_add_one C
  have hD_pos : 0 < C + 1 := by linarith
  have hx : dist (-(C + 1)) (0 : ℝ) = C + 1 := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hD_pos]
  have hy : dist (C + 1) (0 : ℝ) = C + 1 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hD_pos]
  obtain ⟨γ, hcont, hγ0, hγ1, hann, -⟩ := hRCA (C + 1) hD (-(C + 1)) (C + 1) hx hy
  have h0_mem : (0 : ℝ) ∈ Icc (γ 0) (γ 1) := by
    rw [hγ0, hγ1]; exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hγt⟩ := intermediate_value_Icc zero_le_one hcont h0_mem
  have ht_ann := hann t ht
  rw [mem_metricAnnulus, hγt, dist_self] at ht_ann
  linarith [ht_ann.1, div_pos hD_pos (by linarith : 0 < C)]

end RCA

end Metric

/-! ### Hein's $\mathrm{SOB}(\nu)$ Condition and Stability Properties -/

namespace MeasureTheory

/-- **Hein's $\mathrm{SOB}(\nu)$ condition** at basepoint `p` with exponent `ν > 0`, measure `μ`,
and pointwise Ricci curvature lower bound function `ricciLower : X → ℝ`: there exists `C > 1`
giving large-scale polynomial volume upper growth `μ(B(p, R)) ≤ C R^ν`, quadratic Ricci lower
decay `ricciLower(x) ≥ -C d(x, p)^{-2}`, non-collapsing remote balls, and relative connected
annuli of factor `C`. -/
def IsSOB {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (ricciLower : X → ℝ) (ν : ℝ) : Prop :=
  0 < ν ∧ ∃ C : ℝ, 1 < C ∧
    (∀ R : ℝ, C < R → μ (ball p R) ≤ ENNReal.ofReal (C * R ^ ν)) ∧
    (∀ x : X, x ≠ p → C ≤ dist x p → -(C * (dist x p) ^ (-2 : ℝ)) ≤ ricciLower x) ∧
    (∀ x : X, C < dist x p →
      ENNReal.ofReal (C⁻¹ * (dist x p) ^ ν) ≤ μ (ball x ((1 - 1 / C) * dist x p))) ∧
    (∀ D : ℝ, C < D → ∀ x y : X, dist x p = D → dist y p = D →
      ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ metricAnnulus p (D / C) (C * D)) ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * D))

/-- Definitional characterization of `MeasureTheory.IsSOB`. -/
theorem isSOB_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (ricciLower : X → ℝ) (ν : ℝ) :
    IsSOB μ p ricciLower ν ↔
      0 < ν ∧ ∃ C : ℝ, 1 < C ∧
        (∀ R : ℝ, C < R → μ (ball p R) ≤ ENNReal.ofReal (C * R ^ ν)) ∧
        (∀ x : X, x ≠ p → C ≤ dist x p →
          -(C * (dist x p) ^ (-2 : ℝ)) ≤ ricciLower x) ∧
        (∀ x : X, C < dist x p →
          ENNReal.ofReal (C⁻¹ * (dist x p) ^ ν) ≤ μ (ball x ((1 - 1 / C) * dist x p))) ∧
        (∀ D : ℝ, C < D → ∀ x y : X, dist x p = D → dist y p = D →
          ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
            (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ metricAnnulus p (D / C) (C * D)) ∧
            eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * D)) := Iff.rfl

/-- Logical equivalence unfolding `MeasureTheory.IsSOB`. -/
@[simp, grind =]
theorem isSOB_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {p : X} {ricciLower : X → ℝ} {ν : ℝ} :
    IsSOB μ p ricciLower ν ↔
      0 < ν ∧ ∃ C : ℝ, 1 < C ∧
        (∀ R : ℝ, C < R → μ (ball p R) ≤ ENNReal.ofReal (C * R ^ ν)) ∧
        (∀ x : X, x ≠ p → C ≤ dist x p →
          -(C * (dist x p) ^ (-2 : ℝ)) ≤ ricciLower x) ∧
        (∀ x : X, C < dist x p →
          ENNReal.ofReal (C⁻¹ * (dist x p) ^ ν) ≤ μ (ball x ((1 - 1 / C) * dist x p))) ∧
        (∀ D : ℝ, C < D → ∀ x y : X, dist x p = D → dist y p = D →
          ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
            (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ metricAnnulus p (D / C) (C * D)) ∧
            eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * D)) := Iff.rfl

section SOBAPI

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {p : X} {ricciLower ricciLower' : X → ℝ} {ν : ℝ}

/-- The volume growth exponent `ν` in `MeasureTheory.IsSOB` is strictly positive. -/
theorem IsSOB.exponent_pos (h : IsSOB μ p ricciLower ν) : 0 < ν := h.1

/-- Large-scale polynomial ball volume upper bound extracted from `MeasureTheory.IsSOB`. -/
theorem IsSOB.volume_upper (h : IsSOB μ p ricciLower ν) :
    ∃ C : ℝ, 1 < C ∧ ∀ R : ℝ, C < R → μ (ball p R) ≤ ENNReal.ofReal (C * R ^ ν) :=
  let ⟨C, hC, hvol, _, _, _⟩ := h.2; ⟨C, hC, hvol⟩

/-- Large-scale quadratic Ricci lower bound extracted from `MeasureTheory.IsSOB`. -/
theorem IsSOB.ricci_lower (h : IsSOB μ p ricciLower ν) :
    ∃ C : ℝ, 1 < C ∧ ∀ x : X, x ≠ p → C ≤ dist x p →
      -(C * (dist x p) ^ (-2 : ℝ)) ≤ ricciLower x :=
  let ⟨C, hC, _, hric, _, _⟩ := h.2; ⟨C, hC, hric⟩

/-- Non-collapsing volume lower bound on remote balls extracted from `MeasureTheory.IsSOB`. -/
theorem IsSOB.local_volume_lower (h : IsSOB μ p ricciLower ν) :
    ∃ C : ℝ, 1 < C ∧ ∀ x : X, C < dist x p →
      ENNReal.ofReal (C⁻¹ * (dist x p) ^ ν) ≤ μ (ball x ((1 - 1 / C) * dist x p)) :=
  let ⟨C, hC, _, _, hloc, _⟩ := h.2; ⟨C, hC, hloc⟩

/-- Every `MeasureTheory.IsSOB` space has relative connected annuli (`HasRelativeConnectedAnnuli`)
at its basepoint. -/
theorem IsSOB.hasRelativeConnectedAnnuli (h : IsSOB μ p ricciLower ν) :
    HasRelativeConnectedAnnuli p :=
  let ⟨C, hC, _, _, _, hrca⟩ := h.2; ⟨C, hC, hrca⟩

/-- Raise the uniform threshold `C > 1` in `MeasureTheory.IsSOB` to any `C' ≥ C`. -/
private lemma IsSOB.raise_const {C C' : ℝ} (hC : 1 < C) (hCC' : C ≤ C')
    (hvol : ∀ R : ℝ, C < R → μ (ball p R) ≤ ENNReal.ofReal (C * R ^ ν))
    (hric : ∀ x : X, x ≠ p → C ≤ dist x p →
      -(C * (dist x p) ^ (-2 : ℝ)) ≤ ricciLower x)
    (hloc : ∀ x : X, C < dist x p →
      ENNReal.ofReal (C⁻¹ * (dist x p) ^ ν) ≤ μ (ball x ((1 - 1 / C) * dist x p)))
    (hrca : ∀ D : ℝ, C < D → ∀ x y : X, dist x p = D → dist y p = D →
      ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ metricAnnulus p (D / C) (C * D)) ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * D)) :
    (∀ R : ℝ, C' < R → μ (ball p R) ≤ ENNReal.ofReal (C' * R ^ ν)) ∧
    (∀ x : X, x ≠ p → C' ≤ dist x p →
      -(C' * (dist x p) ^ (-2 : ℝ)) ≤ ricciLower x) ∧
    (∀ x : X, C' < dist x p →
      ENNReal.ofReal (C'⁻¹ * (dist x p) ^ ν) ≤ μ (ball x ((1 - 1 / C') * dist x p))) ∧
    (∀ D : ℝ, C' < D → ∀ x y : X, dist x p = D → dist y p = D →
      ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ metricAnnulus p (D / C') (C' * D)) ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C' * D)) := by
  have hC_pos : 0 < C := by linarith
  refine ⟨fun R hR ↦ ?_, fun x hxp hx ↦ ?_, fun x hx ↦ ?_, fun D hD x y hx hy ↦ ?_⟩
  · have hRC : C < R := hCC'.trans_lt hR
    exact (hvol R hRC).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCC' (Real.rpow_pos_of_pos (hC_pos.trans hRC) ν).le))
  · have hxC : C ≤ dist x p := hCC'.trans hx
    exact (neg_le_neg (mul_le_mul_of_nonneg_right hCC'
      (Real.rpow_pos_of_pos (hC_pos.trans_le hxC) (-2)).le)).trans (hric x hxp hxC)
  · have hxC : C < dist x p := hCC'.trans_lt hx
    have hdist_pos : 0 < dist x p := hC_pos.trans hxC
    have hrad_le : (1 - 1 / C) * dist x p ≤ (1 - 1 / C') * dist x p :=
      mul_le_mul_of_nonneg_right (by linarith [one_div_le_one_div_of_le hC_pos hCC']) hdist_pos.le
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (inv_anti₀ hC_pos hCC')
        (Real.rpow_pos_of_pos hdist_pos ν).le)).trans
      ((hloc x hxC).trans (measure_mono (ball_subset_ball hrad_le)))
  · have hDC : C < D := hCC'.trans_lt hD
    have hD_pos : 0 < D := hC_pos.trans hDC
    obtain ⟨γ, hcont, hγ0, hγ1, hann, hvar⟩ := hrca D hDC x y hx hy
    exact ⟨γ, hcont, hγ0, hγ1, fun t ht ↦ metricAnnulus_mono
      (div_le_div_of_nonneg_left hD_pos.le hC_pos hCC')
      (mul_le_mul_of_nonneg_right hCC' hD_pos.le) (hann t ht),
      hvar.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC' hD_pos.le))⟩

/-- Monotonicity of `MeasureTheory.IsSOB` under large-scale domination of the Ricci lower bound. -/
theorem IsSOB.mono_ricci
    (hdom : ∃ R₀ : ℝ, ∀ x : X, R₀ ≤ dist x p → ricciLower x ≤ ricciLower' x)
    (h : IsSOB μ p ricciLower ν) :
    IsSOB μ p ricciLower' ν := by
  obtain ⟨R₀, hR₀⟩ := hdom
  obtain ⟨hν, C, hC, hvol, hric, hloc, hrca⟩ := h
  have hraised := IsSOB.raise_const (μ := μ) (p := p) (ricciLower := ricciLower) (ν := ν)
    hC (le_max_left C R₀) hvol hric hloc hrca
  exact ⟨hν, max C R₀, hC.trans_le (le_max_left C R₀), hraised.1,
    fun x hxp hx ↦ (hraised.2.1 x hxp hx).trans (hR₀ x ((le_max_right C R₀).trans hx)),
    hraised.2.2.1, hraised.2.2.2⟩

/-- Global large-scale volume lower bound for `MeasureTheory.IsSOB`: whenever a point exists at
distance `R > C` from `p`, `Metric.ball p (2 * R)` has volume at least `C⁻¹ * R ^ ν`. -/
theorem IsSOB.volume_lower (h : IsSOB μ p ricciLower ν) :
    ∃ C : ℝ, 1 < C ∧ ∀ R : ℝ, C < R → (∃ x : X, dist x p = R) →
      ENNReal.ofReal (C⁻¹ * R ^ ν) ≤ μ (ball p (2 * R)) := by
  obtain ⟨-, C, hC, -, -, hloc, -⟩ := h
  refine ⟨C, hC, fun R hR ⟨x, hx⟩ ↦ ?_⟩
  have hC_pos : 0 < C := by linarith
  have hR_pos : 0 < R := hC_pos.trans hR
  have hsub : ball x ((1 - 1 / C) * dist x p) ⊆ ball p (2 * R) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    have h1C_pos : 0 < 1 / C := one_div_pos.mpr hC_pos
    calc dist z p ≤ dist z x + dist x p := dist_triangle z x p
      _ < (1 - 1 / C) * dist x p + dist x p := by linarith
      _ = (2 - 1 / C) * R := by rw [hx]; ring
      _ < 2 * R := mul_lt_mul_of_pos_right (by linarith) hR_pos
  calc ENNReal.ofReal (C⁻¹ * R ^ ν) = ENNReal.ofReal (C⁻¹ * (dist x p) ^ ν) := by rw [hx]
    _ ≤ μ (ball x ((1 - 1 / C) * dist x p)) := hloc x (hx ▸ hR)
    _ ≤ μ (ball p (2 * R)) := measure_mono hsub

/-- **Uniqueness of the SOB volume growth exponent**: on any metric measure space with arbitrarily
large metric spheres centered at `p`, the exponent `ν` in `MeasureTheory.IsSOB` is uniquely
determined. -/
theorem IsSOB.exponent_unique {r₁ r₂ : X → ℝ} {ν₁ ν₂ : ℝ}
    (hsphere : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R → ∃ x : X, dist x p = R)
    (h₁ : IsSOB μ p r₁ ν₁) (h₂ : IsSOB μ p r₂ ν₂) :
    ν₁ = ν₂ := by
  suffices hle : ∀ {a b : ℝ} {ra rb : X → ℝ},
      IsSOB μ p ra a → IsSOB μ p rb b → a ≤ b by
    exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)
  intro a b ra rb ha hb; by_contra! hlt
  obtain ⟨R₀, hR₀⟩ := hsphere
  obtain ⟨C₁, hC₁, hlow⟩ := ha.volume_lower
  obtain ⟨C₂, hC₂, hupp⟩ := hb.volume_upper
  have hC₁_pos : 0 < C₁ := by linarith
  have hC₂_pos : 0 < C₂ := by linarith
  have hdiff_pos : 0 < a - b := sub_pos.mpr hlt
  let K : ℝ := C₁ * C₂ * (2 : ℝ) ^ b
  have hK_pos : 0 < K := by positivity
  let R : ℝ := max (max R₀ (max C₁ C₂)) ((K + 1) ^ (1 / (a - b))) + 1
  have hMR : max (max R₀ (max C₁ C₂)) ((K + 1) ^ (1 / (a - b))) < R := lt_add_one _
  have hR₀_lt : R₀ < R := (le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hMR
  have hC₁_lt : C₁ < R :=
    (le_trans (le_max_left C₁ C₂) (le_trans (le_max_right _ _) (le_max_left _ _))).trans_lt hMR
  have hC₂_lt : C₂ < 2 * R := by
    have := (le_trans (le_max_right C₁ C₂)
      (le_trans (le_max_right _ _) (le_max_left _ _))).trans_lt hMR
    linarith
  have hR_pos : 0 < R := hC₁_pos.trans hC₁_lt
  have hK1_pos : 0 < K + 1 := by linarith
  have hpow_gt : K + 1 < R ^ (a - b) := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hK1_pos _).le
      ((le_max_right _ _).trans_lt hMR) hdiff_pos
    rwa [← Real.rpow_mul hK1_pos.le, one_div_mul_cancel hdiff_pos.ne', Real.rpow_one] at h1
  have hreal : C₁⁻¹ * R ^ a ≤ C₂ * (2 * R) ^ b :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hlow R hC₁_lt (hR₀ R hR₀_lt)).trans (hupp (2 * R) hC₂_lt))
  have hstep : R ^ (a - b) * R ^ b ≤ K * R ^ b := by
    have hmulC : R ^ a ≤ C₁ * (C₂ * (2 * R) ^ b) := by
      have := mul_le_mul_of_nonneg_left hreal hC₁_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC₁_pos.ne', one_mul] at this
    calc R ^ (a - b) * R ^ b = R ^ a := by rw [← Real.rpow_add hR_pos, sub_add_cancel]
      _ ≤ C₁ * (C₂ * ((2 : ℝ) ^ b * R ^ b)) := by
          rwa [Real.mul_rpow zero_le_two hR_pos.le] at hmulC
      _ = K * R ^ b := by dsimp [K]; ring
  linarith [le_of_mul_le_mul_right hstep (Real.rpow_pos_of_pos hR_pos b)]

/-- Stability of `MeasureTheory.IsSOB` under two-sided measure comparability
`c₁ • μ₁ ≤ μ₂` and `μ₂ ≤ c₂ • μ₁` with `0 < c₁` and `c₂ < ⊤`. -/
theorem IsSOB.of_measure_equiv {μ₁ μ₂ : Measure X} {c₁ c₂ : ℝ≥0∞}
    (hc₁_pos : 0 < c₁) (hc₂_top : c₂ < ⊤)
    (h_le₁ : c₁ • μ₁ ≤ μ₂) (h_le₂ : μ₂ ≤ c₂ • μ₁)
    (h : IsSOB μ₁ p ricciLower ν) :
    IsSOB μ₂ p ricciLower ν := by
  obtain ⟨hν, C, hC, hvol, hric, hloc, hrca⟩ := h
  let a₁ : ℝ≥0∞ := min c₁ 1
  have ha₁_top : a₁ < ⊤ := (min_le_right c₁ 1).trans_lt ENNReal.one_lt_top
  have ha₁_real_pos : 0 < a₁.toReal :=
    ENNReal.toReal_pos (lt_min hc₁_pos zero_lt_one).ne' ha₁_top.ne
  let C' : ℝ := max C (max (c₂.toReal * C) (C / a₁.toReal))
  have hCC' : C ≤ C' := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hCa₁_le : C / a₁.toReal ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have hraised := IsSOB.raise_const (μ := μ₁) (p := p) (ricciLower := ricciLower) (ν := ν)
    hC hCC' hvol hric hloc hrca
  refine ⟨hν, C', hC.trans_le hCC', fun R hR ↦ ?_, hraised.2.1,
    fun x hx ↦ ?_, hraised.2.2.2⟩
  · have hRC : C < R := hCC'.trans_lt hR
    calc μ₂ (ball p R) ≤ c₂ * μ₁ (ball p R) := by simpa using h_le₂ (ball p R)
      _ ≤ ENNReal.ofReal c₂.toReal * ENNReal.ofReal (C * R ^ ν) := by
          rw [ENNReal.ofReal_toReal hc₂_top.ne]; exact mul_le_mul_right (hvol R hRC) c₂
      _ = ENNReal.ofReal ((c₂.toReal * C) * R ^ ν) := by
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_assoc]
      _ ≤ ENNReal.ofReal (C' * R ^ ν) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _))
            (Real.rpow_pos_of_pos (hC_pos.trans hRC) ν).le)
  · have hxC : C < dist x p := hCC'.trans_lt hx
    have hdist_pos : 0 < dist x p := hC_pos.trans hxC
    have hC'_inv_le : C'⁻¹ ≤ a₁.toReal * C⁻¹ := by
      have hinv := inv_anti₀ (div_pos hC_pos ha₁_real_pos) hCa₁_le
      rwa [inv_div, div_eq_mul_inv] at hinv
    have hrad_le : (1 - 1 / C) * dist x p ≤ (1 - 1 / C') * dist x p :=
      mul_le_mul_of_nonneg_right (by linarith [one_div_le_one_div_of_le hC_pos hCC']) hdist_pos.le
    calc ENNReal.ofReal (C'⁻¹ * (dist x p) ^ ν)
        ≤ ENNReal.ofReal ((a₁.toReal * C⁻¹) * (dist x p) ^ ν) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hC'_inv_le (Real.rpow_pos_of_pos hdist_pos ν).le)
      _ = a₁ * ENNReal.ofReal (C⁻¹ * (dist x p) ^ ν) := by
          rw [mul_assoc, ENNReal.ofReal_mul ha₁_real_pos.le, ENNReal.ofReal_toReal ha₁_top.ne]
      _ ≤ c₁ * μ₁ (ball x ((1 - 1 / C) * dist x p)) :=
          mul_le_mul (min_le_left c₁ 1) (hloc x hxC) (by positivity) (by positivity)
      _ ≤ μ₂ (ball x ((1 - 1 / C) * dist x p)) := by simpa using h_le₁ _
      _ ≤ μ₂ (ball x ((1 - 1 / C') * dist x p)) := measure_mono (ball_subset_ball hrad_le)

/-- **Bi-Lipschitz invariance of `MeasureTheory.IsSOB`** on geodesic metric spaces: if `X` is a
geodesic space satisfying `IsSOB μ p ricciLower ν` with non-collapsing small remote balls (which
holds automatically under Bishop–Gromov volume comparison on any $\mathrm{SOB}(\nu)$ manifold or
Euclidean space), and `e : X ≃ Y` is a measurable `L`-bi-Lipschitz equivalence sending `p` to `q`
(`1 ≤ L`) with two-sided measure pushforward comparability and quadratic Ricci lower bound
compatibility, then `Y` satisfies `IsSOB μY q ricciLowerY ν`. -/
theorem IsSOB.of_biLipschitz {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [TauCeti.IsGeodesicSpace X] {μY : Measure Y} {q : Y}
    {ricciLowerY : Y → ℝ}
    (e : X ≃ Y) (hpq : e p = q) {L : ℝ} (hL : 1 ≤ L)
    (hdist_low : ∀ x y : X, L⁻¹ * dist x y ≤ dist (e x) (e y))
    (hdist_upp : ∀ x y : X, dist (e x) (e y) ≤ L * dist x y)
    (he_meas : Measurable e)
    {c₁ c₂ : ℝ≥0∞} (hc₁_pos : 0 < c₁) (hc₂_top : c₂ < ⊤)
    (h_le₁ : c₁ • Measure.map e μ ≤ μY) (h_le₂ : μY ≤ c₂ • Measure.map e μ)
    {c_loc : ℝ} (hc_loc_pos : 0 < c_loc)
    (hball_scale : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      ∃ R_θ : ℝ, ∀ x : X, R_θ < dist x p →
        ENNReal.ofReal (c_loc * (θ * dist x p) ^ ν) ≤ μ (ball x (θ * dist x p)))
    {K : ℝ} (hK : 0 ≤ K)
    (hricY : ∀ x : X, x ≠ p → 1 ≤ dist x p →
      K * ricciLower x - K * (dist x p) ^ (-2 : ℝ) ≤ ricciLowerY (e x))
    (h : IsSOB μ p ricciLower ν) :
    IsSOB μY q ricciLowerY ν := by
  refine IsSOB.of_measure_equiv hc₁_pos hc₂_top h_le₁ h_le₂ ?_
  obtain ⟨C_rca, hC_rca_gt, hrca_spec⟩ :=
    h.hasRelativeConnectedAnnuli.of_biLipschitz e hpq hL hdist_low hdist_upp
  obtain ⟨hν, C, hC, hvol, hric, -, -⟩ := h
  have hL_pos : 0 < L := by linarith
  have hC_pos : 0 < C := by linarith
  let θ : ℝ := (2 * L ^ 2)⁻¹
  have hθ_pos : 0 < θ := by positivity
  have hL2_ge : 1 ≤ L ^ 2 := by nlinarith
  obtain ⟨R_θ, hR_θ⟩ := hball_scale θ hθ_pos (inv_le_one_of_one_le₀ (by linarith))
  let C_vol : ℝ := C * L ^ ν; let C_ric : ℝ := (K * C + K) * L ^ (2 : ℝ)
  let C_loc_inv : ℝ := (c_loc * (θ / L) ^ ν)⁻¹; let C_rad : ℝ := max 2 (L * max C R_θ)
  let C₁ : ℝ := max (max (L * C) C_rca) (max (max C_vol C_ric) (max C_loc_inv C_rad))
  have hLC_le : L * C ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hCrca_le : C_rca ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hCvol_le : C_vol ≤ C₁ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCric_le : C_ric ≤ C₁ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCloc_le : C_loc_inv ≤ C₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCrad_le : C_rad ≤ C₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₁_gt : 1 < C₁ := hC_rca_gt.trans_le hCrca_le
  have hC₁_pos : 0 < C₁ := by linarith
  refine ⟨hν, C₁, hC₁_gt, fun R hR ↦ ?_, fun y hyq hy ↦ ?_, fun y hy ↦ ?_,
    fun D hD y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · have hR_pos : 0 < R := hC₁_pos.trans hR
    have hRL : C < L * R :=
      (le_mul_of_one_le_left hC_pos.le hL).trans_lt
        ((hLC_le.trans_lt hR).trans_le (le_mul_of_one_le_left hR_pos.le hL))
    have hpre : e ⁻¹' ball q R ⊆ ball p (L * R) := fun x hx ↦ by
      rw [mem_preimage, mem_ball, ← hpq] at hx; rw [mem_ball]
      have hxp : dist x p ≤ L * dist (e x) (e p) := by
        have := mul_le_mul_of_nonneg_left (hdist_low x p) hL_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at this
      exact hxp.trans_lt (mul_lt_mul_of_pos_left hx hL_pos)
    rw [Measure.map_apply he_meas isOpen_ball.measurableSet]
    calc μ (e ⁻¹' ball q R) ≤ μ (ball p (L * R)) := measure_mono hpre
      _ ≤ ENNReal.ofReal (C * (L * R) ^ ν) := hvol (L * R) hRL
      _ = ENNReal.ofReal (C_vol * R ^ ν) := by
          dsimp [C_vol]; rw [Real.mul_rpow hL_pos.le hR_pos.le, ← mul_assoc]
      _ ≤ ENNReal.ofReal (C₁ * R ^ ν) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hCvol_le (Real.rpow_pos_of_pos hR_pos ν).le)
  · let x : X := e.symm y; have hex : e x = y := e.apply_symm_apply y
    have hxp : x ≠ p := fun h_eq ↦ hyq (by rw [← hex, h_eq, hpq])
    have hupp : dist y q ≤ L * dist x p := by simpa [hex, hpq] using hdist_upp x p
    have hx_dist_ge : C ≤ dist x p :=
      le_of_mul_le_mul_left ((hLC_le.trans hy).trans hupp) hL_pos
    have hx_pos : 0 < dist x p := hC_pos.trans_le hx_dist_ge
    have hy_pos : 0 < dist y q := hC₁_pos.trans_le hy
    have hd_rel : (dist x p) ^ (-2 : ℝ) ≤ L ^ (2 : ℝ) * (dist y q) ^ (-2 : ℝ) := by
      have h_anti := Real.rpow_le_rpow_of_nonpos hy_pos hupp (by norm_num : (-2 : ℝ) ≤ 0)
      rw [Real.mul_rpow hL_pos.le hx_pos.le] at h_anti
      have hmul := mul_le_mul_of_nonneg_left h_anti (Real.rpow_pos_of_pos hL_pos 2).le
      rwa [← mul_assoc, ← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    calc -(C₁ * (dist y q) ^ (-2 : ℝ))
        ≤ -((K * C + K) * (L ^ (2 : ℝ) * (dist y q) ^ (-2 : ℝ))) := by
          have := neg_le_neg
            (mul_le_mul_of_nonneg_right hCric_le (Real.rpow_pos_of_pos hy_pos (-2)).le)
          exact this.trans_eq (by dsimp [C_ric]; ring)
      _ ≤ -((K * C + K) * (dist x p) ^ (-2 : ℝ)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hd_rel (by positivity))
      _ = K * (-(C * (dist x p) ^ (-2 : ℝ))) - K * (dist x p) ^ (-2 : ℝ) := by ring
      _ ≤ ricciLowerY y :=
          (sub_le_sub_right (mul_le_mul_of_nonneg_left (hric x hxp hx_dist_ge) hK) _).trans
            (by simpa [hex] using hricY x hxp (hC.le.trans hx_dist_ge))
  · let x : X := e.symm y; have hex : e x = y := e.apply_symm_apply y
    have hy_pos : 0 < dist y q := hC₁_pos.trans hy
    have hupp_xp : dist y q ≤ L * dist x p := by simpa [hex, hpq] using hdist_upp x p
    have hlow_xp : L⁻¹ * dist x p ≤ dist y q := by simpa [hex, hpq] using hdist_low x p
    have hx_gt_Rθ : R_θ < dist x p := by
      have hLR : L * R_θ ≤ C_rad :=
        (mul_le_mul_of_nonneg_left (le_max_right C R_θ) hL_pos.le).trans (le_max_right _ _)
      exact lt_of_mul_lt_mul_left (((hLR.trans hCrad_le).trans_lt hy).trans_le hupp_xp) hL_pos.le
    have hhalf_le : (1 : ℝ) / 2 ≤ 1 - 1 / C₁ := by
      have := one_div_le_one_div_of_le zero_lt_two ((le_max_left 2 _).trans hCrad_le); linarith
    have hsub_ball : ball x (θ * dist x p) ⊆ e ⁻¹' ball y ((1 - 1 / C₁) * dist y q) :=
      fun z hz ↦ by
        rw [mem_ball] at hz; rw [mem_preimage, mem_ball]
        have hxp_le : dist x p ≤ L * dist y q := by
          have := mul_le_mul_of_nonneg_left hlow_xp hL_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at this
        calc dist (e z) y ≤ L * dist z x := by simpa [hex] using hdist_upp z x
          _ < L * (θ * dist x p) := mul_lt_mul_of_pos_left hz hL_pos
          _ ≤ L * (θ * (L * dist y q)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxp_le hθ_pos.le) hL_pos.le
          _ = (1 / 2) * dist y q := by dsimp [θ]; field_simp
          _ ≤ (1 - 1 / C₁) * dist y q := mul_le_mul_of_nonneg_right hhalf_le hy_pos.le
    have hxp_ge_div : dist y q / L ≤ dist x p := by rwa [div_le_iff₀ hL_pos, mul_comm]
    have hθL_pos : 0 < θ / L := div_pos hθ_pos hL_pos
    have hC₁_inv_le : C₁⁻¹ ≤ c_loc * (θ / L) ^ ν := by
      simpa [C_loc_inv] using
        inv_anti₀ (inv_pos.mpr (mul_pos hc_loc_pos (Real.rpow_pos_of_pos hθL_pos ν))) hCloc_le
    rw [Measure.map_apply he_meas isOpen_ball.measurableSet]
    calc ENNReal.ofReal (C₁⁻¹ * (dist y q) ^ ν)
        ≤ ENNReal.ofReal ((c_loc * (θ / L) ^ ν) * (dist y q) ^ ν) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hC₁_inv_le (Real.rpow_pos_of_pos hy_pos ν).le)
      _ = ENNReal.ofReal (c_loc * (θ * (dist y q / L)) ^ ν) := by
          rw [mul_assoc, ← Real.mul_rpow hθL_pos.le hy_pos.le,
            show (θ / L) * dist y q = θ * (dist y q / L) by ring]
      _ ≤ ENNReal.ofReal (c_loc * (θ * dist x p) ^ ν) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hxp_ge_div hθ_pos.le) hν.le) hc_loc_pos.le)
      _ ≤ μ (ball x (θ * dist x p)) := hR_θ x hx_gt_Rθ
      _ ≤ μ (e ⁻¹' ball y ((1 - 1 / C₁) * dist y q)) := measure_mono hsub_ball
  · have hD_pos : 0 < D := hC₁_pos.trans hD
    obtain ⟨γ, hcont, hγ0, hγ1, hann, hvar⟩ :=
      hrca_spec D (hCrca_le.trans_lt hD) y₁ y₂ hy₁ hy₂
    exact ⟨γ, hcont, hγ0, hγ1, fun t ht ↦ metricAnnulus_mono
      (div_le_div_of_nonneg_left hD_pos.le (by linarith) hCrca_le)
      (mul_le_mul_of_nonneg_right hCrca_le hD_pos.le) (hann t ht),
      hvar.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCrca_le hD_pos.le))⟩

end SOBAPI

/-! ### Weighted Sobolev Inequalities -/

/-- **Weighted $L^2$-to-$L^\beta$ Sobolev inequality** at basepoint `p` with exponent `β > 2`,
weight exponent `α`, and gradient norm functional `gradNorm`: there exists `C > 0` such that
every measurable compactly supported `u : X → ℝ` with nonnegative `gradNorm u` satisfies
$(\int |u|^\beta (1 + d(x, p))^\alpha \, d\mu)^{2 / \beta} \le
  C \int (\mathrm{gradNorm}\, u)^2 \, d\mu$. -/
def HasWeightedSobolevInequality {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (β α : ℝ) (gradNorm : (X → ℝ) → X → ℝ) : Prop :=
  2 < β ∧ ∃ C : ℝ, 0 < C ∧
    ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ gradNorm u x) →
      (∃ R : ℝ, ∀ x, R < dist x p → u x = 0) →
      (∫⁻ x, ENNReal.ofReal (|u x| ^ β * (1 + dist x p) ^ α) ∂μ) ^ (2 / β) ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ((gradNorm u x) ^ 2) ∂μ

/-- Definitional characterization of `MeasureTheory.HasWeightedSobolevInequality`. -/
theorem hasWeightedSobolevInequality_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (β α : ℝ) (gradNorm : (X → ℝ) → X → ℝ) :
    HasWeightedSobolevInequality μ p β α gradNorm ↔
      2 < β ∧ ∃ C : ℝ, 0 < C ∧
        ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ gradNorm u x) →
          (∃ R : ℝ, ∀ x, R < dist x p → u x = 0) →
          (∫⁻ x, ENNReal.ofReal (|u x| ^ β * (1 + dist x p) ^ α) ∂μ) ^ (2 / β) ≤
            ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ((gradNorm u x) ^ 2) ∂μ := Iff.rfl

/-- Logical equivalence unfolding `MeasureTheory.HasWeightedSobolevInequality`. -/
@[simp, grind =]
theorem hasWeightedSobolevInequality_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {p : X} {β α : ℝ} {gradNorm : (X → ℝ) → X → ℝ} :
    HasWeightedSobolevInequality μ p β α gradNorm ↔
      2 < β ∧ ∃ C : ℝ, 0 < C ∧
        ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ gradNorm u x) →
          (∃ R : ℝ, ∀ x, R < dist x p → u x = 0) →
          (∫⁻ x, ENNReal.ofReal (|u x| ^ β * (1 + dist x p) ^ α) ∂μ) ^ (2 / β) ≤
            ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ((gradNorm u x) ^ 2) ∂μ := Iff.rfl

section WeightedSobolevAPI

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {p : X} {β α α' : ℝ} {gradNorm : (X → ℝ) → X → ℝ}

/-- The Sobolev target exponent `β` in `MeasureTheory.HasWeightedSobolevInequality` satisfies
`2 < β`. -/
theorem HasWeightedSobolevInequality.exponent_gt_two
    (h : HasWeightedSobolevInequality μ p β α gradNorm) : 2 < β := h.1

/-- Rescaling the measure `μ` by a positive finite constant `c` (`0 < c`, `c < ⊤`) preserves
`MeasureTheory.HasWeightedSobolevInequality`. -/
theorem HasWeightedSobolevInequality.const_mul_measure {c : ℝ≥0∞}
    (hc_pos : 0 < c) (hc_top : c < ⊤)
    (h : HasWeightedSobolevInequality μ p β α gradNorm) :
    HasWeightedSobolevInequality (c • μ) p β α gradNorm := by
  obtain ⟨hβ, C, hC, hsob⟩ := h
  have h2β_pos : 0 < 2 / β := div_pos zero_lt_two (by linarith)
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_top.ne
  let C' : ℝ := c.toReal ^ (2 / β - 1) * C
  have hC'_pos : 0 < C' := mul_pos (Real.rpow_pos_of_pos hc_real_pos _) hC
  refine ⟨hβ, C', hC'_pos, fun u hu hgrad hsupp ↦ ?_⟩
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_rpow_of_nonneg _ _ h2β_pos.le]
  have hfactor : ENNReal.ofReal C' * c = c ^ (2 / β) * ENNReal.ofReal C := by
    rw [(ENNReal.ofReal_toReal hc_top.ne).symm, ENNReal.ofReal_rpow_of_pos hc_real_pos,
      ← ENNReal.ofReal_mul hC'_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc_real_pos _).le]
    congr 1; dsimp [C']
    have hpow : c.toReal ^ (2 / β - 1) * c.toReal = c.toReal ^ (2 / β) := by
      have := (Real.rpow_add_one hc_real_pos.ne' (2 / β - 1)).symm
      rwa [sub_add_cancel] at this
    calc c.toReal ^ (2 / β - 1) * C * c.toReal
        = (c.toReal ^ (2 / β - 1) * c.toReal) * C := by ring
      _ = c.toReal ^ (2 / β) * C := by rw [hpow]
  calc c ^ (2 / β) * (∫⁻ x, ENNReal.ofReal (|u x| ^ β * (1 + dist x p) ^ α) ∂μ) ^ (2 / β)
      ≤ c ^ (2 / β) * (ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ((gradNorm u x) ^ 2) ∂μ) :=
        mul_le_mul_right (hsob u hu hgrad hsupp) _
    _ = (ENNReal.ofReal C' * c) * ∫⁻ x, ENNReal.ofReal ((gradNorm u x) ^ 2) ∂μ := by
        rw [← mul_assoc, hfactor]
    _ = ENNReal.ofReal C' * (c * ∫⁻ x, ENNReal.ofReal ((gradNorm u x) ^ 2) ∂μ) :=
        mul_assoc _ _ _

/-- Decreasing the weight exponent `α' ≤ α` preserves
`MeasureTheory.HasWeightedSobolevInequality`, since `1 ≤ 1 + dist x p` everywhere on `X`. -/
theorem HasWeightedSobolevInequality.mono_weight (hα : α' ≤ α)
    (h : HasWeightedSobolevInequality μ p β α gradNorm) :
    HasWeightedSobolevInequality μ p β α' gradNorm := by
  obtain ⟨hβ, C, hC, hsob⟩ := h
  refine ⟨hβ, C, hC, fun u hu hgrad hsupp ↦
    (ENNReal.rpow_le_rpow ?_ (div_nonneg zero_le_two (by linarith))).trans
      (hsob u hu hgrad hsupp)⟩
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right dist_nonneg) hα)
    (Real.rpow_nonneg (abs_nonneg (u x)) β)

end WeightedSobolevAPI

/-! ### `[Nontrivial]` Positive and Negative Witnesses on `ℂ` and `ℝ` -/

/-- Adjust `θ₁ - θ₀ ∈ (-2π, 2π)` by `± 2π` into `[-π, π]` while preserving
`Complex.exp ((θ₀ + Δ) * Complex.I) = Complex.exp (θ₁ * Complex.I)`. -/
private noncomputable def shortArcDelta (θ₀ θ₁ : ℝ) : ℝ :=
  if θ₁ - θ₀ > π then θ₁ - θ₀ - 2 * π
  else if θ₁ - θ₀ < -π then θ₁ - θ₀ + 2 * π
  else θ₁ - θ₀

private lemma abs_shortArcDelta_le_pi (θ₀ θ₁ : ℝ)
    (h₀ : θ₀ ∈ Ioc (-π) π) (h₁ : θ₁ ∈ Ioc (-π) π) :
    |shortArcDelta θ₀ θ₁| ≤ π := by
  dsimp [shortArcDelta]
  split_ifs with hgt hlt <;> rw [abs_le] <;> constructor <;>
    linarith [h₀.1, h₀.2, h₁.1, h₁.2]

private lemma exp_add_shortArcDelta_mul_I (θ₀ θ₁ : ℝ) :
    Complex.exp ((↑(θ₀ + shortArcDelta θ₀ θ₁)) * Complex.I) =
      Complex.exp (↑θ₁ * Complex.I) := by
  dsimp [shortArcDelta]
  split_ifs with hgt hlt
  · have hsub : (↑(θ₀ + (θ₁ - θ₀ - 2 * π)) : ℂ) = ↑θ₁ - 2 * ↑π := by
      push_cast; ring
    rw [hsub]; exact Complex.exp_mul_I_periodic.sub_eq ↑θ₁
  · have hadd : (↑(θ₀ + (θ₁ - θ₀ + 2 * π)) : ℂ) = ↑θ₁ + 2 * ↑π := by
      push_cast; ring
    rw [hadd]; exact Complex.exp_mul_I_periodic ↑θ₁
  · rw [show θ₀ + (θ₁ - θ₀) = θ₁ by ring]

private lemma lipschitzWith_complexArc (D θ₀ Δ : ℝ) (hD : 0 ≤ D) :
    LipschitzWith (D * |Δ|).toNNReal
      (fun t : ℝ ↦ (D : ℂ) * Complex.exp ((↑(θ₀ + t * Δ)) * Complex.I)) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [Real.coe_toNNReal _ (mul_nonneg hD (abs_nonneg Δ)), dist_eq_norm, Real.dist_eq]
  have hfactor : (D : ℂ) * Complex.exp ((↑(θ₀ + s * Δ)) * Complex.I) -
      (D : ℂ) * Complex.exp ((↑(θ₀ + t * Δ)) * Complex.I) =
      (D : ℂ) * Complex.exp ((↑(θ₀ + t * Δ)) * Complex.I) *
        (Complex.exp (Complex.I * ↑((s - t) * Δ)) - 1) := by
    have hexp : Complex.exp ((↑(θ₀ + s * Δ)) * Complex.I) =
        Complex.exp ((↑(θ₀ + t * Δ)) * Complex.I) *
          Complex.exp (Complex.I * ↑((s - t) * Δ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hfactor, norm_mul, norm_mul, Complex.norm_of_nonneg hD,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  calc D * ‖Complex.exp (Complex.I * ↑((s - t) * Δ)) - 1‖
      ≤ D * ‖(s - t) * Δ‖ :=
        mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le hD
    _ = D * |Δ| * |s - t| := by rw [Real.norm_eq_abs, abs_mul]; ring

private lemma ennreal_nnreal_pi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

/-- **Flat Euclidean plane $\mathrm{SOB}(2)$ witness**: `ℂ` equipped with Lebesgue `volume` and
zero Ricci lower bound satisfies `MeasureTheory.IsSOB volume (0 : ℂ) (fun _ ↦ 0) 2`. -/
theorem isSOB_complex_volume : IsSOB volume (0 : ℂ) (fun _ ↦ 0) 2 := by
  refine ⟨zero_lt_two, 4, by norm_num, fun R hR ↦ ?_, fun x hxp hx ↦ ?_, fun x hx ↦ ?_,
    fun D hD x y hx hy ↦ ?_⟩
  · have hR_pos : 0 < R := by linarith
    rw [Complex.volume_ball, ennreal_nnreal_pi,
      ← ENNReal.ofReal_pow hR_pos.le, ← ENNReal.ofReal_mul (sq_nonneg R)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]; nlinarith [Real.pi_lt_four.le, sq_nonneg R]
  · have hx_pos : 0 < dist x 0 := dist_pos.mpr hxp
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_pos_of_pos hx_pos (-2)).le]
  · have hx_pos : 0 < dist x 0 := by linarith
    rw [Complex.volume_ball, ennreal_nnreal_pi,
      ← ENNReal.ofReal_pow (by linarith : 0 ≤ (1 - 1 / (4 : ℝ)) * dist x 0),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]; nlinarith [Real.pi_gt_three, sq_nonneg (dist x 0)]
  · have hD_pos : 0 < D := by linarith
    have hx_norm : ‖x‖ = D := by simpa [dist_zero_right] using hx
    have hy_norm : ‖y‖ = D := by simpa [dist_zero_right] using hy
    let θ₀ : ℝ := Complex.arg x; let θ₁ : ℝ := Complex.arg y
    let Δ : ℝ := shortArcDelta θ₀ θ₁
    let γ : ℝ → ℂ := fun t ↦ (D : ℂ) * Complex.exp ((↑(θ₀ + t * Δ)) * Complex.I)
    have hLip := lipschitzWith_complexArc D θ₀ Δ hD_pos.le
    refine ⟨γ, hLip.continuous.continuousOn, ?_, ?_, fun t ht ↦ ?_, ?_⟩
    · dsimp [γ, θ₀]; rw [zero_mul, add_zero, ← hx_norm, Complex.norm_mul_exp_arg_mul_I]
    · dsimp [γ, Δ, θ₀, θ₁]
      rw [one_mul, exp_add_shortArcDelta_mul_I, ← hy_norm, Complex.norm_mul_exp_arg_mul_I]
    · rw [mem_metricAnnulus, dist_zero_right]
      have hnorm : ‖γ t‖ = D := by
        dsimp [γ]
        rw [norm_mul, Complex.norm_of_nonneg hD_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm]; exact ⟨div_lt_self hD_pos (by norm_num), by linarith [ht.1]⟩
    · have hcomp := hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1))
      have hid : eVariationOn id (Icc (0 : ℝ) 1) = 1 := by norm_num
      have hΔ_le : |Δ| ≤ π :=
        abs_shortArcDelta_le_pi θ₀ θ₁ ⟨Complex.neg_pi_lt_arg x, Complex.arg_le_pi x⟩
          ⟨Complex.neg_pi_lt_arg y, Complex.arg_le_pi y⟩
      calc eVariationOn γ (Icc 0 1)
          ≤ ((D * |Δ|).toNNReal : ℝ≥0∞) * eVariationOn id (Icc 0 1) := hcomp
        _ = ENNReal.ofReal (D * |Δ|) := by rw [hid, mul_one, ENNReal.ofNNReal_toNNReal]
        _ ≤ ENNReal.ofReal (4 * D) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_lt_four.le])

/-- **Exponent sharpness on `ℂ`**: `MeasureTheory.IsSOB volume (0 : ℂ) (fun _ ↦ 0) ν`
fails for every `ν ≠ 2`. -/
theorem not_isSOB_complex_volume_of_ne_two {ν : ℝ} (hν : ν ≠ 2) :
    ¬ IsSOB volume (0 : ℂ) (fun _ ↦ 0) ν := by
  intro h
  refine hν (h.exponent_unique ⟨0, fun R hR ↦ ⟨(R : ℂ), ?_⟩⟩ isSOB_complex_volume)
  rw [dist_zero_right, Complex.norm_of_nonneg hR.le]

/-- **One-dimensional obstruction**: `ℝ` fails
`MeasureTheory.IsSOB volume (0 : ℝ) (fun _ ↦ 0) ν` for every real exponent `ν`, since its
metric annuli are disconnected at all scales. -/
theorem not_isSOB_real (ν : ℝ) : ¬ IsSOB volume (0 : ℝ) (fun _ ↦ 0) ν :=
  fun h ↦ not_hasRelativeConnectedAnnuli_real h.hasRelativeConnectedAnnuli

end MeasureTheory
