module

public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial Spherical Slicing, Ball Truncations, Essential-Interior Frontier, and Radial Ball Volume

This module establishes the geometric measure theory slicing and support properties of
`PaperLib.Geometry.MeasureTheory.weightedPerimeter` and
`PaperLib.Geometry.MeasureTheory.radialWeightedMeasure`:

1. **Support, locality, disjoint-closure additivity, and essential-interior frontier**
   (`PaperLib.Geometry.MeasureTheory.reducedBoundary_inter_open_eq_empty_of_volume_eq_zero`,
   `PaperLib.Geometry.MeasureTheory.weightedPerimeter_eq_zero_of_volume_eq_zero`,
   `PaperLib.Geometry.MeasureTheory.reducedBoundary_subset_of_isClosed`,
   `PaperLib.Geometry.MeasureTheory.weightedPerimeter_union_of_disjoint_closure`,
   `PaperLib.Geometry.MeasureTheory.closure_reducedBoundary_eq_frontier_essentialInterior`).
2. **Annular polar coarea and ball-truncation inequalities**
   (`PaperLib.Geometry.MeasureTheory.setLIntegral_inter_annulus_eq_lintegral_Icc`,
   `PaperLib.Geometry.MeasureTheory.setIntegral_inter_annulus_eq_integral_Icc`,
   `PaperLib.Geometry.MeasureTheory.ae_weightedPerimeter_inter_ball_le`,
   `PaperLib.Geometry.MeasureTheory.ae_weightedPerimeter_sdiff_ball_le`,
   and closed-ball equivalents).
3. **Radial ball volume, inverse radius map, and centered-ball weighted perimeter**
   (`PaperLib.Geometry.MeasureTheory.radialBallVolume`,
   `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure_ball_eq`,
   `PaperLib.Geometry.MeasureTheory.radialBallRadius`,
   `PaperLib.Geometry.MeasureTheory.contDiffOn_radialBallRadius`,
   `PaperLib.Geometry.MeasureTheory.hasDerivAt_radialBallRadius`,
   `PaperLib.Geometry.MeasureTheory.le_volume_ball_mul_rpow_exp_radialBallRadius`,
   `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter_ball_eq`).

## Main declarations

- `PaperLib.Geometry.MeasureTheory.reducedBoundary_inter_open_eq_empty_of_volume_eq_zero`,
  `PaperLib.Geometry.MeasureTheory.weightedPerimeter_eq_zero_of_volume_eq_zero`,
  `PaperLib.Geometry.MeasureTheory.reducedBoundary_subset_of_isClosed`,
  `PaperLib.Geometry.MeasureTheory.weightedPerimeter_union_of_disjoint_closure`,
  `PaperLib.Geometry.MeasureTheory.closure_reducedBoundary_eq_frontier_essentialInterior`
- `PaperLib.Geometry.MeasureTheory.setLIntegral_inter_annulus_eq_lintegral_Icc`,
  `PaperLib.Geometry.MeasureTheory.setIntegral_inter_annulus_eq_integral_Icc`,
  `PaperLib.Geometry.MeasureTheory.ae_weightedPerimeter_inter_ball_le`,
  `PaperLib.Geometry.MeasureTheory.ae_weightedPerimeter_sdiff_ball_le`
- `PaperLib.Geometry.MeasureTheory.radialBallVolume`,
  `PaperLib.Geometry.MeasureTheory.radialWeightedMeasure_ball_eq`,
  `PaperLib.Geometry.MeasureTheory.radialBallRadius`,
  `PaperLib.Geometry.MeasureTheory.contDiffOn_radialBallRadius`,
  `PaperLib.Geometry.MeasureTheory.hasDerivAt_radialBallRadius`,
  `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter_ball_eq`

-
  (`\label{sec:wp-rs}`):
  - `\label{prop:wp-rs-locality}`, `\label{thm:wp-rs-disjoint-frontier}`:
    `PaperLib.Geometry.MeasureTheory.reducedBoundary_inter_open_eq_empty_of_volume_eq_zero`,
    `PaperLib.Geometry.MeasureTheory.weightedPerimeter_eq_zero_of_volume_eq_zero`,
    `PaperLib.Geometry.MeasureTheory.reducedBoundary_subset_of_isClosed`,
    `PaperLib.Geometry.MeasureTheory.weightedPerimeter_union_of_disjoint_closure`,
    `PaperLib.Geometry.MeasureTheory.closure_reducedBoundary_eq_frontier_essentialInterior`.
  - `\label{prop:wp-rs-annular-coarea}`, `\label{thm:wp-rs-ball-truncation}`:
    `PaperLib.Geometry.MeasureTheory.setLIntegral_inter_annulus_eq_lintegral_Icc`,
    `PaperLib.Geometry.MeasureTheory.setIntegral_inter_annulus_eq_integral_Icc`,
    `PaperLib.Geometry.MeasureTheory.ae_weightedPerimeter_inter_ball_le`,
    `PaperLib.Geometry.MeasureTheory.ae_weightedPerimeter_sdiff_ball_le`.
  - `\label{def:wp-rs-radial-ball-volume}`, `\label{prop:wp-rs-radial-ball-volume-api}`,
    `\label{def:wp-rs-radial-ball-radius}`, `\label{thm:wp-rs-radial-ball-radius-api}`:
    `PaperLib.Geometry.MeasureTheory.radialBallVolume`,
    `PaperLib.Geometry.MeasureTheory.radialBallRadius`,
    `PaperLib.Geometry.MeasureTheory.contDiffOn_radialBallRadius`,
    `PaperLib.Geometry.MeasureTheory.hasDerivAt_radialBallRadius`,
    `PaperLib.Geometry.MeasureTheory.le_finrank_mul_volume_ball_mul_rpow_exp_radialBallRadius`.

## References

- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, Cambridge, 2012, `doi:10.1017/cbo9781139108133`.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, Chapman and Hall/CRC, Boca Raton, FL, 2015, `doi:10.1201/b18333`.
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, Cham, 2013, `doi:10.1007/978-3-319-00227-9`.
- G. R. Chambers, *Proof of the Log-Convex Density Conjecture*, J. Eur. Math. Soc. (JEMS) **21**
  (2019), 2301–2332, `doi:10.4171/jems/885`.
-/

public section

noncomputable section

open Set Filter Metric Module MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-! ### 1. Locality, Disjoint-Closure Additivity, and Essential-Interior Frontier -/

section LocalityAndFrontier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `U` is open and `volume (U ∩ s) = 0`, then `U` is disjoint from
`TauCeti.reducedBoundary volume Ω s`. -/
theorem reducedBoundary_inter_open_eq_empty_of_volume_eq_zero {Ω : Opens E} {U s : Set E}
    (hU : IsOpen U) (h0 : volume (U ∩ s) = 0) :
    reducedBoundary volume Ω s ∩ U = ∅ := by
  ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx hxU
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
  exact (measure_inter_ball_pos hx hr).ne' <| le_zero_iff.mp <| le_trans
    (measure_mono (fun y ⟨hys, hyB⟩ ↦ ⟨hrU hyB, hys⟩ : s ∩ ball x r ⊆ U ∩ s)) h0.le

/-- If `volume (s ∩ U) = 0` on an open set `U`, then
`PaperLib.Geometry.MeasureTheory.weightedPerimeter ρ U s = 0`. -/
theorem weightedPerimeter_eq_zero_of_volume_eq_zero (ρ : E → ℝ≥0∞) {U : Opens E} {s : Set E}
    (h0 : volume (s ∩ U) = 0) : weightedPerimeter ρ U s = 0 := by
  have hae : s =ᵐ[volume.restrict U] (∅ : Set E) := by
    rwa [ae_eq_empty, Measure.restrict_apply' U.isOpen.measurableSet]
  rw [weightedPerimeter_congr_ae hae, weightedPerimeter_empty]

/-- If `K` is closed and `volume (((Ω : Set E) \ K) ∩ s) = 0`, then
`TauCeti.reducedBoundary volume Ω s ⊆ K`. -/
theorem reducedBoundary_subset_of_isClosed {Ω : Opens E} {K s : Set E} (hK : IsClosed K)
    (h0 : volume (((Ω : Set E) \ K) ∩ s) = 0) :
    reducedBoundary volume Ω s ⊆ K := fun x hx ↦ by
  by_contra hxK
  have hmem : x ∈ reducedBoundary volume Ω s ∩ ((Ω : Set E) \ K) :=
    ⟨hx, reducedBoundary_subset hx, hxK⟩
  rw [reducedBoundary_inter_open_eq_empty_of_volume_eq_zero (Ω.isOpen.sdiff hK) h0] at hmem
  exact hmem

/-- Finite intersections preserve `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
theorem HasLocallyFinitePerimeterOn.inter {Ω : Opens E} {s₁ s₂ : Set E}
    (hs₁ : HasLocallyFinitePerimeterOn volume Ω s₁)
    (hs₂ : HasLocallyFinitePerimeterOn volume Ω s₂) :
    HasLocallyFinitePerimeterOn volume Ω (s₁ ∩ s₂) := by
  rw [show s₁ ∩ s₂ = (s₁ᶜ ∪ s₂ᶜ)ᶜ by rw [compl_union, compl_compl, compl_compl]]
  exact (hs₁.compl.union hs₂.compl).compl

/-- Set differences preserve `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
theorem HasLocallyFinitePerimeterOn.sdiff {Ω : Opens E} {s₁ s₂ : Set E}
    (hs₁ : HasLocallyFinitePerimeterOn volume Ω s₁)
    (hs₂ : HasLocallyFinitePerimeterOn volume Ω s₂) :
    HasLocallyFinitePerimeterOn volume Ω (s₁ \ s₂) :=
  hs₁.inter hs₂.compl

/-- Every Euclidean ball has locally finite perimeter in `⊤`. -/
theorem hasLocallyFinitePerimeterOn_ball (c : E) {r : ℝ} (hr : 0 < r) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens E) (ball c r) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
    rw [perimeter_ball hr]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne

/-- Every closed Euclidean ball has locally finite perimeter in `⊤`. -/
theorem hasLocallyFinitePerimeterOn_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens E) (closedBall c r) := by
  rcases subsingleton_or_nontrivial E with _hE | _hE
  · refine HasLocallyFinitePerimeterOn.of_perimeter_ne_top
      isClosed_closedBall.measurableSet.nullMeasurableSet ?_
    rw [show closedBall c r = univ by ext x; simp [Subsingleton.elim x c, hr.le], perimeter_univ]
    exact ENNReal.zero_ne_top
  · exact (hasLocallyFinitePerimeterOn_ball c hr).congr_ae (ae_restrict_of_ae
      ((volume : Measure E).addHaar_closedBall_ae_eq_ball_of_ne_zero c r hr.ne').symm)

private lemma restrict_reducedBoundary_eq_self_of_subset {Ω : Opens E} {s : Set E}
    {U : Opens E} (hU : U ≤ Ω) (hs : HasLocallyFinitePerimeterOn volume Ω s)
    (hsub : reducedBoundary volume Ω s ⊆ U) :
    μHE[finrank ℝ E - 1].restrict (reducedBoundary volume U s) =
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s) := by
  rw [restrict_reducedBoundary_mono hU hs, Measure.restrict_restrict U.isOpen.measurableSet,
    inter_eq_right.mpr hsub]

/-- Disjoint-closure additivity of `PaperLib.Geometry.MeasureTheory.weightedPerimeter`. -/
theorem weightedPerimeter_union_of_disjoint_closure (ρ : E → ℝ≥0∞) {Ω : Opens E}
    {s₁ s₂ : Set E} (hs₁ : HasLocallyFinitePerimeterOn volume Ω s₁)
    (hs₂ : HasLocallyFinitePerimeterOn volume Ω s₂)
    (hdisj : closure s₁ ∩ closure s₂ ∩ Ω = ∅) :
    weightedPerimeter ρ Ω (s₁ ∪ s₂) =
      weightedPerimeter ρ Ω s₁ + weightedPerimeter ρ Ω s₂ := by
  have hu : HasLocallyFinitePerimeterOn volume Ω (s₁ ∪ s₂) := hs₁.union hs₂
  let U₁ : Opens E := ⟨Ω \ closure s₂, Ω.isOpen.sdiff isClosed_closure⟩
  let U₂ : Opens E := ⟨Ω \ closure s₁, Ω.isOpen.sdiff isClosed_closure⟩
  have hmem_empty {x : E} (h1 : x ∈ closure s₁) (h2 : x ∈ closure s₂) (hΩ : x ∈ (Ω : Set E)) :
      False := by
    have hmem : x ∈ closure s₁ ∩ closure s₂ ∩ Ω := ⟨⟨h1, h2⟩, hΩ⟩
    rw [hdisj] at hmem; exact hmem
  have hsub₁ : reducedBoundary volume Ω s₁ ⊆ (U₁ : Set E) \ U₂ := fun x hx ↦
    ⟨⟨reducedBoundary_subset hx, fun hx2 ↦
      hmem_empty (reducedBoundary_subset_frontier hx).1 hx2 (reducedBoundary_subset hx)⟩,
      fun hxU2 ↦ hxU2.2 (reducedBoundary_subset_frontier hx).1⟩
  have hsub₂ : reducedBoundary volume Ω s₂ ⊆ (U₂ : Set E) \ U₁ := fun x hx ↦
    ⟨⟨reducedBoundary_subset hx, fun hx1 ↦
      hmem_empty hx1 (reducedBoundary_subset_frontier hx).1 (reducedBoundary_subset hx)⟩,
      fun hxU1 ↦ hxU1.2 (reducedBoundary_subset_frontier hx).1⟩
  have hae₁ : s₁ ∪ s₂ =ᵐ[volume.restrict U₁] s₁ :=
    eventuallyEqSet_iff.mpr <| ae_restrict_of_forall_mem U₁.isOpen.measurableSet fun _ hxU1 ↦
      ⟨fun h ↦ h.elim id (fun hx2 ↦ (hxU1.2 (subset_closure hx2)).elim), Or.inl⟩
  have hae₂ : s₁ ∪ s₂ =ᵐ[volume.restrict U₂] s₂ :=
    eventuallyEqSet_iff.mpr <| ae_restrict_of_forall_mem U₂.isOpen.measurableSet fun _ hxU2 ↦
      ⟨fun h ↦ h.elim (fun hx1 ↦ (hxU2.2 (subset_closure hx1)).elim) id, Or.inr⟩
  have hR_cov : reducedBoundary volume Ω (s₁ ∪ s₂) ⊆
      ((U₁ : Set E) \ U₂) ∪ ((U₂ : Set E) \ U₁) := fun x hx ↦ by
    have hx_cl : x ∈ closure s₁ ∪ closure s₂ := by
      simpa only [closure_union] using (reducedBoundary_subset_frontier hx).1
    rcases hx_cl with hx1 | hx2
    · exact Or.inl ⟨⟨reducedBoundary_subset hx, fun hx2 ↦
        hmem_empty hx1 hx2 (reducedBoundary_subset hx)⟩, fun hxU2 ↦ hxU2.2 hx1⟩
    · exact Or.inr ⟨⟨reducedBoundary_subset hx, fun hx1 ↦
        hmem_empty hx1 hx2 (reducedBoundary_subset hx)⟩, fun hxU1 ↦ hxU1.2 hx2⟩
  have hm₁₂ := U₁.isOpen.measurableSet.diff U₂.isOpen.measurableSet
  have hm₂₁ := U₂.isOpen.measurableSet.diff U₁.isOpen.measurableSet
  set ν := μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω (s₁ ∪ s₂))
  have hν₁ : ν.restrict ((U₁ : Set E) \ U₂) =
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s₁) := by
    have heq : ((U₁ : Set E) \ U₂) ∩ reducedBoundary volume Ω (s₁ ∪ s₂) =
        ((U₁ : Set E) \ U₂) ∩ ((U₁ : Set E) ∩ reducedBoundary volume Ω (s₁ ∪ s₂)) := by
      ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [Measure.restrict_restrict hm₁₂, heq, ← Measure.restrict_restrict hm₁₂,
      ← Measure.restrict_restrict U₁.isOpen.measurableSet,
      ← restrict_reducedBoundary_mono sdiff_subset hu, reducedBoundary_congr_ae hae₁,
      restrict_reducedBoundary_eq_self_of_subset sdiff_subset hs₁ (hsub₁.trans sdiff_subset),
      Measure.restrict_restrict hm₁₂, inter_eq_right.mpr hsub₁]
  have hν₂ : ν.restrict ((U₂ : Set E) \ U₁) =
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s₂) := by
    have heq : ((U₂ : Set E) \ U₁) ∩ reducedBoundary volume Ω (s₁ ∪ s₂) =
        ((U₂ : Set E) \ U₁) ∩ ((U₂ : Set E) ∩ reducedBoundary volume Ω (s₁ ∪ s₂)) := by
      ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [Measure.restrict_restrict hm₂₁, heq, ← Measure.restrict_restrict hm₂₁,
      ← Measure.restrict_restrict U₂.isOpen.measurableSet,
      ← restrict_reducedBoundary_mono sdiff_subset hu, reducedBoundary_congr_ae hae₂,
      restrict_reducedBoundary_eq_self_of_subset sdiff_subset hs₂ (hsub₂.trans sdiff_subset),
      Measure.restrict_restrict hm₂₁, inter_eq_right.mpr hsub₂]
  have hmeas_eq : ν = μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s₁) +
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s₂) := by
    rw [← hν₁, ← hν₂, ← Measure.restrict_union disjoint_sdiff_sdiff hm₂₁,
      Measure.restrict_restrict (hm₁₂.union hm₂₁), inter_eq_right.mpr hR_cov]
  rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hu,
    weightedPerimeter_of_hasLocallyFinitePerimeterOn hs₁,
    weightedPerimeter_of_hasLocallyFinitePerimeterOn hs₂]
  change ∫⁻ x, ρ x ∂ν = _
  rw [hmeas_eq, lintegral_add_measure]

private lemma eq_empty_or_univ_ae_of_perimeter_ball_eq_zero_real {s : Set ℝ} {y r : ℝ}
    (hs : NullMeasurableSet s (volume.restrict (ball y r)))
    (hP : perimeter volume ⟨ball y r, isOpen_ball⟩ s = 0) :
    volume (s ∩ ball y r) = 0 ∨ volume (ball y r \ s) = 0 := by
  by_contra hne
  push Not at hne
  let t : Set ℝ := toMeasurable (volume.restrict (ball y r)) s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable _ _
  have hae : t =ᵐ[volume.restrict (ball y r)] s := hs.toMeasurable_ae_eq
  have hPt : perimeter volume ⟨ball y r, isOpen_ball⟩ t = 0 := by rwa [perimeter_congr_ae hae]
  have ht0 : volume (t ∩ ball y r) ≠ 0 := fun h0 ↦ hne.1 <| by
    rw [← Measure.restrict_apply' measurableSet_ball] at h0 ⊢
    rwa [← measure_congr hae]
  have htc0 : volume (tᶜ ∩ ball y r) ≠ 0 := fun h0 ↦ hne.2 <| by
    rw [sdiff_eq_compl_inter, ← Measure.restrict_apply' measurableSet_ball]
    rw [← Measure.restrict_apply' measurableSet_ball] at h0
    rwa [← measure_congr hae.compl]
  have hu_loc : LocallyIntegrableOn (t.indicator (1 : ℝ → ℝ)) (ball y r) volume :=
    ((locallyIntegrable_const 1).indicator ht_meas).locallyIntegrableOn _
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
    (f := t.indicator (1 : ℝ → ℝ)) ((locallyIntegrable_const 1).indicator ht_meas)
  obtain ⟨y₁, ⟨hy₁t, hy₁B⟩, hy₁L⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ht0
    (ae_restrict_of_ae hleb)
  obtain ⟨y₂, ⟨hy₂tc, hy₂B⟩, hy₂L⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae htc0
    (ae_restrict_of_ae hleb)
  let p0 := min y₁ y₂; let p1 := max y₁ y₂
  have hp_mono : Monotone ![p0, p1] := Fin.monotone_iff_le_succ.mpr fun i ↦ by
    fin_cases i; exact min_le_max
  have hIcc_B : Icc (![p0, p1] 0) (![p0, p1] (Fin.last 1)) ⊆ ball y r :=
    (convex_ball y r).ordConnected.out (min_rec' (· ∈ ball y r) hy₁B hy₂B)
      (max_rec' (· ∈ ball y r) hy₁B hy₂B)
  have hp_leb (i : Fin 2) : Tendsto (fun ρ ↦ ⨍ z in closedBall (![p0, p1] i) ρ,
      ‖t.indicator (1 : ℝ → ℝ) z - t.indicator 1 (![p0, p1] i)‖) (𝓝[>] 0) (𝓝 0) := by
    fin_cases i
    · rcases min_choice y₁ y₂ with h | h <;> simpa [p0, h]
    · rcases max_choice y₁ y₂ with h | h <;> simpa [p1, h]
  have hle := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn (Ω := ⟨ball y r, isOpen_ball⟩)
    hu_loc hp_mono hIcc_B hp_leb
  rw [Fin.sum_univ_one] at hle
  have hdiff : |t.indicator (1 : ℝ → ℝ) (![p0, p1] 1) - t.indicator 1 (![p0, p1] 0)| = 1 := by
    rcases le_total y₁ y₂ with h12 | h21
    · simp [p0, p1, min_eq_left h12, max_eq_right h12, hy₁t, show y₂ ∉ t from hy₂tc]
    · simp [p0, p1, min_eq_right h21, max_eq_left h21, hy₁t, show y₂ ∉ t from hy₂tc]
  rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, hdiff, ENNReal.ofReal_one,
    ← perimeter_def, hPt] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

private lemma eq_empty_or_univ_ae_of_perimeter_ball_eq_zero (h1 : 1 ≤ finrank ℝ E)
    {s : Set E} {x : E} {r : ℝ} (hs : NullMeasurableSet s (volume.restrict (ball x r)))
    (hP : perimeter volume ⟨ball x r, isOpen_ball⟩ s = 0) :
    volume (s ∩ ball x r) = 0 ∨ volume (ball x r \ s) = 0 := by
  rcases eq_or_lt_of_le h1 with hdim | hdim
  · let e : ℝ ≃ₗᵢ[ℝ] E :=
      ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by rw [finrank_self, ← hdim]))).repr.trans
        (stdOrthonormalBasis ℝ E).repr.symm
    have hmp : MeasurePreserving e volume volume := e.measurePreserving
    have hpre_ball : e ⁻¹' ball x r = ball (e.symm x) r := by
      ext z; simp [dist_eq_norm, ← e.norm_map, map_sub]
    have htop : Opens.comap (e : C(ℝ, E)) ⟨ball x r, isOpen_ball⟩ =
        ⟨ball (e.symm x) r, isOpen_ball⟩ := Opens.ext hpre_ball
    have hP_real : perimeter volume ⟨ball (e.symm x) r, isOpen_ball⟩ (e ⁻¹' s) = 0 := by
      have hp := e.perimeter_comap (Ω := ⟨ball x r, isOpen_ball⟩) (s := s) hmp
      rwa [htop, hP] at hp
    have hs_real : NullMeasurableSet (e ⁻¹' s) (volume.restrict (ball (e.symm x) r)) := by
      have hs_nm := (nullMeasurableSet_restrict measurableSet_ball.nullMeasurableSet).mp hs
      refine (nullMeasurableSet_restrict measurableSet_ball.nullMeasurableSet).mpr ?_
      rw [← hpre_ball, ← preimage_inter]
      exact hs_nm.preimage hmp.quasiMeasurePreserving
    rcases eq_empty_or_univ_ae_of_perimeter_ball_eq_zero_real hs_real hP_real with h0 | h0
    · left
      have hs_nm := (nullMeasurableSet_restrict measurableSet_ball.nullMeasurableSet).mp hs
      rwa [← hpre_ball, ← preimage_inter, hmp.measure_preimage hs_nm] at h0
    · right
      have hs_nm := (nullMeasurableSet_restrict measurableSet_ball.nullMeasurableSet).mp hs.compl
      rw [← hpre_ball, sdiff_eq_compl_inter, ← preimage_compl, ← preimage_inter,
        hmp.measure_preimage hs_nm, ← sdiff_eq_compl_inter] at h0
      exact h0
  · have hn : 2 ≤ finrank ℝ E := hdim
    have hiso := min_measure_inter_measure_sdiff_rpow_le_perimeter hn hs (c := x) (r := r)
      (Ω := ⟨ball x r, isOpen_ball⟩) subset_rfl
    rw [hP, mul_zero, le_zero_iff, ENNReal.rpow_eq_zero_iff] at hiso
    rcases hiso with ⟨hmin, _⟩ | ⟨_, hneg⟩
    · rcases min_choice (volume (s ∩ ball x r)) (volume (ball x r \ s)) with h | h
      · left; rwa [← h]
      · right; rwa [← h]
    · exfalso; have hpos : (0 : ℝ) < 1 - (finrank ℝ E : ℝ)⁻¹ :=
        sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hn))
      linarith

/-- **Essential-interior frontier identity.** When `1 ≤ Module.finrank ℝ E` and `s` has locally
finite perimeter in `E`, the topological closure of `TauCeti.reducedBoundary volume ⊤ s` equals
the topological frontier of the essential interior `TauCeti.essentialInterior volume s`. -/
theorem closure_reducedBoundary_eq_frontier_essentialInterior (h1 : 1 ≤ finrank ℝ E)
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s) :
    closure (reducedBoundary volume (⊤ : Opens E) s) = frontier (essentialInterior volume s) := by
  have hsm : NullMeasurableSet s volume := by simpa using hs.nullMeasurableSet_inter
  have hae : essentialInterior volume s =ᵐ[volume] s := essentialInterior_ae_eq hsm
  refine Subset.antisymm ?_ ?_
  · refine isClosed_frontier.closure_subset_iff.mpr ?_
    rw [← reducedBoundary_congr_ae (ae_restrict_of_ae hae)]
    exact reducedBoundary_subset_frontier
  · intro x hxf
    by_contra hxcl
    obtain ⟨r, hr, hrdisj⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxcl
    have hRB_empty : reducedBoundary volume (⊤ : Opens E) s ∩ ball x r = ∅ := by
      ext y; exact ⟨fun ⟨hy, hyB⟩ ↦ hrdisj hyB (subset_closure hy), False.elim⟩
    have hP0 : perimeter volume ⟨ball x r, isOpen_ball⟩ s = 0 := by
      have hm := congrArg (fun ν : Measure E ↦ ν (ball x r))
        (restrict_reducedBoundary_mono (Ω' := ⟨ball x r, isOpen_ball⟩) (Ω := ⊤) le_top hs)
      have hrb_sub : reducedBoundary volume ⟨ball x r, isOpen_ball⟩ s ⊆ ball x r :=
        reducedBoundary_subset
      dsimp only [Opens.coe_mk] at hm
      rw [(hs.mono_opens le_top).perimeter_eq_euclideanHausdorffMeasure_reducedBoundary,
        ← inter_eq_right.mpr hrb_sub, ← Measure.restrict_apply measurableSet_ball, hm,
        Measure.restrict_apply measurableSet_ball, inter_self,
        Measure.restrict_apply measurableSet_ball, inter_comm, hRB_empty, measure_empty]
    have hsm_res : NullMeasurableSet s (volume.restrict (ball x r)) :=
      hsm.mono Measure.restrict_le_self
    rcases eq_empty_or_univ_ae_of_perimeter_ball_eq_zero h1 hsm_res hP0 with h0 | h0
    · have h_ei : essentialInterior volume (s ∩ ball x r) = ∅ := by
        rw [essentialInterior_congr_ae (ae_eq_empty.mpr h0)]
        ext y; simp [mem_essentialInterior, hasDensityAt_iff]
      have hdisj_int : ball x r ∩ essentialInterior volume s = ∅ := by
        rw [← subset_empty_iff, ← h_ei]
        intro y ⟨hyB, hy⟩
        rw [essentialInterior_inter hsm]
        exact ⟨hy, interior_subset_essentialInterior (by rwa [isOpen_ball.interior_eq])⟩
      exact absurd hxf.1 fun hxcl' ↦
        let ⟨y, hyB, hyE⟩ := mem_closure_iff.mp hxcl' (ball x r) isOpen_ball (mem_ball_self hr)
        (disjoint_iff_inter_eq_empty.mpr hdisj_int).notMem_of_mem_left hyB hyE
    · have hle_ae : ball x r ≤ᵐ[volume] s := by
        change ∀ᵐ y ∂volume, y ∈ ball x r → y ∈ s
        rw [ae_iff]
        convert h0 using 2
        ext y; simp [Set.mem_sdiff]
      have hsub : ball x r ⊆ essentialInterior volume s := fun y hyB ↦
        essentialInterior_mono_ae hle_ae
          (interior_subset_essentialInterior (by rwa [isOpen_ball.interior_eq]))
      exact hxf.2 (interior_maximal hsub isOpen_ball (mem_ball_self hr))

end LocalityAndFrontier

/-! ### 2. Annular Polar Coarea and Ball-Truncation Inequalities -/

section AnnularCoareaAndBallTruncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Annular polar coarea** on `(a, b)` for `0 ≤ a` and measurable nonnegative densities. -/
theorem setLIntegral_inter_annulus_eq_lintegral_Ioo (h1 : 1 ≤ finrank ℝ E)
    {ρ : E → ℝ≥0∞} (hρ : Measurable ρ) {s : Set E} (hs : MeasurableSet s)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo a b, (∫⁻ x in s ∩ sphere (0 : E) t, ρ x ∂μHE[finrank ℝ E - 1]) =
      ∫⁻ x in s ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b}, ρ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  let A : Set E := {x : E | a < ‖x‖ ∧ ‖x‖ < b}
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  rw [← lintegral_indicator (hs.inter hAm),
    lintegral_eq_lintegral_Ioi_setLIntegral_sphere (0 : E) (hρ.indicator (hs.inter hAm)),
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht_oo : t ∈ Ioo a b
  · have ht_oi : t ∈ Ioi (0 : ℝ) := ha.trans_lt ht_oo.1
    rw [indicator_of_mem ht_oo, indicator_of_mem ht_oi,
      ← lintegral_indicator isClosed_sphere.measurableSet,
      ← lintegral_indicator (hs.inter isClosed_sphere.measurableSet)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxS : x ∈ sphere (0 : E) t
    · have hxA : x ∈ A := by simpa [A, mem_sphere_zero_iff_norm.mp hxS] using ht_oo
      by_cases hxs : x ∈ s <;>
        simp only [indicator, mem_inter_iff, hxs, hxS, hxA, and_self, ↓reduceIte]
    · simp only [indicator, mem_inter_iff, hxS, and_false, ↓reduceIte]
  · rw [indicator_of_notMem ht_oo]
    by_cases ht_oi : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht_oi]
      exact ((setLIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦
        indicator_of_notMem (fun h ↦ ht_oo (by
          simpa [A, mem_sphere_zero_iff_norm.mp hx] using h.2)) _).trans lintegral_zero).symm
    · rw [indicator_of_notMem ht_oi]

/-- **Annular polar coarea** on `[a, b]` for `0 ≤ a` and measurable nonnegative densities. -/
theorem setLIntegral_inter_annulus_eq_lintegral_Icc (h1 : 1 ≤ finrank ℝ E)
    {ρ : E → ℝ≥0∞} (hρ : Measurable ρ) {s : Set E} (hs : MeasurableSet s)
    {a b : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Icc a b, (∫⁻ x in s ∩ sphere (0 : E) t, ρ x ∂μHE[finrank ℝ E - 1]) =
      ∫⁻ x in s ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b}, ρ x := by
  rw [setLIntegral_congr Ioo_ae_eq_Icc.symm,
    setLIntegral_inter_annulus_eq_lintegral_Ioo h1 hρ hs ha]

/-- **Annular polar coarea (Bochner real integral)** on `(a, b)` for integrable functions. -/
theorem setIntegral_inter_annulus_eq_integral_Ioo (h1 : 1 ≤ finrank ℝ E)
    {ρ : E → ℝ} {s : Set E} (hs : MeasurableSet s) {a b : ℝ} (ha : 0 ≤ a)
    (hρ : IntegrableOn ρ (s ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b})) :
    ∫ t in Ioo a b, (∫ x in s ∩ sphere (0 : E) t, ρ x ∂μHE[finrank ℝ E - 1]) =
      ∫ x in s ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b}, ρ x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  let A : Set E := {x : E | a < ‖x‖ ∧ ‖x‖ < b}
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  let f : E → ℝ := (s ∩ A).indicator ρ
  have hf : Integrable f := (integrable_indicator_iff (hs.inter hAm)).mpr hρ
  rw [← integral_indicator (hs.inter hAm), integral_eq_integral_Ioi_setIntegral_sphere (0 : E) hf,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht_oo : t ∈ Ioo a b
  · have ht_oi : t ∈ Ioi (0 : ℝ) := ha.trans_lt ht_oo.1
    rw [indicator_of_mem ht_oo, indicator_of_mem ht_oi,
      ← integral_indicator (hs.inter isClosed_sphere.measurableSet),
      ← integral_indicator isClosed_sphere.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxS : x ∈ sphere (0 : E) t
    · have hxA : x ∈ A := by simpa [A, mem_sphere_zero_iff_norm.mp hxS] using ht_oo
      by_cases hxs : x ∈ s <;>
        simp only [f, indicator, mem_inter_iff, hxs, hxS, hxA, and_self, ↓reduceIte]
    · simp only [indicator, mem_inter_iff, hxS, and_false, ↓reduceIte]
  · rw [indicator_of_notMem ht_oo]
    by_cases ht_oi : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht_oi]
      exact (setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [f, show x ∉ A by simpa [A, mem_sphere_zero_iff_norm.mp hx] using ht_oo]).symm
    · rw [indicator_of_notMem ht_oi]

/-- **Annular polar coarea (Bochner real integral)** on `[a, b]` for integrable functions. -/
theorem setIntegral_inter_annulus_eq_integral_Icc (h1 : 1 ≤ finrank ℝ E)
    {ρ : E → ℝ} {s : Set E} (hs : MeasurableSet s) {a b : ℝ} (ha : 0 ≤ a)
    (hρ : IntegrableOn ρ (s ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b})) :
    ∫ t in Icc a b, (∫ x in s ∩ sphere (0 : E) t, ρ x ∂μHE[finrank ℝ E - 1]) =
      ∫ x in s ∩ {x : E | a < ‖x‖ ∧ ‖x‖ < b}, ρ x := by
  rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm,
    setIntegral_inter_annulus_eq_integral_Ioo h1 hs ha hρ]

/-- In all positive dimensions `1 ≤ finrank ℝ E`, the reduced boundary lies in the essential
boundary. -/
theorem reducedBoundary_subset_essentialBoundary_of_one_le (h1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} :
    reducedBoundary volume Ω s ⊆ essentialBoundary volume s := by
  rcases eq_or_lt_of_le h1 with hdim | hdim
  · intro x hx
    let e : ℝ ≃ₗᵢ[ℝ] E :=
      ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by rw [finrank_self, ← hdim]))).repr.trans
        (stdOrthonormalBasis ℝ E).repr.symm
    have hmp : MeasurePreserving e volume volume := e.measurePreserving
    let x₀ : ℝ := e.symm x
    let Ω₀ : Opens ℝ := Opens.comap (e : C(ℝ, E)) Ω
    let s₀ : Set ℝ := e ⁻¹' s
    have hx₀ : x₀ ∈ reducedBoundary volume Ω₀ s₀ :=
      (mem_reducedBoundary_preimage_lie e hmp (Ω := Ω) (s := s) (x := x₀)).mpr
        (by simpa [x₀] using hx)
    obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp
      (Ω₀.isOpen.mem_nhds (reducedBoundary_subset hx₀))
    have htend := tendsto_variationMeasure_closedBall_eq_one_of_finrank_eq_one (finrank_self ℝ) hx₀
    obtain ⟨r₁, hr₁_lt, hr₁⟩ := ((tendsto_order.mp htend).2 2 ENNReal.one_lt_two).and
      (Ioo_mem_nhdsGT hr₀) |>.exists
    have hball_lt : (μHE[0].restrict (reducedBoundary volume Ω₀ s₀)) (closedBall x₀ r₁) < 2 := by
      have hm := congrArg (fun ν : Measure ℝ ↦ ν (closedBall x₀ r₁))
        (map_variationMeasure_eq_restrict_reducedBoundary Ω₀ s₀)
      rw [Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet,
        finrank_self, Nat.sub_self] at hm
      rwa [← hm]
    have hx_one : (1 : ℝ≥0∞) ≤ (μHE[0].restrict (reducedBoundary volume Ω₀ s₀)) {x₀} := by
      rw [Measure.restrict_apply (measurableSet_singleton x₀), singleton_inter_of_mem hx₀,
        Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
    have hsdiff_lt : (μHE[0].restrict (reducedBoundary volume Ω₀ s₀))
        (closedBall x₀ r₁ \ {x₀}) < 1 := by
      have hsplit : (μHE[0].restrict (reducedBoundary volume Ω₀ s₀)) (closedBall x₀ r₁) =
          (μHE[0].restrict (reducedBoundary volume Ω₀ s₀)) {x₀} +
            (μHE[0].restrict (reducedBoundary volume Ω₀ s₀)) (closedBall x₀ r₁ \ {x₀}) := by
        rw [← measure_union (disjoint_singleton_left.mpr (by rintro ⟨_, h⟩; exact h rfl))
          (isClosed_closedBall.measurableSet.diff (measurableSet_singleton x₀)),
          union_sdiff_cancel (singleton_subset_iff.mpr (mem_closedBall_self hr₁.1.le))]
      rw [hsplit] at hball_lt
      exact (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp
        ((add_le_add hx_one le_rfl).trans_lt (by rw [one_add_one_eq_two]; exact hball_lt))
    have hdisj : reducedBoundary volume Ω₀ s₀ ∩ (ball x₀ r₁ \ {x₀}) = ∅ := by
      ext y; refine ⟨fun ⟨hy, hyB, hyx⟩ ↦ ?_, False.elim⟩
      have h1_le : (1 : ℝ≥0∞) ≤ (μHE[0].restrict (reducedBoundary volume Ω₀ s₀))
          (closedBall x₀ r₁ \ {x₀}) := by
        rw [Measure.restrict_apply (isClosed_closedBall.measurableSet.diff
            (measurableSet_singleton x₀)), Measure.euclideanHausdorffMeasure_zero]
        exact (Measure.hausdorffMeasure_zero_singleton y).symm.le.trans <| measure_mono <|
          singleton_subset_iff.mpr ⟨⟨ball_subset_closedBall hyB, hyx⟩, hy⟩
      exact not_lt_of_ge h1_le hsdiff_lt
    let r₂ : ℝ := r₁ / 2; have hr₂ : 0 < r₂ := half_pos hr₁.1
    let cL : ℝ := x₀ - r₂; let cR : ℝ := x₀ + r₂
    have hBL_eq : ball cL r₂ = Ioo (x₀ - r₁) x₀ := by
      rw [Real.ball_eq_Ioo]; congr 1 <;> dsimp [cL, r₂] <;> ring
    have hBR_eq : ball cR r₂ = Ioo x₀ (x₀ + r₁) := by
      rw [Real.ball_eq_Ioo]; congr 1 <;> dsimp [cR, r₂] <;> ring
    have hBL_sub : ball cL r₂ ⊆ ball x₀ r₁ \ {x₀} := fun z hz ↦ by
      rw [hBL_eq] at hz; rw [Real.ball_eq_Ioo]
      exact ⟨⟨hz.1, hz.2.trans (by linarith [hr₁.1])⟩, hz.2.ne⟩
    have hBR_sub : ball cR r₂ ⊆ ball x₀ r₁ \ {x₀} := fun z hz ↦ by
      rw [hBR_eq] at hz; rw [Real.ball_eq_Ioo]
      exact ⟨⟨(by linarith [hr₁.1] : x₀ - r₁ < x₀).trans hz.1, hz.2⟩, hz.1.ne'⟩
    have hLR_cov : ball x₀ r₁ \ {x₀} ⊆ ball cL r₂ ∪ ball cR r₂ := fun z ⟨hzB, hzx⟩ ↦ by
      rw [Real.ball_eq_Ioo] at hzB; rw [hBL_eq, hBR_eq]
      exact (lt_or_gt_of_ne hzx).imp (fun h ↦ ⟨hzB.1, h⟩) (fun h ↦ ⟨h, hzB.2⟩)
    have hsLFP : HasLocallyFinitePerimeterOn volume Ω₀ s₀ :=
      HasLocallyFinitePerimeterOn.of_mem_reducedBoundary hx₀
    have hP_zero {c : ℝ} (hsub : ball c r₂ ⊆ ball x₀ r₁ \ {x₀}) :
        perimeter volume ⟨ball c r₂, isOpen_ball⟩ s₀ = 0 := by
      have hsubΩ : ball c r₂ ⊆ Ω₀ := hsub.trans (sdiff_subset.trans
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁.2.le)).trans hr₀Ω))
      have hm := congrArg (fun ν : Measure ℝ ↦ ν (ball c r₂))
        (restrict_reducedBoundary_mono (Ω' := ⟨ball c r₂, isOpen_ball⟩) hsubΩ hsLFP)
      have hRB_c : reducedBoundary volume Ω₀ s₀ ∩ ball c r₂ = ∅ :=
        eq_empty_of_subset_empty (hdisj ▸ inter_subset_inter_right _ hsub)
      have hrb_sub : reducedBoundary volume ⟨ball c r₂, isOpen_ball⟩ s₀ ⊆ ball c r₂ :=
        reducedBoundary_subset
      dsimp only [Opens.coe_mk] at hm
      rw [(hsLFP.mono_opens hsubΩ).perimeter_eq_euclideanHausdorffMeasure_reducedBoundary,
        ← inter_eq_right.mpr hrb_sub, ← Measure.restrict_apply measurableSet_ball, hm,
        Measure.restrict_apply measurableSet_ball, inter_self,
        Measure.restrict_apply measurableSet_ball, inter_comm, hRB_c, measure_empty]
    have hnm_res {c : ℝ} (hsub : ball c r₂ ⊆ ball x₀ r₁ \ {x₀}) :
        NullMeasurableSet s₀ (volume.restrict (ball c r₂)) := by
      have hsubΩ : ball c r₂ ⊆ Ω₀ := hsub.trans (sdiff_subset.trans
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr₁.2.le)).trans hr₀Ω))
      exact (nullMeasurableSet_restrict_of_mem_reducedBoundary hx₀).mono
        (Measure.restrict_mono hsubΩ le_rfl)
    have h_meas_s0_half {ρ : ℝ} (hρ : ρ ∈ Ioo 0 r₂) :
        volume (s₀ ∩ closedBall x₀ ρ) = ENNReal.ofReal ρ := by
      have hρ_lt : ρ < r₁ := by dsimp [r₂] at hρ; linarith [hρ.2, hr₁.1]
      have hsub_cb : closedBall x₀ ρ ⊆ ball x₀ r₁ := closedBall_subset_ball hρ_lt
      have h_eq_of {A B : Set ℝ} (hA0 : volume (s₀ ∩ (A ∩ closedBall x₀ ρ)) = 0)
          (hB1 : volume ((B ∩ closedBall x₀ ρ) \ s₀) = 0)
          (hcov : closedBall x₀ ρ ⊆ (B ∩ closedBall x₀ ρ) ∪ (A ∩ closedBall x₀ ρ) ∪ {x₀}) :
          volume (s₀ ∩ closedBall x₀ ρ) = volume (B ∩ closedBall x₀ ρ) := by
        refine le_antisymm ?_ ?_
        · have hsub1 : s₀ ∩ closedBall x₀ ρ ⊆
              (B ∩ closedBall x₀ ρ) ∪ (s₀ ∩ (A ∩ closedBall x₀ ρ)) ∪ {x₀} := fun z ⟨hzs, hzc⟩ ↦
            ((hcov hzc).imp (fun h ↦ h.imp_right fun hA ↦ ⟨hzs, hA⟩) id)
          exact (measure_mono hsub1).trans ((measure_union_le _ _).trans <|
            (add_le_add (measure_union_le _ _) le_rfl).trans_eq <| by
              rw [hA0, Real.volume_singleton, add_zero, add_zero])
        · have hsub2 : B ∩ closedBall x₀ ρ ⊆
              (s₀ ∩ closedBall x₀ ρ) ∪ ((B ∩ closedBall x₀ ρ) \ s₀) := fun z hz ↦
            (em (z ∈ s₀)).imp (fun hzs ↦ ⟨hzs, hz.2⟩) (fun hzs ↦ ⟨hz, hzs⟩)
          exact (measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by simp [hB1]))
      have h_cov_cb : closedBall x₀ ρ ⊆
          (ball cL r₂ ∩ closedBall x₀ ρ) ∪ (ball cR r₂ ∩ closedBall x₀ ρ) ∪ {x₀} := fun z hzc ↦ by
        by_cases hzx : z = x₀
        · exact Or.inr hzx
        · exact Or.inl <| (hLR_cov ⟨hsub_cb hzc, hzx⟩).imp (fun hL ↦ ⟨hL, hzc⟩) (fun hR ↦ ⟨hR, hzc⟩)
      rcases eq_empty_or_univ_ae_of_perimeter_ball_eq_zero_real (hnm_res hBL_sub) (hP_zero hBL_sub)
        with hL0 | hL1 <;>
      rcases eq_empty_or_univ_ae_of_perimeter_ball_eq_zero_real (hnm_res hBR_sub) (hP_zero hBR_sub)
        with hR0 | hR1
      · exfalso; refine (measure_inter_ball_pos hx₀ hr₁.1).ne' ?_
        have hsub : s₀ ∩ ball x₀ r₁ ⊆
            (s₀ ∩ ball cL r₂) ∪ (s₀ ∩ ball cR r₂) ∪ {x₀} := fun z ⟨hzs, hzB⟩ ↦
          if hzx : z = x₀ then Or.inr hzx else
            Or.inl ((hLR_cov ⟨hzB, hzx⟩).imp (fun hL ↦ ⟨hzs, hL⟩) (fun hR ↦ ⟨hzs, hR⟩))
        exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans <|
          (add_le_add (measure_union_le _ _) le_rfl).trans_eq <| by
            rw [hL0, hR0, Real.volume_singleton, zero_add, add_zero])) zero_le
      · rw [h_eq_of (measure_mono_null (by rintro _ ⟨h1, h2, _⟩; exact ⟨h1, h2⟩) hL0)
          (measure_mono_null (by rintro _ ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩) hR1)
          (h_cov_cb.trans (union_subset_union_left _ (union_comm _ _).subset))]
        have heq : ball cR r₂ ∩ closedBall x₀ ρ = Ioc x₀ (x₀ + ρ) := by
          ext z
          simp only [mem_inter_iff, hBR_eq, Real.closedBall_eq_Icc, mem_Ioo, mem_Icc, mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, ⟨by linarith [hρ.1], h2⟩⟩⟩
        rw [heq, Real.volume_Ioc, add_sub_cancel_left]
      · rw [h_eq_of (measure_mono_null (by rintro _ ⟨h1, h2, _⟩; exact ⟨h1, h2⟩) hR0)
          (measure_mono_null (by rintro _ ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩) hL1) h_cov_cb]
        have heq : ball cL r₂ ∩ closedBall x₀ ρ = Ico (x₀ - ρ) x₀ := by
          ext z
          simp only [mem_inter_iff, hBL_eq, Real.closedBall_eq_Icc, mem_Ioo, mem_Icc, mem_Ico]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, ⟨h1, by linarith [hρ.1]⟩⟩⟩
        rw [heq, Real.volume_Ico, sub_sub_cancel]
      · exfalso
        have hsc := (reducedBoundary_compl (μ := volume) (Ω := Ω₀) (s := s₀)).symm ▸ hx₀
        refine (measure_inter_ball_pos hsc hr₁.1).ne' ?_
        have hsub : s₀ᶜ ∩ ball x₀ r₁ ⊆
            (ball cL r₂ \ s₀) ∪ (ball cR r₂ \ s₀) ∪ {x₀} := fun z ⟨hzsc, hzB⟩ ↦
          if hzx : z = x₀ then Or.inr hzx else
            Or.inl ((hLR_cov ⟨hzB, hzx⟩).imp (fun hL ↦ ⟨hL, hzsc⟩) (fun hR ↦ ⟨hR, hzsc⟩))
        exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans <|
          (add_le_add (measure_union_le _ _) le_rfl).trans_eq <| by
            rw [hL1, hR1, Real.volume_singleton, zero_add, add_zero])) zero_le
    have hhalf : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        volume (s ∩ closedBall x ρ) / volume (closedBall x ρ) = 1 / 2 := by
      filter_upwards [Ioo_mem_nhdsGT hr₂] with ρ hρ
      have hρ_le : ρ ≤ r₀ := by dsimp [r₂] at hρ; linarith [hρ.2, hr₁.2, hr₁.1]
      have hcb_sub : closedBall x₀ ρ ⊆ Ω₀ := (closedBall_subset_closedBall hρ_le).trans hr₀Ω
      have hcb_eq : e ⁻¹' closedBall x ρ = closedBall x₀ ρ := by
        ext z; simp [x₀, dist_eq_norm, ← e.norm_map, map_sub]
      have hsΩ_nm : NullMeasurableSet (s ∩ Ω) volume :=
        (HasLocallyFinitePerimeterOn.of_mem_reducedBoundary hx).nullMeasurableSet_inter
      have h_eq_scb : s ∩ closedBall x ρ = (s ∩ Ω) ∩ closedBall x ρ := by
        ext z; exact ⟨fun ⟨hzs, hzc⟩ ↦ ⟨⟨hzs, by
          have hz0 : e.symm z ∈ Ω₀ := hcb_sub (hcb_eq ▸ by simpa using hzc)
          simpa [Ω₀] using hz0⟩, hzc⟩, fun ⟨⟨hzs, _⟩, hzc⟩ ↦ ⟨hzs, hzc⟩⟩
      have hnm_scb : NullMeasurableSet (s ∩ closedBall x ρ) volume := by
        rw [h_eq_scb]; exact hsΩ_nm.inter isClosed_closedBall.measurableSet.nullMeasurableSet
      have hm1 : volume (s ∩ closedBall x ρ) = volume (s₀ ∩ closedBall x₀ ρ) := by
        rw [← show e ⁻¹' (s ∩ closedBall x ρ) = s₀ ∩ closedBall x₀ ρ by rw [preimage_inter, hcb_eq]]
        exact (hmp.measure_preimage hnm_scb).symm
      have hm2 : volume (closedBall x ρ) = volume (closedBall x₀ ρ) := by
        rw [← hcb_eq]
        exact (hmp.measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet).symm
      rw [hm1, hm2, h_meas_s0_half hρ, Real.closedBall_eq_Icc, Real.volume_Icc,
        show x₀ + ρ - (x₀ - ρ) = 2 * ρ by ring,
        ← ENNReal.ofReal_div_of_pos (mul_pos two_pos hρ.1),
        div_mul_cancel_right₀ hρ.1.ne', ENNReal.ofReal_inv_of_pos two_pos]
      norm_num
    have hd_half : HasDensityAt volume s x (1 / 2) :=
      hasDensityAt_iff.mpr (tendsto_const_nhds.congr' (hhalf.mono fun _ h ↦ h.symm))
    exact mem_essentialBoundary.mpr ⟨fun h1' ↦ by
        have := hd_half.unique (mem_essentialInterior.mp h1'); norm_num at this,
      fun h0' ↦ by
        have := hd_half.unique (mem_essentialExterior.mp h0'); norm_num at this⟩
  · exact reducedBoundary_subset_essentialBoundary hdim

private lemma reducedBoundary_sub_inter_sphere_subset (h1 : 1 ≤ finrank ℝ E)
    {s A : Set E} (hAs : A ⊆ s) (t : ℝ) :
    reducedBoundary volume (⊤ : Opens E) A ∩ sphere (0 : E) t ⊆
      (essentialInterior volume s ∩ sphere (0 : E) t) ∪
        (essentialBoundary volume s ∩ sphere (0 : E) t) := by
  intro x ⟨hxA, hxS⟩
  have hx_eb : x ∈ essentialBoundary volume A :=
    reducedBoundary_subset_essentialBoundary_of_one_le h1 hxA
  have hx_not_ext : x ∉ essentialExterior volume s := fun hx_ext ↦
    (mem_essentialBoundary.mp hx_eb).2 (essentialExterior_anti hAs hx_ext)
  by_cases hx_int : x ∈ essentialInterior volume s
  · exact Or.inl ⟨hx_int, hxS⟩
  · exact Or.inr ⟨mem_essentialBoundary.mpr ⟨hx_int, hx_not_ext⟩, hxS⟩

private lemma ae_restrict_sphere_le_of_subset (h1 : 1 ≤ finrank ℝ E)
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s)
    (F : ℝ → Set E) (hFs : ∀ t, F t ⊆ s) :
    ∀ᵐ t : ℝ,
      (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume (⊤ : Opens E) (F t))).restrict
        (sphere (0 : E) t) ≤ μHE[finrank ℝ E - 1].restrict (s ∩ sphere (0 : E) t) := by
  have hsm : NullMeasurableSet s volume := by simpa using hs.nullMeasurableSet_inter
  have hnull : volume (essentialInterior volume s \ s) = 0 := by
    refine measure_mono_null ?_
      (ae_iff.mp (Filter.eventuallyEqSet_iff.mp (essentialInterior_ae_eq hsm)))
    exact fun _ hx h ↦ hx.2 (h.mp hx.1)
  filter_upwards
    [ae_euclideanHausdorffMeasure_inter_sphere_eq_zero (0 : E) (measure_essentialBoundary hsm),
     ae_euclideanHausdorffMeasure_inter_sphere_eq_zero (0 : E) hnull] with
    t ht_eb ht_ei
  rw [Measure.restrict_restrict isClosed_sphere.measurableSet]
  refine Measure.le_iff.mpr fun U hU ↦ ?_
  rw [Measure.restrict_apply hU]
  calc μHE[finrank ℝ E - 1] (U ∩ (sphere 0 t ∩ reducedBoundary volume (⊤ : Opens E) (F t)))
      ≤ μHE[finrank ℝ E - 1] ((U ∩ (s ∩ sphere 0 t)) ∪
          ((essentialInterior volume s \ s) ∩ sphere 0 t) ∪
          (essentialBoundary volume s ∩ sphere 0 t)) := by
        refine measure_mono fun x ⟨hxU, hxS, hxRB⟩ ↦ ?_
        rcases reducedBoundary_sub_inter_sphere_subset h1 (hFs t) t ⟨hxRB, hxS⟩ with
          ⟨hx_int, hxS'⟩ | hx_eb
        · by_cases hxs : x ∈ s
          · exact Or.inl (Or.inl ⟨hxU, hxs, hxS'⟩)
          · exact Or.inl (Or.inr ⟨⟨hx_int, hxs⟩, hxS'⟩)
        · exact Or.inr hx_eb
    _ ≤ μHE[finrank ℝ E - 1] (U ∩ (s ∩ sphere 0 t)) +
          μHE[finrank ℝ E - 1] ((essentialInterior volume s \ s) ∩ sphere 0 t) +
          μHE[finrank ℝ E - 1] (essentialBoundary volume s ∩ sphere 0 t) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = (μHE[finrank ℝ E - 1].restrict (s ∩ sphere 0 t)) U := by
        rw [ht_ei, ht_eb, add_zero, add_zero, Measure.restrict_apply hU]

private lemma weightedPerimeter_truncation_le (ρ : E → ℝ≥0∞) {s A : Set E} {U V : Opens E}
    {t : ℝ} (hA : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) A)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s)
    (hsp : (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume (⊤ : Opens E) A)).restrict
      (sphere (0 : E) t) ≤ μHE[finrank ℝ E - 1].restrict (s ∩ sphere (0 : E) t))
    (hdisj_V : reducedBoundary volume (⊤ : Opens E) A ∩ V = ∅)
    (hae_U : A =ᵐ[volume.restrict U] s) (hd_US : Disjoint (U : Set E) (sphere (0 : E) t))
    (hd_USV : Disjoint ((U : Set E) ∪ sphere (0 : E) t) V)
    (hcov : (U : Set E) ∪ sphere (0 : E) t ∪ V = univ) :
    weightedPerimeter ρ (⊤ : Opens E) A ≤
      weightedPerimeter ρ U s + ∫⁻ x in s ∩ sphere (0 : E) t, ρ x ∂μHE[finrank ℝ E - 1] := by
  set ν := μHE[finrank ℝ E - 1].restrict (reducedBoundary volume (⊤ : Opens E) A)
  have hν_U : ν.restrict U = μHE[finrank ℝ E - 1].restrict (reducedBoundary volume U s) := by
    rw [← restrict_reducedBoundary_mono (Ω := ⊤) le_top hA, reducedBoundary_congr_ae hae_U]
  have hν_V : ν.restrict V = 0 := by
    rw [Measure.restrict_restrict V.isOpen.measurableSet, inter_comm, hdisj_V,
      Measure.restrict_empty]
  have hle_ν : ν ≤ μHE[finrank ℝ E - 1].restrict (reducedBoundary volume U s) +
      μHE[finrank ℝ E - 1].restrict (s ∩ sphere (0 : E) t) := by
    calc ν = ν.restrict ((U : Set E) ∪ sphere (0 : E) t ∪ V) := by rw [hcov, Measure.restrict_univ]
      _ = ν.restrict U + ν.restrict (sphere (0 : E) t) + ν.restrict V := by
          rw [Measure.restrict_union hd_USV V.isOpen.measurableSet,
            Measure.restrict_union hd_US isClosed_sphere.measurableSet]
      _ = μHE[finrank ℝ E - 1].restrict (reducedBoundary volume U s) +
          ν.restrict (sphere (0 : E) t) := by rw [hν_U, hν_V, add_zero]
      _ ≤ _ := by gcongr
  rw [weightedPerimeter_of_hasLocallyFinitePerimeterOn hA,
    weightedPerimeter_of_hasLocallyFinitePerimeterOn (hs.mono_opens le_top)]
  exact (lintegral_mono' hle_ν le_rfl).trans_eq (lintegral_add_measure _ _ _)

/-- **Weighted ball-truncation perimeter inequality (interior).** For `1 ≤ Module.finrank ℝ E`
and `s` of locally finite perimeter in `E`, for almost every `t > 0`,
`weightedPerimeter ρ ⊤ (s ∩ ball 0 t) ≤ weightedPerimeter ρ (ball 0 t) s + ∫_{s ∩ sphere 0 t} ρ`. -/
theorem ae_weightedPerimeter_inter_ball_le (h1 : 1 ≤ finrank ℝ E) (ρ : E → ℝ≥0∞)
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      weightedPerimeter ρ (⊤ : Opens E) (s ∩ ball (0 : E) t) ≤
        weightedPerimeter ρ ⟨ball 0 t, isOpen_ball⟩ s +
          ∫⁻ x in s ∩ sphere (0 : E) t, ρ x ∂μHE[finrank ℝ E - 1] := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_restrict_sphere_le_of_subset h1 hs (fun t ↦ s ∩ ball 0 t)
    (fun _ ↦ inter_subset_left)] with t hsp ht
  let U : Opens E := ⟨ball 0 t, isOpen_ball⟩
  let V : Opens E := ⟨(closedBall (0 : E) t)ᶜ, isClosed_closedBall.isOpen_compl⟩
  refine weightedPerimeter_truncation_le ρ (hs.inter (hasLocallyFinitePerimeterOn_ball 0 ht)) hs
    hsp (reducedBoundary_inter_open_eq_empty_of_volume_eq_zero V.isOpen <| by
      rw [show (V : Set E) ∩ (s ∩ ball 0 t) = ∅ by
        ext x; exact ⟨fun ⟨h1', _, h2'⟩ ↦ h1' (ball_subset_closedBall h2'), False.elim⟩,
        measure_empty])
    (eventuallyEqSet_iff.mpr <| ae_restrict_of_forall_mem U.isOpen.measurableSet fun _ hx ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩)
    (disjoint_left.mpr fun _ hxB hxS ↦
      (mem_ball_zero_iff.mp hxB).ne (mem_sphere_zero_iff_norm.mp hxS))
    (disjoint_left.mpr fun _ h hxV ↦
      h.elim (fun hxB ↦ hxV (ball_subset_closedBall hxB))
        (fun hxS ↦ hxV (sphere_subset_closedBall hxS)))
    (eq_univ_iff_forall.mpr fun x ↦ by
      rcases lt_trichotomy ‖x‖ t with h | h | h
      · exact Or.inl (Or.inl (mem_ball_zero_iff.mpr h))
      · exact Or.inl (Or.inr (mem_sphere_zero_iff_norm.mpr h))
      · exact Or.inr (by simpa [V] using h.not_ge))

/-- **Weighted ball-truncation perimeter inequality (exterior).** For `1 ≤ Module.finrank ℝ E`
and `s` of locally finite perimeter in `E`, for almost every `t > 0`, `weightedPerimeter ρ ⊤`
on `s \ ball 0 t` is bounded by `weightedPerimeter ρ (closedBall 0 t)ᶜ s + ∫_{s ∩ sphere 0 t} ρ`. -/
theorem ae_weightedPerimeter_sdiff_ball_le (h1 : 1 ≤ finrank ℝ E) (ρ : E → ℝ≥0∞)
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      weightedPerimeter ρ (⊤ : Opens E) (s \ ball (0 : E) t) ≤
        weightedPerimeter ρ ⟨(closedBall (0 : E) t)ᶜ, isClosed_closedBall.isOpen_compl⟩ s +
          ∫⁻ x in s ∩ sphere (0 : E) t, ρ x ∂μHE[finrank ℝ E - 1] := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_restrict_sphere_le_of_subset h1 hs (fun t ↦ s \ ball 0 t)
    (fun _ ↦ sdiff_subset)] with t hsp ht
  let U : Opens E := ⟨(closedBall (0 : E) t)ᶜ, isClosed_closedBall.isOpen_compl⟩
  let V : Opens E := ⟨ball 0 t, isOpen_ball⟩
  refine weightedPerimeter_truncation_le ρ (hs.sdiff (hasLocallyFinitePerimeterOn_ball 0 ht)) hs
    hsp (reducedBoundary_inter_open_eq_empty_of_volume_eq_zero V.isOpen <| by
      rw [show (V : Set E) ∩ (s \ ball 0 t) = ∅ by
        ext x; exact ⟨fun ⟨hxB, _, hxnot⟩ ↦ hxnot hxB, False.elim⟩, measure_empty])
    (eventuallyEqSet_iff.mpr <| ae_restrict_of_forall_mem U.isOpen.measurableSet fun _ hxU ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hxB ↦ hxU (ball_subset_closedBall hxB)⟩⟩)
    (disjoint_left.mpr fun _ hxU hxS ↦ hxU (sphere_subset_closedBall hxS))
    (disjoint_left.mpr fun _ h hxV ↦
      h.elim (fun hxU ↦ hxU (ball_subset_closedBall hxV))
        (fun hxS ↦ (mem_ball_zero_iff.mp hxV).ne (mem_sphere_zero_iff_norm.mp hxS)))
    (eq_univ_iff_forall.mpr fun x ↦ by
      rcases lt_trichotomy ‖x‖ t with h | h | h
      · exact Or.inr (mem_ball_zero_iff.mpr h)
      · exact Or.inl (Or.inr (mem_sphere_zero_iff_norm.mpr h))
      · exact Or.inl (Or.inl (by simpa [U] using h.not_ge)))

/-- Intersecting `s` with `closedBall 0 t` vs `ball 0 t` has identical weighted perimeter for
`1 ≤ Module.finrank ℝ E` and `t > 0`. -/
theorem weightedPerimeter_inter_closedBall_eq_ball (h1 : 1 ≤ finrank ℝ E) (ρ : E → ℝ≥0∞)
    (Ω : Opens E) (s : Set E) {t : ℝ} (ht : 0 < t) :
    weightedPerimeter ρ Ω (s ∩ closedBall (0 : E) t) =
      weightedPerimeter ρ Ω (s ∩ ball (0 : E) t) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  exact weightedPerimeter_congr_ae <| ae_restrict_of_ae <|
    EventuallyEqSet.inter Filter.EventuallyEqSet.rfl
      ((volume : Measure E).addHaar_closedBall_ae_eq_ball_of_ne_zero (0 : E) t ht.ne')

/-- Subtracting `closedBall 0 t` vs `ball 0 t` from `s` has identical weighted perimeter for
`1 ≤ Module.finrank ℝ E` and `t > 0`. -/
theorem weightedPerimeter_sdiff_closedBall_eq_ball (h1 : 1 ≤ finrank ℝ E) (ρ : E → ℝ≥0∞)
    (Ω : Opens E) (s : Set E) {t : ℝ} (ht : 0 < t) :
    weightedPerimeter ρ Ω (s \ closedBall (0 : E) t) =
      weightedPerimeter ρ Ω (s \ ball (0 : E) t) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  simp_rw [sdiff_eq]
  exact weightedPerimeter_congr_ae <| ae_restrict_of_ae <|
    EventuallyEqSet.inter Filter.EventuallyEqSet.rfl
      ((volume : Measure E).addHaar_closedBall_ae_eq_ball_of_ne_zero (0 : E) t ht.ne').compl

end AnnularCoareaAndBallTruncation

/-! ### 3. Radial Ball Volume, Inverse Radius Map, and Centered-Ball Weighted Perimeter -/

section RadialBallVolumeAndRadius

/-- The `w`-weighted volume `|B(0, r)|_w` of the centered Euclidean ball of radius `r`. -/
@[expose] def radialBallVolume (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  (radialWeightedMeasure (E := E) w (ball (0 : E) r)).toReal

section RadialBallVolumeLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.radialBallVolume`. -/
theorem radialBallVolume_def (w : ℝ → ℝ) (r : ℝ) :
    radialBallVolume E w r = (radialWeightedMeasure (E := E) w (ball (0 : E) r)).toReal := rfl

@[simp] theorem radialBallVolume_zero (w : ℝ → ℝ) : radialBallVolume E w 0 = 0 := by
  simp [radialBallVolume_def]

theorem radialBallVolume_nonneg (w : ℝ → ℝ) (r : ℝ) : 0 ≤ radialBallVolume E w r :=
  ENNReal.toReal_nonneg

/-- Exact radial integral formula for
`PaperLib.Geometry.MeasureTheory.radialWeightedMeasure w (ball 0 r)` (`r ≥ 0`). -/
theorem radialWeightedMeasure_ball_eq (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    {r : ℝ} (hr : 0 ≤ r) :
    radialWeightedMeasure (E := E) w (ball (0 : E) r) =
      ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) *
        ∫ t in (0 : ℝ)..r, t ^ (finrank ℝ E - 1) * Real.exp (w t)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  let n := finrank ℝ E
  let ω := volume.real (ball (0 : E) 1)
  let g : ℝ → ℝ := fun t ↦ t ^ (n - 1) * Real.exp (w t)
  have hg_cont : Continuous g := (continuous_pow (n - 1)).mul (Real.continuous_exp.comp hw)
  have hg_int : IntegrableOn g (Ioo 0 r) :=
    (hg_cont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [radialWeightedMeasure_apply w measurableSet_ball,
    setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere (0 : E) r
      (measurable_radialExpWeight hw.measurable)]
  have hsp_eq (t : ℝ) (ht : t ∈ Ioo 0 r) :
      ∫⁻ y in sphere (0 : E) t, radialExpWeight w y ∂μHE[n - 1] =
        ENNReal.ofReal ((n * ω) * g t) := by
    have hcongr : ∫⁻ y in sphere (0 : E) t, radialExpWeight w y ∂μHE[n - 1] =
        ∫⁻ _ in sphere (0 : E) t, ENNReal.ofReal (Real.exp (w t)) ∂μHE[n - 1] :=
      setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
        simp [radialExpWeight_def, mem_sphere_zero_iff_norm.mp hy]
    rw [hcongr, setLIntegral_const, euclideanHausdorffMeasure_sphere (0 : E) ht.1,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_pow ht.1.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; dsimp [n, ω, g]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hsp_eq,
    intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
    ← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul (n * ω))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le))]

/-- Exact radial integral formula for `PaperLib.Geometry.MeasureTheory.radialBallVolume E w r`
(`r ≥ 0`). -/
theorem radialBallVolume_eq_integral (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    {r : ℝ} (hr : 0 ≤ r) :
    radialBallVolume E w r = finrank ℝ E * volume.real (ball (0 : E) 1) *
      ∫ t in (0 : ℝ)..r, t ^ (finrank ℝ E - 1) * Real.exp (w t) := by
  rw [radialBallVolume_def, radialWeightedMeasure_ball_eq h1 hw hr, ENNReal.toReal_ofReal]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr fun t ht ↦ ?_)
  exact mul_nonneg (pow_nonneg ht.1 _) (Real.exp_pos _).le

/-- Continuity of `PaperLib.Geometry.MeasureTheory.radialBallVolume E w` on `ℝ` when `w` is
continuous. -/
theorem continuous_radialBallVolume (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (radialBallVolume E w) := by
  let n := finrank ℝ E
  let ω := volume.real (ball (0 : E) 1)
  let F : ℝ → ℝ := fun r ↦ n * ω * ∫ t in (0 : ℝ)..r, t ^ (n - 1) * Real.exp (w t)
  have hF_cont : Continuous F := continuous_const.mul <| intervalIntegral.continuous_primitive
    (fun a b ↦ ((continuous_pow (n - 1)).mul (Real.continuous_exp.comp hw)).intervalIntegrable a b)
    0
  have h_ic : ContinuousOn (radialBallVolume E w) (Iic 0) :=
    continuousOn_const.congr fun r hr ↦ by
      rw [radialBallVolume_def, ball_eq_empty.mpr hr, measure_empty, ENNReal.toReal_zero]
  have h_ci : ContinuousOn (radialBallVolume E w) (Ici 0) :=
    hF_cont.continuousOn.congr fun r hr ↦ radialBallVolume_eq_integral h1 hw hr
  exact continuousOn_univ.mp <| by
    rw [← Iic_union_Ici (a := (0 : ℝ))]; exact h_ic.union_of_isClosed h_ci isClosed_Iic isClosed_Ici

/-- Derivative of `PaperLib.Geometry.MeasureTheory.radialBallVolume E w` at `r > 0` for continuous
`w`. -/
theorem hasDerivAt_radialBallVolume (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialBallVolume E w)
      (finrank ℝ E * volume.real (ball (0 : E) 1) * r ^ (finrank ℝ E - 1) * Real.exp (w r)) r := by
  let n := finrank ℝ E
  let ω := volume.real (ball (0 : E) 1)
  let g : ℝ → ℝ := fun t ↦ t ^ (n - 1) * Real.exp (w t)
  have hg_cont : Continuous g := (continuous_pow (n - 1)).mul (Real.continuous_exp.comp hw)
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hg_cont.intervalIntegrable 0 r) (hg_cont.stronglyMeasurableAtFilter _ _)
    hg_cont.continuousAt).const_mul (n * ω)
  have heq : (fun t ↦ n * ω * ∫ u in (0 : ℝ)..t, g u) =ᶠ[𝓝 r] radialBallVolume E w := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (radialBallVolume_eq_integral h1 hw ht.le).symm
  exact (hd.congr_of_eventuallyEq heq.symm).congr_deriv (by dsimp [n, ω, g]; ring)

/-- Higher-order smoothness `ContDiffOn ℝ (k + 1)` of
`PaperLib.Geometry.MeasureTheory.radialBallVolume E w` on `(0, ∞)` whenever `w` is
`ContDiff ℝ k`. -/
theorem contDiffOn_radialBallVolume (h1 : 1 ≤ finrank ℝ E) {k : ℕ∞} {w : ℝ → ℝ}
    (hw : ContDiff ℝ k w) :
    ContDiffOn ℝ (k + 1 : ℕ∞) (radialBallVolume E w) (Ioi 0) := by
  let n := finrank ℝ E
  let ω := volume.real (ball (0 : E) 1)
  let g : ℝ → ℝ := fun t ↦ t ^ (n - 1) * Real.exp (w t)
  let F : ℝ → ℝ := fun r ↦ n * ω * ∫ t in (0 : ℝ)..r, g t
  have hg_cont : Continuous g :=
    (continuous_pow (n - 1)).mul (Real.continuous_exp.comp hw.continuous)
  have hd_F : ∀ r : ℝ, HasDerivAt F (n * ω * g r) r := fun r ↦
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_mul (n * ω)
  have hF_deriv : deriv F = fun r ↦ n * ω * g r := funext fun r ↦ (hd_F r).deriv
  have hg_diff : ContDiff ℝ k g := (contDiff_id.pow (n - 1)).mul (Real.contDiff_exp.comp hw)
  have hF_diff : ContDiff ℝ (k + 1 : ℕ∞) F := by
    rw [WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hd_F r).differentiableAt, fun hω ↦ (WithTop.coe_ne_top hω).elim, ?_⟩
    rw [hF_deriv]; exact contDiff_const.mul hg_diff
  exact hF_diff.contDiffOn.congr fun r hr ↦ radialBallVolume_eq_integral h1 hw.continuous hr.le

/-- Strict monotonicity of `PaperLib.Geometry.MeasureTheory.radialBallVolume E w` on `[0, ∞)` for
continuous `w`. -/
theorem radialBallVolume_strictMonoOn (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w) :
    StrictMonoOn (radialBallVolume E w) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_radialBallVolume h1 hw).continuousOn fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [(hasDerivAt_radialBallVolume h1 hw hr).deriv]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast h1
  exact mul_pos (mul_pos (mul_pos hn hω) (pow_pos hr _)) (Real.exp_pos _)

/-- Volume comparison from below when `w 0 ≤ w t` for all `t ≥ 0`. -/
theorem radialBallVolume_ge_mul_pow (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ t ≥ 0, w 0 ≤ w t) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : E) 1) * Real.exp (w 0) * r ^ finrank ℝ E ≤
      radialBallVolume E w r := by
  rw [radialBallVolume_eq_integral h1 hw hr]
  have hn0 : finrank ℝ E ≠ 0 := by omega
  have hle : (∫ t in (0 : ℝ)..r, Real.exp (w 0) * t ^ (finrank ℝ E - 1)) ≤
      ∫ t in (0 : ℝ)..r, t ^ (finrank ℝ E - 1) * Real.exp (w t) := by
    refine intervalIntegral.integral_mono_on hr
      (((continuous_pow _).const_mul _).intervalIntegrable 0 r)
      (((continuous_pow _).mul (Real.continuous_exp.comp hw)).intervalIntegrable 0 r) fun t ht ↦ ?_
    rw [mul_comm (Real.exp (w 0))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hw0 t ht.1)) (pow_nonneg ht.1 _)
  rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel h1,
    zero_pow hn0, sub_zero, Nat.cast_pred h1, sub_add_cancel] at hle
  have hne : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  calc volume.real (ball (0 : E) 1) * Real.exp (w 0) * r ^ finrank ℝ E
      = (finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          (Real.exp (w 0) * (r ^ finrank ℝ E / finrank ℝ E)) := by field_simp [hne]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- `PaperLib.Geometry.MeasureTheory.radialBallVolume E w` diverges to `+∞` when `w 0 ≤ w t` on
`[0, ∞)`. -/
theorem tendsto_radialBallVolume_atTop (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ t ≥ 0, w 0 ≤ w t) :
    Tendsto (radialBallVolume E w) atTop atTop := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hpow : Tendsto (fun r : ℝ ↦ volume.real (ball (0 : E) 1) * Real.exp (w 0) *
      r ^ finrank ℝ E) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hω (Real.exp_pos _)) (tendsto_pow_atTop (by omega))
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun r hr ↦
    radialBallVolume_ge_mul_pow h1 hw hw0 hr) hpow

end RadialBallVolumeLemmas

/-- The inverse radial ball-volume radius function `Ψ_w = Φ_w⁻¹` on `[0, ∞)`. -/
@[expose] def radialBallRadius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  Function.invFunOn (radialBallVolume E w) (Ici 0) t

section RadialBallRadiusLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.radialBallRadius`. -/
theorem radialBallRadius_def (w : ℝ → ℝ) (t : ℝ) :
    radialBallRadius E w t = Function.invFunOn (radialBallVolume E w) (Ici 0) t := rfl

private lemma ici_subset_image_radialBallVolume (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ}
    (hw : Continuous w) (hw0 : ∀ t ≥ 0, w 0 ≤ w t) :
    Ici (0 : ℝ) ⊆ radialBallVolume E w '' Ici 0 := fun t ht ↦ by
  rw [← radialBallVolume_zero (E := E) w] at ht
  exact intermediate_value_Ici (continuous_radialBallVolume h1 hw).continuousOn
    (tendsto_radialBallVolume_atTop h1 hw hw0) ht

theorem radialBallRadius_nonneg (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ r ≥ 0, w 0 ≤ w r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ radialBallRadius E w t :=
  Function.invFunOn_mem (ici_subset_image_radialBallVolume h1 hw hw0 ht)

theorem radialBallVolume_radialBallRadius (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ r ≥ 0, w 0 ≤ w r) {t : ℝ} (ht : 0 ≤ t) :
    radialBallVolume E w (radialBallRadius E w t) = t :=
  Function.invFunOn_eq (ici_subset_image_radialBallVolume h1 hw hw0 ht)

theorem radialBallRadius_radialBallVolume (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    {r : ℝ} (hr : 0 ≤ r) :
    radialBallRadius E w (radialBallVolume E w r) = r :=
  (radialBallVolume_strictMonoOn h1 hw).injOn.leftInvOn_invFunOn hr

@[simp] theorem radialBallRadius_zero (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w) :
    radialBallRadius E w 0 = 0 := by
  simpa [radialBallVolume_zero] using radialBallRadius_radialBallVolume h1 hw le_rfl

theorem radialBallRadius_strictMonoOn (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ r ≥ 0, w 0 ≤ w r) :
    StrictMonoOn (radialBallRadius E w) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hle
  rw [not_lt] at hle
  have h1' := (radialBallVolume_strictMonoOn h1 hw).monotoneOn
    (radialBallRadius_nonneg h1 hw hw0 ht₂) (radialBallRadius_nonneg h1 hw hw0 ht₁) hle
  rw [radialBallVolume_radialBallRadius h1 hw hw0 ht₁,
    radialBallVolume_radialBallRadius h1 hw hw0 ht₂] at h1'
  exact not_le_of_gt hlt h1'

theorem radialBallRadius_pos (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ r ≥ 0, w 0 ≤ w r) {t : ℝ} (ht : 0 < t) :
    0 < radialBallRadius E w t := by
  rw [← radialBallRadius_zero h1 hw]
  exact radialBallRadius_strictMonoOn h1 hw hw0 (le_refl 0) ht.le ht

/-- Continuity of `PaperLib.Geometry.MeasureTheory.radialBallRadius E w` on `[0, ∞)`. -/
theorem continuousOn_radialBallRadius (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ r ≥ 0, w 0 ≤ w r) :
    ContinuousOn (radialBallRadius E w) (Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set r := radialBallRadius E w t
  have hr_nn : 0 ≤ r := radialBallRadius_nonneg h1 hw hw0 ht
  by_cases ht0 : t = 0
  · subst ht0
    have hr0 : r = 0 := radialBallRadius_zero h1 hw
    have hδ_pos : 0 < radialBallVolume E w ε := by
      rw [← radialBallVolume_zero (E := E) w]
      exact radialBallVolume_strictMonoOn h1 hw (le_refl 0) hε.le hε
    refine ⟨radialBallVolume E w ε, hδ_pos, fun s hs hdist ↦ ?_⟩
    have hs_lt : s < radialBallVolume E w ε := by
      simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ s from hs)] using hdist
    have hrad_lt : radialBallRadius E w s < ε := by
      rw [← radialBallRadius_radialBallVolume h1 hw hε.le]
      exact radialBallRadius_strictMonoOn h1 hw hw0 hs hδ_pos.le hs_lt
    rw [Real.dist_eq, hr0, sub_zero, abs_of_nonneg (radialBallRadius_nonneg h1 hw hw0 hs)]
    exact hrad_lt
  · have hr_pos : 0 < r := radialBallRadius_pos h1 hw hw0 (lt_of_le_of_ne ht (Ne.symm ht0))
    let r₁ := max (r / 2) (r - ε); let r₂ := r + ε
    have hr₁_nn : 0 ≤ r₁ := le_max_of_le_left (half_pos hr_pos).le
    have hr₁_lt : r₁ < r := max_lt (half_lt_self hr_pos) (by linarith)
    have hr₂_nn : 0 ≤ r₂ := hr_nn.trans (lt_add_of_pos_right r hε).le
    have ht₁ : radialBallVolume E w r₁ < t := by
      have := radialBallVolume_strictMonoOn h1 hw hr₁_nn hr_nn hr₁_lt
      rwa [radialBallVolume_radialBallRadius h1 hw hw0 ht] at this
    have ht₂ : t < radialBallVolume E w r₂ := by
      have := radialBallVolume_strictMonoOn h1 hw hr_nn hr₂_nn (lt_add_of_pos_right r hε)
      rwa [radialBallVolume_radialBallRadius h1 hw hw0 ht] at this
    refine ⟨min (t - radialBallVolume E w r₁) (radialBallVolume E w r₂ - t),
      lt_min (sub_pos.mpr ht₁) (sub_pos.mpr ht₂), fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist
    have hs_gt : radialBallVolume E w r₁ < s := by
      linarith [hdist.1, min_le_left (t - radialBallVolume E w r₁) (radialBallVolume E w r₂ - t)]
    have hs_lt : s < radialBallVolume E w r₂ := by
      linarith [hdist.2, min_le_right (t - radialBallVolume E w r₁) (radialBallVolume E w r₂ - t)]
    have hs₁_lt : r₁ < radialBallRadius E w s := by
      rw [← radialBallRadius_radialBallVolume (r := r₁) h1 hw hr₁_nn]
      exact radialBallRadius_strictMonoOn h1 hw hw0 (radialBallVolume_nonneg w r₁) hs hs_gt
    have hs₂_lt : radialBallRadius E w s < r₂ := by
      rw [← radialBallRadius_radialBallVolume (r := r₂) h1 hw hr₂_nn]
      exact radialBallRadius_strictMonoOn h1 hw hw0 hs (radialBallVolume_nonneg w r₂) hs_lt
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (r / 2) (r - ε)], by linarith⟩

/-- Derivative of the inverse radius map `PaperLib.Geometry.MeasureTheory.radialBallRadius E w` on
`(0, ∞)`. -/
theorem hasDerivAt_radialBallRadius (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ r ≥ 0, w 0 ≤ w r) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialBallRadius E w)
      ((finrank ℝ E * volume.real (ball (0 : E) 1) *
        (radialBallRadius E w t) ^ (finrank ℝ E - 1) *
          Real.exp (w (radialBallRadius E w t)))⁻¹) t := by
  set r := radialBallRadius E w t
  have hr : 0 < r := radialBallRadius_pos h1 hw hw0 ht
  have hd := hasDerivAt_radialBallVolume h1 hw hr
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hne : finrank ℝ E * volume.real (ball (0 : E) 1) * r ^ (finrank ℝ E - 1) *
      Real.exp (w r) ≠ 0 := by positivity
  refine HasDerivAt.of_local_left_inverse
    ((continuousOn_radialBallRadius h1 hw hw0).continuousAt (Ici_mem_nhds ht)) hd hne ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact radialBallVolume_radialBallRadius h1 hw hw0 hs.le

/-- Derivative identity `deriv (radialBallRadius E w) t = ...` on `(0, ∞)`. -/
theorem deriv_radialBallRadius (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hw0 : ∀ r ≥ 0, w 0 ≤ w r) {t : ℝ} (ht : 0 < t) :
    deriv (radialBallRadius E w) t =
      (finrank ℝ E * volume.real (ball (0 : E) 1) *
        (radialBallRadius E w t) ^ (finrank ℝ E - 1) *
          Real.exp (w (radialBallRadius E w t)))⁻¹ :=
  (hasDerivAt_radialBallRadius h1 hw hw0 ht).deriv

/-- Higher-order smoothness `ContDiffOn ℝ (k + 1)` of
`PaperLib.Geometry.MeasureTheory.radialBallRadius E w` on `(0, ∞)` whenever `w` is `ContDiff ℝ k`
with `w 0 ≤ w r` for `r ≥ 0`. -/
theorem contDiffOn_radialBallRadius (h1 : 1 ≤ finrank ℝ E) {k : ℕ∞} {w : ℝ → ℝ}
    (hw : ContDiff ℝ k w) (hw0 : ∀ r ≥ 0, w 0 ≤ w r) :
    ContDiffOn ℝ (k + 1 : ℕ∞) (radialBallRadius E w) (Ioi 0) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  set r := radialBallRadius E w t
  have hr : 0 < r := radialBallRadius_pos h1 hw.continuous hw0 ht0
  have hV_diff : ContDiffAt ℝ (k + 1 : ℕ∞) (radialBallVolume E w) r :=
    (contDiffOn_radialBallVolume h1 hw).contDiffAt (Ioi_mem_nhds hr)
  have hd := hasDerivAt_radialBallVolume h1 hw.continuous hr
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set d := finrank ℝ E * volume.real (ball (0 : E) 1) * r ^ (finrank ℝ E - 1) * Real.exp (w r)
  have hd_ne : d ≠ 0 := by positivity
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d)
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d⁻¹)
    (fun x ↦ by simp [smul_eq_mul]; field_simp [hd_ne])
    (fun x ↦ by simp [smul_eq_mul]; field_simp [hd_ne])
  have hf' : HasFDerivAt (radialBallVolume E w) (f' : ℝ →L[ℝ] ℝ) r :=
    hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [f', d, mul_comm])
  have hne0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let e := hV_diff.toOpenPartialHomeomorph (radialBallVolume E w) hf' hne0
  have hloc := hV_diff.to_localInverse hf' hne0
  rw [radialBallVolume_radialBallRadius h1 hw.continuous hw0 ht0.le] at hloc
  have hcont : ContinuousAt (radialBallRadius E w) t :=
    (continuousOn_radialBallRadius h1 hw.continuous hw0).continuousAt (Ici_mem_nhds ht0)
  have hev : radialBallRadius E w =ᶠ[𝓝 t] hV_diff.localInverse hf' hne0 := by
    filter_upwards [Ioi_mem_nhds ht0, hcont.eventually_mem
      (e.open_source.mem_nhds (hV_diff.mem_toOpenPartialHomeomorph_source hf' hne0))] with s hs hsrc
    calc radialBallRadius E w s = e.symm (e (radialBallRadius E w s)) := (e.left_inv hsrc).symm
      _ = e.symm s := by rw [show e (radialBallRadius E w s) = s from
        radialBallVolume_radialBallRadius h1 hw.continuous hw0 hs.le]
  exact (hloc.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Sharp upper bound `t ≤ ω_n * Ψ_w(t)^n * exp(w(Ψ_w(t)))` when `w` is nondecreasing on
`[0, ∞)`. -/
theorem le_volume_ball_mul_rpow_exp_radialBallRadius (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ}
    (hw : Continuous w) (hwm : MonotoneOn w (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ volume.real (ball (0 : E) 1) * (radialBallRadius E w t) ^ finrank ℝ E *
      Real.exp (w (radialBallRadius E w t)) := by
  have hw0 : ∀ r ≥ 0, w 0 ≤ w r := fun r hr ↦ hwm (le_refl 0) hr hr
  set r := radialBallRadius E w t
  have hr_nn : 0 ≤ r := radialBallRadius_nonneg h1 hw hw0 ht
  rw [(radialBallVolume_radialBallRadius h1 hw hw0 ht).symm,
    radialBallVolume_eq_integral h1 hw hr_nn]
  have hle : (∫ τ in (0 : ℝ)..r, τ ^ (finrank ℝ E - 1) * Real.exp (w τ)) ≤
      ∫ τ in (0 : ℝ)..r, τ ^ (finrank ℝ E - 1) * Real.exp (w r) :=
    intervalIntegral.integral_mono_on hr_nn
      (((continuous_pow _).mul (Real.continuous_exp.comp hw)).intervalIntegrable 0 r)
      (((continuous_pow _).mul continuous_const).intervalIntegrable 0 r) fun τ hτ ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hwm hτ.1 hr_nn hτ.2)) (pow_nonneg hτ.1 _)
  have hn0 : finrank ℝ E ≠ 0 := by omega
  rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel h1,
    zero_pow hn0, sub_zero, Nat.cast_pred h1, sub_add_cancel] at hle
  have hne : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  calc (finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        ∫ τ in (0 : ℝ)..r, τ ^ (finrank ℝ E - 1) * Real.exp (w τ)
      ≤ (finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
          (r ^ finrank ℝ E / finrank ℝ E * Real.exp (w r)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = volume.real (ball (0 : E) 1) * r ^ finrank ℝ E * Real.exp (w r) := by field_simp [hne]

/-- Upper bound `t ≤ n * ω_n * Ψ_w(t)^n * exp(w(Ψ_w(t)))` when `w` is nondecreasing on `[0, ∞)`. -/
theorem le_finrank_mul_volume_ball_mul_rpow_exp_radialBallRadius (h1 : 1 ≤ finrank ℝ E)
    {w : ℝ → ℝ} (hw : Continuous w) (hwm : MonotoneOn w (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ finrank ℝ E * volume.real (ball (0 : E) 1) * (radialBallRadius E w t) ^ finrank ℝ E *
      Real.exp (w (radialBallRadius E w t)) := by
  have hr_nn := radialBallRadius_nonneg h1 hw (fun r hr ↦ hwm le_rfl hr hr) ht
  refine (le_volume_ball_mul_rpow_exp_radialBallRadius h1 hw hwm ht).trans ?_
  calc _ ≤ (finrank ℝ E : ℝ) * (volume.real (ball (0 : E) 1) *
          (radialBallRadius E w t) ^ finrank ℝ E * Real.exp (w (radialBallRadius E w t))) :=
        le_mul_of_one_le_left
          (mul_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg hr_nn _)) (Real.exp_pos _).le)
          (by exact_mod_cast h1)
    _ = _ := by ring

/-- Exact `PaperLib.Geometry.MeasureTheory.radialWeightedPerimeter` of a centered Euclidean ball
`ball 0 r` (`r > 0`). -/
theorem radialWeightedPerimeter_ball_eq (h1 : 1 ≤ finrank ℝ E) (w : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialWeightedPerimeter w (⊤ : Opens E) (ball (0 : E) r) =
      ENNReal.ofReal (finrank ℝ E * volume.real (ball (0 : E) 1) * r ^ (finrank ℝ E - 1) *
        Real.exp (w r)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  have hs := hasLocallyFinitePerimeterOn_ball (0 : E) hr
  have hsub : reducedBoundary volume (⊤ : Opens E) (ball (0 : E) r) ⊆ sphere (0 : E) r :=
    reducedBoundary_subset_frontier.trans (by rw [frontier_ball (0 : E) hr.ne'])
  have hcongr : ∫⁻ x in reducedBoundary volume (⊤ : Opens E) (ball (0 : E) r),
        radialExpWeight w x ∂μHE[finrank ℝ E - 1] =
      ∫⁻ _ in reducedBoundary volume (⊤ : Opens E) (ball (0 : E) r),
        ENNReal.ofReal (Real.exp (w r)) ∂μHE[finrank ℝ E - 1] :=
    setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x hx ↦ by
      simp [radialExpWeight_def, mem_sphere_zero_iff_norm.mp (hsub hx)]
  rw [radialWeightedPerimeter_of_hasLocallyFinitePerimeterOn hs, hcongr, setLIntegral_const,
    ← hs.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary, perimeter_ball hr,
    ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1; ring

end RadialBallRadiusLemmas

end RadialBallVolumeAndRadius

end PaperLib.Geometry.MeasureTheory
