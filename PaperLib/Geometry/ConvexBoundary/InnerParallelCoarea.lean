module

public import PaperLib.Geometry.Convex.Plank.TarskiBang
public import PaperLib.Geometry.ConvexBoundary.InnerParallelGeometry

import PaperLib.Geometry.ConvexBoundary.PlanarCauchyBoxing
import PaperLib.Geometry.ConvexBoundary.ProductPerimeter
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Boundary-Distance Pushforward, Fenchel--Bonnesen Bound, and Pólya Volume Pushforward

Building on `PaperLib.Geometry.ConvexBoundary.InnerParallelGeometry`, this module develops the
one-dimensional boundary-distance pushforward, inner parallel volume calculus, Fenchel--Bonnesen
lower bound, and Pólya volume pushforward for bounded open convex sets `Ω ⊆ E` in a
finite-dimensional real inner product space `E`:

1. **Boundary-distance pushforward and radial coarea formulas**:
   - `ConvexBoundary.map_boundaryDist_volume_restrict`:
     `Measure.map (Metric.boundaryDist Ω) (volume.restrict Ω)` equals
     `(volume.restrict (Ioo 0 R)).withDensity (fun t ↦ TauCeti.perimeter volume ⊤ (Ω_t))`,
     where `R = TauCeti.PDE.domainInradius Ω`.
   - `ConvexBoundary.setLIntegral_comp_boundaryDist_eq_setLIntegral_perimeter`,
     `ConvexBoundary.integrableOn_comp_boundaryDist_of_integrableOn`, and
     `ConvexBoundary.setIntegral_comp_boundaryDist_eq_intervalIntegral_perimeter`: exact coarea
     identities for functions of `Metric.boundaryDist Ω`.
2. **Inner parallel volume and Fenchel--Bonnesen lower bound**:
   - `ConvexBoundary.innerParallelVolume`: `μ(t) = volume.real (innerParallelSet Ω t)`, expressed
     as `∫ s in t..R, (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal`
     (`ConvexBoundary.innerParallelVolume_eq_intervalIntegral_perimeter`), Lipschitz continuous on
     `ℝ` (`ConvexBoundary.lipschitzWith_innerParallelVolume`), and strictly antitone on `[0, R]`
     (`ConvexBoundary.strictAntiOn_innerParallelVolume`).
   - `ConvexBoundary.volumeReal_le_perimeter_toReal_mul_domainInradius`: the Fenchel--Bonnesen lower
     bound `volume.real Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal * TauCeti.PDE.domainInradius Ω`.
3. **Pólya volume pushforward / layer-cake reduction**:
   - `ConvexBoundary.map_innerParallelVolume_withDensity_perimeter`: pushing forward
     `(volume.restrict (Ioo 0 R)).withDensity (P(innerParallelSet Ω ·))` under
     `t ↦ innerParallelVolume Ω t` yields `volume.restrict (Ioo 0 (volume.real Ω))`.
   - `ConvexBoundary.setLIntegral_innerParallelVolume_mul_perimeter` and
     `ConvexBoundary.intervalIntegral_innerParallelVolume_mul_perimeter`: change-of-variables
     identities replacing `∫_{0}^{R} φ(μ(t)) P(Ω_t) dt` by `∫_{0}^{vol Ω} φ(u) du`.
4. **Non-vacuity and sharpness witnesses**: exact computations on the planar open unit disk
   `ball 0 1` (Cauchy equality `π * w_K = P(K)`) and thinning open rectangles `(0, 1) × (0, a)`
   (strict inequality `π * w < P` and asymptotic sharpness `vol / (P * R) → 1` as `a → 0⁺`).

## Main declarations

- `ConvexBoundary.map_boundaryDist_volume_restrict`,
  `ConvexBoundary.setLIntegral_comp_boundaryDist_eq_setLIntegral_perimeter`,
  `ConvexBoundary.integrableOn_comp_boundaryDist_of_integrableOn`,
  `ConvexBoundary.setIntegral_comp_boundaryDist_eq_intervalIntegral_perimeter`.
- `ConvexBoundary.innerParallelVolume`, `ConvexBoundary.innerParallelVolume_def`,
  `ConvexBoundary.innerParallelVolume_eq_intervalIntegral_perimeter`,
  `ConvexBoundary.innerParallelVolume_sub_eq_intervalIntegral_perimeter`,
  `ConvexBoundary.lipschitzWith_innerParallelVolume`,
  `ConvexBoundary.continuous_innerParallelVolume`,
  `ConvexBoundary.strictAntiOn_innerParallelVolume`,
  `ConvexBoundary.volumeReal_le_perimeter_toReal_mul_domainInradius`.
- `ConvexBoundary.map_innerParallelVolume_withDensity_perimeter`,
  `ConvexBoundary.setLIntegral_innerParallelVolume_mul_perimeter`,
  `ConvexBoundary.intervalIntegral_innerParallelVolume_mul_perimeter`.
- `ConvexBoundary.unitDisk_innerParallel_and_cauchy_witness`,
  `ConvexBoundary.thinRectangle_sharpness_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexBoundary

section BoundaryDistPushforward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Pushforward of Lebesgue measure under the boundary distance**: for any bounded open convex
set `Ω ⊆ E` with `Ωᶜ.Nonempty` and `R = TauCeti.PDE.domainInradius Ω`,
`Measure.map (Metric.boundaryDist Ω) (volume.restrict Ω)` equals `(volume.restrict (Ioo 0 R))`
weighted by `t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)`. -/
theorem map_boundaryDist_volume_restrict {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩc : Ωᶜ.Nonempty) :
    Measure.map (Metric.boundaryDist Ω) (volume.restrict Ω) =
      (volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)) := by
  ext s hs
  rw [Measure.map_apply (Metric.continuous_boundaryDist Ω).measurable hs,
    withDensity_apply _ hs, Measure.restrict_apply' hΩ_open.measurableSet]
  have h_ind : volume (Metric.boundaryDist Ω ⁻¹' s ∩ Ω) =
      ∫⁻ x in Ω, s.indicator (1 : ℝ → ℝ≥0∞) (Metric.boundaryDist Ω x) ∂volume := by
    rw [setLIntegral_congr_fun hΩ_open.measurableSet
        (g := (Metric.boundaryDist Ω ⁻¹' s).indicator (1 : E → ℝ≥0∞)) fun x _ ↦ by
          by_cases hx : Metric.boundaryDist Ω x ∈ s <;> simp [hx],
      setLIntegral_indicator (hs.preimage (Metric.continuous_boundaryDist Ω).measurable)]
    simp [inter_comm]
  rw [h_ind, lintegral_eq_setLIntegral_boundary_innerParallelSet hΩ hΩ_open hΩ_bdd hΩc
      (h := fun x ↦ s.indicator (1 : ℝ → ℝ≥0∞) (Metric.boundaryDist Ω x))
      ((measurable_one.indicator hs).comp (Metric.continuous_boundaryDist Ω).measurable
        ).aemeasurable]
  trans ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
      s.indicator (fun τ ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω τ)) t ∂volume
  · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hconst : ∀ x ∈ frontier (innerParallelSet Ω t),
        s.indicator (1 : ℝ → ℝ≥0∞) (Metric.boundaryDist Ω x) = s.indicator 1 t := fun x hx ↦ by
      rw [boundaryDist_eq_of_mem_frontier_innerParallelSet hΩ_open hΩc ht.1 hx]
    rw [setLIntegral_congr_fun isClosed_frontier.measurableSet hconst, setLIntegral_const,
      ← (convex_innerParallelSet hΩ hΩ_open t).perimeter_eq_euclideanHausdorffMeasure_frontier
        (isOpen_innerParallelSet hΩ_open t)]
    by_cases hts : t ∈ s <;> simp [hts]
  · rw [setLIntegral_indicator hs, Measure.restrict_restrict hs]

/-- Coarea formula for `∫⁻` of a composition `f ∘ Metric.boundaryDist Ω` over a bounded open
convex set `Ω ⊆ E`. -/
theorem setLIntegral_comp_boundaryDist_eq_setLIntegral_perimeter
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)))) :
    ∫⁻ x in Ω, f (Metric.boundaryDist Ω x) ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
        f t * TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) := by
  have hP_meas : Measurable fun t : ℝ ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) :=
    (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).measurable
  have hf_wd : AEMeasurable f
      ((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))) :=
    hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hf_map : AEMeasurable f (Measure.map (Metric.boundaryDist Ω) (volume.restrict Ω)) := by
    rwa [map_boundaryDist_volume_restrict hΩ hΩ_open hΩ_bdd hΩc]
  rw [← lintegral_map' hf_map (Metric.continuous_boundaryDist Ω).measurable.aemeasurable,
    map_boundaryDist_volume_restrict hΩ hΩ_open hΩ_bdd hΩc,
    lintegral_withDensity_eq_lintegral_mul₀' hP_meas.aemeasurable hf_wd]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  dsimp
  rw [mul_comm]

/-- If `f : ℝ → ℝ` is integrable on `(0, TauCeti.PDE.domainInradius Ω)`, then
`f ∘ Metric.boundaryDist Ω` is integrable on `Ω`. -/
theorem integrableOn_comp_boundaryDist_of_integrableOn
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)) volume) :
    IntegrableOn (fun x ↦ f (Metric.boundaryDist Ω x)) Ω volume := by
  have hP_meas : Measurable fun t : ℝ ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) :=
    (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).measurable
  have hP_fin : TauCeti.perimeter volume ⊤ Ω ≠ ∞ := (hΩ.perimeter_lt_top hΩ_bdd).ne
  have hf_wd : AEMeasurable f
      ((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))) :=
    hf.aestronglyMeasurable.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hfin_int :
      ∫⁻ t, ‖f t‖ₑ ∂((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))) < ∞ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀' hP_meas.aemeasurable hf_wd.eNorm]
    have hle :
        ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
          TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) * ‖f t‖ₑ ∂volume ≤
        TauCeti.perimeter volume ⊤ Ω *
          ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω), ‖f t‖ₑ ∂volume := by
      rw [← lintegral_const_mul' _ _ hP_fin]
      refine setLIntegral_mono' measurableSet_Ioo fun t _ ↦ ?_
      gcongr
      exact perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd t
    exact hle.trans_lt (ENNReal.mul_lt_top hP_fin.lt_top hf.2)
  have hint_wd : Integrable f
      ((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))) :=
    ⟨hf.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _), hfin_int⟩
  rw [← map_boundaryDist_volume_restrict hΩ hΩ_open hΩ_bdd hΩc] at hint_wd
  exact (integrable_map_measure hint_wd.aestronglyMeasurable
    (Metric.continuous_boundaryDist Ω).measurable.aemeasurable).mp hint_wd

/-- Coarea formula for the Bochner integral of a composition `f ∘ Metric.boundaryDist Ω` over a
bounded open convex set `Ω ⊆ E`. -/
theorem setIntegral_comp_boundaryDist_eq_intervalIntegral_perimeter
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ f (Metric.boundaryDist Ω x)) Ω volume) :
    ∫ x in Ω, f (Metric.boundaryDist Ω x) ∂volume =
      ∫ t in (0 : ℝ)..TauCeti.PDE.domainInradius Ω,
        f t * (TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)).toReal := by
  rw [(setIntegral_eq_intervalIntegral_frontier_innerParallelSet hΩ hΩ_open hΩ_bdd hΩc hf).2,
    intervalIntegral.integral_of_le (TauCeti.PDE.domainInradius_nonneg Ω),
    intervalIntegral.integral_of_le (TauCeti.PDE.domainInradius_nonneg Ω),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hconst : ∀ x ∈ frontier (innerParallelSet Ω t), f (Metric.boundaryDist Ω x) = f t :=
    fun x hx ↦ by rw [boundaryDist_eq_of_mem_frontier_innerParallelSet hΩ_open hΩc ht.1 hx]
  rw [setIntegral_congr_fun isClosed_frontier.measurableSet hconst, setIntegral_const,
    smul_eq_mul, measureReal_def,
    ← (convex_innerParallelSet hΩ hΩ_open t).perimeter_eq_euclideanHausdorffMeasure_frontier
      (isOpen_innerParallelSet hΩ_open t), mul_comm]

end BoundaryDistPushforward

section InnerParallelVolumeAndPolya

/-- The `t`-inner parallel volume `μ(t) = vol(innerParallelSet Ω t)`. -/
def innerParallelVolume {X : Type*} [PseudoMetricSpace X] [MeasureSpace X]
    (Ω : Set X) (t : ℝ) : ℝ :=
  volume.real (innerParallelSet Ω t)

/-- Definitional unfolding of `ConvexBoundary.innerParallelVolume`. -/
theorem innerParallelVolume_def {X : Type*} [PseudoMetricSpace X] [MeasureSpace X]
    (Ω : Set X) (t : ℝ) :
    innerParallelVolume Ω t = volume.real (innerParallelSet Ω t) := by
  rw [innerParallelVolume]

/-- Inner parallel volume is always nonnegative. -/
theorem innerParallelVolume_nonneg {X : Type*} [PseudoMetricSpace X] [MeasureSpace X]
    (Ω : Set X) (t : ℝ) : 0 ≤ innerParallelVolume Ω t :=
  measureReal_nonneg

/-- At `t = 0`, `innerParallelVolume Ω 0 = volume.real Ω` for open `Ω` with `Ωᶜ.Nonempty`. -/
@[simp, grind =]
theorem innerParallelVolume_zero {X : Type*} [PseudoMetricSpace X] [MeasureSpace X]
    {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) :
    innerParallelVolume Ω 0 = volume.real Ω := by
  rw [innerParallelVolume_def, innerParallelSet_zero_of_isOpen hΩ_open hΩc]

/-- For `t < 0`, `innerParallelVolume Ω t = volume.real Ω`. -/
theorem innerParallelVolume_of_neg {X : Type*} [PseudoMetricSpace X] [MeasureSpace X]
    (Ω : Set X) {t : ℝ} (ht : t < 0) :
    innerParallelVolume Ω t = volume.real Ω := by
  rw [innerParallelVolume_def, innerParallelSet_of_neg Ω ht]

/-- For bounded `Ω` and `TauCeti.PDE.domainInradius Ω ≤ t`, `innerParallelVolume Ω t = 0`. -/
theorem innerParallelVolume_eq_zero_of_domainInradius_le {X : Type*} [PseudoMetricSpace X]
    [MeasureSpace X] {Ω : Set X} (hΩ_bdd : Bornology.IsBounded Ω)
    {t : ℝ} (ht : TauCeti.PDE.domainInradius Ω ≤ t) : innerParallelVolume Ω t = 0 := by
  rw [innerParallelVolume_def, innerParallelSet_eq_empty_of_domainInradius_le hΩ_bdd ht,
    measureReal_empty]

/-- Inner parallel volume is antitone for any set of finite measure. -/
theorem innerParallelVolume_anti {X : Type*} [PseudoMetricSpace X] [MeasureSpace X]
    {Ω : Set X} (hΩ_fin : volume Ω ≠ ∞) :
    Antitone (innerParallelVolume Ω) :=
  fun _ _ hst ↦ measureReal_mono (innerParallelSet_anti Ω hst)
    (measure_ne_top_of_subset (innerParallelSet_subset Ω _) hΩ_fin)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma intervalIntegrable_perimeter_innerParallelSet
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable
      (fun s ↦ (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal) volume a b := by
  have hP_meas : Measurable fun s : ℝ ↦
      (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal :=
    (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).measurable.ennreal_toReal
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hP_meas.aestronglyMeasurable
    (TauCeti.perimeter volume ⊤ Ω).toReal (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (hΩ.perimeter_lt_top hΩ_bdd).ne
    (perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd s)

/-- **Integral representation of inner parallel volume**: for any bounded open convex set
`Ω ⊆ E` with `Ωᶜ.Nonempty`, `R = TauCeti.PDE.domainInradius Ω`, and `0 ≤ t ≤ R`,
`innerParallelVolume Ω t` equals
`∫ s in t..R, (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal`. -/
theorem innerParallelVolume_eq_intervalIntegral_perimeter
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ TauCeti.PDE.domainInradius Ω) :
    innerParallelVolume Ω t =
      ∫ s in t..TauCeti.PDE.domainInradius Ω,
        (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal := by
  have hinter : innerParallelSet Ω t = Ω ∩ Metric.boundaryDist Ω ⁻¹' Ioi t := by
    ext x
    simp [mem_innerParallelSet]
  have hvol : volume (innerParallelSet Ω t) =
      ∫⁻ s in Ioo t (TauCeti.PDE.domainInradius Ω),
        TauCeti.perimeter volume ⊤ (innerParallelSet Ω s) := by
    rw [hinter, inter_comm, ← Measure.restrict_apply' hΩ_open.measurableSet,
      ← Measure.map_apply (Metric.continuous_boundaryDist Ω).measurable measurableSet_Ioi,
      map_boundaryDist_volume_restrict hΩ hΩ_open hΩ_bdd hΩc,
      withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      show Ioi t ∩ Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω) =
          Ioo t (TauCeti.PDE.domainInradius Ω) by
        ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ht0.trans_lt h1, h3⟩⟩]
  have hP_meas : Measurable fun s : ℝ ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω s) :=
    (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).measurable
  have hP_lt : ∀ᵐ s ∂volume.restrict (Ioo t (TauCeti.PDE.domainInradius Ω)),
      TauCeti.perimeter volume ⊤ (innerParallelSet Ω s) < ∞ :=
    Eventually.of_forall fun s ↦
      (perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd s).trans_lt (hΩ.perimeter_lt_top hΩ_bdd)
  rw [innerParallelVolume_def, measureReal_def, hvol,
    ← integral_toReal hP_meas.aemeasurable hP_lt, intervalIntegral.integral_of_le htR,
    integral_Ioc_eq_integral_Ioo]

/-- Difference of inner parallel volumes as an interval integral of perimeters for
`0 ≤ a ≤ b ≤ TauCeti.PDE.domainInradius Ω`. -/
theorem innerParallelVolume_sub_eq_intervalIntegral_perimeter
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hbR : b ≤ TauCeti.PDE.domainInradius Ω) :
    innerParallelVolume Ω a - innerParallelVolume Ω b =
      ∫ s in a..b, (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal := by
  have hint_ab := intervalIntegrable_perimeter_innerParallelSet hΩ hΩ_open hΩ_bdd hab
  have hint_b := intervalIntegrable_perimeter_innerParallelSet hΩ hΩ_open hΩ_bdd hbR
  rw [innerParallelVolume_eq_intervalIntegral_perimeter hΩ hΩ_open hΩ_bdd hΩc ha0 (hab.trans hbR),
    innerParallelVolume_eq_intervalIntegral_perimeter hΩ hΩ_open hΩ_bdd hΩc (ha0.trans hab) hbR,
    ← intervalIntegral.integral_add_adjacent_intervals hint_ab hint_b, add_sub_cancel_right]

/-- `innerParallelVolume Ω` is Lipschitz with constant `(TauCeti.perimeter volume ⊤ Ω).toReal`
on `ℝ`. -/
theorem lipschitzWith_innerParallelVolume
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) :
    LipschitzWith (⟨(TauCeti.perimeter volume ⊤ Ω).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0)
      (innerParallelVolume Ω) := by
  refine LipschitzWith.of_le_add_mul _ fun a b ↦ ?_
  change innerParallelVolume Ω a ≤
    innerParallelVolume Ω b + (TauCeti.perimeter volume ⊤ Ω).toReal * dist a b
  wlog hab : a ≤ b
  · have hlt : b ≤ a := le_of_not_ge hab
    calc innerParallelVolume Ω a
        ≤ innerParallelVolume Ω b := innerParallelVolume_anti hΩ_bdd.measure_lt_top.ne hlt
      _ ≤ innerParallelVolume Ω b + (TauCeti.perimeter volume ⊤ Ω).toReal * dist a b :=
          le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)
  set R := TauCeti.PDE.domainInradius Ω
  have hR : 0 ≤ R := TauCeti.PDE.domainInradius_nonneg Ω
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min x R)
  have hclamp (x : ℝ) : innerParallelVolume Ω x = innerParallelVolume Ω (clamp x) := by
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [innerParallelVolume_of_neg Ω hx0,
        show clamp x = 0 by simp [clamp, min_eq_left (hx0.le.trans hR), hx0.le],
        innerParallelVolume_zero hΩ_open hΩc]
    · rcases le_or_gt x R with hxR | hxR
      · rw [show clamp x = x by simp [clamp, min_eq_left hxR, max_eq_right hx0]]
      · rw [innerParallelVolume_eq_zero_of_domainInradius_le hΩ_bdd hxR.le,
          show clamp x = R by simp [clamp, min_eq_right hxR.le, max_eq_right hR],
          innerParallelVolume_eq_zero_of_domainInradius_le hΩ_bdd le_rfl]
  have ha0 : 0 ≤ clamp a := le_max_left _ _
  have hbR : clamp b ≤ R := max_le hR (min_le_right _ _)
  have hcab : clamp a ≤ clamp b := max_le_max le_rfl (min_le_min_right R hab)
  have hc_dist : clamp b - clamp a ≤ dist a b := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      rcases le_total a R with ha' | ha' <;> rcases le_total b R with hb' | hb' <;>
      simp only [clamp, min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] at * <;>
      linarith
  rw [hclamp a, hclamp b]
  have hsub := innerParallelVolume_sub_eq_intervalIntegral_perimeter hΩ hΩ_open hΩ_bdd hΩc
    ha0 hcab hbR
  have hint_le : ∫ s in clamp a..clamp b,
      (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal ≤
      (TauCeti.perimeter volume ⊤ Ω).toReal * (clamp b - clamp a) := by
    have hconst : (TauCeti.perimeter volume ⊤ Ω).toReal * (clamp b - clamp a) =
        ∫ _ in clamp a..clamp b, (TauCeti.perimeter volume ⊤ Ω).toReal := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hcab
      (intervalIntegrable_perimeter_innerParallelSet hΩ hΩ_open hΩ_bdd hcab)
      intervalIntegrable_const fun s _ ↦ ?_
    exact ENNReal.toReal_mono (hΩ.perimeter_lt_top hΩ_bdd).ne
      (perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd s)
  have hmul_le : (TauCeti.perimeter volume ⊤ Ω).toReal * (clamp b - clamp a) ≤
      (TauCeti.perimeter volume ⊤ Ω).toReal * dist a b :=
    mul_le_mul_of_nonneg_left hc_dist ENNReal.toReal_nonneg
  linarith

/-- Continuity of `innerParallelVolume Ω` on `ℝ`. -/
theorem continuous_innerParallelVolume {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩc : Ωᶜ.Nonempty) :
    Continuous (innerParallelVolume Ω) :=
  (lipschitzWith_innerParallelVolume hΩ hΩ_open hΩ_bdd hΩc).continuous

/-- Continuity of `innerParallelVolume Ω` on `[0, ∞)`. -/
theorem continuousOn_innerParallelVolume {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩc : Ωᶜ.Nonempty) :
    ContinuousOn (innerParallelVolume Ω) (Ici 0) :=
  (continuous_innerParallelVolume hΩ hΩ_open hΩ_bdd hΩc).continuousOn

/-- Strict monotonicity (decreasing) of `innerParallelVolume Ω` on
`[0, TauCeti.PDE.domainInradius Ω]` for any bounded nonempty open convex set `Ω ⊆ E` with
`Ωᶜ.Nonempty`. -/
theorem strictAntiOn_innerParallelVolume {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩc : Ωᶜ.Nonempty) :
    StrictAntiOn (innerParallelVolume Ω) (Icc 0 (TauCeti.PDE.domainInradius Ω)) := by
  intro a ha b hb hab
  have hnt : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨x₀, hx₀⟩ := hΩ_ne
    obtain ⟨y₀, hy₀⟩ := hΩc
    exact hy₀ (Subsingleton.elim y₀ x₀ ▸ hx₀)
  have hsub_eq := innerParallelVolume_sub_eq_intervalIntegral_perimeter hΩ hΩ_open hΩ_bdd hΩc
    ha.1 hab.le hb.2
  have hP_pos : ∀ s ∈ Ioo a b,
      0 < (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal := by
    intro s hs
    have hs_lt : s < TauCeti.PDE.domainInradius Ω := lt_of_lt_of_le hs.2 hb.2
    obtain ⟨x₀, hx₀⟩ := innerParallelSet_nonempty_of_lt_domainInradius hΩ_ne hs_lt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_innerParallelSet hΩ_open s).mem_nhds hx₀)
    have hP_ball_pos : 0 < TauCeti.perimeter volume ⊤ (Metric.ball x₀ r) := by
      rw [TauCeti.perimeter_ball hr]
      have hd : 0 < finrank ℝ E := Module.finrank_pos
      exact ENNReal.mul_pos (ENNReal.mul_pos (Nat.cast_ne_zero.mpr hd.ne')
        (ENNReal.ofReal_pos.mpr (pow_pos hr (finrank ℝ E - 1))).ne').ne'
        (measure_ball_pos volume 0 one_pos).ne'
    have hle_P : TauCeti.perimeter volume ⊤ (Metric.ball x₀ r) ≤
        TauCeti.perimeter volume ⊤ (innerParallelSet Ω s) :=
      (convex_ball x₀ r).perimeter_le_of_subset hball
        (isOpen_innerParallelSet hΩ_open s).measurableSet.nullMeasurableSet
        (hΩ_bdd.subset (innerParallelSet_subset Ω s)).measure_lt_top.ne
    have hlt_top : TauCeti.perimeter volume ⊤ (innerParallelSet Ω s) < ∞ :=
      (perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd s).trans_lt
        (hΩ.perimeter_lt_top hΩ_bdd)
    exact ENNReal.toReal_pos (hP_ball_pos.trans_le hle_P).ne' hlt_top.ne
  have hP_meas : Measurable fun s : ℝ ↦
      (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal :=
    (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).measurable.ennreal_toReal
  have hint_pos : 0 < ∫ s in a..b,
      (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    have hI_int : IntegrableOn
        (fun s ↦ (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal) (Ioo a b) volume := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top hP_meas.aestronglyMeasurable
        (TauCeti.perimeter volume ⊤ Ω).toReal (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono (hΩ.perimeter_lt_top hΩ_bdd).ne
        (perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd u)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hI_int]
    have hsub_supp : Ioo a b ⊆ Function.support
        (fun s ↦ (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal) ∩ Ioo a b :=
      fun s hs ↦ ⟨ne_of_gt (hP_pos s hs), hs⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub_supp)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  linarith

/-- **Lower Fenchel--Bonnesen inequality**: for any bounded open convex set `Ω ⊆ E` with
`Ωᶜ.Nonempty`,
`volume.real Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal * TauCeti.PDE.domainInradius Ω`. -/
theorem volumeReal_le_perimeter_toReal_mul_domainInradius
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) :
    volume.real Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal * TauCeti.PDE.domainInradius Ω := by
  have hR : 0 ≤ TauCeti.PDE.domainInradius Ω := TauCeti.PDE.domainInradius_nonneg Ω
  have hsub := innerParallelVolume_eq_intervalIntegral_perimeter hΩ hΩ_open hΩ_bdd hΩc le_rfl hR
  rw [innerParallelVolume_zero hΩ_open hΩc] at hsub
  have hint_P := intervalIntegrable_perimeter_innerParallelSet hΩ hΩ_open hΩ_bdd hR
  have hle : ∫ s in (0 : ℝ)..TauCeti.PDE.domainInradius Ω,
      (TauCeti.perimeter volume ⊤ (innerParallelSet Ω s)).toReal ≤
      ∫ _ in (0 : ℝ)..TauCeti.PDE.domainInradius Ω, (TauCeti.perimeter volume ⊤ Ω).toReal :=
    intervalIntegral.integral_mono_on hR hint_P intervalIntegrable_const fun s _ ↦
      ENNReal.toReal_mono (hΩ.perimeter_lt_top hΩ_bdd).ne
        (perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd s)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hle
  linarith

/-- **Pólya volume pushforward**: for any bounded open convex set `Ω ⊆ E` with `Ωᶜ.Nonempty`
and `R = TauCeti.PDE.domainInradius Ω`, pushing forward
`(volume.restrict (Ioo 0 R)).withDensity (P(Ω_t))` under `t ↦ innerParallelVolume Ω t` yields
`volume.restrict (Ioo 0 (volume.real Ω))`. -/
theorem map_innerParallelVolume_withDensity_perimeter
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) :
    ((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))).map
        (innerParallelVolume Ω) =
      volume.restrict (Ioo (0 : ℝ) (volume.real Ω)) := by
  set R := TauCeti.PDE.domainInradius Ω
  set V₀ := volume.real Ω
  set P : ℝ → ℝ≥0∞ := fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)
  set ν : Measure ℝ := (volume.restrict (Ioo 0 R)).withDensity P
  have hP_meas : Measurable P := (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).measurable
  have hμ_cont : Continuous (innerParallelVolume Ω) :=
    continuous_innerParallelVolume hΩ hΩ_open hΩ_bdd hΩc
  have hν_total : ν univ = ENNReal.ofReal V₀ := by
    have hco := setLIntegral_comp_boundaryDist_eq_setLIntegral_perimeter hΩ hΩ_open hΩ_bdd hΩc
      (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ≥0∞)).aemeasurable
    simp only [one_mul, setLIntegral_const] at hco
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hco,
      ← ofReal_measureReal hΩ_bdd.measure_lt_top.ne]
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp [V₀, R, ν]
  have hnt : Nontrivial E := by
    obtain ⟨x, hx⟩ := hΩ_ne
    obtain ⟨y, hy⟩ := hΩc
    exact ⟨⟨x, y, fun h ↦ hy (h ▸ hx)⟩⟩
  have hR_pos : 0 < R := TauCeti.PDE.domainInradius_pos hΩ_open hΩ_ne hΩ_bdd
  have hV₀_pos : 0 < V₀ := by
    dsimp [V₀]
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume
      (hΩ_ne.mono hΩ_open.interior_eq.symm.subset)).ne' hΩ_bdd.measure_lt_top.ne
  have hμ_strict := strictAntiOn_innerParallelVolume hΩ hΩ_open hΩ_ne hΩ_bdd hΩc
  have hμ_0 : innerParallelVolume Ω 0 = V₀ := innerParallelVolume_zero hΩ_open hΩc
  have hμ_R : innerParallelVolume Ω R = 0 :=
    innerParallelVolume_eq_zero_of_domainInradius_le hΩ_bdd le_rfl
  have hμ_Ioo : ∀ t ∈ Ioo (0 : ℝ) R, innerParallelVolume Ω t ∈ Ioo 0 V₀ := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · have hgt := hμ_strict ⟨ht.1.le, ht.2.le⟩ ⟨hR_pos.le, le_rfl⟩ ht.2
      rwa [hμ_R] at hgt
    · have hlt := hμ_strict ⟨le_rfl, hR_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
      rwa [hμ_0] at hlt
  have heq_Ioi (u : ℝ) : (ν.map (innerParallelVolume Ω)) (Ioi u) =
      (volume.restrict (Ioo 0 V₀)) (Ioi u) := by
    rw [Measure.map_apply hμ_cont.measurable measurableSet_Ioi,
      Measure.restrict_apply measurableSet_Ioi]
    rcases le_or_gt u 0 with hu0 | hu0
    · have hpre : Ioo (0 : ℝ) R ⊆ innerParallelVolume Ω ⁻¹' Ioi u := fun t ht ↦
        hu0.trans_lt (hμ_Ioo t ht).1
      have hinter_r : Ioi u ∩ Ioo 0 V₀ = Ioo 0 V₀ := inter_eq_right.mpr fun x hx ↦ hu0.trans_lt hx.1
      have hν_eq : ν (innerParallelVolume Ω ⁻¹' Ioi u) = ν univ := by
        rw [withDensity_apply _ (hμ_cont.measurable measurableSet_Ioi),
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          Measure.restrict_restrict (hμ_cont.measurable measurableSet_Ioi),
          inter_eq_right.mpr hpre]
      rw [hν_eq, hν_total, hinter_r, Real.volume_Ioo, sub_zero]
    · rcases le_or_gt V₀ u with huV | huV
      · have hdisj : Disjoint (Ioo (0 : ℝ) R) (innerParallelVolume Ω ⁻¹' Ioi u) :=
          Set.disjoint_left.mpr fun t ht htu ↦ not_lt_of_ge huV ((hμ_Ioo t ht).2.trans' htu)
        have hinter_l : innerParallelVolume Ω ⁻¹' Ioi u ∩ Ioo 0 R = ∅ := hdisj.symm.inter_eq
        have hinter_r : Ioi u ∩ Ioo 0 V₀ = ∅ := by
          ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo, mem_empty_iff_false, iff_false]
          rintro ⟨h1, _, h3⟩; linarith
        rw [withDensity_apply _ (hμ_cont.measurable measurableSet_Ioi),
          Measure.restrict_restrict (hμ_cont.measurable measurableSet_Ioi), hinter_l,
          Measure.restrict_empty, lintegral_zero_measure, hinter_r, measure_empty]
      · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' hR_pos.le hμ_cont.continuousOn
          ⟨by linarith [hμ_R], by linarith [hμ_0]⟩
        have ht₀_Ioo : t₀ ∈ Ioo 0 R := by
          refine ⟨lt_of_le_of_ne ht₀_mem.1 ?_, lt_of_le_of_ne ht₀_mem.2 ?_⟩
          · rintro rfl; linarith
          · rintro rfl; linarith
        have hinter_l : innerParallelVolume Ω ⁻¹' Ioi u ∩ Ioo 0 R = Ioo 0 t₀ := by
          ext t
          simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
          constructor
          · rintro ⟨htu, ht0, htR⟩
            refine ⟨ht0, ?_⟩
            by_contra hle
            push Not at hle
            have hanti := hμ_strict.antitoneOn ⟨ht₀_mem.1, ht₀_mem.2⟩ ⟨ht0.le, htR.le⟩ hle
            linarith
          · rintro ⟨ht0, htt₀⟩
            have htR : t < R := htt₀.trans ht₀_Ioo.2
            have hlt := hμ_strict ⟨ht0.le, htR.le⟩ ht₀_mem htt₀
            exact ⟨by linarith, ht0, htR⟩
        have hinter_r : Ioi u ∩ Ioo 0 V₀ = Ioo u V₀ := by
          ext x
          simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hu0.trans h1, h3⟩⟩
        have hIoo_val : ∫⁻ s in Ioo 0 t₀, P s ∂volume = ENNReal.ofReal (V₀ - u) := by
          have hP_lt : ∀ᵐ s ∂volume.restrict (Ioo 0 t₀), P s < ∞ :=
            Eventually.of_forall fun s ↦
              (perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd s).trans_lt
                (hΩ.perimeter_lt_top hΩ_bdd)
          have hlt_top_t₀ : ∫⁻ s in Ioo 0 t₀, P s ∂volume ≠ ∞ := by
            refine ne_top_of_le_ne_top (b := ENNReal.ofReal V₀) ENNReal.ofReal_ne_top ?_
            rw [← hν_total, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            exact lintegral_mono_set (Ioo_subset_Ioo_right ht₀_Ioo.2.le)
          have hint_real : ∫⁻ s in Ioo 0 t₀, P s ∂volume =
              ENNReal.ofReal (∫ s in (0 : ℝ)..t₀, (P s).toReal) := by
            rw [intervalIntegral.integral_of_le ht₀_Ioo.1.le, integral_Ioc_eq_integral_Ioo,
              integral_toReal hP_meas.aemeasurable hP_lt, ENNReal.ofReal_toReal hlt_top_t₀]
          have hsub_t₀ := innerParallelVolume_sub_eq_intervalIntegral_perimeter hΩ hΩ_open hΩ_bdd
            hΩc le_rfl ht₀_Ioo.1.le ht₀_Ioo.2.le
          rw [hμ_0, ht₀_eq] at hsub_t₀
          rw [← hsub_t₀] at hint_real
          exact hint_real
        rw [withDensity_apply _ (hμ_cont.measurable measurableSet_Ioi),
          Measure.restrict_restrict (hμ_cont.measurable measurableSet_Ioi), hinter_l, hIoo_val,
          hinter_r, Real.volume_Ioo]
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range (Ioi : ℝ → Set ℝ))
    (fun n : ℕ ↦ Ioi (-(n : ℝ))) (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ))
    (fun s ⟨a, ha⟩ t ⟨b, hb⟩ _ ↦ ⟨max a b, by subst ha hb; exact Ioi_inter_Ioi.symm⟩)
    (iUnion_eq_univ_iff.mpr fun x ↦ let ⟨n, hn⟩ := exists_nat_gt (-x); ⟨n, by simp; linarith⟩)
    (fun n ↦ ⟨-(n : ℝ), rfl⟩) (fun n ↦ ?_) (fun s ⟨u, hu⟩ ↦ hu ▸ heq_Ioi u)
  rw [Measure.map_apply hμ_cont.measurable measurableSet_Ioi]
  exact ne_top_of_le_ne_top (hν_total ▸ ENNReal.ofReal_ne_top) (measure_mono (subset_univ _))

/-- **Pólya volume pushforward (`∫⁻` version)**: for any bounded open convex set `Ω ⊆ E` with
`Ωᶜ.Nonempty`, `R = TauCeti.PDE.domainInradius Ω`, and any `φ : ℝ → ℝ≥0∞` that is `AEMeasurable`
on `volume.restrict (Ioo 0 (volume.real Ω))`,
`∫⁻ t in Ioo 0 R, φ (innerParallelVolume Ω t) * P(innerParallelSet Ω t)` equals
`∫⁻ u in Ioo 0 (volume.real Ω), φ u`. -/
theorem setLIntegral_innerParallelVolume_mul_perimeter
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {φ : ℝ → ℝ≥0∞}
    (hφ : AEMeasurable φ (volume.restrict (Ioo (0 : ℝ) (volume.real Ω)))) :
    ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
        φ (innerParallelVolume Ω t) * TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) =
      ∫⁻ u in Ioo (0 : ℝ) (volume.real Ω), φ u := by
  have hP_meas : Measurable fun t : ℝ ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) :=
    (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).measurable
  have hμ_cont : Continuous (innerParallelVolume Ω) :=
    continuous_innerParallelVolume hΩ hΩ_open hΩ_bdd hΩc
  have hφ_map : AEMeasurable φ
      (((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))).map
        (innerParallelVolume Ω)) := by
    rwa [map_innerParallelVolume_withDensity_perimeter hΩ hΩ_open hΩ_bdd hΩc]
  have hφ_wd : AEMeasurable (φ ∘ innerParallelVolume Ω)
      ((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))) :=
    hφ_map.comp_measurable hμ_cont.measurable
  calc ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
        φ (innerParallelVolume Ω t) * TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)
      = ∫⁻ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
          TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) *
            (φ ∘ innerParallelVolume Ω) t := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        dsimp
        rw [mul_comm]
    _ = ∫⁻ a, (φ ∘ innerParallelVolume Ω) a ∂
          ((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
            (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))) :=
        (lintegral_withDensity_eq_lintegral_mul₀' hP_meas.aemeasurable hφ_wd).symm
    _ = ∫⁻ u, φ u ∂
          (((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
            (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))).map
            (innerParallelVolume Ω)) :=
        (lintegral_map' hφ_map hμ_cont.measurable.aemeasurable).symm
    _ = ∫⁻ u in Ioo (0 : ℝ) (volume.real Ω), φ u := by
        rw [map_innerParallelVolume_withDensity_perimeter hΩ hΩ_open hΩ_bdd hΩc]

/-- **Pólya volume pushforward (Bochner `intervalIntegral` version)**: for any bounded open convex
set `Ω ⊆ E` with `Ωᶜ.Nonempty`, `R = TauCeti.PDE.domainInradius Ω`, and `φ : ℝ → ℝ` integrable on
`Ioo 0 (volume.real Ω)`,
`∫ t in 0..R, φ (innerParallelVolume Ω t) * (P(innerParallelSet Ω t)).toReal` equals
`∫ u in 0..volume.real Ω, φ u`. -/
theorem intervalIntegral_innerParallelVolume_mul_perimeter
    {Ω : Set E} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioo (0 : ℝ) (volume.real Ω)) volume) :
    ∫ t in (0 : ℝ)..TauCeti.PDE.domainInradius Ω,
        φ (innerParallelVolume Ω t) *
          (TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)).toReal =
      ∫ u in (0 : ℝ)..volume.real Ω, φ u := by
  have hP_meas : Measurable fun t : ℝ ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) :=
    (perimeter_innerParallelSet_anti hΩ hΩ_open hΩ_bdd).measurable
  have hμ_cont : Continuous (innerParallelVolume Ω) :=
    continuous_innerParallelVolume hΩ hΩ_open hΩ_bdd hΩc
  have hP_lt : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω)),
      TauCeti.perimeter volume ⊤ (innerParallelSet Ω t) < ∞ :=
    Eventually.of_forall fun t ↦
      (perimeter_innerParallelSet_le hΩ hΩ_open hΩ_bdd t).trans_lt (hΩ.perimeter_lt_top hΩ_bdd)
  have hφ_map : Integrable φ
      (((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
        (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))).map
        (innerParallelVolume Ω)) := by
    rwa [map_innerParallelVolume_withDensity_perimeter hΩ hΩ_open hΩ_bdd hΩc]
  calc ∫ t in (0 : ℝ)..TauCeti.PDE.domainInradius Ω,
        φ (innerParallelVolume Ω t) *
          (TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)).toReal
      = ∫ t in Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω),
          (TauCeti.perimeter volume ⊤ (innerParallelSet Ω t)).toReal •
            φ (innerParallelVolume Ω t) := by
        rw [intervalIntegral.integral_of_le (TauCeti.PDE.domainInradius_nonneg Ω),
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [smul_eq_mul, mul_comm]
    _ = ∫ t, φ (innerParallelVolume Ω t) ∂
          ((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
            (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))) :=
        (integral_withDensity_eq_integral_toReal_smul hP_meas hP_lt
          (fun t ↦ φ (innerParallelVolume Ω t))).symm
    _ = ∫ u, φ u ∂
          (((volume.restrict (Ioo (0 : ℝ) (TauCeti.PDE.domainInradius Ω))).withDensity
            (fun t ↦ TauCeti.perimeter volume ⊤ (innerParallelSet Ω t))).map
            (innerParallelVolume Ω)) :=
        (integral_map hμ_cont.measurable.aemeasurable hφ_map.aestronglyMeasurable).symm
    _ = ∫ u in (0 : ℝ)..volume.real Ω, φ u := by
        rw [map_innerParallelVolume_withDensity_perimeter hΩ hΩ_open hΩ_bdd hΩc,
          intervalIntegral.integral_of_le measureReal_nonneg, integral_Ioc_eq_integral_Ioo]

end InnerParallelVolumeAndPolya

section Witnesses

private lemma norm_sq_finTwo_eq' (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_finTwo_eq' (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma volume_real_unitBall_finTwo :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  simp

/-- **Positive witness on the planar open unit disk** `B = ball (0 : ℝ²) 1`:
`TauCeti.PDE.domainInradius B = 1`, `innerParallelSet B t = ball 0 (1 - t)` for `0 ≤ t < 1`,
`innerParallelVolume B t = π * (1 - t)^2` for `0 ≤ t ≤ 1`,
`π * K.minimalWidth = P(K).toReal` (exact Cauchy equality for `K = closedBall 0 1`), and
`volume.real B = π ≤ (2 * π) * 1 = P(B).toReal * TauCeti.PDE.domainInradius B`. -/
theorem unitDisk_innerParallel_and_cauchy_witness :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := ConvexBody.closedBall 0 1 zero_le_one
    TauCeti.PDE.domainInradius B = 1 ∧
    (∀ t ∈ Ico (0 : ℝ) 1, innerParallelSet B t = Metric.ball 0 (1 - t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, innerParallelVolume B t = Real.pi * (1 - t) ^ 2) ∧
    Real.pi * K.minimalWidth =
      (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal ∧
    volume.real B ≤ (TauCeti.perimeter volume ⊤ B).toReal * TauCeti.PDE.domainInradius B := by
  intro B K
  have hR : TauCeti.PDE.domainInradius B = 1 :=
    TauCeti.PDE.domainInradius_unitBall
  have hslice : ∀ t ∈ Ico (0 : ℝ) 1, innerParallelSet B t = Metric.ball 0 (1 - t) := by
    intro t ⟨ht0, ht1⟩
    ext x
    simp only [mem_innerParallelSet, Metric.mem_ball, B]
    constructor
    · rintro ⟨hx, hlt⟩
      rw [Metric.boundaryDist_ball 0 hx] at hlt
      linarith
    · intro hlt
      have hx : dist x (0 : EuclideanSpace ℝ (Fin 2)) < 1 := by linarith
      refine ⟨hx, ?_⟩
      rw [Metric.boundaryDist_ball 0 hx]
      linarith
  have hvol : ∀ t ∈ Icc (0 : ℝ) 1, innerParallelVolume B t = Real.pi * (1 - t) ^ 2 := by
    intro t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · rw [innerParallelVolume_eq_zero_of_domainInradius_le isBounded_ball hR.le]
      ring
    · rw [innerParallelVolume_def, hslice t ⟨ht0, ht1'⟩, measureReal_def,
        Measure.addHaar_ball_of_pos volume 0 (sub_pos.mpr ht1'), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (sub_pos.mpr ht1').le _),
        finrank_euclideanSpace_fin, ← measureReal_def, volume_real_unitBall_finTwo, mul_comm]
  have hK_eq : Real.pi * K.minimalWidth =
      (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    have hmw : K.minimalWidth = 2 := by rw [ConvexBody.minimalWidth_closedBall]; norm_num
    have hPK : (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal =
        2 * Real.pi := by
      rw [ConvexBody.coe_closedBall, TauCeti.perimeter_closedBall one_pos, one_pow,
        ENNReal.ofReal_one, mul_one, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        finrank_euclideanSpace_fin, ← measureReal_def, volume_real_unitBall_finTwo]
      norm_num
    rw [hmw, hPK]
    ring
  have hBc : Bᶜ.Nonempty := ⟨WithLp.toLp 2 ![2, 0], fun h ↦ by
    have hlt := mem_ball_zero_iff.mp h
    have hnorm : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      have hsq : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
        rw [norm_sq_finTwo_eq']
        norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))]
    linarith⟩
  exact ⟨hR, hslice, hvol, hK_eq,
    volumeReal_le_perimeter_toReal_mul_domainInradius (convex_ball 0 1) isOpen_ball
      isBounded_ball hBc⟩

private def prodToFinTwoIso : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.fst, p.snd]
  invFun x := WithLp.toLp 2 (x 0, x 1)
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    apply (WithLp.equiv 2 (ℝ × ℝ)).injective
    ext <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' p := by
    have hsq : ‖WithLp.toLp 2 ![p.fst, p.snd]‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_finTwo_eq', WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    dsimp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![p.fst, p.snd]), norm_nonneg p]

/-- **Sharpness witness on thinning open rectangles** `R_a = (0, 1) × (0, a)` (`0 < a ≤ 1`) in
`EuclideanSpace ℝ (Fin 2)`:
- `volume.real (R_a) = a` and `P(R_a).toReal = 2 * (1 + a)`;
- `TauCeti.PDE.domainInradius (R_a) = a / 2` and `K_a.minimalWidth = a`
  (for the closure body `K_a = closure R_a`);
- strict inequality `π * K_a.minimalWidth < P(R_a).toReal`;
- asymptotic sharpness
  `volume.real (R_a) / (P(R_a).toReal * TauCeti.PDE.domainInradius (R_a)) → 1` as `a → 0⁺`. -/
theorem thinRectangle_sharpness_witness :
    let R : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun a ↦ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 a}
    (∀ a ∈ Ioc (0 : ℝ) 1,
      Convex ℝ (R a) ∧ IsOpen (R a) ∧ (R a).Nonempty ∧ Bornology.IsBounded (R a) ∧
      volume.real (R a) = a ∧
      (TauCeti.perimeter volume ⊤ (R a)).toReal = 2 * (1 + a) ∧
      TauCeti.PDE.domainInradius (R a) = a / 2 ∧
      ∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
        (K : Set (EuclideanSpace ℝ (Fin 2))) = closure (R a) ∧
        K.minimalWidth = a ∧
        Real.pi * K.minimalWidth < (TauCeti.perimeter volume ⊤ (R a)).toReal) ∧
    Tendsto (fun a : ℝ ↦ volume.real (R a) / ((TauCeti.perimeter volume ⊤ (R a)).toReal *
        TauCeti.PDE.domainInradius (R a))) (𝓝[>] 0) (𝓝 1) := by
  intro R
  have hprod_eq (a : ℝ) :
      R a = prodToFinTwoIso '' (WithLp.toLp 2 '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) a)) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 (x 0, x 1), ⟨(x 0, x 1), ⟨hx.1, hx.2⟩, rfl⟩, ?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      exact ⟨hu, hv⟩
  have hprops : ∀ a ∈ Ioc (0 : ℝ) 1,
      Convex ℝ (R a) ∧ IsOpen (R a) ∧ (R a).Nonempty ∧ Bornology.IsBounded (R a) ∧
      volume.real (R a) = a ∧
      (TauCeti.perimeter volume ⊤ (R a)).toReal = 2 * (1 + a) ∧
      TauCeti.PDE.domainInradius (R a) = a / 2 ∧
      ∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
        (K : Set (EuclideanSpace ℝ (Fin 2))) = closure (R a) ∧
        K.minimalWidth = a ∧
        Real.pi * K.minimalWidth < (TauCeti.perimeter volume ⊤ (R a)).toReal := by
    intro a ⟨ha0, ha1⟩
    have hconv_prod : Convex ℝ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) a) :=
      (convex_Ioo 0 1).prod (convex_Ioo 0 a)
    have hconv_R : Convex ℝ (R a) := by
      rw [hprod_eq a]
      exact (hconv_prod.linear_image (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toLinearMap
        ).linear_image prodToFinTwoIso.toLinearMap
    have hopen_R : IsOpen (R a) := by
      have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous
      have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
        (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)
    have hne_R : (R a).Nonempty := by
      refine ⟨WithLp.toLp 2 ![1 / 2, a / 2], ?_⟩
      simp only [R, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨half_pos ha0, by linarith⟩⟩
    have hbdd_R : Bornology.IsBounded (R a) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩
      have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [norm_sq_finTwo_eq']
        have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
        have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
        have hx0' : x 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx0]
        have hx1' : x 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1]
        nlinarith
      nlinarith [norm_nonneg x]
    have hvol_R : volume.real (R a) = a := by
      have hmp₁ := prodToFinTwoIso.symm.measurePreserving
      have hpre₁ : prodToFinTwoIso '' (WithLp.toLp 2 '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) a)) =
          prodToFinTwoIso.symm ⁻¹' (WithLp.toLp 2 '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) a)) :=
        prodToFinTwoIso.image_eq_preimage_symm _
      have hmp₂ : MeasurePreserving (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ))
          (volume.prod volume) volume := WithLp.volume_preserving_toLp ℝ ℝ
      have hemb₂ : MeasurableEmbedding (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding
      have hvol_eq : volume (R a) = ENNReal.ofReal a := by
        have hm_img : MeasurableSet (WithLp.toLp 2 '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) a)) :=
          hemb₂.measurableSet_image.mpr (measurableSet_Ioo.prod measurableSet_Ioo)
        have hpre₂ : (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) ⁻¹'
            (WithLp.toLp 2 '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) a)) =
            Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) a :=
          preimage_image_eq _ (WithLp.equiv 2 (ℝ × ℝ)).symm.injective
        rw [hprod_eq a, hpre₁, hmp₁.measure_preimage hm_img.nullMeasurableSet,
          ← hmp₂.measure_preimage hm_img.nullMeasurableSet, hpre₂, Measure.prod_prod,
          Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero, ENNReal.ofReal_one, one_mul]
      rw [measureReal_def, hvol_eq, ENNReal.toReal_ofReal ha0.le]
    have hper_R : (TauCeti.perimeter volume ⊤ (R a)).toReal = 2 * (1 + a) := by
      rw [hprod_eq a, prodToFinTwoIso.perimeter_image
        (V := (⊤ : TopologicalSpace.Opens (WithLp 2 (ℝ × ℝ))))
        prodToFinTwoIso.measurePreserving (mapsTo_univ _ _) (mapsTo_univ _ _)]
      have hP1 : TauCeti.perimeter volume ⊤ (Ioo (0 : ℝ) 1) = 2 := by
        have heq : Ioo (0 : ℝ) 1 = Metric.ball ((1 / 2 : ℝ)) (1 / 2) := by
          ext t
          simp only [Real.ball_eq_Ioo, mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [heq, TauCeti.perimeter_ball (by norm_num), Module.finrank_self, Real.volume_ball]
        norm_num
      have hPa : TauCeti.perimeter volume ⊤ (Ioo (0 : ℝ) a) = 2 := by
        have heq : Ioo (0 : ℝ) a = Metric.ball (a / 2) (a / 2) := by
          ext t
          simp only [Real.ball_eq_Ioo, mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        have ha2 : 0 < a / 2 := half_pos ha0
        rw [heq, TauCeti.perimeter_ball ha2, Module.finrank_self, Real.volume_ball]
        norm_num
      have hV1 : volume (Ioo (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioo]; norm_num
      have hVa : volume (Ioo (0 : ℝ) a) = ENNReal.ofReal a := by rw [Real.volume_Ioo, sub_zero]
      rw [MeasureTheory.perimeter_prod isOpen_Ioo isOpen_Ioo (by rw [hV1]; simp)
          (by rw [hVa]; exact ENNReal.ofReal_ne_top),
        hP1, hPa, hV1, hVa, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
          (by simp), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0.le]
      norm_num
      ring
    have hR_eq : TauCeti.PDE.domainInradius (R a) = a / 2 := by
      refine le_antisymm ?_ ?_
      · rw [TauCeti.PDE.domainInradius_def]
        refine csSup_le (hne_R.image _) fun _ ⟨x, hx, hrx⟩ ↦ hrx ▸ ?_
        have hp₀ : WithLp.toLp 2 ![x 0, 0] ∉ R a := fun h ↦ lt_irrefl 0 h.2.1
        have hp₁ : WithLp.toLp 2 ![x 0, a] ∉ R a := fun h ↦ lt_irrefl a h.2.2
        have hd₀ : dist x (WithLp.toLp 2 ![x 0, 0]) = x 1 := by
          rw [dist_eq_norm]
          have hsq : ‖x - WithLp.toLp 2 ![x 0, 0]‖ ^ 2 = x 1 ^ 2 := by
            rw [norm_sq_finTwo_eq']
            simp [sub_self]
          have habs := Real.sqrt_sq (norm_nonneg (x - WithLp.toLp 2 ![x 0, 0]))
          rw [← habs, hsq, Real.sqrt_sq hx.2.1.le]
        have hd₁ : dist x (WithLp.toLp 2 ![x 0, a]) = a - x 1 := by
          rw [dist_eq_norm]
          have hsq : ‖x - WithLp.toLp 2 ![x 0, a]‖ ^ 2 = (a - x 1) ^ 2 := by
            rw [norm_sq_finTwo_eq']
            simp [sub_self]
            ring
          have habs := Real.sqrt_sq (norm_nonneg (x - WithLp.toLp 2 ![x 0, a]))
          rw [← habs, hsq, Real.sqrt_sq (sub_pos.mpr hx.2.2).le]
        linarith [Metric.boundaryDist_le_dist_of_notMem hp₀ (x := x),
          Metric.boundaryDist_le_dist_of_notMem hp₁ (x := x)]
      · let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, a / 2]
        have hc : c ∈ R a := by
          simp only [R, mem_ofPred_eq, c, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
          exact ⟨⟨by norm_num, by norm_num⟩, ⟨half_pos ha0, by linarith⟩⟩
        have hnot : (R a)ᶜ.Nonempty := ⟨0, fun h ↦ lt_irrefl 0 h.1.1⟩
        have hle : a / 2 ≤ Metric.boundaryDist (R a) c := by
          rw [Metric.boundaryDist_def, Metric.le_infDist hnot]
          intro y hy
          by_contra hlt
          push Not at hlt
          have hy0 : |y 0 - 1 / 2| < 1 / 2 := by
            have h1 : |y 0 - 1 / 2| ≤ dist c y := by
              have hle' : |(c - y) 0| ≤ ‖c - y‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (c - y) 0
              have h0 : (c - y) 0 = 1 / 2 - y 0 := rfl
              rw [h0, abs_sub_comm] at hle'
              exact hle'.trans_eq (dist_eq_norm c y).symm
            linarith
          have hy1 : |y 1 - a / 2| < a / 2 := by
            have h1 : |y 1 - a / 2| ≤ dist c y := by
              have hle' : |(c - y) 1| ≤ ‖c - y‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (c - y) 1
              have h1' : (c - y) 1 = a / 2 - y 1 := rfl
              rw [h1', abs_sub_comm] at hle'
              exact hle'.trans_eq (dist_eq_norm c y).symm
            linarith
          rw [abs_lt] at hy0 hy1
          exact hy ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        exact hle.trans (TauCeti.PDE.boundaryDist_le_domainInradius hbdd_R hc)
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      ⟨closure (R a), hconv_R.closure, hbdd_R.isCompact_closure, hne_R.closure⟩
    have hK_eq : (K : Set (EuclideanSpace ℝ (Fin 2))) =
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 a} := by
      let S : Set (EuclideanSpace ℝ (Fin 2)) :=
        {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 a}
      have hS_closed : IsClosed S :=
        (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
          (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
      refine Subset.antisymm (closure_minimal (fun x hx ↦ ⟨Ioo_subset_Icc_self hx.1,
        Ioo_subset_Icc_self hx.2⟩) hS_closed) ?_
      intro x ⟨hx0, hx1⟩
      change x ∈ closure (R a)
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 4) (min (1 / 4) (a / 4))
      have hδ : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
      have hδ1 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hδa : δ ≤ a / 4 := (min_le_right _ _).trans (min_le_right _ _)
      let z0 : ℝ := if x 0 ≤ 1 / 2 then x 0 + δ else x 0 - δ
      let z1 : ℝ := if x 1 ≤ a / 2 then x 1 + δ else x 1 - δ
      let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z0, z1]
      have hz0 : z 0 ∈ Ioo (0 : ℝ) 1 := by
        change z0 ∈ Ioo 0 1
        dsimp [z0]
        split_ifs <;> refine ⟨?_, ?_⟩ <;> linarith [hx0.1, hx0.2]
      have hz1 : z 1 ∈ Ioo (0 : ℝ) a := by
        change z1 ∈ Ioo 0 a
        dsimp [z1]
        split_ifs <;> refine ⟨?_, ?_⟩ <;> linarith [hx1.1, hx1.2]
      refine ⟨z, ⟨hz0, hz1⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff0 : |x 0 - z0| = δ := by
        dsimp [z0]
        split_ifs <;> simp [abs_of_pos hδ]
      have hdiff1 : |x 1 - z1| = δ := by
        dsimp [z1]
        split_ifs <;> simp [abs_of_pos hδ]
      have hsq : ‖x - z‖ ^ 2 = 2 * δ ^ 2 := by
        rw [norm_sq_finTwo_eq']
        have h0 : (x - z) 0 = x 0 - z0 := rfl
        have h1 : (x - z) 1 = x 1 - z1 := rfl
        rw [h0, h1, ← sq_abs (x 0 - z0), ← sq_abs (x 1 - z1), hdiff0, hdiff1]
        ring
      have hle_d : ‖x - z‖ < ε := by
        have hδ_le : δ ≤ ε / 4 := min_le_left _ _
        have hlt : 2 * δ ^ 2 < ε ^ 2 := by nlinarith
        nlinarith [norm_nonneg (x - z)]
      exact hle_d
    have hmw_K : K.minimalWidth = a := by
      have he₁ : ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp [PiLp.norm_single]
      have hupper : K.minimalWidth ≤ a := by
        refine (ConvexBody.minimalWidth_le_innerWidth K he₁).trans ?_
        rw [ConvexBody.innerWidth_def]
        have h1 : K.innerSupportFun (EuclideanSpace.single 1 1) ≤ a := by
          refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
          change x ∈ (K : Set _) at hx
          rw [hK_eq] at hx
          have : ⟪x, EuclideanSpace.single 1 1⟫ = x 1 := by
            rw [inner_finTwo_eq']
            simp
          rw [this]
          exact hx.2.2
        have h2 : K.innerSupportFun (-EuclideanSpace.single 1 1) ≤ 0 := by
          refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
          change x ∈ (K : Set _) at hx
          rw [hK_eq] at hx
          have : ⟪x, -EuclideanSpace.single 1 1⟫ = -x 1 := by
            rw [inner_neg_right, inner_finTwo_eq']
            simp
          rw [this]
          linarith [hx.2.1]
        linarith
      have hlower : a ≤ K.minimalWidth := by
        rw [K.minimalWidth_eq_sInf_innerSupportFun]
        have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
          ⟨EuclideanSpace.single 1 1, by simp [PiLp.norm_single]⟩
        refine le_csInf (hS_ne.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
        have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          rw [← norm_sq_finTwo_eq', hu_norm, one_pow]
        let xmax : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![if 0 ≤ u 0 then 1 else 0, if 0 ≤ u 1 then a else 0]
        let xmin : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![if 0 ≤ u 0 then 0 else 1, if 0 ≤ u 1 then 0 else a]
        have hxmax : xmax ∈ K := by
          change xmax ∈ (K : Set _)
          rw [hK_eq]
          simp only [xmax, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          refine ⟨by split_ifs <;> simp, by split_ifs <;> simp [ha0.le]⟩
        have hxmin : xmin ∈ K := by
          change xmin ∈ (K : Set _)
          rw [hK_eq]
          simp only [xmin, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          refine ⟨by split_ifs <;> simp, by split_ifs <;> simp [ha0.le]⟩
        have hdiff : ⟪xmax, u⟫ + ⟪xmin, -u⟫ = |u 0| + a * |u 1| := by
          rw [inner_neg_right, inner_finTwo_eq', inner_finTwo_eq']
          change (if 0 ≤ u 0 then 1 else 0) * u 0 + (if 0 ≤ u 1 then a else 0) * u 1 -
            ((if 0 ≤ u 0 then 0 else 1) * u 0 + (if 0 ≤ u 1 then 0 else a) * u 1) = _
          by_cases h0 : 0 ≤ u 0 <;> by_cases h1 : 0 ≤ u 1 <;>
            simp [h0, h1, abs_of_nonneg, abs_of_neg, not_le.mp] <;> ring
        have hle_sum : |u 0| + a * |u 1| ≤ K.innerSupportFun u + K.innerSupportFun (-u) := by
          rw [← hdiff]
          exact add_le_add (K.inner_le_innerSupportFun u hxmax)
            (K.inner_le_innerSupportFun (-u) hxmin)
        have hge_one : 1 ≤ |u 0| + |u 1| := by
          have hsq : 1 ≤ (|u 0| + |u 1|) ^ 2 := by
            have : (|u 0| + |u 1|) ^ 2 = u 0 ^ 2 + u 1 ^ 2 + 2 * |u 0| * |u 1| := by
              rw [add_sq, sq_abs, sq_abs]
              ring
            nlinarith [abs_nonneg (u 0), abs_nonneg (u 1)]
          nlinarith [abs_nonneg (u 0), abs_nonneg (u 1)]
        have ha_le : a ≤ |u 0| + a * |u 1| := by
          calc a = a * 1 := (mul_one a).symm
            _ ≤ a * (|u 0| + |u 1|) := mul_le_mul_of_nonneg_left hge_one ha0.le
            _ = a * |u 0| + a * |u 1| := by ring
            _ ≤ 1 * |u 0| + a * |u 1| := by gcongr
            _ = |u 0| + a * |u 1| := by ring
        exact ha_le.trans hle_sum
      exact le_antisymm hupper hlower
    have hstrict : Real.pi * K.minimalWidth < (TauCeti.perimeter volume ⊤ (R a)).toReal := by
      rw [hmw_K, hper_R]
      nlinarith [Real.pi_lt_four]
    exact ⟨hconv_R, hopen_R, hne_R, hbdd_R, hvol_R, hper_R, hR_eq,
      ⟨K, rfl, hmw_K, hstrict⟩⟩
  refine ⟨hprops, ?_⟩
  have hev : (fun a : ℝ ↦ volume.real (R a) / ((TauCeti.perimeter volume ⊤ (R a)).toReal *
      TauCeti.PDE.domainInradius (R a))) =ᶠ[𝓝[>] 0] fun a : ℝ ↦ (1 + a)⁻¹ := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with a ⟨ha0, ha1⟩
    obtain ⟨_, _, _, _, hvol, hper, hR_eq, _⟩ := hprops a ⟨ha0, ha1.le⟩
    rw [hvol, hper, hR_eq]
    field_simp [ha0.ne']
  have htend : Tendsto (fun a : ℝ ↦ (1 + a)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun a : ℝ ↦ (1 + a)⁻¹) 0 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    simpa using hcont.continuousWithinAt.tendsto
  exact htend.congr' hev.symm

end Witnesses

end ConvexBoundary

end
