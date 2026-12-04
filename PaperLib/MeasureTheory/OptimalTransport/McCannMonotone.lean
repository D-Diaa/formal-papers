module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.SubgradientImage
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# McCann's Monotone Transport Without Moments and Cone-to-Cone Geometry

This module develops McCann's (1995) polar-factorization existence theorem without finite-moment
assumptions, together with the underlying monotone cone-to-cone geometry and half-space limsup
bounds on real inner product spaces:

1. **Radial truncation and weak approximation**: `MeasureTheory.radialTrunc` projects points onto
   `Metric.closedBall (0 : E) r` (`0 ≤ r`). Pushing a probability measure forward along
   `radialTrunc k` yields compactly supported, finite-moment laws converging weakly to the original
   measure (`MeasureTheory.tendsto_map_radialTrunc`) with finite quadratic transport cost
   (`MeasureTheory.transportCost_norm_sub_sq_div_two_map_radialTrunc_ne_top`).
2. **Weak-limit stability and McCann existence**: `TauCeti.IsCyclicallyMonotone.of_tendsto_support`
   shows that cyclical monotonicity on supports for continuous costs passes to weak limits. Passing
   optimal plans of radial truncations to a weak limit produces McCann's existence theorem without
   moment hypotheses (`MeasureTheory.exists_convex_lsc_gradient_hasLaw`), together with the
   convex-hull effective-domain inclusion
   `MeasureTheory.interior_convexHull_support_subset_interior_nonempty_subdifferential`.
3. **Monotone cone-to-cone geometry**: `MeasureTheory.monotoneCone` and
   `MeasureTheory.antipodalCone` encode dual angular cones of aperture `θ ∈ (0, π / 2)` around a
   unit direction `e`. Any monotone set-valued map sends `monotoneCone x e θ \ {x}` into
   `antipodalCone yx e θ` (`MeasureTheory.monotone_image_monotoneCone_diff_subset_antipodalCone`),
   extending to `monotoneCone x e θ` when single-valued at `x`.
4. **Cone-to-halfspace limsup and directional covering**:
   `MeasureTheory.tendsto_limsup_measure_antipodalCone_le` bounds the limsup of finite-measure
   antipodal cones as `θ k → 0` by the limiting half-space measure;
   `MeasureTheory.tendsto_measure_antipodalCone_of_tendsto_norm_atTop` shows antipodal cones shrink
   to null measure as `‖y k‖ → ∞`; `MeasureTheory.exists_fin_sphere_cover_monotoneCone` covers any
   finite-dimensional unit sphere by finitely many spherical caps; and
   `MeasureTheory.measure_setOf_pos_inner_pos_of_mem_interior_convexHull` and
   `MeasureTheory.measure_ball_inter_monotoneCone_pos_of_mem_support` establish positive measure of
   cones and half-spaces around support and interior-convex-hull points.
5. **Non-vacuity and sharpness witnesses on `ℝ`**: concrete witnesses including an application of
   `MeasureTheory.exists_convex_lsc_gradient_hasLaw` to `ProbabilityTheory.paretoMeasure 1 1`, which
   has infinite second moment.

## Main declarations

- `MeasureTheory.radialTrunc`, `MeasureTheory.radialTrunc_def`,
  `MeasureTheory.radialTrunc_of_norm_le`, `MeasureTheory.radialTrunc_of_lt_norm`,
  `MeasureTheory.norm_radialTrunc_le`, `MeasureTheory.radialTrunc_mem_closedBall`,
  `MeasureTheory.continuous_radialTrunc`, `MeasureTheory.measurable_radialTrunc`,
  `MeasureTheory.support_map_radialTrunc_subset_closedBall`,
  `MeasureTheory.hasFiniteMoment_map_radialTrunc`,
  `MeasureTheory.transportCost_norm_sub_sq_div_two_map_radialTrunc_ne_top`,
  `MeasureTheory.tendsto_map_radialTrunc`.
- `TauCeti.IsCyclicallyMonotone.of_tendsto_support`,
  `MeasureTheory.exists_convex_lsc_gradient_hasLaw`,
  `MeasureTheory.interior_convexHull_support_subset_interior_ne_top`,
  `MeasureTheory.interior_convexHull_support_subset_interior_nonempty_subdifferential`.
- `MeasureTheory.monotoneCone`, `MeasureTheory.monotoneCone_def`,
  `MeasureTheory.mem_monotoneCone_iff`, `MeasureTheory.self_mem_monotoneCone`,
  `MeasureTheory.isClosed_monotoneCone`,
  `MeasureTheory.antipodalCone`, `MeasureTheory.antipodalCone_def`,
  `MeasureTheory.mem_antipodalCone_iff`, `MeasureTheory.self_mem_antipodalCone`,
  `MeasureTheory.isClosed_antipodalCone`,
  `MeasureTheory.monotone_image_monotoneCone_diff_subset_antipodalCone_of_mem_Ico`,
  `MeasureTheory.monotone_image_monotoneCone_diff_subset_antipodalCone`,
  `MeasureTheory.monotone_image_monotoneCone_subset_antipodalCone`,
  `MeasureTheory.monotone_map_monotoneCone_subset_antipodalCone`.
- `MeasureTheory.tendsto_limsup_measure_antipodalCone_le`,
  `MeasureTheory.tendsto_limsup_measure_antipodalCone_const_le`,
  `MeasureTheory.tendsto_measure_antipodalCone_of_tendsto_norm_atTop`,
  `MeasureTheory.exists_fin_sphere_cover_monotoneCone`,
  `MeasureTheory.measure_setOf_pos_inner_pos_of_mem_interior_convexHull`,
  `MeasureTheory.measure_ball_inter_monotoneCone_pos_of_mem_support`,
  `MeasureTheory.measure_ball_inter_monotoneCone_pos_of_subset_support`,
  `MeasureTheory.exists_mem_ball_inter_monotoneCone_pos_of_mem_support`,
  `MeasureTheory.exists_unit_pos_inner_measure_monotoneCone_pos`,
  `MeasureTheory.measure_monotoneCone_le_measure_antipodalCone`.
- Witnesses: `MeasureTheory.radialTrunc_one_two_real`,
  `MeasureTheory.not_hasFiniteMoment_two_paretoMeasure`,
  `MeasureTheory.exists_convex_lsc_gradient_hasLaw_pareto_real`,
  `MeasureTheory.monotoneCone_real_witness`,
  `MeasureTheory.not_antipodalCone_at_center_of_setValued`,
  `MeasureTheory.measure_pos_inner_halfspace_witness_real`,
  `MeasureTheory.measure_pos_inner_halfspace_zero_boundary_real`.
-/

public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped ENNReal Topology Gradient RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Radial truncation and weak approximation -/

section RadialTrunc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial truncation of `E` onto the closed ball of radius `r` centered at `0`: points of norm at
most `r` are fixed, and points outside are radially projected to `(r / ‖x‖) • x`. -/
@[expose] def radialTrunc (r : ℝ) (x : E) : E :=
  if ‖x‖ ≤ r then x else (r / ‖x‖) • x

/-- Defining formula for `MeasureTheory.radialTrunc`. -/
theorem radialTrunc_def (r : ℝ) (x : E) :
    radialTrunc r x = if ‖x‖ ≤ r then x else (r / ‖x‖) • x := rfl

/-- On `Metric.closedBall 0 r`, `MeasureTheory.radialTrunc r` is the identity. -/
@[simp]
theorem radialTrunc_of_norm_le {r : ℝ} {x : E} (hx : ‖x‖ ≤ r) : radialTrunc r x = x := by
  rw [radialTrunc_def]
  split_ifs
  rfl

/-- Outside `Metric.closedBall 0 r`, `MeasureTheory.radialTrunc r` scales `x` by `r / ‖x‖`. -/
theorem radialTrunc_of_lt_norm {r : ℝ} {x : E} (hx : r < ‖x‖) :
    radialTrunc r x = (r / ‖x‖) • x := by
  rw [radialTrunc_def]
  split_ifs with h
  · exact absurd hx (not_lt.mpr h)
  · rfl

/-- For `0 ≤ r`, `MeasureTheory.radialTrunc r x` has norm at most `r`. -/
theorem norm_radialTrunc_le {r : ℝ} (hr : 0 ≤ r) (x : E) : ‖radialTrunc r x‖ ≤ r := by
  rw [radialTrunc_def]
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := hr.trans_lt (not_le.mp hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- For `0 ≤ r`, `MeasureTheory.radialTrunc r` maps `E` into `Metric.closedBall 0 r`. -/
theorem radialTrunc_mem_closedBall {r : ℝ} (hr : 0 ≤ r) (x : E) :
    radialTrunc r x ∈ Metric.closedBall (0 : E) r := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_radialTrunc_le hr x

/-- For `0 ≤ r`, `MeasureTheory.radialTrunc r` is continuous on `E`. -/
@[fun_prop]
theorem continuous_radialTrunc {r : ℝ} (hr : 0 ≤ r) : Continuous (radialTrunc r : E → E) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · have hzero : (radialTrunc 0 : E → E) = fun _ => 0 := by
      ext x
      rw [radialTrunc_def]
      split_ifs with hx
      · exact norm_le_zero_iff.mp hx
      · simp
    rw [hzero]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : ‖x₀‖ < r
    · refine continuousAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx₀] with x hx
      exact radialTrunc_of_norm_le hx.le
    · have hx₀ne : x₀ ≠ 0 := norm_pos_iff.mp (hrpos.trans_le (not_lt.mp hx₀))
      have hcont : ContinuousAt (fun x : E => min 1 (r / ‖x‖) • x) x₀ :=
        ((continuousAt_const.min (continuousAt_const.div continuous_norm.continuousAt
          (norm_ne_zero_iff.mpr hx₀ne))).smul continuousAt_id)
      refine hcont.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hx₀ne] with x hx
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      by_cases hxr : ‖x‖ ≤ r
      · rw [radialTrunc_of_norm_le hxr, min_eq_left ((one_le_div hxpos).mpr hxr), one_smul]
      · rw [radialTrunc_of_lt_norm (not_le.mp hxr),
          min_eq_right ((div_lt_one hxpos).mpr (not_le.mp hxr)).le]

/-- For `0 ≤ r`, `MeasureTheory.radialTrunc r` is Borel measurable. -/
@[fun_prop]
theorem measurable_radialTrunc [MeasurableSpace E] [BorelSpace E] {r : ℝ}
    (hr : 0 ≤ r) : Measurable (radialTrunc r : E → E) :=
  (continuous_radialTrunc hr).measurable

variable [MeasurableSpace E] [BorelSpace E]

/-- For `0 ≤ r`, the support of `μ.map (radialTrunc r)` lies inside `Metric.closedBall 0 r`. -/
theorem support_map_radialTrunc_subset_closedBall (μ : Measure E) {r : ℝ} (hr : 0 ≤ r) :
    (μ.map (radialTrunc r)).support ⊆ Metric.closedBall (0 : E) r := by
  refine Measure.support_subset_of_isClosed Metric.isClosed_closedBall (mem_ae_iff.2 ?_)
  rw [Measure.map_apply (measurable_radialTrunc hr) Metric.isClosed_closedBall.measurableSet.compl]
  have hpre : (radialTrunc r) ⁻¹' (Metric.closedBall (0 : E) r)ᶜ = ∅ := by
    ext x
    simp [radialTrunc_mem_closedBall hr x]
  simp [hpre]

/-- For `0 ≤ r`, a finite measure pushed forward by `radialTrunc r` has finite `p`-moment for every
exponent `p`. -/
theorem hasFiniteMoment_map_radialTrunc (μ : Measure E) [IsFiniteMeasure μ] (p : ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.HasFiniteMoment p (μ.map (radialTrunc r)) := by
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E)
    (Metric.isBounded_closedBall (x := (0 : E)) (r := r)) ?_
  exact (ae_map_iff (measurable_radialTrunc hr).aemeasurable
    Metric.isClosed_closedBall.measurableSet).2
    (.of_forall fun x => radialTrunc_mem_closedBall hr x)

/-- For `0 ≤ r` and `0 ≤ s`, the radial truncations of two probability measures have finite
quadratic transport cost. -/
theorem transportCost_norm_sub_sq_div_two_map_radialTrunc_ne_top (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    TauCeti.transportCost (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (μ.map (radialTrunc r)) (ν.map (radialTrunc s)) ≠ ∞ := by
  let μ' := μ.map (radialTrunc r)
  let ν' := ν.map (radialTrunc s)
  have hμ' : IsProbabilityMeasure μ' := inferInstance
  have hν' : IsProbabilityMeasure ν' := inferInstance
  have hbound : ∀ᵐ z ∂(μ'.prod ν'),
      ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ≤ ENNReal.ofReal ((r + s) ^ 2 / 2) := by
    have h1 : ∀ᵐ x ∂μ', x ∈ Metric.closedBall (0 : E) r :=
      (ae_map_iff (measurable_radialTrunc hr).aemeasurable
        Metric.isClosed_closedBall.measurableSet).2
        (.of_forall fun x => radialTrunc_mem_closedBall hr x)
    have h2 : ∀ᵐ y ∂ν', y ∈ Metric.closedBall (0 : E) s :=
      (ae_map_iff (measurable_radialTrunc hs).aemeasurable
        Metric.isClosed_closedBall.measurableSet).2
        (.of_forall fun y => radialTrunc_mem_closedBall hs y)
    have h1' : ∀ᵐ z : E × E ∂(μ'.prod ν'), z.1 ∈ Metric.closedBall (0 : E) r :=
      (TauCeti.isCoupling_prod μ' ν').measurePreserving_fst.quasiMeasurePreserving.ae h1
    have h2' : ∀ᵐ z : E × E ∂(μ'.prod ν'), z.2 ∈ Metric.closedBall (0 : E) s :=
      (TauCeti.isCoupling_prod μ' ν').measurePreserving_snd.quasiMeasurePreserving.ae h2
    filter_upwards [h1', h2'] with z hz1 hz2
    rw [Metric.mem_closedBall, dist_zero_right] at hz1 hz2
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    have htri : ‖z.1 - z.2‖ ≤ r + s := (norm_sub_le z.1 z.2).trans (add_le_add hz1 hz2)
    nlinarith [norm_nonneg (z.1 - z.2)]
  refine ne_top_of_le_ne_top ?_
    (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ' ν') _)
  refine ne_of_lt ((lintegral_mono_ae hbound).trans_lt ?_)
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

/-- Radial truncations `μ.map (radialTrunc k)` converge weakly to `μ` in `ProbabilityMeasure E` as
`k → ∞`. -/
theorem tendsto_map_radialTrunc (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun k : ℕ => μ.toProbabilityMeasure.map (radialTrunc (k : ℝ))) atTop
      (𝓝 μ.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint_eq (k : ℕ) :
      ∫ x, f x ∂(μ.toProbabilityMeasure.map (radialTrunc (k : ℝ)) : Measure E) =
        ∫ x, f (radialTrunc (k : ℝ) x) ∂μ := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    exact integral_map (measurable_radialTrunc (Nat.cast_nonneg k)).aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [hint_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun k => (f.continuous.comp (continuous_radialTrunc (Nat.cast_nonneg k))).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun k => .of_forall fun x => f.norm_coe_le_norm _)
    (.of_forall fun x => ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [radialTrunc_of_norm_le (hN.trans (Nat.cast_le.mpr hk))]

end RadialTrunc

/-! ### 2. Weak-limit stability of cyclical monotonicity and McCann's existence theorem -/

section WeakStabilityAndExistence

/-- **Weak-limit stability of cyclical monotonicity on supports.** If probability measures `γs` on
`X × Y` converge weakly along a nontrivial filter `l` to `γ` and their supports are eventually
`c`-cyclically monotone for a continuous cost `c`, then the support of `γ` is `c`-cyclically
monotone. -/
theorem _root_.TauCeti.IsCyclicallyMonotone.of_tendsto_support
    {ι X Y M : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace (X × Y)]
    [HasOuterApproxClosed (X × Y)] [HereditarilyLindelofSpace (X × Y)]
    [AddCommMonoid M] [LinearOrder M] [TopologicalSpace M] [OrderClosedTopology M]
    [ContinuousAdd M]
    {l : Filter ι} [l.NeBot] {γs : ι → ProbabilityMeasure (X × Y)}
    {γ : ProbabilityMeasure (X × Y)} {c : X × Y → M} (hc : Continuous c)
    (hγ : Tendsto γs l (𝓝 γ))
    (hsupp : ∀ᶠ k in l, TauCeti.IsCyclicallyMonotone c (γs k : Measure (X × Y)).support) :
    TauCeti.IsCyclicallyMonotone c (γ : Measure (X × Y)).support := by
  rw [TauCeti.isCyclicallyMonotone_iff]
  intro n x y hmem σ
  by_contra hlt
  rw [not_le] at hlt
  let F : (Fin n → X × Y) → M := fun w => ∑ i, c ((w i).1, (w (σ i)).2)
  let G : (Fin n → X × Y) → M := fun w => ∑ i, c (w i)
  have hFc : Continuous F := by fun_prop
  have hGc : Continuous G := by fun_prop
  obtain ⟨W, hW, hWF⟩ :=
    isOpen_pi_iff'.1 (isOpen_lt hFc hGc) (fun i => (x i, y i)) hlt
  have hev : ∀ i : Fin n, ∀ᶠ k in l, 0 < (γs k : Measure (X × Y)) (W i) := by
    intro i
    have hpos : 0 < (γ : Measure (X × Y)) (W i) :=
      (Measure.mem_support_iff_forall _).1 (hmem i) (W i) ((hW i).1.mem_nhds (hW i).2)
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hγ (hW i).1
    exact Filter.eventually_lt_of_lt_liminf (hpos.trans_le hlim)
  have hcomb : ∀ᶠ k in l, TauCeti.IsCyclicallyMonotone c (γs k : Measure (X × Y)).support ∧
      ∀ i : Fin n, 0 < (γs k : Measure (X × Y)) (W i) :=
    hsupp.and (Filter.eventually_all.mpr hev)
  obtain ⟨k, hk_cm, hk_pos⟩ := hcomb.exists
  have hpt : ∀ i : Fin n, ∃ p ∈ W i, p ∈ (γs k : Measure (X × Y)).support := fun i =>
    Measure.nonempty_inter_support_of_pos (hk_pos i)
  choose w hwW hw_supp using hpt
  have hw_ineq : F w < G w := hWF fun i _ => hwW i
  have hcm_k := (TauCeti.isCyclicallyMonotone_iff.1 hk_cm) n
    (fun i => (w i).1) (fun i => (w i).2) hw_supp σ
  exact (not_le_of_gt hw_ineq) hcm_k

private theorem continuous_ofReal_norm_sub_sq_div_two_local {E : Type*}
    [NormedAddCommGroup E] :
    Continuous fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) :=
  ENNReal.continuous_ofReal.comp (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)

/-- **McCann's existence theorem (1995) without moment assumptions.** Let `μ` and `ν` be
probability measures on a finite-dimensional real inner product space `E`, with `μ` absolutely
continuous with respect to an additive Haar measure `ρ`. Even without finite moments on `μ` or `ν`,
there exists a convex, lower semicontinuous function `u : E → EReal` never taking the value `⊥`
such that `u` is finite near `μ`-almost every point, `(u ·).toReal` is differentiable `μ`-almost
everywhere, and `∇ (fun x => (u x).toReal)` pushes `μ` forward to `ν`. -/
theorem exists_convex_lsc_gradient_hasLaw {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : Measure E} (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ ρ) :
    ∃ u : E → EReal, Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂μ, (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (u x').toReal) x) ∧
      HasLaw (∇ fun x => (u x).toReal) ν μ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let μs : ℕ → ProbabilityMeasure E :=
    fun k => μ.toProbabilityMeasure.map (radialTrunc (k : ℝ))
  let νs : ℕ → ProbabilityMeasure E :=
    fun k => ν.toProbabilityMeasure.map (radialTrunc (k : ℝ))
  have hμ_lim : Tendsto μs atTop (𝓝 μ.toProbabilityMeasure) := tendsto_map_radialTrunc μ
  have hν_lim : Tendsto νs atTop (𝓝 ν.toProbabilityMeasure) := tendsto_map_radialTrunc ν
  have hopt_exists : ∀ k : ℕ, ∃ γ : ProbabilityMeasure (E × E),
      TauCeti.IsOptimalCoupling (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (γ : Measure (E × E)) (μs k : Measure E) (νs k : Measure E) := by
    intro k
    obtain ⟨γ, hγ⟩ := TauCeti.exists_isOptimalCoupling (μs k : Measure E) (νs k : Measure E)
      (continuous_ofReal_norm_sub_sq_div_two_local (E := E)).lowerSemicontinuous
    exact ⟨⟨γ, hγ.toIsCoupling.isProbabilityMeasure⟩, hγ⟩
  choose γs hγs using hopt_exists
  have hcm_k : ∀ k : ℕ, TauCeti.IsCyclicallyMonotone
      (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (γs k : Measure (E × E)).support := fun k =>
    (hγs k).isCyclicallyMonotone_support (continuous_ofReal_norm_sub_sq_div_two_local (E := E))
      (transportCost_norm_sub_sq_div_two_map_radialTrunc_ne_top μ ν
        (Nat.cast_nonneg k) (Nat.cast_nonneg k))
  have hμt : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun k => (μs k : Measure E)) '' s) := by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [Set.image_univ]
    exact TauCeti.isTightMeasureSet_range_of_tendsto hμ_lim
  have hνt : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun k => (νs k : Measure E)) '' s) := by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    rw [Set.image_univ]
    exact TauCeti.isTightMeasureSet_range_of_tendsto hν_lim
  obtain ⟨l, γ, hl_ne, _, hγ_lim, hγ_coup⟩ :=
    TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet hμt hνt hμ_lim hν_lim
      (.of_forall fun k => (hγs k).toIsCoupling)
  have hcm_enn : TauCeti.IsCyclicallyMonotone
      (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (γ : Measure (E × E)).support :=
    TauCeti.IsCyclicallyMonotone.of_tendsto_support
      (continuous_ofReal_norm_sub_sq_div_two_local (E := E)) hγ_lim (.of_forall hcm_k)
  have hcm : TauCeti.IsCyclicallyMonotone (fun z : E × E => ‖z.1 - z.2‖ ^ 2 / 2)
      (γ : Measure (E × E)).support :=
    (TauCeti.isCyclicallyMonotone_ofReal_iff fun _ => by positivity).1 hcm_enn
  obtain ⟨g, hg⟩ := hcm.exists_fenchelConjugate_innerₗ_subset_subdifferential
  let u := TauCeti.fenchelConjugate (innerₗ E) g
  have hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) g
  have hlsc : LowerSemicontinuous u := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g
  obtain ⟨z₀, hz₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero (γ : Measure (E × E)))
  have hbot : ∀ x, u x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ E) (hg hz₀)
  have hsub : ∀ᵐ z ∂(γ : Measure (E × E)), z.2 ∈ TauCeti.subdifferential (innerₗ E) u z.1 :=
    (ae_iff.2 Measure.support_mem_ae).mono fun z hz => hg hz
  obtain ⟨hdiff, hgraph⟩ :=
    TauCeti.eq_graphPlan_gradient_of_ae_mem_subdifferential hγ_coup.fst_eq hμ hconv hlsc hsub
  have hlaw : HasLaw (∇ fun x => (u x).toReal) ν μ :=
    (TauCeti.isCoupling_graphPlan_iff (TauCeti.measurable_gradient _).aemeasurable).1
      (hgraph ▸ hγ_coup)
  exact ⟨u, hconv, hlsc, hbot, hdiff, hlaw⟩

/-- If `u : E → EReal` has convex real epigraph and is finite `μ`-almost everywhere for a
probability measure `μ ≪ ρ`, then the interior of `convexHull ℝ μ.support` is contained in the
interior of the effective domain `{x | u x ≠ ⊤}`. -/
theorem interior_convexHull_support_subset_interior_ne_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ ρ) {u : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hdom : ∀ᵐ x ∂μ, u x ≠ ⊤) :
    interior (convexHull ℝ μ.support) ⊆ interior {x | u x ≠ ⊤} := by
  let D : Set E := {x | u x ≠ ⊤}
  have hDc : Convex ℝ D := TauCeti.convex_setOf_ne_top hconv
  have hμDc : μ Dᶜ = 0 := ae_iff.1 hdom
  have hμD_pos : 0 < μ D := by
    have hle : (1 : ℝ≥0∞) ≤ μ D + μ Dᶜ := by
      rw [← measure_univ (μ := μ)]
      exact (measure_mono (Set.union_compl_self D ▸ subset_rfl)).trans (measure_union_le D Dᶜ)
    rw [hμDc, add_zero] at hle
    exact zero_lt_one.trans_le hle
  have hρD : 0 < ρ D := by
    rw [pos_iff_ne_zero]
    intro hzero
    exact hμD_pos.ne' (hμ hzero)
  have hDint : (interior D).Nonempty := (hDc.addHaar_pos_iff_interior_nonempty).1 hρD
  have hsupp_cl : μ.support ⊆ closure D := by
    refine Measure.support_subset_of_isClosed isClosed_closure ?_
    filter_upwards [hdom] with x hx
    exact subset_closure hx
  have hhull_cl : convexHull ℝ μ.support ⊆ closure D :=
    convexHull_min hsupp_cl hDc.closure
  calc
    interior (convexHull ℝ μ.support) ⊆ interior (closure D) := interior_mono hhull_cl
    _ = interior D := hDc.interior_closure_eq_interior_of_nonempty_interior hDint

/-- If `u : E → EReal` has convex real epigraph, never takes `⊥`, and is finite `μ`-almost
everywhere for a probability measure `μ ≪ ρ`, then `interior (convexHull ℝ μ.support)` lies in the
interior of `{x | (TauCeti.subdifferential (innerₗ E) u x).Nonempty}`. -/
theorem interior_convexHull_support_subset_interior_nonempty_subdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ ρ) {u : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2}) (hbot : ∀ x, u x ≠ ⊥)
    (hdom : ∀ᵐ x ∂μ, u x ≠ ⊤) :
    interior (convexHull ℝ μ.support) ⊆
      interior {x | (TauCeti.subdifferential (innerₗ E) u x).Nonempty} := by
  refine (interior_convexHull_support_subset_interior_ne_top hμ hconv hdom).trans ?_
  refine interior_maximal (fun x hx => ?_) isOpen_interior
  exact TauCeti.nonempty_subdifferential_of_mem_interior hconv hbot hx

end WeakStabilityAndExistence

/-! ### 3. Monotone cone-to-cone geometry -/

section MonotoneCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward angular cone of aperture `θ` centered at `x` in direction `e`:
`{z | Real.cos θ * ‖z - x‖ ≤ ⟪z - x, e⟫}`. -/
@[expose] def monotoneCone (x e : E) (θ : ℝ) : Set E :=
  {z | Real.cos θ * ‖z - x‖ ≤ ⟪z - x, e⟫}

/-- Defining condition for `MeasureTheory.monotoneCone`. -/
theorem monotoneCone_def (x e : E) (θ : ℝ) :
    monotoneCone x e θ = {z | Real.cos θ * ‖z - x‖ ≤ ⟪z - x, e⟫} := rfl

/-- Membership characterization for `MeasureTheory.monotoneCone`. -/
@[simp, grind =]
theorem mem_monotoneCone_iff {x e z : E} {θ : ℝ} :
    z ∈ monotoneCone x e θ ↔ Real.cos θ * ‖z - x‖ ≤ ⟪z - x, e⟫ := Iff.rfl

/-- The vertex `x` always belongs to `MeasureTheory.monotoneCone x e θ`. -/
theorem self_mem_monotoneCone (x e : E) (θ : ℝ) : x ∈ monotoneCone x e θ := by
  simp

/-- `MeasureTheory.monotoneCone x e θ` is closed. -/
theorem isClosed_monotoneCone (x e : E) (θ : ℝ) : IsClosed (monotoneCone x e θ) :=
  isClosed_le (continuous_const.mul (continuous_id.sub continuous_const).norm)
    ((continuous_id.sub continuous_const).inner continuous_const)

/-- Antipodal dual cone of aperture `θ` at `u` in direction `e`:
`{y | ⟪u - y, e⟫ ≤ ‖u - y‖ * |Real.sin θ|}`. -/
@[expose] def antipodalCone (u e : E) (θ : ℝ) : Set E :=
  {y | ⟪u - y, e⟫ ≤ ‖u - y‖ * |Real.sin θ|}

/-- Defining condition for `MeasureTheory.antipodalCone`. -/
theorem antipodalCone_def (u e : E) (θ : ℝ) :
    antipodalCone u e θ = {y | ⟪u - y, e⟫ ≤ ‖u - y‖ * |Real.sin θ|} := rfl

/-- Membership characterization for `MeasureTheory.antipodalCone`. -/
@[simp, grind =]
theorem mem_antipodalCone_iff {u e y : E} {θ : ℝ} :
    y ∈ antipodalCone u e θ ↔ ⟪u - y, e⟫ ≤ ‖u - y‖ * |Real.sin θ| := Iff.rfl

/-- The vertex `u` always belongs to `MeasureTheory.antipodalCone u e θ`. -/
theorem self_mem_antipodalCone (u e : E) (θ : ℝ) : u ∈ antipodalCone u e θ := by
  simp

/-- `MeasureTheory.antipodalCone u e θ` is closed. -/
theorem isClosed_antipodalCone (u e : E) (θ : ℝ) : IsClosed (antipodalCone u e θ) :=
  isClosed_le ((continuous_const.sub continuous_id).inner continuous_const)
    ((continuous_const.sub continuous_id).norm.mul continuous_const)

private theorem norm_sub_inner_smul_sq {w e : E} (he : ‖e‖ = 1) :
    ‖w - ⟪w, e⟫ • e‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, e⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm]
  ring

private theorem inner_sub_inner_smul {w₁ w₂ e : E} (he : ‖e‖ = 1) :
    ⟪w₁ - ⟪w₁, e⟫ • e, w₂ - ⟪w₂, e⟫ • e⟫ = ⟪w₁, w₂⟫ - ⟪w₁, e⟫ * ⟪w₂, e⟫ := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hee, real_inner_comm e w₂]
  ring

/-- **Monotone cone-to-cone lemma on `[0, π / 2)`.** Let `T : E → Set E` be monotone in the inner
product (`0 ≤ ⟪x₁ - x₂, y₁ - y₂⟫` for `y₁ ∈ T x₁`, `y₂ ∈ T x₂`). If `yx ∈ T x`, `‖e‖ = 1`, and
`θ ∈ [0, π / 2)`, then for every `z ∈ monotoneCone x e θ` with `z ≠ x` and every `yz ∈ T z`,
we have `yz ∈ antipodalCone yx e θ`. -/
theorem monotone_image_monotoneCone_diff_subset_antipodalCone_of_mem_Ico
    {T : E → Set E} (hT : ∀ x₁ x₂ y₁ y₂, y₁ ∈ T x₁ → y₂ ∈ T x₂ → 0 ≤ ⟪x₁ - x₂, y₁ - y₂⟫)
    {x yx e : E} (hyx : yx ∈ T x) (he : ‖e‖ = 1) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) :
    ∀ z ∈ monotoneCone x e θ, z ≠ x → ∀ yz ∈ T z, yz ∈ antipodalCone yx e θ := by
  intro z hz hzne yz hyz
  rw [mem_antipodalCone_iff]
  rw [mem_monotoneCone_iff] at hz
  set dx := z - x
  set dy := yx - yz
  set a := ⟪dx, e⟫
  set u := ⟪dy, e⟫
  rcases le_or_gt u 0 with hu | hu
  · exact hu.trans (mul_nonneg (norm_nonneg dy) (abs_nonneg _))
  · have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (by positivity)).trans_le hθ.1, hθ.2⟩
    have hdx_pos : 0 < ‖dx‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
    have ha_pos : 0 < a := (mul_pos hcos_pos hdx_pos).trans_le hz
    have hmono : ⟪dx, dy⟫ ≤ 0 := by
      have h0 := hT x z yx yz hyx hyz
      have hneg : ⟪dx, dy⟫ = -⟪x - z, yx - yz⟫ := by
        change ⟪z - x, dy⟫ = -⟪x - z, yx - yz⟫
        rw [← neg_sub x z, inner_neg_left]
      linarith
    have hau_cs : a * u ≤ ‖dx - a • e‖ * ‖dy - u • e‖ := by
      have hid : a * u = ⟪dx, dy⟫ - ⟪dx - a • e, dy - u • e⟫ := by
        dsimp only [a, u]
        rw [inner_sub_inner_smul he]
        ring
      have hcs : -⟪dx - a • e, dy - u • e⟫ ≤ ‖dx - a • e‖ * ‖dy - u • e‖ := by
        calc
          -⟪dx - a • e, dy - u • e⟫ = ⟪dx - a • e, -(dy - u • e)⟫ := (inner_neg_right _ _).symm
          _ ≤ ‖dx - a • e‖ * ‖-(dy - u • e)‖ := real_inner_le_norm _ _
          _ = ‖dx - a • e‖ * ‖dy - u • e‖ := by rw [norm_neg]
      linarith
    have hau_sq : (a * u) ^ 2 ≤ (‖dx‖ ^ 2 - a ^ 2) * (‖dy‖ ^ 2 - u ^ 2) := by
      have hsq := pow_le_pow_left₀ (mul_nonneg ha_pos.le hu.le) hau_cs 2
      have h1 : ‖dx - a • e‖ ^ 2 = ‖dx‖ ^ 2 - a ^ 2 := norm_sub_inner_smul_sq he
      have h2 : ‖dy - u • e‖ ^ 2 = ‖dy‖ ^ 2 - u ^ 2 := norm_sub_inner_smul_sq he
      simp_rw [mul_pow] at hsq
      rw [h1, h2] at hsq
      rw [mul_pow]
      exact hsq
    have hprod_le : u ^ 2 * ‖dx‖ ^ 2 ≤ (‖dx‖ ^ 2 - a ^ 2) * ‖dy‖ ^ 2 := by
      nlinarith
    have hcos_sq : (Real.cos θ) ^ 2 * ‖dx‖ ^ 2 ≤ a ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hcos_pos.le hdx_pos.le) hz 2
      rwa [mul_pow] at hsq
    have hsin_sq : ‖dx‖ ^ 2 - a ^ 2 ≤ (Real.sin θ) ^ 2 * ‖dx‖ ^ 2 := by
      have h1 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      nlinarith
    have hbound : u ^ 2 * ‖dx‖ ^ 2 ≤ (‖dy‖ * |Real.sin θ|) ^ 2 * ‖dx‖ ^ 2 := by
      calc
        u ^ 2 * ‖dx‖ ^ 2 ≤ (‖dx‖ ^ 2 - a ^ 2) * ‖dy‖ ^ 2 := hprod_le
        _ ≤ ((Real.sin θ) ^ 2 * ‖dx‖ ^ 2) * ‖dy‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsin_sq (sq_nonneg _)
        _ = (‖dy‖ * |Real.sin θ|) ^ 2 * ‖dx‖ ^ 2 := by
            rw [mul_pow, sq_abs]
            ring
    have hdx_sq_pos : 0 < ‖dx‖ ^ 2 := sq_pos_of_pos hdx_pos
    have hu_sq : u ^ 2 ≤ (‖dy‖ * |Real.sin θ|) ^ 2 := le_of_mul_le_mul_right hbound hdx_sq_pos
    nlinarith [mul_nonneg (norm_nonneg dy) (abs_nonneg (Real.sin θ))]

/-- **Monotone cone-to-cone lemma.** For any monotone set-valued map `T : E → Set E`, `yx ∈ T x`,
unit vector `e`, and `θ ∈ (0, π / 2)`, every `z ∈ monotoneCone x e θ \ {x}` satisfies
`T z ⊆ antipodalCone yx e θ`. -/
theorem monotone_image_monotoneCone_diff_subset_antipodalCone
    {T : E → Set E} (hT : ∀ x₁ x₂ y₁ y₂, y₁ ∈ T x₁ → y₂ ∈ T x₂ → 0 ≤ ⟪x₁ - x₂, y₁ - y₂⟫)
    {x yx e : E} (hyx : yx ∈ T x) (he : ‖e‖ = 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∀ z ∈ monotoneCone x e θ, z ≠ x → ∀ yz ∈ T z, yz ∈ antipodalCone yx e θ :=
  monotone_image_monotoneCone_diff_subset_antipodalCone_of_mem_Ico hT hyx he
    (Set.Ioo_subset_Ico_self hθ)

/-- When a monotone set-valued map `T : E → Set E` is single-valued at `x` (`T x ⊆ {yx}`),
the cone-to-cone inclusion holds on all of `monotoneCone x e θ` including `z = x`. -/
theorem monotone_image_monotoneCone_subset_antipodalCone
    {T : E → Set E} (hT : ∀ x₁ x₂ y₁ y₂, y₁ ∈ T x₁ → y₂ ∈ T x₂ → 0 ≤ ⟪x₁ - x₂, y₁ - y₂⟫)
    {x yx e : E} (hyx : yx ∈ T x) (hsing : T x ⊆ {yx}) (he : ‖e‖ = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∀ z ∈ monotoneCone x e θ, ∀ yz ∈ T z, yz ∈ antipodalCone yx e θ := by
  intro z hz yz hyz
  by_cases hzx : z = x
  · rw [hzx] at hyz
    have heq : yz = yx := Set.mem_singleton_iff.1 (hsing hyz)
    rw [heq]
    exact self_mem_antipodalCone yx e θ
  · exact monotone_image_monotoneCone_diff_subset_antipodalCone hT hyx he hθ z hz hzx yz hyz

/-- Specialization of `MeasureTheory.monotone_image_monotoneCone_subset_antipodalCone` to a
single-valued monotone function `f : E → E`. -/
theorem monotone_map_monotoneCone_subset_antipodalCone
    {f : E → E} (hf : ∀ x₁ x₂, 0 ≤ ⟪x₁ - x₂, f x₁ - f x₂⟫)
    {x e : E} (he : ‖e‖ = 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∀ z ∈ monotoneCone x e θ, f z ∈ antipodalCone (f x) e θ := by
  intro z hz
  exact monotone_image_monotoneCone_subset_antipodalCone
    (T := fun w => {f w}) (fun x₁ x₂ y₁ y₂ hy₁ hy₂ => by
      rw [Set.mem_singleton_iff] at hy₁ hy₂
      subst hy₁ hy₂
      exact hf x₁ x₂)
    (Set.mem_singleton (f x)) Subset.rfl he hθ z hz (f z) (Set.mem_singleton (f z))

end MonotoneCone

/-! ### 4. Cone-to-halfspace limsup and geometric covering lemmas -/

section ConeLimsupAndCovering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem limsup_measure_le_measure_iInter_iUnion [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {A : ℕ → Set E} (hA : ∀ k, MeasurableSet (A k)) :
    Filter.limsup (fun k => μ (A k)) atTop ≤ μ (⋂ n : ℕ, ⋃ k ≥ n, A k) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  have hle : (⨅ n : ℕ, ⨆ k ≥ n, μ (A k)) ≤ ⨅ n : ℕ, μ (⋃ k ≥ n, A k) :=
    iInf_mono fun n => iSup₂_le fun k hk =>
      measure_mono (Set.subset_iUnion_of_subset k (Set.subset_iUnion_of_subset hk Subset.rfl))
  refine hle.trans_eq ?_
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => ⋃ k ≥ n, A k)
    (fun n => (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hA _).nullMeasurableSet)
    (fun m n hmn => Set.iUnion_mono fun k => Set.iUnion_subset_iUnion_const fun hk => hmn.trans hk)
    ⟨0, measure_ne_top _ _⟩
  have hanti : Antitone (fun n : ℕ => μ (⋃ k ≥ n, A k)) := fun m n hmn =>
    measure_mono (Set.iUnion_mono fun k => Set.iUnion_subset_iUnion_const fun hk => hmn.trans hk)
  exact tendsto_nhds_unique (tendsto_atTop_iInf hanti) hlim

/-- **Cone-to-halfspace limsup bound.** For a finite measure `μ` on `E`, if `u k → u₀`, `v k → v₀`,
and `θ k → 0` (with `θ k ∈ (0, π / 2)`), then
`limsup (fun k => (μ (antipodalCone (u k) (v k) (θ k))).toReal) atTop` is at most
`(μ {y | 0 ≤ ⟪y - u₀, v₀⟫}).toReal`. -/
theorem tendsto_limsup_measure_antipodalCone_le [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {u v : ℕ → E} {u₀ v₀ : E} {θ : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) (hθ : Tendsto θ atTop (𝓝 0))
    (_hθ_mem : ∀ k, θ k ∈ Set.Ioo 0 (Real.pi / 2)) :
    Filter.limsup (fun k => (μ (antipodalCone (u k) (v k) (θ k))).toReal) atTop ≤
      (μ {y | 0 ≤ ⟪y - u₀, v₀⟫}).toReal := by
  have hlim_le : Filter.limsup (fun k => μ (antipodalCone (u k) (v k) (θ k))) atTop ≤
      μ {y | 0 ≤ ⟪y - u₀, v₀⟫} := by
    refine (limsup_measure_le_measure_iInter_iUnion fun k =>
      (isClosed_antipodalCone (u k) (v k) (θ k)).measurableSet).trans (measure_mono ?_)
    intro y hy
    simp only [Set.mem_iInter, Set.mem_iUnion, mem_antipodalCone_iff] at hy
    have hfreq : ∃ᶠ k in atTop, ⟪u k - y, v k⟫ ≤ ‖u k - y‖ * |Real.sin (θ k)| :=
      Filter.frequently_atTop.2 fun n => by
        obtain ⟨k, hk, h⟩ := hy n
        exact ⟨k, hk, h⟩
    have hlimL : Tendsto (fun k => ⟪u k - y, v k⟫) atTop (𝓝 ⟪u₀ - y, v₀⟫) :=
      (hu.sub tendsto_const_nhds).inner hv
    have hlimR : Tendsto (fun k => ‖u k - y‖ * |Real.sin (θ k)|) atTop (𝓝 0) := by
      have hsin : Tendsto (fun k => |Real.sin (θ k)|) atTop (𝓝 0) := by
        simpa using ((Real.continuous_sin.tendsto 0).comp hθ).abs
      simpa using ((hu.sub tendsto_const_nhds).norm).mul hsin
    have hle : ⟪u₀ - y, v₀⟫ ≤ 0 := by
      by_contra hgt
      rw [not_le] at hgt
      have hdiff : Tendsto (fun k => ⟪u k - y, v k⟫ - ‖u k - y‖ * |Real.sin (θ k)|)
          atTop (𝓝 ⟪u₀ - y, v₀⟫) := by
        simpa using hlimL.sub hlimR
      have hev := (hdiff.eventually (lt_mem_nhds hgt)).and_frequently hfreq
      obtain ⟨k, hk_gt, hk_le⟩ := hev.exists
      linarith
    have hneg : ⟪y - u₀, v₀⟫ = -⟪u₀ - y, v₀⟫ := by
      rw [← neg_sub u₀ y, inner_neg_left]
    simp only [Set.mem_ofPred_eq]
    linarith
  have htoReal : (Filter.limsup (fun k => μ (antipodalCone (u k) (v k) (θ k))) atTop).toReal =
      Filter.limsup (fun k => (μ (antipodalCone (u k) (v k) (θ k))).toReal) atTop := by
    refine ENNReal.toReal_limsup (.of_forall fun k => measure_ne_top _ _) ?_
    refine isBoundedUnder_of_eventually_le (a := (μ Set.univ).toReal) (.of_forall fun k => ?_)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  rw [← htoReal]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hlim_le

/-- Constant-vertex specialization of `MeasureTheory.tendsto_limsup_measure_antipodalCone_le`. -/
theorem tendsto_limsup_measure_antipodalCone_const_le [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (u₀ : E) {v : ℕ → E} {v₀ : E} {θ : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 v₀)) (hθ : Tendsto θ atTop (𝓝 0))
    (hθ_mem : ∀ k, θ k ∈ Set.Ioo 0 (Real.pi / 2)) :
    Filter.limsup (fun k => (μ (antipodalCone u₀ (v k) (θ k))).toReal) atTop ≤
      (μ {y | 0 ≤ ⟪y - u₀, v₀⟫}).toReal :=
  tendsto_limsup_measure_antipodalCone_le μ tendsto_const_nhds hv hθ hθ_mem

/-- If `y k` escapes to infinity (`‖y k‖ → ∞`) and `θ ∈ (0, π / 2)` is fixed, then the finite
measure of `antipodalCone (y k) (‖y k‖⁻¹ • y k) θ` tends to `0`. -/
theorem tendsto_measure_antipodalCone_of_tendsto_norm_atTop [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] {y : ℕ → E}
    (hy : Tendsto (fun k => ‖y k‖) atTop atTop) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Tendsto (fun k => μ (antipodalCone (y k) (‖y k‖⁻¹ • y k) θ)) atTop (𝓝 0) := by
  have hempty : (⋂ n : ℕ, ⋃ k ≥ n, antipodalCone (y k) (‖y k‖⁻¹ • y k) θ) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    simp only [Set.mem_iInter, Set.mem_iUnion, mem_antipodalCone_iff] at hw
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr (by positivity)).trans hθ.1, hθ.2⟩
    have hsin_sq : Real.sin θ ^ 2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hcos_pos]
    have hsin_lt : |Real.sin θ| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have hgap : 0 < 1 - |Real.sin θ| := sub_pos.mpr hsin_lt
    have hR : ∀ᶠ k in atTop,
        (1 + |Real.sin θ|) * ‖w‖ < (1 - |Real.sin θ|) * ‖y k‖ ∧ 0 < ‖y k‖ := by
      have h1 : ∀ᶠ k in atTop, ((1 + |Real.sin θ|) * ‖w‖) / (1 - |Real.sin θ|) < ‖y k‖ :=
        hy.eventually_gt_atTop _
      have h2 := hy.eventually_gt_atTop (0 : ℝ)
      refine (h1.and h2).mono fun k ⟨hk1, hk2⟩ => ⟨?_, hk2⟩
      exact (div_lt_iff₀ hgap).1 hk1 |>.trans_eq (mul_comm _ _)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hR
    obtain ⟨k, hkn, hcone⟩ := hw n
    obtain ⟨hbig, hpos⟩ := hn k hkn
    have hunit : ‖‖y k‖⁻¹ • y k‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle_lhs : ‖y k‖ - ‖w‖ ≤ ⟪y k - w, ‖y k‖⁻¹ • y k⟫ := by
      have hdot1 : ⟪y k, ‖y k‖⁻¹ • y k⟫ = ‖y k‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
          mul_div_cancel_left₀ _ hpos.ne']
      have hdot2 : ⟪w, ‖y k‖⁻¹ • y k⟫ ≤ ‖w‖ := by
        simpa [hunit] using real_inner_le_norm w (‖y k‖⁻¹ • y k)
      rw [inner_sub_left, hdot1]
      linarith
    have hle_rhs : ‖y k - w‖ * |Real.sin θ| ≤ (‖y k‖ + ‖w‖) * |Real.sin θ| :=
      mul_le_mul_of_nonneg_right (norm_sub_le (y k) w) (abs_nonneg _)
    linarith
  have hlim : Filter.limsup (fun k => μ (antipodalCone (y k) (‖y k‖⁻¹ • y k) θ)) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      Filter.limsup (fun k => μ (antipodalCone (y k) (‖y k‖⁻¹ • y k) θ)) atTop
          ≤ μ (⋂ n : ℕ, ⋃ k ≥ n, antipodalCone (y k) (‖y k‖⁻¹ • y k) θ) :=
        limsup_measure_le_measure_iInter_iUnion fun k =>
          (isClosed_antipodalCone (y k) (‖y k‖⁻¹ • y k) θ).measurableSet
      _ = 0 := by rw [hempty, measure_empty]
  exact ENNReal.tendsto_nhds_zero.2 fun ε hε =>
    (Filter.eventually_lt_of_limsup_lt (hlim.symm ▸ hε)).mono fun _ hk => hk.le

/-- **Finite-dimensional spherical cap cover.** In a finite-dimensional real inner product space,
for every `θ ∈ (0, π / 2)` the unit sphere `Metric.sphere (0 : E) 1` is covered by finitely many
open spherical caps `{e' | Real.cos θ < ⟪e', e i⟫}` (`‖e i‖ = 1`), so every `z ≠ x` lies in
`monotoneCone x (e i) θ` for some `i`. -/
theorem exists_fin_sphere_cover_monotoneCone [FiniteDimensional ℝ E] {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ (m : ℕ) (e : Fin m → E), (∀ i, ‖e i‖ = 1) ∧
      (Metric.sphere (0 : E) 1 ⊆ ⋃ i, {e' : E | Real.cos θ < ⟪e', e i⟫}) ∧
      ∀ x z : E, z ≠ x → ∃ i : Fin m, z ∈ monotoneCone x (e i) θ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ.1.le, hθ.2.le.trans (by linarith [Real.pi_pos])⟩ hθ.1
  let U : E → Set E := fun e => {e' : E | Real.cos θ < ⟪e', e⟫}
  have hU_open : ∀ e : E, IsOpen (U e) := fun e =>
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hcov : Metric.sphere (0 : E) 1 ⊆ ⋃ e ∈ Metric.sphere (0 : E) 1, U e := by
    intro e he
    refine Set.mem_iUnion₂.mpr ⟨e, he, ?_⟩
    have hnorm : ‖e‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using he
    simpa [U, real_inner_self_eq_norm_sq, hnorm] using hcos_lt
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover_image
    (fun e _ => hU_open e) hcov
  let _ : Fintype t := ht_fin.fintype
  let eqv := Fintype.equivFin t
  let m := Fintype.card t
  let e : Fin m → E := fun i => (eqv.symm i : E)
  refine ⟨m, e, ?_, ?_, ?_⟩
  · intro i
    have hi : e i ∈ Metric.sphere (0 : E) 1 := ht_sub (eqv.symm i).2
    simpa [Metric.mem_sphere, dist_zero_right] using hi
  · intro e' he'
    obtain ⟨w, hw, hwe'⟩ := Set.mem_iUnion₂.1 (ht_cov he')
    refine Set.mem_iUnion.mpr ⟨eqv ⟨w, hw⟩, ?_⟩
    simpa [U, e] using hwe'
  · intro x z hzx
    have hpos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    let v := ‖z - x‖⁻¹ • (z - x)
    have hv_sph : v ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    obtain ⟨w, hw, hwv⟩ := Set.mem_iUnion₂.1 (ht_cov hv_sph)
    refine ⟨eqv ⟨w, hw⟩, ?_⟩
    rw [mem_monotoneCone_iff]
    have hwv' : Real.cos θ < ‖z - x‖⁻¹ * ⟪z - x, e (eqv ⟨w, hw⟩)⟫ := by
      simpa [U, e, v, real_inner_smul_left] using hwv
    have hmul := mul_lt_mul_of_pos_left hwv' hpos
    rw [mul_comm ‖z - x‖ (Real.cos θ), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
    exact hmul.le

/-- **Half-space positive measure at an interior point of the convex hull of the support.** If
`x ∈ interior (convexHull ℝ μ.support)` and `v ≠ 0`, then `0 < μ {z | 0 < ⟪z - x, v⟫}`. -/
theorem measure_setOf_pos_inner_pos_of_mem_interior_convexHull
    [MeasurableSpace E] {μ : Measure E} {x v : E}
    (hx : x ∈ interior (convexHull ℝ μ.support)) (hv : v ≠ 0) :
    0 < μ {z : E | 0 < ⟪z - x, v⟫} := by
  by_contra hle
  rw [not_lt, nonpos_iff_eq_zero] at hle
  have hopen : IsOpen {z : E | 0 < ⟪z - x, v⟫} :=
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hsub : μ.support ⊆ {z : E | ⟪z - x, v⟫ ≤ 0} := by
    intro z hz
    by_contra hgt
    simp only [Set.mem_ofPred_eq, not_le] at hgt
    exact Measure.subset_compl_support_of_isOpen hopen hle hgt hz
  have hconv : Convex ℝ {z : E | ⟪z - x, v⟫ ≤ 0} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have hsplit : s • a + t • b - x = s • (a - x) + t • (b - x) := by
      calc
        s • a + t • b - x = s • a + t • b - (s + t) • x := by rw [hst, one_smul]
        _ = s • (a - x) + t • (b - x) := by module
    rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  have hhull : convexHull ℝ μ.support ⊆ {z : E | ⟪z - x, v⟫ ≤ 0} := convexHull_min hsub hconv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  let w := x + (r / (2 * ‖v‖)) • v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_ball : w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
    field_simp
    linarith
  have hw_le : ⟪w - x, v⟫ ≤ 0 := hhull (hball hw_ball)
  have hw_pos : 0 < ⟪w - x, v⟫ := by
    simp only [w, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  linarith

/-- If `p ∈ μ.support ∩ Metric.ball x r` (`p ≠ x`) and `e` lies in the open cone
`{e | Real.cos θ * ‖p - x‖ < ⟪p - x, e⟫}`, then `Metric.ball x r ∩ (monotoneCone x e θ \ {x})`
has strictly positive `μ`-measure. -/
theorem measure_ball_inter_monotoneCone_pos_of_mem_support
    [MeasurableSpace E] {μ : Measure E} {x p e : E} {r θ : ℝ}
    (hp_supp : p ∈ μ.support) (hp_ball : p ∈ Metric.ball x r)
    (he_cap : Real.cos θ * ‖p - x‖ < ⟪p - x, e⟫) :
    0 < μ (Metric.ball x r ∩ (monotoneCone x e θ \ {x})) := by
  let U : Set E := Metric.ball x r ∩ {z : E | Real.cos θ * ‖z - x‖ < ⟪z - x, e⟫}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter
      (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
        ((continuous_id.sub continuous_const).inner continuous_const))
  have hU_sub : U ⊆ Metric.ball x r ∩ (monotoneCone x e θ \ {x}) := by
    rintro z ⟨hz_ball, hz_lt⟩
    refine ⟨hz_ball, (mem_monotoneCone_iff).2 hz_lt.le, ?_⟩
    intro hzx
    subst hzx
    simp at hz_lt
  exact ((Measure.mem_support_iff_forall _).1 hp_supp U
    (hU_open.mem_nhds ⟨hp_ball, he_cap⟩)).trans_le (measure_mono hU_sub)

/-- If `Metric.ball x r ⊆ μ.support` (`0 < r`), `‖e‖ = 1`, and `θ ∈ (0, π / 2)`, then
`Metric.ball x r ∩ (monotoneCone x e θ \ {x})` has strictly positive `μ`-measure. -/
theorem measure_ball_inter_monotoneCone_pos_of_subset_support
    [MeasurableSpace E] {μ : Measure E} {x e : E} {r θ : ℝ}
    (hr : 0 < r) (hsupp : Metric.ball x r ⊆ μ.support) (he : ‖e‖ = 1)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < μ (Metric.ball x r ∩ (monotoneCone x e θ \ {x})) := by
  let p := x + (r / 2) • e
  have hp_ball : p ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hr).le, he, mul_one]
    linarith
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ.1.le, hθ.2.le.trans (by linarith [Real.pi_pos])⟩ hθ.1
  have hp_cap : Real.cos θ * ‖p - x‖ < ⟪p - x, e⟫ := by
    have hnorm : ‖p - x‖ = r / 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le, he, mul_one]
    have hdot : ⟪p - x, e⟫ = r / 2 := by
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
        mul_one]
    rw [hnorm, hdot]
    nlinarith [half_pos hr]
  exact measure_ball_inter_monotoneCone_pos_of_mem_support (hsupp hp_ball) hp_ball hp_cap

/-- If `x ∈ μ.support` is atomless (`μ {x} = 0`) and `0 < r`, then for any finite-dimensional
spherical cap cover `e : Fin m → E` at angle `θ`, at least one cone `monotoneCone x (e i) θ \ {x}`
meets `Metric.ball x r` in strictly positive `μ`-measure. -/
theorem exists_mem_ball_inter_monotoneCone_pos_of_mem_support
    [MeasurableSpace E] {μ : Measure E} {x : E} {r θ : ℝ}
    (hx : x ∈ μ.support) (hx0 : μ {x} = 0) (hr : 0 < r)
    {m : ℕ} {e : Fin m → E}
    (hcov : ∀ z : E, z ≠ x → ∃ i : Fin m, z ∈ monotoneCone x (e i) θ) :
    ∃ i : Fin m, 0 < μ (Metric.ball x r ∩ (monotoneCone x (e i) θ \ {x})) := by
  have hball_pos : 0 < μ (Metric.ball x r) :=
    (Measure.mem_support_iff_forall x).1 hx _
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hdiff_pos : 0 < μ (Metric.ball x r \ {x}) := by
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero] at hle
    have hle' : μ (Metric.ball x r) ≤ μ (Metric.ball x r \ {x}) + μ {x} :=
      (measure_mono (Set.subset_sdiff_union (Metric.ball x r) {x})).trans (measure_union_le _ _)
    rw [hle, hx0, zero_add] at hle'
    exact (not_le_of_gt hball_pos) hle'
  have hsub : Metric.ball x r \ {x} ⊆
      ⋃ i : Fin m, Metric.ball x r ∩ (monotoneCone x (e i) θ \ {x}) := by
    rintro z ⟨hz_ball, hzx⟩
    obtain ⟨i, hi⟩ := hcov z hzx
    exact Set.mem_iUnion.mpr ⟨i, hz_ball, hi, hzx⟩
  have hsum_pos : 0 < ∑ i : Fin m, μ (Metric.ball x r ∩ (monotoneCone x (e i) θ \ {x})) :=
    hdiff_pos.trans_le ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _))
  by_contra hall
  push Not at hall
  have hsum_zero : (∑ i : Fin m, μ (Metric.ball x r ∩ (monotoneCone x (e i) θ \ {x}))) = 0 :=
    Finset.sum_eq_zero fun i _ => nonpos_iff_eq_zero.1 (hall i)
  exact hsum_pos.ne' hsum_zero

/-- For `x ∈ interior (convexHull ℝ μ.support)`, any nonzero vector `v`, and `θ ∈ (0, π / 2)` on a
hereditarily Lindelöf inner product space, there exists a unit vector `e` with `0 < ⟪e, v⟫` such
that `monotoneCone x e θ \ {x}` has strictly positive `μ`-measure. -/
theorem exists_unit_pos_inner_measure_monotoneCone_pos [HereditarilyLindelofSpace E]
    [MeasurableSpace E] {μ : Measure E} {x v : E} {θ : ℝ}
    (hx : x ∈ interior (convexHull ℝ μ.support)) (hv : v ≠ 0)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ e : E, ‖e‖ = 1 ∧ 0 < ⟪e, v⟫ ∧ 0 < μ (monotoneCone x e θ \ {x}) := by
  have hhalf := measure_setOf_pos_inner_pos_of_mem_interior_convexHull hx hv
  obtain ⟨p, hp_pos, hp_supp⟩ := Measure.nonempty_inter_support_of_pos hhalf
  simp only [Set.mem_ofPred_eq] at hp_pos
  have hpx : p ≠ x := by
    intro heq
    subst heq
    simp at hp_pos
  have hp_norm_pos : 0 < ‖p - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpx)
  let e := ‖p - x‖⁻¹ • (p - x)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_norm_pos.le),
      inv_mul_cancel₀ hp_norm_pos.ne']
  have hev : 0 < ⟪e, v⟫ := by
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hp_norm_pos) hp_pos
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ.1.le, hθ.2.le.trans (by linarith [Real.pi_pos])⟩ hθ.1
  have he_cap : Real.cos θ * ‖p - x‖ < ⟪p - x, e⟫ := by
    have hdot : ⟪p - x, e⟫ = ‖p - x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
        mul_div_cancel_left₀ _ hp_norm_pos.ne']
    rw [hdot]
    nlinarith
  have hp_ball : p ∈ Metric.ball x (‖p - x‖ + 1) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hball_pos := measure_ball_inter_monotoneCone_pos_of_mem_support hp_supp hp_ball he_cap
  exact ⟨e, he_norm, hev, hball_pos.trans_le (measure_mono Set.inter_subset_right)⟩

/-- **Measure comparison from monotone cones to antipodal cones.** If `f : E → E` pushes `μ` to
`ν` (`HasLaw f ν μ`) and is monotone in the inner product, then for every `x`, unit vector `e`, and
`θ ∈ (0, π / 2)`, `μ (monotoneCone x e θ) ≤ ν (antipodalCone (f x) e θ)`. -/
theorem measure_monotoneCone_le_measure_antipodalCone [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ ν : Measure E} {f : E → E} (hlaw : HasLaw f ν μ)
    (hf : ∀ x₁ x₂, 0 ≤ ⟪x₁ - x₂, f x₁ - f x₂⟫)
    (x e : E) (he : ‖e‖ = 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    μ (monotoneCone x e θ) ≤ ν (antipodalCone (f x) e θ) := by
  rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (isClosed_antipodalCone (f x) e θ).measurableSet]
  exact measure_mono fun z hz => monotone_map_monotoneCone_subset_antipodalCone hf he hθ z hz

end ConeLimsupAndCovering

/-! ### 5. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Concrete evaluation witness for `MeasureTheory.radialTrunc` on `ℝ`. -/
theorem radialTrunc_one_two_real : radialTrunc (1 : ℝ) (2 : ℝ) = (1 : ℝ) := by
  rw [radialTrunc_of_lt_norm (by norm_num)]
  norm_num

/-- `ProbabilityTheory.paretoMeasure 1 1` has infinite second moment, illustrating that
`MeasureTheory.exists_convex_lsc_gradient_hasLaw` applies strictly beyond finite-second-moment
measures. -/
theorem not_hasFiniteMoment_two_paretoMeasure :
    ¬ TauCeti.HasFiniteMoment 2 (ProbabilityTheory.paretoMeasure 1 1) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  intro hmom
  have htop : (∫⁻ x : ℝ, edist (0 : ℝ) x ^ (2 : ℝ) ∂ProbabilityTheory.paretoMeasure 1 1) ≠ ∞ := by
    simpa [ENNReal.toReal_ofNat] using
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
        ENNReal.ofNat_ne_top 0 (ProbabilityTheory.paretoMeasure 1 1)).1 hmom
  have hinf : ∫⁻ x : ℝ, edist (0 : ℝ) x ^ (2 : ℝ) ∂ProbabilityTheory.paretoMeasure 1 1 = ⊤ := by
    have hmeas : Measurable fun x : ℝ => edist (0 : ℝ) x ^ (2 : ℝ) :=
      (continuous_const.edist continuous_id).measurable.pow_const _
    have hpdf : Measurable (ProbabilityTheory.paretoPDF 1 1) :=
      ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_paretoPDFReal 1 1)
    rw [ProbabilityTheory.paretoMeasure,
      lintegral_withDensity_eq_lintegral_mul volume hpdf hmeas]
    have hge : ∫⁻ _ : ℝ in Set.Ici (1 : ℝ), (1 : ℝ≥0∞) ∂volume ≤
        ∫⁻ x : ℝ, (ProbabilityTheory.paretoPDF 1 1 * fun x => edist (0 : ℝ) x ^ (2 : ℝ)) x
          ∂volume := by
      refine (setLIntegral_mono' measurableSet_Ici fun x hx => ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hx1 : (1 : ℝ) ≤ x := hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx1
      simp only [Pi.mul_apply]
      rw [ProbabilityTheory.paretoPDF_of_le hx1, edist_dist, Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos hx0, ENNReal.rpow_two, ← ENNReal.ofReal_pow hx0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      have hprod : (1 * 1 ^ (1 : ℝ) * x ^ (-((1 : ℝ) + 1))) * x ^ (2 : ℕ) = 1 := by
        rw [one_mul, Real.one_rpow, one_mul, ← Real.rpow_natCast x 2, ← Real.rpow_add hx0]
        norm_num
      rw [hprod, ENNReal.ofReal_one]
    have hvol : ∫⁻ _ : ℝ in Set.Ici (1 : ℝ), (1 : ℝ≥0∞) ∂volume = ⊤ := by
      rw [setLIntegral_one, Real.volume_Ici]
    exact eq_top_iff.2 (hvol ▸ hge)
  exact htop hinf

/-- McCann's existence theorem applies directly to `ProbabilityTheory.paretoMeasure 1 1` on `ℝ`
(an infinite-second-moment, absolutely continuous probability measure). -/
theorem exists_convex_lsc_gradient_hasLaw_pareto_real :
    ∃ u : ℝ → EReal, Convex ℝ {p : ℝ × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧
      (∀ᵐ x ∂ProbabilityTheory.paretoMeasure 1 1,
        (∀ᶠ x' in 𝓝 x, u x' ≠ ⊤) ∧ DifferentiableAt ℝ (fun x' => (u x').toReal) x) ∧
      HasLaw (∇ fun x => (u x).toReal)
        (ProbabilityTheory.paretoMeasure 1 1) (ProbabilityTheory.paretoMeasure 1 1) := by
  have : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  exact exists_convex_lsc_gradient_hasLaw (ProbabilityTheory.paretoMeasure 1 1)
    (withDensity_absolutelyContinuous volume _)

/-- Concrete positive witness for `MeasureTheory.monotoneCone` and
`MeasureTheory.antipodalCone` on `ℝ`. -/
theorem monotoneCone_real_witness :
    (2 : ℝ) ∈ monotoneCone (0 : ℝ) (1 : ℝ) (Real.pi / 4) ∧
      (2 : ℝ) ∈ antipodalCone (0 : ℝ) (1 : ℝ) (Real.pi / 4) ∧
      (-1 : ℝ) ∉ monotoneCone (0 : ℝ) (1 : ℝ) (Real.pi / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_monotoneCone_iff, Real.cos_pi_div_four, sub_zero, Real.inner_apply, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  · rw [mem_antipodalCone_iff, Real.sin_pi_div_four, zero_sub, Real.inner_apply, mul_one,
      norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hnonneg : 0 ≤ 2 * |√2 / 2| := by positivity
    linarith
  · rw [mem_monotoneCone_iff, Real.cos_pi_div_four, not_le, sub_zero, Real.inner_apply, mul_one,
      norm_neg, norm_one]
    have hsqrt : 0 < √2 / 2 := by positivity
    linarith

/-- Sharpness witness for `z ≠ x` in
`MeasureTheory.monotone_image_monotoneCone_diff_subset_antipodalCone`: for the monotone set-valued
subdifferential of `|·|` on `ℝ`, `yx = 1 ∈ T 0`, `yz = -1 ∈ T 0`, and
`0 ∈ monotoneCone 0 1 (π / 4)`, yet `-1 ∉ antipodalCone 1 1 (π / 4)`. -/
theorem not_antipodalCone_at_center_of_setValued :
    let T : ℝ → Set ℝ := fun x =>
      if x < 0 then {-1} else if x = 0 then Set.Icc (-1) 1 else {1}
    (∀ x₁ x₂ y₁ y₂, y₁ ∈ T x₁ → y₂ ∈ T x₂ → 0 ≤ ⟪x₁ - x₂, y₁ - y₂⟫) ∧
      (1 : ℝ) ∈ T 0 ∧ (-1 : ℝ) ∈ T 0 ∧ (0 : ℝ) ∈ monotoneCone (0 : ℝ) 1 (Real.pi / 4) ∧
      (-1 : ℝ) ∉ antipodalCone (1 : ℝ) 1 (Real.pi / 4) := by
  intro T
  refine ⟨?_, ?_, ?_, self_mem_monotoneCone _ _ _, ?_⟩
  · intro x₁ x₂ y₁ y₂ hy₁ hy₂
    have hb :
        ∀ x y, y ∈ T x → y ∈ Set.Icc (-1 : ℝ) 1 ∧ (x < 0 → y = -1) ∧ (0 < x → y = 1) := by
      intro x y hy
      dsimp [T] at hy
      split_ifs at hy with hx1 hx2
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨⟨by norm_num, by norm_num⟩, fun _ => rfl,
          fun h => absurd h (not_lt.mpr (by linarith))⟩
      · exact ⟨hy, fun h => absurd h hx1, fun h => absurd (hx2 ▸ h) (lt_irrefl 0)⟩
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp hx1) (Ne.symm hx2)
        exact ⟨⟨by norm_num, by norm_num⟩, fun h => absurd h (not_lt.mpr hpos.le), fun _ => rfl⟩
    obtain ⟨hy₁_cc, hy₁_lt, hy₁_gt⟩ := hb x₁ y₁ hy₁
    obtain ⟨hy₂_cc, hy₂_lt, hy₂_gt⟩ := hb x₂ y₂ hy₂
    rw [Real.inner_apply]
    rcases lt_trichotomy x₁ 0 with h₁ | rfl | h₁ <;> rcases lt_trichotomy x₂ 0 with h₂ | rfl | h₂
    · simp [hy₁_lt h₁, hy₂_lt h₂]
    · have : y₁ = -1 := hy₁_lt h₁
      subst this
      nlinarith [hy₂_cc.1]
    · simp [hy₁_lt h₁, hy₂_gt h₂]
      nlinarith
    · have : y₂ = -1 := hy₂_lt h₂
      subst this
      nlinarith [hy₁_cc.1]
    · simp
    · have : y₂ = 1 := hy₂_gt h₂
      subst this
      nlinarith [hy₁_cc.2]
    · simp [hy₁_gt h₁, hy₂_lt h₂]
      nlinarith
    · have : y₁ = 1 := hy₁_gt h₁
      subst this
      nlinarith [hy₂_cc.2]
    · simp [hy₁_gt h₁, hy₂_gt h₂]
  · simp [T]
  · simp [T]
  · rw [mem_antipodalCone_iff, Real.sin_pi_div_four, not_le, Real.inner_apply, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - (-1))]
    have hsqrt : √2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpos : 0 ≤ √2 / 2 := by positivity
    rw [abs_of_nonneg hpos]
    linarith

/-- Positive half-space measure witness for
`MeasureTheory.measure_setOf_pos_inner_pos_of_mem_interior_convexHull` on `ℝ`. -/
theorem measure_pos_inner_halfspace_witness_real :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
    (0 : ℝ) ∈ interior (convexHull ℝ μ.support) ∧
      0 < μ {z : ℝ | 0 < ⟪z - (0 : ℝ), (1 : ℝ)⟫} := by
  intro μ
  have hsupp : μ.support = Set.Icc (-1 : ℝ) 1 := by
    rw [Measure.support_restrict_of_isOpen volume isOpen_Ioo, closure_Ioo (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [hsupp, (convex_Icc (-1 : ℝ) 1).convexHull_eq, interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  · have hset : {z : ℝ | 0 < ⟪z - (0 : ℝ), (1 : ℝ)⟫} = Set.Ioi (0 : ℝ) := by
      ext z
      simp
    rw [hset, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨hz0, _, hz1⟩
        exact ⟨hz0, hz1⟩
      · rintro ⟨hz0, hz1⟩
        exact ⟨hz0, by linarith, hz1⟩
    rw [hinter, Real.volume_Ioo]
    norm_num

/-- Boundary sharpness witness: `0` belongs to `μ.support` for `μ = volume.restrict (Ioo (-1) 0)`
(so `0 ∉ interior (convexHull ℝ μ.support)`), and the forward half-space `{z | 0 < z}` has
zero `μ`-measure. -/
theorem measure_pos_inner_halfspace_zero_boundary_real :
    let μ : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 0)
    (0 : ℝ) ∈ μ.support ∧ (0 : ℝ) ∉ interior (convexHull ℝ μ.support) ∧
      μ {z : ℝ | 0 < ⟪z - (0 : ℝ), (1 : ℝ)⟫} = 0 := by
  intro μ
  have hsupp : μ.support = Set.Icc (-1 : ℝ) 0 := by
    rw [Measure.support_restrict_of_isOpen volume isOpen_Ioo, closure_Ioo (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsupp]
    exact ⟨by norm_num, le_rfl⟩
  · rw [hsupp, (convex_Icc (-1 : ℝ) 0).convexHull_eq, interior_Icc]
    simp
  · have hset : {z : ℝ | 0 < ⟪z - (0 : ℝ), (1 : ℝ)⟫} = Set.Ioi (0 : ℝ) := by
      ext z
      simp
    rw [hset, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo (-1 : ℝ) 0 = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hz0 _ hz1
      linarith
    rw [hinter, measure_empty]

end Witnesses

end MeasureTheory
