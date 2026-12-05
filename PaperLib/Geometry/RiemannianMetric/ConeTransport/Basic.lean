module

public import PaperLib.Geometry.Metric.MetricCone
public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Scaled Metric Cones, Cone $L^2$ Spaces, and Pushforward Measures

This module develops the measure-theoretic and metric foundations of cone-valued $L^2$ spaces
$L^2(M, \mathcal{C}(N))$ over an arbitrary measure space $(M, m)$ and pseudometric or metric space
$N$:

1. **Scaled metric cone**: the parameter-scaled cone distance `Metric.coneScaledDist`, its
   law-of-cosines identity `Metric.coneScaledDist_sq` (using `MeasureTheory.wfrKernel`),
   bi-Lipschitz equivalence with `Metric.coneDist`, and canonical Borel measurable,
   second-countable, and complete metric structures on `Metric.MetricCone N`.
2. **Cone $L^2$ space**: `MeasureTheory.ConeL2`, radial and angular projections `hatRad` and
   `dirPart`, the $L^2$ metric `coneL2Dist`, squared integral decompositions `coneL2Dist_sq_eq`
   and `coneL2Dist_sq_eq_hatRad`, triangle inequality `coneL2Dist_triangle`, and metric
   completeness `exists_tendsto_coneL2Dist_of_cauchy`.
3. **Normalized source and pushforward measures**: the radial-square density measure
   `coneSourceMeasure` ($r^2 \, m$, independent of $\delta$) and directional pushforward measure
   `conePushforwardMeasure`, basepoint independence `conePushforwardMeasure_indep_base`, and
   Lebesgue/Bochner integration formulas.

## Main declarations

- `Metric.coneScaledDist`, `Metric.coneScaledDist_sq`, `Metric.MetricCone.dirOr`,
  `Metric.MetricCone.instMeasurableSpace`, `Metric.MetricCone.instSecondCountableTopology`,
  `Metric.MetricCone.instCompleteSpace`
- `MeasureTheory.ConeL2`, `MeasureTheory.hatRad`, `MeasureTheory.dirPart`,
  `MeasureTheory.coneL2Dist`, `MeasureTheory.coneL2Dist_sq_eq`,
  `MeasureTheory.coneL2Dist_sq_eq_hatRad`, `MeasureTheory.coneL2Dist_triangle`,
  `MeasureTheory.exists_tendsto_coneL2Dist_of_cauchy`
- `MeasureTheory.coneSourceMeasure`, `MeasureTheory.conePushforwardMeasure`,
  `MeasureTheory.isFiniteMeasure_conePushforwardMeasure`,
  `MeasureTheory.conePushforwardMeasure_constVertex`,
  `MeasureTheory.conePushforwardMeasure_indep_base`,
  `MeasureTheory.lintegral_conePushforwardMeasure`,
  `MeasureTheory.conePushforwardMeasure_eq_integral`,
  `MeasureTheory.exists_coneL2_pushforward_dirac_witness`
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

noncomputable section

/-! ### 1. Scaled Metric Cone and Borel / Complete Structure -/

namespace Metric

section ScaledCone

variable {N : Type*} [PseudoMetricSpace N]

private def ScaledBase (_c : ℝ) (Y : Type*) : Type _ := Y

private def toScaledBase (c : ℝ) {Y : Type*} (y : Y) : ScaledBase c Y := y

private def ofScaledBase (c : ℝ) {Y : Type*} (y : ScaledBase c Y) : Y := y

private instance instPseudoMetricSpaceScaledBase (c : ℝ) {Y : Type*} [PseudoMetricSpace Y] :
    PseudoMetricSpace (ScaledBase c Y) where
  dist x y := max c 0 * dist (ofScaledBase c x) (ofScaledBase c y)
  dist_self _ := by simp
  dist_comm _ _ := by simp [dist_comm]
  dist_triangle x y z := by
    have hc : 0 ≤ max c 0 := le_max_right c 0
    exact (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hc).trans_eq (mul_add _ _ _)

private lemma dist_toScaledBase {c : ℝ} (hc : 0 ≤ c) (u v : N) :
    dist (toScaledBase c u) (toScaledBase c v) = c * dist u v := by
  change max c 0 * dist u v = c * dist u v; rw [max_eq_left hc]

/-- The scaled metric cone distance $d_{\mathcal{C},\delta}$ on `Metric.MetricCone N`:
rescaling the base metric by $(2\delta)^{-1}$ and multiplying the cone distance by $2\delta$
(for $\delta > 0$, and $0$ for $\delta \le 0$). -/
def coneScaledDist (δ : ℝ) (x y : MetricCone N) : ℝ :=
  2 * max δ 0 * coneDist (x.map (toScaledBase (2 * δ)⁻¹)) (y.map (toScaledBase (2 * δ)⁻¹))

lemma coneScaledDist_nonneg (δ : ℝ) (x y : MetricCone N) : 0 ≤ coneScaledDist δ x y :=
  mul_nonneg (mul_nonneg zero_le_two (le_max_right δ 0)) (coneDist_nonneg _ _)

@[simp, grind =]
lemma coneScaledDist_self (δ : ℝ) (x : MetricCone N) : coneScaledDist δ x x = 0 := by
  simp [coneScaledDist, coneDist_self]

lemma coneScaledDist_comm (δ : ℝ) (x y : MetricCone N) :
    coneScaledDist δ x y = coneScaledDist δ y x := by
  simp only [coneScaledDist, coneDist_comm]

/-- Triangle inequality for `Metric.coneScaledDist`. -/
theorem coneScaledDist_triangle (δ : ℝ) (x y z : MetricCone N) :
    coneScaledDist δ x z ≤ coneScaledDist δ x y + coneScaledDist δ y z := by
  simp only [coneScaledDist]; rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (coneDist_triangle _ _ _)
    (mul_nonneg zero_le_two (le_max_right δ 0))

lemma coneScaledDist_vertex_vertex (δ : ℝ) :
    coneScaledDist δ (.vertex : MetricCone N) .vertex = 0 := coneScaledDist_self δ .vertex

lemma coneScaledDist_vertex_ray {δ : ℝ} (hδ : 0 ≤ δ) (u : N) (r : ℝ) (hr : 0 < r) :
    coneScaledDist δ (.vertex : MetricCone N) (.ray u r hr) = 2 * δ * r := by
  simp [coneScaledDist, max_eq_left hδ]

lemma coneScaledDist_ray_vertex {δ : ℝ} (hδ : 0 ≤ δ) (u : N) (r : ℝ) (hr : 0 < r) :
    coneScaledDist δ (.ray u r hr) (.vertex : MetricCone N) = 2 * δ * r := by
  simp [coneScaledDist, max_eq_left hδ]

lemma coneScaledDist_vertex_left {δ : ℝ} (hδ : 0 ≤ δ) (x : MetricCone N) :
    coneScaledDist δ .vertex x = 2 * δ * x.rad := by
  cases x with | vertex => simp | ray u r hr => exact coneScaledDist_vertex_ray hδ u r hr

lemma coneScaledDist_left_vertex {δ : ℝ} (hδ : 0 ≤ δ) (x : MetricCone N) :
    coneScaledDist δ x .vertex = 2 * δ * x.rad := by
  rw [coneScaledDist_comm, coneScaledDist_vertex_left hδ]

lemma coneScaledDist_ray_ray {δ : ℝ} (hδ : 0 < δ) (u v : N) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    coneScaledDist δ (.ray u r₁ h₁) (.ray v r₂ h₂) =
      Real.sqrt (4 * δ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * wfrKernel δ u v)) := by
  have h2δ : 0 < 2 * δ := by positivity
  simp only [coneScaledDist, max_eq_left hδ.le, MetricCone.map_ray, coneDist_ray_ray,
    coneAngle_def, dist_toScaledBase (inv_nonneg.2 h2δ.le), inv_mul_eq_div, ← wfrKernel_def]
  rw [← Real.sqrt_sq h2δ.le, ← Real.sqrt_mul (sq_nonneg _)]; congr 1; ring

/-- Direction projection on `Metric.MetricCone Y`, returning basepoint `u₀` at `vertex`. -/
def MetricCone.dirOr {Y : Type*} (u₀ : Y) : MetricCone Y → Y
  | .vertex => u₀
  | .ray u _ _ => u

@[simp, grind =]
lemma MetricCone.dirOr_vertex {Y : Type*} (u₀ : Y) :
    MetricCone.dirOr u₀ (.vertex : MetricCone Y) = u₀ := by rw [MetricCone.dirOr]

@[simp, grind =]
lemma MetricCone.dirOr_ray {Y : Type*} (u₀ u : Y) (r : ℝ) (hr : 0 < r) :
    MetricCone.dirOr u₀ (.ray u r hr) = u := by rw [MetricCone.dirOr]

@[simp, grind =]
lemma MetricCone.dirOr_coneScale_of_pos {Y : Type*} (u₀ : Y) {t : ℝ} (ht : 0 < t)
    (x : MetricCone Y) :
    (coneScale t x).dirOr u₀ = x.dirOr u₀ := by
  cases x with
  | vertex => simp
  | ray u r hr => simp [coneScale_ray ht]

/-- Squared law-of-cosines identity for `Metric.coneScaledDist`. -/
theorem coneScaledDist_sq {δ : ℝ} (hδ : 0 < δ) (u₀ : N) (x y : MetricCone N) :
    coneScaledDist δ x y ^ 2 =
      4 * δ ^ 2 * (x.rad ^ 2 + y.rad ^ 2 -
        2 * x.rad * y.rad * wfrKernel δ (x.dirOr u₀) (y.dirOr u₀)) := by
  cases x with
  | vertex =>
    cases y with
    | vertex => simp
    | ray v r₂ h₂ => rw [coneScaledDist_vertex_ray hδ.le]; simp; ring
  | ray u r₁ h₁ =>
    cases y with
    | vertex => rw [coneScaledDist_ray_vertex hδ.le]; simp; ring
    | ray v r₂ h₂ =>
      rw [coneScaledDist_ray_ray hδ, Real.sq_sqrt]
      · rfl
      · have := wfrKernel_le_one δ u v
        have h1 : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * wfrKernel δ u v := by
          nlinarith [sq_nonneg (r₁ - r₂), mul_pos h₁ h₂]
        positivity

/-- Homogeneity of `Metric.coneScaledDist` under nonnegative radial scaling. -/
theorem coneScaledDist_coneScale {δ t : ℝ} (ht : 0 ≤ t) (x y : MetricCone N) :
    coneScaledDist δ (coneScale t x) (coneScale t y) = t * coneScaledDist δ x y := by
  simp only [coneScaledDist, MetricCone.map_coneScale, ← MetricCone.dist_def, dist_coneScale ht]
  ring

lemma abs_sub_rad_le_coneScaledDist {δ : ℝ} (hδ : 0 ≤ δ) (x y : MetricCone N) :
    2 * δ * |x.rad - y.rad| ≤ coneScaledDist δ x y := by
  simp only [coneScaledDist, max_eq_left hδ, ← MetricCone.dist_def]
  have h1 := MetricCone.abs_sub_rad_le_dist (x.map (toScaledBase (2 * δ)⁻¹))
    (y.map (toScaledBase (2 * δ)⁻¹))
  have hrad : ∀ z : MetricCone N, (z.map (toScaledBase (2 * δ)⁻¹)).rad = z.rad := fun z ↦ by
    cases z <;> rfl
  rw [hrad, hrad] at h1
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma coneScaledDist_le_add_rad {δ : ℝ} (hδ : 0 ≤ δ) (x y : MetricCone N) :
    coneScaledDist δ x y ≤ 2 * δ * (x.rad + y.rad) := by
  simp only [coneScaledDist, max_eq_left hδ, ← MetricCone.dist_def]
  have h1 := MetricCone.dist_le_add_rad (x.map (toScaledBase (2 * δ)⁻¹))
    (y.map (toScaledBase (2 * δ)⁻¹))
  have hrad : ∀ z : MetricCone N, (z.map (toScaledBase (2 * δ)⁻¹)).rad = z.rad := fun z ↦ by
    cases z <;> rfl
  rw [hrad, hrad] at h1
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Definiteness of `Metric.coneScaledDist` over a metric space when $\delta > 0$. -/
theorem eq_of_coneScaledDist_eq_zero {Z : Type*} [MetricSpace Z] {δ : ℝ} (hδ : 0 < δ)
    {x y : MetricCone Z} (h : coneScaledDist δ x y = 0) : x = y := by
  have hrad0 : x.rad = 0 ↔ y.rad = 0 := by
    have hle := (abs_sub_rad_le_coneScaledDist hδ.le x y).trans_eq h
    have habs : |x.rad - y.rad| = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) (abs_nonneg _)
    rw [sub_eq_zero.1 (abs_eq_zero.1 habs)]
  cases x with
  | vertex =>
    cases y with
    | vertex => rfl
    | ray v r₂ h₂ => exact absurd (hrad0.1 rfl) h₂.ne'
  | ray u r₁ h₁ =>
    cases y with
    | vertex => exact absurd (hrad0.2 rfl) h₁.ne'
    | ray v r₂ h₂ =>
      have hsq : 4 * δ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * wfrKernel δ u v) = 0 := by
        have := congr_arg (· ^ 2) h; simp only [zero_pow two_ne_zero] at this
        rwa [coneScaledDist_sq hδ u] at this
      have hinner : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * wfrKernel δ u v = 0 :=
        (mul_eq_zero.1 hsq).resolve_left (by positivity)
      have hker1 : wfrKernel δ u v = 1 := by
        have hle := wfrKernel_le_one δ u v
        nlinarith [sq_nonneg (r₁ - r₂), mul_pos h₁ h₂]
      have hr_eq : r₁ = r₂ := by nlinarith [sq_nonneg (r₁ - r₂)]
      subst hr_eq
      have hmin0 : min (dist u v / (2 * δ)) Real.pi = 0 := by
        rw [wfrKernel_def] at hker1
        by_contra hne
        have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (min_le_right _ _)
          (lt_of_le_of_ne (le_min (div_nonneg dist_nonneg (by positivity)) Real.pi_nonneg)
            (Ne.symm hne))
        rw [Real.cos_zero] at hlt; linarith
      have hduv : dist u v / (2 * δ) = 0 := by
        rcases min_choice (dist u v / (2 * δ)) Real.pi with h1' | h2'
        · rwa [h1'] at hmin0
        · exfalso; rw [h2'] at hmin0; exact Real.pi_ne_zero hmin0
      have huv : u = v := dist_eq_zero.1 ((div_eq_zero_iff.1 hduv).resolve_right (by positivity))
      subst huv; rfl

private lemma lawOfCosines_eq_sq_add_sin_sq (r₁ r₂ θ : ℝ) :
    r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ =
      (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin (θ / 2) ^ 2 := by
  have h1 := Real.cos_two_mul' (θ / 2); have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h1; nlinarith

private lemma lawOfCosines_compare {a b c r₁ r₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ c * a) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    let K := max 1 (Real.pi / 2 * max 1 c)
    r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min b Real.pi) ≤
      K ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min a Real.pi)) := by
  intro K
  set θ := min a Real.pi; set θ' := min b Real.pi
  have hK1 : 1 ≤ K := le_max_left _ _; have hK2 : Real.pi / 2 * max 1 c ≤ K := le_max_right _ _
  have hθ0 : 0 ≤ θ := le_min ha Real.pi_nonneg; have hθπ : θ ≤ Real.pi := min_le_right _ _
  have hθ'0 : 0 ≤ θ' := le_min hb Real.pi_nonneg
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ'le : θ' ≤ max 1 c * θ := by
    by_cases hpi' : Real.pi ≤ a
    · rw [show θ = Real.pi from min_eq_right hpi']
      exact (min_le_right _ _).trans (le_mul_of_one_le_left Real.pi_nonneg (le_max_left _ _))
    · rw [show θ = a from min_eq_left (not_le.1 hpi').le]
      exact (min_le_left _ _).trans (hba.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha))
  have hsin : Real.sin (θ' / 2) ≤ K * Real.sin (θ / 2) := by
    have h1 : Real.sin (θ' / 2) ≤ θ' / 2 := Real.sin_le (by linarith)
    have h2 : θ / Real.pi ≤ Real.sin (θ / 2) := by
      have hmul := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
      rwa [show 2 / Real.pi * (θ / 2) = θ / Real.pi by field_simp [hpi.ne']] at hmul
    calc Real.sin (θ' / 2) ≤ max 1 c * θ / 2 := by linarith
      _ = (Real.pi / 2 * max 1 c) * (θ / Real.pi) := by field_simp [hpi.ne']
      _ ≤ K * Real.sin (θ / 2) := mul_le_mul hK2 h2 (div_nonneg hθ0 hpi.le) (by linarith)
  have hs' : 0 ≤ Real.sin (θ' / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [min_le_right b Real.pi])
  have hsin_sq : Real.sin (θ' / 2) ^ 2 ≤ K ^ 2 * Real.sin (θ / 2) ^ 2 := by
    nlinarith [sq_nonneg (K * Real.sin (θ / 2) - Real.sin (θ' / 2))]
  rw [lawOfCosines_eq_sq_add_sin_sq, lawOfCosines_eq_sq_add_sin_sq]
  have : 1 ≤ K ^ 2 := by nlinarith
  have : 0 ≤ 4 * r₁ * r₂ := by positivity
  nlinarith [sq_nonneg (r₁ - r₂)]

/-- Upper bi-Lipschitz comparison between `coneScaledDist δ` and `dist` on `MetricCone N`. -/
theorem coneScaledDist_le_mul_dist {δ : ℝ} (hδ : 0 < δ) (x y : MetricCone N) :
    coneScaledDist δ x y ≤ 2 * δ * max 1 (Real.pi / 2 * max 1 (2 * δ)⁻¹) * dist x y := by
  set K := max 1 (Real.pi / 2 * max 1 (2 * δ)⁻¹); have hK1 : 1 ≤ K := le_max_left _ _
  cases x with
  | vertex => cases y with
    | vertex => simp
    | ray v r₂ h₂ =>
      rw [coneScaledDist_vertex_ray hδ.le, MetricCone.dist_vertex_ray]
      nlinarith [mul_pos hδ h₂]
  | ray u r₁ h₁ => cases y with
    | vertex =>
      rw [coneScaledDist_ray_vertex hδ.le, MetricCone.dist_ray_vertex]
      nlinarith [mul_pos hδ h₁]
    | ray v r₂ h₂ =>
      rw [coneScaledDist_ray_ray hδ, MetricCone.dist_ray_ray, coneAngle_def,
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * δ * K), ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hcmp := lawOfCosines_compare (a := dist u v) (b := dist u v / (2 * δ))
        (c := (2 * δ)⁻¹) dist_nonneg (div_nonneg dist_nonneg (by positivity))
        (by rw [div_eq_inv_mul]) h₁.le h₂.le
      change 4 * δ ^ 2 *
        (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min (dist u v / (2 * δ)) Real.pi)) ≤ _
      calc 4 * δ ^ 2 * _ ≤ 4 * δ ^ 2 * (K ^ 2 * _) := mul_le_mul_of_nonneg_left hcmp (by positivity)
        _ = (2 * δ * K) ^ 2 * _ := by ring

/-- Lower bi-Lipschitz comparison between `dist` and `coneScaledDist δ` on `MetricCone N`. -/
theorem dist_le_mul_coneScaledDist {δ : ℝ} (hδ : 0 < δ) (x y : MetricCone N) :
    dist x y ≤ (2 * δ)⁻¹ * max 1 (Real.pi / 2 * max 1 (2 * δ)) * coneScaledDist δ x y := by
  set K := max 1 (Real.pi / 2 * max 1 (2 * δ)); have hK1 : 1 ≤ K := le_max_left _ _
  have h2δ : 0 < 2 * δ := by positivity
  cases x with
  | vertex => cases y with
    | vertex => simp
    | ray v r₂ h₂ =>
      rw [coneScaledDist_vertex_ray hδ.le, MetricCone.dist_vertex_ray]
      rw [show (2 * δ)⁻¹ * K * (2 * δ * r₂) = K * r₂ by field_simp [h2δ.ne']]; nlinarith
  | ray u r₁ h₁ => cases y with
    | vertex =>
      rw [coneScaledDist_ray_vertex hδ.le, MetricCone.dist_ray_vertex]
      rw [show (2 * δ)⁻¹ * K * (2 * δ * r₁) = K * r₁ by field_simp [h2δ.ne']]; nlinarith
    | ray v r₂ h₂ =>
      rw [coneScaledDist_ray_ray hδ, MetricCone.dist_ray_ray, coneAngle_def,
        ← Real.sqrt_sq (by positivity : 0 ≤ (2 * δ)⁻¹ * K), ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hcmp := lawOfCosines_compare (a := dist u v / (2 * δ)) (b := dist u v)
        (c := 2 * δ) (div_nonneg dist_nonneg h2δ.le) dist_nonneg
        (by field_simp [h2δ.ne']; rfl) h₁.le h₂.le
      have hfac : ((2 * δ)⁻¹ * K) ^ 2 * (4 * δ ^ 2) = K ^ 2 := by field_simp [h2δ.ne']; ring
      change r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (min (dist u v) Real.pi) ≤
        ((2 * δ)⁻¹ * K) ^ 2 * (4 * δ ^ 2 * _)
      rw [← mul_assoc, hfac]; exact hcmp

/-- Joint continuity of `Metric.coneScaledDist δ` on `MetricCone N × MetricCone N`. -/
theorem continuous_coneScaledDist (δ : ℝ) :
    Continuous (fun p : MetricCone N × MetricCone N ↦ coneScaledDist δ p.1 p.2) := by
  by_cases hδ : 0 < δ
  · set C := 2 * δ * max 1 (Real.pi / 2 * max 1 (2 * δ)⁻¹)
    refine continuous_iff_continuousAt.2 fun ⟨x₀, y₀⟩ ↦ Metric.continuousAt_iff.2 fun ε hε ↦
      ⟨ε / (2 * (C + 1)), by positivity, fun ⟨x, y⟩ hxy ↦ ?_⟩
    have hx := coneScaledDist_le_mul_dist hδ x x₀
    have hy := coneScaledDist_le_mul_dist hδ y y₀
    have hdx : dist x x₀ < ε / (2 * (C + 1)) := (le_max_left _ _).trans_lt hxy
    have hdy : dist y y₀ < ε / (2 * (C + 1)) := (le_max_right _ _).trans_lt hxy
    have t1 := coneScaledDist_triangle δ x x₀ y; have t2 := coneScaledDist_triangle δ x₀ y₀ y
    have t3 := coneScaledDist_triangle δ x₀ x y₀; have t4 := coneScaledDist_triangle δ x y y₀
    rw [coneScaledDist_comm δ y₀ y] at t2; rw [coneScaledDist_comm δ x₀ x] at t3
    have hC : 0 ≤ C := by positivity
    have hpos : 0 < C + 1 := by linarith
    have hlt : C * (ε / (2 * (C + 1))) < ε / 2 := by
      have : C / (C + 1) < 1 := (div_lt_one hpos).2 (by linarith)
      rw [show C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) by field_simp [hpos.ne']]
      nlinarith
    rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith
  · simp_rw [show ∀ p : MetricCone N × MetricCone N, coneScaledDist δ p.1 p.2 = 0 from
      fun p ↦ by simp [coneScaledDist, max_eq_right (not_lt.1 hδ)]]
    exact continuous_const

end ScaledCone

namespace MetricCone

/-- Canonical Borel measurable space on `Metric.MetricCone Y`. -/
instance instMeasurableSpace {Y : Type*} [PseudoMetricSpace Y] :
    MeasurableSpace (MetricCone Y) := borel (MetricCone Y)

/-- Canonical `BorelSpace` instance on `Metric.MetricCone Y`. -/
instance instBorelSpace {Y : Type*} [PseudoMetricSpace Y] :
    BorelSpace (MetricCone Y) := ⟨rfl⟩

lemma lipschitzWith_rad {Y : Type*} [PseudoMetricSpace Y] :
    LipschitzWith 1 (rad : MetricCone Y → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_sub_rad_le_dist x y

lemma continuous_rad {Y : Type*} [PseudoMetricSpace Y] : Continuous (rad : MetricCone Y → ℝ) :=
  lipschitzWith_rad.continuous

lemma measurable_rad {Y : Type*} [PseudoMetricSpace Y] : Measurable (rad : MetricCone Y → ℝ) :=
  continuous_rad.measurable

@[simp, grind =]
lemma rad_coneScale {Y : Type*} (t : ℝ) (x : MetricCone Y) :
    (coneScale t x).rad = max t 0 * x.rad := by
  cases x with
  | vertex => simp
  | ray u r hr =>
    by_cases ht : 0 < t
    · simp [coneScale_ray ht, max_eq_left ht.le]
    · simp [coneScale_of_nonpos (not_lt.1 ht), max_eq_right (not_lt.1 ht)]

private lemma two_sqrt_mul_sin_half_le_dist {Y : Type*} [PseudoMetricSpace Y]
    {u v : Y} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    2 * Real.sqrt (r₁ * r₂) * (coneAngle u v / Real.pi) ≤ dist (ray u r₁ h₁) (ray v r₂ h₂) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlow : coneAngle u v / Real.pi ≤ Real.sin (coneAngle u v / 2) := by
    have hmul := Real.mul_le_sin (by linarith [coneAngle_nonneg u v] : 0 ≤ coneAngle u v / 2)
      (by linarith [coneAngle_le_pi u v] : coneAngle u v / 2 ≤ Real.pi / 2)
    rwa [show 2 / Real.pi * (coneAngle u v / 2) = coneAngle u v / Real.pi by
      field_simp [hpi.ne']] at hmul
  have hs0 : 0 ≤ Real.sin (coneAngle u v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [coneAngle_nonneg u v])
      (by linarith [coneAngle_le_pi u v])
  refine (mul_le_mul_of_nonneg_left hlow (by positivity)).trans ?_
  rw [dist_ray_ray, lawOfCosines_eq_sq_add_sin_sq,
    ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (r₁ * r₂) * Real.sin (coneAngle u v / 2))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos h₁ h₂).le]
  linarith [sq_nonneg (r₁ - r₂)]

private lemma dist_ray_ray_same_rad_le {Y : Type*} [PseudoMetricSpace Y]
    (u v : Y) {r : ℝ} (hr : 0 < r) :
    dist (ray u r hr) (ray v r hr) ≤ r * dist u v := by
  rw [dist_ray_ray, lawOfCosines_eq_sq_add_sin_sq]
  have hs0 : 0 ≤ Real.sin (coneAngle u v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [coneAngle_nonneg u v])
      (by linarith [coneAngle_le_pi u v, Real.pi_pos])
  rw [show (r - r) ^ 2 + 4 * r * r * Real.sin (coneAngle u v / 2) ^ 2 =
    (2 * r * Real.sin (coneAngle u v / 2)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h1 : Real.sin (coneAngle u v / 2) ≤ dist u v / 2 :=
    (Real.sin_le (by linarith [coneAngle_nonneg u v])).trans (by linarith [coneAngle_le_dist u v])
  nlinarith

/-- Continuity of `Metric.coneScale` jointly on `ℝ × MetricCone Y`. -/
lemma continuous_coneScale_prod {Y : Type*} [PseudoMetricSpace Y] :
    Continuous (fun p : ℝ × MetricCone Y ↦ coneScale p.1 p.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  set M := max |t₀| 1 + x₀.rad + 1
  have hM : 0 < M := by linarith [le_max_right |t₀| 1, rad_nonneg x₀]
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (by positivity), fun ⟨t, x⟩ htx ↦ ?_⟩
  have ht : |t - t₀| < min 1 (ε / (2 * M)) := by
    simpa [Real.dist_eq] using (le_max_left _ _).trans_lt htx
  have hx : dist x x₀ < min 1 (ε / (2 * M)) := (le_max_right _ _).trans_lt htx
  have h1 : dist (coneScale t x) (coneScale t x₀) ≤ max t 0 * dist x x₀ := by
    by_cases htp : 0 ≤ t
    · rw [dist_coneScale htp, max_eq_left htp]
    · simp [coneScale_of_nonpos (not_le.1 htp).le, max_eq_right (not_le.1 htp).le]
  have h2 : dist (coneScale t x₀) (coneScale t₀ x₀) ≤ |t - t₀| * x₀.rad := by
    cases x₀ with
    | vertex => simp
    | ray u r hr =>
      simp only [rad_ray]
      by_cases htp : 0 < t <;> by_cases ht0p : 0 < t₀
      · rw [coneScale_ray htp, coneScale_ray ht0p, dist_ray_same_dir, ← sub_mul, abs_mul,
          abs_of_pos hr]
      · rw [coneScale_ray htp, coneScale_of_nonpos (not_lt.1 ht0p), dist_ray_vertex]
        have := not_lt.1 ht0p; nlinarith [le_abs_self (t - t₀)]
      · rw [coneScale_of_nonpos (not_lt.1 htp), coneScale_ray ht0p, dist_vertex_ray]
        have := not_lt.1 htp; nlinarith [neg_le_abs (t - t₀)]
      · simp [coneScale_of_nonpos (not_lt.1 htp), coneScale_of_nonpos (not_lt.1 ht0p),
          mul_nonneg (abs_nonneg _) hr.le]
  have hmax : max t 0 ≤ M := by
    refine max_le ?_ hM.le
    have hsub := abs_sub_abs_le_abs_sub t t₀
    have htle := le_abs_self t
    linarith [ht.trans_le (min_le_left _ _), le_max_left |t₀| 1, rad_nonneg x₀]
  have hle1 : max t 0 * dist x x₀ < ε / 2 :=
    (mul_le_mul_of_nonneg_right hmax dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) hM).trans_eq
        (by field_simp [hM.ne'])
  have hle2 : |t - t₀| * x₀.rad < ε / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith [le_max_right |t₀| 1]) (abs_nonneg _)).trans_lt <|
      (mul_lt_mul_of_pos_right (ht.trans_le (min_le_right _ _)) hM).trans_eq
        (by field_simp [hM.ne'])
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Measurability of `MetricCone.dirOr u₀` with respect to Borel σ-algebras. -/
lemma measurable_dirOr {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (u₀ : Y) : Measurable (dirOr u₀ : MetricCone Y → Y) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hopen : IsOpen {x : MetricCone Y | x ≠ .vertex ∧ dirOr u₀ x ∈ U} := by
    refine Metric.isOpen_iff.2 fun x hx ↦ ?_
    cases x with
    | vertex => exact absurd rfl hx.1
    | ray u r hr =>
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU u hx.2
      set η := min (r / 2) (r * min ε Real.pi / Real.pi)
      have hmin_pos : 0 < min ε Real.pi := lt_min hε hpi
      refine ⟨η, lt_min (by positivity) (by positivity), fun y hy ↦ ?_⟩
      cases y with
      | vertex =>
        rw [Metric.mem_ball, dist_vertex_ray] at hy
        linarith [min_le_left (r / 2) (r * min ε Real.pi / Real.pi)]
      | ray v s hs =>
        refine ⟨ray_ne_vertex _ _ _, hball ?_⟩
        rw [Metric.mem_ball] at hy ⊢
        simp only [dirOr_ray]
        have hsub : |s - r| < r / 2 :=
          (abs_sub_le_coneDist_ray_ray v u hs hr).trans_lt (hy.trans_le (min_le_left _ _))
        have hsr : r / 2 ≤ Real.sqrt (s * r) := by
          rw [Real.le_sqrt (by positivity) (mul_pos hs hr).le]; nlinarith [(abs_lt.1 hsub).1]
        have hbd := (two_sqrt_mul_sin_half_le_dist hs hr).trans_lt (hy.trans_le (min_le_right _ _))
        have hle1 : r * (coneAngle v u / Real.pi) ≤
            2 * Real.sqrt (s * r) * (coneAngle v u / Real.pi) := by
          have hnn : 0 ≤ coneAngle v u / Real.pi := div_nonneg (coneAngle_nonneg v u) hpi.le
          exact mul_le_mul_of_nonneg_right (by linarith) hnn
        have h1 : r * (coneAngle v u / Real.pi) < r * (min ε Real.pi / Real.pi) :=
          (hle1.trans_lt hbd).trans_eq (mul_div_assoc r (min ε Real.pi) Real.pi)
        have hang : coneAngle v u < min ε Real.pi :=
          (div_lt_div_iff_of_pos_right hpi).1 (lt_of_mul_lt_mul_left h1 hr.le)
        rw [coneAngle_def] at hang
        by_cases hle_pi : dist v u ≤ Real.pi
        · rw [min_eq_left hle_pi] at hang; exact hang.trans_le (min_le_left _ _)
        · exfalso; rw [min_eq_right (not_le.1 hle_pi).le] at hang
          exact lt_irrefl _ (hang.trans_le (min_le_right _ _))
  have hv_closed : IsClosed ({.vertex} : Set (MetricCone Y)) :=
    (show ({.vertex} : Set (MetricCone Y)) = rad ⁻¹' {0} by ext x; simp [rad_eq_zero_iff]) ▸
      isClosed_singleton.preimage continuous_rad
  by_cases hu₀ : u₀ ∈ U
  · exact (show dirOr u₀ ⁻¹' U = {.vertex} ∪ {x | x ≠ .vertex ∧ dirOr u₀ x ∈ U} by
      ext x; cases x <;> simp [hu₀]) ▸ hv_closed.measurableSet.union hopen.measurableSet
  · exact (show dirOr u₀ ⁻¹' U = {x | x ≠ .vertex ∧ dirOr u₀ x ∈ U} by
      ext x; cases x <;> simp [hu₀]) ▸ hopen.measurableSet

/-- Second countability of `Metric.MetricCone Y` when `Y` is second countable. -/
instance instSecondCountableTopology {Y : Type*} [PseudoMetricSpace Y]
    [SecondCountableTopology Y] : SecondCountableTopology (MetricCone Y) := by
  have : SeparableSpace (MetricCone Y) := by
    rw [separableSpace_iff]
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
    refine ⟨{.vertex} ∪ (fun p : Y × ℚ ↦ coneGeodesicRay p.1 (p.2 : ℝ)) '' (D ×ˢ univ),
      (countable_singleton _).union ((hDc.prod countable_univ).image _), fun x ↦ ?_⟩
    rw [Metric.mem_closure_iff]; intro ε hε
    cases x with
    | vertex => exact ⟨.vertex, Or.inl rfl, by simpa using hε⟩
    | ray u r hr =>
      obtain ⟨q, hq_lo, hq_hi⟩ :=
        exists_rat_btwn (max_lt (half_lt_self hr) (sub_lt_self r (half_pos hε)))
      have hq_pos : (0 : ℝ) < q :=
        lt_of_lt_of_le (half_pos hr) ((le_max_left _ _).trans hq_lo.le)
      obtain ⟨v, hvD, huv⟩ := Metric.mem_closure_iff.1 (hDd u) (ε / (2 * (r + 1))) (by positivity)
      refine ⟨coneGeodesicRay v (q : ℝ), Or.inr ⟨(v, q), ⟨hvD, trivial⟩, rfl⟩, ?_⟩
      rw [coneGeodesicRay_of_pos v hq_pos]
      have hsub : r - ε / 2 < q := (le_max_right _ _).trans_lt hq_lo
      have h1 : dist (ray u r hr) (ray u (q : ℝ) hq_pos) < ε / 2 := by
        rw [dist_ray_same_dir, abs_of_pos (by linarith)]
        linarith
      have hqr : (q : ℝ) ≤ r + 1 := by linarith
      have h2 : dist (ray u (q : ℝ) hq_pos) (ray v (q : ℝ) hq_pos) < ε / 2 :=
        (dist_ray_ray_same_rad_le u v hq_pos).trans_lt <|
          (mul_le_mul_of_nonneg_right hqr dist_nonneg).trans_lt <|
            (mul_lt_mul_of_pos_left huv (by positivity : 0 < r + 1)).trans_eq
              (by field_simp [(by positivity : r + 1 ≠ 0)])
      exact (dist_triangle _ _ _).trans_lt (by linarith)
  exact UniformSpace.secondCountable_of_separable (MetricCone Y)

/-- Completeness of `Metric.MetricCone Y` when `Y` is a complete metric space. -/
instance instCompleteSpace {Y : Type*} [MetricSpace Y] [CompleteSpace Y] :
    CompleteSpace (MetricCone Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hrad_cauchy : CauchySeq (fun n ↦ (u n).rad) :=
    lipschitzWith_rad.uniformContinuous.comp_cauchySeq hu
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hrad_cauchy
  have hr_nonneg : 0 ≤ r := ge_of_tendsto' hr fun n ↦ rad_nonneg (u n)
  rcases hr_nonneg.eq_or_lt with rfl | hr_pos
  · refine ⟨.vertex, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hr ε hε
    exact ⟨N, fun n hn ↦ by
      simpa [dist_left_vertex, Real.dist_eq, abs_of_nonneg (rad_nonneg _)] using hN n hn⟩
  · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hr (r / 2) (half_pos hr_pos)
    have hrad_lo : ∀ n ≥ N₀, r / 2 < (u n).rad := fun n hn ↦ by
      have := hN₀ n hn; rw [Real.dist_eq, abs_lt] at this; linarith
    have hN₀_ne : u N₀ ≠ .vertex := by
      intro hv; have := hrad_lo N₀ le_rfl; rw [hv, rad_vertex] at this; linarith
    have hN₀_ex : ∃ y₀ : Y, True := by
      cases h : u N₀ with
      | vertex => exact absurd h hN₀_ne
      | ray y _ _ => exact ⟨y, trivial⟩
    let dir (n : ℕ) : Y := (u n).dirOr hN₀_ex.choose
    have hdir_eq : ∀ n ≥ N₀, ∃ h : 0 < (u n).rad, u n = .ray (dir n) (u n).rad h := fun n hn ↦ by
      have hpos := lt_trans (half_pos hr_pos) (hrad_lo n hn)
      cases h : u n with
      | vertex => simp [h] at hpos
      | ray y s hs => exact ⟨by simpa [h] using hs, by simp [dir, h]⟩
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdir_cauchy : CauchySeq dir := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      set η := min ε Real.pi
      have hη_pos : 0 < η := lt_min hε hpi
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hu (r * η / Real.pi) (by positivity)
      refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
      obtain ⟨hpm, hEqm⟩ := hdir_eq m ((le_max_left _ _).trans hm)
      obtain ⟨hpn, hEqn⟩ := hdir_eq n ((le_max_left _ _).trans hn)
      have hd := hN₁ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
      rw [hEqm, hEqn] at hd
      have hsr : r / 2 ≤ Real.sqrt ((u m).rad * (u n).rad) := by
        rw [Real.le_sqrt (by positivity) (mul_pos hpm hpn).le]
        have := hrad_lo m ((le_max_left _ _).trans hm)
        have := hrad_lo n ((le_max_left _ _).trans hn); nlinarith
      have hbd := (two_sqrt_mul_sin_half_le_dist hpm hpn).trans_lt hd
      have hle1 : r * (coneAngle (dir m) (dir n) / Real.pi) ≤
          2 * Real.sqrt ((u m).rad * (u n).rad) * (coneAngle (dir m) (dir n) / Real.pi) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (coneAngle_nonneg _ _) hpi.le)
      have h1 : r * (coneAngle (dir m) (dir n) / Real.pi) < r * (η / Real.pi) :=
        (hle1.trans_lt hbd).trans_eq (mul_div_assoc r η Real.pi)
      have hang : coneAngle (dir m) (dir n) < η :=
        (div_lt_div_iff_of_pos_right hpi).1 (lt_of_mul_lt_mul_left h1 hr_pos.le)
      rw [coneAngle_def] at hang
      by_cases hle_pi : dist (dir m) (dir n) ≤ Real.pi
      · rw [min_eq_left hle_pi] at hang; exact hang.trans_le (min_le_left _ _)
      · exfalso; rw [min_eq_right (not_le.1 hle_pi).le] at hang
        exact lt_irrefl _ (hang.trans_le (min_le_right _ _))
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hdir_cauchy
    refine ⟨.ray y r hr_pos, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hr (min (ε / 2) (r / 2))
      (lt_min (half_pos hε) (half_pos hr_pos))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hy (ε / (2 * (r + 1))) (by positivity)
    refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
    obtain ⟨hpn, hEqn⟩ := hdir_eq n ((le_max_left _ _).trans hn)
    rw [hEqn]
    have hn1 : dist (u n).rad r < min (ε / 2) (r / 2) :=
      hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have h1 : dist (ray (dir n) (u n).rad hpn) (ray (dir n) r hr_pos) < ε / 2 := by
      rw [dist_ray_same_dir]; rw [Real.dist_eq] at hn1
      exact hn1.trans_le (min_le_left _ _)
    have hr1 : r ≤ r + 1 := by linarith
    have hn2 : dist (dir n) y < ε / (2 * (r + 1)) :=
      hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have h2 : dist (ray (dir n) r hr_pos) (ray y r hr_pos) < ε / 2 :=
      (dist_ray_ray_same_rad_le (dir n) y hr_pos).trans_lt <|
        (mul_le_mul_of_nonneg_right hr1 dist_nonneg).trans_lt <|
          (mul_lt_mul_of_pos_left hn2 (by positivity : 0 < r + 1)).trans_eq
            (by field_simp [(by positivity : r + 1 ≠ 0)])
    exact (dist_triangle _ _ _).trans_lt (by linarith)

end MetricCone

end Metric

/-! ### 2. Cone $L^2(M, \mathcal{C}(N))$ and Pushforward Measures -/

namespace MeasureTheory

section ConeL2Def

variable {M N : Type*} [MeasurableSpace M] [PseudoMetricSpace N]

/-- The space $L^2(M, \mathcal{C}(N))$ of measurable cone-valued maps with square-integrable
radial coordinate. -/
structure ConeL2 (m : Measure M) where
  /-- The underlying cone-valued map on `M`. -/
  toFun : M → MetricCone N
  /-- Borel measurability of `toFun`. -/
  measurable_toFun : Measurable toFun
  /-- Square-integrability of the radial coordinate against `m`. -/
  integrable_rad_sq : Integrable (fun x ↦ (toFun x).rad ^ 2) m

/-- Function coercion on `MeasureTheory.ConeL2`. -/
instance instCoeFunConeL2 {m : Measure M} :
    CoeFun (ConeL2 (N := N) m) (fun _ ↦ M → MetricCone N) := ⟨ConeL2.toFun⟩

@[ext]
lemma ConeL2.ext {m : Measure M} {q₁ q₂ : ConeL2 (N := N) m} (h : ∀ x, q₁ x = q₂ x) :
    q₁ = q₂ := by
  cases q₁; cases q₂; congr; funext x; exact h x

/-- The constant vertex cone map in `ConeL2 m`. -/
def ConeL2.constVertex (m : Measure M) : ConeL2 (N := N) m where
  toFun _ := .vertex
  measurable_toFun := measurable_const
  integrable_rad_sq := by simp

@[simp, grind =]
lemma ConeL2.constVertex_apply (m : Measure M) (x : M) :
    (ConeL2.constVertex (N := N) m) x = .vertex := by rw [ConeL2.constVertex]

variable {m : Measure M}

/-- The rescaled radial coordinate $\hat r(x) = 2\delta \, (q(x)).\mathrm{rad}$. -/
def hatRad (δ : ℝ) (q : ConeL2 (N := N) m) (x : M) : ℝ := 2 * δ * (q x).rad

lemma hatRad_def (δ : ℝ) (q : ConeL2 (N := N) m) (x : M) : hatRad δ q x = 2 * δ * (q x).rad := by
  rw [hatRad]

@[simp, grind =]
lemma hatRad_constVertex (δ : ℝ) (x : M) :
    hatRad δ (ConeL2.constVertex (N := N) m) x = 0 := by simp [hatRad_def]

lemma hatRad_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (q : ConeL2 (N := N) m) (x : M) : 0 ≤ hatRad δ q x := by
  rw [hatRad_def]; exact mul_nonneg (by positivity) (MetricCone.rad_nonneg (q x))

lemma measurable_rad_comp (q : ConeL2 (N := N) m) : Measurable (fun x ↦ (q x).rad) :=
  MetricCone.measurable_rad.comp q.measurable_toFun

lemma measurable_hatRad (δ : ℝ) (q : ConeL2 (N := N) m) : Measurable (hatRad δ q) :=
  (measurable_rad_comp q).const_mul (2 * δ)

lemma integrable_hatRad_sq (δ : ℝ) (q : ConeL2 (N := N) m) :
    Integrable (fun x ↦ hatRad δ q x ^ 2) m := by
  have heq : (fun x ↦ hatRad δ q x ^ 2) = fun x ↦ (4 * δ ^ 2) * (q x).rad ^ 2 := by
    funext x; simp only [hatRad_def]; ring
  rw [heq]; exact q.integrable_rad_sq.const_mul (4 * δ ^ 2)

/-- Direction part of a `ConeL2` map, defaulting to `u₀` at `vertex`. -/
def dirPart (q : ConeL2 (N := N) m) (u₀ : N) (x : M) : N := (q x).dirOr u₀

lemma dirPart_def (q : ConeL2 (N := N) m) (u₀ : N) (x : M) : dirPart q u₀ x = (q x).dirOr u₀ := by
  rw [dirPart]

@[simp, grind =]
lemma dirPart_constVertex (u₀ : N) (x : M) :
    dirPart (ConeL2.constVertex (N := N) m) u₀ x = u₀ := by simp [dirPart_def]

lemma measurable_dirPart [MeasurableSpace N] [BorelSpace N] (q : ConeL2 (N := N) m) (u₀ : N) :
    Measurable (dirPart q u₀) := (MetricCone.measurable_dirOr u₀).comp q.measurable_toFun

/-- The $L^2$ cone distance between two elements of `ConeL2 m`. -/
def coneL2Dist (δ : ℝ) (q₁ q₂ : ConeL2 (N := N) m) : ℝ :=
  Real.sqrt (∫ x, coneScaledDist δ (q₁ x) (q₂ x) ^ 2 ∂m)

lemma coneL2Dist_def (δ : ℝ) (q₁ q₂ : ConeL2 (N := N) m) :
    coneL2Dist δ q₁ q₂ = Real.sqrt (∫ x, coneScaledDist δ (q₁ x) (q₂ x) ^ 2 ∂m) := by
  rw [coneL2Dist]

lemma coneL2Dist_nonneg (δ : ℝ) (q₁ q₂ : ConeL2 (N := N) m) : 0 ≤ coneL2Dist δ q₁ q₂ := by
  rw [coneL2Dist_def]; exact Real.sqrt_nonneg _

@[simp, grind =]
lemma coneL2Dist_self (δ : ℝ) (q : ConeL2 (N := N) m) : coneL2Dist δ q q = 0 := by
  simp [coneL2Dist_def]

lemma coneL2Dist_comm (δ : ℝ) (q₁ q₂ : ConeL2 (N := N) m) :
    coneL2Dist δ q₁ q₂ = coneL2Dist δ q₂ q₁ := by simp only [coneL2Dist_def, coneScaledDist_comm]

lemma coneL2Dist_constVertex_left {δ : ℝ} (hδ : 0 ≤ δ) (q : ConeL2 (N := N) m) :
    coneL2Dist δ (ConeL2.constVertex m) q =
      2 * δ * Real.sqrt (∫ x, (q x).rad ^ 2 ∂m) := by
  rw [coneL2Dist_def]
  have heq : (fun x ↦ coneScaledDist δ ((ConeL2.constVertex m) x) (q x) ^ 2) =
      fun x ↦ (2 * δ) ^ 2 * (q x).rad ^ 2 := by
    funext x; simp [coneScaledDist_vertex_left hδ]; ring
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

lemma coneL2Dist_constVertex_right {δ : ℝ} (hδ : 0 ≤ δ) (q : ConeL2 (N := N) m) :
    coneL2Dist δ q (ConeL2.constVertex m) =
      2 * δ * Real.sqrt (∫ x, (q x).rad ^ 2 ∂m) := by
  rw [coneL2Dist_comm, coneL2Dist_constVertex_left hδ]

lemma measurable_coneScaledDist_comp [SecondCountableTopology N] (δ : ℝ)
    (q₁ q₂ : ConeL2 (N := N) m) :
    Measurable (fun x ↦ coneScaledDist δ (q₁ x) (q₂ x)) :=
  (continuous_coneScaledDist δ).measurable.comp (q₁.measurable_toFun.prodMk q₂.measurable_toFun)

lemma integrable_coneScaledDist_sq [SecondCountableTopology N] {δ : ℝ} (hδ : 0 ≤ δ)
    (q₁ q₂ : ConeL2 (N := N) m) :
    Integrable (fun x ↦ coneScaledDist δ (q₁ x) (q₂ x) ^ 2) m := by
  have hdom : Integrable (fun x ↦ 8 * δ ^ 2 * ((q₁ x).rad ^ 2 + (q₂ x).rad ^ 2)) m :=
    (q₁.integrable_rad_sq.add q₂.integrable_rad_sq).const_mul (8 * δ ^ 2)
  refine hdom.mono' ((measurable_coneScaledDist_comp δ q₁ q₂).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (coneScaledDist_nonneg _ _ _)
    (coneScaledDist_le_add_rad hδ (q₁ x) (q₂ x)) 2
  nlinarith [sq_nonneg ((q₁ x).rad - (q₂ x).rad)]

lemma integrable_rad_mul_wfrKernel [SecondCountableTopology N] (δ : ℝ) (u₀ : N)
    (q₁ q₂ : ConeL2 (N := N) m) :
    Integrable (fun x ↦
      (q₁ x).rad * (q₂ x).rad * wfrKernel δ (dirPart q₁ u₀ x) (dirPart q₂ u₀ x)) m := by
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have hmeas : Measurable (fun x ↦
      (q₁ x).rad * (q₂ x).rad * wfrKernel δ (dirPart q₁ u₀ x) (dirPart q₂ u₀ x)) :=
    ((measurable_rad_comp q₁).mul (measurable_rad_comp q₂)).mul
      ((continuous_wfrKernel δ).measurable2 (measurable_dirPart q₁ u₀) (measurable_dirPart q₂ u₀))
  have hdom : Integrable (fun x ↦ (q₁ x).rad ^ 2 + (q₂ x).rad ^ 2) m :=
    q₁.integrable_rad_sq.add q₂.integrable_rad_sq
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (MetricCone.rad_nonneg _),
    abs_of_nonneg (MetricCone.rad_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left (abs_wfrKernel_le_one δ (dirPart q₁ u₀ x) (dirPart q₂ u₀ x))
    (mul_nonneg (MetricCone.rad_nonneg (q₁ x)) (MetricCone.rad_nonneg (q₂ x)))
  nlinarith [sq_nonneg ((q₁ x).rad - (q₂ x).rad)]

/-- Explicit squared formula for `MeasureTheory.coneL2Dist` in terms of unscaled radial
coordinates `(q x).rad` and factor $4\delta^2$. -/
theorem coneL2Dist_sq_eq {δ : ℝ} (hδ : 0 < δ) (u₀ : N) (q₁ q₂ : ConeL2 (N := N) m) :
    coneL2Dist δ q₁ q₂ ^ 2 =
      4 * δ ^ 2 * ∫ x, ((q₁ x).rad ^ 2 + (q₂ x).rad ^ 2 -
        2 * (q₁ x).rad * (q₂ x).rad *
          wfrKernel δ (dirPart q₁ u₀ x) (dirPart q₂ u₀ x)) ∂m := by
  rw [coneL2Dist_def, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [coneScaledDist_sq hδ u₀ (q₁ x) (q₂ x), dirPart_def, dirPart_def]

/-- Explicit squared formula for `MeasureTheory.coneL2Dist` in terms of rescaled radial
coordinates `hatRad δ`. -/
theorem coneL2Dist_sq_eq_hatRad {δ : ℝ} (hδ : 0 < δ) (u₀ : N) (q₁ q₂ : ConeL2 (N := N) m) :
    coneL2Dist δ q₁ q₂ ^ 2 =
      ∫ x, (hatRad δ q₁ x ^ 2 + hatRad δ q₂ x ^ 2 -
        2 * hatRad δ q₁ x * hatRad δ q₂ x *
          wfrKernel δ (dirPart q₁ u₀ x) (dirPart q₂ u₀ x)) ∂m := by
  rw [coneL2Dist_def, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [coneScaledDist_sq hδ u₀ (q₁ x) (q₂ x), hatRad_def, hatRad_def, dirPart_def, dirPart_def]; ring

/-- Split squared formula for `MeasureTheory.coneL2Dist` into separate mass and correlation
integrals when `N` is second countable. -/
theorem coneL2Dist_sq_eq_add_sub [SecondCountableTopology N] {δ : ℝ} (hδ : 0 < δ) (u₀ : N)
    (q₁ q₂ : ConeL2 (N := N) m) :
    coneL2Dist δ q₁ q₂ ^ 2 =
      4 * δ ^ 2 * ((∫ x, (q₁ x).rad ^ 2 ∂m) + (∫ x, (q₂ x).rad ^ 2 ∂m) -
        2 * ∫ x, (q₁ x).rad * (q₂ x).rad *
          wfrKernel δ (dirPart q₁ u₀ x) (dirPart q₂ u₀ x) ∂m) := by
  rw [coneL2Dist_sq_eq hδ u₀ q₁ q₂]
  have hint12 : Integrable (fun x ↦ (q₁ x).rad ^ 2 + (q₂ x).rad ^ 2) m :=
    q₁.integrable_rad_sq.add q₂.integrable_rad_sq
  have hint_cross := integrable_rad_mul_wfrKernel δ u₀ q₁ q₂
  have heq : (fun x ↦ (q₁ x).rad ^ 2 + (q₂ x).rad ^ 2 -
      2 * (q₁ x).rad * (q₂ x).rad * wfrKernel δ (dirPart q₁ u₀ x) (dirPart q₂ u₀ x)) =
      fun x ↦ ((q₁ x).rad ^ 2 + (q₂ x).rad ^ 2) -
        2 * ((q₁ x).rad * (q₂ x).rad * wfrKernel δ (dirPart q₁ u₀ x) (dirPart q₂ u₀ x)) := by
    funext x; ring
  rw [heq, integral_sub hint12 (hint_cross.const_mul 2),
    integral_add q₁.integrable_rad_sq q₂.integrable_rad_sq, integral_const_mul]

private lemma eLpNorm_two_eq_ofReal_sqrt {f : M → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : Measurable f) (hfi : Integrable (fun x ↦ f x ^ 2) m) :
    eLpNorm f 2 m = ENNReal.ofReal (Real.sqrt (∫ x, f x ^ 2 ∂m)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have heq : (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (f x ^ 2) := by
    funext x
    rw [← ofReal_norm, Real.norm_of_nonneg (hf0 x), ENNReal.rpow_two, sq, sq,
      ENNReal.ofReal_mul (hf0 x)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun x ↦ sq_nonneg _),
    Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num), one_div]

/-- Triangle inequality for `MeasureTheory.coneL2Dist`. -/
theorem coneL2Dist_triangle [SecondCountableTopology N] {δ : ℝ} (hδ : 0 ≤ δ)
    (q₁ q₂ q₃ : ConeL2 (N := N) m) :
    coneL2Dist δ q₁ q₃ ≤ coneL2Dist δ q₁ q₂ + coneL2Dist δ q₂ q₃ := by
  let f := fun x ↦ coneScaledDist δ (q₁ x) (q₂ x)
  let g := fun x ↦ coneScaledDist δ (q₂ x) (q₃ x)
  let h := fun x ↦ coneScaledDist δ (q₁ x) (q₃ x)
  have h1 := eLpNorm_two_eq_ofReal_sqrt (fun x ↦ coneScaledDist_nonneg _ _ _)
    (measurable_coneScaledDist_comp δ q₁ q₂) (integrable_coneScaledDist_sq hδ q₁ q₂)
  have h2 := eLpNorm_two_eq_ofReal_sqrt (fun x ↦ coneScaledDist_nonneg _ _ _)
    (measurable_coneScaledDist_comp δ q₂ q₃) (integrable_coneScaledDist_sq hδ q₂ q₃)
  have h3 := eLpNorm_two_eq_ofReal_sqrt (fun x ↦ coneScaledDist_nonneg _ _ _)
    (measurable_coneScaledDist_comp δ q₁ q₃) (integrable_coneScaledDist_sq hδ q₁ q₃)
  have hmono : eLpNorm h 2 m ≤ eLpNorm (f + g) 2 m :=
    eLpNorm_mono_real (measurable_coneScaledDist_comp δ q₁ q₃).aestronglyMeasurable fun x ↦ by
      rw [Real.norm_of_nonneg (coneScaledDist_nonneg _ _ _)]; exact coneScaledDist_triangle δ _ _ _
  have htri := hmono.trans (eLpNorm_add_le (f := f) (g := g) (μ := m) one_le_two)
  rw [h3, h1, h2, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at htri
  change coneL2Dist δ q₁ q₃ ≤ coneL2Dist δ q₁ q₂ + coneL2Dist δ q₂ q₃
  rw [coneL2Dist_def, coneL2Dist_def, coneL2Dist_def]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1 htri

/-- Helper: $L^2$ norm bound for a countable sum of nonnegative $L^2$ functions. -/
private lemma lintegral_tsum_sq_le {f : ℕ → M → ℝ} (hf0 : ∀ i x, 0 ≤ f i x)
    (hf : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (fun x ↦ f i x ^ 2) m)
    (hsum : Summable (fun i ↦ Real.sqrt (∫ x, f i x ^ 2 ∂m))) :
    ∫⁻ x, (∑' i, ENNReal.ofReal (f i x)) ^ 2 ∂m ≤
      ENNReal.ofReal ((∑' i, Real.sqrt (∫ x, f i x ^ 2 ∂m)) ^ 2) := by
  let S (k : ℕ) (x : M) : ℝ := ∑ i ∈ Finset.range k, f i x
  let T : ℝ := ∑' i, Real.sqrt (∫ x, f i x ^ 2 ∂m)
  have hT_nn : 0 ≤ T := tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hS_meas (k : ℕ) : Measurable (S k) := Finset.measurable_sum _ fun i _ ↦ hf i
  have hS_norm (k : ℕ) : eLpNorm (S k) 2 m ≤ ENNReal.ofReal T := by
    have hSe : S k = ∑ i ∈ Finset.range k, f i := funext fun x ↦ (Finset.sum_apply x _ _).symm
    have h1 : eLpNorm (S k) 2 m ≤ ∑ i ∈ Finset.range k, eLpNorm (f i) 2 m := by
      rw [hSe]; exact eLpNorm_sum_le one_le_two
    refine h1.trans ?_
    simp_rw [eLpNorm_two_eq_ofReal_sqrt (hf0 _) (hf _) (hfi _),
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.sqrt_nonneg _]
    exact ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum _ fun _ _ ↦ Real.sqrt_nonneg _)
  have hS_le (k : ℕ) : ∫⁻ x, ENNReal.ofReal (S k x ^ 2) ∂m ≤ ENNReal.ofReal (T ^ 2) := by
    have hnorm := hS_norm k
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hS_meas k).aestronglyMeasurable] at hnorm
    simp only [ENNReal.toReal_ofNat, one_div] at hnorm
    have hpow := ENNReal.rpow_le_rpow hnorm (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul hT_nn, ← sq] at hpow
    refine Eq.trans_le ?_ hpow
    congr 1; funext x
    rw [← ofReal_norm, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ hf0 i x),
      ENNReal.rpow_two, sq, sq, ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ ↦ hf0 i x)]
  have hmono : Monotone (fun k x ↦ ENNReal.ofReal (S k x ^ 2)) := fun a b hab x ↦
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hf0 i x)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun i _ _ ↦ hf0 i x) 2)
  have hmeas (k : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (S k x ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hS_meas k).pow_const 2)
  have hsup : (fun x ↦ (∑' i, ENNReal.ofReal (f i x)) ^ 2) =
      fun x ↦ ⨆ k, ENNReal.ofReal (S k x ^ 2) := funext fun x ↦ by
    have h1 : Tendsto (fun k ↦ ENNReal.ofReal (S k x)) atTop
        (𝓝 (∑' i, ENNReal.ofReal (f i x))) := by
      have : (fun k ↦ ENNReal.ofReal (S k x)) =
          fun k ↦ ∑ i ∈ Finset.range k, ENNReal.ofReal (f i x) :=
        funext fun k ↦ ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf0 i x
      rw [this]; exact ENNReal.tendsto_nat_tsum _
    have h2 : Tendsto (fun k ↦ ENNReal.ofReal (S k x) ^ 2) atTop
        (𝓝 ((∑' i, ENNReal.ofReal (f i x)) ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto _).comp h1
    have h2' : (fun k ↦ ENNReal.ofReal (S k x) ^ 2) = fun k ↦ ENNReal.ofReal (S k x ^ 2) :=
      funext fun k ↦ by rw [sq, sq, ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ ↦ hf0 i x)]
    rw [h2'] at h2
    exact tendsto_nhds_unique h2 (tendsto_atTop_iSup fun a b hab ↦ hmono hab x)
  rw [hsup, lintegral_iSup hmeas hmono]
  exact iSup_le hS_le

/-- Completeness of `ConeL2 m` along a summable-step sequence. -/
theorem exists_tendsto_coneL2Dist_of_summable {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [SecondCountableTopology Z] {δ : ℝ} (hδ : 0 < δ) {q : ℕ → ConeL2 (N := Z) m}
    (hsum : Summable (fun n ↦ coneL2Dist δ (q n) (q (n + 1)))) :
    ∃ qLim : ConeL2 (N := Z) m, Tendsto (fun n ↦ coneL2Dist δ (q n) qLim) atTop (𝓝 0) := by
  let step (n : ℕ) (x : M) : ℝ := coneScaledDist δ (q n x) (q (n + 1) x)
  have hstep_nn (n : ℕ) (x : M) : 0 ≤ step n x := coneScaledDist_nonneg _ _ _
  have hstep_meas (n : ℕ) : Measurable (step n) :=
    measurable_coneScaledDist_comp δ (q n) (q (n + 1))
  have hstep_int (n : ℕ) : Integrable (fun x ↦ step n x ^ 2) m :=
    integrable_coneScaledDist_sq hδ.le (q n) (q (n + 1))
  have hsum' : Summable (fun n ↦ Real.sqrt (∫ x, step n x ^ 2 ∂m)) :=
    hsum.congr fun n ↦ coneL2Dist_def δ (q n) (q (n + 1))
  let G (x : M) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (step i x)
  have hG_meas : Measurable G := by
    have : G = fun x ↦ ⨆ k, ∑ i ∈ Finset.range k, ENNReal.ofReal (step i x) :=
      funext fun x ↦ ENNReal.tsum_eq_iSup_nat
    rw [this]
    exact Measurable.iSup fun k ↦ Finset.measurable_sum _ fun i _ ↦
      ENNReal.measurable_ofReal.comp (hstep_meas i)
  have hG_sq_fin : ∫⁻ x, G x ^ 2 ∂m ≤
      ENNReal.ofReal ((∑' i, Real.sqrt (∫ x, step i x ^ 2 ∂m)) ^ 2) :=
    lintegral_tsum_sq_le hstep_nn hstep_meas hstep_int hsum'
  let good : Set M := {x | G x < ⊤}
  have hgood_meas : MeasurableSet good := measurableSet_lt hG_meas measurable_const
  have hgood_ae : ∀ᵐ x ∂m, x ∈ good := by
    filter_upwards [ae_lt_top (hG_meas.pow_const 2)
      (hG_sq_fin.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
    change G x < ⊤
    by_contra htop; simp [top_unique (not_lt.1 htop)] at hx
  have hcauchy_good : ∀ x ∈ good, CauchySeq (fun n ↦ q n x) := fun x hx ↦ by
    have hsum_x : Summable (fun n ↦ step n x) :=
      (ENNReal.summable_toReal hx.ne).congr fun n ↦ ENNReal.toReal_ofReal (hstep_nn n x)
    exact cauchySeq_of_summable_dist <| Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_le_mul_coneScaledDist hδ (q n x) (q (n + 1) x)) (hsum_x.mul_left _)
  let qMod (n : ℕ) (x : M) : MetricCone Z := if x ∈ good then q n x else .vertex
  let qLimFun (x : M) : MetricCone Z :=
    if h : x ∈ good then (cauchySeq_tendsto_of_complete (hcauchy_good x h)).choose else .vertex
  have hqMod_tendsto (x : M) : Tendsto (fun n ↦ qMod n x) atTop (𝓝 (qLimFun x)) := by
    by_cases hx : x ∈ good
    · simp only [qMod, qLimFun, hx, ↓reduceDIte, ↓reduceIte]
      exact (cauchySeq_tendsto_of_complete (hcauchy_good x hx)).choose_spec
    · simp only [qMod, qLimFun, hx, ↓reduceDIte, ↓reduceIte]; exact tendsto_const_nhds
  have hqLim_meas : Measurable qLimFun :=
    measurable_of_tendsto_metrizable
      (fun n ↦ Measurable.ite hgood_meas (q n).measurable_toFun measurable_const)
      (tendsto_pi_nhds.2 hqMod_tendsto)
  have htail_bound (n : ℕ) (x : M) (hx : x ∈ good) :
      ENNReal.ofReal (coneScaledDist δ (q n x) (qLimFun x)) ≤
        ∑' k, ENNReal.ofReal (step (k + n) x) := by
    have h1 : Tendsto (fun k ↦ q (k + n) x) atTop (𝓝 (qLimFun x)) := by
      have := (hqMod_tendsto x).comp (tendsto_add_atTop_nat n)
      simpa [qMod, hx, Function.comp_def] using this
    have hcont : Continuous (fun z : MetricCone Z ↦ ENNReal.ofReal (coneScaledDist δ (q n x) z)) :=
      ENNReal.continuous_ofReal.comp
        ((continuous_coneScaledDist δ).comp (continuous_const.prodMk continuous_id))
    refine le_of_tendsto ((hcont.tendsto _).comp h1) (Eventually.of_forall fun k ↦ ?_)
    have htri : coneScaledDist δ (q n x) (q (k + n) x) ≤ ∑ i ∈ Finset.range k, step (i + n) x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.succ_add]
        exact (coneScaledDist_triangle δ (q n x) (q (k + n) x) (q (k + n + 1) x)).trans
          (add_le_add ih le_rfl)
    exact (ENNReal.ofReal_le_ofReal htri).trans <|
      (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hstep_nn (i + n) x).trans_le (sum_le_tsum _)
  have hqLim_rad_sq : Integrable (fun x ↦ (qLimFun x).rad ^ 2) m := by
    have hG_toReal_sq : Integrable (fun x ↦ (G x).toReal ^ 2) m := by
      refine ⟨(hG_meas.ennreal_toReal.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine (lintegral_mono_ae ?_).trans_lt (hG_sq_fin.trans_lt ENNReal.ofReal_lt_top)
      filter_upwards [hgood_ae] with x hx
      rw [sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne, sq]
    have hdom : Integrable (fun x ↦ 2 * ((q 0 x).rad ^ 2 + (2 * δ)⁻¹ ^ 2 * (G x).toReal ^ 2)) m :=
      ((q 0).integrable_rad_sq.add (hG_toReal_sq.const_mul _)).const_mul 2
    refine hdom.mono'
      ((MetricCone.measurable_rad.comp hqLim_meas).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hgood_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : coneScaledDist δ (q 0 x) (qLimFun x) ≤ (G x).toReal := by
      have := ENNReal.toReal_mono hx.ne (by simpa using htail_bound 0 x hx)
      rwa [ENNReal.toReal_ofReal (coneScaledDist_nonneg _ _ _)] at this
    have hrad := abs_sub_rad_le_coneScaledDist hδ.le (q 0 x) (qLimFun x)
    have h2δ : 0 < 2 * δ := by positivity
    have hdiff : (qLimFun x).rad ≤ (q 0 x).rad + (2 * δ)⁻¹ * (G x).toReal := by
      have h3 : 2 * δ * ((qLimFun x).rad - (q 0 x).rad) ≤ (G x).toReal := by
        have : (qLimFun x).rad - (q 0 x).rad ≤ |(q 0 x).rad - (qLimFun x).rad| := by
          rw [abs_sub_comm]; exact le_abs_self _
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h2δ.le)
      rw [← mul_assoc, inv_mul_cancel₀ h2δ.ne', one_mul] at h4; linarith
    have := pow_le_pow_left₀ (MetricCone.rad_nonneg _) hdiff 2
    nlinarith [sq_nonneg ((q 0 x).rad - (2 * δ)⁻¹ * (G x).toReal)]
  let qLim : ConeL2 (N := Z) m := ⟨qLimFun, hqLim_meas, hqLim_rad_sq⟩
  refine ⟨qLim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have htail_lim : Tendsto (fun n ↦ ∑' k, coneL2Dist δ (q (k + n)) (q (k + n + 1))) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun i ↦ coneL2Dist δ (q i) (q (i + 1)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htail_lim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (coneL2Dist_nonneg _ _ _)]
  set T_n := ∑' k, coneL2Dist δ (q (k + n)) (q (k + n + 1))
  have hTn_nn : 0 ≤ T_n := tsum_nonneg fun _ ↦ coneL2Dist_nonneg _ _ _
  have hTn_eq : T_n = ∑' k, Real.sqrt (∫ x, step (k + n) x ^ 2 ∂m) :=
    tsum_congr fun k ↦ coneL2Dist_def δ (q (k + n)) (q (k + n + 1))
  have hlint : ∫⁻ x, ENNReal.ofReal (coneScaledDist δ (q n x) (qLim x) ^ 2) ∂m ≤
      ENNReal.ofReal (T_n ^ 2) := by
    rw [hTn_eq]
    refine (lintegral_mono_ae ?_).trans
      (lintegral_tsum_sq_le (fun k ↦ hstep_nn (k + n)) (fun k ↦ hstep_meas (k + n))
        (fun k ↦ hstep_int (k + n)) ((summable_nat_add_iff n).2 hsum'))
    filter_upwards [hgood_ae] with x hx
    rw [sq, ENNReal.ofReal_mul (coneScaledDist_nonneg _ _ _), sq]
    exact mul_le_mul' (htail_bound n x hx) (htail_bound n x hx)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coneScaledDist_sq hδ.le (q n) qLim)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlint
  have hbd : coneL2Dist δ (q n) qLim ≤ T_n := by
    rw [coneL2Dist_def, ← Real.sqrt_sq hTn_nn]
    exact Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg T_n)).1 hlint)
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hTn_nn] at hlt
  exact hbd.trans_lt hlt

/-- Completeness of `ConeL2 m`: every Cauchy sequence in `coneL2Dist δ` converges to some
`qLim : ConeL2 m`. -/
theorem exists_tendsto_coneL2Dist_of_cauchy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [SecondCountableTopology Z] {δ : ℝ} (hδ : 0 < δ) {q : ℕ → ConeL2 (N := Z) m}
    (hcauchy : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, coneL2Dist δ (q i) (q j) < ε) :
    ∃ qLim : ConeL2 (N := Z) m, Tendsto (fun n ↦ coneL2Dist δ (q n) qLim) atTop (𝓝 0) := by
  choose M hM using fun k : ℕ ↦ hcauchy ((1 / 2 : ℝ) ^ k) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ k, M k ≤ φ k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  have hsum : Summable (fun k ↦ coneL2Dist δ (q (φ k)) (q (φ (k + 1)))) :=
    Summable.of_nonneg_of_le (fun _ ↦ coneL2Dist_nonneg _ _ _)
      (fun k ↦ (hM k (φ k) (hφ_ge k) (φ (k + 1))
        ((hφ_ge k).trans (hφ_strict (Nat.lt_succ_self k)).le)).le) summable_geometric_two
  obtain ⟨qLim, hqLim⟩ := exists_tendsto_coneL2Dist_of_summable hδ hsum
  refine ⟨qLim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hqLim (ε / 2) (half_pos hε)
  let k := max K N₁
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (coneL2Dist_nonneg _ _ _)]
  have h1 := hN₁ n hn (φ k) ((le_max_right K N₁).trans (hφ_strict.id_le k))
  have h2 := hK k (le_max_left K N₁)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (coneL2Dist_nonneg _ _ _)] at h2
  exact (coneL2Dist_triangle hδ.le (q n) (q (φ k)) qLim).trans_lt (by linarith)

/-! #### Normalized source and pushforward measures -/

/-- The normalized source mass measure $(q(\cdot)).\mathrm{rad}^2 \, m$ on `M` associated to
`q : ConeL2 m` (independent of $\delta$). -/
def coneSourceMeasure (q : ConeL2 (N := N) m) : Measure M :=
  m.withDensity (fun x ↦ ENNReal.ofReal ((q x).rad ^ 2))

lemma coneSourceMeasure_def (q : ConeL2 (N := N) m) :
    coneSourceMeasure q = m.withDensity (fun x ↦ ENNReal.ofReal ((q x).rad ^ 2)) := by
  rw [coneSourceMeasure]

/-- `coneSourceMeasure q` is always a finite measure since `(q ·).rad ^ 2` is integrable. -/
instance isFiniteMeasure_coneSourceMeasure (q : ConeL2 (N := N) m) :
    IsFiniteMeasure (coneSourceMeasure q) := ⟨by
  rw [coneSourceMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal q.integrable_rad_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top⟩

/-- The source measure of `ConeL2.constVertex` is the zero measure. -/
@[simp, grind =]
theorem coneSourceMeasure_constVertex (m : Measure M) :
    coneSourceMeasure (ConeL2.constVertex (N := N) m) = 0 := by
  simp [coneSourceMeasure_def]

/-- Evaluation of `coneSourceMeasure q` on a measurable set `s`. -/
theorem coneSourceMeasure_apply (q : ConeL2 (N := N) m) {s : Set M} (hs : MeasurableSet s) :
    coneSourceMeasure q s = ∫⁻ x in s, ENNReal.ofReal ((q x).rad ^ 2) ∂m := by
  rw [coneSourceMeasure_def, withDensity_apply _ hs]

/-- Real-valued evaluation of `coneSourceMeasure q` on a measurable set `s`. -/
theorem coneSourceMeasure_real_apply (q : ConeL2 (N := N) m) {s : Set M}
    (hs : MeasurableSet s) :
    (coneSourceMeasure q).real s = ∫ x in s, (q x).rad ^ 2 ∂m := by
  rw [Measure.real, coneSourceMeasure_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal q.integrable_rad_sq.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- The pushforward measure $\mu_q = (\mathrm{dirPart}\ q\ u_0)_* (r^2 \, m)$ on `N`
(independent of $\delta$). -/
def conePushforwardMeasure [MeasurableSpace N] (q : ConeL2 (N := N) m) (u₀ : N) :
    Measure N :=
  (coneSourceMeasure q).map (dirPart q u₀)

/-- Definitional formula for `conePushforwardMeasure`. -/
lemma conePushforwardMeasure_def [MeasurableSpace N] (q : ConeL2 (N := N) m) (u₀ : N) :
    conePushforwardMeasure q u₀ = (coneSourceMeasure q).map (dirPart q u₀) := by
  rw [conePushforwardMeasure]

/-- `conePushforwardMeasure q u₀` is always a finite measure on `N`. -/
instance isFiniteMeasure_conePushforwardMeasure [MeasurableSpace N] (q : ConeL2 (N := N) m)
    (u₀ : N) : IsFiniteMeasure (conePushforwardMeasure q u₀) := by
  rw [conePushforwardMeasure_def]
  infer_instance

/-- The pushforward measure of `ConeL2.constVertex` is the zero measure. -/
@[simp, grind =]
theorem conePushforwardMeasure_constVertex [MeasurableSpace N] (m : Measure M) (u₀ : N) :
    conePushforwardMeasure (ConeL2.constVertex (N := N) m) u₀ = 0 := by
  simp [conePushforwardMeasure_def]

/-- `conePushforwardMeasure q u₀` is independent of the default vertex direction `u₀`. -/
theorem conePushforwardMeasure_indep_base [MeasurableSpace N] (q : ConeL2 (N := N) m)
    (u₀ u₁ : N) : conePushforwardMeasure q u₀ = conePushforwardMeasure q u₁ := by
  rw [conePushforwardMeasure_def, conePushforwardMeasure_def, coneSourceMeasure_def]
  refine Measure.map_congr ?_
  refine (ae_withDensity_iff (f := fun x ↦ ENNReal.ofReal ((q x).rad ^ 2))
    (ENNReal.measurable_ofReal.comp ((measurable_rad_comp q).pow_const 2))).2 ?_
  refine Eventually.of_forall fun x hne ↦ ?_
  cases hqx : q x with
  | vertex => exfalso; exact hne (by simp [hqx])
  | ray u r hr => simp [dirPart_def, hqx]

variable [MeasurableSpace N] [BorelSpace N]

/-- Evaluation of `conePushforwardMeasure q u₀` on a measurable set `s`. -/
theorem conePushforwardMeasure_apply (q : ConeL2 (N := N) m) (u₀ : N) {s : Set N}
    (hs : MeasurableSet s) :
    conePushforwardMeasure q u₀ s = coneSourceMeasure q (dirPart q u₀ ⁻¹' s) := by
  rw [conePushforwardMeasure_def, Measure.map_apply (measurable_dirPart q u₀) hs]

/-- Real-valued evaluation of `conePushforwardMeasure q u₀` on a measurable set `s`. -/
theorem conePushforwardMeasure_real_apply (q : ConeL2 (N := N) m) (u₀ : N) {s : Set N}
    (hs : MeasurableSet s) :
    (conePushforwardMeasure q u₀).real s = ∫ x in dirPart q u₀ ⁻¹' s, (q x).rad ^ 2 ∂m := by
  rw [Measure.real, conePushforwardMeasure_apply q u₀ hs, ← Measure.real,
    coneSourceMeasure_real_apply q (hs.preimage (measurable_dirPart q u₀))]

/-- Integration against `conePushforwardMeasure q u₀` for nonnegative measurable functions. -/
theorem lintegral_conePushforwardMeasure (q : ConeL2 (N := N) m) (u₀ : N)
    {φ : N → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂(conePushforwardMeasure q u₀) =
      ∫⁻ x, ENNReal.ofReal ((q x).rad ^ 2) * φ (dirPart q u₀ x) ∂m := by
  rw [conePushforwardMeasure_def, lintegral_map hφ (measurable_dirPart q u₀),
    coneSourceMeasure_def]
  exact lintegral_withDensity_eq_lintegral_mul m
    (ENNReal.measurable_ofReal.comp ((measurable_rad_comp q).pow_const 2))
    (hφ.comp (measurable_dirPart q u₀))

/-- Bochner integration against `conePushforwardMeasure q u₀`. -/
theorem conePushforwardMeasure_eq_integral (q : ConeL2 (N := N) m) (u₀ : N)
    {φ : N → ℝ} (hφ : StronglyMeasurable φ) :
    ∫ y, φ y ∂(conePushforwardMeasure q u₀) =
      ∫ x, (q x).rad ^ 2 * φ (dirPart q u₀ x) ∂m := by
  rw [conePushforwardMeasure_def,
    integral_map (measurable_dirPart q u₀).aemeasurable hφ.aestronglyMeasurable,
    coneSourceMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal ((q x).rad ^ 2))
      (ENNReal.measurable_ofReal.comp ((measurable_rad_comp q).pow_const 2))
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

end ConeL2Def

/-- Non-vacuity witness: on `(Bool, Measure.dirac true)`, a ray-valued cone map pushes forward to
a nonzero Dirac measure on `ℝ` and lies at unit `coneL2Dist` from `constVertex`. -/
theorem exists_coneL2_pushforward_dirac_witness :
    ∃ q : ConeL2 (N := ℝ) (Measure.dirac true),
      conePushforwardMeasure q 0 = Measure.dirac (1 : ℝ) ∧
        coneL2Dist (1 / 2) (ConeL2.constVertex (N := ℝ) (Measure.dirac true)) q = 1 := by
  let q : ConeL2 (N := ℝ) (Measure.dirac true) :=
    { toFun := fun b ↦ if b then .ray 1 1 one_pos else .vertex
      measurable_toFun := measurable_of_countable _
      integrable_rad_sq := integrable_dirac (by simp) }
  refine ⟨q, Measure.ext fun s hs ↦ ?_, ?_⟩
  · rw [conePushforwardMeasure_apply q 0 hs, coneSourceMeasure_apply q
      (hs.preimage (measurable_dirPart q 0)),
      ← lintegral_indicator (hs.preimage (measurable_dirPart q 0)), lintegral_dirac]
    by_cases h1 : (1 : ℝ) ∈ s <;> simp [q, dirPart_def, Measure.dirac_apply' _ hs, h1]
  · rw [coneL2Dist_constVertex_left (by positivity), integral_dirac]
    simp [q]

end MeasureTheory

end
