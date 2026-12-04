/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.DualCurvature.Measure
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import PaperLib.Geometry.Convex.Zonoid.CosineTransform

import PaperLib.Geometry.Convex.LpMinkowski.Existence
import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea
import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume
import PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure

/-!
# The Even $L_p$-Minkowski Problem: Density, Non-Concentration, and Weak Even Uniqueness

Building on `PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea`,
`PaperLib.Geometry.Convex.LpMinkowski.Existence`,
`PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure`, and
`PaperLib.Geometry.Convex.Zonoid.CosineTransform`, this module develops the area-measure density
representation, great-subsphere non-concentration, and even test-function uniqueness for the even
$L_p$-Minkowski problem inside `namespace PaperLib.Convex`, all verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Area-measure density representation**:
   `PaperLib.Convex.lpSurfaceAreaMeasure_eq_withDensity_areaMeasure` expresses
   `Convex.lpSurfaceAreaMeasure p K` for any `1 ≤ n` and `p : ℝ` as
   `(ConvexBody.areaMeasure (n - 1) K).withDensity` of `u ↦ ENNReal.ofReal (h_K(u)^{1 - p})`.
2. **Great-subsphere non-concentration**:
   `PaperLib.Convex.IsNotConcentratedOnGreatSubsphere` defines non-concentration of any Borel
   measure `μ` on `Metric.sphere (0 : E) 1` via
   `∀ w : sphere (0 : E) 1, μ {u | ⟪w.1, u.1⟫ ≠ 0} ≠ 0`,
   with projections, monotonicity, scaling, antipodal and orthogonal invariance, the finite-measure
   complement characterization
   `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_iff_measure_inner_eq_zero_lt`, integral
   positivity and spherical cosine transform characterizations
   `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_iff_forall_integral_pos` and
   `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_iff_forall_sphereCosineTransform_pos`, and
   `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_lpSurfaceAreaMeasure`.
3. **Even test-function uniqueness**:
   `PaperLib.Convex.eq_of_isOriginSymmetric_of_integral_even_lpSurfaceAreaMeasure_eq` proves that
   two origin-symmetric convex bodies `K, L` with `0 ∈ interior K` and `0 ∈ interior L` in any
   nontrivial finite-dimensional real inner product space `E` coincide whenever `1 ≤ p`,
   `p ≠ Module.finrank ℝ E`, and `lpSurfaceAreaMeasure p K` and `lpSurfaceAreaMeasure p L` agree
   on all even continuous functions `φ : C(sphere (0 : E) 1, ℝ)`.
4. **Planar evaluations and sharpness**:
   `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_top_smul_toSphere_finTwo` (soundness on
   infinite measures), `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_unitBall_finTwo`, and
   `PaperLib.Convex.not_isNotConcentratedOnGreatSubsphere_antipodal_dirac_finTwo`.

## Main definitions

- `PaperLib.Convex.IsNotConcentratedOnGreatSubsphere`: great-subsphere non-concentration predicate
  for Borel measures on `Metric.sphere (0 : E) 1`.

## Main results

- `PaperLib.Convex.lpSurfaceAreaMeasure_eq_withDensity_areaMeasure`: Radon–Nikodym density
  `h_K(u)^{1 - p}` of `Convex.lpSurfaceAreaMeasure p K` relative to
  `ConvexBody.areaMeasure (n - 1) K`.
- `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_iff_measure_inner_eq_zero_lt`,
  `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_iff_forall_integral_pos`,
  `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_iff_forall_sphereCosineTransform_pos`,
  `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_lpSurfaceAreaMeasure`: complement,
  cosine-integral, and $L_p$-surface-area characterizations of great-subsphere non-concentration.
- `PaperLib.Convex.eq_of_isOriginSymmetric_of_integral_even_lpSurfaceAreaMeasure_eq`: weak even
  $L_p$-Minkowski uniqueness from agreement on even continuous test functions on `sphere (0 : E) 1`.
- `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_top_smul_toSphere_finTwo`,
  `PaperLib.Convex.isNotConcentratedOnGreatSubsphere_unitBall_finTwo`,
  `PaperLib.Convex.not_isNotConcentratedOnGreatSubsphere_antipodal_dirac_finTwo`: planar
  infinite-measure, unit-disk, and antipodal Dirac sharpness evaluations.

## References

- W. J. Firey, *$p$-Means of Convex Bodies*, Mathematica Scandinavica **10** (1962), 17–24,
  `doi:10.7146/math.scand.a-10510`.
- E. Lutwak, *The Brunn–Minkowski–Firey theory. I. Mixed volumes and the Minkowski problem*,
  Journal of Differential Geometry **38** (1993), 131–150, `doi:10.4310/jdg/1214454097`.
- R. J. Gardner, *Geometric Tomography*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **58**, Cambridge University Press, 2006, `doi:10.1017/cbo9781107341029`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications **151**, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139003858`.

## Tags

convex geometry, Lp Minkowski problem, surface area measure, great subsphere, cosine transform
-/

public section
noncomputable section

open MeasureTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace
open Convex (continuous_innerSupportFun_sphere
  eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_eq
  isFiniteMeasure_lpSurfaceAreaMeasure
  lpSurfaceAreaMeasure
  lpSurfaceAreaMeasure_eq_withDensity_one
  lpSurfaceAreaMeasure_inner_ne_zero_ne_zero
  lpSurfaceAreaMeasure_map_neg_of_isOriginSymmetric
  lpSurfaceAreaMeasure_one_eq_areaMeasure
  measure_eq_of_integral_innerSupportFun_eq
  measurable_toHomeomorphSphere
  toHomeomorphSphere
  toHomeomorphSphere_apply)

namespace PaperLib.Convex

/-! ### Private sphere-hyperplane and symmetrization helpers -/

private lemma isClosed_sphere_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : sphere (0 : E) 1) :
    IsClosed {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ = 0} :=
  isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const

private lemma measurableSet_sphere_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (w : sphere (0 : E) 1) :
    MeasurableSet {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ = 0} :=
  (isClosed_sphere_inner_eq_zero w).measurableSet

private lemma isOpen_sphere_inner_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : sphere (0 : E) 1) :
    IsOpen {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} :=
  (isClosed_sphere_inner_eq_zero w).isOpen_compl

private lemma measurableSet_sphere_inner_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (w : sphere (0 : E) 1) :
    MeasurableSet {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} :=
  (isOpen_sphere_inner_ne_zero w).measurableSet

private lemma abs_inner_sphere_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w u : sphere (0 : E) 1) : |⟪w.1, u.1⟫| ≤ 1 :=
  calc |⟪w.1, u.1⟫| ≤ ‖w.1‖ * ‖u.1‖ := abs_real_inner_le_norm _ _
    _ = 1 := by rw [norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere u, mul_one]

private lemma integrable_abs_inner_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] (w : sphere (0 : E) 1) :
    Integrable (fun u : sphere (0 : E) 1 ↦ |⟪w.1, u.1⟫|) μ :=
  Integrable.of_bound (continuous_const.inner continuous_subtype_val).abs.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_inner_sphere_le_one w u)

private lemma integral_evenSymm_continuousMap_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ : ConvexBody.IsEvenSphereMeasure μ) (ψ : C(sphere (0 : E) 1, ℝ)) :
    ∫ u : sphere (0 : E) 1, (ψ u + ψ (-u)) / 2 ∂μ = ∫ u : sphere (0 : E) 1, ψ u ∂μ := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hψ : Integrable ψ μ := ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hψn : Integrable (fun u : sphere (0 : E) 1 ↦ ψ (-u)) μ :=
    (ψ.continuous.comp continuous_neg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint := (ConvexBody.isEvenSphereMeasure_iff_forall_continuousMap).mp hμ ψ
  simp only [div_eq_inv_mul, integral_const_mul, integral_add hψ hψn, hint]
  ring

/-! ### Section 1: Area-Measure Density Representation -/

/-- Representation of the $L_p$ surface area measure `Convex.lpSurfaceAreaMeasure p K` for any
`1 ≤ n` and `p : ℝ` as `(ConvexBody.areaMeasure (n - 1) K).withDensity` of
`fun u ↦ ENNReal.ofReal (K.innerSupportFun u.1 ^ (1 - p))` whenever `0 ∈ interior (K : Set _)`. -/
theorem lpSurfaceAreaMeasure_eq_withDensity_areaMeasure {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    lpSurfaceAreaMeasure p K =
      (ConvexBody.areaMeasure (n - 1) K).withDensity
        (fun u ↦ ENNReal.ofReal (K.innerSupportFun u.1 ^ (1 - p))) := by
  rw [lpSurfaceAreaMeasure_eq_withDensity_one p K h0,
    lpSurfaceAreaMeasure_one_eq_areaMeasure hn K h0]

/-! ### Section 2: Great-Subsphere Non-Concentration -/

/-- A measure `μ` on the unit sphere `Metric.sphere (0 : E) 1` is *not concentrated on any great
subsphere* if `μ {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} ≠ 0` for every `w ∈ sphere (0 : E) 1`. -/
@[expose]
def IsNotConcentratedOnGreatSubsphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure (sphere (0 : E) 1)) : Prop :=
  ∀ w : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} ≠ 0

/-- Definitional unfolding of `PaperLib.Convex.IsNotConcentratedOnGreatSubsphere`. -/
theorem isNotConcentratedOnGreatSubsphere_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure (sphere (0 : E) 1)) :
    IsNotConcentratedOnGreatSubsphere μ ↔
      ∀ w : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} ≠ 0 :=
  Iff.rfl

/-- Characterization of `PaperLib.Convex.IsNotConcentratedOnGreatSubsphere`. -/
theorem isNotConcentratedOnGreatSubsphere_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure (sphere (0 : E) 1)} :
    IsNotConcentratedOnGreatSubsphere μ ↔
      ∀ w : sphere (0 : E) 1, μ {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} ≠ 0 :=
  Iff.rfl

/-- If `μ` is not concentrated on any great subsphere, then the complement of every great
subsphere has nonzero `μ`-measure. -/
theorem IsNotConcentratedOnGreatSubsphere.measure_inner_ne_zero_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure (sphere (0 : E) 1)} (hμ : IsNotConcentratedOnGreatSubsphere μ)
    (w : sphere (0 : E) 1) :
    μ {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} ≠ 0 :=
  hμ w

/-- If `μ` is not concentrated on any great subsphere, then the complement of every great
subsphere has strictly positive `μ`-measure. -/
theorem IsNotConcentratedOnGreatSubsphere.measure_inner_ne_zero_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure (sphere (0 : E) 1)} (hμ : IsNotConcentratedOnGreatSubsphere μ)
    (w : sphere (0 : E) 1) :
    0 < μ {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} :=
  pos_iff_ne_zero.mpr (hμ w)

/-- Monotonicity of `IsNotConcentratedOnGreatSubsphere` with respect to measure domination. -/
theorem IsNotConcentratedOnGreatSubsphere.mono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ ν : Measure (sphere (0 : E) 1)}
    (hμ : IsNotConcentratedOnGreatSubsphere μ) (hμν : μ ≤ ν) :
    IsNotConcentratedOnGreatSubsphere ν := fun w h0 ↦
  hμ w (nonpos_iff_eq_zero.mp (h0 ▸ hμν _))

/-- Adding any measure on the right preserves `IsNotConcentratedOnGreatSubsphere`. -/
theorem IsNotConcentratedOnGreatSubsphere.add_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure (sphere (0 : E) 1)}
    (hμ : IsNotConcentratedOnGreatSubsphere μ) (ν : Measure (sphere (0 : E) 1)) :
    IsNotConcentratedOnGreatSubsphere (μ + ν) :=
  hμ.mono (Measure.le_add_right le_rfl)

/-- Adding any measure on the left preserves `IsNotConcentratedOnGreatSubsphere`. -/
theorem IsNotConcentratedOnGreatSubsphere.add_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure (sphere (0 : E) 1)}
    (hμ : IsNotConcentratedOnGreatSubsphere μ) (ν : Measure (sphere (0 : E) 1)) :
    IsNotConcentratedOnGreatSubsphere (ν + μ) :=
  hμ.mono (Measure.le_add_left le_rfl)

/-- On any nontrivial real inner product space, the zero spherical measure fails to be
non-concentrated on great subspheres. -/
theorem not_isNotConcentratedOnGreatSubsphere_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Nontrivial E] :
    ¬ IsNotConcentratedOnGreatSubsphere (0 : Measure (sphere (0 : E) 1)) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let w : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxnorm]⟩
  intro h0
  exact h0 w rfl

/-- On any nontrivial real inner product space, every spherical measure that is not concentrated on
any great subsphere is nonzero. -/
theorem IsNotConcentratedOnGreatSubsphere.ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Nontrivial E] {μ : Measure (sphere (0 : E) 1)}
    (hμ : IsNotConcentratedOnGreatSubsphere μ) : μ ≠ 0 := by
  rintro rfl
  exact not_isNotConcentratedOnGreatSubsphere_zero hμ

/-- Scaling by a nonzero extended nonnegative scalar preserves and reflects
`IsNotConcentratedOnGreatSubsphere`. -/
theorem isNotConcentratedOnGreatSubsphere_smul_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure (sphere (0 : E) 1)}
    {c : ℝ≥0∞} (hc : c ≠ 0) :
    IsNotConcentratedOnGreatSubsphere (c • μ) ↔ IsNotConcentratedOnGreatSubsphere μ := by
  refine forall_congr' fun w ↦ ?_
  rw [smul_apply, smul_eq_mul]
  exact ⟨fun h h0 ↦ h (by rw [h0, mul_zero]), fun h ↦ mul_ne_zero hc h⟩

/-- Scaling a non-concentrated spherical measure by a nonzero extended nonnegative scalar yields a
non-concentrated measure. -/
theorem IsNotConcentratedOnGreatSubsphere.smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure (sphere (0 : E) 1)}
    (hμ : IsNotConcentratedOnGreatSubsphere μ) {c : ℝ≥0∞} (hc : c ≠ 0) :
    IsNotConcentratedOnGreatSubsphere (c • μ) :=
  (isNotConcentratedOnGreatSubsphere_smul_iff hc).mpr hμ

/-- Antipodal pushforward invariance of `IsNotConcentratedOnGreatSubsphere`. -/
theorem isNotConcentratedOnGreatSubsphere_map_neg_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) :
    IsNotConcentratedOnGreatSubsphere (μ.map Neg.neg) ↔ IsNotConcentratedOnGreatSubsphere μ := by
  refine forall_congr' fun w ↦ ?_
  have hmeas : MeasurableSet {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} :=
    measurableSet_sphere_inner_ne_zero w
  have hpre : (Neg.neg : sphere (0 : E) 1 → sphere (0 : E) 1) ⁻¹'
      {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} = {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} := by
    ext u
    change ⟪w.1, -u.1⟫ ≠ 0 ↔ ⟪w.1, u.1⟫ ≠ 0
    rw [inner_neg_right, neg_ne_zero]
  rw [Measure.map_apply measurable_neg hmeas, hpre]

/-- Orthogonal invariance of `IsNotConcentratedOnGreatSubsphere` under the sphere homeomorphism
induced by any linear isometric equivalence `g : E ≃ₗᵢ[ℝ] E`. -/
theorem isNotConcentratedOnGreatSubsphere_map_toHomeomorphSphere_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E ≃ₗᵢ[ℝ] E) (μ : Measure (sphere (0 : E) 1)) :
    IsNotConcentratedOnGreatSubsphere (μ.map (toHomeomorphSphere g)) ↔
      IsNotConcentratedOnGreatSubsphere μ := by
  constructor
  · intro h w
    have hmeas : MeasurableSet {u : sphere (0 : E) 1 | ⟪(toHomeomorphSphere g w).1, u.1⟫ ≠ 0} :=
      measurableSet_sphere_inner_ne_zero (toHomeomorphSphere g w)
    have hpre : (toHomeomorphSphere g) ⁻¹'
        {u : sphere (0 : E) 1 | ⟪(toHomeomorphSphere g w).1, u.1⟫ ≠ 0} =
        {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} := by
      ext u
      simp only [mem_preimage, mem_ofPred_eq, toHomeomorphSphere_apply, g.inner_map_map]
    have hg := h (toHomeomorphSphere g w)
    rwa [Measure.map_apply (measurable_toHomeomorphSphere g) hmeas, hpre] at hg
  · intro h w
    have hmeas : MeasurableSet {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} :=
      measurableSet_sphere_inner_ne_zero w
    have hpre : (toHomeomorphSphere g) ⁻¹' {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} =
        {u : sphere (0 : E) 1 | ⟪(toHomeomorphSphere g.symm w).1, u.1⟫ ≠ 0} := by
      ext u
      simp only [mem_preimage, mem_ofPred_eq, toHomeomorphSphere_apply]
      rw [← g.symm.inner_map_map w.1 (g u.1), g.symm_apply_apply]
    rw [Measure.map_apply (measurable_toHomeomorphSphere g) hmeas, hpre]
    exact h (toHomeomorphSphere g.symm w)

/-- A finite Borel measure on `Metric.sphere (0 : E) 1` is not concentrated on any great subsphere
if and only if every great subsphere `{u | ⟪w.1, u.1⟫ = 0}` has strictly smaller measure than
`Set.univ`. -/
theorem isNotConcentratedOnGreatSubsphere_iff_measure_inner_eq_zero_lt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    IsNotConcentratedOnGreatSubsphere μ ↔
      ∀ w : sphere (0 : E) 1, μ {u | ⟪w.1, u.1⟫ = 0} < μ Set.univ := by
  refine forall_congr' fun w ↦ ?_
  have hmeas : MeasurableSet {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ = 0} :=
    measurableSet_sphere_inner_eq_zero w
  have hcompl : ({u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ = 0})ᶜ =
      {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} := rfl
  rw [← measure_add_measure_compl hmeas (μ := μ), hcompl]
  exact ⟨fun h ↦ ENNReal.lt_add_right (measure_ne_top μ _) h,
    fun h h0 ↦ by rw [h0, add_zero] at h; exact lt_irrefl _ h⟩

/-- Finite-measure complement projection of `IsNotConcentratedOnGreatSubsphere`: every great
subsphere `{u | ⟪w.1, u.1⟫ = 0}` has strictly smaller measure than `Set.univ`. -/
theorem IsNotConcentratedOnGreatSubsphere.measure_inner_eq_zero_lt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ : IsNotConcentratedOnGreatSubsphere μ) (w : sphere (0 : E) 1) :
    μ {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ = 0} < μ Set.univ :=
  (isNotConcentratedOnGreatSubsphere_iff_measure_inner_eq_zero_lt μ).mp hμ w

/-- A finite Borel measure on the unit sphere of a real inner product space is not concentrated on
any great subsphere if and only if `0 < ∫ u, |⟪w.1, u.1⟫| ∂μ` for every
`w ∈ sphere (0 : E) 1`. -/
theorem isNotConcentratedOnGreatSubsphere_iff_forall_integral_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    IsNotConcentratedOnGreatSubsphere μ ↔
      ∀ w : sphere (0 : E) 1, 0 < ∫ u : sphere (0 : E) 1, |⟪w.1, u.1⟫| ∂μ := by
  refine forall_congr' fun w ↦ ?_
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ abs_nonneg _)
    (integrable_abs_inner_sphere μ w)]
  have hsupp : Function.support (fun u : sphere (0 : E) 1 ↦ |⟪w.1, u.1⟫|) =
      {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} := by
    ext u
    simp [Function.mem_support]
  rw [hsupp, pos_iff_ne_zero]

/-- Finite-measure integral positivity projection of `IsNotConcentratedOnGreatSubsphere`. -/
theorem IsNotConcentratedOnGreatSubsphere.integral_abs_inner_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    (hμ : IsNotConcentratedOnGreatSubsphere μ) (w : sphere (0 : E) 1) :
    0 < ∫ u : sphere (0 : E) 1, |⟪w.1, u.1⟫| ∂μ :=
  (isNotConcentratedOnGreatSubsphere_iff_forall_integral_pos μ).mp hμ w

/-- A finite Borel measure on `Metric.sphere (0 : E) 1` is not concentrated on any great subsphere
if and only if its spherical cosine transform `ConvexBody.sphereCosineTransform μ` is strictly
positive on every unit direction `w ∈ sphere (0 : E) 1`. -/
theorem isNotConcentratedOnGreatSubsphere_iff_forall_sphereCosineTransform_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    IsNotConcentratedOnGreatSubsphere μ ↔
      ∀ w : sphere (0 : E) 1, 0 < ConvexBody.sphereCosineTransform μ w.1 := by
  rw [isNotConcentratedOnGreatSubsphere_iff_forall_integral_pos]
  refine forall_congr' fun w ↦ ?_
  simp only [ConvexBody.sphereCosineTransform_def, real_inner_comm]

/-- The $L_p$ surface area measure of any convex body `K` with `0 ∈ interior K` in a
finite-dimensional real inner product space is not concentrated on any great subsphere. -/
theorem isNotConcentratedOnGreatSubsphere_lpSurfaceAreaMeasure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (p : ℝ) {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E)) :
    IsNotConcentratedOnGreatSubsphere (lpSurfaceAreaMeasure p K) := by
  intro w
  have hset : {u : sphere (0 : E) 1 | ⟪w.1, u.1⟫ ≠ 0} =
      {u : sphere (0 : E) 1 | ⟪u.1, w.1⟫ ≠ 0} := by
    ext u
    simp [real_inner_comm]
  rw [hset]
  exact lpSurfaceAreaMeasure_inner_ne_zero_ne_zero p h0 w

/-! ### Section 3: Uniqueness from Agreement on Even Continuous Functions -/

/-- **Uniqueness for the Even $L_p$-Minkowski Problem (even test-function form)**: in any
nontrivial finite-dimensional real inner product space `E`, for `1 ≤ p` and
`p ≠ Module.finrank ℝ E`, if two origin-symmetric convex bodies `K, L` with `0 ∈ interior K` and
`0 ∈ interior L` induce the same integrals against every even continuous function on
`Metric.sphere (0 : E) 1`, then `K = L`. -/
theorem eq_of_isOriginSymmetric_of_integral_even_lpSurfaceAreaMeasure_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {p : ℝ} (hp : 1 ≤ p) (hpn : p ≠ (Module.finrank ℝ E : ℝ))
    {K L : ConvexBody E} (hK_sym : K.IsOriginSymmetric) (hL_sym : L.IsOriginSymmetric)
    (h0K : (0 : E) ∈ interior (K : Set E)) (h0L : (0 : E) ∈ interior (L : Set E))
    (heq : ∀ φ : C(sphere (0 : E) 1, ℝ), (∀ u, φ (-u) = φ u) →
      ∫ u, φ u ∂(lpSurfaceAreaMeasure p K) = ∫ u, φ u ∂(lpSurfaceAreaMeasure p L)) :
    K = L := by
  have : IsFiniteMeasure (lpSurfaceAreaMeasure p K) := isFiniteMeasure_lpSurfaceAreaMeasure p K
  have : IsFiniteMeasure (lpSurfaceAreaMeasure p L) := isFiniteMeasure_lpSurfaceAreaMeasure p L
  have hK_even : ConvexBody.IsEvenSphereMeasure (lpSurfaceAreaMeasure p K) :=
    (ConvexBody.isEvenSphereMeasure_iff).mpr
      (lpSurfaceAreaMeasure_map_neg_of_isOriginSymmetric p hK_sym)
  have hL_even : ConvexBody.IsEvenSphereMeasure (lpSurfaceAreaMeasure p L) :=
    (ConvexBody.isEvenSphereMeasure_iff).mpr
      (lpSurfaceAreaMeasure_map_neg_of_isOriginSymmetric p hL_sym)
  have hmeas_eq : lpSurfaceAreaMeasure p K = lpSurfaceAreaMeasure p L := by
    refine measure_eq_of_integral_innerSupportFun_eq fun M ↦ ?_
    let ψ : C(sphere (0 : E) 1, ℝ) :=
      ⟨fun u ↦ M.innerSupportFun u.1, continuous_innerSupportFun_sphere M⟩
    let φ : C(sphere (0 : E) 1, ℝ) :=
      ⟨fun u ↦ (ψ u + ψ (-u)) / 2,
        (ψ.continuous.add (ψ.continuous.comp continuous_neg)).div_const 2⟩
    change ∫ u : sphere (0 : E) 1, ψ u ∂(lpSurfaceAreaMeasure p K) =
      ∫ u : sphere (0 : E) 1, ψ u ∂(lpSurfaceAreaMeasure p L)
    rw [← integral_evenSymm_continuousMap_eq hK_even ψ,
      ← integral_evenSymm_continuousMap_eq hL_even ψ]
    exact heq φ fun u ↦ by simp only [φ, ContinuousMap.coe_mk, neg_neg, add_comm]
  exact eq_of_isOriginSymmetric_lpSurfaceAreaMeasure_eq hp hpn hK_sym hL_sym h0K h0L hmeas_eq

/-! ### Section 4: Planar Evaluations and Infinite-Measure Soundness -/

/-- Soundness on infinite measures: `(⊤ : ℝ≥0∞) • volume.toSphere` on `S¹ ⊂ ℝ²` is not
concentrated on any great subsphere. -/
theorem isNotConcentratedOnGreatSubsphere_top_smul_toSphere_finTwo :
    let E2 := EuclideanSpace ℝ (Fin 2)
    IsNotConcentratedOnGreatSubsphere ((⊤ : ℝ≥0∞) • (volume : Measure E2).toSphere) := by
  intro E2
  have hvol : IsNotConcentratedOnGreatSubsphere (volume : Measure E2).toSphere := fun w ↦ by
    have hne : ({u : sphere (0 : E2) 1 | ⟪w.1, u.1⟫ ≠ 0}).Nonempty :=
      ⟨w, by rw [mem_ofPred_eq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere w]; norm_num⟩
    exact ((isOpen_sphere_inner_ne_zero w).measure_pos (volume : Measure E2).toSphere hne).ne'
  exact hvol.smul ENNReal.top_ne_zero

/-- Non-concentration of `lpSurfaceAreaMeasure 2 (ConvexBody.unitBall 2)` on `S¹ ⊂ ℝ²`. -/
theorem isNotConcentratedOnGreatSubsphere_unitBall_finTwo :
    IsNotConcentratedOnGreatSubsphere (lpSurfaceAreaMeasure 2 (ConvexBody.unitBall 2)) :=
  isNotConcentratedOnGreatSubsphere_lpSurfaceAreaMeasure 2 (ConvexBody.zero_mem_interior_unitBall 2)

/-- Sharpness counterexample: the antipodal Dirac measure `Measure.dirac e₀ + Measure.dirac (-e₀)`
on `S¹ ⊂ ℝ²` is even, yet concentrated on the great 0-sphere orthogonal to `e₁`. -/
theorem not_isNotConcentratedOnGreatSubsphere_antipodal_dirac_finTwo :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let e₀ : sphere (0 : E2) 1 :=
      ⟨EuclideanSpace.single 0 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let e₁ : sphere (0 : E2) 1 :=
      ⟨EuclideanSpace.single 1 1, by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    let ν : Measure (sphere (0 : E2) 1) := Measure.dirac e₀ + Measure.dirac (-e₀)
    ConvexBody.IsEvenSphereMeasure ν ∧
      ¬ IsNotConcentratedOnGreatSubsphere ν ∧
      ∫ u : sphere (0 : E2) 1, |⟪e₁.1, u.1⟫| ∂ν = 0 := by
  intro E2 e₀ e₁ ν
  have he10 : ⟪e₁.1, e₀.1⟫ = 0 := by
    change ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), EuclideanSpace.single (0 : Fin 2) 1⟫ = 0
    rw [EuclideanSpace.inner_single_left]
    simp
  have he1n0 : ⟪e₁.1, (-e₀).1⟫ = 0 := by
    change ⟪e₁.1, -e₀.1⟫ = 0
    rw [inner_neg_right, he10, neg_zero]
  have heven : ConvexBody.IsEvenSphereMeasure ν := by
    rw [ConvexBody.isEvenSphereMeasure_iff]
    dsimp [ν]
    rw [Measure.map_add (Measure.dirac e₀) (Measure.dirac (-e₀)) measurable_neg,
      Measure.map_dirac e₀, Measure.map_dirac (-e₀), neg_neg, add_comm]
  have hnot : ¬ IsNotConcentratedOnGreatSubsphere ν := by
    intro hnc
    apply hnc e₁
    have hmem0 : e₀ ∉ {u : sphere (0 : E2) 1 | ⟪e₁.1, u.1⟫ ≠ 0} := by
      rw [mem_ofPred_eq, not_not]; exact he10
    have hmem1 : -e₀ ∉ {u : sphere (0 : E2) 1 | ⟪e₁.1, u.1⟫ ≠ 0} := by
      rw [mem_ofPred_eq, not_not]; exact he1n0
    have hmeas : MeasurableSet {u : sphere (0 : E2) 1 | ⟪e₁.1, u.1⟫ ≠ 0} :=
      measurableSet_sphere_inner_ne_zero e₁
    simp only [ν, add_apply, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hmem0,
      Set.indicator_of_notMem hmem1, add_zero]
  have hint : ∫ u : sphere (0 : E2) 1, |⟪e₁.1, u.1⟫| ∂ν = 0 := by
    dsimp [ν]
    rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac, he10, he1n0, abs_zero, add_zero]
  exact ⟨heven, hnot, hint⟩

end PaperLib.Convex

end
