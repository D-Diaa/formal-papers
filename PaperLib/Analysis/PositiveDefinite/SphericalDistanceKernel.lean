module

public import PaperLib.Geometry.Sphere.ZonalIntegral
public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.Analysis.SpecialFunctions.HalfShiftGamma
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Spherical Lune Measures, Chordal Binomial Series, and Spherical Distance Kernels

On the unit sphere `Metric.sphere (0 : E) 1` of a finite-dimensional real inner product space `E`
of dimension `d + 1 ≥ 2` equipped with `TauCeti.Probability.uniformSphereMeasure E`, this module
establishes three connected results linking spherical integral geometry, half-integer binomial
series, and reproducing kernel Hilbert spaces:

1. **Sheppard's hemisphere-intersection and lune measure formula**: in every ambient dimension
   `Module.finrank ℝ E ≥ 2`, both the open spherical lune `InnerProductGeometry.sphericalLune`
   and the closed hemisphere intersection `Metric.closedHemisphere x ∩ Metric.closedHemisphere y`
   have normalized uniform sphere measure `(1 - Metric.sphericalDist 1 x y / π) / 2`, realizing
   the normalized geodesic kernel `1 - Metric.sphericalDist 1 x y / π` as a doubled hemisphere
   indicator correlation.
2. **Half-integer binomial series and inner-product power kernels**: the Taylor series
   `∑' n, Real.sqrtOneSubSeriesCoeff n * u ^ n = 1 - √(1 - u)` converges uniformly and absolutely
   on `[-1, 1]`, expanding the normalized chordal kernel `1 - dist x y / √2` into positive
   semidefinite inner-product power kernels `⟪x, y⟫_ℝ ^ ℓ`, together with worst-case equal-weight
   cubature lower bounds for spherical inner-product moments.
3. **Spherical cap-indicator and spherical distance kernels**: the scale-parametrized cap
   correlation kernel `Metric.sphericalCapIndicatorKernel E α` interpolates between the geodesic
   kernel at `α = 0` and the Stolarsky chordal kernel `1 - C_d * dist x y` at `α = 1`, satisfies a
   strict chordal lower bound for `0 < α < 1`, yields positive semidefiniteness of
   `Metric.centeredChordKernel E`, characterizes `Matrix.PosSemidef (Metric.sphericalDistanceKernel
   E c)` by `0 ≤ c` and `c * I_d ≤ 1`, and proves via Aronszajn's inclusion theorem that all
   parameters `0 < c < 1 / I_d` generate the same reproducing kernel Hilbert space with equivalent
   norms.

## Main declarations

* `Metric.uniformSphereMeasure_sphericalLune`, `Metric.uniformSphereMeasure_real_sphericalLune`,
  `Metric.uniformSphereMeasure_real_closedHemisphere_inter`,
  `Metric.integral_closedHemisphere_indicator_mul`.
* `Real.sqrtOneSubSeriesCoeff`, `Real.summable_sqrtOneSubSeriesCoeff`,
  `Real.hasSum_sqrtOneSubSeries`, `Metric.hasSum_one_sub_dist_div_sqrt_two`,
  `Matrix.posSemidef_inner_pow`, `Metric.integral_integral_inner_pow_le_avg_sum`.
* `Metric.sphericalCapIndicatorKernel`, `Metric.sphericalCapIndicatorKernel_zero`,
  `Metric.tendsto_sphericalCapIndicatorKernel_nhdsGT_zero`,
  `Metric.sphericalCapIndicatorKernel_one`,
  `Metric.one_sub_div_mul_dist_lt_sphericalCapIndicatorKernel`,
  `Metric.sphericalDistanceKernel`, `Metric.centeredChordKernel`,
  `Metric.posSemidef_centeredChordKernel`, `Metric.posSemidef_sphericalDistanceKernel_iff`,
  `Metric.sphericalDistanceKernel_rkhs_same_space`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Real Set Filter
open scoped ENNReal InnerProductSpace Nat RealInnerProductSpace Topology

/-! ### 1. Sheppard's Lune and Hemisphere-Intersection Measure Formulas -/

namespace Metric

section SheppardLune

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def orthoPairProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u₀ u₁ z : E) : E2 :=
  WithLp.toLp 2 ![⟪z, u₀⟫, ⟪z, u₁⟫]

private lemma measurable_orthoPairProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u₀ u₁ : E) : Measurable (orthoPairProj u₀ u₁) := by
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).measurable
  fin_cases i <;> (dsimp; fun_prop)

section AmbientSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_orthoPairProj_stdGaussian {u₀ u₁ : E} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (h01 : ⟪u₀, u₁⟫ = 0) :
    (stdGaussian E).map (orthoPairProj u₀ u₁) = stdGaussian E2 := by
  apply Measure.ext_of_charFun
  funext t
  have hinner : ∀ z : E, ⟪orthoPairProj u₀ u₁ z, t⟫ = ⟪z, t.ofLp 0 • u₀ + t.ofLp 1 • u₁⟫ := fun z ↦
    by simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, orthoPairProj, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, real_inner_smul_right]
  have hnorm : ‖t.ofLp 0 • u₀ + t.ofLp 1 • u₁‖ = ‖t‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₀, hu₁,
        mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, h01, mul_zero, mul_zero,
        mul_zero, add_zero, sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
  rw [charFun_apply, integral_map (measurable_orthoPairProj u₀ u₁).aemeasurable (by fun_prop)]
  simp_rw [hinner]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, hnorm]

private lemma stdGaussian_singleton_zero [Nontrivial E] : stdGaussian E {(0 : E)} = 0 := by
  rw [stdGaussian_eq_withDensity_norm E, withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

private lemma uniformSphereMeasure_sphericalLune_eq_stdGaussian_wedge {u₀ u₁ : E}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (h01 : ⟪u₀, u₁⟫ = 0) (θ : ℝ) :
    uniformSphereMeasure E
        (InnerProductGeometry.sphericalLune u₀ (Real.cos θ • u₀ + Real.sin θ • u₁)) =
      stdGaussian E2 {w : E2 | 0 < w.ofLp 0 ∧ 0 < Real.cos θ * w.ofLp 0 + Real.sin θ * w.ofLp 1} :=
  by
  have : Nontrivial E := ⟨⟨u₀, 0, fun h ↦ by simp [h] at hu₀⟩⟩
  let e : sphere (0 : E) 1 := ⟨u₀, by simp [hu₀]⟩
  let W : Set E2 := {w : E2 | 0 < w.ofLp 0 ∧ 0 < Real.cos θ * w.ofLp 0 + Real.sin θ * w.ofLp 1}
  have hc0 : Continuous (fun w : E2 ↦ w.ofLp 0) :=
    (continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
  have hc1 : Continuous (fun w : E2 ↦ w.ofLp 1) :=
    (continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 ↦ ℝ)
  have hW_meas : MeasurableSet W := (isOpen_lt continuous_const hc0).measurableSet.inter
    (isOpen_lt continuous_const ((continuous_const.mul hc0).add
      (continuous_const.mul hc1))).measurableSet
  rw [← stdGaussian_map_sphereDirection e,
    Measure.map_apply (measurable_sphereDirection e)
      (InnerProductGeometry.measurableSet_sphericalLune _ _),
    ← map_orthoPairProj_stdGaussian hu₀ hu₁ h01,
    Measure.map_apply (measurable_orthoPairProj u₀ u₁) hW_meas]
  refine measure_congr (ae_iff.mpr (measure_mono_null (fun z hz ↦ ?_)
    (stdGaussian_singleton_zero (E := E))))
  by_contra hz0
  have hz_ne : z ≠ 0 := hz0
  have hznorm : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz_ne)
  have hdir : (sphereDirection e z : E) = ‖z‖⁻¹ • z := coe_sphereDirection_of_ne_zero e hz_ne
  have hmem1 : z ∈ sphereDirection e ⁻¹'
      InnerProductGeometry.sphericalLune u₀ (Real.cos θ • u₀ + Real.sin θ • u₁) ↔
      z ∈ orthoPairProj u₀ u₁ ⁻¹' W := by
    simp only [mem_preimage, InnerProductGeometry.mem_sphericalLune_iff, hdir,
      real_inner_smul_left, mul_pos_iff_of_pos_left hznorm, inner_add_right,
      real_inner_smul_right, W, mem_ofPred_eq, orthoPairProj,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.cos θ * (‖z‖⁻¹ * ⟪z, u₀⟫) + Real.sin θ * (‖z‖⁻¹ * ⟪z, u₁⟫) =
        ‖z‖⁻¹ * (Real.cos θ * ⟪z, u₀⟫ + Real.sin θ * ⟪z, u₁⟫) by ring,
      mul_pos_iff_of_pos_left hznorm]
  exact hz hmem1

private lemma exists_orthonormal_decomp_of_finrank_ge_two {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hd : 2 ≤ Module.finrank ℝ F)
    (x y : sphere (0 : F) 1) :
    ∃ u₁ : F, ‖u₁‖ = 1 ∧ ⟪(x : F), u₁⟫ = 0 ∧
      (y : F) = Real.cos (InnerProductGeometry.angle (x : F) (y : F)) • (x : F) +
        Real.sin (InnerProductGeometry.angle (x : F) (y : F)) • u₁ := by
  have hx1 : ‖(x : F)‖ = 1 := norm_eq_of_mem_sphere x
  have hy1 : ‖(y : F)‖ = 1 := norm_eq_of_mem_sphere y
  set θ := InnerProductGeometry.angle (x : F) (y : F) with hθ_def
  have hxy : ⟪(x : F), (y : F)⟫ = Real.cos θ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (x : F) (y : F)
    rwa [← hθ_def, hx1, hy1, mul_one, mul_one, eq_comm] at h
  let w : F := (y : F) - Real.cos θ • (x : F)
  have hw_orth : ⟪(x : F), w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, hxy, real_inner_self_eq_norm_sq, hx1]
    ring
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)
  have hw_norm : ‖w‖ = Real.sin θ := (sq_eq_sq₀ (norm_nonneg w) hsin_nonneg).mp <| by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx1, hy1, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm (x : F) (y : F), hxy]
    linear_combination -Real.sin_sq_add_cos_sq θ
  by_cases hsin : Real.sin θ = 0
  · have hy_eq : (y : F) = Real.cos θ • (x : F) :=
      sub_eq_zero.mp (norm_eq_zero.mp (hw_norm.trans hsin))
    have hfin_span : Module.finrank ℝ (ℝ ∙ (x : F)) = 1 :=
      finrank_span_singleton (ne_zero_of_mem_sphere one_ne_zero x)
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : F))
    have : Nontrivial (ℝ ∙ (x : F))ᗮ :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (M := (ℝ ∙ (x : F))ᗮ) (by omega)
    obtain ⟨v, hv0⟩ := exists_ne (0 : (ℝ ∙ (x : F))ᗮ)
    have hv_pos : 0 < ‖(v : F)‖ := norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mpr hv0)
    refine ⟨‖(v : F)‖⁻¹ • (v : F), ?_, ?_, by rw [hsin, zero_smul, add_zero, hy_eq]⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2,
        mul_zero]
  · have hsin_pos : 0 < Real.sin θ := lt_of_le_of_ne hsin_nonneg (Ne.symm hsin)
    refine ⟨(Real.sin θ)⁻¹ • w, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hw_norm,
        inv_mul_cancel₀ hsin_pos.ne']
    · rw [real_inner_smul_right, hw_orth, mul_zero]
    · simp only [w, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, add_sub_cancel]

/-- **Sheppard's Lune Measure Formula (`ENNReal`)**: in every finite-dimensional real inner product
space `E` with `2 ≤ Module.finrank ℝ E`, the normalized uniform sphere measure of the open
spherical lune `InnerProductGeometry.sphericalLune (x : E) (y : E)` is
`(1 - sphericalDist 1 x y / π) / 2`. -/
theorem uniformSphereMeasure_sphericalLune (hd : 2 ≤ Module.finrank ℝ E) (x y : sphere (0 : E) 1) :
    uniformSphereMeasure E (InnerProductGeometry.sphericalLune (x : E) (y : E)) =
      ENNReal.ofReal ((1 - sphericalDist 1 x y / Real.pi) / 2) := by
  obtain ⟨u₁, hu₁, hx_orth, hy_eq⟩ := exists_orthonormal_decomp_of_finrank_ge_two hd x y
  set θ := InnerProductGeometry.angle (x : E) (y : E) with hθ_def
  let e₀ : E3 := EuclideanSpace.single 0 1
  let e₁ : E3 := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  let y₃ : E3 := Real.cos θ • e₀ + Real.sin θ • e₁
  have hy₃_norm : ‖y₃‖ = 1 := norm_cos_smul_add_sin_smul_of_norm_eq zero_le_one he₀ he₁ he01 θ
  have hang₃ : InnerProductGeometry.angle e₀ y₃ = θ := by
    rw [InnerProductGeometry.angle, he₀, hy₃_norm, mul_one, div_one,
      show ⟪e₀, y₃⟫ = Real.cos θ by
        simp [y₃, inner_add_right, real_inner_smul_right, he₀, he01],
      Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)]
  rw [hy_eq, uniformSphereMeasure_sphericalLune_eq_stdGaussian_wedge (norm_eq_of_mem_sphere x) hu₁
      hx_orth θ, ← uniformSphereMeasure_sphericalLune_eq_stdGaussian_wedge he₀ he₁ he01 θ,
    uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul,
    InnerProductGeometry.toSphere_volume_univ_fin3,
    InnerProductGeometry.toSphere_volume_sphericalLune he₀ hy₃_norm, hang₃, sphericalDist_one,
    ← hθ_def, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]; ring

/-- **Sheppard's Lune Measure Formula (`ℝ`)**: in every finite-dimensional real inner product
space `E` with `2 ≤ Module.finrank ℝ E`, the real-valued uniform sphere measure of
`InnerProductGeometry.sphericalLune (x : E) (y : E)` is `(1 - sphericalDist 1 x y / π) / 2`. -/
theorem uniformSphereMeasure_real_sphericalLune (hd : 2 ≤ Module.finrank ℝ E)
    (x y : sphere (0 : E) 1) :
    (uniformSphereMeasure E).real (InnerProductGeometry.sphericalLune (x : E) (y : E)) =
      (1 - sphericalDist 1 x y / Real.pi) / 2 := by
  have hle : sphericalDist 1 x y / Real.pi ≤ 1 :=
    (div_le_one Real.pi_pos).mpr (by simpa using sphericalDist_le_mul_pi zero_le_one x y)
  rw [measureReal_def, uniformSphereMeasure_sphericalLune hd x y,
    ENNReal.toReal_ofReal (by linarith)]

/-- **Sheppard's Closed Hemisphere Intersection Formula (`ENNReal`)**: for `2 ≤ Module.finrank ℝ E`
and `x, y ∈ sphere (0 : E) 1`, the intersection of `closedHemisphere (x : E)` and
`closedHemisphere (y : E)` has uniform sphere measure
`ENNReal.ofReal ((1 - sphericalDist 1 x y / π) / 2)`. -/
theorem uniformSphereMeasure_closedHemisphere_inter (hd : 2 ≤ Module.finrank ℝ E)
    (x y : sphere (0 : E) 1) :
    uniformSphereMeasure E (closedHemisphere (x : E) ∩ closedHemisphere (y : E)) =
      ENNReal.ofReal ((1 - sphericalDist 1 x y / Real.pi) / 2) := by
  rw [← uniformSphereMeasure_sphericalLune hd x y]
  have hsub : InnerProductGeometry.sphericalLune (x : E) (y : E) ⊆
      closedHemisphere (x : E) ∩ closedHemisphere (y : E) := fun z hz ↦ by
    rw [InnerProductGeometry.mem_sphericalLune_iff] at hz
    exact ⟨mem_closedHemisphere.mpr hz.1.le, mem_closedHemisphere.mpr hz.2.le⟩
  let N : Set (sphere (0 : E) 1) :=
    {z : sphere (0 : E) 1 | ⟪(x : E), (z : E)⟫ = 0} ∪
      {z : sphere (0 : E) 1 | ⟪(y : E), (z : E)⟫ = 0}
  have hcov : closedHemisphere (x : E) ∩ closedHemisphere (y : E) ⊆
      InnerProductGeometry.sphericalLune (x : E) (y : E) ∪ N := fun z ⟨hx, hy⟩ ↦ by
    by_cases hlune : z ∈ InnerProductGeometry.sphericalLune (x : E) (y : E)
    · exact Or.inl hlune
    · rw [mem_closedHemisphere] at hx hy
      rw [InnerProductGeometry.mem_sphericalLune_iff, not_and_or, not_lt, not_lt] at hlune
      exact Or.inr (hlune.imp (fun hx0 ↦ by rw [mem_ofPred_eq, real_inner_comm]; linarith)
        (fun hy0 ↦ by rw [mem_ofPred_eq, real_inner_comm]; linarith))
  have hnull : uniformSphereMeasure E N = 0 :=
    measure_union_null (uniformSphereMeasure_inner_eq_zero hd x 0)
      (uniformSphereMeasure_inner_eq_zero hd y 0)
  refine le_antisymm ?_ (measure_mono hsub)
  exact (measure_mono hcov).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))

/-- **Sheppard's Closed Hemisphere Intersection Formula (`ℝ`)**: for `2 ≤ Module.finrank ℝ E`
and `x, y ∈ sphere (0 : E) 1`, `(uniformSphereMeasure E).real` assigns mass
`(1 - sphericalDist 1 x y / π) / 2` to `closedHemisphere (x : E) ∩ closedHemisphere (y : E)`. -/
theorem uniformSphereMeasure_real_closedHemisphere_inter (hd : 2 ≤ Module.finrank ℝ E)
    (x y : sphere (0 : E) 1) :
    (uniformSphereMeasure E).real (closedHemisphere (x : E) ∩ closedHemisphere (y : E)) =
      (1 - sphericalDist 1 x y / Real.pi) / 2 := by
  rw [measureReal_def, uniformSphereMeasure_closedHemisphere_inter hd x y,
    ← uniformSphereMeasure_sphericalLune hd x y, ← measureReal_def,
    uniformSphereMeasure_real_sphericalLune hd x y]

/-- Doubled hemisphere-indicator correlation representation of the normalized geodesic kernel
`1 - sphericalDist 1 x y / π`. -/
theorem integral_closedHemisphere_indicator_mul (hd : 2 ≤ Module.finrank ℝ E)
    (x y : sphere (0 : E) 1) :
    2 * ∫ z : sphere (0 : E) 1,
        (closedHemisphere (z : E)).indicator (1 : sphere (0 : E) 1 → ℝ) x *
          (closedHemisphere (z : E)).indicator (1 : sphere (0 : E) 1 → ℝ) y
        ∂uniformSphereMeasure E =
      1 - sphericalDist 1 x y / Real.pi := by
  have hpoint : ∀ z : sphere (0 : E) 1,
      (closedHemisphere (z : E)).indicator (1 : sphere (0 : E) 1 → ℝ) x *
        (closedHemisphere (z : E)).indicator (1 : sphere (0 : E) 1 → ℝ) y =
      (closedHemisphere (x : E) ∩ closedHemisphere (y : E)).indicator
        (1 : sphere (0 : E) 1 → ℝ) z := fun z ↦ by
    have hx : x ∈ closedHemisphere (z : E) ↔ z ∈ closedHemisphere (x : E) := by
      simp [mem_closedHemisphere, real_inner_comm]
    have hy : y ∈ closedHemisphere (z : E) ↔ z ∈ closedHemisphere (y : E) := by
      simp [mem_closedHemisphere, real_inner_comm]
    by_cases hzx : z ∈ closedHemisphere (x : E) <;>
      by_cases hzy : z ∈ closedHemisphere (y : E) <;> simp [hx, hy, hzx, hzy]
  simp_rw [hpoint]
  rw [integral_indicator_one ((isClosed_closedHemisphere (x : E)).inter
      (isClosed_closedHemisphere (y : E))).measurableSet,
    uniformSphereMeasure_real_closedHemisphere_inter hd x y]
  ring

end AmbientSphere

end SheppardLune

end Metric

/-! ### 2. Half-Integer Binomial Series of `1 - √(1 - u)` and Inner-Product Power Kernels -/

namespace Real

/-- The `n`-th Taylor coefficient of `1 - √(1 - u)` around `u = 0`: `0` at `n = 0` and
`-(ascPochhammer ℝ n).eval (-1 / 2) / n!` for `n ≥ 1`. -/
def sqrtOneSubSeriesCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else -(ascPochhammer ℝ n).eval (-1 / 2) / (n ! : ℝ)

/-- Definitional unfolding of `Real.sqrtOneSubSeriesCoeff`. -/
theorem sqrtOneSubSeriesCoeff_def (n : ℕ) :
    sqrtOneSubSeriesCoeff n =
      if n = 0 then 0 else -(ascPochhammer ℝ n).eval (-1 / 2) / (n ! : ℝ) := by rfl

@[simp, grind =]
theorem sqrtOneSubSeriesCoeff_zero : sqrtOneSubSeriesCoeff 0 = 0 := by simp [sqrtOneSubSeriesCoeff]

theorem sqrtOneSubSeriesCoeff_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    sqrtOneSubSeriesCoeff n = -(ascPochhammer ℝ n).eval (-1 / 2) / (n ! : ℝ) := by
  simp [sqrtOneSubSeriesCoeff, hn]

theorem sqrtOneSubSeriesCoeff_succ (k : ℕ) :
    sqrtOneSubSeriesCoeff (k + 1) =
      -(ascPochhammer ℝ (k + 1)).eval (-1 / 2) / ((k + 1)! : ℝ) :=
  sqrtOneSubSeriesCoeff_of_ne_zero (Nat.succ_ne_zero k)

theorem sqrtOneSubSeriesCoeff_one : sqrtOneSubSeriesCoeff 1 = 1 / 2 := by
  rw [sqrtOneSubSeriesCoeff_of_ne_zero one_ne_zero]; simp [ascPochhammer_one]; norm_num

theorem sqrtOneSubSeriesCoeff_two : sqrtOneSubSeriesCoeff 2 = 1 / 8 := by
  rw [sqrtOneSubSeriesCoeff_of_ne_zero two_ne_zero, show (2 : ℕ) = 1 + 1 from rfl,
    ascPochhammer_succ_right, ascPochhammer_one]
  simp; norm_num

/-- Strict positivity of `Real.sqrtOneSubSeriesCoeff n` for all `n ≥ 1`. -/
theorem sqrtOneSubSeriesCoeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sqrtOneSubSeriesCoeff n := by
  rw [sqrtOneSubSeriesCoeff_of_ne_zero (by omega)]
  exact neg_ascPochhammer_neg_half_div_factorial_pos hn

/-- Nonnegativity of `Real.sqrtOneSubSeriesCoeff n` for all `n : ℕ`. -/
theorem sqrtOneSubSeriesCoeff_nonneg (n : ℕ) : 0 ≤ sqrtOneSubSeriesCoeff n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (sqrtOneSubSeriesCoeff_pos hn).le

/-- Summability of `Real.sqrtOneSubSeriesCoeff`. -/
theorem summable_sqrtOneSubSeriesCoeff : Summable sqrtOneSubSeriesCoeff := by
  rw [← summable_nat_add_iff 2]
  have hbound : ∀ m : ℕ, sqrtOneSubSeriesCoeff (m + 2) ≤
      (2 * √π)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun m ↦ by
    let k : ℕ := m + 1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.succ_le_succ (Nat.zero_le m))
    have hfac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hcoeff : sqrtOneSubSeriesCoeff (k + 1) =
        1 / (2 * ((k : ℝ) + 1) * √π * halfShiftGammaRatio ((k : ℝ) + 1 / 2)) := by
      rw [sqrtOneSubSeriesCoeff_succ,
        neg_ascPochhammer_neg_half_div_factorial (by omega : 1 ≤ k + 1),
        Nat.add_sub_cancel, hfac,
        show 2 * (((k : ℝ) + 1) * (k ! : ℝ)) = 2 * ((k : ℝ) + 1) * (k ! : ℝ) by ring,
        div_mul_eq_div_div, div_right_comm, ascPochhammer_half_div_factorial_eq_Gamma,
        halfShiftGammaRatio_def, show (k : ℝ) + 1 / 2 + 1 / 2 = (k : ℝ) + 1 by ring]
      have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have hG1 : Gamma ((k : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      have hG2 : Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpi, hG1, hG2, hk1]
    have hlow := sqrt_sub_half_lt_halfShiftGammaRatio (x := (k : ℝ) + 1 / 2) (by linarith)
    rw [show (k : ℝ) + 1 / 2 - 1 / 2 = (k : ℝ) by ring] at hlow
    have hrpow : (k : ℝ) * √(k : ℝ) = (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_one_add' hk_pos.le (by norm_num)]; norm_num
    have hden : 2 * √π * (k : ℝ) ^ (3 / 2 : ℝ) ≤
        2 * ((k : ℝ) + 1) * √π * halfShiftGammaRatio ((k : ℝ) + 1 / 2) := by
      rw [← hrpow, show 2 * √π * ((k : ℝ) * √(k : ℝ)) = (2 * (k : ℝ) * √π) * √(k : ℝ) by ring]
      refine mul_le_mul ?_ hlow.le (sqrt_nonneg _) (by positivity)
      nlinarith [sqrt_pos.mpr pi_pos]
    change sqrtOneSubSeriesCoeff (k + 1) ≤ (2 * √π)⁻¹ * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹
    rw [hcoeff]
    exact (one_div_le_one_div_of_le (by positivity) hden).trans_eq (by ring)
  have hsum_maj : Summable (fun m : ℕ ↦ (2 * √π)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
      Nat.succ_injective).mul_left _
  exact Summable.of_nonneg_of_le (fun _ ↦ sqrtOneSubSeriesCoeff_nonneg _) hbound hsum_maj

private lemma ring_choose_half_mul_neg_pow {n : ℕ} (hn : n ≠ 0) (u : ℝ) :
    Ring.choose (1 / 2 : ℝ) n * (-u) ^ n = -sqrtOneSubSeriesCoeff n * u ^ n := by
  rw [sqrtOneSubSeriesCoeff_of_ne_zero hn, Ring.choose_eq_smul,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    ← descPochhammer_eval_eq_ascPochhammer, smul_eq_mul, inv_eq_one_div,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    ascPochhammer_eval_neg_eq_descPochhammer (R := ℝ) (1 / 2 : ℝ) n,
    show (-u) ^ n = (-1 : ℝ) ^ n * u ^ n by rw [← mul_pow]; ring]
  ring

private lemma hasSum_sqrtOneSubSeries_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ sqrtOneSubSeriesCoeff n * u ^ n) (1 - √(1 - u)) := by
  have hball : (-u : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (abs_lt.mpr ⟨hu.1, hu.2⟩)
  have hfp := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum hball
  simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate]
    at hfp
  rw [show (1 : ℝ) + -u = 1 - u by ring, ← sqrt_eq_rpow] at hfp
  refine ((hasSum_ite_eq (0 : ℕ) (1 : ℝ)).sub hfp).congr_fun fun n ↦ ?_
  split_ifs with hn
  · subst hn; simp
  · rw [ring_choose_half_mul_neg_pow hn u]; ring

/-- **Uniform Half-Integer Binomial Series on `[-1, 1]`**: for every `u ∈ [-1, 1]`,
`∑_{n = 0}^∞ sqrtOneSubSeriesCoeff n * u ^ n = 1 - √(1 - u)`. -/
theorem hasSum_sqrtOneSubSeries {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ sqrtOneSubSeriesCoeff n * u ^ n) (1 - √(1 - u)) := by
  have habs_le : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → ∀ n : ℕ,
      ‖sqrtOneSubSeriesCoeff n * x ^ n‖ ≤ sqrtOneSubSeriesCoeff n := fun hx n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrtOneSubSeriesCoeff_nonneg n), abs_pow]
    exact mul_le_of_le_one_right (sqrtOneSubSeriesCoeff_nonneg n)
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))
  have hsum_u : Summable (fun n : ℕ ↦ sqrtOneSubSeriesCoeff n * u ^ n) :=
    Summable.of_norm_bounded summable_sqrtOneSubSeriesCoeff (habs_le hu)
  have hcont_lhs : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, sqrtOneSubSeriesCoeff n * x ^ n)
      (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
      summable_sqrtOneSubSeriesCoeff fun n _ hx ↦ habs_le hx n
  have hcont_rhs : ContinuousOn (fun x : ℝ ↦ 1 - √(1 - x)) (Icc (-1 : ℝ) 1) := by fun_prop
  have heq_Ioo : EqOn (fun x : ℝ ↦ ∑' n : ℕ, sqrtOneSubSeriesCoeff n * x ^ n)
      (fun x : ℝ ↦ 1 - √(1 - x)) (Ioo (-1 : ℝ) 1) :=
    fun _ hx ↦ (hasSum_sqrtOneSubSeries_of_mem_Ioo hx).tsum_eq
  have hclos : closure (Ioo (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 :=
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)
  have heq_u : (∑' n : ℕ, sqrtOneSubSeriesCoeff n * u ^ n) = 1 - √(1 - u) :=
    heq_Ioo.of_subset_closure (hclos ▸ hcont_lhs) (hclos ▸ hcont_rhs) Ioo_subset_Icc_self
      (hclos ▸ Subset.rfl) hu
  exact heq_u ▸ hsum_u.hasSum

/-- `tsum` form of `Real.hasSum_sqrtOneSubSeries` on `[-1, 1]`. -/
theorem tsum_sqrtOneSubSeries {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    (∑' n : ℕ, sqrtOneSubSeriesCoeff n * u ^ n) = 1 - √(1 - u) :=
  (hasSum_sqrtOneSubSeries hu).tsum_eq

/-- At the boundary point `u = 1`, `∑_{n = 0}^∞ sqrtOneSubSeriesCoeff n = 1`. -/
theorem hasSum_sqrtOneSubSeriesCoeff : HasSum sqrtOneSubSeriesCoeff 1 := by
  simpa using hasSum_sqrtOneSubSeries (u := 1) ⟨by norm_num, le_rfl⟩

/-- `tsum` form of `Real.hasSum_sqrtOneSubSeriesCoeff`. -/
theorem tsum_sqrtOneSubSeriesCoeff : (∑' n : ℕ, sqrtOneSubSeriesCoeff n) = 1 :=
  hasSum_sqrtOneSubSeriesCoeff.tsum_eq

end Real

namespace Matrix

/-- For every real inner product space `E` and every exponent `ℓ : ℕ`, the inner-product power
kernel `(x, y) ↦ ⟪x, y⟫_ℝ ^ ℓ` is positive semidefinite. -/
theorem posSemidef_inner_pow {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : ℕ) : Matrix.PosSemidef (fun x y : E ↦ ⟪x, y⟫_ℝ ^ ℓ) :=
  (TauCeti.posSemidef_gram ℝ (id : E → E)).hadamard_pow ℓ

end Matrix

namespace Metric

section ChordalBinomialAndCubature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Chordal Binomial Expansion on the Unit Sphere**: for any `x, y ∈ sphere (0 : E) 1`,
`∑_{n = 0}^∞ Real.sqrtOneSubSeriesCoeff n * ⟪(x : E), (y : E)⟫ ^ n = 1 - dist x y / √2`. -/
theorem hasSum_one_sub_dist_div_sqrt_two (x y : sphere (0 : E) 1) :
    HasSum (fun n : ℕ ↦ Real.sqrtOneSubSeriesCoeff n * ⟪(x : E), (y : E)⟫ ^ n)
      (1 - dist x y / √2) := by
  have hmem : ⟪(x : E), (y : E)⟫ ∈ Icc (-1 : ℝ) 1 := abs_le.mp
    (by simpa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y] using
      abs_real_inner_le_norm (x : E) (y : E))
  have hdist : dist x y / √2 = √(1 - ⟪(x : E), (y : E)⟫) :=
    (sq_eq_sq₀ (div_nonneg dist_nonneg (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg _)).mp <| by
      rw [div_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by linarith [hmem.2]),
        dist_sq_unitSphere_eq x y, mul_div_cancel_left₀ _ two_ne_zero]
  exact hdist ▸ Real.hasSum_sqrtOneSubSeries hmem

/-- `tsum` form of `Metric.hasSum_one_sub_dist_div_sqrt_two`. -/
theorem tsum_one_sub_dist_div_sqrt_two (x y : sphere (0 : E) 1) :
    (∑' n : ℕ, Real.sqrtOneSubSeriesCoeff n * ⟪(x : E), (y : E)⟫ ^ n) = 1 - dist x y / √2 :=
  (hasSum_one_sub_dist_div_sqrt_two x y).tsum_eq

/-- Positive semidefiniteness of the normalized chordal kernel `1 - dist x y / √2` on the unit
sphere of any real inner product space, obtained directly from its nonnegative binomial power
series expansion. -/
theorem posSemidef_one_sub_dist_div_sqrt_two :
    Matrix.PosSemidef (fun x y : sphere (0 : E) 1 ↦ 1 - dist x y / √2) := by
  have hgram := TauCeti.posSemidef_gram ℝ (Subtype.val : sphere (0 : E) 1 → E)
  have hpsd := TauCeti.posSemidef_powerSeriesKernel_of_re_diag_le (R := 1)
    Real.sqrtOneSubSeriesCoeff_nonneg hgram
    (fun x ↦ by simp [norm_eq_of_mem_sphere x]) (by simpa using Real.summable_sqrtOneSubSeriesCoeff)
  have heq : (fun x y : sphere (0 : E) 1 ↦ 1 - dist x y / √2) =
      TauCeti.powerSeriesKernel Real.sqrtOneSubSeriesCoeff
        (fun x y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫) := by
    ext x y; rw [TauCeti.powerSeriesKernel_def, ← tsum_one_sub_dist_div_sqrt_two x y]; rfl
  rwa [heq]

private lemma exists_linearIsometryEquiv_sphere_apply (x y : sphere (0 : E) 1) :
    ∃ f : E ≃ₗᵢ[ℝ] E, f (x : E) = (y : E) := by
  by_cases hxy : (x : E) = (y : E)
  · exact ⟨LinearIsometryEquiv.refl ℝ E, hxy⟩
  · let w : E := (x : E) - (y : E)
    have forth : (x : E) + (y : E) ∈ (ℝ ∙ w)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      simp only [w, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, real_inner_comm (y : E) (x : E)]; ring
    refine ⟨(ℝ ∙ w)ᗮ.reflection, ?_⟩
    have hdecomp : (x : E) = (1 / 2 : ℝ) • ((x : E) + (y : E)) + (1 / 2 : ℝ) • w := by
      dsimp only [w]
      rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
      norm_num
    rw [hdecomp, map_add, map_smul, map_smul, Submodule.reflection_mem_subspace_eq_self forth,
      Submodule.reflection_orthogonalComplement_singleton_eq_neg w]
    dsimp only [w]
    rw [smul_add, smul_neg, smul_sub, neg_sub, add_comm ((1 / 2 : ℝ) • (x : E)),
      add_add_sub_cancel, ← add_smul]
    norm_num

private lemma integral_inner_pow_uniformSphereMeasure_eq [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ℓ : ℕ) (x y : sphere (0 : E) 1) :
    (∫ v : sphere (0 : E) 1, ⟪(x : E), (v : E)⟫ ^ ℓ ∂uniformSphereMeasure E) =
      ∫ v : sphere (0 : E) 1, ⟪(y : E), (v : E)⟫ ^ ℓ ∂uniformSphereMeasure E := by
  obtain ⟨f, hfx⟩ := exists_linearIsometryEquiv_sphere_apply x y
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun u hu ↦ by simpa using hu
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hm := integral_map (μ := uniformSphereMeasure E) hg.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun v : sphere (0 : E) 1 ↦ ⟪(y : E), (v : E)⟫ ^ ℓ) _)
  rw [f.map_uniformSphereMeasure] at hm
  rw [hm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    change ⟪(x : E), (v : E)⟫ ^ ℓ = ⟪(y : E), f (v : E)⟫ ^ ℓ
    rw [← hfx, f.inner_map_map])

/-- **Equal-Weight Cubature Lower Bound for Spherical Inner-Product Moments**: in any nontrivial
finite-dimensional real inner product space `E`, for every degree `ℓ : ℕ`, `N ≥ 1`, and point
configuration `x : Fin N → sphere (0 : E) 1`, the double uniform-sphere integral of `⟪u, v⟫ ^ ℓ`
is bounded above by the empirical double average `(1 / N ^ 2) * ∑ m, ∑ n, ⟪x m, x n⟫ ^ ℓ`. -/
theorem integral_integral_inner_pow_le_avg_sum [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (ℓ : ℕ) {N : ℕ} (hN : 1 ≤ N) (x : Fin N → sphere (0 : E) 1) :
    (∫ u : sphere (0 : E) 1, ∫ v : sphere (0 : E) 1, ⟪(u : E), (v : E)⟫ ^ ℓ
        ∂uniformSphereMeasure E ∂uniformSphereMeasure E) ≤
      (1 / (N : ℝ) ^ 2) * ∑ m : Fin N, ∑ n : Fin N, ⟪(x m : E), (x n : E)⟫ ^ ℓ := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let K : sphere (0 : E) 1 → sphere (0 : E) 1 → ℝ := fun u v ↦ ⟪(u : E), (v : E)⟫ ^ ℓ
  have hk : Matrix.PosSemidef K :=
    show Matrix.PosSemidef (Matrix.submatrix (fun u v : E ↦ ⟪u, v⟫_ℝ ^ ℓ) Subtype.val Subtype.val)
      from (Matrix.posSemidef_inner_pow (E := E) ℓ).submatrix Subtype.val
  have hcont : Continuous (Function.uncurry K) := by
    change Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ⟪(p.1 : E), (p.2 : E)⟫ ^ ℓ)
    fun_prop
  let μ := uniformSphereMeasure E
  have hInt : Integrable hk.kolmogorovFeature μ := hk.integrable_kolmogorovFeature hcont μ
  let w : Fin N → ℝ := fun _ ↦ 1 / (N : ℝ)
  let : RKHS ℝ hk.KolmogorovSpace (sphere (0 : E) 1) ℝ := hk.rkhs
  have hnonneg : 0 ≤ ‖RKHS.quadratureErrorCLM (hk.kernelMeanEmbedding μ) x w‖ ^ 2 := sq_nonneg _
  rw [hk.norm_quadratureErrorCLM_kernelMeanEmbedding_sq hInt x w] at hnonneg
  let x₀ : sphere (0 : E) 1 := x ⟨0, by omega⟩
  set I := ∫ v : sphere (0 : E) 1, K x₀ v ∂μ
  have hsingle : ∀ u : sphere (0 : E) 1, (∫ v : sphere (0 : E) 1, K u v ∂μ) = I :=
    fun u ↦ integral_inner_pow_uniformSphereMeasure_eq ℓ u x₀
  have hdouble1 : (∫ u : sphere (0 : E) 1, ∫ v : sphere (0 : E) 1, K u v ∂μ ∂μ) = I := by
    simp_rw [hsingle]; simp [μ]
  have hdouble2 : (∫ y : sphere (0 : E) 1, ∫ z : sphere (0 : E) 1, K z y ∂μ ∂μ) = I := by
    have hsymm : ∀ y z : sphere (0 : E) 1, K z y = K y z := fun y z ↦ by simp [K, real_inner_comm]
    simp_rw [hsymm, hsingle]; simp [μ]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmid : (∑ j : Fin N, w j * ∫ y : sphere (0 : E) 1, K (x j) y ∂μ) = I := by
    simp_rw [hsingle, w]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  have hrhs : (∑ j : Fin N, ∑ l : Fin N, w j * w l * K (x j) (x l)) =
      (1 / (N : ℝ) ^ 2) * ∑ m : Fin N, ∑ n : Fin N, ⟪(x m : E), (x n : E)⟫ ^ ℓ := by
    simp only [w, K, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hdouble2, hmid, hrhs] at hnonneg
  change (∫ u : sphere (0 : E) 1, ∫ v : sphere (0 : E) 1, K u v ∂μ ∂μ) ≤ _
  linarith [hdouble1]

end ChordalBinomialAndCubature

/-! ### 3. Spherical Cap-Indicator Kernel, Spherical Distance Kernel, and Aronszajn Equivalence -/

section CapIndicatorHelpers

private def clampUnit (u : ℝ) : ℝ := max (-1 : ℝ) (min 1 u)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampUnit_neg (u : ℝ) : clampUnit (-u) = -clampUnit u := by
  simp only [clampUnit, max_def, min_def]; split_ifs <;> linarith

private lemma clampUnit_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : clampUnit u = u := by
  rw [clampUnit, min_eq_right hu.2, max_eq_right hu.1]

private lemma clampUnit_min (u v : ℝ) : clampUnit (min u v) = min (clampUnit u) (clampUnit v) :=
  (show Monotone clampUnit from fun _ _ hab ↦ max_le_max le_rfl (min_le_min le_rfl hab)).map_min

private lemma abs_clampUnit_sub_le (u v : ℝ) : |clampUnit u - clampUnit v| ≤ |u - v| := by
  rw [abs_le]; simp only [clampUnit, max_def, min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_clampUnit_sub_lt_of_one_lt {u v : ℝ} (hu : 1 < u) (hvu : v < u) :
    |clampUnit u - clampUnit v| < |u - v| := by
  rw [abs_of_pos (sub_pos.mpr hvu), abs_lt]
  simp only [clampUnit, max_def, min_def]
  split_ifs <;> constructor <;> linarith

private lemma intervalIntegral_indicator_Iic_one (c : ℝ) :
    (∫ t in (-1 : ℝ)..1, (Iic c).indicator (1 : ℝ → ℝ) t) = clampUnit c + 1 := by
  rcases le_total c (-1) with hc1 | hc1
  · rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ∈ Ioc (-1 : ℝ) 1) ↦
        indicator_of_notMem (not_le.mpr (lt_of_le_of_lt hc1 ht.1)) _]
    rw [clampUnit, min_eq_right (by linarith), max_eq_left hc1]; ring
  · rcases le_total 1 c with h1c | h1c
    · rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioc fun t ht ↦
          indicator_of_mem (mem_Iic.mpr (ht.2.trans h1c)) _]
      simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, sub_neg_eq_add,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1 + 1)]
      rw [clampUnit, min_eq_left h1c, max_eq_right (by norm_num)]
    · have hmeas_ind : AEStronglyMeasurable ((Iic c).indicator (1 : ℝ → ℝ))
          (volume.restrict (uIoc (-1 : ℝ) 1)) :=
        (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
      have hint : IntervalIntegrable ((Iic c).indicator (1 : ℝ → ℝ)) volume (-1) 1 := by
        rw [intervalIntegrable_iff]
        have : IsFiniteMeasure (volume.restrict (uIoc (-1 : ℝ) 1)) := by
          rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; infer_instance
        exact Integrable.of_bound hmeas_ind 1
          (Filter.Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Iic c <;> simp [ht])
      have hmem_uIcc : c ∈ uIcc (-1 : ℝ) 1 := by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨hc1, h1c⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set (uIcc_subset_uIcc_left hmem_uIcc))
          (hint.mono_set (uIcc_subset_uIcc_right hmem_uIcc)),
        intervalIntegral.integral_of_le hc1, intervalIntegral.integral_of_le h1c,
        setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioc fun t ht ↦
          indicator_of_mem (mem_Iic.mpr ht.2) _,
        setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ∈ Ioc c 1) ↦
          indicator_of_notMem (not_le.mpr ht.1) _]
      simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, sub_neg_eq_add,
        max_eq_left (by linarith : 0 ≤ c + 1), add_zero, clampUnit_of_mem_Icc ⟨hc1, h1c⟩]

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_fintype_sum_real {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    (∑ i : ι, ∫ a, f i a ∂μ) = ∫ a, (∑ i : ι, f i a) ∂μ := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
  simp_rw [Finset.sum_insert hi]
  rw [integral_add (hf i) (integrable_finset_sum_real s fun j _ ↦ hf j), ih]

end CapIndicatorHelpers

section CapIndicatorKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def capIndProd (α : ℝ) (x y : sphere (0 : E) 1) (t : ℝ) (z : sphere (0 : E) 1) : ℝ :=
  (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) x *
    (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) y

private lemma measurable_uncurry_capInd (α : ℝ) (x : sphere (0 : E) 1) :
    Measurable (fun p : ℝ × sphere (0 : E) 1 ↦
      (closedSphericalCap (p.2 : E) (α * p.1)).indicator (1 : sphere (0 : E) 1 → ℝ) x) := by
  let S : Set (ℝ × sphere (0 : E) 1) := {p | α * p.1 ≤ ⟪(x : E), (p.2 : E)⟫}
  have heq : (fun p : ℝ × sphere (0 : E) 1 ↦
      (closedSphericalCap (p.2 : E) (α * p.1)).indicator (1 : sphere (0 : E) 1 → ℝ) x) =
      S.indicator (1 : ℝ × sphere (0 : E) 1 → ℝ) := by
    ext p
    have hiff : x ∈ closedSphericalCap (p.2 : E) (α * p.1) ↔ p ∈ S := mem_closedSphericalCap
    by_cases hp : p ∈ S <;> simp [hiff, hp]
  exact heq ▸ measurable_const.indicator (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

private lemma integrable_uncurry_capIndProd (α : ℝ) (x y : sphere (0 : E) 1) :
    Integrable (Function.uncurry (capIndProd α x y))
      ((volume.restrict (uIoc (-1 : ℝ) 1)).prod (uniformSphereMeasure E)) := by
  have : IsFiniteMeasure (volume.restrict (uIoc (-1 : ℝ) 1)) := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; infer_instance
  refine Integrable.of_bound ((measurable_uncurry_capInd α x).mul
    (measurable_uncurry_capInd α y)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ ?_)
  change ‖capIndProd α x y p.1 p.2‖ ≤ 1
  dsimp [capIndProd]
  by_cases hx : x ∈ closedSphericalCap (p.2 : E) (α * p.1) <;>
    by_cases hy : y ∈ closedSphericalCap (p.2 : E) (α * p.1) <;> simp [hx, hy]

private lemma integrable_capIndProd_right (α : ℝ) (x y : sphere (0 : E) 1) (t : ℝ) :
    Integrable (capIndProd α x y t) (uniformSphereMeasure E) := by
  have hmeas : Measurable (capIndProd α x y t) :=
    ((measurable_uncurry_capInd α x).mul (measurable_uncurry_capInd α y)).comp
      (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp [capIndProd]
  by_cases hx : x ∈ closedSphericalCap (z : E) (α * t) <;>
    by_cases hy : y ∈ closedSphericalCap (z : E) (α * t) <;> simp [hx, hy]

private lemma intervalIntegrable_integral_capIndProd (α : ℝ) (x y : sphere (0 : E) 1) :
    IntervalIntegrable (fun t : ℝ ↦ ∫ z : sphere (0 : E) 1, capIndProd α x y t z
      ∂uniformSphereMeasure E) volume (-1) 1 :=
  intervalIntegrable_iff.mpr (integrable_uncurry_capIndProd α x y).integral_prod_left

variable (E) in
/-- The scale-parametrized **spherical cap-indicator kernel** on `sphere (0 : E) 1`, defined as
the correlation of closed spherical cap indicators integrated over centers `z ∈ sphere (0 : E) 1`
and scaled thresholds `α * t` for `t ∈ [-1, 1]`. -/
def sphericalCapIndicatorKernel (α : ℝ) (x y : sphere (0 : E) 1) : ℝ :=
  ∫ t in (-1 : ℝ)..1, ∫ z : sphere (0 : E) 1,
    (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) x *
      (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) y
    ∂uniformSphereMeasure E

variable (E) in
/-- Definitional unfolding of `Metric.sphericalCapIndicatorKernel`. -/
theorem sphericalCapIndicatorKernel_def (α : ℝ) (x y : sphere (0 : E) 1) :
    sphericalCapIndicatorKernel E α x y =
      ∫ t in (-1 : ℝ)..1, ∫ z : sphere (0 : E) 1,
        (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) x *
          (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) y
        ∂uniformSphereMeasure E := by rfl

/-- Symmetry of `Metric.sphericalCapIndicatorKernel`. -/
theorem sphericalCapIndicatorKernel_comm (α : ℝ) (x y : sphere (0 : E) 1) :
    sphericalCapIndicatorKernel E α x y = sphericalCapIndicatorKernel E α y x := by
  simp only [sphericalCapIndicatorKernel_def, mul_comm]

variable (E) in
/-- For every scale `α : ℝ`, `Metric.sphericalCapIndicatorKernel E α` is positive semidefinite. -/
theorem posSemidef_sphericalCapIndicatorKernel (α : ℝ) :
    Matrix.PosSemidef (sphericalCapIndicatorKernel E α) := by
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
    ⟨fun x y ↦ by simpa using sphericalCapIndicatorKernel_comm α x y, fun {ι} _ v c ↦ ?_⟩
  let μI := volume.restrict (Ioc (-1 : ℝ) 1)
  have hterm : ∀ i j : ι, c i * sphericalCapIndicatorKernel E α (v i) (v j) * c j =
      ∫ t, (∫ z : sphere (0 : E) 1,
        (c i * c j) * capIndProd α (v i) (v j) t z ∂uniformSphereMeasure E) ∂μI := fun i j ↦ by
    rw [sphericalCapIndicatorKernel_def, intervalIntegral.integral_of_le (by norm_num)]
    change c i * (∫ t, (∫ z : sphere (0 : E) 1,
        capIndProd α (v i) (v j) t z ∂uniformSphereMeasure E) ∂μI) * c j = _
    rw [show c i * (∫ t, (∫ z : sphere (0 : E) 1,
          capIndProd α (v i) (v j) t z ∂uniformSphereMeasure E) ∂μI) * c j =
        (c i * c j) * ∫ t, (∫ z : sphere (0 : E) 1,
          capIndProd α (v i) (v j) t z ∂uniformSphereMeasure E) ∂μI by ring,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
  simp_rw [star_trivial, hterm]
  have hint_in : ∀ (t : ℝ) (i j : ι), Integrable
      (fun z : sphere (0 : E) 1 ↦ (c i * c j) * capIndProd α (v i) (v j) t z)
      (uniformSphereMeasure E) :=
    fun t i j ↦ (integrable_capIndProd_right α (v i) (v j) t).const_mul _
  have hint_out : ∀ i j : ι, Integrable (fun t : ℝ ↦ ∫ z : sphere (0 : E) 1,
      (c i * c j) * capIndProd α (v i) (v j) t z ∂uniformSphereMeasure E) μI := fun i j ↦ by
    simp_rw [integral_const_mul]
    have hi := intervalIntegrable_iff.mp (intervalIntegrable_integral_capIndProd α (v i) (v j))
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hi
    exact hi.const_mul _
  have hsum1 : (∑ i : ι, ∑ j : ι, ∫ t, (∫ z : sphere (0 : E) 1,
        (c i * c j) * capIndProd α (v i) (v j) t z ∂uniformSphereMeasure E) ∂μI) =
      ∫ t, (∫ z : sphere (0 : E) 1,
        (∑ i : ι, c i * (closedSphericalCap (z : E) (α * t)).indicator
          (1 : sphere (0 : E) 1 → ℝ) (v i)) ^ 2 ∂uniformSphereMeasure E) ∂μI := by
    simp_rw [integral_fintype_sum_real fun j ↦ hint_out _ j]
    rw [integral_fintype_sum_real fun i ↦ integrable_finset_sum_real Finset.univ fun j _ ↦
      hint_out i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp_rw [integral_fintype_sum_real fun j ↦ hint_in t _ j]
    rw [integral_fintype_sum_real fun i ↦ integrable_finset_sum_real Finset.univ fun j _ ↦
      hint_in t i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [capIndProd, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum1]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- On the diagonal `x = y`, `Metric.sphericalCapIndicatorKernel E α x x = 1` for all `α : ℝ` when
`2 ≤ Module.finrank ℝ E`. -/
theorem sphericalCapIndicatorKernel_self (hd : 2 ≤ Module.finrank ℝ E) (α : ℝ)
    (x : sphere (0 : E) 1) : sphericalCapIndicatorKernel E α x x = 1 := by
  rw [sphericalCapIndicatorKernel_def]
  have hinner : ∀ t : ℝ, (∫ z : sphere (0 : E) 1,
      (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) x *
        (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) x
      ∂uniformSphereMeasure E) = sphericalCapMeasure (Module.finrank ℝ E - 1) (α * t) := fun t ↦ by
    have hpt : ∀ z : sphere (0 : E) 1,
        (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) x *
          (closedSphericalCap (z : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) x =
        (closedSphericalCap (x : E) (α * t)).indicator (1 : sphere (0 : E) 1 → ℝ) z := fun z ↦ by
      have hiff : x ∈ closedSphericalCap (z : E) (α * t) ↔
          z ∈ closedSphericalCap (x : E) (α * t) := by
        simp [mem_closedSphericalCap, real_inner_comm]
      by_cases hz : z ∈ closedSphericalCap (x : E) (α * t) <;> simp [hiff, hz]
    simp_rw [hpt]
    rw [integral_indicator_one (isClosed_closedSphericalCap (x : E) (α * t)).measurableSet,
      uniformSphereMeasure_real_closedSphericalCap hd x (α * t)]
  simp_rw [hinner]
  exact integral_sphericalCapMeasure_mul_Icc (by omega) α

/-- At `α = 0`, `Metric.sphericalCapIndicatorKernel` equals the normalized geodesic kernel
`1 - sphericalDist 1 x y / π`. -/
theorem sphericalCapIndicatorKernel_zero (hd : 2 ≤ Module.finrank ℝ E) (x y : sphere (0 : E) 1) :
    sphericalCapIndicatorKernel E 0 x y = 1 - sphericalDist 1 x y / Real.pi := by
  rw [sphericalCapIndicatorKernel_def]
  simp only [zero_mul, ← closedHemisphere_def, intervalIntegral.integral_const, smul_eq_mul]
  rw [show (1 : ℝ) - -1 = 2 by norm_num]
  exact integral_closedHemisphere_indicator_mul hd x y

/-- Continuity at `α = 0`: as `α → 0`, `Metric.sphericalCapIndicatorKernel E α x y` converges to
`1 - sphericalDist 1 x y / π`. -/
theorem tendsto_sphericalCapIndicatorKernel_nhds_zero (hd : 2 ≤ Module.finrank ℝ E)
    (x y : sphere (0 : E) 1) :
    Tendsto (fun α : ℝ ↦ sphericalCapIndicatorKernel E α x y) (𝓝 0)
      (𝓝 (1 - sphericalDist 1 x y / Real.pi)) := by
  rw [← sphericalCapIndicatorKernel_zero hd x y]
  let ν := (volume.restrict (Ioc (-1 : ℝ) 1)).prod (uniformSphereMeasure E)
  have : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) 1)) := inferInstance
  have hrewrite : ∀ α : ℝ, sphericalCapIndicatorKernel E α x y =
      ∫ p : ℝ × sphere (0 : E) 1, capIndProd α x y p.1 p.2 ∂ν := fun α ↦ by
    rw [sphericalCapIndicatorKernel_def, intervalIntegral.integral_of_le (by norm_num)]
    have hint : Integrable (Function.uncurry (capIndProd α x y)) ν := by
      simpa [ν, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using integrable_uncurry_capIndProd α x y
    exact (integral_prod (Function.uncurry (capIndProd α x y)) hint).symm
  simp_rw [hrewrite]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun α ↦
      ((measurable_uncurry_capInd α x).mul (measurable_uncurry_capInd α y)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun α ↦ Filter.Eventually.of_forall fun p ↦ ?_)
    (integrable_const 1) ?_
  · dsimp [capIndProd]
    by_cases hx : x ∈ closedSphericalCap (p.2 : E) (α * p.1) <;>
      by_cases hy : y ∈ closedSphericalCap (p.2 : E) (α * p.1) <;> simp [hx, hy]
  · have hnull_z : uniformSphereMeasure E
        ({z : sphere (0 : E) 1 | ⟪(x : E), (z : E)⟫ = 0} ∪
          {z : sphere (0 : E) 1 | ⟪(y : E), (z : E)⟫ = 0}) = 0 :=
      measure_union_null (uniformSphereMeasure_inner_eq_zero hd x 0)
        (uniformSphereMeasure_inner_eq_zero hd y 0)
    have hnull_prod : ν (univ ×ˢ ({z : sphere (0 : E) 1 | ⟪(x : E), (z : E)⟫ = 0} ∪
          {z : sphere (0 : E) 1 | ⟪(y : E), (z : E)⟫ = 0})) = 0 := by
      rw [Measure.prod_prod, hnull_z, mul_zero]
    refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hnull_prod)
    by_contra hp_mem
    simp only [mem_prod, mem_univ, true_and, mem_union, mem_ofPred_eq, not_or] at hp_mem
    have hlim_ind : ∀ w : sphere (0 : E) 1, ⟪(w : E), (p.2 : E)⟫ ≠ 0 →
        (fun α : ℝ ↦ (closedSphericalCap (p.2 : E) (α * p.1)).indicator
          (1 : sphere (0 : E) 1 → ℝ) w) =ᶠ[𝓝 0]
        fun _ ↦ (closedSphericalCap (p.2 : E) 0).indicator (1 : sphere (0 : E) 1 → ℝ) w := by
      intro w hw
      have hmul : Tendsto (fun α : ℝ ↦ α * p.1) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id.mul_const p.1 : Tendsto (fun α : ℝ ↦ α * p.1) (𝓝 0) (𝓝 (0 * p.1)))
      rcases lt_or_gt_of_ne hw with hneg | hpos
      · filter_upwards [hmul.eventually (eventually_gt_nhds hneg)] with α hα
        rw [indicator_of_notMem (by rw [mem_closedSphericalCap]; linarith),
          indicator_of_notMem (by rw [mem_closedSphericalCap]; linarith)]
      · filter_upwards [hmul.eventually (eventually_lt_nhds hpos)] with α hα
        rw [indicator_of_mem (mem_closedSphericalCap.mpr hα.le),
          indicator_of_mem (mem_closedSphericalCap.mpr hpos.le)]
    have hev : (fun α : ℝ ↦ capIndProd α x y p.1 p.2) =ᶠ[𝓝 0]
        fun _ ↦ capIndProd 0 x y p.1 p.2 := by
      filter_upwards [hlim_ind x hp_mem.1, hlim_ind y hp_mem.2] with α hxα hyα
      simp [capIndProd, hxα, hyα]
    exact hp (tendsto_const_nhds.congr' hev.symm)

/-- Right-hand limit at `α = 0⁺`: as `α → 0⁺`, `Metric.sphericalCapIndicatorKernel E α x y`
converges to `1 - sphericalDist 1 x y / π`. -/
theorem tendsto_sphericalCapIndicatorKernel_nhdsGT_zero (hd : 2 ≤ Module.finrank ℝ E)
    (x y : sphere (0 : E) 1) :
    Tendsto (fun α : ℝ ↦ sphericalCapIndicatorKernel E α x y) (𝓝[>] 0)
      (𝓝 (1 - sphericalDist 1 x y / Real.pi)) :=
  (tendsto_sphericalCapIndicatorKernel_nhds_zero hd x y).mono_left nhdsWithin_le_nhds

private lemma sphericalCapIndicatorKernel_eq_one_sub_integral_clampUnit [Nontrivial E] {α : ℝ}
    (hα : 0 < α) (x y : sphere (0 : E) 1) :
    sphericalCapIndicatorKernel E α x y =
      1 - (1 / 2 : ℝ) * ∫ z : sphere (0 : E) 1,
        |clampUnit (⟪(x : E), (z : E)⟫ / α) - clampUnit (⟪(y : E), (z : E)⟫ / α)|
        ∂uniformSphereMeasure E := by
  rw [sphericalCapIndicatorKernel_def]
  change (∫ t in (-1 : ℝ)..1, ∫ z : sphere (0 : E) 1, capIndProd α x y t z
      ∂uniformSphereMeasure E) = _
  rw [intervalIntegral_integral_swap (integrable_uncurry_capIndProd α x y)]
  have hinner : ∀ z : sphere (0 : E) 1,
      (∫ t in (-1 : ℝ)..1, capIndProd α x y t z) =
        (1 + ((1 / 2 : ℝ) * clampUnit (⟪(x : E), (z : E)⟫ / α) +
          (1 / 2 : ℝ) * clampUnit (⟪(y : E), (z : E)⟫ / α))) -
          (1 / 2 : ℝ) *
            |clampUnit (⟪(x : E), (z : E)⟫ / α) - clampUnit (⟪(y : E), (z : E)⟫ / α)| := fun z ↦ by
    let c : ℝ := min ⟪(x : E), (z : E)⟫ ⟪(y : E), (z : E)⟫ / α
    have hpt : ∀ t : ℝ, capIndProd α x y t z = (Iic c).indicator (1 : ℝ → ℝ) t := fun t ↦ by
      have hiff : α * t ≤ ⟪(x : E), (z : E)⟫ ∧ α * t ≤ ⟪(y : E), (z : E)⟫ ↔ t ≤ c := by
        rw [← le_min_iff, mul_comm α t, ← le_div_iff₀ hα]
      by_cases ht : t ≤ c
      · obtain ⟨hx, hy⟩ := hiff.mpr ht
        simp [capIndProd, mem_closedSphericalCap, hx, hy, ht]
      · rcases not_and_or.mp (mt hiff.mp ht) with hx | hy
        · rw [capIndProd, indicator_of_notMem (by rwa [mem_closedSphericalCap]), zero_mul,
            indicator_of_notMem (by rwa [mem_Iic])]
        · rw [capIndProd, indicator_of_notMem (f := (1 : sphere (0 : E) 1 → ℝ))
            (a := y) (by rwa [mem_closedSphericalCap]), mul_zero,
            indicator_of_notMem (by rwa [mem_Iic])]
    simp_rw [hpt]
    rw [intervalIntegral_indicator_Iic_one c,
      show c = min (⟪(x : E), (z : E)⟫ / α) (⟪(y : E), (z : E)⟫ / α) from
        (min_div_div_right hα.le _ _).symm, clampUnit_min]
    set a := clampUnit (⟪(x : E), (z : E)⟫ / α)
    set b := clampUnit (⟪(y : E), (z : E)⟫ / α)
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
  simp_rw [hinner]
  have hodd : ∀ w : sphere (0 : E) 1,
      (∫ z : sphere (0 : E) 1, clampUnit (⟪(w : E), (z : E)⟫ / α)
        ∂uniformSphereMeasure E) = 0 := fun w ↦ by
    let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun u hu ↦ by simpa using hu
    have hg : Measurable g := f.continuous.measurable.subtype_map _
    have hcont : Continuous (fun z : sphere (0 : E) 1 ↦ clampUnit (⟪(w : E), (z : E)⟫ / α)) :=
      continuous_clampUnit.comp (by fun_prop)
    have hmap :=
      integral_map (μ := uniformSphereMeasure E) hg.aemeasurable hcont.aestronglyMeasurable
    rw [f.map_uniformSphereMeasure] at hmap
    have hneg : ∀ z : sphere (0 : E) 1,
        clampUnit (⟪(w : E), ((g z : sphere (0 : E) 1) : E)⟫ / α) =
          -clampUnit (⟪(w : E), (z : E)⟫ / α) := fun z ↦ by
      have hgz : ((g z : sphere (0 : E) 1) : E) = -(z : E) := rfl
      rw [hgz, inner_neg_right, neg_div, clampUnit_neg]
    simp_rw [hneg] at hmap; rw [integral_neg] at hmap; linarith
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hc_x : Integrable (fun z : sphere (0 : E) 1 ↦
      (1 / 2 : ℝ) * clampUnit (⟪(x : E), (z : E)⟫ / α)) (uniformSphereMeasure E) :=
    (continuous_const.mul (continuous_clampUnit.comp (by fun_prop))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc_y : Integrable (fun z : sphere (0 : E) 1 ↦
      (1 / 2 : ℝ) * clampUnit (⟪(y : E), (z : E)⟫ / α)) (uniformSphereMeasure E) :=
    (continuous_const.mul (continuous_clampUnit.comp (by fun_prop))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc_xy : Integrable (fun z : sphere (0 : E) 1 ↦
      (1 / 2 : ℝ) * clampUnit (⟪(x : E), (z : E)⟫ / α) +
        (1 / 2 : ℝ) * clampUnit (⟪(y : E), (z : E)⟫ / α)) (uniformSphereMeasure E) := hc_x.add hc_y
  have hc_1xy : Integrable (fun z : sphere (0 : E) 1 ↦
      1 + ((1 / 2 : ℝ) * clampUnit (⟪(x : E), (z : E)⟫ / α) +
        (1 / 2 : ℝ) * clampUnit (⟪(y : E), (z : E)⟫ / α))) (uniformSphereMeasure E) :=
    (integrable_const 1).add hc_xy
  have hc_abs : Integrable (fun z : sphere (0 : E) 1 ↦
      (1 / 2 : ℝ) *
        |clampUnit (⟪(x : E), (z : E)⟫ / α) - clampUnit (⟪(y : E), (z : E)⟫ / α)|)
      (uniformSphereMeasure E) :=
    (continuous_const.mul (((continuous_clampUnit.comp (by fun_prop)).sub
      (continuous_clampUnit.comp (by fun_prop))).abs)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hc_1xy hc_abs, integral_add (integrable_const 1) hc_xy, integral_add hc_x hc_y,
    integral_const, probReal_univ, one_smul, integral_const_mul, hodd x, mul_zero,
    integral_const_mul, hodd y, mul_zero, integral_const_mul]
  ring

/-- **Stolarsky Cap-Indicator Representation (`α = 1`)**: when `2 ≤ Module.finrank ℝ E`,
`Metric.sphericalCapIndicatorKernel E 1 x y = 1 - stolarskyChordConst (Module.finrank ℝ E - 1) *
dist x y`. -/
theorem sphericalCapIndicatorKernel_one (hd : 2 ≤ Module.finrank ℝ E) (x y : sphere (0 : E) 1) :
    sphericalCapIndicatorKernel E 1 x y =
      1 - stolarskyChordConst (Module.finrank ℝ E - 1) * dist x y := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [sphericalCapIndicatorKernel_eq_one_sub_integral_clampUnit zero_lt_one x y]
  have hpt : ∀ z : sphere (0 : E) 1,
      |clampUnit (⟪(x : E), (z : E)⟫ / 1) - clampUnit (⟪(y : E), (z : E)⟫ / 1)| =
        |⟪(x : E) - (y : E), (z : E)⟫| := fun z ↦ by
    have hxz : ⟪(x : E), (z : E)⟫ ∈ Icc (-1 : ℝ) 1 := abs_le.mp
      (by simpa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere z] using
        abs_real_inner_le_norm (x : E) (z : E))
    have hyz : ⟪(y : E), (z : E)⟫ ∈ Icc (-1 : ℝ) 1 := abs_le.mp
      (by simpa [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere z] using
        abs_real_inner_le_norm (y : E) (z : E))
    rw [div_one, div_one, clampUnit_of_mem_Icc hxz, clampUnit_of_mem_Icc hyz, inner_sub_left]
  simp_rw [hpt]
  rw [integral_abs_inner_uniformSphereMeasure hd ((x : E) - (y : E)), Subtype.dist_eq,
    dist_eq_norm]; ring

/-- **Strict Chordal Lower Bound for Intermediate Cap Scales (`0 < α < 1`)**: when
`2 ≤ Module.finrank ℝ E`, `0 < α`, `α < 1`, and `x ≠ y`, the cap-indicator kernel strictly
dominates `1 - (stolarskyChordConst (Module.finrank ℝ E - 1) / α) * dist x y`. -/
theorem one_sub_div_mul_dist_lt_sphericalCapIndicatorKernel (hd : 2 ≤ Module.finrank ℝ E)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {x y : sphere (0 : E) 1} (hxy : x ≠ y) :
    1 - (stolarskyChordConst (Module.finrank ℝ E - 1) / α) * dist x y <
      sphericalCapIndicatorKernel E α x y := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  rw [sphericalCapIndicatorKernel_eq_one_sub_integral_clampUnit hα₀ x y]
  let f1 : sphere (0 : E) 1 → ℝ := fun z ↦
    |clampUnit (⟪(x : E), (z : E)⟫ / α) - clampUnit (⟪(y : E), (z : E)⟫ / α)|
  let f2 : sphere (0 : E) 1 → ℝ := fun z ↦ |⟪(x : E) - (y : E), (z : E)⟫| / α
  have hf1_cont : Continuous f1 :=
    ((continuous_clampUnit.comp (by fun_prop)).sub (continuous_clampUnit.comp (by fun_prop))).abs
  have hf2_cont : Continuous f2 := by dsimp [f2]; fun_prop
  have hf1_int : Integrable f1 (uniformSphereMeasure E) :=
    hf1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable f2 (uniformSphereMeasure E) :=
    hf2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_nonneg : 0 ≤ f2 - f1 := Pi.le_def.mpr fun z ↦ sub_nonneg.mpr <|
    (abs_clampUnit_sub_le _ _).trans_eq
      (by rw [← sub_div, ← inner_sub_left, abs_div, abs_of_pos hα₀])
  have hpos_x : 0 < (f2 - f1) x := by
    simp only [Pi.sub_apply, sub_pos, f1, f2]
    have hxx : ⟪(x : E), (x : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
    have hyx_lt : ⟪(y : E), (x : E)⟫ < 1 := by
      have hdist_pos : 0 < dist y x ^ 2 := sq_pos_of_pos (dist_pos.mpr hxy.symm)
      rw [dist_sq_unitSphere_eq y x] at hdist_pos; linarith
    have hu_gt : 1 < ⟪(x : E), (x : E)⟫ / α := by rwa [hxx, one_lt_div hα₀]
    have hvu_lt : ⟪(y : E), (x : E)⟫ / α < ⟪(x : E), (x : E)⟫ / α := by
      rw [hxx]; exact div_lt_div_of_pos_right hyx_lt hα₀
    exact (abs_clampUnit_sub_lt_of_one_lt hu_gt hvu_lt).trans_eq
      (by rw [← sub_div, ← inner_sub_left, abs_div, abs_of_pos hα₀])
  have hsupp_open : IsOpen (Function.support (f2 - f1)) := (hf2_cont.sub hf1_cont).isOpen_support
  have hx_supp : x ∈ (uniformSphereMeasure E).support := by
    rw [support_uniformSphereMeasure]; exact mem_univ x
  have hmeas_pos : 0 < uniformSphereMeasure E (Function.support (f2 - f1)) :=
    (Measure.mem_support_iff_forall x).mp hx_supp _
      (hsupp_open.mem_nhds (Function.mem_support.mpr hpos_x.ne'))
  have hint_pos : 0 < ∫ z : sphere (0 : E) 1, (f2 - f1) z ∂uniformSphereMeasure E :=
    (integral_pos_iff_support_of_nonneg hdiff_nonneg (hf2_int.sub hf1_int)).mpr hmeas_pos
  simp only [Pi.sub_apply] at hint_pos
  rw [integral_sub hf2_int hf1_int] at hint_pos
  have hf2_eval : (∫ z : sphere (0 : E) 1, f2 z ∂uniformSphereMeasure E) =
      2 * (stolarskyChordConst (Module.finrank ℝ E - 1) / α) * dist x y := by
    simp only [f2, div_eq_inv_mul]
    rw [integral_const_mul, integral_abs_inner_uniformSphereMeasure hd ((x : E) - (y : E)),
      Subtype.dist_eq, dist_eq_norm]; ring
  rw [hf2_eval] at hint_pos
  change 1 - (stolarskyChordConst (Module.finrank ℝ E - 1) / α) * dist x y <
    1 - (1 / 2 : ℝ) * ∫ z : sphere (0 : E) 1, f1 z ∂uniformSphereMeasure E
  linarith

end CapIndicatorKernel

section SphericalDistanceKernelDefs

variable {E : Type*} [NormedAddCommGroup E]

variable (E) in
/-- The affine **spherical distance kernel** `1 - c * dist x y` on `sphere (0 : E) 1`. -/
def sphericalDistanceKernel (c : ℝ) (x y : sphere (0 : E) 1) : ℝ := 1 - c * dist x y

variable (E) in
/-- Definitional unfolding of `Metric.sphericalDistanceKernel`. -/
theorem sphericalDistanceKernel_def (c : ℝ) (x y : sphere (0 : E) 1) :
    sphericalDistanceKernel E c x y = 1 - c * dist x y := by rfl

/-- Symmetry of `Metric.sphericalDistanceKernel`. -/
theorem sphericalDistanceKernel_comm (c : ℝ) (x y : sphere (0 : E) 1) :
    sphericalDistanceKernel E c x y = sphericalDistanceKernel E c y x := by
  rw [sphericalDistanceKernel_def, sphericalDistanceKernel_def, dist_comm]

@[simp, grind =]
theorem sphericalDistanceKernel_self (c : ℝ) (x : sphere (0 : E) 1) :
    sphericalDistanceKernel E c x x = 1 := by
  rw [sphericalDistanceKernel_def, dist_self, mul_zero, sub_zero]

@[simp, grind =]
theorem sphericalDistanceKernel_zero (x y : sphere (0 : E) 1) :
    sphericalDistanceKernel E 0 x y = 1 := by
  rw [sphericalDistanceKernel_def, zero_mul, sub_zero]

end SphericalDistanceKernelDefs

section CenteredChordKernelDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The zero-mean **centered chordal kernel** `C_d * (I_d - dist x y)` on `sphere (0 : E) 1`,
where `d = Module.finrank ℝ E - 1`. -/
def centeredChordKernel (x y : sphere (0 : E) 1) : ℝ :=
  stolarskyChordConst (Module.finrank ℝ E - 1) *
    (sphericalChordIntegral (Module.finrank ℝ E - 1) - dist x y)

variable (E) in
/-- Definitional unfolding of `Metric.centeredChordKernel`. -/
theorem centeredChordKernel_def (x y : sphere (0 : E) 1) :
    centeredChordKernel E x y =
      stolarskyChordConst (Module.finrank ℝ E - 1) *
        (sphericalChordIntegral (Module.finrank ℝ E - 1) - dist x y) := by rfl

/-- Symmetry of `Metric.centeredChordKernel`. -/
theorem centeredChordKernel_comm (x y : sphere (0 : E) 1) :
    centeredChordKernel E x y = centeredChordKernel E y x := by
  rw [centeredChordKernel_def, centeredChordKernel_def, dist_comm]

@[simp, grind =]
theorem centeredChordKernel_self (x : sphere (0 : E) 1) :
    centeredChordKernel E x x =
      stolarskyChordConst (Module.finrank ℝ E - 1) *
        sphericalChordIntegral (Module.finrank ℝ E - 1) := by
  rw [centeredChordKernel_def, dist_self, sub_zero]

end CenteredChordKernelDefs

section DistanceKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive semidefiniteness of the normalized geodesic kernel `1 - sphericalDist 1 x y / π`
when `2 ≤ Module.finrank ℝ E`. -/
theorem posSemidef_one_sub_sphericalDist_div_pi [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) :
    Matrix.PosSemidef (fun x y : sphere (0 : E) 1 ↦ 1 - sphericalDist 1 x y / Real.pi) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have heq : (fun x y : sphere (0 : E) 1 ↦ 1 - sphericalDist 1 x y / Real.pi) =
      sphericalCapIndicatorKernel E 0 :=
    funext₂ fun x y ↦ (sphericalCapIndicatorKernel_zero hd x y).symm
  exact heq ▸ posSemidef_sphericalCapIndicatorKernel E 0

/-- Identification of `Metric.sphericalCapIndicatorKernel E 1` with
`Metric.sphericalDistanceKernel E (stolarskyChordConst (Module.finrank ℝ E - 1))`. -/
theorem sphericalCapIndicatorKernel_one_eq_sphericalDistanceKernel [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E) :
    sphericalCapIndicatorKernel E 1 =
      sphericalDistanceKernel E (stolarskyChordConst (Module.finrank ℝ E - 1)) :=
  funext₂ fun x y ↦ (sphericalCapIndicatorKernel_one hd x y).trans
    (sphericalDistanceKernel_def E _ x y).symm

private lemma integral_sphericalDistanceKernel_right [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E) (c : ℝ) (x : sphere (0 : E) 1) :
    (∫ u : sphere (0 : E) 1, sphericalDistanceKernel E c x u ∂uniformSphereMeasure E) =
      1 - c * sphericalChordIntegral (Module.finrank ℝ E - 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hcdist : Integrable (fun u : sphere (0 : E) 1 ↦ c * dist x u) (uniformSphereMeasure E) :=
    (continuous_const.mul (continuous_const.dist continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [sphericalDistanceKernel_def]
  rw [integral_sub (integrable_const 1) hcdist, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_dist_uniformSphereMeasure hd x]

variable (E) in
/-- **Positive Semidefiniteness of the Centered Chordal Kernel**: when `2 ≤ Module.finrank ℝ E`,
`Metric.centeredChordKernel E` is positive semidefinite. -/
theorem posSemidef_centeredChordKernel [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) :
    Matrix.PosSemidef (centeredChordKernel E) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  set d := Module.finrank ℝ E - 1 with hd_def
  let K₁ := sphericalDistanceKernel E (stolarskyChordConst d)
  have hk₁ : Matrix.PosSemidef K₁ := by
    rw [show K₁ = sphericalCapIndicatorKernel E 1 from
      (sphericalCapIndicatorKernel_one_eq_sphericalDistanceKernel hd).symm]
    exact posSemidef_sphericalCapIndicatorKernel E 1
  have hcont : Continuous (Function.uncurry K₁) := by
    change Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ K₁ p.1 p.2)
    simp only [K₁, sphericalDistanceKernel_def]; fun_prop
  let μ := uniformSphereMeasure E
  have hInt : Integrable hk₁.kolmogorovFeature μ := hk₁.integrable_kolmogorovFeature hcont μ
  have hsingle : ∀ x : sphere (0 : E) 1,
      (∫ u : sphere (0 : E) 1, K₁ x u ∂μ) =
        1 - stolarskyChordConst d * sphericalChordIntegral d :=
    fun x ↦ integral_sphericalDistanceKernel_right hd (stolarskyChordConst d) x
  have hdouble : (∫ v : sphere (0 : E) 1, ∫ u : sphere (0 : E) 1, K₁ u v ∂μ ∂μ) =
      1 - stolarskyChordConst d * sphericalChordIntegral d := by
    have hsymm : ∀ v u : sphere (0 : E) 1, K₁ u v = K₁ v u :=
      fun v u ↦ sphericalDistanceKernel_comm _ u v
    simp_rw [hsymm, hsingle]; rw [integral_const, probReal_univ, one_smul]
  refine TauCeti.posSemidef_of_inner_eq
    (Φ₀ := fun x : sphere (0 : E) 1 ↦ hk₁.kolmogorovFeature x - hk₁.kernelMeanEmbedding μ)
    fun x y ↦ ?_
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hk₁.inner_kolmogorovFeature,
    real_inner_comm (hk₁.kolmogorovFeature y) (hk₁.kernelMeanEmbedding μ),
    hk₁.inner_kolmogorovFeature_kernelMeanEmbedding hInt,
    hk₁.inner_kolmogorovFeature_kernelMeanEmbedding hInt,
    hk₁.inner_kernelMeanEmbedding hInt hInt, hsingle x, hsingle y, hdouble]
  simp only [K₁, sphericalDistanceKernel_def, centeredChordKernel_def, ← hd_def]; ring

/-- **Sharp Positive-Semidefiniteness Threshold for Spherical Distance Kernels (`0 ≤ c`)**:
when `2 ≤ Module.finrank ℝ E` and `0 ≤ c`, `Metric.sphericalDistanceKernel E c` is positive
semidefinite if and only if `c * sphericalChordIntegral (Module.finrank ℝ E - 1) ≤ 1`. -/
theorem posSemidef_sphericalDistanceKernel_iff [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 ≤ c) :
    Matrix.PosSemidef (sphericalDistanceKernel E c) ↔
      c * sphericalChordIntegral (Module.finrank ℝ E - 1) ≤ 1 := by
  set d := Module.finrank ℝ E - 1 with hd_def
  constructor
  · intro hk
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
    have : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    have hcont : Continuous (Function.uncurry (sphericalDistanceKernel E c)) := by
      change Continuous (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦
        sphericalDistanceKernel E c p.1 p.2)
      simp only [sphericalDistanceKernel_def]; fun_prop
    let μ := uniformSphereMeasure E
    have hInt : Integrable hk.kolmogorovFeature μ := hk.integrable_kolmogorovFeature hcont μ
    have hnonneg : 0 ≤ ⟪hk.kernelMeanEmbedding μ, hk.kernelMeanEmbedding μ⟫_ℝ :=
      real_inner_self_nonneg
    rw [hk.inner_kernelMeanEmbedding hInt hInt] at hnonneg
    have hsingle : ∀ y : sphere (0 : E) 1,
        (∫ x : sphere (0 : E) 1, sphericalDistanceKernel E c x y ∂μ) =
          1 - c * sphericalChordIntegral d := fun y ↦ by
      simp_rw [sphericalDistanceKernel_comm c _ y]
      exact integral_sphericalDistanceKernel_right hd c y
    simp_rw [hsingle] at hnonneg
    rw [integral_const, probReal_univ, one_smul] at hnonneg; linarith
  · intro hle
    have hC_pos : 0 < stolarskyChordConst d := stolarskyChordConst_pos (by omega)
    have hdecomp : sphericalDistanceKernel E c =
        (fun _ _ : sphere (0 : E) 1 ↦ 1 - c * sphericalChordIntegral d) +
          (c / stolarskyChordConst d) • centeredChordKernel E := by
      ext x y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sphericalDistanceKernel_def,
        centeredChordKernel_def, ← hd_def]
      have hC_ne : stolarskyChordConst d ≠ 0 := hC_pos.ne'
      field_simp [hC_ne]; ring
    rw [hdecomp]
    exact (TauCeti.posSemidef_const_of_nonneg (by linarith)).add
      ((posSemidef_centeredChordKernel E hd).smul (div_nonneg hc hC_pos.le))

/-- **Unrestricted Positive-Semidefiniteness Characterization for Spherical Distance Kernels**:
for all `c : ℝ` and `2 ≤ Module.finrank ℝ E`, `Metric.sphericalDistanceKernel E c` is positive
semidefinite if and only if `0 ≤ c` and `c * sphericalChordIntegral (Module.finrank ℝ E - 1) ≤ 1`.
-/
theorem posSemidef_sphericalDistanceKernel_iff_mem_Icc [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) (c : ℝ) :
    Matrix.PosSemidef (sphericalDistanceKernel E c) ↔
      0 ≤ c ∧ c * sphericalChordIntegral (Module.finrank ℝ E - 1) ≤ 1 := by
  refine ⟨fun hk ↦ ?_, fun ⟨hc, hle⟩ ↦ (posSemidef_sphericalDistanceKernel_iff hd hc).mpr hle⟩
  have hc : 0 ≤ c := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
    obtain ⟨v, hv0⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hnorm1 : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    let x : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr hnorm1⟩
    let x_neg : sphere (0 : E) 1 := ⟨-(x : E), by rw [mem_sphere_zero_iff_norm, norm_neg, hnorm1]⟩
    have hquad := (TauCeti.posSemidef_iff_finite_sum.mp hk).2 (![x, x_neg]) (![1, -1])
    have hdist_anti : dist x x_neg = 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(x : E) - -(x : E)‖ = 2
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_of_nonneg two_pos.le, hnorm1, mul_one]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
      sphericalDistanceKernel_def, dist_self, dist_comm x_neg x, hdist_anti] at hquad
    linarith
  exact ⟨hc, (posSemidef_sphericalDistanceKernel_iff hd hc).mp hk⟩

/-- For every `d ≥ 1`, `stolarskyChordConst d * sphericalChordIntegral d < 1`. -/
theorem stolarskyChordConst_mul_sphericalChordIntegral_lt_one {d : ℕ} (hd : 1 ≤ d) :
    stolarskyChordConst d * sphericalChordIntegral d < 1 := by
  have h := Real.halfShiftBetaConst_mul_product_lt_one (Nat.one_le_cast.mpr hd)
  have hC : stolarskyChordConst d = Real.halfShiftGammaRatio ((d : ℝ) / 2) / ((d : ℝ) * √π) := by
    rw [stolarskyChordConst_eq, Real.halfShiftGammaRatio_def,
      show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring]; ring
  have hI : sphericalChordIntegral d = Real.halfShiftRatioProduct d := by
    rw [sphericalChordIntegral_def, Real.halfShiftRatioProduct_def, Real.rpow_natCast]; ring
  rwa [hC, hI]

/-- **Loewner Dominance Between Spherical Distance Kernels**: when `2 ≤ Module.finrank ℝ E`,
`0 < c₁`, and `c₁ * I_d < 1`, for every scalar `M` satisfying
`(1 - c₂ * I_d) / (1 - c₁ * I_d) ≤ M` and `c₂ / c₁ ≤ M`, the kernel difference
`M • sphericalDistanceKernel E c₁ - sphericalDistanceKernel E c₂` is positive semidefinite. -/
theorem posSemidef_smul_sphericalDistanceKernel_sub [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) {c₁ c₂ M : ℝ} (hc₁ : 0 < c₁)
    (h₁ : c₁ * sphericalChordIntegral (Module.finrank ℝ E - 1) < 1)
    (hM_mean : (1 - c₂ * sphericalChordIntegral (Module.finrank ℝ E - 1)) /
        (1 - c₁ * sphericalChordIntegral (Module.finrank ℝ E - 1)) ≤ M)
    (hM_slope : c₂ / c₁ ≤ M) :
    Matrix.PosSemidef (M • sphericalDistanceKernel E c₁ - sphericalDistanceKernel E c₂) := by
  set d := Module.finrank ℝ E - 1 with hd_def
  have hC_pos : 0 < stolarskyChordConst d := stolarskyChordConst_pos (by omega)
  have hcoef_const : 0 ≤ M * (1 - c₁ * sphericalChordIntegral d) -
      (1 - c₂ * sphericalChordIntegral d) := by
    have := (div_le_iff₀ (sub_pos.mpr h₁)).mp hM_mean; linarith
  have hcoef_chord : 0 ≤ (M * c₁ - c₂) / stolarskyChordConst d := by
    have := (div_le_iff₀ hc₁).mp hM_slope; exact div_nonneg (by linarith) hC_pos.le
  have hdecomp : M • sphericalDistanceKernel E c₁ - sphericalDistanceKernel E c₂ =
      (fun _ _ : sphere (0 : E) 1 ↦
        M * (1 - c₁ * sphericalChordIntegral d) - (1 - c₂ * sphericalChordIntegral d)) +
        ((M * c₁ - c₂) / stolarskyChordConst d) • centeredChordKernel E := by
    ext x y
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sphericalDistanceKernel_def,
      centeredChordKernel_def, ← hd_def]
    have hC_ne : stolarskyChordConst d ≠ 0 := hC_pos.ne'
    field_simp [hC_ne]; ring
  rw [hdecomp]
  exact (TauCeti.posSemidef_const_of_nonneg hcoef_const).add
    ((posSemidef_centeredChordKernel E hd).smul hcoef_chord)

private lemma rkhs_kernel_eq_positiveDefiniteKernelOperator {Ω : Type*} {K : Ω → Ω → ℝ}
    (hk : Matrix.PosSemidef K) :
    let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
    RKHS.kernel hk.KolmogorovSpace = TauCeti.positiveDefiniteKernelOperator K := by
  intro
  refine Matrix.ext fun x y ↦ ContinuousLinearMap.ext_ring ?_
  rw [hk.rkhs_kernel_one, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- **Aronszajn RKHS Equivalence of Spherical Distance Kernels**: for `2 ≤ Module.finrank ℝ E`
and any two parameters `c₁, c₂` satisfying `0 < c₁`, `0 < c₂`, `c₁ * I_d < 1`, and `c₂ * I_d < 1`
(where `I_d = sphericalChordIntegral (Module.finrank ℝ E - 1)`), the Kolmogorov reproducing kernel
Hilbert spaces of `sphericalDistanceKernel E c₁` and `sphericalDistanceKernel E c₂` consist of the
exact same functions `sphere (0 : E) 1 → ℝ` and are canonically isomorphic via a continuous linear
equivalence preserving point evaluations with explicit operator-norm bounds. -/
theorem sphericalDistanceKernel_rkhs_same_space [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : c₁ * sphericalChordIntegral (Module.finrank ℝ E - 1) < 1)
    (h₂ : c₂ * sphericalChordIntegral (Module.finrank ℝ E - 1) < 1) :
    let hk₁ : Matrix.PosSemidef (sphericalDistanceKernel E c₁) :=
      (posSemidef_sphericalDistanceKernel_iff hd hc₁.le).mpr h₁.le
    let hk₂ : Matrix.PosSemidef (sphericalDistanceKernel E c₂) :=
      (posSemidef_sphericalDistanceKernel_iff hd hc₂.le).mpr h₂.le
    let : RKHS ℝ hk₁.KolmogorovSpace (sphere (0 : E) 1) ℝ := hk₁.rkhs
    let : RKHS ℝ hk₂.KolmogorovSpace (sphere (0 : E) 1) ℝ := hk₂.rkhs
    let Id := sphericalChordIntegral (Module.finrank ℝ E - 1)
    (∀ f : sphere (0 : E) 1 → ℝ,
      (∃ g₁ : hk₁.KolmogorovSpace, ⇑g₁ = f) ↔ (∃ g₂ : hk₂.KolmogorovSpace, ⇑g₂ = f)) ∧
    ∃ e : hk₁.KolmogorovSpace ≃L[ℝ] hk₂.KolmogorovSpace,
      (∀ g₁ x, e g₁ x = g₁ x) ∧
      ‖(e : hk₁.KolmogorovSpace →L[ℝ] hk₂.KolmogorovSpace)‖ ≤
        √(max ((1 - c₁ * Id) / (1 - c₂ * Id)) (c₁ / c₂)) ∧
      ‖(e.symm : hk₂.KolmogorovSpace →L[ℝ] hk₁.KolmogorovSpace)‖ ≤
        √(max ((1 - c₂ * Id) / (1 - c₁ * Id)) (c₂ / c₁)) := by
  intro hk₁ hk₂ _ _ Id
  let M₂₁ : ℝ := max ((1 - c₁ * Id) / (1 - c₂ * Id)) (c₁ / c₂)
  let M₁₂ : ℝ := max ((1 - c₂ * Id) / (1 - c₁ * Id)) (c₂ / c₁)
  have hM₂₁_pos : 0 < M₂₁ := lt_of_lt_of_le (div_pos hc₁ hc₂) (le_max_right _ _)
  have hM₁₂_pos : 0 < M₁₂ := lt_of_lt_of_le (div_pos hc₂ hc₁) (le_max_right _ _)
  have hpsd₂₁_op : ((√M₂₁) ^ 2 • RKHS.kernel hk₂.KolmogorovSpace -
      RKHS.kernel hk₁.KolmogorovSpace).PosSemidef := by
    rw [Real.sq_sqrt hM₂₁_pos.le, rkhs_kernel_eq_positiveDefiniteKernelOperator hk₂,
      rkhs_kernel_eq_positiveDefiniteKernelOperator hk₁,
      show M₂₁ • TauCeti.positiveDefiniteKernelOperator (sphericalDistanceKernel E c₂) -
          TauCeti.positiveDefiniteKernelOperator (sphericalDistanceKernel E c₁) =
        TauCeti.positiveDefiniteKernelOperator
          (M₂₁ • sphericalDistanceKernel E c₂ - sphericalDistanceKernel E c₁) from
        Matrix.ext fun x y ↦ ContinuousLinearMap.ext_ring (by simp)]
    exact TauCeti.posSemidef_positiveDefiniteKernelOperator
      (posSemidef_smul_sphericalDistanceKernel_sub hd hc₂ h₂ (le_max_left _ _) (le_max_right _ _))
  have hpsd₁₂_op : ((√M₁₂) ^ 2 • RKHS.kernel hk₁.KolmogorovSpace -
      RKHS.kernel hk₂.KolmogorovSpace).PosSemidef := by
    rw [Real.sq_sqrt hM₁₂_pos.le, rkhs_kernel_eq_positiveDefiniteKernelOperator hk₁,
      rkhs_kernel_eq_positiveDefiniteKernelOperator hk₂,
      show M₁₂ • TauCeti.positiveDefiniteKernelOperator (sphericalDistanceKernel E c₁) -
          TauCeti.positiveDefiniteKernelOperator (sphericalDistanceKernel E c₂) =
        TauCeti.positiveDefiniteKernelOperator
          (M₁₂ • sphericalDistanceKernel E c₁ - sphericalDistanceKernel E c₂) from
        Matrix.ext fun x y ↦ ContinuousLinearMap.ext_ring (by simp)]
    exact TauCeti.posSemidef_positiveDefiniteKernelOperator
      (posSemidef_smul_sphericalDistanceKernel_sub hd hc₁ h₁ (le_max_left _ _) (le_max_right _ _))
  obtain ⟨T₁₂, ⟨hT₁₂_coe, hT₁₂_norm⟩, _⟩ :=
    RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef (Real.sqrt_nonneg M₂₁) hpsd₂₁_op
  obtain ⟨T₂₁, ⟨hT₂₁_coe, hT₂₁_norm⟩, _⟩ :=
    RKHS.existsUnique_clm_coe_eq_and_norm_le_of_posSemidef (Real.sqrt_nonneg M₁₂) hpsd₁₂_op
  have hcomp₁ : T₂₁.comp T₁₂ = ContinuousLinearMap.id ℝ hk₁.KolmogorovSpace :=
    RKHS.clm_coe_eq_unique (fun g x ↦ by simp [hT₂₁_coe, hT₁₂_coe]) (fun _ _ ↦ rfl)
  have hcomp₂ : T₁₂.comp T₂₁ = ContinuousLinearMap.id ℝ hk₂.KolmogorovSpace :=
    RKHS.clm_coe_eq_unique (fun g x ↦ by simp [hT₁₂_coe, hT₂₁_coe]) (fun _ _ ↦ rfl)
  let e : hk₁.KolmogorovSpace ≃L[ℝ] hk₂.KolmogorovSpace :=
    ContinuousLinearEquiv.equivOfInverse T₁₂ T₂₁
      (fun g ↦ congrArg (fun L ↦ L g) hcomp₁) (fun g ↦ congrArg (fun L ↦ L g) hcomp₂)
  exact ⟨fun f ↦ ⟨fun ⟨g₁, hg₁⟩ ↦ ⟨T₁₂ g₁, hg₁ ▸ funext (hT₁₂_coe g₁)⟩,
    fun ⟨g₂, hg₂⟩ ↦ ⟨T₂₁ g₂, hg₂ ▸ funext (hT₂₁_coe g₂)⟩⟩,
    e, hT₁₂_coe, hT₁₂_norm, hT₂₁_norm⟩

/-- Concrete non-vacuity witness on `S² ⊆ EuclideanSpace ℝ (Fin 3)` (`d = 2`, `C₂ = 1 / 4`,
`I₂ = 4 / 3`): orthogonal lune measure `1 / 4`, Stolarsky cap-indicator identity at `α = 1`,
strict intermediate-scale inequality at `α = 1 / 2`, positive semidefiniteness up to the critical
threshold `c = 3 / 4`, and failure of positive semidefiniteness at `c = 1`. -/
theorem sphericalDistanceKernel_finThree_witness :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (InnerProductGeometry.sphericalLune (e₀ : EuclideanSpace ℝ (Fin 3))
          (e₁ : EuclideanSpace ℝ (Fin 3))) = 1 / 4 ∧
      sphericalCapIndicatorKernel (EuclideanSpace ℝ (Fin 3)) 1 e₀ e₁ = 1 - √2 / 4 ∧
      1 - ((1 / 4 : ℝ) / (1 / 2 : ℝ)) * dist e₀ e₁ <
        sphericalCapIndicatorKernel (EuclideanSpace ℝ (Fin 3)) (1 / 2) e₀ e₁ ∧
      Matrix.PosSemidef (sphericalDistanceKernel (EuclideanSpace ℝ (Fin 3)) (3 / 4)) ∧
      ¬ Matrix.PosSemidef (sphericalDistanceKernel (EuclideanSpace ℝ (Fin 3)) 1) := by
  intro e₀ e₁
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hd_sub : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  have he01 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hsdist : sphericalDist 1 e₀ e₁ = Real.pi / 2 := by
    rw [sphericalDist_one, InnerProductGeometry.angle, he01, zero_div, Real.arccos_zero]
  have hdist : dist e₀ e₁ = √2 := (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp <| by
    rw [dist_sq_unitSphere_eq e₀ e₁, he01, Real.sq_sqrt two_pos.le]; ring
  have hneq : e₀ ≠ e₁ := fun h ↦ by
    have : dist e₀ e₁ = 0 := by rw [h, dist_self]
    linarith [hdist, Real.sqrt_pos.mpr two_pos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [uniformSphereMeasure_real_sphericalLune hd e₀ e₁, hsdist]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  · rw [sphericalCapIndicatorKernel_one hd e₀ e₁, hd_sub, stolarskyChordConst_two, hdist]; ring
  · have h := one_sub_div_mul_dist_lt_sphericalCapIndicatorKernel hd
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hneq
    rwa [hd_sub, stolarskyChordConst_two] at h
  · rw [posSemidef_sphericalDistanceKernel_iff hd (by norm_num : (0 : ℝ) ≤ 3 / 4), hd_sub,
      sphericalChordIntegral_two]; norm_num
  · rw [posSemidef_sphericalDistanceKernel_iff hd zero_le_one, hd_sub, sphericalChordIntegral_two]
    norm_num

end DistanceKernel

end Metric
