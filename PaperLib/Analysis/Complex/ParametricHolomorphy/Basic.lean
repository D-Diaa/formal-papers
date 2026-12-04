module

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumericalAnalysis.Approximation.VectorBernsteinEllipse
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Infinite-Dimensional Parametric Holomorphy and Banach Closure Calculus

This module develops the domain geometry and Banach-space closure calculus for infinite-dimensional
parametric holomorphy on the countable parameter cube `Analysis.paramCube` ($[-1, 1]^{\mathbb{N}}$).
Following Chkifa, Cohen, and Schwab (2015), we define closed Bernstein ellipses, open Euclidean
tube neighborhoods of $[-1, 1]$, infinite poly-ellipse and poly-tube domains in
$\mathbb{C}^{\mathbb{N}}$, $(b, \varepsilon)$-admissible poly-radii, and
$(b, p, \varepsilon)$-holomorphy with tube-modulus holomorphic extensions, and prove stability under
linear and bilinear maps, affine-parametric Banach series, holomorphic principal square roots on the
right half-plane, dimension-independent Neumann-series operator inversion, and real-imaginary
Euclidean splitting.

## Main declarations

* **Parameter cubes and product probability measures**: `Analysis.paramCube`,
  `Analysis.isCompact_paramCube`, `Analysis.convex_paramCube`, `Analysis.zero_mem_paramCube`,
  `Analysis.truncParamCube`, `Analysis.paramZeroPad`, `Analysis.continuous_paramZeroPad`,
  `Analysis.paramZeroPad_mem_paramCube`, `Analysis.tendsto_paramZeroPad_self`,
  `Analysis.unitIntervalProbMeasure`, `Analysis.truncParamMeasure`.
* **Closed Bernstein ellipses, tube neighborhoods, and poly-domains**:
  `Complex.closedBernsteinEllipse`, `Complex.isCompact_closedBernsteinEllipse`,
  `Complex.mem_closedBernsteinEllipse_iff`, `Complex.star_mem_closedBernsteinEllipse_iff`,
  `Complex.ofReal_mem_closedBernsteinEllipse`,
  `Complex.closedBernsteinEllipse_subset_bernsteinEllipse`, `Complex.tubeNhd`,
  `Complex.isOpen_tubeNhd`, `Complex.star_mem_tubeNhd_iff`,
  `Complex.closedBernsteinEllipse_subset_tubeNhd`, `Complex.exists_bernsteinEllipse_between`,
  `Complex.polyBernsteinEllipse`, `Complex.isCompact_polyBernsteinEllipse`, `Complex.polyTubeNhd`.
* **Clamping and $(b, p, \varepsilon)$-holomorphy**: `Analysis.paramClampRe`,
  `Analysis.norm_sub_clamp_le`, `Analysis.IsBpeAdmissible`, `Analysis.IsBpeHolomorphic`,
  `Analysis.HasTubeModulusHolomorphicWith`, `Analysis.HasTubeModulusHolomorphic`.
* **Closure theorems**: `Analysis.isBpeHolomorphic_const`, `Analysis.IsBpeHolomorphic.add`,
  `Analysis.IsBpeHolomorphic.sub`, `Analysis.IsBpeHolomorphic.const_smul`,
  `Analysis.IsBpeHolomorphic.smul_const`, `Analysis.IsBpeHolomorphic.comp_continuousLinearMap`,
  `Analysis.IsBpeHolomorphic.bilin`, `Analysis.IsBpeHolomorphic.mono_eps`,
  `Analysis.hasTubeModulusHolomorphicWith_affine_tsum`, `Analysis.isBpeHolomorphic_affine_tsum`,
  `Analysis.HasTubeModulusHolomorphicWith.sqrt_re`, `Analysis.neumannRadius`,
  `Analysis.HasTubeModulusHolomorphicWith.ringInverse`,
  `Analysis.HasTubeModulusHolomorphicWith.isBpeHolomorphic_clm_solve`,
  `Analysis.euclideanReImSplit`, `Analysis.isBpeHolomorphic_re_im`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### Parameter cubes, zero-padding, and uniform product probability measures -/

namespace Analysis

/-- The countable parameter cube $[-1, 1]^{\mathbb{N}} \subseteq \mathbb{R}^{\mathbb{N}}$. -/
@[expose] def paramCube : Set (ℕ → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

theorem paramCube_def : paramCube = Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_paramCube {y : ℕ → ℝ} :
    y ∈ paramCube ↔ ∀ j : ℕ, y j ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [paramCube, Set.mem_pi, Set.mem_univ, true_implies]

theorem abs_le_one_of_mem_paramCube {y : ℕ → ℝ} (hy : y ∈ paramCube) (j : ℕ) : |y j| ≤ 1 :=
  abs_le.mpr (mem_paramCube.mp hy j)

theorem zero_mem_paramCube : (0 : ℕ → ℝ) ∈ paramCube :=
  mem_paramCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩

theorem isCompact_paramCube : IsCompact paramCube := isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem convex_paramCube : Convex ℝ paramCube := convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1

/-- The $J$-dimensional truncated parameter cube $[-1, 1]^J$. -/
@[expose] def truncParamCube (J : ℕ) : Set (Fin J → ℝ) :=
  Set.pi Set.univ fun _ : Fin J ↦ Set.Icc (-1 : ℝ) 1

theorem truncParamCube_def (J : ℕ) :
    truncParamCube J = Set.pi Set.univ fun _ : Fin J ↦ Set.Icc (-1 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_truncParamCube {J : ℕ} {y : Fin J → ℝ} :
    y ∈ truncParamCube J ↔ ∀ j : Fin J, y j ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [truncParamCube, Set.mem_pi, Set.mem_univ, true_implies]

theorem abs_le_one_of_mem_truncParamCube {J : ℕ} {y : Fin J → ℝ} (hy : y ∈ truncParamCube J)
    (j : Fin J) : |y j| ≤ 1 :=
  abs_le.mpr (mem_truncParamCube.mp hy j)

theorem zero_mem_truncParamCube (J : ℕ) : (0 : Fin J → ℝ) ∈ truncParamCube J :=
  mem_truncParamCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩

theorem isCompact_truncParamCube (J : ℕ) : IsCompact (truncParamCube J) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem convex_truncParamCube (J : ℕ) : Convex ℝ (truncParamCube J) :=
  convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1

theorem measurableSet_truncParamCube (J : ℕ) : MeasurableSet (truncParamCube J) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Zero-padding embedding $\mathbb{R}^J \to \mathbb{R}^{\mathbb{N}}$ placing `y` in the first `J`
coordinates and `0` in coordinates `j ≥ J`. -/
@[expose] def paramZeroPad (J : ℕ) (y : Fin J → ℝ) : ℕ → ℝ :=
  fun j ↦ if h : j < J then y ⟨j, h⟩ else 0

theorem paramZeroPad_def (J : ℕ) (y : Fin J → ℝ) :
    paramZeroPad J y = fun j ↦ if h : j < J then y ⟨j, h⟩ else 0 := rfl

@[simp, grind =]
theorem paramZeroPad_apply_of_lt {J : ℕ} (y : Fin J → ℝ) {j : ℕ} (hj : j < J) :
    paramZeroPad J y j = y ⟨j, hj⟩ := by simp [paramZeroPad, hj]

@[simp, grind =]
theorem paramZeroPad_apply_of_ge {J : ℕ} (y : Fin J → ℝ) {j : ℕ} (hj : J ≤ j) :
    paramZeroPad J y j = 0 := by simp [paramZeroPad, Nat.not_lt.mpr hj]

theorem continuous_paramZeroPad (J : ℕ) : Continuous (paramZeroPad J) :=
  continuous_pi fun j ↦ by
    by_cases hj : j < J
    · simpa [paramZeroPad, hj] using continuous_apply (⟨j, hj⟩ : Fin J)
    · simpa [paramZeroPad, hj] using continuous_const

theorem paramZeroPad_mem_paramCube {J : ℕ} {y : Fin J → ℝ} (hy : y ∈ truncParamCube J) :
    paramZeroPad J y ∈ paramCube :=
  mem_paramCube.mpr fun j ↦ by
    by_cases hj : j < J
    · rw [paramZeroPad_apply_of_lt y hj]; exact mem_truncParamCube.mp hy ⟨j, hj⟩
    · rw [paramZeroPad_apply_of_ge y (Nat.not_lt.mp hj)]; exact ⟨by norm_num, by norm_num⟩

theorem tendsto_paramZeroPad_self (y : ℕ → ℝ) :
    Tendsto (fun J : ℕ ↦ paramZeroPad J (fun j : Fin J ↦ y j.1)) atTop (𝓝 y) :=
  tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop j] with J hJ
    exact (paramZeroPad_apply_of_lt (fun i : Fin J ↦ y i.1) hJ).symm

/-- Normalized uniform probability measure $\frac{1}{2}\,\lambda|_{[-1, 1]}$ on $[-1, 1]$. -/
@[expose] noncomputable def unitIntervalProbMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.restrict volume (Set.Icc (-1 : ℝ) 1)

theorem unitIntervalProbMeasure_def :
    unitIntervalProbMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.restrict volume (Set.Icc (-1 : ℝ) 1) := rfl

theorem unitIntervalProbMeasure_Icc : unitIntervalProbMeasure (Set.Icc (-1 : ℝ) 1) = 1 := by
  rw [unitIntervalProbMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance instIsProbabilityMeasureUnitIntervalProbMeasure :
    IsProbabilityMeasure unitIntervalProbMeasure where
  measure_univ := by
    rw [unitIntervalProbMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Uniform product probability measure on $[-1, 1]^J$. -/
@[expose] noncomputable def truncParamMeasure (J : ℕ) : Measure (Fin J → ℝ) :=
  Measure.pi fun _ : Fin J ↦ unitIntervalProbMeasure

theorem truncParamMeasure_def (J : ℕ) :
    truncParamMeasure J = Measure.pi fun _ : Fin J ↦ unitIntervalProbMeasure := rfl

instance instIsProbabilityMeasureTruncParamMeasure (J : ℕ) :
    IsProbabilityMeasure (truncParamMeasure J) := by
  rw [truncParamMeasure_def]; infer_instance

theorem truncParamMeasure_truncParamCube (J : ℕ) :
    truncParamMeasure J (truncParamCube J) = 1 := by
  rw [truncParamMeasure_def, truncParamCube_def, Measure.pi_pi]; simp [unitIntervalProbMeasure_Icc]

theorem ae_mem_truncParamCube (J : ℕ) : ∀ᵐ y ∂(truncParamMeasure J), y ∈ truncParamCube J := by
  rw [ae_iff]; change truncParamMeasure J (truncParamCube J)ᶜ = 0
  rw [prob_compl_eq_zero_iff (measurableSet_truncParamCube J)]
  exact truncParamMeasure_truncParamCube J

end Analysis

/-! ### Closed Bernstein ellipses, tube neighborhoods, and infinite poly-domains -/

namespace Complex

/-- The closed Bernstein ellipse $\overline{\mathcal{E}}_s \subseteq \mathbb{C}$, realized as the
image of $\{z \in \mathbb{C} : 1 \le \|z\| \le s\}$ under $z \mapsto (z + z^{-1}) / 2$. -/
@[expose] def closedBernsteinEllipse (s : ℝ) : Set ℂ :=
  {w : ℂ | ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ s ∧ w = (z + z⁻¹) / 2}

theorem closedBernsteinEllipse_def (s : ℝ) :
    closedBernsteinEllipse s = {w : ℂ | ∃ z : ℂ, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ s ∧ w = (z + z⁻¹) / 2} := rfl

theorem closedBernsteinEllipse_eq_image_joukowsky (s : ℝ) :
    closedBernsteinEllipse s = joukowsky '' {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ s} := by
  ext w; simp only [closedBernsteinEllipse, Set.mem_ofPred_eq, Set.mem_image, joukowsky_def]
  exact ⟨fun ⟨z, h1, h2, hw⟩ ↦ ⟨z, ⟨h1, h2⟩, hw.symm⟩,
    fun ⟨z, ⟨h1, h2⟩, hw⟩ ↦ ⟨z, h1, h2, hw.symm⟩⟩

theorem closedBernsteinEllipse_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    closedBernsteinEllipse s₁ ⊆ closedBernsteinEllipse s₂ :=
  fun _ ⟨z, h1, h2, hw⟩ ↦ ⟨z, h1, h2.trans hs, hw⟩

theorem isCompact_closedBernsteinEllipse (s : ℝ) : IsCompact (closedBernsteinEllipse s) := by
  rw [closedBernsteinEllipse_eq_image_joukowsky]
  have hann : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ s} =
      Metric.closedBall (0 : ℂ) s \ Metric.ball (0 : ℂ) 1 := by
    ext z; simp [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, and_comm]
  rw [hann]
  refine ((isCompact_closedBall (0 : ℂ) s).diff Metric.isOpen_ball).image_of_continuousOn ?_
  exact (differentiableOn_joukowsky fun h0 ↦
    (by simpa [Metric.mem_ball] using h0.2 : ¬ (0 : ℝ) < 1) zero_lt_one).continuousOn

@[simp, grind =]
theorem star_mem_closedBernsteinEllipse_iff {s : ℝ} {w : ℂ} :
    starRingEnd ℂ w ∈ closedBernsteinEllipse s ↔ w ∈ closedBernsteinEllipse s := by
  refine ⟨fun ⟨z, h1, h2, hw⟩ ↦ ⟨star z, by simpa using h1, by simpa using h2, ?_⟩,
    fun ⟨z, h1, h2, hw⟩ ↦ ⟨star z, by simpa using h1, by simpa using h2, ?_⟩⟩
  · simpa using congr_arg star hw
  · rw [hw]; simp only [RCLike.star_def, map_div₀, map_add, map_inv₀, map_ofNat]

theorem ofReal_mem_closedBernsteinEllipse {s x : ℝ} (hs : 1 ≤ s) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ closedBernsteinEllipse s := by
  have hx_img : (x : ℂ) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := ⟨x, hx, rfl⟩
  rw [← image_joukowsky_sphere_one] at hx_img
  rcases hx_img with ⟨z, hz, hzx⟩
  rw [mem_sphere_zero_iff_norm] at hz
  exact ⟨z, hz.ge, hz ▸ hs, hzx.symm.trans (joukowsky_def z)⟩

theorem zero_mem_closedBernsteinEllipse {s : ℝ} (hs : 1 ≤ s) :
    (0 : ℂ) ∈ closedBernsteinEllipse s := by
  simpa using ofReal_mem_closedBernsteinEllipse (x := 0) hs ⟨by norm_num, by norm_num⟩

private lemma bernsteinSemiMajor_mono_Ici {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    bernsteinSemiMajor r ≤ bernsteinSemiMajor s := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs0 : 0 < s := hr0.trans_le hrs
  have hdiff : bernsteinSemiMajor s - bernsteinSemiMajor r =
      (s - r) * (r * s - 1) / (2 * r * s) := by
    rw [bernsteinSemiMajor_def, bernsteinSemiMajor_def]; field_simp; ring
  have hnn : 0 ≤ (s - r) * (r * s - 1) / (2 * r * s) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr (by nlinarith))) (by positivity)
  linarith

private lemma bernsteinSemiMinor_mono_Ioi {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    bernsteinSemiMinor r ≤ bernsteinSemiMinor s := by
  have hs0 : 0 < s := hr.trans_le hrs
  have hdiff : bernsteinSemiMinor s - bernsteinSemiMinor r =
      (s - r) * (r * s + 1) / (2 * r * s) := by
    rw [bernsteinSemiMinor_def, bernsteinSemiMinor_def]; field_simp; ring
  have hnn : 0 ≤ (s - r) * (r * s + 1) / (2 * r * s) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hrs) (by positivity)) (by positivity)
  linarith

private lemma joukowsky_re_im {z : ℂ} (hr0 : 0 < ‖z‖) :
    ((z + z⁻¹) / 2).re = bernsteinSemiMajor ‖z‖ * (z.re / ‖z‖) ∧
      ((z + z⁻¹) / 2).im = bernsteinSemiMinor ‖z‖ * (z.im / ‖z‖) := by
  refine ⟨?_, ?_⟩
  · rw [bernsteinSemiMajor_def]
    simp only [div_ofNat_re, add_re, inv_re, normSq_eq_norm_sq]; field_simp [hr0.ne']
  · rw [bernsteinSemiMinor_def]
    simp only [div_ofNat_im, add_im, inv_im, normSq_eq_norm_sq]; field_simp [hr0.ne']; ring

theorem abs_re_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse {s : ℝ} {w : ℂ}
    (hw : w ∈ closedBernsteinEllipse s) : |w.re| ≤ bernsteinSemiMajor s := by
  rcases hw with ⟨z, h1, h2, rfl⟩
  have hr0 : 0 < ‖z‖ := zero_lt_one.trans_le h1
  rw [(joukowsky_re_im hr0).1, abs_mul, abs_of_pos (bernsteinSemiMajor_pos hr0)]
  have hzr : |z.re / ‖z‖| ≤ 1 := by
    rw [abs_div, abs_norm]; exact (div_le_one hr0).mpr (abs_re_le_norm z)
  exact (mul_le_of_le_one_right (bernsteinSemiMajor_pos hr0).le hzr).trans
    (bernsteinSemiMajor_mono_Ici h1 h2)

theorem abs_im_le_bernsteinSemiMinor_of_mem_closedBernsteinEllipse {s : ℝ} {w : ℂ}
    (hw : w ∈ closedBernsteinEllipse s) : |w.im| ≤ bernsteinSemiMinor s := by
  rcases hw with ⟨z, h1, h2, rfl⟩
  have hr0 : 0 < ‖z‖ := zero_lt_one.trans_le h1
  have hb_nn : 0 ≤ bernsteinSemiMinor ‖z‖ := by
    simpa [bernsteinSemiMinor_one] using bernsteinSemiMinor_mono_Ioi zero_lt_one h1
  rw [(joukowsky_re_im hr0).2, abs_mul, abs_of_nonneg hb_nn]
  have hzi : |z.im / ‖z‖| ≤ 1 := by
    rw [abs_div, abs_norm]; exact (div_le_one hr0).mpr (abs_im_le_norm z)
  exact (mul_le_of_le_one_right hb_nn hzi).trans (bernsteinSemiMinor_mono_Ioi hr0 h2)

theorem norm_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse {s : ℝ} {w : ℂ}
    (hw : w ∈ closedBernsteinEllipse s) : ‖w‖ ≤ bernsteinSemiMajor s := by
  rcases hw with ⟨z, h1, h2, rfl⟩
  have hr0 : 0 < ‖z‖ := zero_lt_one.trans_le h1
  obtain ⟨hre, him⟩ := joukowsky_re_im hr0
  have hconf := bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq hr0.ne'
  have hunit : (z.re / ‖z‖) ^ 2 + (z.im / ‖z‖) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, show z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring, div_self (pow_ne_zero 2 hr0.ne')]
  have hsq : ‖(z + z⁻¹) / 2‖ ^ 2 ≤ bernsteinSemiMajor s ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq, hre, him]
    exact (by nlinarith [sq_nonneg (z.im / ‖z‖)] :
      (bernsteinSemiMajor ‖z‖ * (z.re / ‖z‖)) ^ 2 +
        (bernsteinSemiMinor ‖z‖ * (z.im / ‖z‖)) ^ 2 ≤ bernsteinSemiMajor ‖z‖ ^ 2).trans
      (pow_le_pow_left₀ (bernsteinSemiMajor_pos hr0).le (bernsteinSemiMajor_mono_Ici h1 h2) 2)
  exact (sq_le_sq₀ (norm_nonneg _) (bernsteinSemiMajor_pos (hr0.trans_le h2)).le).mp hsq

/-- For $s > 1$, `Complex.closedBernsteinEllipse s` coincides with
`closure (Complex.bernsteinEllipse s)`. -/
theorem closedBernsteinEllipse_eq_closure_bernsteinEllipse {s : ℝ} (hs : 1 < s) :
    closedBernsteinEllipse s = closure (bernsteinEllipse s) := by
  ext w; constructor
  · rintro ⟨z, h1, h2, rfl⟩
    rw [← joukowsky_def]
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact frontier_subset_closure <|
        (image_joukowsky_sphere_eq_frontier_bernsteinEllipse hs).symm ▸
          ⟨z, mem_sphere_zero_iff_norm.mpr rfl, rfl⟩
    · exact subset_closure
        (joukowsky_mem_bernsteinEllipse ((inv_lt_one_of_one_lt₀ hs).trans_le h1) hlt)
  · intro hw
    have hclos : closure (bernsteinEllipse s) =
        bernsteinEllipse s ∪ frontier (bernsteinEllipse s) := by
      rw [frontier, (isOpen_bernsteinEllipse hs).interior_eq, Set.union_sdiff_cancel subset_closure]
    have hw_un : w ∈ bernsteinEllipse s ∪ frontier (bernsteinEllipse s) := hclos ▸ hw
    rcases hw_un with hw_in | hw_fr
    · rw [bernsteinEllipse_def] at hw_in
      rcases hw_in with ⟨z, ⟨hz1, hz2⟩, rfl⟩
      have hs0 : 0 < s := zero_lt_one.trans hs
      have hz0 : 0 < ‖z‖ := (inv_pos.mpr hs0).trans hz1
      rcases le_or_gt 1 ‖z‖ with hge | hlt
      · exact ⟨z, hge, hz2.le, joukowsky_def z⟩
      · refine ⟨z⁻¹, (norm_inv z).symm ▸ (one_le_inv₀ hz0).mpr hlt.le,
          (norm_inv z).symm ▸ ((inv_lt_comm₀ hs0 hz0).mp hz1).le, by simp [joukowsky_def, add_comm]⟩
    · rw [← image_joukowsky_sphere_eq_frontier_bernsteinEllipse hs] at hw_fr
      rcases hw_fr with ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨z, hz ▸ hs.le, hz.le, joukowsky_def z⟩

/-- Semi-axis Cartesian characterization of `Complex.closedBernsteinEllipse s` for $s > 1$. -/
theorem mem_closedBernsteinEllipse_iff {s : ℝ} (hs : 1 < s) {w : ℂ} :
    w ∈ closedBernsteinEllipse s ↔
      (w.re / bernsteinSemiMajor s) ^ 2 + (w.im / bernsteinSemiMinor s) ^ 2 ≤ 1 := by
  rw [closedBernsteinEllipse_eq_closure_bernsteinEllipse hs, mem_closure_bernsteinEllipse_iff hs]

/-- For $1 \le s < s'$, $\overline{\mathcal{E}}_s \subseteq \mathcal{E}_{s'}$. -/
theorem closedBernsteinEllipse_subset_bernsteinEllipse {s s' : ℝ} (hs : 1 ≤ s) (hss' : s < s') :
    closedBernsteinEllipse s ⊆ bernsteinEllipse s' := by
  rintro w ⟨z, h1, h2, rfl⟩; rw [← joukowsky_def]
  exact joukowsky_mem_bernsteinEllipse ((inv_lt_one_of_one_lt₀ (hs.trans_lt hss')).trans_le h1)
    (h2.trans_lt hss')

/-- The open Euclidean $r$-tube neighborhood of $[-1, 1] \subseteq \mathbb{C}$. -/
@[expose] def tubeNhd (r : ℝ) : Set ℂ := {z : ℂ | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ‖z - (x : ℂ)‖ < r}

theorem tubeNhd_def (r : ℝ) :
    tubeNhd r = {z : ℂ | ∃ x ∈ Set.Icc (-1 : ℝ) 1, ‖z - (x : ℂ)‖ < r} := rfl

theorem isOpen_tubeNhd (r : ℝ) : IsOpen (tubeNhd r) := by
  have heq : tubeNhd r = ⋃ x ∈ Set.Icc (-1 : ℝ) 1, Metric.ball (x : ℂ) r := by
    ext z; simp [tubeNhd, Metric.mem_ball, dist_eq_norm]
  rw [heq]; exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

@[simp, grind =]
theorem star_mem_tubeNhd_iff {r : ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ tubeNhd r ↔ z ∈ tubeNhd r := by
  refine ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, ?_⟩⟩
  · have hst : ‖star (starRingEnd ℂ z - (x : ℂ))‖ < r := by rwa [norm_star]
    simpa [star_sub] using hst
  · have hst : ‖star (z - (x : ℂ))‖ < r := by rwa [norm_star]
    simpa [star_sub] using hst

theorem ofReal_mem_tubeNhd {r x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ tubeNhd r := ⟨x, hx, by simpa using hr⟩

theorem tubeNhd_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : tubeNhd r₁ ⊆ tubeNhd r₂ :=
  fun _ ⟨x, hx, h⟩ ↦ ⟨x, hx, h.trans_le hr⟩

private lemma exists_Icc_norm_sub_le_bernsteinSemiMinor {t : ℝ} {w : ℂ}
    (hw : w ∈ closedBernsteinEllipse t) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, ‖w - (x : ℂ)‖ ≤ bernsteinSemiMinor t := by
  rcases hw with ⟨z, h1, h2, rfl⟩
  set r : ℝ := ‖z‖
  have hr0 : 0 < r := zero_lt_one.trans_le h1
  let u : ℂ := z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact div_self hr0.ne'
  have hnsq_u : normSq u = 1 := by rw [normSq_eq_norm_sq, hu_norm, one_pow]
  have hu_jouk : (u + u⁻¹) / 2 = (u.re : ℂ) := by
    apply Complex.ext <;> simp [inv_re, inv_im, hnsq_u]
  refine ⟨u.re, abs_le.mp (hu_norm ▸ abs_re_le_norm u), ?_⟩
  have hz_eq : z = (r : ℂ) * u := (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr0.ne')).symm
  have hdiff : (z + z⁻¹) / 2 - (u.re : ℂ) =
      (((r - 1 : ℝ) : ℂ) * u - ((1 - r⁻¹ : ℝ) : ℂ) * u⁻¹) / 2 := by
    rw [← hu_jouk, hz_eq, mul_inv, ← Complex.ofReal_inv]; push_cast; ring
  have hr_sub : 0 ≤ r - 1 := sub_nonneg.mpr h1
  have hrinv_sub : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  have hnu1 : ‖((r - 1 : ℝ) : ℂ) * u‖ = r - 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_sub, hu_norm, mul_one]
  have hnu2 : ‖((1 - r⁻¹ : ℝ) : ℂ) * u⁻¹‖ = 1 - r⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrinv_sub, norm_inv, hu_norm, inv_one,
      mul_one]
  rw [hdiff, norm_div, Complex.norm_ofNat]
  calc ‖((r - 1 : ℝ) : ℂ) * u - ((1 - r⁻¹ : ℝ) : ℂ) * u⁻¹‖ / 2
      ≤ (‖((r - 1 : ℝ) : ℂ) * u‖ + ‖((1 - r⁻¹ : ℝ) : ℂ) * u⁻¹‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = bernsteinSemiMinor r := by rw [hnu1, hnu2, bernsteinSemiMinor_def]; ring
    _ ≤ bernsteinSemiMinor t := bernsteinSemiMinor_mono_Ioi hr0 h2

private lemma bernsteinSemiMinor_lt_sub_one {s : ℝ} (hs : 1 < s) :
    bernsteinSemiMinor s < s - 1 := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hgap : (s - 1) - bernsteinSemiMinor s = (s - 1) ^ 2 / (2 * s) := by
    rw [bernsteinSemiMinor_def]; field_simp [hs0.ne']; ring
  have hpos : 0 < (s - 1) ^ 2 / (2 * s) :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hs)) (mul_pos two_pos hs0)
  linarith

/-- For every $s > 1$, $\overline{\mathcal{E}}_s \subseteq \mathcal{T}_{s - 1}$. -/
theorem closedBernsteinEllipse_subset_tubeNhd {s : ℝ} (hs : 1 < s) :
    closedBernsteinEllipse s ⊆ tubeNhd (s - 1) := fun _ hw ↦ by
  obtain ⟨x, hx, hdist⟩ := exists_Icc_norm_sub_le_bernsteinSemiMinor hw
  exact ⟨x, hx, hdist.trans_lt (bernsteinSemiMinor_lt_sub_one hs)⟩

/-- For every $s > 1$, there exists $s' > s$ such that
$\overline{\mathcal{E}}_s \subseteq \mathcal{E}_{s'} \subseteq \mathcal{T}_{s - 1}$. -/
theorem exists_bernsteinEllipse_between {s : ℝ} (hs : 1 < s) :
    ∃ s' > s, closedBernsteinEllipse s ⊆ bernsteinEllipse s' ∧
      bernsteinEllipse s' ⊆ tubeNhd (s - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  let δ : ℝ := (s - 1) ^ 2 / (4 * s)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos (sub_pos.mpr hs)) (by positivity)
  let s' : ℝ := s + δ
  have hs' : s < s' := lt_add_of_pos_right s hδ
  have hs'1 : 1 < s' := hs.trans hs'
  have hs'0 : 0 < s' := zero_lt_one.trans hs'1
  refine ⟨s', hs', closedBernsteinEllipse_subset_bernsteinEllipse hs.le hs', fun w hw ↦ ?_⟩
  have hw_cl : w ∈ closedBernsteinEllipse s' := by
    rw [closedBernsteinEllipse_eq_closure_bernsteinEllipse hs'1]; exact subset_closure hw
  obtain ⟨x, hx, hdist⟩ := exists_Icc_norm_sub_le_bernsteinSemiMinor hw_cl
  have hlip : bernsteinSemiMinor s' - bernsteinSemiMinor s ≤ s' - s := by
    have hdiff : bernsteinSemiMinor s' - bernsteinSemiMinor s =
        (s' - s) * (1 + (s * s')⁻¹) / 2 := by
      rw [bernsteinSemiMinor_def, bernsteinSemiMinor_def]; field_simp [hs0.ne', hs'0.ne']; ring
    have hinv : (s * s')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    rw [hdiff]; nlinarith [hδ.le]
  have hgap : (s - 1) - bernsteinSemiMinor s = 2 * δ := by
    dsimp [δ]; rw [bernsteinSemiMinor_def]; field_simp [hs0.ne']; ring
  exact ⟨x, hx, by linarith⟩

/-- The compact infinite poly-Bernstein ellipse $\prod_{j=0}^\infty \overline{\mathcal{E}}_{\rho_j}$
in $\mathbb{C}^{\mathbb{N}}$. -/
@[expose] def polyBernsteinEllipse (ρ : ℕ → ℝ) : Set (ℕ → ℂ) :=
  Set.pi Set.univ fun j ↦ closedBernsteinEllipse (ρ j)

theorem polyBernsteinEllipse_def (ρ : ℕ → ℝ) :
    polyBernsteinEllipse ρ = Set.pi Set.univ fun j ↦ closedBernsteinEllipse (ρ j) := rfl

@[simp, grind =]
theorem mem_polyBernsteinEllipse {ρ : ℕ → ℝ} {z : ℕ → ℂ} :
    z ∈ polyBernsteinEllipse ρ ↔ ∀ j : ℕ, z j ∈ closedBernsteinEllipse (ρ j) := by
  simp only [polyBernsteinEllipse, Set.mem_pi, Set.mem_univ, true_implies]

theorem isCompact_polyBernsteinEllipse (ρ : ℕ → ℝ) : IsCompact (polyBernsteinEllipse ρ) :=
  isCompact_univ_pi fun j ↦ isCompact_closedBernsteinEllipse (ρ j)

theorem ofReal_mem_polyBernsteinEllipse {ρ : ℕ → ℝ} (hρ : ∀ j, 1 ≤ ρ j) {y : ℕ → ℝ}
    (hy : y ∈ Analysis.paramCube) : (fun j ↦ (y j : ℂ)) ∈ polyBernsteinEllipse ρ :=
  mem_polyBernsteinEllipse.mpr fun j ↦
    ofReal_mem_closedBernsteinEllipse (hρ j) (Analysis.mem_paramCube.mp hy j)

theorem star_comp_mem_polyBernsteinEllipse_iff {ρ : ℕ → ℝ} {z : ℕ → ℂ} :
    (fun j ↦ star (z j)) ∈ polyBernsteinEllipse ρ ↔ z ∈ polyBernsteinEllipse ρ := by
  simp only [mem_polyBernsteinEllipse, RCLike.star_def, star_mem_closedBernsteinEllipse_iff]

/-- The infinite poly-tube domain $\prod_{j=0}^\infty \mathcal{T}_{\rho_j - 1}$ in
$\mathbb{C}^{\mathbb{N}}$. -/
@[expose] def polyTubeNhd (ρ : ℕ → ℝ) : Set (ℕ → ℂ) := Set.pi Set.univ fun j ↦ tubeNhd (ρ j - 1)

theorem polyTubeNhd_def (ρ : ℕ → ℝ) :
    polyTubeNhd ρ = Set.pi Set.univ fun j ↦ tubeNhd (ρ j - 1) := rfl

@[simp, grind =]
theorem mem_polyTubeNhd {ρ : ℕ → ℝ} {z : ℕ → ℂ} :
    z ∈ polyTubeNhd ρ ↔ ∀ j : ℕ, z j ∈ tubeNhd (ρ j - 1) := by
  simp only [polyTubeNhd, Set.mem_pi, Set.mem_univ, true_implies]

theorem polyBernsteinEllipse_subset_polyTubeNhd {ρ : ℕ → ℝ} (hρ : ∀ j, 1 < ρ j) :
    polyBernsteinEllipse ρ ⊆ polyTubeNhd ρ :=
  fun _ hz ↦ mem_polyTubeNhd.mpr fun j ↦
    closedBernsteinEllipse_subset_tubeNhd (hρ j) (mem_polyBernsteinEllipse.mp hz j)

theorem ofReal_mem_polyTubeNhd {ρ : ℕ → ℝ} (hρ : ∀ j, 1 < ρ j) {y : ℕ → ℝ}
    (hy : y ∈ Analysis.paramCube) : (fun j ↦ (y j : ℂ)) ∈ polyTubeNhd ρ :=
  polyBernsteinEllipse_subset_polyTubeNhd hρ
    (ofReal_mem_polyBernsteinEllipse (fun j ↦ (hρ j).le) hy)

theorem star_comp_mem_polyTubeNhd_iff {ρ : ℕ → ℝ} {z : ℕ → ℂ} :
    (fun j ↦ star (z j)) ∈ polyTubeNhd ρ ↔ z ∈ polyTubeNhd ρ := by
  simp only [mem_polyTubeNhd, RCLike.star_def, star_mem_tubeNhd_iff]

end Complex

/-! ### Clamping, $(b, p, \varepsilon)$-holomorphy, tube-modulus holomorphy, and Banach closure -/

namespace Analysis

/-- Coordinatewise real-part clamping $\mathbb{C}^{\mathbb{N}} \to [-1, 1]^{\mathbb{N}}$ sending
$z_j$ to $\max(-1, \min(1, \mathrm{Re}\,z_j))$. -/
@[expose] def paramClampRe (z : ℕ → ℂ) (j : ℕ) : ℝ := max (-1 : ℝ) (min 1 (z j).re)

theorem paramClampRe_def (z : ℕ → ℂ) (j : ℕ) :
    paramClampRe z j = max (-1 : ℝ) (min 1 (z j).re) := rfl

theorem paramClampRe_mem_paramCube (z : ℕ → ℂ) : paramClampRe z ∈ paramCube :=
  mem_paramCube.mpr fun _ ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem paramClampRe_ofReal {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    paramClampRe (fun j ↦ (y j : ℂ)) = y := by
  ext j; obtain ⟨h1, h2⟩ := mem_paramCube.mp hy j
  simp [paramClampRe, min_eq_right h2, max_eq_right h1]

theorem continuous_paramClampRe : Continuous paramClampRe :=
  continuous_pi fun j ↦
    continuous_const.max (continuous_const.min (Complex.continuous_re.comp (continuous_apply j)))

/-- Euclidean projection inequality onto $[-1, 1] \subseteq \mathbb{C}$: clamping $\mathrm{Re}\,z$
to $[-1, 1]$ minimizes distance to $z$ over $[-1, 1]$. -/
theorem norm_sub_clamp_le {z : ℂ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖z - ((max (-1 : ℝ) (min 1 z.re) : ℝ) : ℂ)‖ ≤ ‖z - (x : ℂ)‖ := by
  obtain ⟨hx1, hx2⟩ := hx
  set c : ℝ := max (-1 : ℝ) (min 1 z.re)
  have hre_sq : (z.re - c) ^ 2 ≤ (z.re - x) ^ 2 := by
    rcases lt_trichotomy z.re (-1) with hlt | heq | hgt
    · have hc : c = -1 := by dsimp [c]; rw [min_eq_right (by linarith), max_eq_left hlt.le]
      rw [hc]; nlinarith
    · have hc : c = -1 := by simp [c, heq]
      rw [hc, heq]; nlinarith [sq_nonneg (-1 - x)]
    · rcases le_or_gt z.re 1 with hle1 | hgt1
      · have hc : c = z.re := by simp [c, min_eq_right hle1, max_eq_right hgt.le]
        rw [hc, sub_self]; simpa using sq_nonneg (z.re - x)
      · have hc : c = 1 := by simp [c, min_eq_left hgt1.le]
        rw [hc]; nlinarith
  have hsq : ‖z - (c : ℂ)‖ ^ 2 ≤ ‖z - (x : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_sub_paramClampRe_lt {ρ : ℕ → ℝ} {z : ℕ → ℂ} (hz : z ∈ Complex.polyTubeNhd ρ)
    (j : ℕ) : ‖z j - (paramClampRe z j : ℂ)‖ < ρ j - 1 := by
  obtain ⟨x, hx, hlt⟩ := Complex.mem_polyTubeNhd.mp hz j
  exact (norm_sub_clamp_le hx).trans_lt hlt

/-- Admissibility of a poly-radius sequence $\rho$ with respect to $b$ and budget $\varepsilon$. -/
@[expose] def IsBpeAdmissible (b : ℕ → ℝ) (ε : ℝ) (ρ : ℕ → ℝ) : Prop :=
  (∀ j, 1 < ρ j) ∧ Summable (fun j ↦ (ρ j - 1) * b j) ∧ (∑' j, (ρ j - 1) * b j) ≤ ε

theorem isBpeAdmissible_def (b : ℕ → ℝ) (ε : ℝ) (ρ : ℕ → ℝ) :
    IsBpeAdmissible b ε ρ ↔
      (∀ j, 1 < ρ j) ∧ Summable (fun j ↦ (ρ j - 1) * b j) ∧ (∑' j, (ρ j - 1) * b j) ≤ ε := Iff.rfl

theorem IsBpeAdmissible.mono_eps {b : ℕ → ℝ} {ε ε' : ℝ} {ρ : ℕ → ℝ}
    (h : IsBpeAdmissible b ε ρ) (hε : ε ≤ ε') : IsBpeAdmissible b ε' ρ :=
  ⟨h.1, h.2.1, h.2.2.trans hε⟩

theorem exists_isBpeAdmissible {b : ℕ → ℝ} {ε : ℝ} (hb : ∀ j, 0 ≤ b j) (hε : 0 < ε) :
    ∃ ρ : ℕ → ℝ, IsBpeAdmissible b ε ρ := by
  let ρ : ℕ → ℝ := fun j ↦ 1 + (ε / 2) * (1 / 2 : ℝ) ^ j / (b j + 1)
  have hmaj : HasSum (fun j : ℕ ↦ (ε / 2) * (1 / 2 : ℝ) ^ j) ε := by
    simpa [show (ε / 2) * 2 = ε by ring] using hasSum_geometric_two.mul_left (ε / 2)
  have hnn : ∀ j, 0 ≤ (ρ j - 1) * b j := fun j ↦ by
    dsimp [ρ]; rw [add_sub_cancel_left]
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by positivity))
      (by linarith [hb j])) (hb j)
  have hle : ∀ j, (ρ j - 1) * b j ≤ (ε / 2) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    dsimp [ρ]; rw [add_sub_cancel_left, div_mul_eq_mul_div]
    have hb1 : 0 < b j + 1 := by linarith [hb j]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hb1.le).trans_eq
      (mul_div_cancel_right₀ _ hb1.ne')
  have hsub := Summable.of_nonneg_of_le hnn hle hmaj.summable
  refine ⟨ρ, fun j ↦ ?_, hsub, (Summable.tsum_le_tsum hle hsub hmaj.summable).trans_eq hmaj.tsum_eq⟩
  dsimp [ρ]
  have hpos : 0 < (ε / 2) * (1 / 2 : ℝ) ^ j / (b j + 1) :=
    div_pos (mul_pos (half_pos hε) (by positivity)) (by linarith [hb j])
  linarith

/-- Any nonnegative sequence in $\ell^p(\mathbb{N})$ ($0 < p < 1$) is summable in
$\ell^1(\mathbb{N})$. -/
theorem summable_of_summable_rpow {b : ℕ → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hb : ∀ j, 0 ≤ b j) (hs : Summable (fun j ↦ (b j) ^ p)) : Summable b := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k ↦ hb (k + N)) (fun k ↦ ?_)
    ((summable_nat_add_iff N).mpr hs)
  have hlt1 : b (k + N) ^ p < 1 := by
    have hd := hN (k + N) (Nat.le_add_left N k)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hb (k + N)) p)] at hd
  have hble1 : b (k + N) ≤ 1 := by
    by_contra! hgt; exact hlt1.not_ge (Real.one_le_rpow hgt.le hp0.le)
  rcases (hb (k + N)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hp0.ne']
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hble1 hp1.le

/-- $(b, p, \varepsilon)$-holomorphy of $u \colon \mathbb{R}^{\mathbb{N}} \to X$ on
`Analysis.paramCube` (Chkifa, Cohen, and Schwab 2015). -/
@[expose] def IsBpeHolomorphic (b : ℕ → ℝ) (p ε : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (u : (ℕ → ℝ) → X) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < ε ∧ (∀ j, 0 ≤ b j) ∧ Summable (fun j ↦ (b j) ^ p) ∧
    ContinuousOn u paramCube ∧ (∃ M ≥ 0, ∀ y ∈ paramCube, ‖u y‖ ≤ M) ∧
    ∃ C_ε > 0, ∀ ρ : ℕ → ℝ, IsBpeAdmissible b ε ρ →
      ∃ uExt : (ℕ → ℂ) → X,
        (∀ y ∈ paramCube, uExt (fun j ↦ (y j : ℂ)) = u y) ∧
        ContinuousOn uExt (Complex.polyBernsteinEllipse ρ) ∧
        (∀ z ∈ Complex.polyTubeNhd ρ, ∀ j : ℕ,
          DifferentiableAt ℂ (fun ζ : ℂ ↦ uExt (Function.update z j ζ)) (z j)) ∧
        (∀ z ∈ Complex.polyBernsteinEllipse ρ, ‖uExt z‖ ≤ C_ε)

theorem isBpeHolomorphic_def (b : ℕ → ℝ) (p ε : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (u : (ℕ → ℝ) → X) :
    IsBpeHolomorphic b p ε u ↔
      0 < p ∧ p < 1 ∧ 0 < ε ∧ (∀ j, 0 ≤ b j) ∧ Summable (fun j ↦ (b j) ^ p) ∧
        ContinuousOn u paramCube ∧ (∃ M ≥ 0, ∀ y ∈ paramCube, ‖u y‖ ≤ M) ∧
        ∃ C_ε > 0, ∀ ρ : ℕ → ℝ, IsBpeAdmissible b ε ρ →
          ∃ uExt : (ℕ → ℂ) → X,
            (∀ y ∈ paramCube, uExt (fun j ↦ (y j : ℂ)) = u y) ∧
            ContinuousOn uExt (Complex.polyBernsteinEllipse ρ) ∧
            (∀ z ∈ Complex.polyTubeNhd ρ, ∀ j : ℕ,
              DifferentiableAt ℂ (fun ζ : ℂ ↦ uExt (Function.update z j ζ)) (z j)) ∧
            (∀ z ∈ Complex.polyBernsteinEllipse ρ, ‖uExt z‖ ≤ C_ε) := Iff.rfl

/-- Quantitative tube-modulus holomorphy with explicit tube Lipschitz constant $L \ge 0$:
$u$ admits a single canonical extension `uExt` satisfying
$\|\mathrm{uExt}(z) - u(\mathrm{paramClampRe}\;z)\| \le L\,\varepsilon'$ on `Complex.polyTubeNhd ρ`
whenever $0 < \varepsilon' \le \varepsilon$ and `IsBpeAdmissible b ε' ρ`. -/
@[expose] def HasTubeModulusHolomorphicWith (b : ℕ → ℝ) (p ε L : ℝ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (u : (ℕ → ℝ) → X) : Prop :=
  0 < p ∧ p < 1 ∧ 0 < ε ∧ 0 ≤ L ∧ (∀ j, 0 ≤ b j) ∧ Summable (fun j ↦ (b j) ^ p) ∧
    ContinuousOn u paramCube ∧ (∃ M ≥ 0, ∀ y ∈ paramCube, ‖u y‖ ≤ M) ∧
    ∃ uExt : (ℕ → ℂ) → X,
      (∀ y ∈ paramCube, uExt (fun j ↦ (y j : ℂ)) = u y) ∧
      (∀ ρ : ℕ → ℝ, IsBpeAdmissible b ε ρ →
        ContinuousOn uExt (Complex.polyBernsteinEllipse ρ) ∧
        ∀ z ∈ Complex.polyTubeNhd ρ, ∀ j : ℕ,
          DifferentiableAt ℂ (fun ζ : ℂ ↦ uExt (Function.update z j ζ)) (z j)) ∧
      (∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → ∀ ρ : ℕ → ℝ, IsBpeAdmissible b ε' ρ →
        ∀ z ∈ Complex.polyTubeNhd ρ, ‖uExt z - u (paramClampRe z)‖ ≤ L * ε')

theorem hasTubeModulusHolomorphicWith_def (b : ℕ → ℝ) (p ε L : ℝ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (u : (ℕ → ℝ) → X) :
    HasTubeModulusHolomorphicWith b p ε L u ↔
      0 < p ∧ p < 1 ∧ 0 < ε ∧ 0 ≤ L ∧ (∀ j, 0 ≤ b j) ∧ Summable (fun j ↦ (b j) ^ p) ∧
        ContinuousOn u paramCube ∧ (∃ M ≥ 0, ∀ y ∈ paramCube, ‖u y‖ ≤ M) ∧
        ∃ uExt : (ℕ → ℂ) → X,
          (∀ y ∈ paramCube, uExt (fun j ↦ (y j : ℂ)) = u y) ∧
          (∀ ρ : ℕ → ℝ, IsBpeAdmissible b ε ρ →
            ContinuousOn uExt (Complex.polyBernsteinEllipse ρ) ∧
            ∀ z ∈ Complex.polyTubeNhd ρ, ∀ j : ℕ,
              DifferentiableAt ℂ (fun ζ : ℂ ↦ uExt (Function.update z j ζ)) (z j)) ∧
          (∀ ε' : ℝ, 0 < ε' → ε' ≤ ε → ∀ ρ : ℕ → ℝ, IsBpeAdmissible b ε' ρ →
            ∀ z ∈ Complex.polyTubeNhd ρ, ‖uExt z - u (paramClampRe z)‖ ≤ L * ε') := Iff.rfl

/-- Tube-modulus holomorphy of $u \colon \mathbb{R}^{\mathbb{N}} \to X$. -/
@[expose] def HasTubeModulusHolomorphic (b : ℕ → ℝ) (p ε : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (u : (ℕ → ℝ) → X) : Prop :=
  ∃ L ≥ 0, HasTubeModulusHolomorphicWith b p ε L u

theorem hasTubeModulusHolomorphic_def (b : ℕ → ℝ) (p ε : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (u : (ℕ → ℝ) → X) :
    HasTubeModulusHolomorphic b p ε u ↔ ∃ L ≥ 0, HasTubeModulusHolomorphicWith b p ε L u := Iff.rfl

section BpeClosure

variable {b : ℕ → ℝ} {p ε : ℝ} {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem HasTubeModulusHolomorphicWith.hasTubeModulusHolomorphic {L : ℝ} {u : (ℕ → ℝ) → X}
    (h : HasTubeModulusHolomorphicWith b p ε L u) : HasTubeModulusHolomorphic b p ε u :=
  ⟨L, h.2.2.2.1, h⟩

/-- Every tube-modulus holomorphic map with constant $L$ is $(b, p, \varepsilon)$-holomorphic. -/
theorem HasTubeModulusHolomorphicWith.isBpeHolomorphic {L : ℝ} {u : (ℕ → ℝ) → X}
    (h : HasTubeModulusHolomorphicWith b p ε L u) : IsBpeHolomorphic b p ε u := by
  obtain ⟨hp0, hp1, hε, hL, hb, hbs, hcont, ⟨M, hM0, hM⟩, uExt, hext, hreg, hmod⟩ := h
  refine ⟨hp0, hp1, hε, hb, hbs, hcont, ⟨M, hM0, hM⟩, M + L * ε + 1, by positivity,
    fun ρ hρ ↦ ⟨uExt, hext, (hreg ρ hρ).1, (hreg ρ hρ).2, fun z hz ↦ ?_⟩⟩
  have h1 := hmod ε hε le_rfl ρ hρ z (Complex.polyBernsteinEllipse_subset_polyTubeNhd hρ.1 hz)
  have h2 := hM (paramClampRe z) (paramClampRe_mem_paramCube z)
  have h3 : ‖uExt z‖ ≤ ‖uExt z - u (paramClampRe z)‖ + ‖u (paramClampRe z)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (uExt z - u (paramClampRe z)) (u (paramClampRe z))
  linarith

theorem HasTubeModulusHolomorphic.isBpeHolomorphic {u : (ℕ → ℝ) → X}
    (h : HasTubeModulusHolomorphic b p ε u) : IsBpeHolomorphic b p ε u :=
  let ⟨_, _, hL⟩ := h; hL.isBpeHolomorphic

theorem IsBpeHolomorphic.congr {u₁ u₂ : (ℕ → ℝ) → X} (h : IsBpeHolomorphic b p ε u₁)
    (heq : Set.EqOn u₁ u₂ paramCube) : IsBpeHolomorphic b p ε u₂ := by
  obtain ⟨hp0, hp1, hε, hb, hbs, hcont, ⟨M, hM0, hM⟩, C_ε, hC, hex⟩ := h
  refine ⟨hp0, hp1, hε, hb, hbs, hcont.congr fun y hy ↦ (heq hy).symm,
    ⟨M, hM0, fun y hy ↦ heq hy ▸ hM y hy⟩, C_ε, hC, fun ρ hρ ↦ ?_⟩
  obtain ⟨uExt, hext, hc, hd, hbnd⟩ := hex ρ hρ
  exact ⟨uExt, fun y hy ↦ (hext y hy).trans (heq hy), hc, hd, hbnd⟩

theorem HasTubeModulusHolomorphicWith.congr {L : ℝ} {u₁ u₂ : (ℕ → ℝ) → X}
    (h : HasTubeModulusHolomorphicWith b p ε L u₁) (heq : Set.EqOn u₁ u₂ paramCube) :
    HasTubeModulusHolomorphicWith b p ε L u₂ := by
  obtain ⟨hp0, hp1, hε, hL, hb, hbs, hcont, ⟨M, hM0, hM⟩, uExt, hext, hreg, hmod⟩ := h
  refine ⟨hp0, hp1, hε, hL, hb, hbs, hcont.congr fun y hy ↦ (heq hy).symm,
    ⟨M, hM0, fun y hy ↦ heq hy ▸ hM y hy⟩, uExt, fun y hy ↦ (hext y hy).trans (heq hy), hreg,
    fun ε' hε'0 hε' ρ hρ z hz ↦ ?_⟩
  rw [← heq (paramClampRe_mem_paramCube z)]; exact hmod ε' hε'0 hε' ρ hρ z hz

theorem IsBpeHolomorphic.mono_eps {ε' : ℝ} {u : (ℕ → ℝ) → X} (h : IsBpeHolomorphic b p ε u)
    (hε'0 : 0 < ε') (hε' : ε' ≤ ε) : IsBpeHolomorphic b p ε' u := by
  obtain ⟨hp0, hp1, -, hb, hbs, hcont, hM, C_ε, hC, hex⟩ := h
  exact ⟨hp0, hp1, hε'0, hb, hbs, hcont, hM, C_ε, hC, fun ρ hρ ↦ hex ρ (hρ.mono_eps hε')⟩

theorem HasTubeModulusHolomorphicWith.mono {ε' L L' : ℝ} {u : (ℕ → ℝ) → X}
    (h : HasTubeModulusHolomorphicWith b p ε L u) (hε'0 : 0 < ε') (hε' : ε' ≤ ε) (hL' : L ≤ L') :
    HasTubeModulusHolomorphicWith b p ε' L' u := by
  obtain ⟨hp0, hp1, -, hL, hb, hbs, hcont, hM, uExt, hext, hreg, hmod⟩ := h
  exact ⟨hp0, hp1, hε'0, hL.trans hL', hb, hbs, hcont, hM, uExt, hext,
    fun ρ hρ ↦ hreg ρ (hρ.mono_eps hε'), fun η hη0 hη ρ hρ z hz ↦
      (hmod η hη0 (hη.trans hε') ρ hρ z hz).trans (mul_le_mul_of_nonneg_right hL' hη0.le)⟩

theorem HasTubeModulusHolomorphic.mono_eps {ε' : ℝ} {u : (ℕ → ℝ) → X}
    (h : HasTubeModulusHolomorphic b p ε u) (hε'0 : 0 < ε') (hε' : ε' ≤ ε) :
    HasTubeModulusHolomorphic b p ε' u :=
  let ⟨L, hL0, hL⟩ := h; ⟨L, hL0, hL.mono hε'0 hε' le_rfl⟩

theorem hasTubeModulusHolomorphicWith_const (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε)
    (hb : ∀ j, 0 ≤ b j) (hbs : Summable (fun j ↦ (b j) ^ p)) (x₀ : X) :
    HasTubeModulusHolomorphicWith b p ε 0 (fun _ ↦ x₀) :=
  ⟨hp0, hp1, hε, le_rfl, hb, hbs, continuousOn_const,
    ⟨‖x₀‖, norm_nonneg x₀, fun _ _ ↦ le_rfl⟩, fun _ ↦ x₀, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨continuousOn_const, fun _ _ _ ↦ differentiableAt_const x₀⟩,
    fun _ _ _ _ _ _ _ ↦ by simp⟩

theorem isBpeHolomorphic_const (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε)
    (hb : ∀ j, 0 ≤ b j) (hbs : Summable (fun j ↦ (b j) ^ p)) (x₀ : X) :
    IsBpeHolomorphic b p ε (fun _ ↦ x₀) :=
  (hasTubeModulusHolomorphicWith_const hp0 hp1 hε hb hbs x₀).isBpeHolomorphic

theorem IsBpeHolomorphic.add {u v : (ℕ → ℝ) → X} (hu : IsBpeHolomorphic b p ε u)
    (hv : IsBpeHolomorphic b p ε v) : IsBpeHolomorphic b p ε (fun y ↦ u y + v y) := by
  obtain ⟨hp0, hp1, hε, hb, hbs, hcu, ⟨Mu, hMu0, hMu⟩, Cu, hCu, hexu⟩ := hu
  obtain ⟨-, -, -, -, -, hcv, ⟨Mv, hMv0, hMv⟩, Cv, hCv, hexv⟩ := hv
  refine ⟨hp0, hp1, hε, hb, hbs, hcu.add hcv,
    ⟨Mu + Mv, add_nonneg hMu0 hMv0, fun y hy ↦
      (norm_add_le _ _).trans (add_le_add (hMu y hy) (hMv y hy))⟩,
    Cu + Cv, add_pos hCu hCv, fun ρ hρ ↦ ?_⟩
  obtain ⟨uExt, hextu, hcontu, hdiffu, hbndu⟩ := hexu ρ hρ
  obtain ⟨vExt, hextv, hcontv, hdiffv, hbndv⟩ := hexv ρ hρ
  exact ⟨fun z ↦ uExt z + vExt z, fun y hy ↦ by dsimp only; rw [hextu y hy, hextv y hy],
    hcontu.add hcontv, fun z hz j ↦ (hdiffu z hz j).add (hdiffv z hz j),
    fun z hz ↦ (norm_add_le _ _).trans (add_le_add (hbndu z hz) (hbndv z hz))⟩

theorem IsBpeHolomorphic.comp_continuousLinearMap {u : (ℕ → ℝ) → X}
    (hu : IsBpeHolomorphic b p ε u) (T : X →L[ℂ] Y) : IsBpeHolomorphic b p ε (fun y ↦ T (u y)) := by
  obtain ⟨hp0, hp1, hε, hb, hbs, hcu, ⟨Mu, hMu0, hMu⟩, Cu, hCu, hexu⟩ := hu
  refine ⟨hp0, hp1, hε, hb, hbs, T.continuous.comp_continuousOn hcu,
    ⟨‖T‖ * Mu, mul_nonneg (norm_nonneg T) hMu0, fun y hy ↦
      (T.le_opNorm (u y)).trans (mul_le_mul_of_nonneg_left (hMu y hy) (norm_nonneg T))⟩,
    ‖T‖ * Cu + 1, by positivity, fun ρ hρ ↦ ?_⟩
  obtain ⟨uExt, hextu, hcontu, hdiffu, hbndu⟩ := hexu ρ hρ
  refine ⟨fun z ↦ T (uExt z), fun y hy ↦ by dsimp only; rw [hextu y hy],
    T.continuous.comp_continuousOn hcontu,
    fun z hz j ↦ T.differentiableAt.comp (z j) (hdiffu z hz j), fun z hz ↦ ?_⟩
  have h1 := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbndu z hz) (norm_nonneg T))
  linarith

theorem IsBpeHolomorphic.neg {u : (ℕ → ℝ) → X} (hu : IsBpeHolomorphic b p ε u) :
    IsBpeHolomorphic b p ε (fun y ↦ -u y) :=
  hu.comp_continuousLinearMap (-ContinuousLinearMap.id ℂ X)

theorem IsBpeHolomorphic.sub {u v : (ℕ → ℝ) → X} (hu : IsBpeHolomorphic b p ε u)
    (hv : IsBpeHolomorphic b p ε v) : IsBpeHolomorphic b p ε (fun y ↦ u y - v y) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

theorem IsBpeHolomorphic.const_smul {u : (ℕ → ℝ) → X} (hu : IsBpeHolomorphic b p ε u) (c : ℂ) :
    IsBpeHolomorphic b p ε (fun y ↦ c • u y) :=
  hu.comp_continuousLinearMap (c • ContinuousLinearMap.id ℂ X)

theorem IsBpeHolomorphic.smul_const {φ : (ℕ → ℝ) → ℂ} (hφ : IsBpeHolomorphic b p ε φ) (x₀ : X) :
    IsBpeHolomorphic b p ε (fun y ↦ φ y • x₀) :=
  hφ.comp_continuousLinearMap (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) x₀)

theorem IsBpeHolomorphic.bilin (B : X →L[ℂ] Y →L[ℂ] Z) {u : (ℕ → ℝ) → X} {v : (ℕ → ℝ) → Y}
    (hu : IsBpeHolomorphic b p ε u) (hv : IsBpeHolomorphic b p ε v) :
    IsBpeHolomorphic b p ε (fun y ↦ B (u y) (v y)) := by
  obtain ⟨hp0, hp1, hε, hb, hbs, hcu, ⟨Mu, hMu0, hMu⟩, Cu, hCu, hexu⟩ := hu
  obtain ⟨-, -, -, -, -, hcv, ⟨Mv, hMv0, hMv⟩, Cv, hCv, hexv⟩ := hv
  refine ⟨hp0, hp1, hε, hb, hbs,
    B.isBoundedBilinearMap.continuous.comp_continuousOn (hcu.prodMk hcv),
    ⟨‖B‖ * Mu * Mv, by positivity, fun y hy ↦
      (B.le_opNorm₂ (u y) (v y)).trans (by gcongr; exacts [hMu y hy, hMv y hy])⟩,
    ‖B‖ * Cu * Cv + 1, by positivity, fun ρ hρ ↦ ?_⟩
  obtain ⟨uExt, hextu, hcontu, hdiffu, hbndu⟩ := hexu ρ hρ
  obtain ⟨vExt, hextv, hcontv, hdiffv, hbndv⟩ := hexv ρ hρ
  refine ⟨fun z ↦ B (uExt z) (vExt z),
    fun y hy ↦ by dsimp only; rw [hextu y hy, hextv y hy],
    B.isBoundedBilinearMap.continuous.comp_continuousOn (hcontu.prodMk hcontv),
    fun z hz j ↦ (B.isBoundedBilinearMap.differentiableAt _).comp (z j)
      ((hdiffu z hz j).prodMk (hdiffv z hz j)),
    fun z hz ↦ ?_⟩
  have h1 : ‖B (uExt z) (vExt z)‖ ≤ ‖B‖ * Cu * Cv :=
    (B.le_opNorm₂ (uExt z) (vExt z)).trans (by gcongr; exacts [hbndu z hz, hbndv z hz])
  linarith

theorem HasTubeModulusHolomorphicWith.add {Lu Lv : ℝ} {u v : (ℕ → ℝ) → X}
    (hu : HasTubeModulusHolomorphicWith b p ε Lu u)
    (hv : HasTubeModulusHolomorphicWith b p ε Lv v) :
    HasTubeModulusHolomorphicWith b p ε (Lu + Lv) (fun y ↦ u y + v y) := by
  obtain ⟨hp0, hp1, hε, hLu, hb, hbs, hcu, ⟨Mu, hMu0, hMu⟩, uExt, hextu, hregu, hmodu⟩ := hu
  obtain ⟨-, -, -, hLv, -, -, hcv, ⟨Mv, hMv0, hMv⟩, vExt, hextv, hregv, hmodv⟩ := hv
  refine ⟨hp0, hp1, hε, add_nonneg hLu hLv, hb, hbs, hcu.add hcv,
    ⟨Mu + Mv, add_nonneg hMu0 hMv0, fun y hy ↦
      (norm_add_le _ _).trans (add_le_add (hMu y hy) (hMv y hy))⟩,
    fun z ↦ uExt z + vExt z, fun y hy ↦ by dsimp only; rw [hextu y hy, hextv y hy],
    fun ρ hρ ↦ ⟨(hregu ρ hρ).1.add (hregv ρ hρ).1,
      fun z hz j ↦ ((hregu ρ hρ).2 z hz j).add ((hregv ρ hρ).2 z hz j)⟩,
    fun ε' hε'0 hε' ρ hρ z hz ↦ ?_⟩
  rw [show uExt z + vExt z - (u (paramClampRe z) + v (paramClampRe z)) =
      (uExt z - u (paramClampRe z)) + (vExt z - v (paramClampRe z)) by abel]
  exact (norm_add_le _ _).trans
    ((add_le_add (hmodu ε' hε'0 hε' ρ hρ z hz) (hmodv ε' hε'0 hε' ρ hρ z hz)).trans_eq (by ring))

theorem HasTubeModulusHolomorphicWith.comp_continuousLinearMap {L : ℝ} {u : (ℕ → ℝ) → X}
    (hu : HasTubeModulusHolomorphicWith b p ε L u) (T : X →L[ℂ] Y) :
    HasTubeModulusHolomorphicWith b p ε (‖T‖ * L) (fun y ↦ T (u y)) := by
  obtain ⟨hp0, hp1, hε, hL, hb, hbs, hcu, ⟨Mu, hMu0, hMu⟩, uExt, hextu, hregu, hmodu⟩ := hu
  refine ⟨hp0, hp1, hε, mul_nonneg (norm_nonneg T) hL, hb, hbs,
    T.continuous.comp_continuousOn hcu,
    ⟨‖T‖ * Mu, mul_nonneg (norm_nonneg T) hMu0, fun y hy ↦
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMu y hy) (norm_nonneg T))⟩,
    fun z ↦ T (uExt z), fun y hy ↦ by dsimp only; rw [hextu y hy],
    fun ρ hρ ↦ ⟨T.continuous.comp_continuousOn (hregu ρ hρ).1,
      fun z hz j ↦ T.differentiableAt.comp (z j) ((hregu ρ hρ).2 z hz j)⟩,
    fun ε' hε'0 hε' ρ hρ z hz ↦ ?_⟩
  rw [← map_sub, mul_assoc]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hmodu ε' hε'0 hε' ρ hρ z hz) (norm_nonneg T))

end BpeClosure

/-! ### Affine-parametric Banach series -/

/-- **Affine-parametric Banach series (tube-modulus form)**: if $X$ is a complex Banach space,
$\|T_j\| \le b_j$, and $\sum_j b_j^p < \infty$ ($0 < p < 1$), then for every $\varepsilon > 0$
the affine series $u(y) = T_0 + \sum_{j=0}^\infty y_j T_j$ satisfies
`Analysis.HasTubeModulusHolomorphicWith` with $L = 1$, extended by
$z \mapsto T_0 + \sum_{j=0}^\infty z_j T_j$. -/
theorem hasTubeModulusHolomorphicWith_affine_tsum {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {b : ℕ → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hb : ∀ j, 0 ≤ b j) (hbs : Summable (fun j ↦ (b j) ^ p))
    (T₀ : X) {T : ℕ → X} (hT : ∀ j, ‖T j‖ ≤ b j) {ε : ℝ} (hε : 0 < ε) :
    HasTubeModulusHolomorphicWith b p ε 1 (fun y : ℕ → ℝ ↦ T₀ + ∑' j, (y j : ℂ) • T j) ∧
      ∀ {ε' : ℝ} {ρ : ℕ → ℝ}, IsBpeAdmissible b ε' ρ →
        ∀ z ∈ Complex.polyTubeNhd ρ,
          ‖(T₀ + ∑' j, z j • T j) - (T₀ + ∑' j, (paramClampRe z j : ℂ) • T j)‖ ≤ ε' := by
  have hb_sum : Summable b := summable_of_summable_rpow hp0 hp1 hb hbs
  have hterm_cube : ∀ y ∈ paramCube, ∀ j, ‖(y j : ℂ) • T j‖ ≤ b j := fun y hy j ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (abs_le_one_of_mem_paramCube hy j) (hT j) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hcont_cube : ContinuousOn (fun y : ℕ → ℝ ↦ T₀ + ∑' j, (y j : ℂ) • T j) paramCube :=
    continuousOn_const.add <| continuousOn_tsum
      (fun j ↦ ((Complex.continuous_ofReal.comp (continuous_apply j)).smul
        continuous_const).continuousOn)
      hb_sum fun j y hy ↦ hterm_cube y hy j
  have hsum_cube : ∀ y ∈ paramCube, Summable (fun j : ℕ ↦ (y j : ℂ) • T j) :=
    fun y hy ↦ Summable.of_norm_bounded hb_sum (hterm_cube y hy)
  have hterm_tube : ∀ {ρ : ℕ → ℝ}, (∀ j, 1 < ρ j) → ∀ z ∈ Complex.polyTubeNhd ρ, ∀ j,
      ‖z j • T j‖ ≤ b j + (ρ j - 1) * b j := fun {ρ} hρ1 z hz j ↦ by
    have hj := (norm_sub_paramClampRe_lt hz j).le
    have hclamp : ‖(paramClampRe z j : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le_one_of_mem_paramCube (paramClampRe_mem_paramCube z) j
    have htri : ‖z j‖ ≤ ‖(paramClampRe z j : ℂ)‖ + ‖z j - (paramClampRe z j : ℂ)‖ := by
      simpa only [add_sub_cancel] using
        norm_add_le (paramClampRe z j : ℂ) (z j - (paramClampRe z j : ℂ))
    have hzj : ‖z j‖ ≤ 1 + (ρ j - 1) := htri.trans (add_le_add hclamp hj)
    rw [norm_smul]
    exact (mul_le_mul hzj (hT j) (norm_nonneg _) (by linarith [hρ1 j])).trans_eq (by ring)
  have hsum_tube : ∀ {η : ℝ} {ρ : ℕ → ℝ}, IsBpeAdmissible b η ρ →
      ∀ z ∈ Complex.polyTubeNhd ρ, Summable (fun j : ℕ ↦ z j • T j) :=
    fun hρ z hz ↦ Summable.of_norm_bounded (hb_sum.add hρ.2.1) (hterm_tube hρ.1 z hz)
  have htube_bound : ∀ {ε' : ℝ} {ρ : ℕ → ℝ}, IsBpeAdmissible b ε' ρ →
      ∀ z ∈ Complex.polyTubeNhd ρ,
        ‖(T₀ + ∑' j, z j • T j) - (T₀ + ∑' j, (paramClampRe z j : ℂ) • T j)‖ ≤ ε' := by
    intro ε' ρ hρ z hz
    rw [add_sub_add_left_eq_sub,
      ← (hsum_tube hρ z hz).tsum_sub (hsum_cube _ (paramClampRe_mem_paramCube z))]
    refine (tsum_of_norm_bounded hρ.2.1.hasSum fun j ↦ ?_).trans hρ.2.2
    rw [← sub_smul, norm_smul]
    exact mul_le_mul (norm_sub_paramClampRe_lt hz j).le (hT j) (norm_nonneg _)
      (sub_pos.mpr (hρ.1 j)).le
  refine ⟨⟨hp0, hp1, hε, zero_le_one, hb, hbs, hcont_cube,
    ⟨‖T₀‖ + ∑' j, b j, add_nonneg (norm_nonneg _) (tsum_nonneg hb), fun y hy ↦
      (norm_add_le _ _).trans
        (add_le_add le_rfl (tsum_of_norm_bounded hb_sum.hasSum (hterm_cube y hy)))⟩,
    fun z ↦ T₀ + ∑' j, z j • T j, fun _ _ ↦ rfl, fun ρ hρ ↦ ⟨?_, ?_⟩,
    fun ε' _ _ ρ hρ z hz ↦ by simpa using htube_bound hρ z hz⟩,
    fun hρ z hz ↦ htube_bound hρ z hz⟩
  · exact continuousOn_const.add <|
      continuousOn_tsum (fun j ↦ ((continuous_apply j).smul continuous_const).continuousOn)
        (hb_sum.add hρ.2.1) fun j z hz ↦
          hterm_tube hρ.1 z (Complex.polyBernsteinEllipse_subset_polyTubeNhd hρ.1 hz) j
  · intro z hz j₀
    have hsz := hsum_tube hρ z hz
    have haff : (fun ζ : ℂ ↦ T₀ + ∑' j, (Function.update z j₀ ζ j) • T j) =
        fun ζ : ℂ ↦ (T₀ + ∑' j, (if j = j₀ then (0 : X) else z j • T j)) + ζ • T j₀ := by
      ext ζ
      have hsupd : Summable (fun j : ℕ ↦ (Function.update z j₀ ζ j) • T j) := by
        refine (summable_congr_atTop ?_).mpr hsz
        filter_upwards [eventually_gt_atTop j₀] with j hj using by rw [Function.update_of_ne hj.ne']
      rw [hsupd.tsum_eq_add_tsum_ite j₀, Function.update_self]
      have hcongr : (fun j : ℕ ↦ if j = j₀ then (0 : X) else (Function.update z j₀ ζ j) • T j) =
          fun j : ℕ ↦ if j = j₀ then (0 : X) else z j • T j := by
        ext j; rcases eq_or_ne j j₀ with rfl | h
        · simp
        · simp [h]
      rw [hcongr]; abel
    rw [haff]; exact (differentiableAt_const _).add (differentiableAt_id.smul_const (T j₀))

/-- **Affine-parametric Banach series (`IsBpeHolomorphic` form)**: for $b_j = \|T_j\|$ in
$\ell^p(\mathbb{N})$ ($0 < p < 1$) and every $\varepsilon > 0$,
$y \mapsto T_0 + \sum_{j=0}^\infty y_j T_j$ is $(b, p, \varepsilon)$-holomorphic. -/
theorem isBpeHolomorphic_affine_tsum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T₀ : X) (T : ℕ → X)
    (hbs : Summable (fun j ↦ ‖T j‖ ^ p)) {ε : ℝ} (hε : 0 < ε) :
    IsBpeHolomorphic (fun j ↦ ‖T j‖) p ε (fun y : ℕ → ℝ ↦ T₀ + ∑' j, (y j : ℂ) • T j) :=
  (hasTubeModulusHolomorphicWith_affine_tsum hp0 hp1 (fun j ↦ norm_nonneg (T j)) hbs T₀
    (fun _ ↦ le_rfl) hε).1.isBpeHolomorphic

/-! ### Holomorphic principal square root on the right half-plane -/

private lemma re_exp_half_log_nonneg {w : ℂ} (hw : 0 < w.re) :
    0 ≤ (Complex.exp (Complex.log w / 2)).re := by
  have habs_arg : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  set a : ℝ := Real.log ‖w‖ / 2
  set θ : ℝ := w.arg / 2
  have hlog : Complex.log w / 2 = (a : ℂ) + (θ : ℂ) * Complex.I := by
    dsimp [a, θ]; rw [Complex.log]; push_cast; ring
  rw [hlog, Complex.exp_add_mul_I]
  have h1 : Complex.exp (a : ℂ) = (Real.exp a : ℂ) := (Complex.ofReal_exp a).symm
  have h2 : Complex.cos (θ : ℂ) = (Real.cos θ : ℂ) := (Complex.ofReal_cos θ).symm
  have h3 : Complex.sin (θ : ℂ) = (Real.sin θ : ℂ) := (Complex.ofReal_sin θ).symm
  rw [h1, h2, h3]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  rw [abs_lt] at habs_arg; dsimp [θ]; exact ⟨by linarith, by linarith⟩

/-- **Holomorphic principal square root on the right half-plane**: if $f$ is tube-modulus
holomorphic with constant $L \ge 0$ and satisfies $\mathrm{Im}\,f(y) = 0$ and
$\mathrm{Re}\,f(y) \ge c_0 > 0$ on `Analysis.paramCube`, then $y \mapsto \sqrt{\mathrm{Re}\,f(y)}$
is tube-modulus holomorphic on $\varepsilon' = \min(\varepsilon, c_0 / (2(L + 1)))$ with Lipschitz
constant $L / \sqrt{c_0}$. -/
theorem HasTubeModulusHolomorphicWith.sqrt_re {b : ℕ → ℝ} {p ε L c₀ : ℝ} {f : (ℕ → ℝ) → ℂ}
    (hf : HasTubeModulusHolomorphicWith b p ε L f) (hc₀ : 0 < c₀)
    (hf_pos : ∀ y ∈ paramCube, (f y).im = 0 ∧ c₀ ≤ (f y).re) :
    HasTubeModulusHolomorphicWith b p (min ε (c₀ / (2 * (L + 1)))) (L / Real.sqrt c₀)
      (fun y ↦ (Real.sqrt (f y).re : ℂ)) := by
  obtain ⟨hp0, hp1, hε, hL, hb, hbs, hcf, ⟨Mf, hMf0, hMf⟩, fExt, hextf, hregf, hmodf⟩ := hf
  set ε' : ℝ := min ε (c₀ / (2 * (L + 1)))
  have hε'_pos : 0 < ε' := lt_min hε (div_pos hc₀ (by positivity))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hLε' : L * ε' ≤ c₀ / 2 := by
    have h1 : ε' ≤ c₀ / (2 * (L + 1)) := min_le_right _ _
    have hL1 : 0 < L + 1 := by linarith
    calc L * ε' ≤ L * (c₀ / (2 * (L + 1))) := mul_le_mul_of_nonneg_left h1 hL
      _ ≤ (L + 1) * (c₀ / (2 * (L + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc₀.le (by positivity))
      _ = c₀ / 2 := by field_simp [hL1.ne']
  have hre_tube : ∀ {η : ℝ} {ρ : ℕ → ℝ}, 0 < η → η ≤ ε' → IsBpeAdmissible b η ρ →
      ∀ z ∈ Complex.polyTubeNhd ρ, c₀ / 2 ≤ (fExt z).re := by
    intro η ρ hη0 hη ρ_adm z hz
    have hmod := hmodf η hη0 (hη.trans hε'_le) ρ ρ_adm z hz
    have hy := hf_pos (paramClampRe z) (paramClampRe_mem_paramCube z)
    have hre_le : |(fExt z).re - (f (paramClampRe z)).re| ≤ ‖fExt z - f (paramClampRe z)‖ := by
      simpa using Complex.abs_re_le_norm (fExt z - f (paramClampRe z))
    have hle := hre_le.trans (hmod.trans ((mul_le_mul_of_nonneg_left hη hL).trans hLε'))
    rw [abs_le] at hle; linarith [hy.2]
  let g : (ℕ → ℝ) → ℂ := fun y ↦ (Real.sqrt (f y).re : ℂ)
  let gExt : (ℕ → ℂ) → ℂ := fun z ↦ Complex.exp (Complex.log (fExt z) / 2)
  have hcg : ContinuousOn g paramCube :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn (Complex.continuous_re.comp_continuousOn hcf))
  have hMg : ∀ y ∈ paramCube, ‖g y‖ ≤ Real.sqrt Mf := fun y hy ↦ by
    dsimp [g]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm (f y)).trans (hMf y hy))
  refine ⟨hp0, hp1, hε'_pos, div_nonneg hL (Real.sqrt_nonneg c₀), hb, hbs, hcg,
    ⟨Real.sqrt Mf, Real.sqrt_nonneg Mf, hMg⟩, gExt, fun y hy ↦ ?_, fun ρ hρ ↦ ⟨?_, ?_⟩,
    fun η hη0 hη ρ hρ z hz ↦ ?_⟩
  · dsimp [gExt, g]
    obtain ⟨him, hre⟩ := hf_pos y hy
    have hfy : f y = ((f y).re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hpos_y : 0 < (f y).re := hc₀.trans_le hre
    rw [hextf y hy, hfy, ← Complex.ofReal_log hpos_y.le]
    have hdiv : ((Real.log (f y).re : ℂ) / 2) = ((Real.log (f y).re / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hdiv, ← Complex.ofReal_exp, Complex.ofReal_re]
    congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos_y]; ring_nf
  · have hcf_poly := (hregf ρ (hρ.mono_eps hε'_le)).1
    refine Continuous.comp_continuousOn Complex.continuous_exp
      ((hcf_poly.clog fun z hz ↦ ?_).div_const 2)
    have hzt := Complex.polyBernsteinEllipse_subset_polyTubeNhd hρ.1 hz
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hre_tube hε'_pos le_rfl hρ z hzt]))
  · intro z hz j
    have hdf := (hregf ρ (hρ.mono_eps hε'_le)).2 z hz j
    have hslit : fExt z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hre_tube hε'_pos le_rfl hρ z hz]))
    have hupd : fExt (Function.update z j (z j)) = fExt z := by simp
    exact (((Complex.differentiableAt_log (hupd ▸ hslit)).comp (z j) hdf).div_const 2).cexp
  · set y : ℕ → ℝ := paramClampRe z
    obtain ⟨him_y, hre_y⟩ := hf_pos y (paramClampRe_mem_paramCube z)
    have hre_z : 0 < (fExt z).re := by linarith [hre_tube hη0 hη hρ z hz]
    have hfz_ne : fExt z ≠ 0 := fun h0 ↦ by simp [h0] at hre_z
    have hgz_sq : gExt z ^ 2 = fExt z := by
      dsimp [gExt]; rw [← Complex.exp_nat_mul]
      have hmul : (2 : ℕ) * (Complex.log (fExt z) / 2) = Complex.log (fExt z) := by push_cast; ring
      rw [hmul, Complex.exp_log hfz_ne]
    have hgy_sq : g y ^ 2 = f y := by
      dsimp [g]; rw [← Complex.ofReal_pow, Real.sq_sqrt (hc₀.le.trans hre_y)]
      exact Complex.ext (by simp) (by simp [him_y])
    have hprod : (gExt z - g y) * (gExt z + g y) = fExt z - f y := by
      linear_combination hgz_sq - hgy_sq
    have hsum_norm : Real.sqrt c₀ ≤ ‖gExt z + g y‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [g, Complex.add_re, Complex.ofReal_re]
      linarith [re_exp_half_log_nonneg hre_z, Real.sqrt_le_sqrt hre_y]
    have hsqrt_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
    have hsum_pos : 0 < ‖gExt z + g y‖ := hsqrt_pos.trans_le hsum_norm
    have hnorm_prod : ‖gExt z - g y‖ * ‖gExt z + g y‖ = ‖fExt z - f y‖ := by
      rw [← norm_mul, hprod]
    calc ‖gExt z - g y‖
        = ‖fExt z - f y‖ / ‖gExt z + g y‖ := (eq_div_iff hsum_pos.ne').mpr hnorm_prod
      _ ≤ (L * η) / Real.sqrt c₀ := div_le_div₀ (mul_nonneg hL hη0.le)
          (hmodf η hη0 (hη.trans hε'_le) ρ hρ z hz) hsqrt_pos hsum_norm
      _ = (L / Real.sqrt c₀) * η := by ring

/-! ### Dimension-independent Banach-algebra and CLM Neumann-series inversion -/

/-- Explicit $V$-independent admissibility radius
$\min(\varepsilon_1, \frac{1}{2 M_0 (L_A + 1)})$ for Neumann-series operator inversion. -/
@[expose] noncomputable def neumannRadius (M₀ L_A ε₁ : ℝ) : ℝ :=
  min ε₁ (1 / (2 * M₀ * (L_A + 1)))

theorem neumannRadius_def (M₀ L_A ε₁ : ℝ) :
    neumannRadius M₀ L_A ε₁ = min ε₁ (1 / (2 * M₀ * (L_A + 1))) := rfl

theorem neumannRadius_pos {M₀ L_A ε₁ : ℝ} (hM₀ : 0 < M₀) (hLA : 0 ≤ L_A) (hε₁ : 0 < ε₁) :
    0 < neumannRadius M₀ L_A ε₁ :=
  lt_min hε₁ (div_pos zero_lt_one (by positivity))

/-- **Banach-algebra Neumann-series inversion**: in any complete complex normed algebra $R$, if
$A \colon \mathbb{R}^{\mathbb{N}} \to R$ is tube-modulus holomorphic with constant $L_A$ and
$A(y) \in R^\times$ with $\|A(y)^{-1}\| \le M_0$ ($M_0 > 0$) on `Analysis.paramCube`, then
$y \mapsto \mathrm{Ring.inverse}(A(y))$ is tube-modulus holomorphic on
`Analysis.neumannRadius M₀ L_A ε₁` with Lipschitz constant $2 M_0^2 L_A$. -/
theorem HasTubeModulusHolomorphicWith.ringInverse {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {b : ℕ → ℝ} {p ε₁ L_A M₀ : ℝ} {A : (ℕ → ℝ) → R}
    (hA : HasTubeModulusHolomorphicWith b p ε₁ L_A A) (hM₀ : 0 < M₀)
    (hA_inv : ∀ y ∈ paramCube, ∃ u : Rˣ, (u : R) = A y ∧ ‖(↑u⁻¹ : R)‖ ≤ M₀) :
    HasTubeModulusHolomorphicWith b p (neumannRadius M₀ L_A ε₁) (2 * M₀ ^ 2 * L_A)
      (fun y ↦ Ring.inverse (A y)) := by
  obtain ⟨hp0, hp1, hε₁, hLA, hb, hbs, hcA, -, AExt, hextA, hregA, hmodA⟩ := hA
  set ε_A : ℝ := neumannRadius M₀ L_A ε₁
  have hεA_pos : 0 < ε_A := neumannRadius_pos hM₀ hLA hε₁
  have hεA_le : ε_A ≤ ε₁ := min_le_left _ _
  have hM_LA : M₀ * L_A * ε_A ≤ 1 / 2 := by
    have h1 : ε_A ≤ 1 / (2 * M₀ * (L_A + 1)) := min_le_right _ _
    calc M₀ * L_A * ε_A
        ≤ M₀ * L_A * (1 / (2 * M₀ * (L_A + 1))) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hM₀.le hLA)
      _ ≤ M₀ * (L_A + 1) * (1 / (2 * M₀ * (L_A + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [hM₀.ne', (show L_A + 1 ≠ 0 by linarith)]
  have hcont_cube : ContinuousOn (fun y ↦ Ring.inverse (A y)) paramCube := fun y hy ↦ by
    obtain ⟨u, hu, -⟩ := hA_inv y hy
    exact (hu ▸ NormedRing.inverse_continuousAt u).comp_continuousWithinAt (hcA y hy)
  have hbnd_cube : ∀ y ∈ paramCube, ‖Ring.inverse (A y)‖ ≤ M₀ := fun y hy ↦ by
    obtain ⟨u, hu, hnorm⟩ := hA_inv y hy; simpa [← hu, Ring.inverse_unit] using hnorm
  have hpert : ∀ {η : ℝ} {ρ : ℕ → ℝ}, 0 < η → η ≤ ε_A → IsBpeAdmissible b η ρ →
      ∀ z ∈ Complex.polyTubeNhd ρ, IsUnit (AExt z) ∧
        ‖Ring.inverse (AExt z) - Ring.inverse (A (paramClampRe z))‖ ≤ (2 * M₀ ^ 2 * L_A) * η := by
    intro η ρ hη0 hη hρ z hz
    set y : ℕ → ℝ := paramClampRe z
    obtain ⟨u, hu, hu_norm⟩ := hA_inv y (paramClampRe_mem_paramCube z)
    set t : R := AExt z - A y
    have ht : ‖t‖ ≤ L_A * η := hmodA η hη0 (hη.trans hεA_le) ρ hρ z hz
    set q : R := -(↑u⁻¹ : R) * t
    have hq_le : ‖q‖ ≤ M₀ * (L_A * η) := by
      dsimp [q]; rw [neg_mul, norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul hu_norm ht (norm_nonneg _) hM₀.le)
    have hq_half : ‖q‖ ≤ 1 / 2 := hq_le.trans <|
      (by ring : M₀ * (L_A * η) = M₀ * L_A * η).trans_le <|
        (mul_le_mul_of_nonneg_left hη (mul_nonneg hM₀.le hLA)).trans hM_LA
    have hq_lt1 : ‖q‖ < 1 := by linarith
    let w : Rˣ := u * Units.oneSub q hq_lt1
    have hw_val : (w : R) = AExt z := by
      change (u : R) * (Units.oneSub q hq_lt1 : R) = AExt z
      rw [Units.val_oneSub]; dsimp [q, t]
      rw [neg_mul, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu,
        add_sub_cancel]
    refine ⟨hw_val ▸ w.isUnit, ?_⟩
    have hinv_w : Ring.inverse (AExt z) = Ring.inverse (1 - q) * (↑u⁻¹ : R) := by
      rw [← hw_val, Ring.inverse_unit, mul_inv_rev, Units.val_mul,
        NormedRing.inverse_one_sub q hq_lt1]
    have hinv_y : Ring.inverse (A y) = (↑u⁻¹ : R) := by rw [← hu, Ring.inverse_unit]
    have hq_sum : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_norm_lt_one hq_lt1
    have htail : Ring.inverse (1 - q) - 1 = ∑' n : ℕ, q ^ (n + 1) := by
      rw [NormedRing.inverse_one_sub q hq_lt1]
      change (∑' n : ℕ, q ^ n) - 1 = ∑' n : ℕ, q ^ (n + 1)
      rw [← hq_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, add_sub_cancel_left]
    have hgeom_tail := (hasSum_geometric_of_lt_one (norm_nonneg q) hq_lt1).mul_left ‖q‖
    have htail_norm : ‖∑' n : ℕ, q ^ (n + 1)‖ ≤ 2 * ‖q‖ := by
      have h1 := tsum_of_norm_bounded (f := fun n : ℕ ↦ q ^ (n + 1)) hgeom_tail fun n ↦ by
        simpa [pow_succ'] using norm_pow_le' q (Nat.succ_pos n)
      have h2 : (1 - ‖q‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg q)).trans_eq (mul_comm _ _))
    rw [hinv_w, hinv_y, ← sub_one_mul, htail]
    calc ‖(∑' n : ℕ, q ^ (n + 1)) * (↑u⁻¹ : R)‖
        ≤ (2 * ‖q‖) * M₀ := (norm_mul_le _ _).trans
            (mul_le_mul htail_norm hu_norm (norm_nonneg _) (by positivity))
      _ ≤ (2 * (M₀ * (L_A * η))) * M₀ := by gcongr
      _ = (2 * M₀ ^ 2 * L_A) * η := by ring
  refine ⟨hp0, hp1, hεA_pos, by positivity, hb, hbs, hcont_cube,
    ⟨M₀, hM₀.le, hbnd_cube⟩, fun z ↦ Ring.inverse (AExt z),
    fun y hy ↦ by dsimp only; rw [hextA y hy], fun ρ hρ ↦ ⟨?_, ?_⟩,
    fun η hη0 hη ρ hρ z hz ↦ (hpert hη0 hη hρ z hz).2⟩
  · have hc_ext := (hregA ρ (hρ.mono_eps hεA_le)).1
    intro z hz
    obtain ⟨u, hu⟩ := (hpert hεA_pos le_rfl hρ z
      (Complex.polyBernsteinEllipse_subset_polyTubeNhd hρ.1 hz)).1
    exact (hu ▸ NormedRing.inverse_continuousAt u).comp_continuousWithinAt (hc_ext z hz)
  · intro z hz j
    have hu := (hpert hεA_pos le_rfl hρ z hz).1
    have hupd : AExt (Function.update z j (z j)) = AExt z := by simp
    exact ((hregA ρ (hρ.mono_eps hεA_le)).2 z hz j).inverse (hupd ▸ hu)

/-- **Dimension-independent Banach operator-equation holomorphy**: if $V$ is a complex Banach
space, $A \colon \mathbb{R}^{\mathbb{N}} \to \mathcal{L}(V, V)$ is tube-modulus holomorphic with
constant $L_A$ and radius $\varepsilon_1$ and uniformly invertible on `Analysis.paramCube` with
$\|A(y)^{-1}\| \le M_0$ ($M_0 > 0$), and $\ell \colon \mathbb{R}^{\mathbb{N}} \to V$ is
$(b, p, \varepsilon_2)$-holomorphic, then on the $V$-independent budget
$\varepsilon' = \min(\min(\varepsilon_1, \varepsilon_2), \frac{1}{2 M_0 (L_A + 1)}) > 0$, any map
$u \colon \mathbb{R}^{\mathbb{N}} \to V$ solving $A(y) u(y) = \ell(y)$ on `Analysis.paramCube` is
$(b, p, \varepsilon')$-holomorphic. -/
theorem HasTubeModulusHolomorphicWith.isBpeHolomorphic_clm_solve {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {b : ℕ → ℝ} {p ε₁ ε₂ L_A M₀ : ℝ} {A : (ℕ → ℝ) → V →L[ℂ] V} {ℓ u : (ℕ → ℝ) → V}
    (hA : HasTubeModulusHolomorphicWith b p ε₁ L_A A) (hM₀ : 0 < M₀)
    (hA_inv : ∀ y ∈ paramCube, ∃ e : V ≃L[ℂ] V,
      e.toContinuousLinearMap = A y ∧ ‖(e.symm : V →L[ℂ] V)‖ ≤ M₀)
    (hℓ : IsBpeHolomorphic b p ε₂ ℓ) (hu_eq : ∀ y ∈ paramCube, A y (u y) = ℓ y) :
    IsBpeHolomorphic b p (min (min ε₁ ε₂) (1 / (2 * M₀ * (L_A + 1)))) u := by
  have hA_units : ∀ y ∈ paramCube, ∃ w : (V →L[ℂ] V)ˣ,
      (w : V →L[ℂ] V) = A y ∧ ‖(↑w⁻¹ : V →L[ℂ] V)‖ ≤ M₀ := fun y hy ↦ by
    obtain ⟨e, he, hnorm⟩ := hA_inv y hy
    exact ⟨⟨A y, (e.symm : V →L[ℂ] V),
      by rw [← he]; ext x; exact e.apply_symm_apply x,
      by rw [← he]; ext x; exact e.symm_apply_apply x⟩, rfl, hnorm⟩
  have hA_inv_tube := hA.ringInverse hM₀ hA_units
  set ε' : ℝ := min (min ε₁ ε₂) (1 / (2 * M₀ * (L_A + 1)))
  have hLA : 0 ≤ L_A := hA.2.2.2.1
  have hε'_pos : 0 < ε' := lt_min (lt_min hA.2.2.1 hℓ.2.2.1) (div_pos zero_lt_one (by positivity))
  have hInv_bpe := hA_inv_tube.isBpeHolomorphic.mono_eps hε'_pos
    (min_le_min (min_le_left _ _) le_rfl)
  have hℓ_bpe := hℓ.mono_eps hε'_pos ((min_le_left _ _).trans (min_le_right _ _))
  refine (IsBpeHolomorphic.bilin (ContinuousLinearMap.id ℂ (V →L[ℂ] V)) hInv_bpe hℓ_bpe).congr
    fun y hy ↦ ?_
  obtain ⟨w, hw, -⟩ := hA_units y hy
  simp only [ContinuousLinearMap.id_apply, ← hu_eq y hy, ← hw, Ring.inverse_unit]
  exact ContinuousLinearMap.ext_iff.mp (w.inv_mul : (↑w⁻¹ : V →L[ℂ] V) * (w : V →L[ℂ] V) = 1) (u y)

/-! ### Real and imaginary part Euclidean splitting -/

private lemma hasDerivAt_star_comp_star {φ : ℂ → ℂ} {ζ₀ d : ℂ}
    (hφ : HasDerivAt φ d (star ζ₀)) :
    HasDerivAt (fun ζ : ℂ ↦ star (φ (star ζ))) (star d) ζ₀ := by
  rw [hasDerivAt_iff_tendsto] at hφ ⊢
  refine (hφ.comp (continuous_star.tendsto ζ₀)).congr fun ζ ↦ ?_
  dsimp only [Function.comp_apply]
  have h1 : ‖star ζ - star ζ₀‖ = ‖ζ - ζ₀‖ := by rw [← star_sub, norm_star]
  have h2 : ‖φ (star ζ) - φ (star ζ₀) - (star ζ - star ζ₀) • d‖ =
      ‖star (φ (star ζ)) - star (φ (star ζ₀)) - (ζ - ζ₀) • star d‖ := by
    rw [← norm_star (φ (star ζ) - φ (star ζ₀) - (star ζ - star ζ₀) • d)]
    congr 1; simp only [smul_eq_mul, star_sub, star_mul, star_star]; ring
  rw [h1, h2]

/-- If $\varphi \colon \mathbb{R}^{\mathbb{N}} \to \mathbb{C}$ is $(b, p, \varepsilon)$-holomorphic,
then $y \mapsto \overline{\varphi(y)}$ is $(b, p, \varepsilon)$-holomorphic. -/
theorem IsBpeHolomorphic.star_val {b : ℕ → ℝ} {p ε : ℝ} {φ : (ℕ → ℝ) → ℂ}
    (hφ : IsBpeHolomorphic b p ε φ) : IsBpeHolomorphic b p ε (fun y ↦ star (φ y)) := by
  obtain ⟨hp0, hp1, hε, hb, hbs, hcφ, ⟨M, hM0, hM⟩, C_ε, hC, hex⟩ := hφ
  have hstar_cont : Continuous (fun z : ℕ → ℂ ↦ fun i : ℕ ↦ star (z i)) :=
    continuous_pi fun i ↦ continuous_star.comp (continuous_apply i)
  refine ⟨hp0, hp1, hε, hb, hbs, continuous_star.comp_continuousOn hcφ,
    ⟨M, hM0, fun y hy ↦ (norm_star (φ y)).trans_le (hM y hy)⟩, C_ε, hC, fun ρ hρ ↦ ?_⟩
  obtain ⟨φExt, hext, hc, hd, hbnd⟩ := hex ρ hρ
  refine ⟨fun z ↦ star (φExt (fun i ↦ star (z i))),
    fun y hy ↦ by
      have hst : (fun i : ℕ ↦ star (y i : ℂ)) = fun i : ℕ ↦ (y i : ℂ) := by ext i; simp
      dsimp only; rw [hst, hext y hy],
    continuous_star.comp_continuousOn (hc.comp hstar_cont.continuousOn fun _ hz ↦
      Complex.star_comp_mem_polyBernsteinEllipse_iff.mpr hz),
    fun z hz j ↦ ?_,
    fun z hz ↦ (norm_star _).trans_le
      (hbnd _ (Complex.star_comp_mem_polyBernsteinEllipse_iff.mpr hz))⟩
  have hupd : ∀ ζ : ℂ, (fun i ↦ star (Function.update z j ζ i)) =
      Function.update (fun i ↦ star (z i)) j (star ζ) := fun ζ ↦ by
    ext i; rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  dsimp only; simp_rw [hupd]
  exact (hasDerivAt_star_comp_star
    (hd _ (Complex.star_comp_mem_polyTubeNhd_iff.mpr hz) j).hasDerivAt).differentiableAt

theorem IsBpeHolomorphic.ofReal_re {b : ℕ → ℝ} {p ε : ℝ} {φ : (ℕ → ℝ) → ℂ}
    (hφ : IsBpeHolomorphic b p ε φ) : IsBpeHolomorphic b p ε (fun y ↦ ((φ y).re : ℂ)) := by
  refine ((hφ.add hφ.star_val).const_smul ((2 : ℂ)⁻¹)).congr fun y _ ↦ ?_
  dsimp only; apply Complex.ext <;> simp; ring

theorem IsBpeHolomorphic.ofReal_im {b : ℕ → ℝ} {p ε : ℝ} {φ : (ℕ → ℝ) → ℂ}
    (hφ : IsBpeHolomorphic b p ε φ) : IsBpeHolomorphic b p ε (fun y ↦ ((φ y).im : ℂ)) := by
  refine ((hφ.sub hφ.star_val).const_smul ((2 * Complex.I)⁻¹)).congr fun y _ ↦ ?_
  dsimp only; rw [Complex.star_def, Complex.sub_conj, smul_eq_mul, inv_mul_eq_div]
  field_simp [Complex.I_ne_zero]; push_cast; ring

theorem isBpeHolomorphic_finset_sum {ι : Type*} {b : ℕ → ℝ} {p ε : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε)
    (hb : ∀ j, 0 ≤ b j) (hbs : Summable (fun j ↦ (b j) ^ p)) (s : Finset ι)
    {g : ι → (ℕ → ℝ) → X} (hg : ∀ i ∈ s, IsBpeHolomorphic b p ε (g i)) :
    IsBpeHolomorphic b p ε (fun y ↦ ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBpeHolomorphic_const hp0 hp1 hε hb hbs (0 : X)
  | @insert a s ha ih =>
    have h1 := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact h1.congr fun y _ ↦ (Finset.sum_insert (f := fun i ↦ g i y) ha).symm

/-- Real and imaginary part embedding $\mathbb{C}^L \to \mathbb{C}^{2L}$ sending $v$ to
$(\mathrm{Re}\,v_0, \dots, \mathrm{Re}\,v_{L-1}, \mathrm{Im}\,v_0, \dots, \mathrm{Im}\,v_{L-1})$. -/
@[expose] noncomputable def euclideanReImSplit (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) :
    EuclideanSpace ℂ (Fin (2 * L)) :=
  WithLp.toLp 2 fun k : Fin (2 * L) ↦
    if hk : (k : ℕ) < L then (((v ⟨k, hk⟩).re : ℝ) : ℂ)
    else (((v ⟨(k : ℕ) - L, by omega⟩).im : ℝ) : ℂ)

theorem euclideanReImSplit_def (L : ℕ) (v : EuclideanSpace ℂ (Fin L)) :
    euclideanReImSplit L v =
      WithLp.toLp 2 fun k : Fin (2 * L) ↦
        if hk : (k : ℕ) < L then (((v ⟨k, hk⟩).re : ℝ) : ℂ)
        else (((v ⟨(k : ℕ) - L, by omega⟩).im : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem euclideanReImSplit_apply_lt {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) {k : Fin (2 * L)}
    (hk : (k : ℕ) < L) : (euclideanReImSplit L v) k = (((v ⟨k, hk⟩).re : ℝ) : ℂ) := by
  simp [euclideanReImSplit, hk]

@[simp, grind =]
theorem euclideanReImSplit_apply_ge {L : ℕ} (v : EuclideanSpace ℂ (Fin L)) {k : Fin (2 * L)}
    (hk : L ≤ (k : ℕ)) :
    (euclideanReImSplit L v) k = (((v ⟨(k : ℕ) - L, by omega⟩).im : ℝ) : ℂ) := by
  simp [euclideanReImSplit, Nat.not_lt.mpr hk]

/-- **Real-imaginary Euclidean splitting preserves $(b, p, \varepsilon)$-holomorphy**: if
$f \colon \mathbb{R}^{\mathbb{N}} \to \mathbb{C}^L$ is $(b, p, \varepsilon)$-holomorphic, then its
real-imaginary split map into $\mathbb{C}^{2L}$ is also $(b, p, \varepsilon)$-holomorphic. -/
theorem isBpeHolomorphic_re_im {L : ℕ} {b : ℕ → ℝ} {p ε : ℝ}
    {f : (ℕ → ℝ) → EuclideanSpace ℂ (Fin L)} (hf : IsBpeHolomorphic b p ε f) :
    IsBpeHolomorphic b p ε (fun y ↦ euclideanReImSplit L (f y)) := by
  have ⟨hp0, hp1, hε, hb, hbs, _⟩ := hf
  have hcoord : ∀ k : Fin (2 * L),
      IsBpeHolomorphic b p ε (fun y ↦ (euclideanReImSplit L (f y)) k) := fun k ↦ by
    by_cases hk : (k : ℕ) < L
    · have hproj := hf.comp_continuousLinearMap (EuclideanSpace.proj (⟨k, hk⟩ : Fin L))
      exact hproj.ofReal_re.congr fun y _ ↦ (euclideanReImSplit_apply_lt (f y) hk).symm
    · have hproj := hf.comp_continuousLinearMap
        (EuclideanSpace.proj (⟨(k : ℕ) - L, by omega⟩ : Fin L))
      exact hproj.ofReal_im.congr fun y _ ↦
        (euclideanReImSplit_apply_ge (f y) (Nat.not_lt.mp hk)).symm
  have hsum := isBpeHolomorphic_finset_sum hp0 hp1 hε hb hbs Finset.univ
    (g := fun k y ↦ (euclideanReImSplit L (f y) k) • EuclideanSpace.single k (1 : ℂ))
    fun k _ ↦ (hcoord k).smul_const (EuclideanSpace.single k (1 : ℂ))
  refine hsum.congr fun y _ ↦ ?_
  ext k; simp [Pi.single_apply]

end Analysis
