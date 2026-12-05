/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FreeLaplacian.Homogeneous
public import Mathlib.Analysis.RCLike.Sqrt

import PaperLib.Analysis.Wave.EuclideanWave
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# 3D Complex Yukawa Green Kernel, `\dot{H}^2` Difference, and Free Resolvent Integral

Develops `yukawaGreen3D` (`G_w(x) = exp(-w ‖x‖) / (4π ‖x‖)`), `coulombGreen3D` (`G_0`), the
distributional identities `(-Δ + w²) G_w = δ₀` (`0 ≤ Re w`) and `-Δ G_0 = δ₀`, the regularized
difference `yukawaDiff3D w = G_0 - G_w ∈ \dot{H}^2(ℝ³)` with `Δ(G_0 - G_w) = -w² G_w`, and the
integral representation of `(freeLaplacian (EuclideanSpace ℝ (Fin 3))).resolvent ζ` (`ζ ∉ (-∞, 0]`).

## Main declarations

* `MeasureTheory.IsHomogeneousH2.comp_add_right`, `MeasureTheory.IsHomogeneousH2.comp_sub_right`,
  `MeasureTheory.homogLaplacian_comp_add_right`, `MeasureTheory.homogLaplacian_comp_sub_right`.
* `MeasureTheory.yukawaGreen3D`, `MeasureTheory.coulombGreen3D`, `MeasureTheory.yukawaDiff3D`,
  `MeasureTheory.yukawaResolventConv`, `MeasureTheory.coeFn_resolvent_freeLaplacian_fin3`,
  `MeasureTheory.isHomogeneousH2_yukawaDiff3D`, `MeasureTheory.homogLaplacian_yukawaDiff3D`,
  `MeasureTheory.yukawaResolventConv_eq_rep`,
  `MeasureTheory.exists_yukawaGreen3D_resolvent_witness_fin3`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology FourierTransform Metric TemperedDistribution
open scoped ENNReal InnerProductSpace ComplexInnerProductSpace LinearPMap SchwartzMap Laplacian
  LineDeriv Real Convolution

namespace MeasureTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)
private abbrev μ3 : Measure E3 := volume

section TranslationInvariance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lineDerivOp_compSubConstCLM (φ : 𝓢(E, ℂ)) (a v : E) : ∂_{v} (φ.compSubConstCLM ℂ a) =
    (∂_{v} φ).compSubConstCLM ℂ a := by
  ext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun y : E ↦ φ (y - a)) x v = fderiv ℝ (φ : E → ℂ) (x - a) v
  rw [show (fun y : E ↦ φ (y - a)) = fun y : E ↦ (φ : E → ℂ) (y + -a) from funext fun y ↦ congrArg φ
      (sub_eq_add_neg y a), fderiv_comp_add_right (-a), ← sub_eq_add_neg]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_compSubConstCLM (φ : 𝓢(E, ℂ)) (a : E) : Δ (φ.compSubConstCLM ℂ a) = (Δ
    φ).compSubConstCLM ℂ a := by
  rw [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E), SchwartzMap.laplacian_eq_sum
      (stdOrthonormalBasis ℝ E), map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [lineDerivOp_compSubConstCLM, lineDerivOp_compSubConstCLM]

private lemma lp_toTempered_compSubConstCLM (g : Lp ℂ 2 (volume : Measure E)) (y₀ : E) (ψ : 𝓢(E, ℂ))
    : (g : 𝓢'(E, ℂ)) (ψ.compSubConstCLM ℂ y₀) = ((Lp.compMeasurePreserving (· + y₀)
    (measurePreserving_add_right volume y₀) g : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) ψ := by
  rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, ← integral_add_right_eq_self
      (μ := (volume : Measure E)) _ y₀]
  refine integral_congr_ae ((Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume
      y₀)).mono fun z hz ↦ ?_)
  dsimp only at hz ⊢; rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, hz]; rfl

private lemma integral_compSubConstCLM_mul (u : E → ℂ) (y₀ : E) (ψ : 𝓢(E, ℂ)) : (∫ x : E, ψ x * u (x
    + y₀)) = ∫ z : E, (ψ.compSubConstCLM ℂ y₀) z * u z := by
  simpa [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right] using integral_add_right_eq_self
      (μ := (volume : Measure E)) (fun z : E ↦ ψ (z - y₀) * u z) y₀

/-- `\dot{H}^2(E)` is invariant under right-addition translation `x ↦ u (x + y₀)`. -/
theorem IsHomogeneousH2.comp_add_right {u : E → ℂ} (hu : IsHomogeneousH2 u) (y₀ : E) :
    IsHomogeneousH2 (fun x : E ↦ u (x + y₀)) := by
  obtain ⟨Cu, hCu⟩ := hu.bounded
  have hcb : Continuous (fun x : E ↦ u (x + y₀)) ∧ ∃ C : ℝ, ∀ x : E, ‖u (x + y₀)‖ ≤ C :=
      ⟨hu.continuous.comp (continuous_id.add continuous_const), Cu, fun x ↦ hCu (x + y₀)⟩
  have hpair (ψ : 𝓢(E, ℂ)) : boundedContToTemperedDistribution (fun x : E ↦ u (x + y₀)) hcb ψ =
      boundedContToTemperedDistribution u hu.boundedCont (ψ.compSubConstCLM ℂ y₀) := by
    rw [boundedContToTemperedDistribution_apply, boundedContToTemperedDistribution_apply,
        integral_compSubConstCLM_mul]
  refine ⟨hcb, fun v ↦ ?_, ?_⟩
  · obtain ⟨gv, hgv⟩ := hu.exists_lineDeriv v
    refine ⟨Lp.compMeasurePreserving (· + y₀) (measurePreserving_add_right volume y₀) gv, ?_⟩
    ext φ; rw [lineDerivOp_apply_apply, hpair, map_neg, ← lineDerivOp_compSubConstCLM, ←
        lineDerivOp_apply_apply, hgv, lp_toTempered_compSubConstCLM]
  · obtain ⟨h, hh⟩ := hu.exists_laplacian
    refine ⟨Lp.compMeasurePreserving (· + y₀) (measurePreserving_add_right volume y₀) h, ?_⟩
    ext φ; rw [laplacian_apply_apply, hpair, ← laplacian_compSubConstCLM, ← laplacian_apply_apply,
        hh, lp_toTempered_compSubConstCLM]

/-- `\dot{H}^2(E)` is invariant under translation `x ↦ u (x - y₀)`. -/
theorem IsHomogeneousH2.comp_sub_right {u : E → ℂ} (hu : IsHomogeneousH2 u) (y₀ : E) :
    IsHomogeneousH2 (fun x : E ↦ u (x - y₀)) := by
  simpa only [sub_eq_add_neg] using hu.comp_add_right (-y₀)

/-- `homogLaplacian` commutes with right-addition translation `x ↦ u (x + y₀)`. -/
theorem homogLaplacian_comp_add_right {u : E → ℂ} (hu : IsHomogeneousH2 u) (y₀ : E) : homogLaplacian
    (fun x : E ↦ u (x + y₀)) (hu.comp_add_right y₀) = Lp.compMeasurePreserving (· + y₀)
    (measurePreserving_add_right volume y₀) (homogLaplacian u hu) := by
  refine homogLaplacian_eq_of_toTemperedDistribution_eq (hu.comp_add_right y₀) ?_
  ext φ; rw [laplacian_apply_apply, boundedContToTemperedDistribution_apply,
      integral_compSubConstCLM_mul, ← boundedContToTemperedDistribution_apply u hu.boundedCont, ←
      laplacian_compSubConstCLM, ← laplacian_apply_apply, ← toTemperedDistribution_homogLaplacian u
      hu, lp_toTempered_compSubConstCLM]

/-- `homogLaplacian` commutes with translation `x ↦ u (x - y₀)`. -/
theorem homogLaplacian_comp_sub_right {u : E → ℂ} (hu : IsHomogeneousH2 u) (y₀ : E) : homogLaplacian
    (fun x : E ↦ u (x - y₀)) (hu.comp_sub_right y₀) = Lp.compMeasurePreserving (· - y₀)
    (measurePreserving_sub_right volume y₀) (homogLaplacian u hu) := by
  simp only [sub_eq_add_neg]; exact homogLaplacian_comp_add_right hu (-y₀)

end TranslationInvariance

section YukawaGreenKernel

private lemma re_neg_mul_ofReal (w : ℂ) (r : ℝ) : (-w * (r : ℂ)).re = -w.re * r := by
  simp [Complex.mul_re]

private lemma four_pi_ne_zero : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private lemma norm_four_pi_mul_pow {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : ‖(4 : ℂ) * ↑Real.pi * (r : ℂ) ^ k‖
    = 4 * Real.pi * r ^ k := by
  rw [show (4 : ℂ) * ↑Real.pi * (r : ℂ) ^ k = ((4 * Real.pi * r ^ k : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_four_pi_mul_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(4 : ℂ) * ↑Real.pi * ↑r‖ = 4 * Real.pi * r := by simpa using norm_four_pi_mul_pow hr 1

private lemma hasDerivAt_cexp_neg_mul (w : ℂ) (r : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (-w * (s
    : ℂ))) (-w * Complex.exp (-w * (r : ℂ))) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -w * (s : ℂ)) (-w) r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (-w)
  exact h1.cexp.congr_deriv (by ring)

/-- The **3D complex Yukawa Green kernel** `G_w(x) = exp(-w ‖x‖) / (4π ‖x‖)` (`0` at `x = 0`). -/
def yukawaGreen3D (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ := if x = 0 then 0 else Complex.exp (-w
    * ‖x‖) / (4 * Real.pi * ‖x‖)

/-- Definitional unfolding of `MeasureTheory.yukawaGreen3D`. -/
theorem yukawaGreen3D_def (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : yukawaGreen3D w x = if x = 0 then
    0 else Complex.exp (-w * ‖x‖) / (4 * Real.pi * ‖x‖) := by
  rw [yukawaGreen3D]

/-- `yukawaGreen3D` vanishes at the origin by totalization. -/
@[simp] theorem yukawaGreen3D_zero (w : ℂ) : yukawaGreen3D w 0 = 0 := by simp [yukawaGreen3D]

/-- Evaluation of `yukawaGreen3D w x` away from the origin. -/
theorem yukawaGreen3D_of_ne_zero {w : ℂ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    yukawaGreen3D w x = Complex.exp (-w * ‖x‖) / (4 * Real.pi * ‖x‖) := by simp [yukawaGreen3D, hx]

/-- `yukawaGreen3D` is radially symmetric under negation. -/
@[simp] theorem yukawaGreen3D_neg (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaGreen3D w (-x) = yukawaGreen3D w x := by simp [yukawaGreen3D]

/-- `yukawaGreen3D` is symmetric in differences `x - y` and `y - x`. -/
theorem yukawaGreen3D_sub_comm (w : ℂ) (x y : EuclideanSpace ℝ (Fin 3)) :
    yukawaGreen3D w (x - y) = yukawaGreen3D w (y - x) := by rw [← neg_sub y x, yukawaGreen3D_neg]

/-- The **3D Coulomb Green kernel** `G_0(x) = (4π ‖x‖)⁻¹` (`0` at `x = 0`), as `yukawaGreen3D 0`. -/
def coulombGreen3D (x : EuclideanSpace ℝ (Fin 3)) : ℂ := yukawaGreen3D 0 x

/-- Definitional unfolding of `MeasureTheory.coulombGreen3D`. -/
theorem coulombGreen3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    coulombGreen3D x = yukawaGreen3D 0 x := by rw [coulombGreen3D]

/-- `coulombGreen3D` vanishes at the origin by totalization. -/
@[simp] theorem coulombGreen3D_zero : coulombGreen3D 0 = 0 := by simp [coulombGreen3D]

/-- Evaluation of `coulombGreen3D x` away from the origin: `((4π ‖x‖ : ℝ) : ℂ)⁻¹`. -/
theorem coulombGreen3D_of_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) : coulombGreen3D x =
    ((4 * Real.pi * ‖x‖ : ℝ) : ℂ)⁻¹ := by
  rw [coulombGreen3D, yukawaGreen3D_of_ne_zero hx]; simp [div_eq_mul_inv]

/-- `coulombGreen3D` is radially symmetric under negation. -/
@[simp] theorem coulombGreen3D_neg (x : EuclideanSpace ℝ (Fin 3)) :
    coulombGreen3D (-x) = coulombGreen3D x := by simp [coulombGreen3D]

private lemma measurable_yukawaGreen3D (w : ℂ) : Measurable (yukawaGreen3D w) := Measurable.ite
    (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma norm_yukawaGreen3D_eq (w : ℂ) (x : E3) : ‖yukawaGreen3D w x‖ = if ‖x‖ = 0 then 0 else
    Real.exp (-w.re * ‖x‖) / (4 * Real.pi * ‖x‖) := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [yukawaGreen3D_of_ne_zero hx, norm_ne_zero_iff.mpr hx, ↓reduceIte, norm_div,
      Complex.norm_exp, norm_four_pi_mul_of_nonneg (norm_nonneg x), re_neg_mul_ofReal]

/-- For `0 < Re w`, the 3D Yukawa Green kernel `yukawaGreen3D w` is globally integrable on `ℝ³`. -/
theorem integrable_yukawaGreen3D {w : ℂ} (hw : 0 < w.re) : Integrable (yukawaGreen3D w) (volume :
    Measure (EuclideanSpace ℝ (Fin 3))) := by
  rw [← integrable_norm_iff (measurable_yukawaGreen3D w).aestronglyMeasurable]
  let g : ℝ → ℝ := fun r ↦ if r = 0 then 0 else Real.exp (-w.re * r) / (4 * Real.pi * r)
  rw [show (fun x : E3 ↦ ‖yukawaGreen3D w x‖) = fun x ↦ g ‖x‖ from funext (norm_yukawaGreen3D_eq w),
      integrable_fun_norm_addHaar μ3, finrank_euclideanSpace_fin, (integrableOn_congr_fun (g := fun
      r ↦ (4 * Real.pi)⁻¹ * (r * Real.exp (-w.re * r))) (fun r hr ↦
      by simp only [g, (mem_Ioi.mp hr).ne', ↓reduceIte, smul_eq_mul]
         field_simp [(mem_Ioi.mp hr).ne', Real.pi_ne_zero]) measurableSet_Ioi)]
  refine Integrable.const_mul (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hw))
      0).const_mul (2 / w.re)).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).restrict) ?_)
      _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (mem_Ioi.mp hr).le (Real.exp_pos _).le)]
  calc r * Real.exp (-w.re * r) = (w.re / 2 * r) * ((2 / w.re) * Real.exp (-w.re * r)) := by
        field_simp [hw.ne']
    _ ≤ Real.exp (w.re / 2 * r) * ((2 / w.re) * Real.exp (-w.re * r)) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (w.re / 2 * r)]) (by positivity)
    _ = (2 / w.re) * Real.exp (-(w.re / 2) * r) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- For `0 < Re w`, the 3D Yukawa Green kernel `yukawaGreen3D w` belongs to `L²(ℝ³)`. -/
theorem memLp_two_yukawaGreen3D {w : ℂ} (hw : 0 < w.re) : MemLp (yukawaGreen3D w) 2 (volume :
    Measure (EuclideanSpace ℝ (Fin 3))) := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_yukawaGreen3D w).aestronglyMeasurable]
  let g : ℝ → ℝ := fun r ↦ (if r = 0 then (0 : ℝ) else Real.exp (-w.re * r) / (4 * Real.pi * r)) ^ 2
  rw [show (fun x : E3 ↦ ‖yukawaGreen3D w x‖ ^ 2) = fun x ↦ g ‖x‖ from funext fun x ↦ congrArg (· ^
      2) (norm_yukawaGreen3D_eq w x), integrable_fun_norm_addHaar μ3, finrank_euclideanSpace_fin,
      (integrableOn_congr_fun (g := fun r ↦ ((4 * Real.pi) ^ 2)⁻¹ * Real.exp (-(2 * w.re) * r))
      (fun r hr ↦ by
        simp only [g, (mem_Ioi.mp hr).ne', ↓reduceIte, smul_eq_mul, div_pow, mul_pow, ←
            Real.exp_nat_mul]; field_simp [(mem_Ioi.mp hr).ne', Real.pi_ne_zero]; congr 2; ring)
      measurableSet_Ioi)]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < 2 * w.re)) 0).const_mul _

/-- The 3D Coulomb Green kernel `coulombGreen3D` belongs to `L²` on every closed ball in `ℝ³`. -/
theorem memLp_two_coulombGreen3D_closedBall (x₀ : EuclideanSpace ℝ (Fin 3)) (R : ℝ) : MemLp
    coulombGreen3D 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (closedBall x₀ R)) :=
    by
  let S : ℝ := ‖x₀‖ + max R 0 + 1
  have hsub : closedBall x₀ R ⊆ ball (0 : E3) S := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx; rw [mem_ball_zero_iff]
    linarith [norm_le_insert' x x₀, le_max_left R 0]
  have hball : MemLp coulombGreen3D 2 (μ3.restrict (ball (0 : E3) S)) := by
    rw [memLp_two_iff_integrable_sq_norm (show Measurable coulombGreen3D from
        measurable_yukawaGreen3D 0).aestronglyMeasurable.restrict]
    let g : ℝ → ℝ := fun r ↦ (if r = 0 then (0 : ℝ) else (4 * Real.pi * r)⁻¹) ^ 2
    change IntegrableOn (fun x : E3 ↦ ‖coulombGreen3D x‖ ^ 2) (ball (0 : E3) S) volume
    rw [show (fun x : E3 ↦ ‖coulombGreen3D x‖ ^ 2) = fun x ↦ g ‖x‖ by
        ext x; rw [coulombGreen3D, norm_yukawaGreen3D_eq]; simp [g, one_div],
      integrableOn_fun_norm_addHaar μ3, finrank_euclideanSpace_fin,
      (integrableOn_congr_fun (g := fun _ ↦ ((4 * Real.pi) ^ 2)⁻¹) (fun r hr ↦ by
        simp only [g, hr.1.ne', ↓reduceIte, smul_eq_mul, inv_pow, mul_pow]
        field_simp [hr.1.ne', Real.pi_ne_zero]) measurableSet_Ioo)]
    exact integrableOn_const measure_Ioo_lt_top.ne
  exact hball.mono_measure (Measure.restrict_mono hsub le_rfl)

/-- The 3D Coulomb Green kernel `coulombGreen3D` is integrable on every closed ball in `ℝ³`. -/
theorem integrableOn_coulombGreen3D_closedBall (x₀ : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    IntegrableOn coulombGreen3D (closedBall x₀ R) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  have : IsFiniteMeasure (μ3.restrict (closedBall x₀ R)) := isFiniteMeasure_restrict.mpr
      measure_closedBall_lt_top.ne
  (memLp_two_coulombGreen3D_closedBall x₀ R).integrable one_le_two

end YukawaGreenKernel

section FundamentalSolution

private lemma norm_inv_toSphere_integral_le {g : sphere (0 : E3) 1 → ℂ} {B : ℝ} (hB : ∀ θ : sphere
    (0 : E3) 1, ‖g θ‖ ≤ B) : ‖(μ3.toSphere.real univ)⁻¹ • ∫ θ : sphere (0 : E3) 1, g θ ∂μ3.toSphere‖
    ≤ B := by
  have hv := TauCeti.volume_toSphere_univ_of_finrank_three (E := E3) finrank_euclideanSpace_fin
  rw [hv, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B) (ae_of_all
      _ hB)).trans_eq ?_)) (by positivity)).trans_eq (inv_mul_cancel_left₀ (by positivity) B)
  rw [integral_const, hv, smul_eq_mul]

private lemma norm_sphericalMean_schwartz_le (η : 𝓢(E3, ℂ)) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖TauCeti.sphericalMean (η : E3 → ℂ) r 0‖ ≤ (SchwartzMap.seminorm ℂ k 0 η) / r ^ k := by
  rw [TauCeti.sphericalMean_eq_integral]; refine norm_inv_toSphere_integral_le fun θ ↦ ?_
  rw [zero_add, le_div_iff₀ (pow_pos hr k), mul_comm]
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℂ η k (r • (θ : E3))
  rwa [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.le] at h

private lemma integrable_yukawaGreen3D_mul_schwartz {w : ℂ} (hw : 0 ≤ w.re) (ψ : 𝓢(E3, ℂ)) :
    Integrable (fun x : E3 ↦ yukawaGreen3D w x * ψ x) volume := by
  let C₀ : ℝ := (SchwartzMap.seminorm ℂ 0 0) ψ
  have hdom1 : Integrable ((closedBall (0 : E3) 1).indicator fun x : E3 ↦ C₀ * ‖coulombGreen3D x‖)
      volume := (integrable_indicator_iff measurableSet_closedBall).mpr
      ((integrableOn_coulombGreen3D_closedBall 0 1).norm.const_mul C₀)
  refine (hdom1.add (ψ.integrable.norm.const_mul (4 * Real.pi)⁻¹)).mono' ((measurable_yukawaGreen3D
      w).aestronglyMeasurable.mul ψ.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦
      ?_)
  rw [norm_mul]; by_cases hx0 : x = 0
  · subst hx0; simp only [yukawaGreen3D_zero, norm_zero, zero_mul, Pi.add_apply,
      indicator_of_mem (mem_closedBall_self (zero_le_one' ℝ)), coulombGreen3D_zero, mul_zero,
      zero_add]; positivity
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnorm_le : ‖yukawaGreen3D w x‖ ≤ ‖coulombGreen3D x‖ := by
      simp only [norm_yukawaGreen3D_eq, coulombGreen3D, hnx_pos.ne', ↓reduceIte, Complex.zero_re,
          neg_zero, zero_mul, Real.exp_zero]
      exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (by positivity)
    by_cases hxb : x ∈ closedBall (0 : E3) 1
    · rw [Pi.add_apply, indicator_of_mem hxb]
      exact (mul_le_mul hnorm_le (SchwartzMap.norm_le_seminorm ℂ ψ x) (norm_nonneg _) (norm_nonneg
          _)).trans ((mul_comm _ _).le.trans (le_add_of_nonneg_right (by positivity)))
    · rw [Pi.add_apply, indicator_of_notMem hxb, zero_add]
      have hx1 : 1 < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hxb
      refine mul_le_mul_of_nonneg_right (hnorm_le.trans ?_) (norm_nonneg _)
      rw [coulombGreen3D_of_ne_zero hx0, norm_inv, Complex.norm_real, Real.norm_of_nonneg
          (by positivity)]
      exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])

/-- **Distributional fundamental solution identity for `0 ≤ Re w`**: `∫_{ℝ³} G_w(x) (-Δ φ(x) + w²
φ(x)) dx = φ(0)` for every Schwartz function `φ : 𝓢(ℝ³, ℂ)`. -/
theorem integral_yukawaGreen3D_mul_neg_laplacian_add_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) (φ :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : ∫ x : EuclideanSpace ℝ (Fin 3), yukawaGreen3D w x * (-Δ φ x +
    w ^ 2 * φ x) = φ 0 := by
  let ψ : 𝓢(E3, ℂ) := -Δ φ + (w ^ 2) • φ
  have hψ_apply (x : E3) : ψ x = -Δ φ x + w ^ 2 * φ x := by simp [ψ, smul_eq_mul]
  simp_rw [← hψ_apply]
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ (integrable_yukawaGreen3D_mul_schwartz hw
      ψ), finrank_euclideanSpace_fin]
  let M : ℝ → ℂ := fun r ↦ TauCeti.sphericalMean (φ : E3 → ℂ) r 0
  let F : ℝ → ℂ := fun r ↦ r • M r; let F' : ℝ → ℂ := deriv F
  have hF_d (r : ℝ) : HasDerivAt F (M r + r • TauCeti.radialDerivSphericalMean (φ : E3 → ℂ) r 0) r
      := ((hasDerivAt_id r).smul (TauCeti.hasDerivAt_sphericalMean (φ.smooth 1) r 0)).congr_deriv
      (by dsimp only [M]; simp [add_comm, Complex.real_smul])
  have hF'_eq (r : ℝ) : F' r = M r + r • TauCeti.radialDerivSphericalMean (φ : E3 → ℂ) r 0 := (hF_d
      r).deriv
  have hF_deriv (r : ℝ) : HasDerivAt F (F' r) r := (hF'_eq r) ▸ hF_d r
  have hF'_deriv (r : ℝ) : HasDerivAt F' (r • TauCeti.sphericalMean (Δ (φ : E3 → ℂ)) r 0) r :=
      TauCeti.hasDerivAt_deriv_mul_sphericalMean_three finrank_euclideanSpace_fin (φ.smooth 2) 0 r
  have hsm (f : E3 → ℂ) (r : ℝ) : (∫ θ : sphere (0 : E3) 1, f (0 + r • (θ : E3)) ∂μ3.toSphere) = (4
      * Real.pi) • TauCeti.sphericalMean f r 0 := by
    rw [TauCeti.sphericalMean_eq_integral, TauCeti.volume_toSphere_univ_of_finrank_three
        finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hrad_eq : ∀ r ∈ Ioi (0 : ℝ), r ^ (3 - 1) • (∫ θ : sphere (0 : E3) 1, yukawaGreen3D w (r • (θ
      : E3)) * ψ (r • (θ : E3)) ∂μ3.toSphere) = Complex.exp (-w * r) * (-(r • TauCeti.sphericalMean
      (Δ (φ : E3 → ℂ)) r 0) + w ^ 2 * F r) :=
    fun r hr ↦ by
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hint_s (η : 𝓢(E3, ℂ)) : Integrable (fun θ : sphere (0 : E3) 1 ↦ η (0 + r • (θ : E3)))
          μ3.toSphere := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace
          _)
      have hint_Δ : Integrable (fun θ : sphere (0 : E3) 1 ↦ Δ (φ : E3 → ℂ) (0 + r • (θ : E3)))
          μ3.toSphere := by rw [← funext (SchwartzMap.laplacian_apply φ)]; exact hint_s (Δ φ)
      have hpt (θ : sphere (0 : E3) 1) : yukawaGreen3D w (r • (θ : E3)) * ψ (r • (θ : E3)) =
          (Complex.exp (-w * r) / (4 * Real.pi * r)) * (-Δ (φ : E3 → ℂ) (0 + r • (θ : E3)) + w ^ 2 *
          φ (0 + r • (θ : E3))) := by
        have hnorm : ‖r • (θ : E3)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr_pos.le]
        rw [yukawaGreen3D_of_ne_zero (by rw [← norm_ne_zero_iff, hnorm]; exact hr_pos.ne'), hnorm,
            hψ_apply, SchwartzMap.laplacian_apply, zero_add]
      simp_rw [hpt, integral_const_mul]
      rw [integral_add hint_Δ.fun_neg ((hint_s φ).const_mul (w ^ 2)), integral_neg,
          integral_const_mul, hsm, hsm]; dsimp only [F, M]
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq]
  let H : ℝ → ℂ := fun r ↦ -Complex.exp (-w * r) * (F' r + w * F r)
  have hH0 : H 0 = -φ 0 := by
    simp only [H, F, hF'_eq 0, M, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_one_mul,
        zero_smul, add_zero, TauCeti.sphericalMean_zero_radius]
  have hH_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt H (Complex.exp (-w * r) *
      (-(r • TauCeti.sphericalMean (Δ (φ : E3 → ℂ)) r 0) + w ^ 2 * F r)) r := fun r _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ -Complex.exp (-w * (s : ℂ))) (w * Complex.exp (-w * (r :
        ℂ))) r := (hasDerivAt_cexp_neg_mul w r).neg.congr_deriv (by ring)
    exact (hexp.mul ((hF'_deriv r).add ((hF_deriv r).const_mul w))).congr_deriv
        (by dsimp only [Pi.add_apply]; simp only [Complex.real_smul]; ring)
  have hH_int : IntegrableOn (fun r : ℝ ↦ Complex.exp (-w * r) * (-(r • TauCeti.sphericalMean (Δ (φ
      : E3 → ℂ)) r 0) + w ^ 2 * F r)) (Ioi 0) volume := by
    have hp := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere _
        (integrable_yukawaGreen3D_mul_schwartz hw ψ)).1.integral_prod_right
    rw [finrank_euclideanSpace_fin, Measure.volumeIoiPow] at hp; simp only [ENNReal.ofReal] at hp
    have hm := ((measurable_subtype_coe : Measurable (Subtype.val : Ioi (0 : ℝ) → ℝ)).pow_const
        2).real_toNNReal
    rw [integrable_withDensity_iff_integrable_smul hm] at hp
    refine (integrableOn_congr_fun hrad_eq measurableSet_Ioi).mp ((integrableOn_iff_comap_subtypeVal
        measurableSet_Ioi).mpr (hp.congr (ae_of_all _ fun r ↦ ?_)))
    simp only [Function.comp_apply, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.2.le _)]
  have hH_tendsto : Tendsto H atTop (𝓝 0) := by
    let C₀ : ℝ := (SchwartzMap.seminorm ℂ 2 0) φ; let C₁ : ℝ := (SchwartzMap.seminorm ℂ 2 1) φ
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ (C₀ + C₁ + ‖w‖ * C₀) / r) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      have hM_le : ‖M r‖ ≤ C₀ / r ^ 2 := norm_sphericalMean_schwartz_le φ 2 hr_pos
      have hR_le : ‖TauCeti.radialDerivSphericalMean (φ : E3 → ℂ) r 0‖ ≤ C₁ / r ^ 2 := by
        rw [TauCeti.radialDerivSphericalMean_eq_integral]
        refine norm_inv_toSphere_integral_le fun θ ↦ ?_
        rw [zero_add, le_div_iff₀ (sq_pos_of_pos hr_pos), mul_comm]
        have h1 : ‖fderiv ℝ (φ : E3 → ℂ) (r • (θ : E3)) (θ : E3)‖ ≤ ‖fderiv ℝ (φ : E3 → ℂ) (r • (θ :
            E3))‖ := by
          simpa [norm_eq_of_mem_sphere θ] using (fderiv ℝ (φ : E3 → ℂ) (r • (θ : E3))).le_opNorm (θ
              : E3)
        have h := SchwartzMap.le_seminorm ℂ 2 1 φ (r • (θ : E3))
        rw [norm_iteratedFDeriv_one, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
            Real.norm_of_nonneg hr_pos.le] at h
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg r)).trans h
      have hexp_le : ‖-Complex.exp (-w * (r : ℂ))‖ ≤ 1 := by
        rw [norm_neg, Complex.norm_exp, re_neg_mul_ofReal]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hF_le : ‖F r‖ ≤ C₀ / r := by
        dsimp only [F]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact (mul_le_mul_of_nonneg_left hM_le hr_pos.le).trans_eq (by field_simp [hr_pos.ne'])
      have hF'_le : ‖F' r‖ ≤ (C₀ + C₁) / r := by
        rw [hF'_eq r]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact (add_le_add (hM_le.trans (div_le_div_of_nonneg_left (apply_nonneg
            (SchwartzMap.seminorm ℂ 2 0) φ) hr_pos (by nlinarith))) ((mul_le_mul_of_nonneg_left
            hR_le hr_pos.le).trans_eq (by field_simp [hr_pos.ne']))).trans_eq (add_div _ _ _).symm
      dsimp only [H]; rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul]
      exact (add_le_add hF'_le (mul_le_mul_of_nonneg_left hF_le (norm_nonneg w))).trans_eq (by ring)
    · simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := C₀ + C₁ + ‖w‖ * C₀)).mul tendsto_inv_atTop_zero
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hH_int hH_tendsto, hH0, sub_neg_eq_add,
      zero_add]

/-- **Distributional fundamental solution for `0 < Re w`**: `∫_{ℝ³} G_w(x) (-Δ φ(x) + w² φ(x)) dx =
φ(0)` for every `φ : 𝓢(ℝ³, ℂ)`. -/
theorem integral_yukawaGreen3D_mul_neg_laplacian_add {w : ℂ} (hw : 0 < w.re) (φ : 𝓢(EuclideanSpace ℝ
    (Fin 3), ℂ)) : ∫ x : EuclideanSpace ℝ (Fin 3), yukawaGreen3D w x * (-Δ φ x + w ^ 2 * φ x) = φ 0
    := integral_yukawaGreen3D_mul_neg_laplacian_add_of_re_nonneg hw.le φ

/-- **Distributional fundamental solution for the 3D Coulomb kernel**: `∫_{ℝ³} G_0(x) (-Δ φ(x)) dx =
φ(0)` for every `φ : 𝓢(ℝ³, ℂ)`. -/
theorem integral_coulombGreen3D_mul_neg_laplacian (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : ∫ x :
    EuclideanSpace ℝ (Fin 3), coulombGreen3D x * (-Δ φ x) = φ 0 := by
  simpa [coulombGreen3D] using integral_yukawaGreen3D_mul_neg_laplacian_add_of_re_nonneg (w := 0)
      (by simp) φ

end FundamentalSolution

section YukawaDiff

/-- The **regularized 3D Coulomb–Yukawa difference** `(1 - exp(-w ‖x‖)) / (4π ‖x‖)` (`w / (4π)` at
`x = 0`). -/
def yukawaDiff3D (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ := if x = 0 then w / (4 * Real.pi) else
    (1 - Complex.exp (-w * ‖x‖)) / (4 * Real.pi * ‖x‖)

/-- Definitional unfolding of `MeasureTheory.yukawaDiff3D`. -/
theorem yukawaDiff3D_def (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : yukawaDiff3D w x = if x = 0 then w
    / (4 * Real.pi) else (1 - Complex.exp (-w * ‖x‖)) / (4 * Real.pi * ‖x‖) := by
  rw [yukawaDiff3D]

/-- Origin value of `yukawaDiff3D`: `yukawaDiff3D w 0 = w / (4π)`. -/
@[simp] theorem yukawaDiff3D_zero (w : ℂ) : yukawaDiff3D w 0 = w / (4 * Real.pi) := by
  simp [yukawaDiff3D]

/-- Evaluation of `yukawaDiff3D w x` away from the origin. -/
theorem yukawaDiff3D_of_ne_zero {w : ℂ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) : yukawaDiff3D w
    x = (1 - Complex.exp (-w * ‖x‖)) / (4 * Real.pi * ‖x‖) := by
  simp [yukawaDiff3D, hx]

/-- `yukawaDiff3D` is even under negation. -/
@[simp] theorem yukawaDiff3D_neg (w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaDiff3D w (-x) = yukawaDiff3D w x := by simp [yukawaDiff3D]

/-- Away from `0`, `coulombGreen3D x - yukawaGreen3D w x = yukawaDiff3D w x`. -/
theorem coulombGreen3D_sub_yukawaGreen3D_of_ne_zero {w : ℂ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠
    0) : coulombGreen3D x - yukawaGreen3D w x = yukawaDiff3D w x := by
  rw [coulombGreen3D, yukawaGreen3D_of_ne_zero hx, yukawaGreen3D_of_ne_zero hx,
      yukawaDiff3D_of_ne_zero hx, ← sub_div]; simp

private def yukawaDiffProfile (w : ℂ) (r : ℝ) : ℂ := if r = 0 then w / (4 * Real.pi) else (1 -
    Complex.exp (-w * r)) / (4 * Real.pi * r)

private lemma yukawaDiff3D_eq_profile (w : ℂ) (x : E3) : yukawaDiff3D w x = yukawaDiffProfile w ‖x‖
    := by
  by_cases hx : x = 0 <;> simp [yukawaDiff3D, yukawaDiffProfile, hx]

private lemma continuous_yukawaDiffProfile (w : ℂ) : Continuous (yukawaDiffProfile w) := by
  rw [continuous_iff_continuousAt]; intro r₀; by_cases hr₀ : r₀ = 0
  · subst hr₀; rw [continuousAt_iff_punctured_nhds, show yukawaDiffProfile w 0 = w / (4 * Real.pi)
      by simp [yukawaDiffProfile]]
    have hd : HasDerivAt (fun r : ℝ ↦ 1 - Complex.exp (-w * (r : ℂ))) w 0 := ((hasDerivAt_const (0 :
        ℝ) (1 : ℂ)).sub (hasDerivAt_cexp_neg_mul w 0)).congr_deriv (by simp)
    have hslope : Tendsto (fun r : ℝ ↦ (1 - Complex.exp (-w * (r : ℂ))) / (r : ℂ)) (𝓝[≠] 0) (𝓝 w) :=
        hd.tendsto_slope_zero.congr' (eventually_mem_nhdsWithin.mono
      fun r (_ : r ≠ 0) ↦ by simp [Complex.real_smul, div_eq_inv_mul])
    refine (hslope.div_const (4 * (Real.pi : ℂ))).congr' (eventually_mem_nhdsWithin.mono fun r (hr :
        r ≠ 0) ↦ ?_)
    simp only [yukawaDiffProfile, hr, ↓reduceIte, div_div, mul_comm (4 * (Real.pi : ℂ))]
  · have hc : ContinuousAt (fun r : ℝ ↦
        (1 - Complex.exp (-w * (r : ℂ))) / (4 * Real.pi * (r : ℂ))) r₀ :=
      (Continuous.continuousAt (by fun_prop)).div (Continuous.continuousAt (by fun_prop))
          (mul_ne_zero four_pi_ne_zero (Complex.ofReal_ne_zero.mpr hr₀))
    exact hc.congr (Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hr₀) fun r hr ↦ by
      simp only [mem_ofPred_eq, yukawaDiffProfile, mem_compl_singleton_iff.mp hr, ↓reduceIte])

/-- `yukawaDiff3D w` is continuous on all of `ℝ³` for every `w : ℂ`. -/
theorem continuous_yukawaDiff3D (w : ℂ) : Continuous (yukawaDiff3D w) := by
  rw [funext (yukawaDiff3D_eq_profile w)]
  exact (continuous_yukawaDiffProfile w).comp continuous_norm

/-- **Punctured limit of `G_0(x - y₀) - G_w(x - y₀)`**: as `x → y₀` with `x ≠ y₀`, `coulombGreen3D
(x - y₀) - yukawaGreen3D w (x - y₀) → w / (4π)`. -/
theorem tendsto_coulombGreen3D_sub_yukawaGreen3D_nhdsNE (w : ℂ) (y₀ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x ↦ coulombGreen3D (x - y₀) - yukawaGreen3D w (x - y₀)) (𝓝[≠] y₀) (𝓝 (w / (4 *
    Real.pi))) := by
  have h1' : Tendsto (fun x ↦ yukawaDiff3D w (x - y₀)) (𝓝[≠] y₀) (𝓝 (yukawaDiff3D w (y₀ - y₀))) :=
      (((continuous_yukawaDiff3D w).comp (continuous_id.sub continuous_const)).continuousAt
      ).tendsto.mono_left nhdsWithin_le_nhds
  rw [sub_self, yukawaDiff3D_zero] at h1'
  exact h1'.congr' (eventually_mem_nhdsWithin.mono fun x (hx : x ≠ y₀) ↦
      (coulombGreen3D_sub_yukawaGreen3D_of_ne_zero (sub_ne_zero.mpr hx)).symm)

private lemma norm_yukawaDiffProfile_le {w : ℂ} (hw : 0 ≤ w.re) {r : ℝ} (hr : 0 ≤ r) :
    ‖yukawaDiffProfile w r‖ ≤ ‖w‖ / (4 * Real.pi) := by
  by_cases hr0 : r = 0
  · subst hr0; rw [show yukawaDiffProfile w 0 = w / (4 * Real.pi) by simp [yukawaDiffProfile],
      norm_div, show (4 : ℂ) * ↑Real.pi = (4 : ℂ) * ↑Real.pi * (0 : ℝ) ^ 0 by simp,
      norm_four_pi_mul_pow le_rfl 0, pow_zero, mul_one]
  · have hdf : ∀ t ∈ Icc 0 r, HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)))
        (-w * Complex.exp (-w * (t : ℂ))) (Icc 0 r) t :=
      fun t _ ↦ (hasDerivAt_cexp_neg_mul w t).hasDerivWithinAt
    have hb : ∀ t ∈ Icc 0 r, ‖-w * Complex.exp (-w * (t : ℂ))‖ ≤ ‖w‖ := fun t ht ↦ by
      rw [norm_mul, norm_neg, Complex.norm_exp, re_neg_mul_ofReal]
      exact mul_le_of_le_one_right (norm_nonneg w) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
    have hmvt : ‖1 - Complex.exp (-w * r)‖ ≤ ‖w‖ * r := by
      simpa [norm_sub_rev, sub_zero, Real.norm_of_nonneg hr] using
          Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdf hb (convex_Icc 0 r)
          (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr)
    simp only [yukawaDiffProfile, hr0, ↓reduceIte, norm_div, norm_four_pi_mul_of_nonneg hr]
    exact (div_le_div_of_nonneg_right hmvt (by positivity)).trans_eq
        (by field_simp [hr0, Real.pi_ne_zero])

/-- Uniform `L^∞` bound `‖yukawaDiff3D w x‖ ≤ ‖w‖ / (4π)` when `0 ≤ Re w`. -/
theorem norm_yukawaDiff3D_le {w : ℂ} (hw : 0 ≤ w.re) (x : EuclideanSpace ℝ (Fin 3)) : ‖yukawaDiff3D
    w x‖ ≤ ‖w‖ / (4 * Real.pi) := by
  rw [yukawaDiff3D_eq_profile]; exact norm_yukawaDiffProfile_le hw (norm_nonneg x)

private def yukawaDiffRadialDeriv (w : ℂ) (r : ℝ) : ℂ := ((1 + w * r) * Complex.exp (-w * r) - 1) /
    (4 * Real.pi * r ^ 2)

private lemma hasDerivAt_yukawaDiffRadial (w : ℂ) {r : ℝ} (hr : 0 < r) : HasDerivAt
    (yukawaDiffProfile w) (yukawaDiffRadialDeriv w r) r := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Complex.exp (-w * (s : ℂ))) (w * Complex.exp (-w * (r : ℂ)))
      r := ((hasDerivAt_const r (1 : ℂ)).sub (hasDerivAt_cexp_neg_mul w r)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 4 * (Real.pi : ℂ) * (s : ℂ)) (4 * (Real.pi : ℂ)) r := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (4 * (Real.pi : ℂ))
  refine ((h1.div h2 (mul_ne_zero four_pi_ne_zero hr_c)).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hr.ne')
    fun s hs ↦ by simp [yukawaDiffProfile, mem_compl_singleton_iff.mp hs])
  dsimp only [yukawaDiffRadialDeriv]; field_simp [hr_c, hpi_c]; ring

private lemma norm_yukawaDiffRadialDeriv_le_const {w : ℂ} (hw : 0 ≤ w.re) {r : ℝ} (hr : 0 < r) :
    ‖yukawaDiffRadialDeriv w r‖ ≤ ‖w‖ ^ 2 / (4 * Real.pi) := by
  let q : ℝ → ℂ := fun t ↦ (1 + w * (t : ℂ)) * Complex.exp (-w * (t : ℂ)) - 1
  have hdq : ∀ t ∈ Icc 0 r, HasDerivWithinAt q
      (-(w ^ 2) * (t : ℂ) * Complex.exp (-w * (t : ℂ))) (Icc 0 r) t := fun t _ ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + w * (s : ℂ)) w t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w).const_add (1 : ℂ)
    exact (((ha.mul (hasDerivAt_cexp_neg_mul w t)).sub (hasDerivAt_const t (1 : ℂ))).congr_deriv
        (by ring)).hasDerivWithinAt
  have hbq : ∀ t ∈ Icc 0 r, ‖-(w ^ 2) * (t : ℂ) * Complex.exp (-w * (t : ℂ))‖ ≤ ‖w‖ ^ 2 * r :=
    fun t ht ↦ by
      rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1,
          Complex.norm_exp, re_neg_mul_ofReal]
      exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg ‖w‖) ht.1) (Real.exp_le_one_iff.mpr
          (by nlinarith [ht.1]))).trans (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdq hbq (convex_Icc 0 r)
      (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
  have hqr : ‖q r‖ ≤ ‖w‖ ^ 2 * r ^ 2 := by
    rw [show q 0 = 0 by simp [q], sub_zero, sub_zero, Real.norm_of_nonneg hr.le] at hmvt
    linarith [show ‖w‖ ^ 2 * r * r = ‖w‖ ^ 2 * r ^ 2 by ring]
  rw [yukawaDiffRadialDeriv, norm_div, norm_four_pi_mul_pow hr.le 2]
  exact (div_le_div_of_nonneg_right hqr (by positivity)).trans_eq
      (by field_simp [hr.ne', Real.pi_ne_zero])

private lemma norm_yukawaDiffRadialDeriv_le_inv_sq {w : ℂ} (hw : 0 < w.re) {r : ℝ} (hr : 0 < r) :
    ‖yukawaDiffRadialDeriv w r‖ ≤ (2 + ‖w‖ / w.re) / (4 * Real.pi * r ^ 2) := by
  have hnum : ‖(1 + w * (r : ℂ)) * Complex.exp (-w * (r : ℂ)) - 1‖ ≤ 2 + ‖w‖ / w.re := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_exp, re_neg_mul_ofReal]
    have h1 : ‖1 + w * (r : ℂ)‖ ≤ 1 + ‖w‖ * r := (norm_add_le _ _).trans <| by
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hexp1 : Real.exp (-w.re * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : r * Real.exp (-w.re * r) ≤ w.re⁻¹ := by
      have hm := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (w.re * r)] : w.re * r ≤ Real.exp (w.re * r))
          (Real.exp_pos (-w.re * r)).le
      rw [← Real.exp_add, show w.re * r + -w.re * r = 0 by ring, Real.exp_zero] at hm
      rw [inv_eq_one_div, le_div_iff₀ hw]; linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-w.re * r)).le
    have hw_exp := mul_le_mul_of_nonneg_left hexp2 (norm_nonneg w); rw [div_eq_mul_inv]; linarith
  rw [yukawaDiffRadialDeriv, norm_div, norm_four_pi_mul_pow hr.le 2]
  exact div_le_div_of_nonneg_right hnum (by positivity)

private def yukawaDiffGrad3D (w : ℂ) (v x : E3) : ℂ := if x = 0 then 0 else yukawaDiffRadialDeriv w
    ‖x‖ * ((inner ℝ x v / ‖x‖ : ℝ) : ℂ)

private lemma memLp_two_yukawaDiffGrad3D {w : ℂ} (hw : 0 < w.re) (v : E3) : MemLp (yukawaDiffGrad3D
    w v) 2 μ3 := by
  have hmeas : Measurable (yukawaDiffGrad3D w v) := Measurable.ite (measurableSet_singleton 0)
      measurable_const (by unfold yukawaDiffRadialDeriv; fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  let C₁ : ℝ := ‖w‖ ^ 2 / (4 * Real.pi) * ‖v‖; let C₂ : ℝ := (2 + ‖w‖ / w.re) / (4 * Real.pi) * ‖v‖
  let g : ℝ → ℝ := fun r ↦ if r ≤ 1 then C₁ ^ 2 else C₂ ^ 2 / r ^ 4
  have hg_int : Integrable (fun x : E3 ↦ g ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar μ3, finrank_euclideanSpace_fin, ← Ioc_union_Ioi_eq_Ioi
        zero_le_one]
    refine IntegrableOn.union ((integrableOn_congr_fun (g := fun r : ℝ ↦ r ^ 2 * C₁ ^ 2)
      (fun r hr ↦ by simp [g, hr.2, smul_eq_mul]) measurableSet_Ioc).mpr
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)) ?_
    refine (integrableOn_congr_fun (g := fun r : ℝ ↦ C₂ ^ 2 * r ^ (-2 : ℝ)) (fun r hr ↦ ?_)
        measurableSet_Ioi).mpr ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        zero_lt_one).const_mul _)
    simp only [g, not_le.mpr hr, ↓reduceIte, smul_eq_mul,
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
    field_simp [(zero_lt_one.trans hr).ne']; ring
  refine hg_int.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦
      ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hx0 : x = 0
  · subst hx0; simp only [yukawaDiffGrad3D, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, g, zero_le_one]; positivity
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hin : |inner ℝ x v / ‖x‖| ≤ ‖v‖ := by
      rw [abs_div, abs_of_pos hnx, div_le_iff₀ hnx, mul_comm]; exact abs_real_inner_le_norm x v
    have hnorm_g : ‖yukawaDiffGrad3D w v x‖ ≤ ‖yukawaDiffRadialDeriv w ‖x‖‖ * ‖v‖ := by
      simp only [yukawaDiffGrad3D, hx0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hin (norm_nonneg _)
    by_cases hx1 : ‖x‖ ≤ 1
    · simp only [g, hx1, ↓reduceIte]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_g.trans (mul_le_mul_of_nonneg_right
          (norm_yukawaDiffRadialDeriv_le_const hw.le hnx) (norm_nonneg v))) 2
    · simp only [g, hx1, ↓reduceIte]
      have hb : ‖yukawaDiffGrad3D w v x‖ ≤ C₂ / ‖x‖ ^ 2 := hnorm_g.trans
          ((mul_le_mul_of_nonneg_right (norm_yukawaDiffRadialDeriv_le_inv_sq hw hnx) (norm_nonneg
          v)).trans_eq (by dsimp only [C₂]; ring))
      exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring)

private lemma dist_laplacian_yukawaDiff3D {w : ℂ} (hw : 0 < w.re) (hcb : Continuous (yukawaDiff3D w)
    ∧ ∃ C : ℝ, ∀ x : E3, ‖yukawaDiff3D w x‖ ≤ C) : Δ (boundedContToTemperedDistribution
    (yukawaDiff3D w) hcb) = ((-(w ^ 2) • (memLp_two_yukawaGreen3D hw).toLp (yukawaGreen3D w) : Lp ℂ
    2 μ3) : 𝓢'(E3, ℂ)) := by
  ext φ; rw [laplacian_apply_apply, boundedContToTemperedDistribution_apply,
      Lp.toTemperedDistribution_smul, smul_apply, Lp.toTemperedDistribution_apply]
  let ψ : 𝓢(E3, ℂ) := -Δ φ + (w ^ 2) • φ; have hiψ := integrable_yukawaGreen3D_mul_schwartz hw.le ψ
  have hic := integrable_yukawaGreen3D_mul_schwartz (w := 0) (by simp) (-Δ φ)
  have hiφ := (integrable_yukawaGreen3D_mul_schwartz hw.le φ).const_mul (w ^ 2)
  have hae : (fun x : E3 ↦ Δ φ x * yukawaDiff3D w x) =ᵐ[volume] fun x : E3 ↦ (yukawaGreen3D w x * ψ
      x - yukawaGreen3D 0 x * ((-Δ φ) x)) - w ^ 2 * (yukawaGreen3D w x * φ x) := by
    filter_upwards [show ∀ᵐ x : E3 ∂volume, x ≠ 0 by rw [ae_iff]; simp] with x hx
    simp only [ψ, add_apply, neg_apply, smul_apply, smul_eq_mul, ← coulombGreen3D_def, ←
        coulombGreen3D_sub_yukawaGreen3D_of_ne_zero hx]; ring
  have hisub : Integrable (fun x : E3 ↦ yukawaGreen3D w x * ψ x - yukawaGreen3D 0 x * ((-Δ φ) x))
      volume := hiψ.sub hic
  rw [integral_congr_ae hae, integral_sub hisub hiφ, integral_sub hiψ hic, integral_const_mul]
  have h1 : (∫ x : E3, yukawaGreen3D w x * ψ x) = φ 0 := by
    simpa [ψ, smul_eq_mul] using integral_yukawaGreen3D_mul_neg_laplacian_add hw φ
  have h2 : (∫ x : E3, yukawaGreen3D 0 x * ((-Δ φ) x)) = φ 0 := by
    simpa [coulombGreen3D] using integral_coulombGreen3D_mul_neg_laplacian φ
  have h3 : (∫ x : E3, φ x • ((memLp_two_yukawaGreen3D hw).toLp (yukawaGreen3D w) : E3 → ℂ) x) = ∫ x
      : E3, yukawaGreen3D w x * φ x :=
    integral_congr_ae (((memLp_two_yukawaGreen3D hw).coeFn_toLp).mono fun x hx ↦ by
      dsimp only; rw [hx, smul_eq_mul, mul_comm])
  rw [h1, h2, h3, sub_self, zero_sub, neg_smul, smul_eq_mul]

/-- **Regularized Yukawa–Coulomb difference belongs to `\dot{H}^2(ℝ³)`**: for every `w : ℂ` with `0
< Re w`, `yukawaDiff3D w ∈ \dot{H}^2(ℝ³)`. -/
theorem isHomogeneousH2_yukawaDiff3D {w : ℂ} (hw : 0 < w.re) : IsHomogeneousH2 (yukawaDiff3D w) :=
    by
  have hcb : Continuous (yukawaDiff3D w) ∧ ∃ C : ℝ, ∀ x : E3, ‖yukawaDiff3D w x‖ ≤ C :=
      ⟨continuous_yukawaDiff3D w, ‖w‖ / (4 * Real.pi), norm_yukawaDiff3D_le hw.le⟩
  refine ⟨hcb, fun v ↦ ⟨(memLp_two_yukawaDiffGrad3D hw v).toLp (yukawaDiffGrad3D w v), ?_⟩, ⟨-(w ^
      2) • (memLp_two_yukawaGreen3D hw).toLp (yukawaGreen3D w), dist_laplacian_yukawaDiff3D hw hcb⟩⟩
  ext φ; rw [lineDerivOp_apply_apply, boundedContToTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply, show (∫ x : E3, φ x • ((memLp_two_yukawaDiffGrad3D hw v).toLp
      (yukawaDiffGrad3D w v) : E3 → ℂ) x) = ∫ x : E3, φ x * yukawaDiffGrad3D w v x from
      integral_congr_ae (((memLp_two_yukawaDiffGrad3D hw v).coeFn_toLp).mono fun x hx ↦ by
        dsimp only; rw [hx, smul_eq_mul])]
  let rε : ℕ → E3 → ℝ := fun n x ↦ Real.sqrt (‖x‖ ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2)
  let uε : ℕ → E3 → ℂ := fun n x ↦ yukawaDiffProfile w (rε n x)
  let duε : ℕ → E3 → ℂ := fun n x ↦ yukawaDiffRadialDeriv w (rε n x) * ((inner ℝ x v / rε n x : ℝ) :
      ℂ)
  have hrε_pos (n : ℕ) (x : E3) : 0 < rε n x := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
      (sq_nonneg ‖x‖) (by positivity))
  have huε_le (n : ℕ) (x : E3) : ‖uε n x‖ ≤ ‖w‖ / (4 * Real.pi) := norm_yukawaDiffProfile_le hw.le
      (hrε_pos n x).le
  have hduε_le (n : ℕ) (x : E3) : ‖duε n x‖ ≤ ‖w‖ ^ 2 / (4 * Real.pi) * ‖v‖ := by
    have hp := hrε_pos n x; dsimp only [duε]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    have hnx_le : ‖x‖ ≤ rε n x := by
      rw [← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h1 : |inner ℝ x v| / rε n x ≤ ‖v‖ := by
      rw [div_le_iff₀ hp, mul_comm]
      exact (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hnx_le (norm_nonneg v))
    exact mul_le_mul (norm_yukawaDiffRadialDeriv_le_const hw.le hp) h1 (by positivity)
        (by positivity)
  have hcu (n : ℕ) : Continuous (uε n) := (continuous_yukawaDiffProfile w).comp (by fun_prop)
  have hcdu (n : ℕ) : Continuous (duε n) := by
    dsimp only [duε, yukawaDiffRadialDeriv, rε]
    exact Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ mul_ne_zero
        four_pi_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hrε_pos n x).ne')))
        (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (hrε_pos
        n x).ne'))
  have hib (η : 𝓢(E3, ℂ)) {b : E3 → ℂ} {C : ℝ} (hb : Continuous b) (hC : ∀ x, ‖b x‖ ≤ C) :
      Integrable (fun x : E3 ↦ η x * b x) volume := ((η.integrable.norm).mul_const C).mono'
      (η.continuous.aestronglyMeasurable.mul hb.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
  have hibp (n : ℕ) : (∫ x : E3, (-∂_{v} φ) x * uε n x) = ∫ x : E3, φ x * duε n x := by
    have hline_u (x : E3) : HasLineDerivAt ℝ (uε n) (duε n x) x v := by
      have hp := hrε_pos n x
      have hnsq : HasDerivAt (fun t : ℝ ↦ ‖x + t • v‖ ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 2) (2 * inner ℝ x v) 0
          := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (((n + 1 : ℝ)⁻¹) ^
          2)).hasLineDerivAt v).congr_deriv (by simp)
      have hr_line : HasDerivAt (fun t : ℝ ↦ rε n (x + t • v)) (inner ℝ x v / rε n x) 0 :=
        ((Real.hasDerivAt_sqrt (by simpa using (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖)
          (by positivity)).ne')).scomp (0 : ℝ) hnsq).congr_deriv
          (by dsimp [rε]; simp only [zero_smul, add_zero]; field_simp [hp.ne'])
      have hr0 : rε n (x + (0 : ℝ) • v) = rε n x := by simp
      have hcomp := (hr0 ▸ hasDerivAt_yukawaDiffRadial w hp).scomp (0 : ℝ) hr_line
      change HasDerivAt (fun t : ℝ ↦ uε n (x + t • v)) (duε n x) 0
      exact hcomp.congr_deriv (by dsimp only [duε]; simp [Complex.real_smul, mul_comm])
    have hline_φ (x : E3) : HasLineDerivAt ℝ (φ : E3 → ℂ) ((∂_{v} φ) x) x v := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact ((φ.smooth 1).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B :=
        ContinuousLinearMap.mul ℝ ℂ) (hib (∂_{v} φ) (hcu n) (huε_le n)) (hib φ (hcdu n) (hduε_le n))
        (hib φ (hcu n) (huε_le n)) (fun x _ ↦ hline_φ x) (fun x _ ↦ hline_u x)
    simp only [ContinuousLinearMap.mul_apply'] at h; simp only [neg_apply, neg_mul, integral_neg]
    exact h.symm
  have hrε_lim (x : E3) : Tendsto (fun n : ℕ ↦ rε n x) atTop (𝓝 ‖x‖) := by
    have h := (Real.continuous_sqrt.tendsto (‖x‖ ^ 2 + (0 : ℝ) ^ 2)).comp ((tendsto_const_nhds (x :=
        ‖x‖ ^ 2)).add ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).pow 2))
    rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg x)] at h
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∫ x : E3, (-∂_{v} φ) x * uε n x) atTop (𝓝 (∫ x : E3, (-∂_{v}
      φ) x * yukawaDiff3D w x)) := tendsto_integral_of_dominated_convergence (fun x ↦ ‖(-∂_{v} φ) x‖
      * (‖w‖ / (4 * Real.pi))) (fun n ↦ (-∂_{v} φ).continuous.aestronglyMeasurable.mul (hcu
      n).aestronglyMeasurable)
      ((-∂_{v} φ).integrable.norm.mul_const _) (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (huε_le n x) (norm_nonneg _))
      (Eventually.of_forall fun x ↦ by
        rw [yukawaDiff3D_eq_profile]
        exact tendsto_const_nhds.mul (((continuous_yukawaDiffProfile w).tendsto ‖x‖).comp (hrε_lim
            x)))
  have hrhs_lim : Tendsto (fun n : ℕ ↦ ∫ x : E3, φ x * duε n x) atTop (𝓝 (∫ x : E3, φ x *
      yukawaDiffGrad3D w v x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖ * (‖w‖ ^ 2 / (4 * Real.pi) *
        ‖v‖)) (fun n ↦ φ.continuous.aestronglyMeasurable.mul (hcdu n).aestronglyMeasurable)
      (φ.integrable.norm.mul_const _) (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hduε_le n x) (norm_nonneg _))
      ((show ∀ᵐ x : E3 ∂volume, x ≠ 0 by rw [ae_iff]; simp).mono fun x hx ↦ ?_)
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx; simp only [yukawaDiffGrad3D, hx, ↓reduceIte]
    have hc_d : ContinuousAt (yukawaDiffRadialDeriv w) ‖x‖ := by
      unfold yukawaDiffRadialDeriv
      exact (Continuous.continuousAt (by fun_prop)).div (Continuous.continuousAt (by fun_prop))
          (mul_ne_zero four_pi_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnx)))
    exact tendsto_const_nhds.mul ((hc_d.tendsto.comp (hrε_lim x)).mul
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id
        hnx)).tendsto.comp (hrε_lim x)))
  exact tendsto_nhds_unique hlhs_lim (by simpa only [hibp] using hrhs_lim)

/-- **Homogeneous Laplacian of `yukawaDiff3D`**: for `0 < Re w`, `Δ_{\dot{H}^2} (yukawaDiff3D w) =
-w² G_w` in `L²(ℝ³)`. -/
theorem homogLaplacian_yukawaDiff3D {w : ℂ} (hw : 0 < w.re) : homogLaplacian (yukawaDiff3D w)
    (isHomogeneousH2_yukawaDiff3D hw) = -(w ^ 2) • (memLp_two_yukawaGreen3D hw).toLp (yukawaGreen3D
    w) := homogLaplacian_eq_of_toTemperedDistribution_eq (isHomogeneousH2_yukawaDiff3D hw)
    (dist_laplacian_yukawaDiff3D hw (isHomogeneousH2_yukawaDiff3D hw).boundedCont)

end YukawaDiff

section ResolventIntegral

/-- Algebraic identity `(Complex.sqrt ζ) ^ 2 = ζ` for all `ζ : ℂ`. -/
theorem sq_csqrt (ζ : ℂ) : (Complex.sqrt ζ) ^ 2 = ζ := by
  by_cases hζ : ζ = 0
  · simp [hζ]
  · rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hζ, sq, ← Complex.exp_add,
      show Complex.log ζ * 2⁻¹ + Complex.log ζ * 2⁻¹ = Complex.log ζ by ring, Complex.exp_log hζ]

/-- **Principal-branch positivity outside `(-∞, 0]`**: for every `ζ ∉ (-∞, 0]`, `0 < (Complex.sqrt
ζ).re`. -/
theorem re_csqrt_pos_of_notMem_Iic {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) : 0 <
    (Complex.sqrt ζ).re := by
  have hre : (Complex.sqrt ζ).re = √((‖ζ‖ + ζ.re) / 2) := by
    rw [Complex.sqrt_eq_real_add_ite]; split_ifs <;> simp
  rw [hre, Real.sqrt_pos]; have hle : -‖ζ‖ ≤ ζ.re := neg_le_of_abs_le (Complex.abs_re_le_norm ζ)
  by_contra hnot; have heq : ζ.re = -‖ζ‖ := by linarith
  have hre_sq : ζ.re ^ 2 = ‖ζ‖ ^ 2 := by rw [heq]; ring
  have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have him_zero : ζ.im = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact hζ ⟨ζ.re, mem_Iic.mpr (by linarith [norm_nonneg ζ]), Complex.ext rfl him_zero.symm⟩

/-- **3D Yukawa resolvent convolution operator**: `yukawaResolventConv ζ f x = ∫ y, yukawaGreen3D
(Complex.sqrt ζ) (x - y) * f y`. -/
def yukawaResolventConv (ζ : ℂ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (x :
    EuclideanSpace ℝ (Fin 3)) : ℂ := ∫ y : E3, yukawaGreen3D (Complex.sqrt ζ) (x - y) * f y

/-- Definitional unfolding of `MeasureTheory.yukawaResolventConv`. -/
theorem yukawaResolventConv_def (ζ : ℂ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (x : EuclideanSpace ℝ (Fin 3)) : yukawaResolventConv ζ f x = ∫ y : EuclideanSpace ℝ (Fin 3),
    yukawaGreen3D (Complex.sqrt ζ) (x - y) * f y := by
  rw [yukawaResolventConv]

private lemma yukawaResolventConv_eq_lpPairing {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ))
    (f : Lp ℂ 2 μ3) (x : E3) : yukawaResolventConv ζ f x = (ContinuousLinearMap.lsmul ℂ ℂ).lpPairing
    volume 2 2 (μ3.translateLp 2 (-x) ((memLp_two_yukawaGreen3D (re_csqrt_pos_of_notMem_Iic
    hζ)).toLp (yukawaGreen3D (Complex.sqrt ζ)))) f := by
  rw [yukawaResolventConv_def, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae (((memLp_two_yukawaGreen3D (re_csqrt_pos_of_notMem_Iic
      hζ)).coeFn_translateLp_toLp (-x)).mono fun y hy ↦ ?_)
  dsimp only at hy ⊢
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hy, ← sub_eq_add_neg, yukawaGreen3D_sub_comm]

/-- For `ζ ∉ (-∞, 0]` and `f ∈ L²(ℝ³)`, `yukawaResolventConv ζ f` is continuous on `ℝ³`. -/
theorem continuous_yukawaResolventConv {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) (f : Lp
    ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) : Continuous (yukawaResolventConv ζ f) := by
  rw [funext (yukawaResolventConv_eq_lpPairing hζ f)]
  exact (ContinuousLinearMap.apply ℂ ℂ f).continuous.comp (((ContinuousLinearMap.lsmul ℂ
      ℂ).lpPairing volume 2 2).continuous.comp ((Measure.continuous_translateLp
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) _).comp continuous_neg))

/-- For `ζ ∉ (-∞, 0]` and `f ∈ L²(ℝ³)`, `yukawaResolventConv ζ f` belongs to `L²(ℝ³)`. -/
theorem memLp_two_yukawaResolventConv {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) (f : Lp ℂ
    2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) : MemLp (yukawaResolventConv ζ f) 2 (volume :
    Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hconv : yukawaResolventConv ζ f = (yukawaGreen3D (Complex.sqrt ζ))
      ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] f := by
    ext x; rw [yukawaResolventConv_def, MeasureTheory.convolution_eq_swap]
    simp [ContinuousLinearMap.lsmul_apply]
  rw [memLp_iff, hconv]
  exact (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℂ ℂ)
      (measurable_yukawaGreen3D _).aestronglyMeasurable (Lp.aestronglyMeasurable f)
      one_le_two).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
      (memLp_one_iff_integrable.mpr (integrable_yukawaGreen3D (re_csqrt_pos_of_notMem_Iic
      hζ))).eLpNorm_lt_top) (Lp.memLp f).eLpNorm_lt_top)

private lemma dist_eq_yukawaResolventConv {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) (f :
    Lp ℂ 2 μ3) :
    let uLp := (memLp_two_yukawaResolventConv hζ f).toLp (yukawaResolventConv ζ f)
    Δ (uLp : 𝓢'(E3, ℂ)) = ((ζ • uLp - f : Lp ℂ 2 μ3) : 𝓢'(E3, ℂ)) := by
  let w := Complex.sqrt ζ; have hw : 0 < w.re := re_csqrt_pos_of_notMem_Iic hζ
  let uLp := (memLp_two_yukawaResolventConv hζ f).toLp (yukawaResolventConv ζ f)
  ext ψ; let g : 𝓢(E3, ℂ) := -Δ ψ + ζ • ψ
  have hg_apply (x : E3) : g x = -Δ ψ x + w ^ 2 * ψ x := by
    dsimp only [g, w]; rw [sq_csqrt ζ]; simp [smul_eq_mul]
  have hprod : Integrable (Function.uncurry fun x y : E3 ↦ yukawaGreen3D w (x - y) * f y * g x)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun x y : E3 ↦ yukawaGreen3D w (x - y) * f y
        * g x) (volume.prod volume) := (((measurable_yukawaGreen3D w).comp (measurable_fst.sub
        measurable_snd)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).mul
        (g.continuous.comp continuous_fst).aestronglyMeasurable
    let GN := (memLp_two_yukawaGreen3D hw).norm; let fN := (Lp.memLp f).norm
    refine (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall fun x ↦ (((memLp_two_yukawaGreen3D
        hw).comp_measurePreserving (volume.measurePreserving_sub_left x)).integrable_mul (Lp.memLp
        f)).mul_const (g x), ?_⟩
    refine (g.integrable.norm.const_mul (‖GN.toLp _‖ * ‖fN.toLp _‖)).mono'
        hmeas.norm.integral_prod_right' (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.uncurry_apply_pair]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [norm_mul, integral_mul_const]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have heq_in : (∫ y : E3, ‖yukawaGreen3D w (x - y)‖ * ‖f y‖) = ⟪μ3.translateLp 2 (-x) (GN.toLp
        _), fN.toLp _⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [GN.coeFn_translateLp_toLp (-x), fN.coeFn_toLp] with y hy1 hy2
      rw [RCLike.inner_apply, conj_trivial, hy1, hy2, ← sub_eq_add_neg, yukawaGreen3D_sub_comm,
          mul_comm]
    rw [heq_in]; exact (real_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have hswap : (∫ x : E3, yukawaResolventConv ζ f x * g x) = ∫ y : E3, f y * ψ y := by
    calc ∫ x : E3, yukawaResolventConv ζ f x * g x
        = ∫ x : E3, ∫ y : E3, yukawaGreen3D w (x - y) * f y * g x :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [yukawaResolventConv_def, ← integral_mul_const])
      _ = ∫ y : E3, ∫ x : E3, yukawaGreen3D w (x - y) * f y * g x := integral_integral_swap hprod
      _ = ∫ y : E3, f y * ψ y := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
          rw [show (∫ x : E3, yukawaGreen3D w (x - y) * f y * g x) =
              f y * ∫ x : E3, yukawaGreen3D w (x - y) * g x by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)]
          congr 1; let ψy : 𝓢(E3, ℂ) := ψ.compSubConstCLM ℂ (-y)
          have hsub := integral_add_right_eq_self (μ := μ3) (fun z : E3 ↦ yukawaGreen3D w z * g (z +
              y)) (-y)
          simp only [neg_add_cancel_right] at hsub
          rw [show (fun x : E3 ↦ yukawaGreen3D w (x - y) * g x) =
            fun x : E3 ↦ yukawaGreen3D w (x + -y) * g x by ext; rw [sub_eq_add_neg], hsub,
            show (fun z : E3 ↦ yukawaGreen3D w z * g (z + y)) =
              fun z : E3 ↦ yukawaGreen3D w z * (-Δ ψy z + w ^ 2 * ψy z) by
              ext z; rw [hg_apply, show Δ ψy z = Δ ψ (z + y) by
                dsimp only [ψy]; rw [laplacian_compSubConstCLM, SchwartzMap.compSubConstCLM_apply,
                  sub_neg_eq_add], show ψy z = ψ (z + y) by simp [ψy]],
            integral_yukawaGreen3D_mul_neg_laplacian_add hw ψy]
          simp [ψy]
  have hug : (uLp : 𝓢'(E3, ℂ)) g = -(uLp : 𝓢'(E3, ℂ)) (Δ ψ) + ζ * (uLp : 𝓢'(E3, ℂ)) ψ := by
    simp [g, map_add, map_neg, map_smul, smul_eq_mul]
  have hug_int : (uLp : 𝓢'(E3, ℂ)) g = ∫ x : E3, yukawaResolventConv ζ f x * g x := by
    rw [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (((memLp_two_yukawaResolventConv hζ f).coeFn_toLp).mono fun x hx ↦ by
      dsimp only [uLp]; rw [hx, smul_eq_mul, mul_comm])
  have hf_int : (f : 𝓢'(E3, ℂ)) ψ = ∫ y : E3, f y * ψ y := by
    rw [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [laplacian_apply_apply, ← Lp.toTemperedDistributionCLM_apply (μ := μ3) (p := 2) (ζ • uLp - f),
      map_sub, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_smul, sub_apply, smul_apply, smul_eq_mul]
  change (uLp : 𝓢'(E3, ℂ)) (Δ ψ) = ζ * (uLp : 𝓢'(E3, ℂ)) ψ - (f : 𝓢'(E3, ℂ)) ψ
  linear_combination hug - hug_int.trans (hswap.trans hf_int.symm)

private lemma mem_resolventSet_fin3 {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) : ζ ∈
    (freeLaplacian E3).resolventSet := (mem_resolventSet_freeLaplacian_iff_of_finrank_pos E3
    (by rw [finrank_euclideanSpace_fin]; norm_num) ζ).mpr hζ

/-- **3D Free Laplacian Resolvent Integral Representation**: for every `ζ ∉ (-∞, 0]` and `f ∈
L²(ℝ³)`, `(freeLaplacian ℝ³).resolvent ζ f` agrees almost everywhere with the Yukawa convolution
integral `yukawaResolventConv ζ f`. -/
theorem coeFn_resolvent_freeLaplacian_fin3 {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) (f :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) : (((freeLaplacian (EuclideanSpace ℝ (Fin
    3))).resolvent ζ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) : EuclideanSpace ℝ
    (Fin 3) → ℂ) =ᵐ[volume] yukawaResolventConv ζ f := by
  let uLp : Lp ℂ 2 μ3 := (memLp_two_yukawaResolventConv hζ f).toLp (yukawaResolventConv ζ f)
  have hΔ := dist_eq_yukawaResolventConv hζ f
  have hdom : uLp ∈ (freeLaplacian E3).domain := by
    rw [mem_freeLaplacian_domain_iff_memSobolev]
    refine ⟨uLp - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • (ζ • uLp - f), ?_⟩
    rw [besselPotential_two_eq_sub_laplacian, hΔ, ← Lp.toTemperedDistributionCLM_apply (μ := μ3) (p
        := 2) (uLp - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • (ζ • uLp - f)), map_sub,
        ContinuousLinearMap.map_smul_of_tower, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply]
  have hfl : freeLaplacian E3 ⟨uLp, hdom⟩ = ζ • uLp - f := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := μ3) (p :=
        2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toTemperedDistribution_freeLaplacian_apply, hΔ]
  rw [show (freeLaplacian E3).resolvent ζ f = uLp by
    rw [← show ζ • uLp - freeLaplacian E3 ⟨uLp, hdom⟩ = f by rw [hfl]; abel]
    exact LinearPMap.resolvent_smul_sub_apply (mem_resolventSet_fin3 hζ) ⟨uLp, hdom⟩]
  exact (memLp_two_yukawaResolventConv hζ f).coeFn_toLp

/-- For `ζ ∉ (-∞, 0]` and `f ∈ L²(ℝ³)`, `yukawaResolventConv ζ f` belongs to `\dot{H}^2(ℝ³)`. -/
theorem isHomogeneousH2_yukawaResolventConv {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) (f
    : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) : IsHomogeneousH2 (yukawaResolventConv ζ
    f) := ((isHomogeneousH2_and_memLp_iff_mem_freeLaplacian_domain
    (by rw [finrank_euclideanSpace_fin]; norm_num) (continuous_yukawaResolventConv hζ f)).mpr
    ⟨⟨(freeLaplacian E3).resolvent ζ f, LinearPMap.resolvent_mem_domain (mem_resolventSet_fin3 hζ)
    f⟩, coeFn_resolvent_freeLaplacian_fin3 hζ f⟩).1

/-- **Pointwise resolvent reproducing formula on `(freeLaplacian ℝ³).domain`**: for every `ζ ∉ (-∞,
0]` and `u ∈ D(freeLaplacian ℝ³)` with continuous representative `u_rep`, `yukawaResolventConv ζ (ζ
• u - freeLaplacian ℝ³ u) x = u_rep x` at **every** point `x ∈ ℝ³`. -/
theorem yukawaResolventConv_eq_rep {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ)) (u :
    (freeLaplacian (EuclideanSpace ℝ (Fin 3))).domain) {u_rep : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hu_cont : Continuous u_rep) (hu_ae : ((u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin
    3)))) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] u_rep) (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaResolventConv ζ (ζ • (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) -
    freeLaplacian (EuclideanSpace ℝ (Fin 3)) u) x = u_rep x := by
  let g := ζ • (u : Lp ℂ 2 μ3) - freeLaplacian E3 u
  have hae : yukawaResolventConv ζ g =ᵐ[volume] u_rep := (coeFn_resolvent_freeLaplacian_fin3 hζ
      g).symm.trans ((LinearPMap.resolvent_smul_sub_apply (mem_resolventSet_fin3 hζ) u) ▸ hu_ae)
  exact congrFun ((Continuous.ae_eq_iff_eq μ3 (continuous_yukawaResolventConv hζ g) hu_cont).mp hae)
      x

/-- **Pointwise resolvent reproducing formula on `\dot{H}^2(ℝ³) ∩ L²(ℝ³)`**: for `ζ ∉ (-∞, 0]` and
`u ∈ \dot{H}^2(ℝ³) ∩ L²(ℝ³)`, `yukawaResolventConv ζ (ζ • u - homogLaplacian u hu) x = u x` for
every `x ∈ ℝ³`. -/
theorem yukawaResolventConv_neg_laplacian_add_of_isHomogeneousH2 {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal ''
    Set.Iic (0 : ℝ)) {u : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : IsHomogeneousH2 u) (hu2 : MemLp u 2
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaResolventConv ζ (ζ • hu2.toLp u - homogLaplacian u hu) x = u x := by
  rw [← freeLaplacian_toLp_eq_homogLaplacian hu hu2]
  exact yukawaResolventConv_eq_rep hζ ⟨hu2.toLp u, toLp_mem_freeLaplacian_domain_of_isHomogeneousH2
      hu hu2⟩ hu.continuous hu2.coeFn_toLp x

/-- **Non-vacuity witness on `ℝ³` at non-real spectral parameter `ζ = i`**: exhibits `ζ = i ∉ (-∞,
0]` and the Gaussian `u(x) = exp(-‖x‖²)` simultaneously verifying `0 < Re(√i)`, `yukawaDiff3D (√i) ∈
\dot{H}^2(ℝ³)` with nonzero origin value, and exact pointwise recovery `yukawaResolventConv i (i • u
- freeLaplacian ℝ³ u) 0 = 1`. -/
theorem exists_yukawaGreen3D_resolvent_witness_fin3 : ∃ (ζ : ℂ) (u : (freeLaplacian (EuclideanSpace
    ℝ (Fin 3))).domain) (u_rep : EuclideanSpace ℝ (Fin 3) → ℂ), ζ ∉ Complex.ofReal '' Set.Iic (0 :
    ℝ) ∧ ζ.im ≠ 0 ∧ 0 < (Complex.sqrt ζ).re ∧ IsHomogeneousH2 (yukawaDiff3D (Complex.sqrt ζ)) ∧
    yukawaDiff3D (Complex.sqrt ζ) 0 ≠ 0 ∧ yukawaResolventConv ζ (ζ • (u : Lp ℂ 2 (volume : Measure
    (EuclideanSpace ℝ (Fin 3)))) - freeLaplacian (EuclideanSpace ℝ (Fin 3)) u) 0 = u_rep 0 ∧ u_rep 0
    = 1 := by
  have hI_notMem : Complex.I ∉ Complex.ofReal '' Set.Iic (0 : ℝ) := by
    rintro ⟨r, -, hr⟩; have := congrArg Complex.im hr; simp at this
  let φ : 𝓢(E3, ℂ) := SchwartzMap.gaussian (V := E3) (b := 1) (by norm_num)
  let u : (freeLaplacian E3).domain := ⟨φ.toLp 2 volume, schwartz_mem_freeLaplacian_domain φ⟩
  have hre : 0 < (Complex.sqrt Complex.I).re := re_csqrt_pos_of_notMem_Iic hI_notMem
  have hdiff_ne : yukawaDiff3D (Complex.sqrt Complex.I) 0 ≠ 0 := by
    rw [yukawaDiff3D_zero]
    refine div_ne_zero ?_ four_pi_ne_zero
    intro h0; rw [h0] at hre; simp at hre
  refine ⟨Complex.I, u, (φ : E3 → ℂ), hI_notMem, by simp, hre, isHomogeneousH2_yukawaDiff3D hre,
    hdiff_ne, yukawaResolventConv_eq_rep hI_notMem u φ.continuous (φ.coeFn_toLp 2 volume) 0, ?_⟩
  simp [φ]

end ResolventIntegral

end MeasureTheory
