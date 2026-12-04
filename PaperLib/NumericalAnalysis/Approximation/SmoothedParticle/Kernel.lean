/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Smoothed Particle Hydrodynamics Radial Kernels and the 2D Cubic B-Spline

Reusable infrastructure for radial smoothing kernels in Smoothed Particle Hydrodynamics
(SPH) on `EuclideanSpace ℝ (Fin d)`:

1. **Radial SPH smoothing kernel predicate (`IsSphKernel`)**:
   - `IsSphKernel d h w`: `w : ℝ → ℝ` with smoothing length `h > 0`, radial continuity of
     `x ↦ w ‖x‖` on `EuclideanSpace ℝ (Fin d)`, strict positivity on `(0, h)`, compact support
     vanishing on `[h, ∞)`, integrability, and unit mass `∫ x, w ‖x‖ = 1`.
   - Projections (`IsSphKernel.pos_h`, `IsSphKernel.continuous_radial`,
     `IsSphKernel.pos_of_mem_Ioo`, `IsSphKernel.eq_zero_of_le`, `IsSphKernel.integrable_radial`,
     `IsSphKernel.integral_radial_eq_one`, `IsSphKernel.nonneg_of_nonneg`) and the half-line
     constructor `isSphKernel_of_continuousOn` requiring only `ContinuousOn w (Set.Ici 0)`.
2. **Radial kernel gradient (`radialKernelGrad`)**:
   - `radialKernelGrad w' z`: odd radial vector field `(w' ‖z‖ / ‖z‖) • z` away from `0` and
     `0` at `z = 0`, with radial pairing `inner_self_radialKernelGrad`, norm identity
     `norm_radialKernelGrad`, and exact Fréchet/gradient calculus away from and at the origin
     (`hasFDerivAt_radial_kernel`, `gradient_radial_kernel`, `gradient_radial_kernel_zero`).
3. **2D Monaghan–Lattanzio cubic B-spline kernel (`cubicSplineBase`, `cubicSplineKernel2D`)**:
   - Piecewise cubic B-spline profile `cubicSplineBase` and its derivative `cubicSplineBaseDeriv`,
     half-line $C^1$ regularity (`continuousOn_cubicSplineBase_Ici`,
     `continuous_cubicSplineBase_abs`, `hasDerivWithinAt_cubicSplineBase_Ici`,
     `hasDerivAt_cubicSplineBase_of_pos`), strict interior positivity and derivative negativity,
     2D polar coordinate integration `integral_radial_finTwo_eq`, full kernel verification
     `isSphKernel_cubicSplineKernel2D`, gradient formulas `gradient_cubicSplineKernel2D_of_ne_zero`
     and `gradient_cubicSplineKernel2D_zero`, and sharpness witnesses
     `not_isSphKernel_cubicSpline_wrong_norm` and `not_isSphKernel_unscaled_cubicSpline`.

## Main declarations

* `PaperLib.NumericalAnalysis.IsSphKernel`, `PaperLib.NumericalAnalysis.isSphKernel_def`,
  `PaperLib.NumericalAnalysis.isSphKernel_iff`, `PaperLib.NumericalAnalysis.IsSphKernel.pos_h`,
  `PaperLib.NumericalAnalysis.IsSphKernel.continuous_radial`,
  `PaperLib.NumericalAnalysis.IsSphKernel.pos_of_mem_Ioo`,
  `PaperLib.NumericalAnalysis.IsSphKernel.eq_zero_of_le`,
  `PaperLib.NumericalAnalysis.IsSphKernel.integrable_radial`,
  `PaperLib.NumericalAnalysis.IsSphKernel.integral_radial_eq_one`,
  `PaperLib.NumericalAnalysis.IsSphKernel.nonneg_of_nonneg`,
  `PaperLib.NumericalAnalysis.isSphKernel_of_continuousOn`.
* `PaperLib.NumericalAnalysis.radialKernelGrad`,
  `PaperLib.NumericalAnalysis.radialKernelGrad_def`,
  `PaperLib.NumericalAnalysis.radialKernelGrad_zero`,
  `PaperLib.NumericalAnalysis.radialKernelGrad_of_ne_zero`,
  `PaperLib.NumericalAnalysis.radialKernelGrad_neg`,
  `PaperLib.NumericalAnalysis.inner_self_radialKernelGrad`,
  `PaperLib.NumericalAnalysis.norm_radialKernelGrad`,
  `PaperLib.NumericalAnalysis.hasFDerivAt_radial_kernel`,
  `PaperLib.NumericalAnalysis.gradient_radial_kernel`,
  `PaperLib.NumericalAnalysis.gradient_radial_kernel_zero`.
* `PaperLib.NumericalAnalysis.cubicSplineBase`, `PaperLib.NumericalAnalysis.cubicSplineBase_def`,
  `PaperLib.NumericalAnalysis.cubicSplineBaseDeriv`,
  `PaperLib.NumericalAnalysis.cubicSplineBaseDeriv_def`,
  `PaperLib.NumericalAnalysis.continuousOn_cubicSplineBase_Ici`,
  `PaperLib.NumericalAnalysis.continuous_cubicSplineBase_abs`,
  `PaperLib.NumericalAnalysis.hasDerivWithinAt_cubicSplineBase_Ici`,
  `PaperLib.NumericalAnalysis.hasDerivAt_cubicSplineBase_of_pos`,
  `PaperLib.NumericalAnalysis.cubicSplineBase_pos_of_mem_Ico`,
  `PaperLib.NumericalAnalysis.cubicSplineBaseDeriv_neg_of_mem_Ioo`,
  `PaperLib.NumericalAnalysis.cubicSplineKernel2D`,
  `PaperLib.NumericalAnalysis.cubicSplineKernel2D_def`,
  `PaperLib.NumericalAnalysis.cubicSplineKernel2DDeriv`,
  `PaperLib.NumericalAnalysis.cubicSplineKernel2DDeriv_def`,
  `PaperLib.NumericalAnalysis.integral_radial_finTwo_eq`,
  `PaperLib.NumericalAnalysis.isSphKernel_cubicSplineKernel2D`,
  `PaperLib.NumericalAnalysis.gradient_cubicSplineKernel2D_of_ne_zero`,
  `PaperLib.NumericalAnalysis.gradient_cubicSplineKernel2D_zero`,
  `PaperLib.NumericalAnalysis.not_isSphKernel_cubicSpline_wrong_norm`,
  `PaperLib.NumericalAnalysis.not_isSphKernel_unscaled_cubicSpline`.

## References

* M. B. Liu and G. R. Liu, *Restoring particle consistency in smoothed particle hydrodynamics*,
  Appl. Numer. Math. **56** (2005), 19–36, `doi:10.1016/j.apnum.2005.02.012`.
* A. Colagrossi and M. Landrini, *Numerical simulation of interfacial flows by smoothed particle
  hydrodynamics*, J. Comput. Phys. **191** (2003), no. 2, 448–475,
  `doi:10.1016/s0021-9991(03)00324-3`.
* V. Springel and L. Hernquist, *Cosmological smoothed particle hydrodynamics simulations: a hybrid
  multiphase model for star formation*, Mon. Not. R. Astron. Soc. **339** (2003), no. 2, 289–311,
  `doi:10.1046/j.1365-8711.2003.06206.x`.
* G. E. Fasshauer, *Meshfree Approximation Methods with MATLAB*, World Scientific, Singapore, 2007,
  `doi:10.1142/6437`.
* C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer-Verlag,
  New York, 1978, `doi:10.1007/978-1-4612-6333-3`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace PaperLib.NumericalAnalysis

/-! ### 1. Radial SPH Smoothing Kernel Predicate -/

section SphKernel

/-- A radial profile `w : ℝ → ℝ` is a **smoothing kernel** on `EuclideanSpace ℝ (Fin d)` with
smoothing length `h > 0` if `x ↦ w ‖x‖` is continuous and integrable on
`EuclideanSpace ℝ (Fin d)` with total integral `1`, `w` is strictly positive on `(0, h)`, and
`w` vanishes on `[h, ∞)`. -/
def IsSphKernel (d : ℕ) (h : ℝ) (w : ℝ → ℝ) : Prop :=
  0 < h ∧ Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) ∧
    (∀ r, 0 < r → r < h → 0 < w r) ∧ (∀ r, h ≤ r → w r = 0) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) ∧
    ∫ x : EuclideanSpace ℝ (Fin d), w ‖x‖ = 1

/-- Definitional unfolding of `IsSphKernel`. -/
theorem isSphKernel_def (d : ℕ) (h : ℝ) (w : ℝ → ℝ) :
    IsSphKernel d h w =
      (0 < h ∧ Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) ∧
        (∀ r, 0 < r → r < h → 0 < w r) ∧ (∀ r, h ≤ r → w r = 0) ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) ∧
        ∫ x : EuclideanSpace ℝ (Fin d), w ‖x‖ = 1) := by
  rfl

/-- Characterization of `IsSphKernel` as a conjunction of its defining properties. -/
theorem isSphKernel_iff (d : ℕ) (h : ℝ) (w : ℝ → ℝ) :
    IsSphKernel d h w ↔
      0 < h ∧ Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) ∧
        (∀ r, 0 < r → r < h → 0 < w r) ∧ (∀ r, h ≤ r → w r = 0) ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) ∧
        ∫ x : EuclideanSpace ℝ (Fin d), w ‖x‖ = 1 :=
  Iff.rfl

namespace IsSphKernel

variable {d : ℕ} {h : ℝ} {w : ℝ → ℝ}

/-- The smoothing length `h` of an SPH kernel is strictly positive. -/
theorem pos_h (hw : IsSphKernel d h w) : 0 < h :=
  hw.1

/-- The radial lift `x ↦ w ‖x‖` of an SPH kernel is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_radial (hw : IsSphKernel d h w) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) :=
  hw.2.1

/-- An SPH kernel is strictly positive on `(0, h)`. -/
theorem pos_of_mem_Ioo (hw : IsSphKernel d h w) {r : ℝ} (hr0 : 0 < r) (hrh : r < h) :
    0 < w r :=
  hw.2.2.1 r hr0 hrh

/-- An SPH kernel vanishes on `[h, ∞)`. -/
theorem eq_zero_of_le (hw : IsSphKernel d h w) {r : ℝ} (hr : h ≤ r) : w r = 0 :=
  hw.2.2.2.1 r hr

/-- The radial lift `x ↦ w ‖x‖` of an SPH kernel is integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_radial (hw : IsSphKernel d h w) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) :=
  hw.2.2.2.2.1

/-- The radial lift `x ↦ w ‖x‖` of an SPH kernel integrates to `1` over
`EuclideanSpace ℝ (Fin d)`. -/
theorem integral_radial_eq_one (hw : IsSphKernel d h w) :
    ∫ x : EuclideanSpace ℝ (Fin d), w ‖x‖ = 1 :=
  hw.2.2.2.2.2

/-- An SPH kernel is nonnegative on `[0, ∞)`, including at `r = 0` by continuity (or unit
normalization in dimension `d = 0`). -/
theorem nonneg_of_nonneg (hw : IsSphKernel d h w) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rcases eq_or_ne d 0 with rfl | hd
    · have hint : ∫ x : EuclideanSpace ℝ (Fin 0), w ‖x‖ = w 0 := by
        rw [volume_euclideanSpace_eq_dirac, integral_dirac, norm_zero]
      linarith [hw.integral_radial_eq_one]
    · have hpos_d : 0 < d := Nat.pos_of_ne_zero hd
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hpos_d⟩ (1 : ℝ)
      let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (h / (n + 2 : ℝ)) • e₀
      have hseq_tend : Tendsto seq atTop (𝓝 0) := by
        have hzero : Tendsto (fun n : ℕ ↦ h / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using hzero.smul_const e₀
      have hw_tend : Tendsto (fun n ↦ w ‖seq n‖) atTop (𝓝 (w 0)) := by
        have ht := (hw.continuous_radial.continuousAt (x := 0)).tendsto.comp hseq_tend
        simpa only [Function.comp_def, norm_zero] using ht
      have hw_nonneg : ∀ n : ℕ, 0 ≤ w ‖seq n‖ := fun n ↦ by
        have hpos_r : 0 < h / (n + 2 : ℝ) := div_pos hw.pos_h (by positivity)
        have hlt_r : h / (n + 2 : ℝ) < h := div_lt_self hw.pos_h (by norm_cast; omega)
        have hnorm : ‖seq n‖ = h / (n + 2 : ℝ) := by
          rw [norm_smul, Real.norm_of_nonneg hpos_r.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
        rw [hnorm]
        exact (hw.pos_of_mem_Ioo hpos_r hlt_r).le
      exact ge_of_tendsto hw_tend (Eventually.of_forall hw_nonneg)
  · rcases lt_or_ge r h with hrh | hhr
    · exact (hw.pos_of_mem_Ioo hr_pos hrh).le
    · rw [hw.eq_zero_of_le hhr]

end IsSphKernel

/-- Construct an `IsSphKernel` certificate from half-line continuity `ContinuousOn w (Set.Ici 0)`
instead of continuity on `EuclideanSpace ℝ (Fin d)`; integrability follows automatically from
compact support inside `Metric.closedBall 0 h`. -/
theorem isSphKernel_of_continuousOn {d : ℕ} {h : ℝ} {w : ℝ → ℝ} (hh : 0 < h)
    (hw_cont : ContinuousOn w (Set.Ici 0)) (hw_pos : ∀ r, 0 < r → r < h → 0 < w r)
    (hw_zero : ∀ r, h ≤ r → w r = 0)
    (hw_int : ∫ x : EuclideanSpace ℝ (Fin d), w ‖x‖ = 1) :
    IsSphKernel d h w := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) :=
    hw_cont.comp_continuous continuous_norm norm_nonneg
  have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ w ‖x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) h) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hlt
    exact hx (hw_zero ‖x‖ hlt.le)
  exact ⟨hh, hcont, hw_pos, hw_zero, hcont.integrable_of_hasCompactSupport hsupp, hw_int⟩

end SphKernel

/-! ### 2. Radial Kernel Gradient -/

section RadialKernelGrad

/-- Radial kernel gradient vector field on `EuclideanSpace ℝ (Fin d)` associated to a scalar
radial derivative profile `w' : ℝ → ℝ`, given by `(w' ‖z‖ / ‖z‖) • z` away from `0` and `0`
at the origin. -/
noncomputable def radialKernelGrad {d : ℕ} (w' : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if z = 0 then 0 else (w' ‖z‖ / ‖z‖) • z

/-- Definitional unfolding of `radialKernelGrad`. -/
theorem radialKernelGrad_def {d : ℕ} (w' : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    radialKernelGrad w' z = by
      classical
      exact if z = 0 then 0 else (w' ‖z‖ / ‖z‖) • z := by
  classical
  rw [radialKernelGrad]

@[simp, grind =]
theorem radialKernelGrad_zero {d : ℕ} (w' : ℝ → ℝ) :
    radialKernelGrad w' (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  classical
  simp [radialKernelGrad_def]

/-- Evaluation of `radialKernelGrad` away from the origin. -/
theorem radialKernelGrad_of_ne_zero {d : ℕ} (w' : ℝ → ℝ) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ≠ 0) :
    radialKernelGrad w' z = (w' ‖z‖ / ‖z‖) • z := by
  classical
  simp [radialKernelGrad_def, hz]

private lemma radialKernelGrad_eq_smul {d : ℕ} (w' : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    radialKernelGrad w' z = (w' ‖z‖ / ‖z‖) • z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact radialKernelGrad_of_ne_zero w' hz

/-- Antisymmetry of `radialKernelGrad` under reflection `z ↦ -z`. -/
theorem radialKernelGrad_neg {d : ℕ} (w' : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    radialKernelGrad w' (-z) = -radialKernelGrad w' z := by
  simp [radialKernelGrad_eq_smul]

/-- Radial pairing `⟪z, radialKernelGrad w' z⟫_ℝ = w' ‖z‖ * ‖z‖` (vanishing at `z = 0`). -/
theorem inner_self_radialKernelGrad {d : ℕ} (w' : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, radialKernelGrad w' z⟫_ℝ = w' ‖z‖ * ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [radialKernelGrad_of_ne_zero w' hz, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnz]

/-- Norm of `radialKernelGrad w' z` away from the origin. -/
theorem norm_radialKernelGrad {d : ℕ} (w' : ℝ → ℝ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ‖radialKernelGrad w' z‖ = |w' ‖z‖| := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [radialKernelGrad_of_ne_zero w' hz, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnz,
    div_mul_cancel₀ _ hnz.ne']

/-- Fréchet derivative of a radial kernel `y ↦ w ‖y‖` away from the origin. -/
theorem hasFDerivAt_radial_kernel {d : ℕ} {w : ℝ → ℝ} {dw : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (hw : HasDerivAt w dw ‖z‖) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ w ‖y‖)
      (innerSL ℝ (radialKernelGrad (fun _ ↦ dw) z)) z := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z :=
    TauCeti.hasFDerivAt_norm_of_ne hz
  refine (hw.comp_hasFDerivAt z hnorm).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    radialKernelGrad_of_ne_zero _ hz, real_inner_smul_left]
  ring

/-- Gradient of a radial kernel `y ↦ w ‖y‖` away from the origin. -/
theorem gradient_radial_kernel {d : ℕ} {w w' : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ≠ 0) (hw : HasDerivAt w (w' ‖z‖) ‖z‖) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ w ‖y‖) z = radialKernelGrad w' z := by
  have hf := hasFDerivAt_radial_kernel hz hw
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ w ‖y‖)
      (radialKernelGrad w' z) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hf.congr_fderiv ?_
    ext v
    simp [radialKernelGrad_of_ne_zero _ hz]
  exact hg.gradient

/-- A radial kernel `y ↦ w ‖y‖` whose profile has right derivative `0` at `0` has zero gradient
at the origin. -/
theorem gradient_radial_kernel_zero {d : ℕ} {w : ℝ → ℝ}
    (hw : HasDerivWithinAt w 0 (Set.Ici 0) 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ w ‖y‖) 0 = 0 := by
  have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (𝓝 0) (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin d)))).tendsto)
      (Eventually.of_forall norm_nonneg)
  have ho : (fun r ↦ w r - w 0) =o[𝓝[Set.Ici 0] 0] (fun r ↦ r) := by
    simpa using (hasDerivWithinAt_iff_isLittleO.mp hw)
  have hcomp : (fun y : EuclideanSpace ℝ (Fin d) ↦ w ‖y‖ - w 0) =o[𝓝 0] (fun y ↦ ‖y‖) :=
    ho.comp_tendsto hnorm
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ w ‖y‖)
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, norm_zero, zero_apply, sub_zero]
    exact Asymptotics.isLittleO_norm_right.mp hcomp
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ w ‖y‖) 0 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hf
  exact hg.gradient

end RadialKernelGrad

/-! ### 3. 2D Monaghan–Lattanzio Cubic B-Spline Kernel -/

section CubicSpline

/-- Dimensionless Monaghan–Lattanzio cubic B-spline radial profile on `[0, 1]`. -/
noncomputable def cubicSplineBase (q : ℝ) : ℝ :=
  if q < 0 then 0 else
    if q < 1 / 2 then 1 - 6 * q ^ 2 + 6 * q ^ 3 else
      if q < 1 then 2 * (1 - q) ^ 3 else 0

/-- Definitional unfolding of `cubicSplineBase`. -/
theorem cubicSplineBase_def (q : ℝ) :
    cubicSplineBase q =
      if q < 0 then 0 else
        if q < 1 / 2 then 1 - 6 * q ^ 2 + 6 * q ^ 3 else
          if q < 1 then 2 * (1 - q) ^ 3 else 0 := by
  rfl

/-- Radial derivative profile of `cubicSplineBase` on `[0, ∞)`. -/
noncomputable def cubicSplineBaseDeriv (q : ℝ) : ℝ :=
  if q < 0 then 0 else
    if q < 1 / 2 then -12 * q + 18 * q ^ 2 else
      if q < 1 then -6 * (1 - q) ^ 2 else 0

/-- Definitional unfolding of `cubicSplineBaseDeriv`. -/
theorem cubicSplineBaseDeriv_def (q : ℝ) :
    cubicSplineBaseDeriv q =
      if q < 0 then 0 else
        if q < 1 / 2 then -12 * q + 18 * q ^ 2 else
          if q < 1 then -6 * (1 - q) ^ 2 else 0 := by
  rfl

/-- `cubicSplineBase` vanishes for negative arguments. -/
theorem cubicSplineBase_of_lt_zero {q : ℝ} (hq : q < 0) : cubicSplineBase q = 0 := by
  rw [cubicSplineBase_def, ite_eq_left hq]

/-- Evaluation of `cubicSplineBase` on `[0, 1 / 2)`. -/
theorem cubicSplineBase_of_mem_Ico_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1 / 2) :
    cubicSplineBase q = 1 - 6 * q ^ 2 + 6 * q ^ 3 := by
  rw [cubicSplineBase_def, ite_eq_right (not_lt_of_ge hq0), ite_eq_left hq1]

/-- Evaluation of `cubicSplineBase` on `[1 / 2, 1)`. -/
theorem cubicSplineBase_of_mem_Ico_one {q : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q < 1) :
    cubicSplineBase q = 2 * (1 - q) ^ 3 := by
  rw [cubicSplineBase_def, ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hq1),
    ite_eq_left hq2]

/-- `cubicSplineBase` vanishes on `[1, ∞)`. -/
theorem cubicSplineBase_of_one_le {q : ℝ} (hq : 1 ≤ q) : cubicSplineBase q = 0 := by
  rw [cubicSplineBase_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (not_lt_of_ge hq)]

@[simp, grind =]
theorem cubicSplineBase_zero : cubicSplineBase 0 = 1 := by
  rw [cubicSplineBase_of_mem_Ico_half le_rfl (by norm_num)]
  norm_num

/-- `cubicSplineBaseDeriv` vanishes for negative arguments. -/
theorem cubicSplineBaseDeriv_of_lt_zero {q : ℝ} (hq : q < 0) : cubicSplineBaseDeriv q = 0 := by
  rw [cubicSplineBaseDeriv_def, ite_eq_left hq]

/-- Evaluation of `cubicSplineBaseDeriv` on `[0, 1 / 2)`. -/
theorem cubicSplineBaseDeriv_of_mem_Ico_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1 / 2) :
    cubicSplineBaseDeriv q = -12 * q + 18 * q ^ 2 := by
  rw [cubicSplineBaseDeriv_def, ite_eq_right (not_lt_of_ge hq0), ite_eq_left hq1]

/-- Evaluation of `cubicSplineBaseDeriv` on `[1 / 2, 1)`. -/
theorem cubicSplineBaseDeriv_of_mem_Ico_one {q : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q < 1) :
    cubicSplineBaseDeriv q = -6 * (1 - q) ^ 2 := by
  rw [cubicSplineBaseDeriv_def, ite_eq_right (by linarith), ite_eq_right (not_lt_of_ge hq1),
    ite_eq_left hq2]

/-- `cubicSplineBaseDeriv` vanishes on `[1, ∞)`. -/
theorem cubicSplineBaseDeriv_of_one_le {q : ℝ} (hq : 1 ≤ q) : cubicSplineBaseDeriv q = 0 := by
  rw [cubicSplineBaseDeriv_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (not_lt_of_ge hq)]

@[simp, grind =]
theorem cubicSplineBaseDeriv_zero : cubicSplineBaseDeriv 0 = 0 := by
  rw [cubicSplineBaseDeriv_of_mem_Ico_half le_rfl (by norm_num)]
  norm_num

private lemma hasDerivAt_splinePoly1 (q : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 1 - 6 * r ^ 2 + 6 * r ^ 3) (-12 * q + 18 * q ^ 2) q := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 - 6 * r ^ 2) (0 - 6 * (↑2 * q ^ (2 - 1))) q :=
    (hasDerivAt_const q (1 : ℝ)).sub ((hasDerivAt_pow 2 q).const_mul 6)
  have h2 : HasDerivAt (fun r : ℝ ↦ 6 * r ^ 3) (6 * (↑3 * q ^ (3 - 1))) q :=
    (hasDerivAt_pow 3 q).const_mul 6
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_splinePoly2 (q : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 2 * (1 - r) ^ 3) (-6 * (1 - q) ^ 2) q := by
  have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (0 - 1) q :=
    (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)
  have hpow : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 3) ((↑3 * (1 - q) ^ (3 - 1)) * (0 - 1)) q :=
    (hasDerivAt_pow 3 (1 - q)).comp q hsub
  convert hpow.const_mul 2 using 1
  ring

/-- `cubicSplineBase` is differentiable at every `q > 0`, including the interior knot `q = 1 / 2`
and the support boundary `q = 1`, with derivative `cubicSplineBaseDeriv q`. -/
theorem hasDerivAt_cubicSplineBase_of_pos {q : ℝ} (hq : 0 < q) :
    HasDerivAt cubicSplineBase (cubicSplineBaseDeriv q) q := by
  rcases lt_trichotomy q (1 / 2) with hlt_half | rfl | hgt_half
  · rw [cubicSplineBaseDeriv_of_mem_Ico_half hq.le hlt_half]
    refine (hasDerivAt_splinePoly1 q).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hq hlt_half] with r hr
    exact cubicSplineBase_of_mem_Ico_half hr.1.le hr.2
  · have hval : cubicSplineBaseDeriv (1 / 2) = -(3 / 2 : ℝ) := by
      rw [cubicSplineBaseDeriv_of_mem_Ico_one le_rfl (by norm_num)]
      norm_num
    rw [hval]
    have hL : HasDerivWithinAt cubicSplineBase (-(3 / 2 : ℝ)) (Set.Iic (1 / 2)) (1 / 2) := by
      have hp : HasDerivWithinAt (fun r : ℝ ↦ 1 - 6 * r ^ 2 + 6 * r ^ 3)
          (-(3 / 2 : ℝ)) (Set.Iic (1 / 2)) (1 / 2) := by
        convert (hasDerivAt_splinePoly1 (1 / 2)).hasDerivWithinAt using 1
        norm_num
      refine hp.congr_of_eventuallyEq ?_ ?_
      · have hmem : Set.Ioc (0 : ℝ) (1 / 2) ∈ 𝓝[Set.Iic (1 / 2)] (1 / 2) := by
          rw [← Set.Iic_inter_Ioi]
          exact inter_mem_nhdsWithin (Set.Iic (1 / 2))
            (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [hmem] with r hr
        rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
        · rw [cubicSplineBase_of_mem_Ico_one le_rfl (by norm_num)]; norm_num
        · exact cubicSplineBase_of_mem_Ico_half hr.1.le hr_lt
      · rw [cubicSplineBase_of_mem_Ico_one le_rfl (by norm_num)]; norm_num
    have hR : HasDerivWithinAt cubicSplineBase (-(3 / 2 : ℝ)) (Set.Ici (1 / 2)) (1 / 2) := by
      have hp : HasDerivWithinAt (fun r : ℝ ↦ 2 * (1 - r) ^ 3)
          (-(3 / 2 : ℝ)) (Set.Ici (1 / 2)) (1 / 2) := by
        convert (hasDerivAt_splinePoly2 (1 / 2)).hasDerivWithinAt using 1
        norm_num
      refine hp.congr_of_eventuallyEq ?_ ?_
      · have hmem : Set.Ico (1 / 2 : ℝ) 1 ∈ 𝓝[Set.Ici (1 / 2)] (1 / 2) := by
          rw [← Set.Ici_inter_Iio]
          exact inter_mem_nhdsWithin (Set.Ici (1 / 2))
            (isOpen_Iio.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
        filter_upwards [hmem] with r hr
        exact cubicSplineBase_of_mem_Ico_one hr.1 hr.2
      · rw [cubicSplineBase_of_mem_Ico_one le_rfl (by norm_num)]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 / 2 : ℝ))]
    exact hL.union hR
  · rcases lt_trichotomy q 1 with hlt_one | rfl | hgt_one
    · rw [cubicSplineBaseDeriv_of_mem_Ico_one hgt_half.le hlt_one]
      refine (hasDerivAt_splinePoly2 q).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt_half hlt_one] with r hr
      exact cubicSplineBase_of_mem_Ico_one hr.1.le hr.2
    · rw [cubicSplineBaseDeriv_of_one_le le_rfl]
      have hL : HasDerivWithinAt cubicSplineBase 0 (Set.Iic 1) 1 := by
        have hp : HasDerivWithinAt (fun r : ℝ ↦ 2 * (1 - r) ^ 3) 0 (Set.Iic 1) 1 := by
          convert (hasDerivAt_splinePoly2 1).hasDerivWithinAt using 1
          norm_num
        refine hp.congr_of_eventuallyEq ?_ ?_
        · have hmem : Set.Ioc (1 / 2 : ℝ) 1 ∈ 𝓝[Set.Iic 1] 1 := by
            rw [← Set.Iic_inter_Ioi]
            exact inter_mem_nhdsWithin (Set.Iic 1)
              (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
          filter_upwards [hmem] with r hr
          rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
          · rw [cubicSplineBase_of_one_le le_rfl]; norm_num
          · exact cubicSplineBase_of_mem_Ico_one hr.1.le hr_lt
        · rw [cubicSplineBase_of_one_le le_rfl]; norm_num
      have hR : HasDerivWithinAt cubicSplineBase 0 (Set.Ici 1) 1 := by
        refine (hasDerivWithinAt_const 1 (Set.Ici 1) (0 : ℝ)).congr_of_eventuallyEq ?_
          (cubicSplineBase_of_one_le le_rfl)
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact cubicSplineBase_of_one_le hr
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
      exact hL.union hR
    · rw [cubicSplineBaseDeriv_of_one_le hgt_one.le]
      refine (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt_one] with r hr
      exact cubicSplineBase_of_one_le hr.le

/-- `cubicSplineBase` is right-differentiable everywhere on `[0, ∞)` with derivative
`cubicSplineBaseDeriv q`. -/
theorem hasDerivWithinAt_cubicSplineBase_Ici {q : ℝ} (hq : q ∈ Set.Ici 0) :
    HasDerivWithinAt cubicSplineBase (cubicSplineBaseDeriv q) (Set.Ici 0) q := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [cubicSplineBaseDeriv_zero]
    have hp : HasDerivWithinAt (fun r : ℝ ↦ 1 - 6 * r ^ 2 + 6 * r ^ 3) 0 (Set.Ici 0) 0 := by
      convert (hasDerivAt_splinePoly1 0).hasDerivWithinAt using 1
      norm_num
    refine hp.congr_of_eventuallyEq ?_ (by simp)
    have hmem : Set.Ico (0 : ℝ) (1 / 2) ∈ 𝓝[Set.Ici 0] 0 := by
      rw [← Set.Ici_inter_Iio]
      exact inter_mem_nhdsWithin (Set.Ici 0) (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hmem] with r hr
    exact cubicSplineBase_of_mem_Ico_half hr.1 hr.2
  · exact (hasDerivAt_cubicSplineBase_of_pos hq_pos).hasDerivWithinAt

/-- `cubicSplineBase` is continuous on `[0, ∞)`. -/
theorem continuousOn_cubicSplineBase_Ici : ContinuousOn cubicSplineBase (Set.Ici 0) :=
  fun _ hq ↦ (hasDerivWithinAt_cubicSplineBase_Ici hq).continuousWithinAt

/-- The symmetrized cubic B-spline `q ↦ cubicSplineBase |q|` is continuous everywhere on `ℝ`. -/
theorem continuous_cubicSplineBase_abs : Continuous (fun q : ℝ ↦ cubicSplineBase |q|) :=
  continuousOn_cubicSplineBase_Ici.comp_continuous continuous_abs abs_nonneg

/-- `cubicSplineBase` is strictly positive on `[0, 1)`. -/
theorem cubicSplineBase_pos_of_mem_Ico {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < cubicSplineBase q := by
  rcases lt_or_ge q (1 / 2) with hlt | hge
  · rw [cubicSplineBase_of_mem_Ico_half hq0 hlt]
    have hid : 1 - 6 * q ^ 2 + 6 * q ^ 3 = (1 - 2 * q) * (1 + 2 * q * (1 - q)) + 2 * q ^ 3 := by
      ring
    rw [hid]
    have h1 : 0 < 1 - 2 * q := by linarith
    have h2 : 0 < 1 + 2 * q * (1 - q) := by nlinarith
    have h3 : 0 ≤ 2 * q ^ 3 := by positivity
    linarith [mul_pos h1 h2, h3]
  · rw [cubicSplineBase_of_mem_Ico_one hge hq1]
    have : 0 < 1 - q := sub_pos.mpr hq1
    positivity

/-- `cubicSplineBaseDeriv` is strictly negative on `(0, 1)`. -/
theorem cubicSplineBaseDeriv_neg_of_mem_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    cubicSplineBaseDeriv q < 0 := by
  rcases lt_or_ge q (1 / 2) with hlt | hge
  · rw [cubicSplineBaseDeriv_of_mem_Ico_half hq0.le hlt]
    have hid : -12 * q + 18 * q ^ 2 = -(6 * q * (2 - 3 * q)) := by ring
    rw [hid]
    nlinarith
  · rw [cubicSplineBaseDeriv_of_mem_Ico_one hge hq1]
    have h1 : 0 < 1 - q := sub_pos.mpr hq1
    nlinarith [sq_pos_of_pos h1]

/-- Normalized 2D Monaghan–Lattanzio cubic B-spline SPH smoothing kernel with smoothing length `h`:
`(40 / (7 * π * h ^ 2)) * cubicSplineBase (r / h)`. -/
noncomputable def cubicSplineKernel2D (h r : ℝ) : ℝ :=
  (40 / (7 * Real.pi * h ^ 2)) * cubicSplineBase (r / h)

/-- Definitional unfolding of `cubicSplineKernel2D`. -/
theorem cubicSplineKernel2D_def (h r : ℝ) :
    cubicSplineKernel2D h r = (40 / (7 * Real.pi * h ^ 2)) * cubicSplineBase (r / h) := by
  rfl

/-- Radial derivative profile `(40 / (7 * π * h ^ 3)) * cubicSplineBaseDeriv (r / h)` of
`cubicSplineKernel2D h`. -/
noncomputable def cubicSplineKernel2DDeriv (h r : ℝ) : ℝ :=
  (40 / (7 * Real.pi * h ^ 3)) * cubicSplineBaseDeriv (r / h)

/-- Definitional unfolding of `cubicSplineKernel2DDeriv`. -/
theorem cubicSplineKernel2DDeriv_def (h r : ℝ) :
    cubicSplineKernel2DDeriv h r = (40 / (7 * Real.pi * h ^ 3)) * cubicSplineBaseDeriv (r / h) := by
  rfl

/-- `cubicSplineKernel2D h` is continuous on `[0, ∞)` for `h > 0`. -/
theorem continuousOn_cubicSplineKernel2D_Ici {h : ℝ} (hh : 0 < h) :
    ContinuousOn (cubicSplineKernel2D h) (Set.Ici 0) :=
  continuousOn_const.mul
    (continuousOn_cubicSplineBase_Ici.comp (continuousOn_id.div_const h)
      fun _ hr ↦ div_nonneg hr hh.le)

/-- `cubicSplineKernel2D h` is differentiable at every `r > 0` with derivative
`cubicSplineKernel2DDeriv h r`. -/
theorem hasDerivAt_cubicSplineKernel2D_of_pos {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    HasDerivAt (cubicSplineKernel2D h) (cubicSplineKernel2DDeriv h r) r := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / h) (1 / h) r := by
    simpa using (hasDerivAt_id r).div_const h
  have hcomp : HasDerivAt (fun s : ℝ ↦ cubicSplineBase (s / h))
      (cubicSplineBaseDeriv (r / h) * (1 / h)) r := by
    simpa only [Function.comp_def] using
      (hasDerivAt_cubicSplineBase_of_pos (div_pos hr hh)).comp r hdiv
  have hmul : HasDerivAt (fun s : ℝ ↦ (40 / (7 * Real.pi * h ^ 2)) * cubicSplineBase (s / h))
      ((40 / (7 * Real.pi * h ^ 2)) * (cubicSplineBaseDeriv (r / h) * (1 / h))) r :=
    hcomp.const_mul (40 / (7 * Real.pi * h ^ 2))
  have hfn : cubicSplineKernel2D h =
      fun s ↦ (40 / (7 * Real.pi * h ^ 2)) * cubicSplineBase (s / h) :=
    funext (cubicSplineKernel2D_def h)
  rw [hfn]
  convert hmul using 1
  rw [cubicSplineKernel2DDeriv_def]
  ring

/-- `cubicSplineKernel2D h` is right-differentiable on `[0, ∞)` with derivative
`cubicSplineKernel2DDeriv h r`. -/
theorem hasDerivWithinAt_cubicSplineKernel2D_Ici {h r : ℝ} (hh : 0 < h) (hr : r ∈ Set.Ici 0) :
    HasDerivWithinAt (cubicSplineKernel2D h) (cubicSplineKernel2DDeriv h r) (Set.Ici 0) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hdiv : HasDerivWithinAt (fun s : ℝ ↦ s / h) (1 / h) (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const h).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun s : ℝ ↦ s / h) (Set.Ici 0) (Set.Ici 0) :=
      fun _ hs ↦ div_nonneg hs hh.le
    have hcomp : HasDerivWithinAt (fun s : ℝ ↦ cubicSplineBase (s / h))
        (cubicSplineBaseDeriv (0 / h) * (1 / h)) (Set.Ici 0) 0 :=
      (hasDerivWithinAt_cubicSplineBase_Ici (by simp)).comp 0 hdiv hmaps
    have hmul : HasDerivWithinAt
        (fun s : ℝ ↦ (40 / (7 * Real.pi * h ^ 2)) * cubicSplineBase (s / h))
        ((40 / (7 * Real.pi * h ^ 2)) * (cubicSplineBaseDeriv (0 / h) * (1 / h)))
        (Set.Ici 0) 0 :=
      hcomp.const_mul (40 / (7 * Real.pi * h ^ 2))
    have hfn : cubicSplineKernel2D h =
        fun s ↦ (40 / (7 * Real.pi * h ^ 2)) * cubicSplineBase (s / h) :=
      funext (cubicSplineKernel2D_def h)
    rw [hfn]
    convert hmul using 1
    rw [cubicSplineKernel2DDeriv_def]
    simp
  · exact (hasDerivAt_cubicSplineKernel2D_of_pos hh hr_pos).hasDerivWithinAt

/-- `cubicSplineKernel2D h` is strictly positive on `(0, h)`. -/
theorem cubicSplineKernel2D_pos_of_mem_Ioo {h r : ℝ} (hh : 0 < h) (hr0 : 0 < r) (hrh : r < h) :
    0 < cubicSplineKernel2D h r :=
  mul_pos (by positivity)
    (cubicSplineBase_pos_of_mem_Ico (div_nonneg hr0.le hh.le) ((div_lt_one hh).mpr hrh))

/-- `cubicSplineKernel2D h` vanishes on `[h, ∞)`. -/
theorem cubicSplineKernel2D_eq_zero_of_le {h r : ℝ} (hh : 0 < h) (hr : h ≤ r) :
    cubicSplineKernel2D h r = 0 := by
  rw [cubicSplineKernel2D_def, cubicSplineBase_of_one_le ((one_le_div hh).mpr hr), mul_zero]

/-- `cubicSplineKernel2DDeriv h` is strictly negative on `(0, h)`. -/
theorem cubicSplineKernel2DDeriv_neg_of_mem_Ioo {h r : ℝ} (hh : 0 < h)
    (hr0 : 0 < r) (hrh : r < h) :
    cubicSplineKernel2DDeriv h r < 0 :=
  mul_neg_of_pos_of_neg (by positivity)
    (cubicSplineBaseDeriv_neg_of_mem_Ioo (div_pos hr0 hh) ((div_lt_one hh).mpr hrh))

/-- Gradient of the radial 2D cubic B-spline kernel away from the origin on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_cubicSplineKernel2D_of_ne_zero {d : ℕ} {h : ℝ} (hh : 0 < h)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ cubicSplineKernel2D h ‖y‖) z =
      radialKernelGrad (cubicSplineKernel2DDeriv h) z :=
  gradient_radial_kernel hz (hasDerivAt_cubicSplineKernel2D_of_pos hh (norm_pos_iff.mpr hz))

/-- Gradient of the radial 2D cubic B-spline kernel vanishes at the origin on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gradient_cubicSplineKernel2D_zero {d : ℕ} {h : ℝ} (hh : 0 < h) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ cubicSplineKernel2D h ‖y‖) 0 = 0 := by
  refine gradient_radial_kernel_zero ?_
  have h0 := hasDerivWithinAt_cubicSplineKernel2D_Ici hh (mem_Ici.mpr le_rfl)
  rw [cubicSplineKernel2DDeriv_def, zero_div, cubicSplineBaseDeriv_zero, mul_zero] at h0
  exact h0

/-- Exact polar-coordinate reduction of a compactly supported radial integral on
`EuclideanSpace ℝ (Fin 2)`: if `f` vanishes on `[h, ∞)` (`h > 0`), then
`∫ x, f ‖x‖ = (2 * Real.pi) * ∫ r in (0 : ℝ)..h, r * f r`. -/
theorem integral_radial_finTwo_eq {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hf_zero : ∀ r, h ≤ r → f r = 0) :
    (∫ x : EuclideanSpace ℝ (Fin 2), f ‖x‖) =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..h, r * f r := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  rw [← he_mp.integral_comp', ← integral_comp_polarCoord_symm, polarCoord_target]
  have heq_polar : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • f ‖e (polarCoord.symm p)‖)
      (fun p : ℝ × ℝ ↦ (p.1 * f p.1) * (1 : ℝ))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    dsimp at hr ⊢
    have h0 : (e (polarCoord.symm (r, θ))) 0 = r * Real.cos θ := rfl
    have h1 : (e (polarCoord.symm (r, θ))) 1 = r * Real.sin θ := rfl
    have hnorm_sq : ‖e (polarCoord.symm (r, θ))‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hnorm : ‖e (polarCoord.symm (r, θ))‖ = r := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_sq hr.le]
    simp only [hnorm, mul_one]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq_polar,
    Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (f := fun r ↦ r * f r) (g := fun _ : ℝ ↦ (1 : ℝ))]
  have hang : (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, mul_one,
      max_eq_left (by linarith [Real.pi_pos])]
    ring
  have hrad : (∫ r in Set.Ioi (0 : ℝ), r * f r) = ∫ r in (0 : ℝ)..h, r * f r := by
    have heq_rad : Set.EqOn (fun r ↦ r * f r)
        ((Set.Ioc (0 : ℝ) h).indicator (fun r ↦ r * f r)) (Set.Ioi 0) := by
      intro r hr
      by_cases hrh : r ≤ h
      · rw [Set.indicator_of_mem (show r ∈ Set.Ioc (0 : ℝ) h from ⟨hr, hrh⟩)]
      · rw [Set.indicator_of_notMem (fun (hm : r ∈ Set.Ioc (0 : ℝ) h) ↦ hrh hm.2)]
        dsimp only
        rw [hf_zero r (lt_of_not_ge hrh).le, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi heq_rad, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hh.le]
  rw [hang, hrad, mul_comm]

private lemma integral_mul_cubicSplineBase_zero_one :
    (∫ q in (0 : ℝ)..1, q * cubicSplineBase q) = 7 / 80 := by
  let g : ℝ → ℝ := fun q ↦ q * cubicSplineBase q
  let F₁ : ℝ → ℝ := fun q ↦ q ^ 2 / 2 - 3 / 2 * q ^ 4 + 6 / 5 * q ^ 5
  let F₂ : ℝ → ℝ := fun q ↦ q ^ 2 - 2 * q ^ 3 + 3 / 2 * q ^ 4 - 2 / 5 * q ^ 5
  have hcont1 : ContinuousOn (fun q : ℝ ↦ q * (1 - 6 * q ^ 2 + 6 * q ^ 3)) (Set.uIcc 0 (1 / 2)) :=
    by fun_prop
  have hcont2 : ContinuousOn (fun q : ℝ ↦ q * (2 * (1 - q) ^ 3)) (Set.uIcc (1 / 2) 1) :=
    by fun_prop
  have heq1 : Set.EqOn g (fun q : ℝ ↦ q * (1 - 6 * q ^ 2 + 6 * q ^ 3)) (Set.uIcc 0 (1 / 2)) := by
    intro q hq
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hq
    dsimp only [g]
    rcases eq_or_lt_of_le hq.2 with rfl | hlt
    · rw [cubicSplineBase_of_mem_Ico_one le_rfl (by norm_num)]; norm_num
    · rw [cubicSplineBase_of_mem_Ico_half hq.1 hlt]
  have heq2 : Set.EqOn g (fun q : ℝ ↦ q * (2 * (1 - q) ^ 3)) (Set.uIcc (1 / 2) 1) := by
    intro q hq
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hq
    dsimp only [g]
    rcases eq_or_lt_of_le hq.2 with rfl | hlt
    · rw [cubicSplineBase_of_one_le le_rfl]; norm_num
    · rw [cubicSplineBase_of_mem_Ico_one hq.1 hlt]
  have hi1 : IntervalIntegrable g volume 0 (1 / 2) :=
    (hcont1.congr heq1).intervalIntegrable
  have hi2 : IntervalIntegrable g volume (1 / 2) 1 :=
    (hcont2.congr heq2).intervalIntegrable
  have hd1 : ∀ q ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt F₁ (q * (1 - 6 * q ^ 2 + 6 * q ^ 3)) q := fun q _ ↦ by
    have ha := ((hasDerivAt_pow 2 q).div_const 2).sub ((hasDerivAt_pow 4 q).const_mul (3 / 2))
    have hb := ha.add ((hasDerivAt_pow 5 q).const_mul (6 / 5))
    convert hb using 1
    ring
  have hd2 : ∀ q ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt F₂ (q * (2 * (1 - q) ^ 3)) q := fun q _ ↦ by
    have ha := (hasDerivAt_pow 2 q).sub ((hasDerivAt_pow 3 q).const_mul 2)
    have hb := (ha.add ((hasDerivAt_pow 4 q).const_mul (3 / 2))).sub
      ((hasDerivAt_pow 5 q).const_mul (2 / 5))
    convert hb using 1
    ring
  have hI1 : (∫ q in (0 : ℝ)..(1 / 2), g q) = F₁ (1 / 2) - F₁ 0 := by
    rw [intervalIntegral.integral_congr heq1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hcont1.intervalIntegrable
  have hI2 : (∫ q in (1 / 2 : ℝ)..1, g q) = F₂ 1 - F₂ (1 / 2) := by
    rw [intervalIntegral.integral_congr heq2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hcont2.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hI1, hI2]
  dsimp [F₁, F₂]
  norm_num

private lemma integral_cubicSplineBase_div_finTwo {h : ℝ} (hh : 0 < h) :
    (∫ x : EuclideanSpace ℝ (Fin 2), cubicSplineBase (‖x‖ / h)) = 7 * Real.pi * h ^ 2 / 40 := by
  have hf_zero : ∀ r, h ≤ r → cubicSplineBase (r / h) = 0 :=
    fun r hr ↦ cubicSplineBase_of_one_le ((one_le_div hh).mpr hr)
  rw [integral_radial_finTwo_eq hh hf_zero]
  have hcomp : (∫ r in (0 : ℝ)..h, r * cubicSplineBase (r / h)) =
      h ^ 2 * ∫ q in (0 : ℝ)..1, q * cubicSplineBase q := by
    have hmul : (fun r : ℝ ↦ r * cubicSplineBase (r / h)) =
        fun r : ℝ ↦ h * ((r / h) * cubicSplineBase (r / h)) := funext fun r ↦ by
      field_simp [hh.ne']
    rw [hmul, intervalIntegral.integral_const_mul]
    have hdiv := intervalIntegral.integral_comp_div (fun q : ℝ ↦ q * cubicSplineBase q) hh.ne'
      (a := (0 : ℝ)) (b := h)
    rw [zero_div, div_self hh.ne', smul_eq_mul] at hdiv
    rw [hdiv]
    ring
  rw [hcomp, integral_mul_cubicSplineBase_zero_one]
  ring

/-- The 2D Monaghan–Lattanzio cubic B-spline `cubicSplineKernel2D h` satisfies `IsSphKernel 2 h`
for every smoothing length `h > 0`. -/
theorem isSphKernel_cubicSplineKernel2D {h : ℝ} (hh : 0 < h) :
    IsSphKernel 2 h (cubicSplineKernel2D h) := by
  refine isSphKernel_of_continuousOn hh (continuousOn_cubicSplineKernel2D_Ici hh)
    (fun r hr0 hrh ↦ cubicSplineKernel2D_pos_of_mem_Ioo hh hr0 hrh)
    (fun r hr ↦ cubicSplineKernel2D_eq_zero_of_le hh hr) ?_
  have hmul : (fun x : EuclideanSpace ℝ (Fin 2) ↦ cubicSplineKernel2D h ‖x‖) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (40 / (7 * Real.pi * h ^ 2)) * cubicSplineBase (‖x‖ / h) :=
    funext fun _ ↦ cubicSplineKernel2D_def h _
  rw [hmul, integral_const_mul, integral_cubicSplineBase_div_finTwo hh]
  field_simp [Real.pi_ne_zero, hh.ne']

/-- Sharpness witness (normalization constant): scaling `r ↦ cubicSplineBase (r / h)` by any
factor `β ≠ 40 / (7 * π * h ^ 2)` fails `IsSphKernel 2 h`. -/
theorem not_isSphKernel_cubicSpline_wrong_norm {h β : ℝ} (hh : 0 < h)
    (hβ : β ≠ 40 / (7 * Real.pi * h ^ 2)) :
    ¬ IsSphKernel 2 h (fun r ↦ β * cubicSplineBase (r / h)) := by
  intro hw
  have hint := hw.integral_radial_eq_one
  rw [integral_const_mul, integral_cubicSplineBase_div_finTwo hh] at hint
  apply hβ
  have hden : (7 * Real.pi * h ^ 2 / 40 : ℝ) ≠ 0 := by positivity
  calc β = β * (7 * Real.pi * h ^ 2 / 40) / (7 * Real.pi * h ^ 2 / 40) := by
        field_simp [hden]
    _ = 1 / (7 * Real.pi * h ^ 2 / 40) := by rw [hint]
    _ = 40 / (7 * Real.pi * h ^ 2) := by ring

/-- Sharpness witness (smoothing-length scaling): for `h > 0` with `h ≠ 1`, the unscaled spline
`r ↦ β * cubicSplineBase r` fails `IsSphKernel 2 h` for every scalar `β : ℝ`. -/
theorem not_isSphKernel_unscaled_cubicSpline {h : ℝ} (hh : 0 < h) (hh1 : h ≠ 1) (β : ℝ) :
    ¬ IsSphKernel 2 h (fun r ↦ β * cubicSplineBase r) := by
  intro hw
  rcases lt_or_gt_of_ne hh1 with hlt | hgt
  · have hzero : β * cubicSplineBase h = 0 := hw.eq_zero_of_le le_rfl
    have hpos_b : 0 < cubicSplineBase h := cubicSplineBase_pos_of_mem_Ico hh.le hlt
    have hβ : β = 0 := (mul_eq_zero.mp hzero).resolve_right hpos_b.ne'
    have hpos := hw.pos_of_mem_Ioo (half_pos hh) (half_lt_self hh)
    rw [hβ, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := hw.pos_of_mem_Ioo zero_lt_one hgt
    rw [cubicSplineBase_of_one_le le_rfl, mul_zero] at hpos
    exact lt_irrefl 0 hpos

end CubicSpline

end PaperLib.NumericalAnalysis
