module

public import PaperLib.Analysis.Fourier.Aliasing.Basic
public import PaperLib.Analysis.Fourier.Aliasing.MultiDeriv
public import PaperLib.Analysis.Fourier.Aliasing.Formula
public import PaperLib.Analysis.Fourier.Aliasing.Sharpness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Aliasing Witnesses and Sharpness Counterexample

This module provides concrete, nontrivial witnesses and sharpness results for the multivariate
Fourier aliasing theory developed in `PaperLib.Analysis.Fourier.Aliasing`:

1. **Gaussian witnesses**:
   * `MeasureTheory.gaussian_continuousFourierPhys`: explicit physical Fourier transform of the
     complex Gaussian `x ↦ exp (-c * ‖x‖^2)` (`0 < c.re`) on any finite-dimensional real inner
     product space `E`;
   * `MeasureTheory.gaussian_aliasing_euclidean`: explicit `d`-dimensional Euclidean Gaussian
     aliasing identity (theta series transformation);
   * `MeasureTheory.gaussian_aliasing_real`: concrete 1D Gaussian witness with strictly positive
     evaluation at `c = 1/2`, `h = √(2π)`, `ξ = 0`.
2. **Non-Schwartz compactly supported $C^2_c(\mathbb{R})$ witness**
   (`MeasureTheory.exists_contDiff_two_not_contDiff_three_hasCompactSupport_aliasing`):
   a compactly supported `C^2` function on `ℝ` which is not `C^3`, yet satisfies the aliasing
   identity for all `h > 0` and `ξ : ℝ` with a concrete nonzero lattice sum.
3. **Sharpness of `Fintype.card ι < ϱ`**
   (`MeasureTheory.exists_sharpness_aliasing_of_le_finrank` and
   `MeasureTheory.exists_sharpness_aliasing_euclidean_of_pos`):
   for every `d ≥ 1` (`1 ≤ d`, so `ϱ = 1 ≤ d`), a compactly supported continuous `L² ∩ W^{1,1}`
   function `u` whose distributional first-order derivatives are integrable, yet its dual-lattice
   Fourier series diverges (`¬ Summable`) and its semi-discrete Fourier sum differs strictly from
   the `tsum` of its continuous Fourier transform (`1 ≠ 0`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace MeasureTheory

section GaussianWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Physical continuous Fourier transform of the complex Gaussian `x ↦ exp (-c ‖x‖ ^ 2)` for
`0 < c.re`: `continuousFourierPhys (fun x ↦ exp (-c * ‖x‖^2)) η = (π/c)^(d/2) exp (-‖η‖^2/(4c))`. -/
theorem gaussian_continuousFourierPhys {c : ℂ} (hc : 0 < c.re) (η : E) :
    continuousFourierPhys (fun x : E ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2)) η =
      ((Real.pi : ℂ) / c) ^ ((Module.finrank ℝ E : ℂ) / 2) *
        Complex.exp (-((‖η‖ : ℂ) ^ 2) / (4 * c)) := by
  rw [continuousFourierPhys_eq_fourier]
  have hfg := _root_.fourier_gaussian_innerProductSpace (V := E) hc ((2 * Real.pi)⁻¹ • η)
  rw [hfg]
  congr 2
  have hnorm : ‖(2 * Real.pi)⁻¹ • η‖ = (2 * Real.pi)⁻¹ * ‖η‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  rw [hnorm]
  push_cast
  field_simp
  ring

/-- Explicit multivariate Euclidean Gaussian aliasing (Jacobi theta transformation): for `d : ℕ`,
`0 < c.re`, `0 < h`, and `ξ : EuclideanSpace ℝ (Fin d)`,
`h^d ∑' m, exp (-c ‖h m‖^2 - i h ⟪m, ξ⟫) = (π/c)^(d/2) ∑' j, exp (-‖ξ + 2π j / h‖^2 / (4c))`. -/
theorem gaussian_aliasing_euclidean (d : ℕ) {c : ℂ} (hc : 0 < c.re) {h : ℝ} (hh : 0 < h)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ((h ^ d : ℝ) : ℂ) *
        ∑' m : Fin d → ℤ,
          Complex.exp (-c * ∑ i : Fin d, ((h * (m i : ℝ) : ℝ) : ℂ) ^ 2) *
            Complex.exp (-(((∑ i : Fin d, (h * (m i : ℝ)) * ξ i : ℝ) : ℂ) * Complex.I)) =
      ((Real.pi : ℂ) / c) ^ ((d : ℂ) / 2) *
        ∑' j : Fin d → ℤ,
          Complex.exp (-((‖ξ + WithLp.toLp 2 (fun i ↦ (2 * Real.pi / h) * (j i : ℝ))‖ : ℂ) ^ 2) /
            (4 * c)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := SchwartzMap.gaussian hc
  have halias := schwartz_semiDiscreteFourier_eq_tsum_continuousFourierPhys b g hh ξ
  have hL : semiDiscreteFourier b g h ξ =
      ((h ^ d : ℝ) : ℂ) *
        ∑' m : Fin d → ℤ,
          Complex.exp (-c * ∑ i : Fin d, ((h * (m i : ℝ) : ℝ) : ℂ) ^ 2) *
            Complex.exp (-(((∑ i : Fin d, (h * (m i : ℝ)) * ξ i : ℝ) : ℂ) * Complex.I)) := by
    rw [semiDiscreteFourier_basisFun_apply]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have hsq : ((‖WithLp.toLp 2 (fun i : Fin d ↦ h * (m i : ℝ))‖ : ℂ) ^ 2) =
        ∑ i : Fin d, ((h * (m i : ℝ) : ℝ) : ℂ) ^ 2 := by
      have hreal : ‖WithLp.toLp 2 (fun i : Fin d ↦ h * (m i : ℝ))‖ ^ 2 =
          ∑ i : Fin d, (h * (m i : ℝ)) ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, mul_pow, sq_abs]
      exact_mod_cast hreal
    simp [g, SchwartzMap.gaussian_apply, hsq]
  have hR : (∑' j : Fin d → ℤ,
        continuousFourierPhys (g : EuclideanSpace ℝ (Fin d) → ℂ)
          (ξ + latticePoint b (2 * Real.pi / h) j)) =
      ((Real.pi : ℂ) / c) ^ ((d : ℂ) / 2) *
        ∑' j : Fin d → ℤ,
          Complex.exp (-((‖ξ + WithLp.toLp 2 (fun i ↦ (2 * Real.pi / h) * (j i : ℝ))‖ : ℂ) ^ 2) /
            (4 * c)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hgf : (g : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun x ↦ Complex.exp (-c * (‖x‖ : ℂ) ^ 2) := by
      ext x; simp [g, SchwartzMap.gaussian_apply]
    rw [hgf, gaussian_continuousFourierPhys hc, finrank_euclideanSpace_fin,
      latticePoint_basisFun_eq]
  rw [← hL, ← hR]
  exact halias

/-- Concrete 1D Gaussian witness at `c = 1/2`, `h = √(2π)`, `ξ = 0`, showing both the aliasing
equality and strict positivity of the real part of the sum. -/
theorem gaussian_aliasing_real :
    let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
    let h := Real.sqrt (2 * Real.pi)
    let u : ℝ → ℂ := fun x ↦ Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2)
    0 < (semiDiscreteFourier b₁ u h 0).re ∧
      semiDiscreteFourier b₁ u h 0 =
        ∑' j : Fin 1 → ℤ, continuousFourierPhys u (0 + latticePoint b₁ (2 * Real.pi / h) j) := by
  let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
  let h := Real.sqrt (2 * Real.pi)
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2)
  have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hc : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian hc
  have hgu : (g : ℝ → ℂ) = u := by
    ext x
    simp only [g, SchwartzMap.gaussian_apply, u, Real.norm_eq_abs, one_div]
    norm_cast
    rw [sq_abs]
  have halias := schwartz_semiDiscreteFourier_eq_tsum_continuousFourierPhys b₁ g hh 0
  rw [hgu] at halias
  have hsumm := summable_schwartz_latticePoint b₁ g hh
  rw [hgu] at hsumm
  have hterm_nonneg (m : Fin 1 → ℤ) :
      0 ≤ (u (latticePoint b₁ h m) *
        Complex.exp (-((⟪latticePoint b₁ h m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re := by
    have him : (-(1 / 2 : ℂ) * ((latticePoint b₁ h m : ℝ) : ℂ) ^ 2) =
        ((-(1 / 2 : ℝ) * (latticePoint b₁ h m) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      mul_one, u, him, ← Complex.ofReal_exp, Complex.ofReal_re]
    exact Real.exp_pos _ |>.le
  have hpos_zero :
      0 < (u (latticePoint b₁ h 0) *
        Complex.exp (-((⟪latticePoint b₁ h 0, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re := by
    simp [u]
  have hsum_re : Summable fun m : Fin 1 → ℤ ↦
      (u (latticePoint b₁ h m) *
        Complex.exp (-((⟪latticePoint b₁ h m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re := by
    refine Summable.of_nonneg_of_le hterm_nonneg (fun m ↦ ?_) hsumm
    simpa [norm_mul, Complex.norm_exp] using Complex.re_le_norm _
  have htsum_pos : 0 < ∑' m : Fin 1 → ℤ,
      (u (latticePoint b₁ h m) *
        Complex.exp (-((⟪latticePoint b₁ h m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re :=
    hpos_zero.trans_le (hsum_re.le_tsum (0 : Fin 1 → ℤ) fun m _ ↦ hterm_nonneg m)
  have hre_eq : (semiDiscreteFourier b₁ u h 0).re =
      h * ∑' m : Fin 1 → ℤ,
        (u (latticePoint b₁ h m) *
          Complex.exp (-((⟪latticePoint b₁ h m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re := by
    rw [semiDiscreteFourier_def, Fintype.card_unique, pow_one, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hmap := Complex.reCLM.map_tsum (Summable.of_norm (f := fun m : Fin 1 → ℤ ↦
      u (latticePoint b₁ h m) * Complex.exp (-((⟪latticePoint b₁ h m, (0 : ℝ)⟫_ℝ : ℂ) *
        Complex.I))) (by simpa [norm_mul, Complex.norm_exp] using hsumm))
    simpa using hmap
  refine ⟨?_, halias⟩
  rw [hre_eq]
  exact mul_pos hh htsum_pos

end GaussianWitnesses

section NonSchwartzC2cWitness

/-- A concrete non-Schwartz compactly supported `C^2(ℝ)` function `u` that is not `C^3(ℝ)`, yet
satisfies the continuous–discrete Fourier aliasing identity for every `h > 0` and `ξ : ℝ` with a
nonvanishing semi-discrete Fourier sum at `(h, ξ) = (1/2, 0)`. -/
theorem exists_contDiff_two_not_contDiff_three_hasCompactSupport_aliasing :
    let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
    ∃ u : ℝ → ℂ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧ ¬ ContDiff ℝ 3 u ∧
      semiDiscreteFourier b₁ u (1 / 2) 0 ≠ 0 ∧
      ∀ {h : ℝ}, 0 < h → ∀ ξ : ℝ,
        semiDiscreteFourier b₁ u h ξ =
          ∑' j : Fin 1 → ℤ, continuousFourierPhys u (ξ + latticePoint b₁ (2 * Real.pi / h) j) := by
  let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let p3 : ℝ → ℝ := fun x ↦ if 0 ≤ x then x ^ 3 else 0
  let p2 : ℝ → ℝ := fun x ↦ if 0 ≤ x then 3 * x ^ 2 else 0
  let p1 : ℝ → ℝ := fun x ↦ if 0 ≤ x then 6 * x else 0
  let u : ℝ → ℂ := fun x ↦ ((χ x * p3 x : ℝ) : ℂ)
  have hp1_cont : Continuous p1 := by
    refine continuous_if_le continuous_const continuous_id
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ 6 * x) _) continuous_const.continuousOn ?_
    intro x hx
    subst hx
    simp
  have hp2_cont : Continuous p2 := by
    refine continuous_if_le continuous_const continuous_id
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ 3 * x ^ 2) _) continuous_const.continuousOn ?_
    intro x hx
    subst hx
    simp
  have hp2_deriv (x : ℝ) : HasDerivAt p2 (p1 x) x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : p2 =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
        simp [p2, not_le.mpr hy]
      simpa [p1, not_le.mpr hx] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope]
      have hslope : (fun y : ℝ ↦ slope p2 0 y) = fun y : ℝ ↦ if 0 ≤ y then 3 * y else 0 := by
        ext y
        by_cases hy0 : y = 0
        · simp [slope, hy0]
        · by_cases hy : 0 ≤ y
          · simp [slope, vsub_eq_sub, p2, hy]
            field_simp [hy0]
          · simp [slope, vsub_eq_sub, p2, hy]
      change Tendsto (fun y : ℝ ↦ slope p2 0 y) (𝓝[≠] 0) (𝓝 (p1 0))
      rw [hslope]
      simp only [p1, le_refl, ↓reduceIte, mul_zero]
      have ht : Tendsto (fun y : ℝ ↦ (3 : ℝ) * ‖y‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (((continuous_norm (E := ℝ)).const_mul (3 : ℝ)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine squeeze_zero_norm (fun y ↦ ?_) ht
      split_ifs <;> simp [Real.norm_eq_abs]
    · have hev : p2 =ᶠ[𝓝 x] fun y ↦ 3 * y ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        simp [p2, hy.le]
      have hd : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2) (6 * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul 3) using 1
        ring
      simpa [p1, hx.le] using hd.congr_of_eventuallyEq hev
  have hp3_deriv (x : ℝ) : HasDerivAt p3 (p2 x) x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : p3 =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
        simp [p3, not_le.mpr hy]
      simpa [p2, not_le.mpr hx] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_tendsto_slope]
      have hslope : (fun y : ℝ ↦ slope p3 0 y) = fun y : ℝ ↦ if 0 ≤ y then y ^ 2 else 0 := by
        ext y
        by_cases hy0 : y = 0
        · simp [slope, hy0]
        · by_cases hy : 0 ≤ y
          · simp [slope, vsub_eq_sub, p3, hy]
            field_simp [hy0]
          · simp [slope, vsub_eq_sub, p3, hy]
      change Tendsto (fun y : ℝ ↦ slope p3 0 y) (𝓝[≠] 0) (𝓝 (p2 0))
      rw [hslope]
      simp only [p2, le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
      have ht : Tendsto (fun y : ℝ ↦ ‖y‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2 : Continuous fun y : ℝ ↦ y ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine squeeze_zero_norm (fun y ↦ ?_) ht
      split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg]
    · have hev : p3 =ᶠ[𝓝 x] fun y ↦ y ^ 3 := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        simp [p3, hy.le]
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      simpa [p2, hx.le] using hd.congr_of_eventuallyEq hev
  have hp2_cd1 : ContDiff ℝ 1 p2 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hp2_deriv x).differentiableAt, ?_⟩
    simpa [funext fun x ↦ (hp2_deriv x).deriv] using hp1_cont
  have hp3_cd2 : ContDiff ℝ 2 p3 := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hp3_deriv x).differentiableAt, ?_⟩
    simpa [funext fun x ↦ (hp3_deriv x).deriv] using hp2_cd1
  have hu_cd2 : ContDiff ℝ 2 u :=
    Complex.ofRealCLM.contDiff.comp ((χ.contDiff (n := 2)).mul hp3_cd2)
  have hu_cpt : HasCompactSupport u :=
    (χ.hasCompactSupport.mul_right).comp_left Complex.ofReal_zero
  have hu_not_cd3 : ¬ ContDiff ℝ 3 u := by
    intro hcd3
    have hev : (fun x : ℝ ↦ ((p3 x : ℝ) : ℂ)) =ᶠ[𝓝 0] u := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
      have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr
        (Metric.mem_ball.mp hx).le)
      simp [u, hχ1]
    have hp3_cd3 : ContDiffAt ℝ 3 p3 0 := by
      have hu_at : ContDiffAt ℝ 3 (fun x : ℝ ↦ ((p3 x : ℝ) : ℂ)) 0 :=
        (hcd3.contDiffAt).congr_of_eventuallyEq hev
      have hcomp : Complex.reCLM ∘ (fun x : ℝ ↦ ((p3 x : ℝ) : ℂ)) = p3 := by ext x; simp
      rw [← hcomp]
      exact Complex.reCLM.contDiff.contDiffAt.comp 0 hu_at
    have hp1_diff : DifferentiableAt ℝ p1 0 := by
      have hp3_fd : ContDiffAt ℝ 2 (fderiv ℝ p3) 0 :=
        hp3_cd3.fderiv_right (by norm_num)
      have hp2_cd2 : ContDiffAt ℝ 2 p2 0 := by
        have hcomp : (ContinuousLinearMap.apply ℝ ℝ 1) ∘ fderiv ℝ p3 = p2 :=
          funext fun x ↦ by simp [(hp3_deriv x).hasFDerivAt.fderiv]
        rw [← hcomp]
        exact (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.contDiffAt.comp 0 hp3_fd
      have hp2_fd : ContDiffAt ℝ 1 (fderiv ℝ p2) 0 :=
        hp2_cd2.fderiv_right (by norm_num)
      have hp1_cd1 : ContDiffAt ℝ 1 p1 0 := by
        have hcomp : (ContinuousLinearMap.apply ℝ ℝ 1) ∘ fderiv ℝ p2 = p1 :=
          funext fun x ↦ by simp [(hp2_deriv x).hasFDerivAt.fderiv]
        rw [← hcomp]
        exact (ContinuousLinearMap.apply ℝ ℝ 1).contDiff.contDiffAt.comp 0 hp2_fd
      exact hp1_cd1.differentiableAt one_ne_zero
    have hR : Tendsto (fun t : ℝ ↦ slope p1 0 t) (𝓝[>] 0) (𝓝 6) := by
      have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope p1 0 t = 6 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp [slope, vsub_eq_sub, p1, ht.le]
        field_simp [ht.ne']
      exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
    have hL : Tendsto (fun t : ℝ ↦ slope p1 0 t) (𝓝[<] 0) (𝓝 0) := by
      have heq : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope p1 0 t = 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
        simp [slope, vsub_eq_sub, p1, not_le.mpr ht]
      exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
    have hlim := hasDerivAt_iff_tendsto_slope.mp hp1_diff.hasDerivAt
    have h6 : deriv p1 0 = 6 :=
      tendsto_nhds_unique (hlim.mono_left (nhdsWithin_mono 0 fun _ hx ↦
        (Set.mem_Ioi.mp hx).ne')) hR
    have h0 : deriv p1 0 = 0 :=
      tendsto_nhds_unique (hlim.mono_left (nhdsWithin_mono 0 fun _ hx ↦
        (Set.mem_Iio.mp hx).ne)) hL
    linarith
  have hu_nonzero : semiDiscreteFourier b₁ u (1 / 2) 0 ≠ 0 := by
    have hsumm : Summable fun m : Fin 1 → ℤ ↦ ‖u (latticePoint b₁ (1 / 2) m)‖ :=
      summable_latticePoint_of_contDiff_integrable_iteratedFDeriv b₁ (by norm_num)
        (hu_cd2.of_le (by simp)) fun n hn ↦
          ((hu_cd2.of_le (by exact_mod_cast (hn.trans (by simp : Fintype.card (Fin 1) ≤ 2)))
            ).continuous_iteratedFDeriv le_rfl).integrable_of_hasCompactSupport
              (hu_cpt.iteratedFDeriv n)
    have hterm_nonneg (m : Fin 1 → ℤ) :
        0 ≤ (u (latticePoint b₁ (1 / 2) m) *
          Complex.exp (-((⟪latticePoint b₁ (1 / 2) m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re := by
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
        mul_one, u, Complex.ofReal_re]
      refine mul_nonneg χ.nonneg ?_
      dsimp [p3]; split_ifs <;> positivity
    have hlat1 : latticePoint b₁ (1 / 2) (fun _ ↦ 1) = (1 / 2 : ℝ) := by
      have h1 : b₁ (0 : Fin 1) = 1 := OrthonormalBasis.singleton_apply (i := (0 : Fin 1))
      rw [latticePoint_eq_smul_sum]
      simp [h1]
    have hpos1 : 0 < (u (latticePoint b₁ (1 / 2) (fun _ ↦ 1)) *
        Complex.exp (-((⟪latticePoint b₁ (1 / 2) (fun _ ↦ 1), (0 : ℝ)⟫_ℝ : ℂ) *
          Complex.I))).re := by
      rw [hlat1]
      have hχ1 : χ (1 / 2 : ℝ) = 1 := χ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by norm_num)]; norm_num)
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
        mul_one, u, Complex.ofReal_re, hχ1, one_mul]
      dsimp [p3]
      norm_num
    have hsum_re : Summable fun m : Fin 1 → ℤ ↦
        (u (latticePoint b₁ (1 / 2) m) *
          Complex.exp (-((⟪latticePoint b₁ (1 / 2) m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re := by
      refine Summable.of_nonneg_of_le hterm_nonneg (fun m ↦ ?_) hsumm
      simpa [norm_mul, Complex.norm_exp] using Complex.re_le_norm _
    have htsum_pos : 0 < ∑' m : Fin 1 → ℤ,
        (u (latticePoint b₁ (1 / 2) m) *
          Complex.exp (-((⟪latticePoint b₁ (1 / 2) m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re :=
      hpos1.trans_le (hsum_re.le_tsum (fun _ ↦ 1) fun m _ ↦ hterm_nonneg m)
    have hre_eq : (semiDiscreteFourier b₁ u (1 / 2) 0).re =
        (1 / 2 : ℝ) * ∑' m : Fin 1 → ℤ,
          (u (latticePoint b₁ (1 / 2) m) *
            Complex.exp (-((⟪latticePoint b₁ (1 / 2) m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I))).re := by
      rw [semiDiscreteFourier_def, Fintype.card_unique, pow_one, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hmap := Complex.reCLM.map_tsum (Summable.of_norm (f := fun m : Fin 1 → ℤ ↦
        u (latticePoint b₁ (1 / 2) m) *
          Complex.exp (-((⟪latticePoint b₁ (1 / 2) m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I)))
        (by simpa [norm_mul, Complex.norm_exp] using hsumm))
      simpa using hmap
    intro hz
    have : (semiDiscreteFourier b₁ u (1 / 2) 0).re = 0 := by rw [hz]; simp
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) htsum_pos]
  refine ⟨u, hu_cd2, hu_cpt, hu_not_cd3, hu_nonzero, fun {h} hh ξ ↦ ?_⟩
  exact semiDiscreteFourier_eq_tsum_continuousFourierPhys_of_contDiff_hasCompactSupport
    b₁ hu_cd2 hu_cpt (by simp : Fintype.card (Fin 1) < 2) hh ξ

end NonSchwartzC2cWitness

section SharpnessEuclidean

private lemma continuous_deriv_of_contDiff_witness {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by
  have h : deriv f = fun x ↦ fderiv ℝ f x 1 := funext fun x ↦ by
    have hd := (hf.differentiable one_ne_zero x).hasDerivAt
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **Sharpness in arbitrary positive dimension `1 ≤ d`**: for every `d ≥ 1` (`1 ≤ d`, so
`ϱ = 1 ≤ d`), there exists a continuous, compactly supported `u : EuclideanSpace ℝ (Fin d) → ℂ`
in `L² ∩ W^{1,1}` whose distributional partial derivatives of order `1` are integrable, yet its
dual-lattice Fourier series diverges and `semiDiscreteFourier b u 1 0 ≠ ∑' j, ...`. -/
theorem exists_sharpness_aliasing_euclidean_of_pos (d : ℕ) (hd : 0 < d) :
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    ∃ u : EuclideanSpace ℝ (Fin d) → ℂ, ∃ g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ,
      Continuous u ∧ HasCompactSupport u ∧ Integrable u volume ∧ MemLp u 2 volume ∧
      (∀ k : Fin d → ℕ, (∑ i : Fin d, k i) = 1 →
        HasDistributionalMultiDeriv b u k (g k) ∧ Integrable (g k) volume) ∧
      ¬ Summable (fun j : Fin d → ℤ ↦
        continuousFourierPhys u (latticePoint b (2 * Real.pi) j)) ∧
      semiDiscreteFourier b u 1 0 ≠
        ∑' j : Fin d → ℤ, continuousFourierPhys u (latticePoint b (2 * Real.pi) j) := by
  classical
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let b := EuclideanSpace.basisFun (Fin (d' + 1)) ℝ
  let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
  obtain ⟨u₁, g₁, hu₁_cont, hu₁_cpt, hu₁_int, _, hdist₁, hg₁_int, hu₁_0, hu₁_m, hnot_nat₁, _, _⟩ :=
    exists_sharpness_1d_witness
  let i₀ : Fin (d' + 1) := 0
  let χ := TauCeti.latticeBump₁
  have hχ_cont : Continuous χ := (TauCeti.contDiff_latticeBump₁ (k := 0)).continuous
  have hχ_cpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun x hx ↦
        abs_le.mp (TauCeti.abs_lt_one_of_latticeBump₁_ne_zero (Function.mem_support.mp hx)).le
  have hχ_int : ∫ x : ℝ, (χ x : ℂ) = 1 := by
    have hzero_out : ∀ x ∉ Set.Ioc (-1 : ℝ) 1, (χ x : ℂ) = 0 := by
      intro x hx
      simp only [Set.mem_Ioc, not_and, not_le] at hx
      have h1 : 1 ≤ |x| := by
        by_cases hle : x ≤ -1
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans (by linarith [hx (lt_of_not_ge hle)]) (le_abs_self x)
      simp [χ, TauCeti.latticeBump₁_eq_zero_of_one_le_abs h1]
    have hIoc : ∫ x : ℝ, (χ x : ℂ) = ∫ x in (-1 : ℝ)..1, (χ x : ℂ) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
    have hc : Continuous fun x : ℝ ↦ (χ x : ℂ) := Complex.continuous_ofReal.comp hχ_cont
    rw [hIoc, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
    have hshift := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ (χ x : ℂ)) 1
      (a := 0) (b := 1)
    simp only [zero_sub, sub_self] at hshift
    rw [← hshift, ← intervalIntegral.integral_add]
    · have h1 : ∫ t in (0 : ℝ)..1, ((χ (t - 1) : ℂ) + (χ t : ℂ)) = ∫ _t in (0 : ℝ)..1, (1 : ℂ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hsum : χ (t - 1) + χ t = 1 := by
          dsimp only [χ]
          rw [TauCeti.latticeBump₁_def, TauCeti.latticeBump₁_def]
          have ha : Real.smoothTransition (t - 1 + 1) = Real.smoothTransition t := by ring_nf
          have hb : Real.smoothTransition (t + 1) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith [ht.1])
          have hc' : Real.smoothTransition (t - 1) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
          rw [ha, hb, hc']; ring
        exact_mod_cast hsum
      rw [h1]; simp
    · exact (hc.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1
    · exact hc.intervalIntegrable 0 1
  have hdχ_int : Integrable (fun x : ℝ ↦ ((deriv χ x : ℝ) : ℂ)) volume := by
    have hc : Continuous fun x : ℝ ↦ ((deriv χ x : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_deriv_of_contDiff_witness (TauCeti.contDiff_latticeBump₁ (k := 1)))
    have hcs : HasCompactSupport fun x : ℝ ↦ ((deriv χ x : ℝ) : ℂ) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra hnot
      have hlt : 1 < |x| := by
        rw [Set.mem_Icc, not_and, not_le] at hnot
        by_cases h1 : x < -1
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
        · exact lt_of_lt_of_le (by linarith [hnot (by linarith)]) (le_abs_self x)
      have hev : χ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with y hy
        exact TauCeti.latticeBump₁_eq_zero_of_one_le_abs (le_of_lt hy)
      have hd0 : deriv χ x = 0 := by rw [hev.deriv_eq]; simp
      exact hx (by simp [χ, hd0])
    exact hc.integrable_of_hasCompactSupport hcs
  let coord (i : Fin (d' + 1)) (t : ℝ) : ℂ := if i = i₀ then u₁ t else (χ t : ℂ)
  let u : EuclideanSpace ℝ (Fin (d' + 1)) → ℂ := fun x ↦ ∏ i : Fin (d' + 1), coord i (x i)
  let g_coord (j i : Fin (d' + 1)) (t : ℝ) : ℂ :=
    if i = j then (if j = i₀ then g₁ t else ((deriv χ t : ℝ) : ℂ)) else coord i t
  let g : (Fin (d' + 1) → ℕ) → EuclideanSpace ℝ (Fin (d' + 1)) → ℂ := fun k x ↦
    if h : ∃ j : Fin (d' + 1), k = Pi.single j 1 then
      ∏ i : Fin (d' + 1), g_coord (Classical.choose h) i (x i)
    else 0
  have hcoord_cont (i : Fin (d' + 1)) : Continuous (coord i) := by
    by_cases hi : i = i₀
    · simpa [coord, hi] using hu₁_cont
    · simpa only [coord, hi, ↓reduceIte, Function.comp_def] using
        Complex.continuous_ofReal.comp hχ_cont
  have hcoord_cpt (i : Fin (d' + 1)) : HasCompactSupport (coord i) := by
    by_cases hi : i = i₀
    · simpa [coord, hi] using hu₁_cpt
    · simpa only [coord, hi, ↓reduceIte, Function.comp_def] using
        hχ_cpt.comp_left Complex.ofReal_zero
  have hcoord_int (i : Fin (d' + 1)) : Integrable (coord i) volume :=
    (hcoord_cont i).integrable_of_hasCompactSupport (hcoord_cpt i)
  have hg_coord_int (j i : Fin (d' + 1)) : Integrable (g_coord j i) volume := by
    by_cases hij : i = j
    · subst hij
      by_cases hj : i = i₀
      · simpa [g_coord, hj] using hg₁_int
      · simpa [g_coord, hj] using hdχ_int
    · simpa [g_coord, hij] using hcoord_int i
  have hu_cont : Continuous u :=
    continuous_finsetProd _ fun i _ ↦ (hcoord_cont i).comp (EuclideanSpace.proj i).continuous
  have hu_cpt : HasCompactSupport u := by
    have hK_cpt : IsCompact ((WithLp.equiv 2 (Fin (d' + 1) → ℝ)).symm ''
        Set.univ.pi fun i : Fin (d' + 1) ↦ tsupport (coord i)) :=
      (isCompact_univ_pi fun i ↦ (hcoord_cpt i).isCompact).image
        (PiLp.continuous_toLp 2 fun _ : Fin (d' + 1) ↦ ℝ)
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    refine ⟨fun i ↦ x i, fun i _ ↦ ?_, rfl⟩
    by_contra hnot
    apply hx
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact image_eq_zero_of_notMem_tsupport hnot
  have hu_int : Integrable u volume := hu_cont.integrable_of_hasCompactSupport hu_cpt
  have hu_l2 : MemLp u 2 volume := hu_cont.memLp_of_hasCompactSupport hu_cpt
  have hpi_int (f : Fin (d' + 1) → ℝ → ℂ) (hf : ∀ i, Integrable (f i) volume) :
      Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦ ∏ i, f i (x i)) volume := by
    have h1 : Integrable (fun x : Fin (d' + 1) → ℝ ↦ ∏ i, f i (x i)) volume :=
      Integrable.fintype_prod hf
    have mp := PiLp.volume_preserving_toLp (Fin (d' + 1))
    rw [← mp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)).measurableEmbedding]
    exact h1
  have hderiv_ok : ∀ k : Fin (d' + 1) → ℕ, (∑ i : Fin (d' + 1), k i) = 1 →
      HasDistributionalMultiDeriv b u k (g k) ∧ Integrable (g k) volume := by
    intro k hk1
    have hex_j : ∃ j : Fin (d' + 1), k = Pi.single j 1 := by
      have hpos : ∃ j : Fin (d' + 1), 0 < k j := by
        by_contra h
        push Not at h
        have h0 : ∑ i, k i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (h i)
        omega
      obtain ⟨j, hj⟩ := hpos
      refine ⟨j, ?_⟩
      ext i
      by_cases hij : i = j
      · subst hij
        have hle1 : k i ≤ ∑ l : Fin (d' + 1), k l :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Pi.single_eq_same]; omega
      · have hle : k j + k i ≤ ∑ l : Fin (d' + 1), k l :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ i)
            (Ne.symm hij)
        simp only [Pi.single_eq_of_ne hij]; omega
    obtain ⟨j, rfl⟩ := hex_j
    have hgk_eq : g (Pi.single j 1) = fun x ↦ ∏ i : Fin (d' + 1), g_coord j i (x i) := by
      ext x
      have hex : ∃ j' : Fin (d' + 1),
          Pi.single (M := fun _ ↦ ℕ) j 1 = Pi.single (M := fun _ ↦ ℕ) j' 1 := ⟨j, rfl⟩
      have hj_eq : Classical.choose hex = j := by
        have hc := Classical.choose_spec hex
        by_contra hne
        have := congrFun hc j
        simp [hne] at this
      simp only [g, dite_eq_left hex, hj_eq]
    rw [hgk_eq]
    have hgk_int : Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        ∏ i, g_coord j i (x i)) volume := hpi_int _ (hg_coord_int j)
    refine ⟨⟨hu_int.locallyIntegrable, hgk_int.locallyIntegrable, fun φ hφ hφc ↦ ?_⟩, hgk_int⟩
    have hsum1 : ∑ i : Fin (d' + 1), Pi.single (M := fun _ ↦ ℕ) j 1 i = 1 := by
      simp [Finset.sum_pi_single']
    rw [hsum1, pow_one]
    let e_toLp : (Fin (d' + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d' + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)
    let e_split : (Fin (d' + 1) → ℝ) ≃ᵐ ℝ × (Fin d' → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) j
    have mp_all : MeasurePreserving (e_split.symm.trans e_toLp) volume volume :=
      (PiLp.volume_preserving_toLp (Fin (d' + 1))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) j).symm
    have h_int_L : Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        (φ x : ℂ) * ∏ i, g_coord j i (x i)) volume := by
      simpa [Complex.real_smul] using
        hgk_int.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have h_int_R : Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        (basisMultiDeriv (A := ℝ) b (Pi.single j 1) φ x : ℂ) * u x) volume := by
      simpa [Complex.real_smul] using
        hu_int.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          (continuous_basisMultiDeriv b (Pi.single j 1) (hφ.of_le (by simp)))
          (hasCompactSupport_basisMultiDeriv b (Pi.single j 1) hφc)
    rw [← mp_all.integral_comp' (g := fun x ↦ (φ x : ℂ) * ∏ i, g_coord j i (x i)),
      ← mp_all.integral_comp' (g := fun x ↦ (basisMultiDeriv (A := ℝ) b (Pi.single j 1) φ x : ℂ) *
        u x)]
    have hL_prod : Integrable (fun p : ℝ × (Fin d' → ℝ) ↦
        (φ ((e_split.symm.trans e_toLp) p) : ℂ) *
          ∏ i, g_coord j i (((e_split.symm.trans e_toLp) p) i))
        ((volume : Measure ℝ).prod (volume : Measure (Fin d' → ℝ))) := by
      rw [← Measure.volume_eq_prod]
      exact (mp_all.integrable_comp_emb (e_split.symm.trans e_toLp).measurableEmbedding).mpr h_int_L
    have hR_prod : Integrable (fun p : ℝ × (Fin d' → ℝ) ↦
        (basisMultiDeriv (A := ℝ) b (Pi.single j 1) φ ((e_split.symm.trans e_toLp) p) : ℂ) *
          u ((e_split.symm.trans e_toLp) p))
        ((volume : Measure ℝ).prod (volume : Measure (Fin d' → ℝ))) := by
      rw [← Measure.volume_eq_prod]
      exact (mp_all.integrable_comp_emb (e_split.symm.trans e_toLp).measurableEmbedding).mpr h_int_R
    rw [Measure.volume_eq_prod, integral_prod_symm _ hL_prod, integral_prod_symm _ hR_prod,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    let x_y : ℝ → EuclideanSpace ℝ (Fin (d' + 1)) := fun t ↦ WithLp.toLp 2 (j.insertNth t y)
    have hx_y_line (t : ℝ) : x_y t = WithLp.toLp 2 (j.insertNth 0 y) + t • b j := by
      ext i
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨q, rfl⟩
      · simp [x_y, b, EuclideanSpace.basisFun_apply]
      · simp [x_y, b, EuclideanSpace.basisFun_apply, Fin.succAbove_ne]
    have hx_y_deriv (t : ℝ) : HasDerivAt x_y (b j) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (j.insertNth 0 y) + s • b j) (b j) t := by
        simpa using ((hasDerivAt_id t).smul_const (b j)).const_add (WithLp.toLp 2 (j.insertNth 0 y))
      simpa only [← hx_y_line] using h1
    let φ_y : ℝ → ℝ := fun t ↦ φ (x_y t)
    have hφy_cd : ContDiff ℝ ∞ φ_y := by
      have hline : ContDiff ℝ ∞ x_y := by
        have : x_y = fun t : ℝ ↦ WithLp.toLp 2 (j.insertNth 0 y) + t • b j := funext hx_y_line
        rw [this]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      exact hφ.comp hline
    have hφy_cpt : HasCompactSupport φ_y := by
      obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall
        (0 : EuclideanSpace ℝ (Fin (d' + 1)))
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R)
        fun t ht ↦ ?_
      rw [Function.mem_support] at ht
      have hx_supp : x_y t ∈ tsupport φ := subset_tsupport φ ht
      have hx_ball := mem_closedBall_zero_iff.mp (hR hx_supp)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have hle : |t| ≤ ‖x_y t‖ := by
        have h1 := PiLp.norm_apply_le (x_y t) j
        simpa [x_y, Real.norm_eq_abs] using h1
      exact hle.trans hx_ball
    have hd_φy (t : ℝ) : basisMultiDeriv (A := ℝ) b (Pi.single j 1) φ (x_y t) = deriv φ_y t := by
      rw [basisMultiDeriv_single]
      have hd_comp := ((hφ.differentiable (by simp)) (x_y t)).hasFDerivAt.comp_hasDerivAt t
        (hx_y_deriv t)
      exact hd_comp.deriv.symm
    let C : ℂ := ∏ q : Fin d', coord (j.succAbove q) (y q)
    have hu_split (t : ℝ) : u (x_y t) = C * coord j t := by
      dsimp only [u]
      rw [Fin.prod_univ_succAbove (fun i ↦ coord i (x_y t i)) j]
      have hrest : (∏ q : Fin d', coord (j.succAbove q) (x_y t (j.succAbove q))) = C :=
        Finset.prod_congr rfl fun q _ ↦ by simp [x_y]
      rw [hrest]
      simp [x_y, mul_comm]
    have hg_split (t : ℝ) :
        (∏ i : Fin (d' + 1), g_coord j i (x_y t i)) =
          C * (if j = i₀ then g₁ t else ((deriv χ t : ℝ) : ℂ)) := by
      rw [Fin.prod_univ_succAbove (fun i ↦ g_coord j i (x_y t i)) j]
      have hrest : (∏ q : Fin d', g_coord j (j.succAbove q) (x_y t (j.succAbove q))) = C :=
        Finset.prod_congr rfl fun q _ ↦ by
          simp [g_coord, Fin.succAbove_ne, x_y]
      rw [hrest]
      simp [g_coord, x_y, mul_comm]
    have hL_eq (t : ℝ) :
        (φ ((e_split.symm.trans e_toLp) (t, y)) : ℂ) *
          ∏ i, g_coord j i (((e_split.symm.trans e_toLp) (t, y)) i) =
          C * ((φ_y t : ℂ) * (if j = i₀ then g₁ t else ((deriv χ t : ℝ) : ℂ))) := by
      change (φ (x_y t) : ℂ) * (∏ i, g_coord j i (x_y t i)) = _
      rw [hg_split t]; simp only [φ_y]; ring
    have hR_eq (t : ℝ) :
        (basisMultiDeriv (A := ℝ) b (Pi.single j 1) φ ((e_split.symm.trans e_toLp) (t, y)) : ℂ) *
          u ((e_split.symm.trans e_toLp) (t, y)) =
          C * (((deriv φ_y t : ℝ) : ℂ) * coord j t) := by
      change (basisMultiDeriv (A := ℝ) b (Pi.single j 1) φ (x_y t) : ℂ) * u (x_y t) = _
      rw [hd_φy t, hu_split t]; ring
    simp_rw [hL_eq, hR_eq, integral_const_mul]
    rw [mul_left_comm (-1 : ℂ) C]
    congr 1
    by_cases hj : j = i₀
    · subst hj
      have hpair1 := hdist₁.integral_eq hφy_cd hφy_cpt
      have hderiv_1 (t : ℝ) :
          basisMultiDeriv (A := ℝ) (OrthonormalBasis.singleton (Fin 1) ℝ) (fun _ ↦ 1) φ_y t =
            deriv φ_y t := by
        have h1 : (fun _ : Fin 1 ↦ (1 : ℕ)) = Pi.single 0 1 := by ext i; fin_cases i; simp
        rw [h1, basisMultiDeriv_single, OrthonormalBasis.singleton_apply]
        have hd := ((hφy_cd.differentiable (by simp)) t).hasDerivAt
        rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      simp_rw [hderiv_1] at hpair1
      simpa [coord] using hpair1
    · have hχ_c : ContDiff ℝ 1 (fun t : ℝ ↦ (χ t : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (TauCeti.contDiff_latticeBump₁ (k := 1))
      have hderiv_χ (t : ℝ) :
          basisMultiDeriv (A := ℂ) b₁ (Pi.single 0 1) (fun s : ℝ ↦ (χ s : ℂ)) t =
            ((deriv χ t : ℝ) : ℂ) := by
        rw [basisMultiDeriv_single, OrthonormalBasis.singleton_apply]
        have hd := (((TauCeti.contDiff_latticeBump₁ (k := 1)).differentiable
          one_ne_zero) t).hasDerivAt
        have hdc : HasDerivAt (fun s : ℝ ↦ (χ s : ℂ)) ((deriv χ t : ℝ) : ℂ) t :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
        rw [hdc.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      have hdist_χ := hasDistributionalMultiDeriv_of_contDiff b₁ (k := Pi.single 0 1)
        (by simpa [Finset.sum_pi_single'] using hχ_c)
      have hpair_χ := hdist_χ.integral_eq hφy_cd hφy_cpt
      have hderiv_1 (t : ℝ) :
          basisMultiDeriv (A := ℝ) b₁ (Pi.single 0 1) φ_y t = deriv φ_y t := by
        rw [basisMultiDeriv_single, OrthonormalBasis.singleton_apply]
        have hd := ((hφy_cd.differentiable (by simp)) t).hasDerivAt
        rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      simp_rw [hderiv_1, hderiv_χ] at hpair_χ
      simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, pow_one] at hpair_χ
      simpa [coord, hj] using hpair_χ
  have hu_fourier (n : ℕ) :
      continuousFourierPhys u (latticePoint b (2 * Real.pi) (Pi.single i₀ (n : ℤ))) =
        continuousFourierPhys u₁ (latticePoint b₁ (2 * Real.pi) (fun _ ↦ (n : ℤ))) := by
    let e_toLp : (Fin (d' + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d' + 1)) :=
      MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)
    have mp := PiLp.volume_preserving_toLp (Fin (d' + 1))
    rw [continuousFourierPhys_def, ← mp.integral_comp e_toLp.measurableEmbedding]
    have hlat_eq :
        latticePoint b (2 * Real.pi) (Pi.single i₀ (n : ℤ)) =
          WithLp.toLp 2 (fun i ↦ if i = i₀ then 2 * Real.pi * (n : ℝ) else 0) := by
      rw [latticePoint_basisFun_eq]
      congr 1; ext i
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    have hlat1_eq : latticePoint b₁ (2 * Real.pi) (fun _ ↦ (n : ℤ)) = 2 * Real.pi * (n : ℝ) := by
      have h1 : b₁ (0 : Fin 1) = 1 := OrthonormalBasis.singleton_apply (i := (0 : Fin 1))
      rw [latticePoint_eq_smul_sum]; simp [h1]
    have hprod_fun (x : Fin (d' + 1) → ℝ) :
        Complex.exp (-((⟪e_toLp x, latticePoint b (2 * Real.pi) (Pi.single i₀ (n : ℤ))⟫_ℝ : ℂ) *
            Complex.I)) * u (e_toLp x) =
          ∏ i : Fin (d' + 1),
            (if i = i₀ then
              Complex.exp (-((⟪x i, 2 * Real.pi * (n : ℝ)⟫_ℝ : ℂ) * Complex.I)) * u₁ (x i)
            else (χ (x i) : ℂ)) := by
      have hinner : ⟪e_toLp x, latticePoint b (2 * Real.pi) (Pi.single i₀ (n : ℤ))⟫_ℝ =
          x i₀ * (2 * Real.pi * (n : ℝ)) := by
        rw [hlat_eq]
        simp [e_toLp, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
      have hexp : Complex.exp (-((⟪e_toLp x, latticePoint b (2 * Real.pi)
            (Pi.single i₀ (n : ℤ))⟫_ℝ : ℂ) * Complex.I)) =
          Complex.exp (-((⟪x i₀, 2 * Real.pi * (n : ℝ)⟫_ℝ : ℂ) * Complex.I)) := by
        rw [hinner]; simp [RCLike.inner_apply, mul_comm]
      rw [hexp, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i₀)]
      have hu_split : u (e_toLp x) = u₁ (x i₀) *
          ∏ i ∈ Finset.univ \ {i₀}, (χ (x i) : ℂ) := by
        dsimp only [u]
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i₀)]
        refine congr_arg₂ (· * ·) (by simp [e_toLp, coord]) ?_
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := by simpa using (Finset.mem_sdiff.mp hi).2
        simp [e_toLp, coord, hne]
      have hrest : (∏ i ∈ Finset.univ \ {i₀},
          if i = i₀ then Complex.exp (-((⟪x i, 2 * Real.pi * (n : ℝ)⟫_ℝ : ℂ) * Complex.I)) *
            u₁ (x i) else (χ (x i) : ℂ)) =
          ∏ i ∈ Finset.univ \ {i₀}, (χ (x i) : ℂ) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := by simpa using (Finset.mem_sdiff.mp hi).2
        simp [hne]
      rw [hu_split, hrest]
      simp only [↓reduceIte]
      ring
    have hfun_eq : (fun x : Fin (d' + 1) → ℝ ↦
        (fun z ↦ Complex.exp (-((⟪z, latticePoint b (2 * Real.pi)
          (Pi.single i₀ (n : ℤ))⟫_ℝ : ℂ) * Complex.I)) * u z) (WithLp.toLp 2 x)) =
        fun x : Fin (d' + 1) → ℝ ↦ ∏ i : Fin (d' + 1),
          (if i = i₀ then
            Complex.exp (-((⟪x i, 2 * Real.pi * (n : ℝ)⟫_ℝ : ℂ) * Complex.I)) * u₁ (x i)
          else (χ (x i) : ℂ)) := funext hprod_fun
    rw [hfun_eq, integral_fintype_prod_volume_eq_prod
      (f := fun i (t : ℝ) ↦ if i = i₀ then
        Complex.exp (-((⟪t, 2 * Real.pi * (n : ℝ)⟫_ℝ : ℂ) * Complex.I)) * u₁ t else (χ t : ℂ)),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hrest : (∏ i ∈ Finset.univ \ {i₀}, ∫ t : ℝ,
        if i = i₀ then Complex.exp (-((⟪t, 2 * Real.pi * (n : ℝ)⟫_ℝ : ℂ) * Complex.I)) * u₁ t
        else (χ t : ℂ)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i ≠ i₀ := by simpa using (Finset.mem_sdiff.mp hi).2
      simpa [hne] using hχ_int
    rw [hrest, mul_one, hlat1_eq, continuousFourierPhys_def]
  have hnot_summ : ¬ Summable fun j : Fin (d' + 1) → ℤ ↦
      continuousFourierPhys u (latticePoint b (2 * Real.pi) j) := by
    intro hsum
    apply hnot_nat₁
    have h1 : Summable fun n : ℕ ↦
        continuousFourierPhys u (latticePoint b (2 * Real.pi) (Pi.single i₀ (n : ℤ))) :=
      hsum.comp_injective fun m n hmn ↦ by
        have := congrFun hmn i₀
        simpa using this
    exact h1.congr fun n ↦ hu_fourier n
  have hsemi : semiDiscreteFourier b u 1 0 = 1 := by
    rw [semiDiscreteFourier_def, one_pow, Complex.ofReal_one, one_mul]
    have hsingle : ∀ m : Fin (d' + 1) → ℤ, m ≠ 0 →
        u (latticePoint b 1 m) *
          Complex.exp (-((⟪latticePoint b 1 m, (0 : EuclideanSpace ℝ (Fin (d' + 1)))⟫_ℝ : ℂ) *
            Complex.I)) = 0 := by
      intro m hm
      have hex : ∃ i : Fin (d' + 1), m i ≠ 0 := by
        by_contra h
        push Not at h
        exact hm (funext h)
      obtain ⟨i, hi⟩ := hex
      have h1le : 1 ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      have hχ0 : χ (m i : ℝ) = 0 := TauCeti.latticeBump₁_eq_zero_of_one_le_abs h1le
      have hcoord0 : coord i (latticePoint b 1 m i) = 0 := by
        have hlat_i : latticePoint b 1 m i = (m i : ℝ) := by
          simp [b, latticePoint_basisFun_apply]
        rw [hlat_i]
        by_cases hii : i = i₀
        · subst hii; simp [coord, hu₁_m (m i₀) hi]
        · simp [coord, hii, hχ0]
      have hu0 : u (latticePoint b 1 m) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hcoord0
      simp [hu0]
    rw [tsum_eq_single (0 : Fin (d' + 1) → ℤ) hsingle]
    have hχ0 : χ 0 = 1 := by
      simp [χ, TauCeti.latticeBump₁_def, Real.smoothTransition.one_of_one_le le_rfl,
        Real.smoothTransition.zero_of_nonpos le_rfl]
    have hu0 : u 0 = 1 := by
      dsimp only [u]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hii : i = i₀
      · subst hii; simp [coord, hu₁_0]
      · simp [coord, hii, hχ0]
    simp [latticePoint_zero, hu0]
  refine ⟨u, g, hu_cont, hu_cpt, hu_int, hu_l2, hderiv_ok, hnot_summ, ?_⟩
  rw [hsemi, tsum_eq_zero_of_not_summable hnot_summ]
  exact one_ne_zero

end SharpnessEuclidean

end MeasureTheory
