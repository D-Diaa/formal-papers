module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SubharmonicStrip

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smoothed Green–Riesz Representation on Periodic Horizontal Strips

This module proves the 1D Fourier–ODE Green's identity on $[-R, R]$ and the Abel-smoothed
logarithmic Riesz potential representation for `Dynamics.PeriodicSubharmonicStrip`.

## Main declarations

- `Dynamics.uHat`, `Dynamics.rhoHat`, `Dynamics.greenKernel1D`, `Dynamics.greenRem`
- `Dynamics.uHat_green_eq`, `Dynamics.summable_norm_uHat`, `Dynamics.hasSum_u_sub_uHat0`
- `Dynamics.abelProfile`, `Dynamics.exists_abel_approx`, `Dynamics.tsum_exp_div_eq_neg_log`,
  `Dynamics.abelProfile_repr`
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Interval

namespace Dynamics

/-! ### 1. 1D Fourier–ODE Green's Identity on `[-R, R]` -/

section FourierGreen

/-- The $k$-th horizontal Fourier coefficient
$\hat{u}_k(y) = \int_0^1 e^{-2\pi i k x} u(x, y)\,dx$. -/
noncomputable def uHat {R B : ℝ} (D : PeriodicSubharmonicStrip R B) (k : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.u x y : ℂ)

/-- The $k$-th horizontal Fourier coefficient
$\hat{\rho}_k(y) = \int_0^1 e^{-2\pi i k x} \rho(x, y)\,dx$. -/
noncomputable def rhoHat {R B : ℝ} (D : PeriodicSubharmonicStrip R B) (k : ℤ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.rho x y : ℂ)

/-- One-dimensional Green's kernel
$G_\lambda(y) = \frac{\sinh(\lambda(R - |y|))}{2\lambda\cosh(\lambda R)}$. -/
noncomputable def greenKernel1D (R lam y : ℝ) : ℝ :=
  Real.sinh (lam * (R - |y|)) / (2 * lam * Real.cosh (lam * R))

@[simp]
theorem greenKernel1D_zero (R y : ℝ) : greenKernel1D R 0 y = 0 := by
  simp [greenKernel1D]

/-- Smooth boundary correction $E_\lambda(y)$ in
$G_\lambda(y) = \frac{e^{-\lambda |y|} - E_\lambda(y)}{2\lambda}$. -/
noncomputable def greenRem (R lam y : ℝ) : ℝ :=
  Real.exp (-lam * R) * (Real.exp (-lam * (R - |y|)) + Real.exp (-lam * (R + |y|))) /
    (1 + Real.exp (-2 * lam * R))

theorem greenKernel1D_eq {R lam y : ℝ} (hlam : 0 < lam) :
    greenKernel1D R lam y = (Real.exp (-lam * |y|) - greenRem R lam y) / (2 * lam) := by
  dsimp only [greenKernel1D, greenRem]
  rw [Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (lam * (R - |y|)) = Real.exp (lam * R) * Real.exp (-lam * |y|) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(lam * (R - |y|))) = Real.exp (-lam * R) * Real.exp (lam * |y|) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-2 * lam * R) = Real.exp (-lam * R) * Real.exp (-lam * R) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-(lam * R)) = Real.exp (-lam * R) := by congr 1; ring
  have h5 : Real.exp (-lam * (R - |y|)) = Real.exp (-lam * R) * Real.exp (lam * |y|) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : Real.exp (-lam * (R + |y|)) = Real.exp (-lam * R) * Real.exp (-lam * |y|) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 : Real.exp (lam * R) * Real.exp (-lam * R) = 1 := by
    rw [← Real.exp_add]; simp
  rw [h1, h2, h3, h4, h5, h6]
  have hpos1 : 0 < Real.exp (lam * R) + Real.exp (-lam * R) := by positivity
  have hpos2 : 0 < 1 + Real.exp (-lam * R) * Real.exp (-lam * R) := by positivity
  set eR := Real.exp (lam * R)
  set emR := Real.exp (-lam * R)
  set ey := Real.exp (lam * |y|)
  set emy := Real.exp (-lam * |y|)
  field_simp [hlam.ne', hpos1.ne', hpos2.ne']
  linear_combination (emR * ey + emR * emy) * h7

theorem greenRem_bounds {R lam y : ℝ} (hlam : 0 < lam) (hy : y ∈ Icc (-R) R) :
    0 ≤ greenRem R lam y ∧ greenRem R lam y ≤ 2 * Real.exp (-lam * R) := by
  dsimp only [greenRem]
  have habs : |y| ≤ R := abs_le.mpr hy
  have h1 : Real.exp (-lam * (R - |y|)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-lam * (R + |y|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg y])
  have hden : 1 ≤ 1 + Real.exp (-2 * lam * R) := by linarith [Real.exp_pos (-2 * lam * R)]
  constructor
  · positivity
  · calc Real.exp (-lam * R) * (Real.exp (-lam * (R - |y|)) + Real.exp (-lam * (R + |y|))) /
            (1 + Real.exp (-2 * lam * R))
        ≤ Real.exp (-lam * R) * (1 + 1) / 1 := by gcongr
      _ = 2 * Real.exp (-lam * R) := by ring

private lemma uHat_eq_fourierCoeffOn {R B : ℝ} (D : PeriodicSubharmonicStrip R B)
    (k : ℤ) (y : ℝ) :
    uHat D k y = fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (D.u x y : ℂ)) k := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_smul, smul_eq_mul, fourier_coe_apply, div_one]
  dsimp only [uHat]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2; push_cast; ring

private lemma fourier_uxx_eq {R B : ℝ} (D : PeriodicSubharmonicStrip R B)
    {k : ℤ} (hk : k ≠ 0) {y : ℝ} (hy : y ∈ Ioo (-(2 * R)) (2 * R)) :
    (∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uxx x y : ℂ)) =
      -(((2 * π * (k : ℝ)) ^ 2 : ℝ) : ℂ) * uHat D k y := by
  have hfc_eq : ∀ g : ℝ → ℝ,
      (∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (g x : ℂ)) =
        fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (g x : ℂ)) k := fun g ↦ by
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, one_smul, smul_eq_mul, fourier_coe_apply, div_one]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 2; push_cast; ring
  rw [hfc_eq (fun x ↦ D.uxx x y), uHat_eq_fourierCoeffOn]
  have hcont_ux : ContinuousOn (fun x : ℝ ↦ (D.ux x y : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      D.hcont_ux.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ ↦ ⟨trivial, hy⟩)
  have hcont_uxx : ContinuousOn (fun x : ℝ ↦ (D.uxx x y : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      D.hcont_uxx.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ ↦ ⟨trivial, hy⟩)
  have h1 := fourierCoeffOn_of_hasDerivAt zero_lt_one hk
    (f := fun x : ℝ ↦ (D.u x y : ℂ)) (f' := fun x : ℝ ↦ (D.ux x y : ℂ))
    (fun x _ ↦ (D.hderiv_x x y hy).ofReal_comp)
    (hcont_ux.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have h2 := fourierCoeffOn_of_hasDerivAt zero_lt_one hk
    (f := fun x : ℝ ↦ (D.ux x y : ℂ)) (f' := fun x : ℝ ↦ (D.uxx x y : ℂ))
    (fun x _ ↦ (D.hderiv_xx x y hy).ofReal_comp)
    (hcont_uxx.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hu01 : D.u 1 y = D.u 0 y := by simpa using D.hper y hy 0
  have hux01 : D.ux 1 y = D.ux 0 y := by simpa using D.hper_x y hy 0
  simp only [hu01, sub_self, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
    sub_zero, one_mul] at h1
  simp only [hux01, sub_self, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
    sub_zero, one_mul] at h2
  have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden_ne : (-2 * (π : ℂ) * I * (k : ℂ)) ≠ 0 := by
    simp [hk_ne, hpi_ne, Complex.I_ne_zero]
  rw [h2] at h1
  have h3 : fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (D.uxx x y : ℂ)) k =
      (-2 * (π : ℂ) * I * (k : ℂ)) ^ 2 *
        fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (D.u x y : ℂ)) k := by
    rw [h1]; field_simp [hden_ne]
  rw [h3]
  congr 1
  push_cast
  calc (-2 * (π : ℂ) * I * (k : ℂ)) ^ 2
      = 4 * (π : ℂ) ^ 2 * (k : ℂ) ^ 2 * I ^ 2 := by ring
    _ = -(2 * (π : ℂ) * (k : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring

private lemma green_ibp_y {R B : ℝ} (D : PeriodicSubharmonicStrip R B)
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    (∫ y in (-R)..R, greenKernel1D R lam y * D.uyy x y) =
      (D.u x R + D.u x (-R)) / (2 * Real.cosh (lam * R)) - D.u x 0 +
        lam ^ 2 * ∫ y in (-R)..R, greenKernel1D R lam y * D.u x y := by
  have hR := D.hR
  have hsub : Icc (-R) R ⊆ Ioo (-(2 * R)) (2 * R) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcosh_pos : 0 < Real.cosh (lam * R) := Real.cosh_pos _
  let ψp : ℝ → ℝ := fun y ↦ Real.sinh (lam * (R - y)) / (2 * lam * Real.cosh (lam * R))
  let ψp' : ℝ → ℝ := fun y ↦ -Real.cosh (lam * (R - y)) / (2 * Real.cosh (lam * R))
  let ψm : ℝ → ℝ := fun y ↦ Real.sinh (lam * (R + y)) / (2 * lam * Real.cosh (lam * R))
  let ψm' : ℝ → ℝ := fun y ↦ Real.cosh (lam * (R + y)) / (2 * Real.cosh (lam * R))
  have hψp_d : ∀ y, HasDerivAt ψp (ψp' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun s ↦ lam * (R - s)) (-lam) y := by
      simpa using ((hasDerivAt_id y).const_sub R).const_mul lam
    convert (h1.sinh).div_const (2 * lam * Real.cosh (lam * R)) using 1
    dsimp only [ψp']; field_simp [hlam.ne', hcosh_pos.ne']
  have hψp'_d : ∀ y, HasDerivAt ψp' (lam ^ 2 * ψp y) y := fun y ↦ by
    have h1 : HasDerivAt (fun s ↦ lam * (R - s)) (-lam) y := by
      simpa using ((hasDerivAt_id y).const_sub R).const_mul lam
    convert ((h1.cosh).neg).div_const (2 * Real.cosh (lam * R)) using 1
    dsimp only [ψp]; field_simp [hlam.ne', hcosh_pos.ne']
  have hψm_d : ∀ y, HasDerivAt ψm (ψm' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun s ↦ lam * (R + s)) lam y := by
      simpa using ((hasDerivAt_id y).const_add R).const_mul lam
    convert (h1.sinh).div_const (2 * lam * Real.cosh (lam * R)) using 1
    dsimp only [ψm']; field_simp [hlam.ne', hcosh_pos.ne']
  have hψm'_d : ∀ y, HasDerivAt ψm' (lam ^ 2 * ψm y) y := fun y ↦ by
    have h1 : HasDerivAt (fun s ↦ lam * (R + s)) lam y := by
      simpa using ((hasDerivAt_id y).const_add R).const_mul lam
    convert (h1.cosh).div_const (2 * Real.cosh (lam * R)) using 1
    dsimp only [ψm]; field_simp [hlam.ne', hcosh_pos.ne']
  have hcont_uyy : ContinuousOn (fun y ↦ D.uyy x y) (Icc (-R) R) :=
    D.hcont_uyy.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨trivial, hsub hy⟩)
  have hcont_uy : ContinuousOn (fun y ↦ D.uy x y) (Icc (-R) R) :=
    D.hcont_uy.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨trivial, hsub hy⟩)
  have hcont_u : ContinuousOn (fun y ↦ D.u x y) (Icc (-R) R) :=
    D.hcont_u.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨trivial, hsub hy⟩)
  have hsubR : uIcc (0 : ℝ) R ⊆ Icc (-R) R := by
    rw [uIcc_of_le hR.le]; exact fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hsubL : uIcc (-R) (0 : ℝ) ⊆ Icc (-R) R := by
    rw [uIcc_of_le (by linarith)]; exact fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  have hr_ibp : (∫ y in (0 : ℝ)..R, ψp y * D.uyy x y) =
      -ψp 0 * D.uy x 0 + D.u x R / (2 * Real.cosh (lam * R)) - (1 / 2) * D.u x 0 +
        lam ^ 2 * ∫ y in (0 : ℝ)..R, ψp y * D.u x y := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := R) (u := ψp) (u' := ψp')
      (v := fun y ↦ D.uy x y) (v' := fun y ↦ D.uyy x y)
      (fun y _ ↦ hψp_d y)
      (fun y hy ↦ D.hderiv_yy x y (hsub (hsubR hy)))
      ((by dsimp only [ψp']; fun_prop : Continuous ψp').intervalIntegrable _ _)
      (hcont_uyy.mono hsubR).intervalIntegrable
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := R) (u := ψp') (u' := fun y ↦ lam ^ 2 * ψp y)
      (v := fun y ↦ D.u x y) (v' := fun y ↦ D.uy x y)
      (fun y _ ↦ hψp'_d y)
      (fun y hy ↦ D.hderiv_y x y (hsub (hsubR hy)))
      ((by dsimp only [ψp]; fun_prop :
        Continuous fun y ↦ lam ^ 2 * ψp y).intervalIntegrable _ _)
      (hcont_uy.mono hsubR).intervalIntegrable
    have hψp_R : ψp R = 0 := by dsimp only [ψp]; simp
    have hψp'_R : ψp' R = -(2 * Real.cosh (lam * R))⁻¹ := by
      dsimp only [ψp']; simp [div_eq_mul_inv]
    have hψp'_0 : ψp' 0 = -(1 / 2 : ℝ) := by
      dsimp only [ψp']; rw [sub_zero]; field_simp [hcosh_pos.ne']
    have hmul_int : (∫ y in (0 : ℝ)..R, (lam ^ 2 * ψp y) * D.u x y) =
        lam ^ 2 * ∫ y in (0 : ℝ)..R, ψp y * D.u x y := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [h1, h2, hψp_R, hψp'_R, hψp'_0, hmul_int]
    field_simp [hcosh_pos.ne']; ring
  have hl_ibp : (∫ y in (-R)..(0 : ℝ), ψm y * D.uyy x y) =
      ψm 0 * D.uy x 0 + D.u x (-R) / (2 * Real.cosh (lam * R)) - (1 / 2) * D.u x 0 +
        lam ^ 2 * ∫ y in (-R)..(0 : ℝ), ψm y * D.u x y := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := 0) (u := ψm) (u' := ψm')
      (v := fun y ↦ D.uy x y) (v' := fun y ↦ D.uyy x y)
      (fun y _ ↦ hψm_d y)
      (fun y hy ↦ D.hderiv_yy x y (hsub (hsubL hy)))
      ((by dsimp only [ψm']; fun_prop : Continuous ψm').intervalIntegrable _ _)
      (hcont_uyy.mono hsubL).intervalIntegrable
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := 0) (u := ψm') (u' := fun y ↦ lam ^ 2 * ψm y)
      (v := fun y ↦ D.u x y) (v' := fun y ↦ D.uy x y)
      (fun y _ ↦ hψm'_d y)
      (fun y hy ↦ D.hderiv_y x y (hsub (hsubL hy)))
      ((by dsimp only [ψm]; fun_prop :
        Continuous fun y ↦ lam ^ 2 * ψm y).intervalIntegrable _ _)
      (hcont_uy.mono hsubL).intervalIntegrable
    have hψm_negR : ψm (-R) = 0 := by dsimp only [ψm]; simp
    have hψm'_negR : ψm' (-R) = (2 * Real.cosh (lam * R))⁻¹ := by
      dsimp only [ψm']; simp [div_eq_mul_inv]
    have hψm'_0 : ψm' 0 = 1 / 2 := by
      dsimp only [ψm']; rw [add_zero]; field_simp [hcosh_pos.ne']
    have hmul_int : (∫ y in (-R)..(0 : ℝ), (lam ^ 2 * ψm y) * D.u x y) =
        lam ^ 2 * ∫ y in (-R)..(0 : ℝ), ψm y * D.u x y := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [h1, h2, hψm_negR, hψm'_negR, hψm'_0, hmul_int]
    field_simp [hcosh_pos.ne']; ring
  have hG_cont : Continuous (greenKernel1D R lam) := by
    change Continuous fun y ↦ Real.sinh (lam * (R - |y|)) / (2 * lam * Real.cosh (lam * R))
    fun_prop
  have hsplit_uyy : (∫ y in (-R)..R, greenKernel1D R lam y * D.uyy x y) =
      (∫ y in (-R)..(0 : ℝ), ψm y * D.uyy x y) +
        (∫ y in (0 : ℝ)..R, ψp y * D.uyy x y) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hG_cont.continuousOn.mul hcont_uyy).mono hsubL |>.intervalIntegrable (μ := volume))
      ((hG_cont.continuousOn.mul hcont_uyy).mono hsubR |>.intervalIntegrable (μ := volume))
    dsimp only [Pi.mul_apply] at hadd
    rw [← hadd]
    congr 1
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith)] at hy
      dsimp only [greenKernel1D, ψm]; rw [abs_of_nonpos hy.2, sub_neg_eq_add]
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hR.le] at hy
      dsimp only [greenKernel1D, ψp]; rw [abs_of_nonneg hy.1]
  have hsplit_u : (∫ y in (-R)..R, greenKernel1D R lam y * D.u x y) =
      (∫ y in (-R)..(0 : ℝ), ψm y * D.u x y) + (∫ y in (0 : ℝ)..R, ψp y * D.u x y) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hG_cont.continuousOn.mul hcont_u).mono hsubL |>.intervalIntegrable (μ := volume))
      ((hG_cont.continuousOn.mul hcont_u).mono hsubR |>.intervalIntegrable (μ := volume))
    dsimp only [Pi.mul_apply] at hadd
    rw [← hadd]
    congr 1
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith)] at hy
      dsimp only [greenKernel1D, ψm]; rw [abs_of_nonpos hy.2, sub_neg_eq_add]
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hR.le] at hy
      dsimp only [greenKernel1D, ψp]; rw [abs_of_nonneg hy.1]
  have hψ0 : ψm 0 = ψp 0 := by dsimp only [ψm, ψp]; simp
  rw [hsplit_uyy, hsplit_u, hl_ibp, hr_ibp, hψ0]
  ring

/-- Exact 1D Fourier–ODE Green's identity for all nonzero modes $k \ne 0$:
$$\hat{u}_k(0) = \frac{\hat{u}_k(R) + \hat{u}_k(-R)}{2 \cosh(2\pi |k| R)} -
  \int_{-R}^R G_{2\pi |k|}(y) \hat{\rho}_k(y)\,dy.$$ -/
theorem uHat_green_eq {R B : ℝ} (D : PeriodicSubharmonicStrip R B) {k : ℤ} (hk : k ≠ 0) :
    uHat D k 0 =
      (uHat D k R + uHat D k (-R)) / ((2 * Real.cosh (2 * π * |(k : ℝ)| * R) : ℝ) : ℂ) -
        ∫ y in (-R)..R, (greenKernel1D R (2 * π * |(k : ℝ)|) y : ℂ) * rhoHat D k y := by
  have hR := D.hR
  set lam : ℝ := 2 * π * |(k : ℝ)|
  have hk_abs_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hsub : Icc (-R) R ⊆ Ioo (-(2 * R)) (2 * R) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hG_cont : Continuous (greenKernel1D R lam) := by
    change Continuous fun y ↦ Real.sinh (lam * (R - |y|)) / (2 * lam * Real.cosh (lam * R))
    fun_prop
  have hexp_cont :
      Continuous (fun x : ℝ ↦ Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ))) := by fun_prop
  have hrho_split : ∀ y ∈ Icc (-R) R,
      rhoHat D k y = -((lam ^ 2 : ℝ) : ℂ) * uHat D k y +
        ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uyy x y : ℂ) := by
    intro y hy
    have hy' := hsub hy
    have hc1 : ContinuousOn (fun x : ℝ ↦
        Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uxx x y : ℂ)) (Icc 0 1) :=
      hexp_cont.continuousOn.mul <| Complex.continuous_ofReal.comp_continuousOn <|
        D.hcont_uxx.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ ↦ ⟨trivial, hy'⟩)
    have hc2 : ContinuousOn (fun x : ℝ ↦
        Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uyy x y : ℂ)) (Icc 0 1) :=
      hexp_cont.continuousOn.mul <| Complex.continuous_ofReal.comp_continuousOn <|
        D.hcont_uyy.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ ↦ ⟨trivial, hy'⟩)
    have hrew_rho : rhoHat D k y = ∫ x in (0 : ℝ)..1,
        (Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uxx x y : ℂ) +
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uyy x y : ℂ)) := by
      dsimp only [rhoHat]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [D.rho_eq, Complex.ofReal_add, mul_add]
    rw [hrew_rho, intervalIntegral.integral_add
      (hc1.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      (hc2.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable,
      fourier_uxx_eq D hk hy']
    congr 2; dsimp only [lam]; simp only [mul_pow, sq_abs]
  have hswap_uyy :
      (∫ y in (-R)..R, (greenKernel1D R lam y : ℂ) *
        ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uyy x y : ℂ)) =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
        ((∫ y in (-R)..R, greenKernel1D R lam y * D.uyy x y : ℝ) : ℂ) := by
    have h1 : (∫ y in (-R)..R, (greenKernel1D R lam y : ℂ) *
        ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uyy x y : ℂ)) =
        ∫ y in (-R)..R, ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
            ((greenKernel1D R lam y * D.uyy x y : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      push_cast; ring
    rw [h1]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        Complex.exp (-2 * π * I * (k : ℂ) * (p.1 : ℂ)) *
          ((greenKernel1D R lam p.2 * D.uyy p.1 p.2 : ℝ) : ℂ))
        (Icc 0 1 ×ˢ Icc (-R) R) :=
      (hexp_cont.comp continuous_fst).continuousOn.mul <|
        Complex.continuous_ofReal.comp_continuousOn <|
          (hG_cont.comp continuous_snd).continuousOn.mul
            (D.hcont_uyy.mono (Set.prod_mono (subset_univ _) hsub))
    rw [integral_integral_swap_rect zero_le_one (by linarith) hcont]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hswap_u :
      (∫ y in (-R)..R, (greenKernel1D R lam y : ℂ) * uHat D k y) =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
        ((∫ y in (-R)..R, greenKernel1D R lam y * D.u x y : ℝ) : ℂ) := by
    have h1 : (∫ y in (-R)..R, (greenKernel1D R lam y : ℂ) * uHat D k y) =
        ∫ y in (-R)..R, ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
            ((greenKernel1D R lam y * D.u x y : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [uHat]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      push_cast; ring
    rw [h1]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        Complex.exp (-2 * π * I * (k : ℂ) * (p.1 : ℂ)) *
          ((greenKernel1D R lam p.2 * D.u p.1 p.2 : ℝ) : ℂ))
        (Icc 0 1 ×ˢ Icc (-R) R) :=
      (hexp_cont.comp continuous_fst).continuousOn.mul <|
        Complex.continuous_ofReal.comp_continuousOn <|
          (hG_cont.comp continuous_snd).continuousOn.mul
            (D.hcont_u.mono (Set.prod_mono (subset_univ _) hsub))
    rw [integral_integral_swap_rect zero_le_one (by linarith) hcont]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hmain :
      (∫ y in (-R)..R, (greenKernel1D R lam y : ℂ) * rhoHat D k y) =
      (uHat D k R + uHat D k (-R)) / ((2 * Real.cosh (lam * R) : ℝ) : ℂ) - uHat D k 0 := by
    have hrew : (∫ y in (-R)..R, (greenKernel1D R lam y : ℂ) * rhoHat D k y) =
        ∫ y in (-R)..R, (-((lam ^ 2 : ℝ) : ℂ) * ((greenKernel1D R lam y : ℂ) * uHat D k y) +
          (greenKernel1D R lam y : ℂ) *
            ∫ x in (0 : ℝ)..1,
              Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uyy x y : ℂ)) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith)] at hy
      rw [hrho_split y hy]; ring
    have hc_uHat : ContinuousOn (fun y ↦ uHat D k y) (Icc (-R) R) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
          Complex.exp (-2 * π * I * (k : ℂ) * (p.2 : ℂ)) * (D.u p.2 p.1 : ℂ))
          (Icc (-R) R ×ˢ uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (hexp_cont.comp continuous_snd).continuousOn.mul <|
          Complex.continuous_ofReal.comp_continuousOn <|
            D.hcont_u.comp (continuous_snd.prodMk continuous_fst).continuousOn
              fun p hp ↦ ⟨trivial, hsub hp.1⟩
      exact continuousOn_intervalIntegral_param h1
    have hc_uyyHat : ContinuousOn (fun y ↦
        ∫ x in (0 : ℝ)..1,
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uyy x y : ℂ))
        (Icc (-R) R) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
          Complex.exp (-2 * π * I * (k : ℂ) * (p.2 : ℂ)) * (D.uyy p.2 p.1 : ℂ))
          (Icc (-R) R ×ˢ uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (hexp_cont.comp continuous_snd).continuousOn.mul <|
          Complex.continuous_ofReal.comp_continuousOn <|
            D.hcont_uyy.comp (continuous_snd.prodMk continuous_fst).continuousOn
              fun p hp ↦ ⟨trivial, hsub hp.1⟩
      exact continuousOn_intervalIntegral_param h1
    have hi1 : IntervalIntegrable (fun y ↦
        -((lam ^ 2 : ℝ) : ℂ) * ((greenKernel1D R lam y : ℂ) * uHat D k y)) volume (-R) R :=
      ((continuousOn_const.mul
        ((Complex.continuous_ofReal.comp hG_cont).continuousOn.mul hc_uHat)).mono
        (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y ↦
        (greenKernel1D R lam y : ℂ) *
          ∫ x in (0 : ℝ)..1,
            Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uyy x y : ℂ))
        volume (-R) R :=
      (((Complex.continuous_ofReal.comp hG_cont).continuousOn.mul hc_uyyHat).mono
        (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
    rw [hrew, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      hswap_uyy, hswap_u]
    have hplug :
        (∫ x in (0 : ℝ)..1, Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
          ((∫ y in (-R)..R, greenKernel1D R lam y * D.uyy x y : ℝ) : ℂ)) =
        (uHat D k R + uHat D k (-R)) / ((2 * Real.cosh (lam * R) : ℝ) : ℂ) - uHat D k 0 +
          ((lam ^ 2 : ℝ) : ℂ) * ∫ x in (0 : ℝ)..1,
            Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
              ((∫ y in (-R)..R, greenKernel1D R lam y * D.u x y : ℝ) : ℂ) := by
      have hcongr : ∀ x : ℝ,
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
            ((∫ y in (-R)..R, greenKernel1D R lam y * D.uyy x y : ℝ) : ℂ) =
          (Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.u x R : ℂ) +
            Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.u x (-R) : ℂ)) /
              ((2 * Real.cosh (lam * R) : ℝ) : ℂ) -
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.u x 0 : ℂ) +
          ((lam ^ 2 : ℝ) : ℂ) * (Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
            ((∫ y in (-R)..R, greenKernel1D R lam y * D.u x y : ℝ) : ℂ)) := fun x ↦ by
        rw [green_ibp_y D hlam_pos x]; push_cast; ring
      simp_rw [hcongr]
      have hcu : ∀ y₀ ∈ Ioo (-(2 * R)) (2 * R),
          IntervalIntegrable (fun x : ℝ ↦
            Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.u x y₀ : ℂ)) volume 0 1 :=
        fun y₀ hy₀ ↦ ((hexp_cont.continuousOn.mul <|
          Complex.continuous_ofReal.comp_continuousOn <|
          D.hcont_u.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x _ ↦ ⟨trivial, hy₀⟩)).mono
          (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      have hcG : ContinuousOn (fun x : ℝ ↦ ∫ y in (-R)..R, greenKernel1D R lam y * D.u x y)
          (Icc 0 1) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ greenKernel1D R lam p.2 * D.u p.1 p.2)
            (Icc 0 1 ×ˢ uIcc (-R) R) := by
          rw [uIcc_of_le (by linarith)]
          exact (hG_cont.comp continuous_snd).continuousOn.mul
            (D.hcont_u.mono (Set.prod_mono (subset_univ _) hsub))
        exact continuousOn_intervalIntegral_param h1
      have hiG : IntervalIntegrable (fun x : ℝ ↦
          Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) *
            ((∫ y in (-R)..R, greenKernel1D R lam y * D.u x y : ℝ) : ℂ)) volume 0 1 :=
        ((hexp_cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hcG)).mono
          (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      have hiR := hcu R (hsub ⟨by linarith, le_rfl⟩)
      have hiNegR := hcu (-R) (hsub ⟨le_rfl, by linarith⟩)
      have hi0 := hcu 0 (hsub ⟨by linarith, by linarith⟩)
      rw [intervalIntegral.integral_add
        (((hiR.add hiNegR).div_const _).sub hi0) (hiG.const_mul _),
        intervalIntegral.integral_sub ((hiR.add hiNegR).div_const _) hi0,
        intervalIntegral.integral_div, intervalIntegral.integral_add hiR hiNegR,
        intervalIntegral.integral_const_mul]
      rfl
    rw [hplug]; ring
  rw [hmain]; ring

theorem summable_norm_uHat {R B : ℝ} (D : PeriodicSubharmonicStrip R B) :
    Summable (fun k : ℤ ↦ ‖uHat D k 0‖) := by
  have h0 : (0 : ℝ) ∈ Ioo (-(2 * R)) (2 * R) := ⟨by linarith [D.hR], by linarith [D.hR]⟩
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖D.uxx x 0‖) (Icc 0 1) :=
    (D.hcont_uxx.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ ↦ ⟨trivial, h0⟩)).norm
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hbound : ∀ k : ℤ, k ≠ 0 →
      ‖uHat D k 0‖ ≤ max M₂ 0 / (4 * π ^ 2 * (k : ℝ) ^ 2) := by
    intro k hk
    have h1 := fourier_uxx_eq D hk h0
    have hk2_pos : 0 < (2 * π * (k : ℝ)) ^ 2 := by
      have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      positivity
    have hnorm1 : ‖∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uxx x 0 : ℂ)‖ ≤
        max M₂ 0 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ ↦ Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.uxx x 0 : ℂ))
        (a := 0) (b := 1) (C := max M₂ 0) fun x hx ↦ by
        rw [uIoc_of_le zero_le_one] at hx
        have harg : -2 * π * I * (k : ℂ) * (x : ℂ) =
            (((-2 * π * (k : ℝ) * x : ℝ) : ℂ) * I) := by push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
        exact (le_trans (le_abs_self _) (hM₂ x (Ioc_subset_Icc_self hx))).trans (le_max_left _ _)
      simpa using h
    rw [h1, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk2_pos.le] at hnorm1
    rw [le_div_iff₀ (by positivity)]
    have : 4 * π ^ 2 * (k : ℝ) ^ 2 = (2 * π * (k : ℝ)) ^ 2 := by ring
    linarith
  have hsum_nat : Summable (fun n : ℕ ↦ max M₂ 0 / (4 * π ^ 2 * (n : ℝ) ^ 2)) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).congr fun n ↦ by rw [one_div]
    have heq : (fun n : ℕ ↦ max M₂ 0 / (4 * π ^ 2 * (n : ℝ) ^ 2)) =
        fun n : ℕ ↦ (max M₂ 0 / (4 * π ^ 2)) * ((n : ℝ) ^ 2)⁻¹ := by
      ext n; ring
    rw [heq]; exact hp.mul_left _
  have hsum_int : Summable (fun k : ℤ ↦
      if k = 0 then ‖uHat D 0 0‖ else max M₂ 0 / (4 * π ^ 2 * (k : ℝ) ^ 2)) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
        (hsum_nat.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ ↦
          if n = 0 then ‖uHat D 0 0‖ else 0) (fun n hn ↦ by simp at hn; simp [hn])))
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
    · refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
        (hsum_nat.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ ↦
          if n = 0 then ‖uHat D 0 0‖ else 0) (fun n hn ↦ by simp at hn; simp [hn])))
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_int
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, hbound k hk]

theorem hasSum_u_sub_uHat0 {R B : ℝ} (D : PeriodicSubharmonicStrip R B) (x : ℝ) :
    HasSum (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      uHat D k 0 * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)))
      ((D.u x 0 : ℂ) - uHat D 0 0) := by
  have h0 : (0 : ℝ) ∈ Ioo (-(2 * R)) (2 * R) := ⟨by linarith [D.hR], by linarith [D.hR]⟩
  have hcont_u0 : ContinuousOn (fun t : ℝ ↦ (D.u t 0 : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      D.hcont_u.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s _ ↦ ⟨trivial, h0⟩)
  have hper_u0 : Function.Periodic (fun t : ℝ ↦ (D.u t 0 : ℂ)) 1 := fun t ↦ by
    simp [D.hper 0 h0 t]
  have h01 : (D.u 0 0 : ℂ) = (D.u 1 0 : ℂ) := by simpa using (hper_u0 0).symm
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 (fun t : ℝ ↦ (D.u t 0 : ℂ)),
      AddCircle.liftIco_zero_continuous h01 hcont_u0⟩
  have hf_coe : ∀ t : ℝ, f (t : AddCircle (1 : ℝ)) = (D.u t 0 : ℂ) := fun t ↦ by
    change (D.u (AddCircle.equivIco (1 : ℝ) 0 (t : AddCircle (1 : ℝ)) : ℝ) 0 : ℂ) = _
    have hmod : (AddCircle.equivIco (1 : ℝ) 0 (t : AddCircle (1 : ℝ)) : ℝ) =
        t - (⌊t⌋ : ℤ) * (1 : ℝ) := by
      simp [div_one, mul_one, Int.self_sub_floor]
    have hper_int : ∀ m : ℤ, (D.u (t - (m : ℝ) * 1) 0 : ℂ) = (D.u t 0 : ℂ) := fun m ↦ by
      have := hper_u0.int_mul (-m) t
      simpa [sub_eq_add_neg, neg_mul] using this
    rw [hmod]
    exact hper_int ⌊t⌋
  have hfc : ∀ k : ℤ, fourierCoeff f k = uHat D k 0 := fun k ↦ by
    rw [fourierCoeff_eq_intervalIntegral f k 0, zero_add]
    simp only [one_smul, smul_eq_mul, fourier_coe_apply, div_one, hf_coe]
    dsimp only [uHat]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 2; push_cast; ring
  have hsum_fc : Summable (fourierCoeff f) := by
    refine Summable.of_norm ?_
    simpa [hfc] using summable_norm_uHat D
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_fc (x : AddCircle (1 : ℝ))
  simp only [hfc, hf_coe, smul_eq_mul, fourier_coe_apply] at hpt
  have h0_term :
      HasSum (fun k : ℤ ↦ if k = 0 then uHat D 0 0 else (0 : ℂ)) (uHat D 0 0) :=
    hasSum_ite_eq 0 (uHat D 0 0)
  have hdiff := hpt.sub h0_term
  refine hdiff.congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, sub_zero, Complex.ofReal_one, div_one]

end FourierGreen

/-! ### 2. Abel-Smoothed Logarithmic Potential Representation -/

section AbelRepresentation

/-- Abel-smoothed profile $v_r(x) = \mathrm{Re} \sum_{k \ne 0} r^{|k|} \hat{u}_k(0)
e^{2\pi i k x}$ for $r \in (1/2, 1)$. -/
noncomputable def abelProfile {R B : ℝ} (D : PeriodicSubharmonicStrip R B) (r x : ℝ) : ℝ :=
  (∑' k : ℤ, if k = 0 then (0 : ℂ) else
    ((r : ℂ) ^ k.natAbs) * uHat D k 0 * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))).re

private lemma norm_cexp_two_pi_I_mul (k : ℤ) (t : ℝ) :
    ‖Complex.exp (2 * π * I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  have harg : 2 * π * I * (k : ℂ) * (t : ℂ) =
      (((2 * π * (k : ℝ) * t : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_two_pi_I_mul (k : ℤ) (t : ℝ) :
    ‖Complex.exp (-2 * π * I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  have harg : -2 * π * I * (k : ℂ) * (t : ℂ) =
      (((-2 * π * (k : ℝ) * t : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Uniform approximation of $u(x, 0) - \int_0^1 u(t, 0)\,dt$ by `abelProfile D r x` as
$r \uparrow 1^-$. -/
theorem exists_abel_approx {R B : ℝ} (D : PeriodicSubharmonicStrip R B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (1 / 2 : ℝ) 1,
      ∀ x : ℝ, |(D.u x 0 - ∫ t in (0 : ℝ)..1, D.u t 0) - abelProfile D r x| ≤ ε := by
  have hsum_norm : Summable (fun k : ℤ ↦ ‖uHat D k 0‖) := summable_norm_uHat D
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hsum_norm.hasSum) (ε / 2) (by linarith)
  have htail_le : ∑' k : ℤ, (if k ∈ F then (0 : ℝ) else ‖uHat D k 0‖) ≤ ε / 2 := by
    have hF_summable : Summable (fun k : ℤ ↦ if k ∈ F then ‖uHat D k 0‖ else 0) :=
      summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk]
    have hF_eq : (∑' k : ℤ, if k ∈ F then ‖uHat D k 0‖ else 0) =
        ∑ k ∈ F, ‖uHat D k 0‖ := by
      rw [tsum_eq_sum (s := F) (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    have hF_sum : HasSum (fun k : ℤ ↦ if k ∈ F then ‖uHat D k 0‖ else 0)
        (∑ k ∈ F, ‖uHat D k 0‖) := hF_eq ▸ hF_summable.hasSum
    have hdiff := hsum_norm.hasSum.sub hF_sum
    have hcongr : (fun k : ℤ ↦ ‖uHat D k 0‖ - if k ∈ F then ‖uHat D k 0‖ else 0) =
        fun k : ℤ ↦ if k ∈ F then 0 else ‖uHat D k 0‖ := by
      ext k; by_cases hk : k ∈ F <;> simp [hk]
    rw [hcongr] at hdiff
    rw [hdiff.tsum_eq]
    have hdist := hF F Subset.rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.1]
  have hcont_fin :
      Continuous (fun r : ℝ ↦ ∑ k ∈ F, (1 - r ^ k.natAbs) * ‖uHat D k 0‖) := by
    fun_prop
  have hval1 : (∑ k ∈ F, (1 - (1 : ℝ) ^ k.natAbs) * ‖uHat D k 0‖) = 0 := by simp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_fin.continuousAt (x := 1))
    (ε / 2) (by linarith)
  set r : ℝ := max (3 / 4 : ℝ) (1 - δ / 2)
  have hr_mem : r ∈ Ioo (1 / 2 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hr_dist : dist r 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith [hr_mem.2])]
    have : 1 - δ / 2 ≤ r := le_max_right _ _
    linarith
  have hfin_le : (∑ k ∈ F, (1 - r ^ k.natAbs) * ‖uHat D k 0‖) ≤ ε / 2 := by
    have h1 := hδ hr_dist
    rw [hval1, Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans h1.le
  refine ⟨r, hr_mem, fun x ↦ ?_⟩
  have hsum_full := hasSum_u_sub_uHat0 D x
  have hsum_abel : Summable (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      ((r : ℂ) ^ k.natAbs) * uHat D k 0 * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_norm
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr_mem.1] : 0 ≤ r), norm_cexp_two_pi_I_mul, mul_one]
      have hrp : r ^ k.natAbs ≤ 1 := pow_le_one₀ (by linarith [hr_mem.1]) hr_mem.2.le
      nlinarith [norm_nonneg (uHat D k 0)]
  have hdiff_sum : HasSum (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      (((1 - r ^ k.natAbs : ℝ) : ℂ) * uHat D k 0 *
        Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))))
      (((D.u x 0 : ℂ) - uHat D 0 0) -
        ∑' k : ℤ, if k = 0 then (0 : ℂ) else
          ((r : ℂ) ^ k.natAbs) * uHat D k 0 *
            Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))) := by
    refine (hsum_full.sub hsum_abel.hasSum).congr_fun fun k ↦ ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]; push_cast; ring
  have huHat0 : (uHat D 0 0).re = ∫ t in (0 : ℝ)..1, D.u t 0 := by
    dsimp only [uHat]
    have heq : (∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * π * I * ((0 : ℤ) : ℂ) * (t : ℂ)) * (D.u t 0 : ℂ)) =
        ((∫ t in (0 : ℝ)..1, D.u t 0 : ℝ) : ℂ) := by
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
        intervalIntegral.integral_ofReal]
    rw [heq, Complex.ofReal_re]
  have hre_eq : (D.u x 0 - ∫ t in (0 : ℝ)..1, D.u t 0) - abelProfile D r x =
      (((D.u x 0 : ℂ) - uHat D 0 0) -
        ∑' k : ℤ, if k = 0 then (0 : ℂ) else
          ((r : ℂ) ^ k.natAbs) * uHat D k 0 *
            Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))).re := by
    dsimp only [abelProfile]
    simp only [Complex.sub_re, Complex.ofReal_re, huHat0]
  rw [hre_eq]
  have hbound_c :
      ‖((D.u x 0 : ℂ) - uHat D 0 0) -
        ∑' k : ℤ, if k = 0 then (0 : ℂ) else
          ((r : ℂ) ^ k.natAbs) * uHat D k 0 *
            Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))‖ ≤ ε := by
    rw [← hdiff_sum.tsum_eq]
    have hdom_sum : Summable (fun k : ℤ ↦
        (if k ∈ F then (1 - r ^ k.natAbs) * ‖uHat D k 0‖ else 0) +
        (if k ∈ F then 0 else ‖uHat D k 0‖)) := by
      refine (summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk]).add ?_
      exact Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by split_ifs <;> simp [norm_nonneg]) hsum_norm
    have hnorm_sum : Summable (fun k : ℤ ↦ ‖if k = 0 then (0 : ℂ) else
        (((1 - r ^ k.natAbs : ℝ) : ℂ) * uHat D k 0 *
          Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)))‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_norm
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, norm_mul, Complex.norm_real, norm_cexp_two_pi_I_mul, mul_one]
        have hr0 : 0 ≤ 1 - r ^ k.natAbs :=
          sub_nonneg.mpr (pow_le_one₀ (by linarith [hr_mem.1]) hr_mem.2.le)
        have hr1 : 1 - r ^ k.natAbs ≤ 1 := by
          linarith [pow_nonneg (by linarith [hr_mem.1] : 0 ≤ r) k.natAbs]
        rw [Real.norm_of_nonneg hr0]; nlinarith [norm_nonneg (uHat D k 0)]
    calc ‖∑' k : ℤ, if k = 0 then (0 : ℂ) else
            (((1 - r ^ k.natAbs : ℝ) : ℂ) * uHat D k 0 *
              Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)))‖
        ≤ ∑' k : ℤ, ‖if k = 0 then (0 : ℂ) else
            (((1 - r ^ k.natAbs : ℝ) : ℂ) * uHat D k 0 *
              Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℤ, ((if k ∈ F then (1 - r ^ k.natAbs) * ‖uHat D k 0‖ else 0) +
            (if k ∈ F then 0 else ‖uHat D k 0‖)) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum hdom_sum
          by_cases hk : k = 0
          · simp only [hk, ↓reduceIte, norm_zero]
            by_cases hmem : (0 : ℤ) ∈ F <;> simp [hmem]
          · simp only [hk, ↓reduceIte, norm_mul, Complex.norm_real,
              norm_cexp_two_pi_I_mul, mul_one]
            have hr0 : 0 ≤ 1 - r ^ k.natAbs :=
              sub_nonneg.mpr (pow_le_one₀ (by linarith [hr_mem.1]) hr_mem.2.le)
            have hr1 : 1 - r ^ k.natAbs ≤ 1 := by
              linarith [pow_nonneg (by linarith [hr_mem.1] : 0 ≤ r) k.natAbs]
            rw [Real.norm_of_nonneg hr0]
            by_cases hmem : k ∈ F
            · simp [hmem]
            · simp only [hmem, ↓reduceIte, zero_add]
              nlinarith [norm_nonneg (uHat D k 0)]
      _ = (∑ k ∈ F, (1 - r ^ k.natAbs) * ‖uHat D k 0‖) +
            ∑' k : ℤ, if k ∈ F then 0 else ‖uHat D k 0‖ := by
          rw [Summable.tsum_add
            (summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hk])
            (Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
              (fun k ↦ by split_ifs <;> simp [norm_nonneg]) hsum_norm),
            tsum_eq_sum (s := F) (fun k hk ↦ by simp [hk])]
          congr 1; exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      _ ≤ ε / 2 + ε / 2 := add_le_add hfin_le htail_le
      _ = ε := by ring
  exact (Complex.abs_re_le_norm _).trans hbound_c

/-- Exact Fourier–logarithm identity for $s \in (0, 1)$ and $\theta \in \mathbb{R}$:
$$\mathrm{Re} \sum_{k \ne 0} \frac{s^{|k|}}{4\pi |k|} e^{2\pi i k \theta}
  = -\frac{1}{2\pi} \log |1 - s e^{2\pi i \theta}|.$$ -/
theorem tsum_exp_div_eq_neg_log {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (θ : ℝ) :
    (∑' k : ℤ, if k = 0 then (0 : ℂ) else
      ((s ^ k.natAbs / (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * (k : ℂ) * (θ : ℂ))).re =
      -(2 * π)⁻¹ *
        Real.log ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (θ : ℂ))‖ := by
  set z : ℂ := (s : ℂ) * Complex.exp (2 * π * I * (θ : ℂ))
  have hz_norm : ‖z‖ < 1 := by
    have h1 : ‖Complex.exp (2 * π * I * (θ : ℂ))‖ = 1 := by
      have : 2 * π * I * (θ : ℂ) = (((2 * π * θ : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, h1, mul_one]
    exact hs1
  have hz_bar_norm : ‖star z‖ < 1 := by simpa using hz_norm
  have h1 := Complex.hasSum_taylorSeries_neg_log' hz_norm
  have h2 := Complex.hasSum_taylorSeries_neg_log' hz_bar_norm
  have hsum_pos : HasSum (fun n : ℕ ↦
      if (n : ℤ) = 0 then (0 : ℂ) else
        ((s ^ n / (4 * π * (n : ℝ)) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * (n : ℂ) * (θ : ℂ)))
      ((((4 * π : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.log (1 - z))) := by
    have hshift : HasSum (fun n : ℕ ↦
        (((4 * π : ℝ)⁻¹ : ℝ) : ℂ) * (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)))
        ((((4 * π : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.log (1 - z))) := by
      simpa using h1.mul_left (((4 * π : ℝ)⁻¹ : ℝ) : ℂ)
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, ↓reduceIte, sub_zero]
    refine hshift.congr_fun fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hn1, ↓reduceIte, z, mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp (((n + 1 : ℕ) : ℂ) * (2 * (π : ℂ) * I * (θ : ℂ))) =
        Complex.exp (2 * (π : ℂ) * I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
      congr 1; ring
    rw [hexp]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hsum_neg : HasSum (fun n : ℕ ↦
      if -((n : ℤ) + 1) = 0 then (0 : ℂ) else
        ((s ^ (n + 1) / (4 * π * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * ((-((n : ℤ) + 1) : ℤ) : ℂ) * (θ : ℂ)))
      ((((4 * π : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.log (1 - star z))) := by
    have hshift : HasSum (fun n : ℕ ↦
        (((4 * π : ℝ)⁻¹ : ℝ) : ℂ) * ((star z) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)))
        ((((4 * π : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.log (1 - star z))) := by
      simpa using h2.mul_left (((4 * π : ℝ)⁻¹ : ℝ) : ℂ)
    refine hshift.congr_fun fun n ↦ ?_
    have hn1 : -((n : ℤ) + 1) ≠ 0 := by omega
    have hstarz : star z = (s : ℂ) * Complex.exp (-2 * π * I * (θ : ℂ)) := by
      dsimp only [z]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (2 * (π : ℂ) * I * (θ : ℂ)) =
          -2 * (π : ℂ) * I * (θ : ℂ) := by
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hconj, mul_comm]
    simp only [hn1, ↓reduceIte, hstarz, mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp (((n + 1 : ℕ) : ℂ) * (-2 * (π : ℂ) * I * (θ : ℂ))) =
        Complex.exp (2 * (π : ℂ) * I * ((-((n : ℤ) + 1) : ℤ) : ℂ) * (θ : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hfull : HasSum (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      ((s ^ k.natAbs / (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * (k : ℂ) * (θ : ℂ)))
      ((((4 * π : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.log (1 - z)) +
        (((4 * π : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.log (1 - star z))) :=
    HasSum.of_nat_of_neg_add_one
      (hsum_pos.congr_fun fun n ↦ by simp)
      (hsum_neg.congr_fun fun n ↦ by
        have hnat : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
        simp only [hnat])
  rw [hfull.tsum_eq]
  have hbar_norm : ‖(1 : ℂ) - star z‖ = ‖(1 : ℂ) - z‖ := by
    have : (1 : ℂ) - star z = star ((1 : ℂ) - z) := by simp
    rw [this, norm_star]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.neg_re, Complex.log_re, hbar_norm]
  ring

private lemma summable_exp_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ ↦ r ^ k.natAbs) := by
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · exact (summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ by simp
  · exact (summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ by simp

/-- **Abel-smoothed Green–Riesz representation**: for any $r \in (1/2, 1)$, `abelProfile D r x`
splits into a smooth harmonic/boundary Fourier series with exponentially decaying coefficients
$|a_k| \le (2B + 6B/R) e^{-2\pi |k| R}$ plus the smoothed logarithmic Riesz potential. -/
theorem abelProfile_repr {R B : ℝ} (D : PeriodicSubharmonicStrip R B)
    {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ a : ℤ → ℂ, a 0 = 0 ∧
      (∀ k : ℤ, k ≠ 0 →
        ‖a k‖ ≤ (2 * B + 6 * B / R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) ∧
      (∀ x : ℝ,
        abelProfile D r x =
          (∑' k : ℤ, a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))).re +
          (2 * π)⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1,
            Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
              Complex.exp (2 * π * I * ((x - t : ℝ) : ℂ))‖ * D.rho t y) := by
  have hR := D.hR
  have hB := D.hB
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r < 1 := hr.2
  have hsub : Icc (-R) R ⊆ Ioo (-(2 * R)) (2 * R) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let a : ℤ → ℂ := fun k ↦ if k = 0 then 0 else
    ((r : ℂ) ^ k.natAbs) *
      ((uHat D k R + uHat D k (-R)) / ((2 * Real.cosh (2 * π * |(k : ℝ)| * R) : ℝ) : ℂ) +
        ∫ y in (-R)..R,
          ((greenRem R (2 * π * |(k : ℝ)|) y / (4 * π * |(k : ℝ)|) : ℝ) : ℂ) *
            rhoHat D k y)
  have ha0 : a 0 = 0 := by simp [a]
  have huHat_le : ∀ k : ℤ, ∀ y ∈ Ioo (-(2 * R)) (2 * R), ‖uHat D k y‖ ≤ B := by
    intro k y hy
    dsimp only [uHat]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ ↦ Complex.exp (-2 * π * I * (k : ℂ) * (x : ℂ)) * (D.u x y : ℂ))
      (a := 0) (b := 1) (C := B) fun x _ ↦ by
        rw [norm_mul, norm_cexp_neg_two_pi_I_mul, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (D.hu_nonneg x y hy)]
        exact D.hu_le x y hy
    simpa using h
  have hrhoHat_le : ∀ k : ℤ, ∀ y ∈ Icc (-R) R,
      ‖rhoHat D k y‖ ≤ ∫ t in (0 : ℝ)..1, D.rho t y := by
    intro k y hy
    dsimp only [rhoHat]
    calc ‖∫ t in (0 : ℝ)..1,
            Complex.exp (-2 * π * I * (k : ℂ) * (t : ℂ)) * (D.rho t y : ℂ)‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖Complex.exp (-2 * π * I * (k : ℂ) * (t : ℂ)) * (D.rho t y : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ t in (0 : ℝ)..1, D.rho t y := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [norm_mul, norm_cexp_neg_two_pi_I_mul, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (D.rho_nonneg t (hsub hy))]
  have ha_bound : ∀ k : ℤ, k ≠ 0 →
      ‖a k‖ ≤ (2 * B + 6 * B / R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) := by
    intro k hk
    have hk_nat : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
      have : 0 < k.natAbs := Int.natAbs_pos.mpr hk
      exact_mod_cast this
    have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    set lam : ℝ := 2 * π * (k.natAbs : ℝ)
    have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
    have hrp : r ^ k.natAbs ≤ 1 := pow_le_one₀ hr0.le hr1.le
    have hcosh_ge : Real.exp (lam * R) ≤ 2 * Real.cosh (lam * R) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(lam * R))]
    have hcosh_pos : 0 < 2 * Real.cosh (lam * R) := by linarith [Real.exp_pos (lam * R)]
    have hterm1 : ‖(uHat D k R + uHat D k (-R)) / ((2 * Real.cosh (lam * R) : ℝ) : ℂ)‖ ≤
        2 * B * Real.exp (-lam * R) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcosh_pos.le]
      have hnum : ‖uHat D k R + uHat D k (-R)‖ ≤ 2 * B :=
        (norm_add_le _ _).trans (by
          linarith [huHat_le k R (hsub ⟨by linarith, le_rfl⟩),
            huHat_le k (-R) (hsub ⟨le_rfl, by linarith⟩)])
      calc ‖uHat D k R + uHat D k (-R)‖ / (2 * Real.cosh (lam * R))
          ≤ (2 * B) / Real.exp (lam * R) :=
            div_le_div₀ (by positivity) hnum (Real.exp_pos _) hcosh_ge
        _ = 2 * B * Real.exp (-lam * R) := by rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    have hterm2 : ‖∫ y in (-R)..R,
        ((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y‖ ≤
        (6 * B / R) * Real.exp (-lam * R) := by
      have hcont_g :
          ContinuousOn (fun y : ℝ ↦ ∫ t in (0 : ℝ)..1, D.rho t y) (Icc (-R) R) := by
        have h1 :
            ContinuousOn (fun p : ℝ × ℝ ↦ D.rho p.2 p.1) (Icc (-R) R ×ˢ uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          exact D.hcont_rho.comp (continuous_snd.prodMk continuous_fst).continuousOn
            fun p hp ↦ ⟨trivial, hsub hp.1⟩
        exact continuousOn_intervalIntegral_param h1
      have hcont_rem : ContinuousOn (fun y : ℝ ↦
          ‖((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y‖) (Icc (-R) R) := by
        have hcr : Continuous (greenRem R lam) := by
          change Continuous fun y ↦
            Real.exp (-lam * R) * (Real.exp (-lam * (R - |y|)) + Real.exp (-lam * (R + |y|))) /
              (1 + Real.exp (-2 * lam * R))
          fun_prop
        have hcrho : ContinuousOn (fun y ↦ rhoHat D k y) (Icc (-R) R) := by
          have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
              Complex.exp (-2 * π * I * (k : ℂ) * (p.2 : ℂ)) * (D.rho p.2 p.1 : ℂ))
              (Icc (-R) R ×ˢ uIcc 0 1) := by
            rw [uIcc_of_le zero_le_one]
            exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
                Complex.exp (-2 * π * I * (k : ℂ) * (p.2 : ℂ))).continuousOn.mul <|
              Complex.continuous_ofReal.comp_continuousOn <|
                D.hcont_rho.comp (continuous_snd.prodMk continuous_fst).continuousOn
                  fun p hp ↦ ⟨trivial, hsub hp.1⟩
          exact continuousOn_intervalIntegral_param h1
        exact ((Complex.continuous_ofReal.comp (hcr.div_const _)).continuousOn.mul hcrho).norm
      have hstep :
          ‖∫ y in (-R)..R, ((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y‖ ≤
          (Real.exp (-lam * R) / lam) * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1, D.rho t y := by
        rw [← intervalIntegral.integral_const_mul]
        calc ‖∫ y in (-R)..R, ((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y‖
            ≤ ∫ y in (-R)..R,
                ‖((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ y in (-R)..R,
                (Real.exp (-lam * R) / lam) * ∫ t in (0 : ℝ)..1, D.rho t y := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hcont_rem.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
                ((hcont_g.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable.const_mul _)
                fun y hy ↦ ?_
              have hrb := greenRem_bounds hlam_pos hy
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (div_nonneg hrb.1 (by positivity))]
              calc (greenRem R lam y / (2 * lam)) * ‖rhoHat D k y‖
                  ≤ ((2 * Real.exp (-lam * R)) / (2 * lam)) * ∫ t in (0 : ℝ)..1, D.rho t y :=
                    mul_le_mul (div_le_div_of_nonneg_right hrb.2 (by positivity))
                      (hrhoHat_le k y hy) (norm_nonneg _) (by positivity)
                _ = (Real.exp (-lam * R) / lam) * ∫ t in (0 : ℝ)..1, D.rho t y := by
                    field_simp [hlam_pos.ne']
      have hlam_ge : 6 ≤ lam := by
        dsimp only [lam]
        have hpi : (3 : ℝ) < π := Real.pi_gt_three
        nlinarith
      have hmass := riesz_mass_le D
      calc ‖∫ y in (-R)..R, ((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y‖
          ≤ (Real.exp (-lam * R) / lam) * (35 * B / R) :=
            hstep.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
        _ ≤ (Real.exp (-lam * R) / 6) * (35 * B / R) := by gcongr
        _ ≤ (6 * B / R) * Real.exp (-lam * R) := by
            have hBR : 0 < B / R := div_pos hB hR
            have he : 0 < Real.exp (-lam * R) := Real.exp_pos _
            have hfac : (35 : ℝ) / 6 ≤ 6 := by norm_num
            calc (Real.exp (-lam * R) / 6) * (35 * B / R)
                = (35 / 6) * ((B / R) * Real.exp (-lam * R)) := by ring
              _ ≤ 6 * ((B / R) * Real.exp (-lam * R)) := by gcongr
              _ = (6 * B / R) * Real.exp (-lam * R) := by ring
    dsimp only [a]
    simp only [hk, ↓reduceIte, hk_abs]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have h4pi : 4 * π * (k.natAbs : ℝ) = 2 * lam := by dsimp only [lam]; ring
    rw [h4pi]
    have hexp_lam : Real.exp (-lam * R) = Real.exp (-2 * π * (k.natAbs : ℝ) * R) := by
      congr 1; dsimp only [lam]; ring
    calc r ^ k.natAbs * ‖(uHat D k R + uHat D k (-R)) / ((2 * Real.cosh (lam * R) : ℝ) : ℂ) +
            ∫ y in (-R)..R, ((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y‖
        ≤ 1 * (2 * B * Real.exp (-lam * R) + (6 * B / R) * Real.exp (-lam * R)) :=
          mul_le_mul hrp ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
            (norm_nonneg _) zero_le_one
      _ = (2 * B + 6 * B / R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) := by
          rw [hexp_lam]; ring
  refine ⟨a, ha0, ha_bound, fun x ↦ ?_⟩
  let b : ℤ → ℂ := fun k ↦ if k = 0 then 0 else
    ((r : ℂ) ^ k.natAbs) *
      (∫ y in (-R)..R,
        ((Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) / (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) *
          rhoHat D k y) *
      Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))
  have hmode_split : ∀ k : ℤ,
      (if k = 0 then (0 : ℂ) else
        ((r : ℂ) ^ k.natAbs) * uHat D k 0 * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))) =
      a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) - b k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [a, b]
    · simp only [hk, ↓reduceIte, a, b]
      rw [uHat_green_eq D hk]
      have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      set lam : ℝ := 2 * π * (k.natAbs : ℝ)
      have hk_nat : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
        have : 0 < k.natAbs := Int.natAbs_pos.mpr hk
        exact_mod_cast this
      have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
      have hcrho : ContinuousOn (fun y ↦ rhoHat D k y) (Icc (-R) R) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
            Complex.exp (-2 * π * I * (k : ℂ) * (p.2 : ℂ)) * (D.rho p.2 p.1 : ℂ))
            (Icc (-R) R ×ˢ uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
              Complex.exp (-2 * π * I * (k : ℂ) * (p.2 : ℂ))).continuousOn.mul <|
            Complex.continuous_ofReal.comp_continuousOn <|
              D.hcont_rho.comp (continuous_snd.prodMk continuous_fst).continuousOn
                fun p hp ↦ ⟨trivial, hsub hp.1⟩
        exact continuousOn_intervalIntegral_param h1
      have hi1 : IntervalIntegrable (fun y ↦
          ((Real.exp (-lam * |y|) / (2 * lam) : ℝ) : ℂ) * rhoHat D k y) volume (-R) R :=
        (((Complex.continuous_ofReal.comp
            (by fun_prop : Continuous fun y : ℝ ↦
              Real.exp (-lam * |y|) / (2 * lam))).continuousOn.mul
              hcrho).mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
      have hi2 : IntervalIntegrable (fun y ↦
          ((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y) volume (-R) R := by
        have hcr : Continuous (greenRem R lam) := by
          change Continuous fun y ↦
            Real.exp (-lam * R) * (Real.exp (-lam * (R - |y|)) + Real.exp (-lam * (R + |y|))) /
              (1 + Real.exp (-2 * lam * R))
          fun_prop
        exact (((Complex.continuous_ofReal.comp (hcr.div_const _)).continuousOn.mul
          hcrho).mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
      have hint_split :
          (∫ y in (-R)..R, (greenKernel1D R lam y : ℂ) * rhoHat D k y) =
          (∫ y in (-R)..R, ((Real.exp (-lam * |y|) / (2 * lam) : ℝ) : ℂ) * rhoHat D k y) -
          (∫ y in (-R)..R, ((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y) := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [greenKernel1D_eq hlam_pos]; push_cast; ring
      have hint_exp :
          (∫ y in (-R)..R,
            ((Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) /
              (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) * rhoHat D k y) =
          (∫ y in (-R)..R, ((Real.exp (-lam * |y|) / (2 * lam) : ℝ) : ℂ) * rhoHat D k y) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        congr 2; dsimp only [lam]; ring_nf
      have hint_rem :
          (∫ y in (-R)..R,
            ((greenRem R lam y / (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) * rhoHat D k y) =
          (∫ y in (-R)..R, ((greenRem R lam y / (2 * lam) : ℝ) : ℂ) * rhoHat D k y) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        congr 2; dsimp only [lam]; ring
      rw [hk_abs, hint_split, hint_exp, hint_rem]
      ring
  have hsum_a :
      Summable (fun k : ℤ ↦ a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ))) := by
    refine Summable.of_norm ?_
    have hneg : -2 * π * R < 0 := by linarith [mul_pos Real.two_pi_pos hR]
    have hdom : Summable (fun k : ℤ ↦
        (2 * B + 6 * B / R) * (Real.exp (-2 * π * R)) ^ k.natAbs) :=
      (summable_exp_natAbs (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hneg)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
    rw [norm_mul, norm_cexp_two_pi_I_mul, mul_one]
    by_cases hk : k = 0
    · subst hk; simp only [ha0, norm_zero]; positivity
    · calc ‖a k‖
          ≤ (2 * B + 6 * B / R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) := ha_bound k hk
        _ = (2 * B + 6 * B / R) * (Real.exp (-2 * π * R)) ^ k.natAbs := by
            rw [← Real.exp_nat_mul]; congr 2; ring
  obtain ⟨Mρ, hMρ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (D.hcont_rho.mono (Set.prod_mono (subset_univ _) hsub))
  have hMρ_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-R) R, D.rho t y ≤ max Mρ 0 :=
    fun t ht y hy ↦
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMρ (t, y) ⟨ht, hy⟩)).trans
        (le_max_left _ _)
  have hb_norm_le : ∀ k : ℤ, ‖b k‖ ≤ (2 * R * max Mρ 0) * r ^ k.natAbs := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp only [b, ↓reduceIte, norm_zero]; positivity
    · dsimp only [b]; simp only [hk, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        norm_cexp_two_pi_I_mul, mul_one]
      have hk_nat : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
        have : 0 < k.natAbs := Int.natAbs_pos.mpr hk
        exact_mod_cast this
      have hint_b : ‖∫ y in (-R)..R,
          ((Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) /
            (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) * rhoHat D k y‖ ≤ 2 * R * max Mρ 0 := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun y : ℝ ↦
            ((Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) /
              (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) * rhoHat D k y)
          (a := -R) (b := R) (C := max Mρ 0) fun y hy ↦ by
          rw [uIoc_of_le (by linarith)] at hy
          have hyI : y ∈ Icc (-R) R := Ioc_subset_Icc_self hy
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have he1 : Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ 2 * π * (k.natAbs : ℝ) * |y| := by positivity
              linarith)
          have hden1 : (1 : ℝ) ≤ 4 * π * (k.natAbs : ℝ) := by nlinarith [Real.pi_gt_three]
          have hfac :
              Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) / (4 * π * (k.natAbs : ℝ)) ≤ 1 :=
            (div_le_one (by positivity)).mpr (he1.trans hden1)
          have hrho_le : ‖rhoHat D k y‖ ≤ max Mρ 0 := by
            have h1 := hrhoHat_le k y hyI
            have h2 : (∫ t in (0 : ℝ)..1, D.rho t y) ≤ max Mρ 0 := by
              have hconst : (∫ _ in (0 : ℝ)..1, max Mρ 0) = max Mρ 0 := by simp
              rw [← hconst]
              have hc : ContinuousOn (fun t ↦ D.rho t y) (Icc 0 1) :=
                D.hcont_rho.comp (continuous_id.prodMk continuous_const).continuousOn
                  (fun t _ ↦ ⟨trivial, hsub hyI⟩)
              exact intervalIntegral.integral_mono_on zero_le_one
                (hc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
                intervalIntegrable_const fun t ht ↦ hMρ_nn t ht y hyI
            exact h1.trans h2
          calc (Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) / (4 * π * (k.natAbs : ℝ))) *
                ‖rhoHat D k y‖
              ≤ 1 * max Mρ 0 := mul_le_mul hfac hrho_le (norm_nonneg _) zero_le_one
            _ = max Mρ 0 := one_mul _
        have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
        rw [hlen] at h; linarith
      calc r ^ k.natAbs * ‖∫ y in (-R)..R,
            ((Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) /
              (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) * rhoHat D k y‖
          ≤ r ^ k.natAbs * (2 * R * max Mρ 0) :=
            mul_le_mul_of_nonneg_left hint_b (pow_nonneg hr0.le _)
        _ = (2 * R * max Mρ 0) * r ^ k.natAbs := by ring
  have hsum_b : Summable b :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb_norm_le
      ((summable_exp_natAbs hr0.le hr1).mul_left _)
  have htsum_b_re : (∑' k : ℤ, b k).re =
      -(2 * π)⁻¹ * ∫ y in (-R)..R, ∫ t in (0 : ℝ)..1,
        Real.log ‖(1 : ℂ) - ((r * Real.exp (-2 * π * |y|) : ℝ) : ℂ) *
          Complex.exp (2 * π * I * ((x - t : ℝ) : ℂ))‖ * D.rho t y := by
    let F : ℤ → ℝ × ℝ → ℂ := fun k p ↦ if k = 0 then 0 else
      (((r * Real.exp (-2 * π * |p.2|)) ^ k.natAbs / (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) *
        Complex.exp (2 * π * I * (k : ℂ) * ((x - p.1 : ℝ) : ℂ)) * (D.rho p.1 p.2 : ℂ)
    have hF_cont : ∀ k : ℤ, ContinuousOn (F k) (Icc 0 1 ×ˢ Icc (-R) R) := fun k ↦ by
      by_cases hk : k = 0
      · dsimp only [F]; simp only [hk, ↓reduceIte]; exact continuousOn_const
      · dsimp only [F]; simp only [hk, ↓reduceIte]
        have h1 : Continuous fun p : ℝ × ℝ ↦
            (((r * Real.exp (-2 * π * |p.2|)) ^ k.natAbs /
              (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) *
              Complex.exp (2 * π * I * (k : ℂ) * ((x - p.1 : ℝ) : ℂ)) := by fun_prop
        exact h1.continuousOn.mul <|
          Complex.continuous_ofReal.comp_continuousOn
            (D.hcont_rho.mono (Set.prod_mono (subset_univ _) hsub))
    let μ : Measure (ℝ × ℝ) :=
      (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (-R) R))
    have hF_int : ∀ k : ℤ, Integrable (F k) μ := fun k ↦ by
      dsimp only [μ]; rw [Measure.prod_restrict]
      exact ((hF_cont k).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hF_norm_le : ∀ k : ℤ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R,
        ‖F k p‖ ≤ max Mρ 0 * r ^ k.natAbs := by
      intro k p hp
      by_cases hk : k = 0
      · simp only [F, hk, ↓reduceIte, norm_zero]; positivity
      · dsimp only [F]; simp only [hk, ↓reduceIte]
        have hk_nat : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
          have : 0 < k.natAbs := Int.natAbs_pos.mpr hk
          exact_mod_cast this
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), norm_cexp_two_pi_I_mul, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (D.rho_nonneg p.1 (hsub hp.2))]
        have he1 : Real.exp (-2 * π * |p.2|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg p.2])
        have hrp : (r * Real.exp (-2 * π * |p.2|)) ^ k.natAbs ≤ r ^ k.natAbs := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (pow_nonneg hr0.le _) (pow_le_one₀ (Real.exp_pos _).le he1)
        have hden1 : (1 : ℝ) ≤ 4 * π * (k.natAbs : ℝ) := by nlinarith [Real.pi_gt_three]
        have hfac : (r * Real.exp (-2 * π * |p.2|)) ^ k.natAbs / (4 * π * (k.natAbs : ℝ)) ≤
            r ^ k.natAbs :=
          (div_le_iff₀ (by positivity)).mpr
            (hrp.trans (le_mul_of_one_le_right (pow_nonneg hr0.le _) hden1))
        calc ((r * Real.exp (-2 * π * |p.2|)) ^ k.natAbs / (4 * π * (k.natAbs : ℝ))) *
              D.rho p.1 p.2
            ≤ r ^ k.natAbs * max Mρ 0 :=
              mul_le_mul hfac (hMρ_nn p.1 hp.1 p.2 hp.2) (D.rho_nonneg p.1 (hsub hp.2))
                (pow_nonneg hr0.le _)
          _ = max Mρ 0 * r ^ k.natAbs := mul_comm _ _
    have hμ_fin : μ Set.univ = ENNReal.ofReal (2 * R) := by
      dsimp only [μ]
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Ioc]
      have : (1 : ℝ) - 0 = 1 := by norm_num
      have h2R : R - -R = 2 * R := by ring
      rw [this, h2R, ENNReal.ofReal_one, one_mul]
    have hF_sum_norm : Summable (fun k : ℤ ↦ ∫ p, ‖F k p‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) ((summable_exp_natAbs hr0.le hr1).mul_left (2 * R * max Mρ 0))
      have hae : ∀ᵐ p ∂μ, ‖F k p‖ ≤ max Mρ 0 * r ^ k.natAbs := by
        dsimp only [μ]; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        exact hF_norm_le k p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
      have hconst_int : Integrable (fun _ : ℝ × ℝ ↦ max Mρ 0 * r ^ k.natAbs) μ :=
        integrable_const_iff.2 (Or.inr ⟨by rw [hμ_fin]; exact ENNReal.ofReal_lt_top⟩)
      calc (∫ p, ‖F k p‖ ∂μ) ≤ ∫ _ : ℝ × ℝ, max Mρ 0 * r ^ k.natAbs ∂μ :=
            integral_mono_ae (hF_int k).norm hconst_int hae
        _ = (μ Set.univ).toReal * (max Mρ 0 * r ^ k.natAbs) := by
            rw [integral_const, Measure.real_def, smul_eq_mul]
        _ = 2 * R * max Mρ 0 * r ^ k.natAbs := by
            rw [hμ_fin, ENNReal.toReal_ofReal (by linarith)]; ring
    have hb_eq_int : ∀ k : ℤ, b k = ∫ p, F k p ∂μ := fun k ↦ by
      dsimp only [μ]
      rw [MeasureTheory.integral_prod_symm _ (hF_int k)]
      simp_rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
        ← intervalIntegral.integral_of_le zero_le_one]
      by_cases hk : k = 0
      · simp [b, F, hk]
      · dsimp only [b, F]; simp only [hk, ↓reduceIte]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        dsimp only [rhoHat]
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [mul_pow, ← Real.exp_nat_mul]
        have hexp_eq :
            Complex.exp (-2 * π * I * (k : ℂ) * (t : ℂ)) *
              Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) =
            Complex.exp (2 * π * I * (k : ℂ) * ((x - t : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hre_exp :
            (k.natAbs : ℝ) * (-2 * π * |y|) = -2 * π * (k.natAbs : ℝ) * |y| := by ring
        rw [hre_exp]
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
          Complex.ofReal_natCast]
        linear_combination
          ((r : ℂ) ^ k.natAbs * (Real.exp (-2 * π * (k.natAbs : ℝ) * |y|) : ℂ) /
            (4 * (π : ℂ) * (k.natAbs : ℂ)) * (D.rho t y : ℂ)) * hexp_eq
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
    simp_rw [← hb_eq_int] at hswap
    rw [hswap]
    have htsum_int : Integrable (fun p : ℝ × ℝ ↦ ∑' k : ℤ, F k p) μ := by
      have hae_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ∑' k : ℤ, F k p) μ :=
        AEStronglyMeasurable.tsum fun k ↦ (hF_int k).1
      have hC_sum := (summable_exp_natAbs hr0.le hr1).mul_left (max Mρ 0)
      have hconst_int :
          Integrable (fun _ : ℝ × ℝ ↦ ∑' k : ℤ, max Mρ 0 * r ^ k.natAbs) μ :=
        integrable_const_iff.2 (Or.inr ⟨by rw [hμ_fin]; exact ENNReal.ofReal_lt_top⟩)
      refine Integrable.mono' hconst_int hae_meas ?_
      dsimp only [μ]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      have hpI : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R :=
        ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
      have hsp : Summable (fun k : ℤ ↦ ‖F k p‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hF_norm_le k p hpI) hC_sum
      exact (norm_tsum_le_tsum_norm hsp).trans
        (Summable.tsum_le_tsum (fun k ↦ hF_norm_le k p hpI) hsp hC_sum)
    have hre_swap :
        (∫ p, (∑' k : ℤ, F k p) ∂μ).re = ∫ p, (∑' k : ℤ, F k p).re ∂μ :=
      (Complex.reCLM.integral_comp_comm htsum_int).symm
    rw [hre_swap]
    have hre_int : Integrable (fun p : ℝ × ℝ ↦ (∑' k : ℤ, F k p).re) μ :=
      Complex.reCLM.integrable_comp htsum_int
    dsimp only [μ] at hre_int ⊢
    rw [MeasureTheory.integral_prod_symm _ hre_int]
    simp_rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← intervalIntegral.integral_of_le zero_le_one]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hs0 : 0 < r * Real.exp (-2 * π * |y|) := by positivity
    have hs1 : r * Real.exp (-2 * π * |y|) < 1 :=
      lt_of_le_of_lt
        (mul_le_of_le_one_right hr0.le
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg y])))
        hr1
    have hpull : (∑' k : ℤ, F k (t, y)) =
        (∑' k : ℤ, if k = 0 then (0 : ℂ) else
          (((r * Real.exp (-2 * π * |y|)) ^ k.natAbs / (4 * π * (k.natAbs : ℝ)) : ℝ) : ℂ) *
            Complex.exp (2 * π * I * (k : ℂ) * ((x - t : ℝ) : ℂ))) * (D.rho t y : ℂ) := by
      rw [← tsum_mul_right]
      congr 1; ext k; by_cases hk : k = 0 <;> simp [F, hk]
    rw [hpull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      tsum_exp_div_eq_neg_log hs0 hs1 (x - t)]
    ring
  dsimp only [abelProfile]
  simp_rw [hmode_split]
  rw [Summable.tsum_sub hsum_a hsum_b, Complex.sub_re, htsum_b_re]
  ring

end AbelRepresentation

end Dynamics
