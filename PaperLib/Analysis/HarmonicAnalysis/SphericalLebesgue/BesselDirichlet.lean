module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore1
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore2

/-!
# Spherical Dirichlet Kernel on T^d, Poisson Summation, and Bessel Function Asymptotics

This module develops the spherical Dirichlet kernel
`D_R(x) = ∑_{|k| ≤ R} e^{2π i ⟨k, x⟩}` on the `d`-dimensional torus `ℝ^d / ℤ^d`,
its Fourier–Bessel representation via Poisson summation and the Fourier transform of the
Euclidean ball indicator, and the uniform Hankel asymptotic expansion of the Bessel function
`J_ν(t)` with explicit error bounds for `t ≥ 1`.

## Main definitions
- `latticePoint`: the canonical embedding `ℤ^d ↪ EuclideanSpace ℝ (Fin d)`.
- `latticeBall`: the finite set of integer lattice points in the closed Euclidean ball of
  radius `R`.
- `sphericalDirichletKernel`: the spherical Dirichlet kernel `D_R(x)`.
- `besselJ`: the Bessel function of the first kind `J_ν(t)` via Poisson's integral
  representation for `ν > -1/2`.
- `ballFourierKernel`: the radial Fourier transform of the indicator of the closed ball of
  radius `R`, given by `(R / ‖ξ‖)^(d/2) J_{d/2}(2π R ‖ξ‖)` for `ξ ≠ 0`.
- `hankelRemainderBound`: explicit closed-form constant `C(ν)` for the `O(t^{-3/2})` error
  in Hankel's asymptotic formula.

## Main theorems
- `sphericalDirichletKernel_periodic`: `ℤ^d`-periodicity of `D_R`.
- `fourierIntegral_closedBall_eq_ballFourierKernel`: exact Fourier–Bessel identity for the
  closed Euclidean ball in `ℝ^d`.
- `poissonSummation_smoothedDirichlet`: Poisson summation for the Gaussian-smoothed
  spherical Dirichlet kernel.
- `tendsto_poissonBesselSum_eq_sphericalDirichletKernel`: recovery of `D_R(x)` as the
  Gaussian-regularized Bessel–Poisson series limit as `σ → 0⁺` for non-resonant radii.
- `besselJ_hankel_integral`: Hankel contour-integral representation of `J_ν(t)`.
- `besselJ_hankel_asymptotic`: uniform Hankel asymptotic expansion of `J_ν(t)` for `t ≥ 1`
  with explicit `t^{-3/2}` remainder bound.
-/

@[expose] public section

open scoped Real FourierTransform
open MeasureTheory

namespace PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet

/-! ### Section 1: Lattice Points and Spherical Dirichlet Kernel -/

/-- Uniform Hankel asymptotic expansion of `J_ν(t)` for `ν > -1/2` and `t ≥ 1` with explicit
`O_ν(t^{-3/2})` error bound. -/
theorem besselJ_hankel_asymptotic {ν t : ℝ} (hν : -1 / 2 < ν) (ht : 1 ≤ t) :
    |besselJ ν t - Real.sqrt (2 / (Real.pi * t)) *
        Real.cos (t - ν * Real.pi / 2 - Real.pi / 4)| ≤
      hankelRemainderBound ν * t ^ (-(3 / 2 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hν1 : 0 < ν + 1 / 2 := by linarith
  have hΓ : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos hν1
  set θ : ℝ := t - ν * Real.pi / 2 - Real.pi / 4
  set p : ℝ := max 0 (ν - 3 / 2)
  set f₁ : ℝ → ℂ := fun x => (x : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-x)
  set f₂ : ℝ → ℂ := fun x =>
    (x : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-x) *
      ((1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (ν - 1 / 2 : ℂ) - 1)
  have hint_rpow : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun x : ℝ => x ^ (s - 1) * Real.exp (-x)) (Set.Ioi 0) := by
    intro s hs
    exact (Real.GammaIntegral_convergent hs).congr_fun
      (fun x _ => by ring) measurableSet_Ioi
  have hf₁_eq : Set.EqOn f₁ (fun x : ℝ => ((x ^ (ν - 1 / 2) * Real.exp (-x) : ℝ) : ℂ))
      (Set.Ioi 0) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    simp only [f₁, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_cpow hx0]
    push_cast
    rfl
  have hf₁_real_int : IntegrableOn (fun x : ℝ => x ^ (ν - 1 / 2) * Real.exp (-x)) (Set.Ioi 0) := by
    have h1 := hint_rpow hν1
    have heq : ν + 1 / 2 - 1 = ν - 1 / 2 := by ring
    rwa [heq] at h1
  have hf₁_int : IntegrableOn f₁ (Set.Ioi 0) :=
    hf₁_real_int.ofReal.congr_fun (fun x hx => (hf₁_eq hx).symm) measurableSet_Ioi
  have hf₁_val : ∫ x in Set.Ioi (0 : ℝ), f₁ x = (Real.Gamma (ν + 1 / 2) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hf₁_eq]
    change ∫ x in Set.Ioi (0 : ℝ), Complex.ofRealCLM (x ^ (ν - 1 / 2) * Real.exp (-x)) =
      Complex.ofRealCLM (Real.Gamma (ν + 1 / 2))
    rw [Complex.ofRealCLM.integral_comp_comm hf₁_real_int]
    congr 1
    have h1 := integral_rpow_mul_exp_neg_Ioi hν1
    have heq : ν + 1 / 2 - 1 = ν - 1 / 2 := by ring
    rwa [heq] at h1
  set G : ℝ → ℝ := fun x =>
    (|ν - 1 / 2| / (2 * t)) *
      (2 ^ p * (x ^ (ν + 1 / 2) * Real.exp (-x)) +
        x ^ (ν + 1 / 2 + p) * Real.exp (-x))
  have hν3 : 0 < ν + 3 / 2 := by linarith
  have hp0 : 0 ≤ p := le_max_left 0 _
  have hν3p : 0 < ν + 3 / 2 + p := by linarith
  have hG1_int : IntegrableOn (fun x : ℝ => x ^ (ν + 1 / 2) * Real.exp (-x)) (Set.Ioi 0) := by
    have h1 := hint_rpow hν3
    have heq : ν + 3 / 2 - 1 = ν + 1 / 2 := by ring
    rwa [heq] at h1
  have hG2_int : IntegrableOn (fun x : ℝ => x ^ (ν + 1 / 2 + p) * Real.exp (-x)) (Set.Ioi 0) := by
    have h1 := hint_rpow hν3p
    have heq : ν + 3 / 2 + p - 1 = ν + 1 / 2 + p := by ring
    rwa [heq] at h1
  have hG_int : IntegrableOn G (Set.Ioi 0) :=
    ((hG1_int.const_mul (2 ^ p)).add hG2_int).const_mul (|ν - 1 / 2| / (2 * t))
  have hf₂_bound : ∀ x ∈ Set.Ioi (0 : ℝ), ‖f₂ x‖ ≤ G x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hnorm1 : ‖(x : ℂ) ^ (ν - 1 / 2 : ℂ)‖ = x ^ (ν - 1 / 2) := by
      have hcast : (x : ℂ) ^ (ν - 1 / 2 : ℂ) = ((x ^ (ν - 1 / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (le_of_lt hx0)]
        push_cast
        rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx0) _)]
    have hnorm2 : ‖Complex.exp (-(x : ℂ))‖ = Real.exp (-x) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnorm3 :
        ‖(1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (ν - 1 / 2 : ℂ) - 1‖ ≤
          |ν - 1 / 2| * (x / (2 * t)) * (2 ^ p + x ^ p) := by
      have h := norm_one_add_mul_cpow_sub_one_le (a := ν - 1 / 2) (le_of_lt hx0) ht
      have hcast : ((ν - 1 / 2 : ℝ) : ℂ) = (ν - 1 / 2 : ℂ) := by push_cast; rfl
      have hmax : max 0 (ν - 1 / 2 - 1) = p := by
        change max 0 (ν - 1 / 2 - 1) = max 0 (ν - 3 / 2)
        congr 1; ring
      rwa [hcast, hmax] at h
    have hmul :
        ‖f₂ x‖ ≤ (x ^ (ν - 1 / 2) * Real.exp (-x)) *
          (|ν - 1 / 2| * (x / (2 * t)) * (2 ^ p + x ^ p)) := by
      simp only [f₂, norm_mul, hnorm1, hnorm2]
      exact mul_le_mul_of_nonneg_left hnorm3
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hx0) _) (Real.exp_pos _).le)
    have hrpow1 : x ^ (ν - 1 / 2) * x = x ^ (ν + 1 / 2) := by
      rw [show ν + 1 / 2 = (ν - 1 / 2) + 1 by ring, Real.rpow_add_one hx0.ne']
    have hrpow2 : x ^ (ν - 1 / 2) * x * x ^ p = x ^ (ν + 1 / 2 + p) := by
      rw [hrpow1, ← Real.rpow_add hx0]
    have hEqG :
        (x ^ (ν - 1 / 2) * Real.exp (-x)) *
          (|ν - 1 / 2| * (x / (2 * t)) * (2 ^ p + x ^ p)) = G x := by
      simp only [G]
      calc
        (x ^ (ν - 1 / 2) * Real.exp (-x)) *
            (|ν - 1 / 2| * (x / (2 * t)) * (2 ^ p + x ^ p))
          = (|ν - 1 / 2| / (2 * t)) *
              (2 ^ p * ((x ^ (ν - 1 / 2) * x) * Real.exp (-x)) +
                ((x ^ (ν - 1 / 2) * x * x ^ p) * Real.exp (-x))) := by ring
        _ = (|ν - 1 / 2| / (2 * t)) *
              (2 ^ p * (x ^ (ν + 1 / 2) * Real.exp (-x)) +
                x ^ (ν + 1 / 2 + p) * Real.exp (-x)) := by rw [hrpow2, hrpow1]
    exact hmul.trans_eq hEqG
  have hf₂_cont : ContinuousOn f₂ (Set.Ioi 0) := by
    have hc1 : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (ν - 1 / 2 : ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
        Or.inl (by simpa using hx)
    have hc2 : ContinuousOn (fun x : ℝ => Complex.exp (-(x : ℂ))) (Set.Ioi 0) :=
      (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousOn
    have hc3_base : ContinuousOn (fun x : ℝ => 1 + Complex.I * (x : ℂ) / (2 * (t : ℂ)))
        (Set.Ioi 0) :=
      continuousOn_const.add
        ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).div_const _)
    have hc3 : ContinuousOn
        (fun x : ℝ => (1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (ν - 1 / 2 : ℂ) - 1)
        (Set.Ioi 0) := by
      refine (hc3_base.cpow_const fun x _ => ?_).sub continuousOn_const
      rw [Complex.mem_slitPlane_iff]
      left
      have h1 : (1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))).re = 1 := by
        have : 1 + Complex.I * (x : ℂ) / (2 * (t : ℂ)) =
            (1 : ℂ) + ((x / (2 * t) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      linarith
    exact (hc1.mul hc2).mul hc3
  have hf₂_int : IntegrableOn f₂ (Set.Ioi 0) :=
    hG_int.mono' (hf₂_cont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hf₂_bound))
  have hsplit :
      (∫ x in Set.Ioi (0 : ℝ),
        ((x : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-x) *
          (1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (ν - 1 / 2 : ℂ))) =
        (Real.Gamma (ν + 1 / 2) : ℂ) + ∫ x in Set.Ioi (0 : ℝ), f₂ x := by
    have hfun :
        (fun x : ℝ =>
          (x : ℂ) ^ (ν - 1 / 2 : ℂ) * Complex.exp (-x) *
            (1 + Complex.I * (x : ℂ) / (2 * (t : ℂ))) ^ (ν - 1 / 2 : ℂ)) =
          fun x => f₁ x + f₂ x := by
      ext x; simp only [f₁, f₂]; ring
    rw [hfun, integral_add hf₁_int hf₂_int, hf₁_val]
  have hsub :
      besselJ ν t - Real.sqrt (2 / (Real.pi * t)) * Real.cos θ =
        Real.sqrt (2 / (Real.pi * t)) / Real.Gamma (ν + 1 / 2) *
          (Complex.exp (Complex.I * θ) * ∫ x in Set.Ioi (0 : ℝ), f₂ x).re := by
    rw [besselJ_hankel_integral hν ht0]
    have hθ : ((t : ℂ) - (ν : ℂ) * (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 4) = (θ : ℂ) := by
      simp [θ]
    rw [hθ, hsplit, mul_add, Complex.add_re]
    have hre1 : (Complex.exp (Complex.I * θ) * (Real.Gamma (ν + 1 / 2) : ℂ)).re =
        Real.cos θ * Real.Gamma (ν + 1 / 2) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      congr 1
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re]
    rw [hre1, mul_add]
    have hcancel :
        Real.sqrt (2 / (Real.pi * t)) / Real.Gamma (ν + 1 / 2) *
            (Real.cos θ * Real.Gamma (ν + 1 / 2)) =
          Real.sqrt (2 / (Real.pi * t)) * Real.cos θ := by
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hΓ.ne']
    rw [hcancel]
    ring
  have hG_val :
      ∫ x in Set.Ioi (0 : ℝ), G x =
        (|ν - 1 / 2| / (2 * t)) *
          (2 ^ p * Real.Gamma (ν + 3 / 2) + Real.Gamma (ν + 3 / 2 + p)) := by
    simp only [G]
    rw [integral_const_mul, integral_add (hG1_int.const_mul _) hG2_int, integral_const_mul]
    have h1 := integral_rpow_mul_exp_neg_Ioi hν3
    have h2 := integral_rpow_mul_exp_neg_Ioi hν3p
    have heq1 : ν + 3 / 2 - 1 = ν + 1 / 2 := by ring
    have heq2 : ν + 3 / 2 + p - 1 = ν + 1 / 2 + p := by ring
    rw [heq1] at h1
    rw [heq2] at h2
    rw [h1, h2]
  have hnorm_I2 : ‖∫ x in Set.Ioi (0 : ℝ), f₂ x‖ ≤ ∫ x in Set.Ioi (0 : ℝ), G x := by
    calc
      ‖∫ x in Set.Ioi (0 : ℝ), f₂ x‖
        ≤ ∫ x in Set.Ioi (0 : ℝ), ‖f₂ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), G x :=
          setIntegral_mono_on hf₂_int.norm hG_int measurableSet_Ioi hf₂_bound
  have hre_bound :
      |(Complex.exp (Complex.I * θ) * ∫ x in Set.Ioi (0 : ℝ), f₂ x).re| ≤
        ∫ x in Set.Ioi (0 : ℝ), G x := by
    calc
      |(Complex.exp (Complex.I * θ) * ∫ x in Set.Ioi (0 : ℝ), f₂ x).re|
        ≤ ‖Complex.exp (Complex.I * θ) * ∫ x in Set.Ioi (0 : ℝ), f₂ x‖ :=
          Complex.abs_re_le_norm _
      _ = ‖Complex.exp (Complex.I * θ)‖ * ‖∫ x in Set.Ioi (0 : ℝ), f₂ x‖ := norm_mul _ _
      _ = ‖∫ x in Set.Ioi (0 : ℝ), f₂ x‖ := by
          rw [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), G x := hnorm_I2
  have hpref_nonneg : 0 ≤ Real.sqrt (2 / (Real.pi * t)) / Real.Gamma (ν + 1 / 2) :=
    div_nonneg (Real.sqrt_nonneg _) hΓ.le
  rw [hsub, abs_mul, abs_of_nonneg hpref_nonneg]
  calc
    Real.sqrt (2 / (Real.pi * t)) / Real.Gamma (ν + 1 / 2) *
        |(Complex.exp (Complex.I * θ) * ∫ x in Set.Ioi (0 : ℝ), f₂ x).re|
      ≤ Real.sqrt (2 / (Real.pi * t)) / Real.Gamma (ν + 1 / 2) *
          ∫ x in Set.Ioi (0 : ℝ), G x :=
        mul_le_mul_of_nonneg_left hre_bound hpref_nonneg
    _ = hankelRemainderBound ν * t ^ (-(3 / 2 : ℝ)) := by
        rw [hG_val]
        simp only [hankelRemainderBound]
        have hsqrt : Real.sqrt (2 / (Real.pi * t)) = Real.sqrt (2 / Real.pi) / Real.sqrt t := by
          rw [show 2 / (Real.pi * t) = (2 / Real.pi) / t by ring, Real.sqrt_div (by positivity)]
        have hrpow_t : t ^ (-(3 / 2 : ℝ)) = (Real.sqrt t * t)⁻¹ := by
          rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
          congr 1
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one ht0.ne']
        rw [hsqrt, hrpow_t]
        change Real.sqrt (2 / Real.pi) / Real.sqrt t / Real.Gamma (ν + 1 / 2) *
            ((|ν - 1 / 2| / (2 * t)) *
              (2 ^ p * Real.Gamma (ν + 3 / 2) + Real.Gamma (ν + 3 / 2 + p))) =
          Real.sqrt (2 / Real.pi) * (|ν - 1 / 2| / (2 * Real.Gamma (ν + 1 / 2))) *
            (2 ^ p * Real.Gamma (ν + 3 / 2) + Real.Gamma (ν + 3 / 2 + p)) * (Real.sqrt t * t)⁻¹
        have hΓ0 : Real.Gamma (ν + 1 / 2) ≠ 0 := ne_of_gt hΓ
        have ht_ne : t ≠ 0 := ne_of_gt ht0
        have hst_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht0)
        field_simp [hΓ0, ht_ne, hst_ne]

/-- Uniform `O_ν(t^{-1/2})` decay bound for `J_ν(t)` on `[1, ∞)`. -/
theorem besselJ_abs_le_inv_sqrt {ν t : ℝ} (hν : -1 / 2 < ν) (ht : 1 ≤ t) :
    |besselJ ν t| ≤
      (Real.sqrt (2 / Real.pi) + hankelRemainderBound ν) * t ^ (-(1 / 2 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have h1 := besselJ_hankel_asymptotic hν ht
  have htri : |besselJ ν t| ≤
      |Real.sqrt (2 / (Real.pi * t)) * Real.cos (t - ν * Real.pi / 2 - Real.pi / 4)| +
      hankelRemainderBound ν * t ^ (-(3 / 2 : ℝ)) := by
    have hsub := abs_sub_abs_le_abs_sub (besselJ ν t)
      (Real.sqrt (2 / (Real.pi * t)) * Real.cos (t - ν * Real.pi / 2 - Real.pi / 4))
    linarith
  have hsqrt : Real.sqrt (2 / (Real.pi * t)) = Real.sqrt (2 / Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
    rw [div_mul_eq_div_div, div_eq_mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_inv,
      Real.sqrt_eq_rpow t, Real.rpow_neg ht0.le]
  have hmain : |Real.sqrt (2 / (Real.pi * t)) * Real.cos (t - ν * Real.pi / 2 - Real.pi / 4)| ≤
      Real.sqrt (2 / Real.pi) * t ^ (-(1 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsqrt]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hrem_nonneg : 0 ≤ hankelRemainderBound ν :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) (Real.rpow_pos_of_pos ht0 _)
  have hrem : hankelRemainderBound ν * t ^ (-(3 / 2 : ℝ)) ≤
      hankelRemainderBound ν * t ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) hrem_nonneg
  linarith

end PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet
