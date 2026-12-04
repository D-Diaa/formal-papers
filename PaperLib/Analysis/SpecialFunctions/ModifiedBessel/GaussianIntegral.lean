module

public import PaperLib.Analysis.QuantitativeRectifiability.HeatKernel
public import PaperLib.Analysis.SpecialFunctions.HyperbolicIntegrals
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian and Laplace Integrals of Modified Bessel Functions `I_0`

Exact Laplace, Gaussian-weighted, and trigonometric integral identities for the order-zero
modified Bessel function `Real.besselI 0`, together with the Legendre second-kind reduction of the
three-halves-power elliptic denominator `(a - b cos θ)^(-3/2)` and sharp integrability criteria
across the full signed parameter range `|b| < a`.

## Main declarations

* `Real.integral_exp_mul_cos_four_mul`: quarter-period quadruple-angle integral
  `∫ θ in (-π / 4)..(π / 4), exp (x * cos (4 * θ)) = (π / 2) * I_0(x)`.
* `Real.integrableOn_Ioi_exp_neg_mul_besselI_zero`, `Real.integral_exp_neg_mul_besselI_zero`:
  half-line integrability and exact Laplace integral
  `∫ u in Ioi 0, exp (-a * u) * I_0(b * u) = (√(a² - b²))⁻¹` for `|b| < a`.
* `Real.integrableOn_mul_exp_neg_sq_mul_besselI_zero`,
  `Real.integral_mul_exp_neg_sq_mul_besselI_zero`: Gaussian first-moment integral
  `∫ s in Ioi 0, s * exp (-a * s²) * I_0(b * s²) = (2 √(a² - b²))⁻¹` for `|b| < a`.
* `Real.integral_one_sub_mul_sin_sq_rpow_neg_three_halves`,
  `Real.integral_inv_sub_mul_cos_rpow_three_halves`: complete elliptic evaluations
  `∫₀^{π/2} (1 - m sin² ψ)^(-3/2) dψ = (1 - m)⁻¹ ellipticEParam m` for `m < 1` and
  `∫₀^π (a - b cos θ)^(-3/2) dθ = 2 / ((a - b) √(a + b)) * ellipticEParam (2 b / (a + b))` for
  `|b| < a`.
* `Real.integrableOn_sq_mul_exp_neg_sq_mul_besselI_zero`,
  `Real.integral_sq_mul_exp_neg_sq_mul_besselI_zero`: Gaussian second-moment integral
  `∫ s in Ioi 0, s² * exp (-a * s²) * I_0(b * s²) =`
  `√π / (2 π (a - b) √(a + b)) * ellipticEParam (2 b / (a + b))` for `|b| < a`.
* `Real.integral_mul_exp_neg_sq_Ioi`, `Real.integral_sq_mul_exp_neg_sq_Ioi`: `b = 0` half-line
  Gaussian moment specializations.
* `Real.not_integrableOn_Ioi_exp_neg_mul_besselI_zero`,
  `Real.integrableOn_Ioi_exp_neg_mul_besselI_zero_iff`,
  `Real.not_integrableOn_Ioi_exp_neg_mul_besselI_zero_self`,
  `Real.not_integrableOn_mul_exp_neg_sq_mul_besselI_zero`,
  `Real.integrableOn_mul_exp_neg_sq_mul_besselI_zero_iff`,
  `Real.not_integrableOn_sq_mul_exp_neg_sq_mul_besselI_zero`,
  `Real.integrableOn_sq_mul_exp_neg_sq_mul_besselI_zero_iff`,
  `Real.not_intervalIntegrable_one_sub_sin_sq_rpow_neg_three_halves`: threshold sharpness
  witnesses and exact `|b| < a` integrability characterizations.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Quarter-period quadruple-angle integral -/

/-- Quarter-period quadruple-angle integral representation of `Real.besselI 0`:
`∫ θ in (-π / 4)..(π / 4), exp (x * cos (4 * θ)) = (π / 2) * I_0(x)`. -/
theorem integral_exp_mul_cos_four_mul (x : ℝ) :
    ∫ θ in (-Real.pi / 4)..(Real.pi / 4), Real.exp (x * Real.cos (4 * θ)) =
      (Real.pi / 2) * Real.besselI 0 x := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Real.exp (x * Real.cos u)) (a := -Real.pi / 4) (b := Real.pi / 4)
    (c := 4) (by norm_num)
  rw [show 4 * (-Real.pi / 4) = -Real.pi by ring,
    show 4 * (Real.pi / 4) = Real.pi by ring] at hcomp
  have hcirc := Real.integral_exp_mul_cos_mul_cos x 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hcirc
  rw [hcomp, smul_eq_mul, hcirc]
  ring

/-! ### Exponential Laplace and first-moment Gaussian integrals of `I_0` -/

private lemma continuous_besselI_zero : Continuous (Real.besselI 0) := by
  simpa using Real.continuous_besselI_natCast 0

private lemma besselI_zero_neg_eq (x : ℝ) : Real.besselI 0 (-x) = Real.besselI 0 x := by
  rw [Real.besselI_zero_eq_integral, Real.besselI_zero_eq_integral]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ Real.exp (x * Real.cos θ)) Real.pi (a := 0) (b := Real.pi)
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.cos_pi_sub, mul_neg, neg_mul]

/-- For `|b| < a`, the Laplace integrand `u ↦ exp (-a * u) * I_0(b * u)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_mul_besselI_zero {a b : ℝ} (hab : |b| < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.besselI 0 (b * u)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-(a - |b|) * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith : -(a - |b|) < 0) 0
  have hcont : Continuous fun u : ℝ ↦ Real.exp (-a * u) * Real.besselI 0 (b * u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_besselI_zero.comp (continuous_const.mul continuous_id))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hb := Real.abs_besselI_zero_le_exp_abs (b * u)
  rw [abs_mul, abs_of_nonneg (le_of_lt hu)] at hb
  calc Real.exp (-a * u) * |Real.besselI 0 (b * u)|
      ≤ Real.exp (-a * u) * Real.exp (|b| * u) := by gcongr
    _ = Real.exp (-(a - |b|) * u) := by rw [← Real.exp_add]; congr 1; ring

/-- Exact Laplace integral of `Real.besselI 0`: for every `|b| < a`,
`∫ u in Ioi 0, exp (-a * u) * I_0(b * u) = (√(a² - b²))⁻¹`. -/
theorem integral_exp_neg_mul_besselI_zero {a b : ℝ} (hab : |b| < a) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) * Real.besselI 0 (b * u) =
      (Real.sqrt (a ^ 2 - b ^ 2))⁻¹ := by
  have ha : 0 < a := lt_of_le_of_lt (abs_nonneg b) hab
  let H : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(a - b * Real.cos p.2) * p.1)
  have hH_int : Integrable H
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 Real.pi))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(a - |b|) * p.1) * (1 : ℝ))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 Real.pi))) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a - |b|) < 0) 0).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hH_cont : Continuous H := by fun_prop
    rw [Measure.prod_restrict] at hdom ⊢
    refine hdom.mono' hH_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
    have hp1 : 0 < p.1 := hp.1
    rw [mul_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ?_
    have hcos : b * Real.cos p.2 ≤ |b| :=
      (le_abs_self _).trans <| by
        simpa only [abs_mul, mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one p.2) (abs_nonneg b)
    nlinarith
  have hlhs :
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) * Real.besselI 0 (b * u) =
        (1 / Real.pi) *
          ∫ u in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioc 0 Real.pi, H (u, θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Real.besselI_zero_eq_integral, mul_left_comm, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    dsimp only [H]
    rw [← Real.exp_add]
    congr 1
    ring
  have hswap :
      (∫ u in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioc 0 Real.pi, H (u, θ)) =
        ∫ θ in Set.Ioc 0 Real.pi, ∫ u in Set.Ioi (0 : ℝ), H (u, θ) :=
    MeasureTheory.integral_integral_swap hH_int
  have hinner :
      (∫ θ in Set.Ioc 0 Real.pi, ∫ u in Set.Ioi (0 : ℝ), H (u, θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, (a + (-b) * Real.cos θ)⁻¹ := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hpos : 0 < a - b * Real.cos θ := by
      have hbc : b * Real.cos θ ≤ |b| :=
        (le_abs_self _).trans <| by
          simpa only [abs_mul, mul_one] using
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg b)
      linarith
    dsimp only [H]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hpos) 0, mul_zero, Real.exp_zero,
      neg_div_neg_eq, one_div, sub_eq_add_neg, neg_mul]
  rw [hlhs, hswap, hinner, Real.integral_inv_add_mul_cos_pi ha (by simpa using hab)]
  rw [neg_sq]
  field_simp [Real.pi_ne_zero]

private lemma sq_image_Ioi_zero : (fun s : ℝ ↦ s ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext u
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact sq_pos_of_pos hs
  · intro hu
    exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩

private lemma sq_hasDerivWithinAt_Ioi :
    ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * s) (Set.Ioi 0) s :=
  fun s _ ↦ ((hasDerivAt_pow 2 s).congr_deriv (by ring)).hasDerivWithinAt

private lemma sq_injOn_Ioi : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := (mem_Ioi.mp hx).le
  have hy' : 0 ≤ y := (mem_Ioi.mp hy).le
  nlinarith

private lemma integrableOn_mul_exp_neg_sq_mul_besselI_zero_iff_u (a b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
        (Set.Ioi 0) ↔
      IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.besselI 0 (b * u)) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a * u) * Real.besselI 0 (b * u)
  have hcov := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi sq_hasDerivWithinAt_Ioi sq_injOn_Ioi g
  rw [sq_image_Ioi_zero] at hcov
  have hcongr :
      IntegrableOn (fun s : ℝ ↦ |2 * s| • g (s ^ 2)) (Set.Ioi 0) ↔
        IntegrableOn (fun s : ℝ ↦ 2 * (s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2)))
          (Set.Ioi 0) := by
    refine integrableOn_congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    have hs0 : 0 < 2 * s := by linarith [mem_Ioi.mp hs]
    simp only [g, smul_eq_mul, abs_of_pos hs0]
    ring
  have hscale :
      IntegrableOn (fun s : ℝ ↦ 2 * (s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2)))
          (Set.Ioi 0) ↔
        IntegrableOn (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
          (Set.Ioi 0) := by
    constructor
    · intro h
      refine (integrableOn_congr_fun (fun s _ ↦ ?_) measurableSet_Ioi).mp
        (h.const_mul (1 / 2 : ℝ))
      ring
    · intro h
      exact h.const_mul 2
  exact (hcov.trans (hcongr.trans hscale)).symm

/-- For `|b| < a`, the first-moment Gaussian Bessel integrand
`s ↦ s * exp (-a * s²) * I_0(b * s²)` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_exp_neg_sq_mul_besselI_zero {a b : ℝ} (hab : |b| < a) :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
      (Set.Ioi 0) :=
  (integrableOn_mul_exp_neg_sq_mul_besselI_zero_iff_u a b).mpr
    (integrableOn_Ioi_exp_neg_mul_besselI_zero hab)

/-- Exact first-moment Gaussian integral of `Real.besselI 0`: for every `|b| < a`,
`∫ s in Ioi 0, s * exp (-a * s²) * I_0(b * s²) = (2 √(a² - b²))⁻¹`. -/
theorem integral_mul_exp_neg_sq_mul_besselI_zero {a b : ℝ} (hab : |b| < a) :
    ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2) =
      (2 * Real.sqrt (a ^ 2 - b ^ 2))⁻¹ := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a * u) * Real.besselI 0 (b * u)
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi sq_hasDerivWithinAt_Ioi sq_injOn_Ioi g
  rw [sq_image_Ioi_zero, integral_exp_neg_mul_besselI_zero hab] at hcov
  have hcongr :
      (∫ s in Set.Ioi (0 : ℝ), |2 * s| • g (s ^ 2)) =
        2 * ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < 2 * s := by linarith [mem_Ioi.mp hs]
    simp only [g, smul_eq_mul, abs_of_pos hs0]
    ring
  rw [hcongr] at hcov
  calc
    ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2)
      = 2⁻¹ * (2 * ∫ s in Set.Ioi (0 : ℝ),
          s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2)) := by ring
    _ = 2⁻¹ * (Real.sqrt (a ^ 2 - b ^ 2))⁻¹ := by rw [← hcov]
    _ = (2 * Real.sqrt (a ^ 2 - b ^ 2))⁻¹ := by rw [mul_inv]

/-! ### Elliptic three-halves-power integrals -/

/-- Exact complete elliptic evaluation of the three-halves-power quarter-period integral: for
every `m < 1`,
`∫ ψ in 0..(π / 2), (1 - m * sin² ψ)^(-3/2) = (1 - m)⁻¹ * ellipticEParam m`. -/
theorem integral_one_sub_mul_sin_sq_rpow_neg_three_halves {m : ℝ} (hm : m < 1) :
    ∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) =
      (1 - m)⁻¹ * TauCeti.Real.ellipticEParam m := by
  let F : ℝ → ℝ := fun ψ ↦
    m * Real.sin ψ * Real.cos ψ * (1 - m * Real.sin ψ ^ 2) ^ (-1 / 2 : ℝ)
  have hpos : ∀ ψ : ℝ, 0 < 1 - m * Real.sin ψ ^ 2 := fun ψ ↦ by
    have h1 := Real.sin_sq_le_one ψ
    have h2 := sq_nonneg (Real.sin ψ)
    nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) h2]
  have hderiv : ∀ ψ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((1 - m * Real.sin ψ ^ 2) ^ (1 / 2 : ℝ) -
        (1 - m) * (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ)) ψ := by
    intro ψ _
    have hΔ := hpos ψ
    have h1 : HasDerivAt (fun t : ℝ ↦ m * Real.sin t * Real.cos t)
        (m * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2)) ψ := by
      convert ((Real.hasDerivAt_sin ψ).const_mul m).mul (Real.hasDerivAt_cos ψ) using 1
      ring
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 - m * Real.sin t ^ 2)
        (-2 * m * Real.sin ψ * Real.cos ψ) ψ := by
      convert (((Real.hasDerivAt_sin ψ).pow 2).const_mul m).const_sub 1 using 1
      push_cast
      ring
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 - m * Real.sin t ^ 2) ^ (-1 / 2 : ℝ))
        (m * Real.sin ψ * Real.cos ψ * (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ)) ψ := by
      refine (hbase.rpow_const (Or.inl hΔ.ne')).congr_deriv ?_
      rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
      ring
    refine (h1.mul hrpow).congr_deriv ?_
    have hpow1 : (1 - m * Real.sin ψ ^ 2) ^ (-1 / 2 : ℝ) =
        (1 - m * Real.sin ψ ^ 2) * (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hΔ.le (by norm_num)]
      norm_num
    have hpow2 : (1 - m * Real.sin ψ ^ 2) ^ (1 / 2 : ℝ) =
        (1 - m * Real.sin ψ ^ 2) * (1 - m * Real.sin ψ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hΔ.le (by norm_num)]
      norm_num
    calc (m * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2)) * (1 - m * Real.sin ψ ^ 2) ^ (-1 / 2 : ℝ) +
          (m * Real.sin ψ * Real.cos ψ) *
            (m * Real.sin ψ * Real.cos ψ * (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ))
        = (m * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) * (1 - m * Real.sin ψ ^ 2) +
            m ^ 2 * Real.sin ψ ^ 2 * Real.cos ψ ^ 2) *
              (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) := by
          rw [hpow1]
          ring
      _ = ((1 - m * Real.sin ψ ^ 2) ^ 2 - (1 - m)) *
            (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) := by
          rw [Real.cos_sq']
          ring
      _ = (1 - m * Real.sin ψ ^ 2) ^ (1 / 2 : ℝ) -
            (1 - m) * (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) := by
          rw [hpow2, hpow1]
          ring
  have hcont_pos : Continuous fun ψ : ℝ ↦ (1 - m * Real.sin ψ ^ 2) ^ (1 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun ψ ↦ Or.inl (hpos ψ).ne'
  have hcont_neg : Continuous fun ψ : ℝ ↦ (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) :=
    Continuous.rpow_const (by fun_prop) fun ψ ↦ Or.inl (hpos ψ).ne'
  have hcont_mul : Continuous fun ψ : ℝ ↦
      (1 - m) * (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) :=
    continuous_const.mul hcont_neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_pos.sub hcont_mul).intervalIntegrable 0 (Real.pi / 2))
  have hF0 : F 0 = 0 := by simp [F]
  have hFpi : F (Real.pi / 2) = 0 := by simp [F]
  rw [hF0, hFpi, sub_zero, intervalIntegral.integral_sub
    (hcont_pos.intervalIntegrable 0 (Real.pi / 2))
    (hcont_mul.intervalIntegrable 0 (Real.pi / 2)),
    intervalIntegral.integral_const_mul, ← TauCeti.Real.ellipticEParam_def] at hftc
  have h1m : 1 - m ≠ 0 := sub_ne_zero.mpr hm.ne'
  have hmul : (1 - m) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) =
      TauCeti.Real.ellipticEParam m := by
    linarith
  rw [← hmul, inv_mul_cancel_left₀ h1m]

/-- Exact complete elliptic evaluation of the three-halves-power half-period trigonometric
integral: for every `|b| < a`,
`∫ θ in 0..π, (a - b * cos θ)^(-3/2) = 2 / ((a - b) * √(a + b)) * ellipticEParam (2 * b / (a + b))`.
-/
theorem integral_inv_sub_mul_cos_rpow_three_halves {a b : ℝ} (hab : |b| < a) :
    ∫ θ in (0 : ℝ)..Real.pi, (a - b * Real.cos θ) ^ (-3 / 2 : ℝ) =
      2 / ((a - b) * Real.sqrt (a + b)) * TauCeti.Real.ellipticEParam (2 * b / (a + b)) := by
  have hab_lt := abs_lt.mp hab
  have hab_pos : 0 < a + b := by linarith
  have hsub_pos : 0 < a - b := by linarith
  let m : ℝ := 2 * b / (a + b)
  have hm : m < 1 := (div_lt_one hab_pos).mpr (by linarith)
  have hrefl :
      ∫ θ in (0 : ℝ)..Real.pi, (a - b * Real.cos θ) ^ (-3 / 2 : ℝ) =
        ∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ) ^ (-3 / 2 : ℝ) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ (a + b * Real.cos θ) ^ (-3 / 2 : ℝ)) Real.pi (a := 0) (b := Real.pi)
    rw [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_pi_sub, mul_neg, sub_eq_add_neg]
  have hdouble :
      ∫ θ in (0 : ℝ)..Real.pi, (a + b * Real.cos θ) ^ (-3 / 2 : ℝ) =
        2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), (a + b * Real.cos (2 * ψ)) ^ (-3 / 2 : ℝ) := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ (a + b * Real.cos θ) ^ (-3 / 2 : ℝ)) (a := 0) (b := Real.pi / 2)
      (c := 2) two_ne_zero
    rw [mul_zero, show 2 * (Real.pi / 2) = Real.pi by ring, smul_eq_mul] at h
    rw [h]
    ring
  have hfac :
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), (a + b * Real.cos (2 * ψ)) ^ (-3 / 2 : ℝ) =
        (a + b) ^ (-3 / 2 : ℝ) *
          ∫ ψ in (0 : ℝ)..(Real.pi / 2), (1 - m * Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    have hrad : 0 ≤ 1 - m * Real.sin ψ ^ 2 := by
      have h1 := Real.sin_sq_le_one ψ
      have h2 := sq_nonneg (Real.sin ψ)
      nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) h2]
    have halg : a + b * Real.cos (2 * ψ) = (a + b) * (1 - m * Real.sin ψ ^ 2) := by
      rw [Real.cos_two_mul', Real.cos_sq']
      dsimp only [m]
      field_simp [hab_pos.ne']
      ring
    rw [halg, Real.mul_rpow hab_pos.le hrad]
  rw [hrefl, hdouble, hfac, integral_one_sub_mul_sin_sq_rpow_neg_three_halves hm]
  have h1m : 1 - m = (a - b) / (a + b) := by
    dsimp only [m]
    field_simp [hab_pos.ne']
    ring
  have hrpow : (a + b) ^ (-3 / 2 : ℝ) * (a + b) = (Real.sqrt (a + b))⁻¹ := by
    rw [← Real.rpow_add_one hab_pos.ne', show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hab_pos.le, ← Real.sqrt_eq_rpow]
  rw [h1m, inv_div]
  calc 2 * ((a + b) ^ (-3 / 2 : ℝ) * ((a + b) / (a - b) * TauCeti.Real.ellipticEParam m))
      = 2 * ((a + b) ^ (-3 / 2 : ℝ) * (a + b)) / (a - b) * TauCeti.Real.ellipticEParam m := by
        ring
    _ = 2 / ((a - b) * Real.sqrt (a + b)) * TauCeti.Real.ellipticEParam m := by
        rw [hrpow]
        have hsq : Real.sqrt (a + b) ≠ 0 := (Real.sqrt_pos.mpr hab_pos).ne'
        field_simp [hsub_pos.ne', hsq]

/-! ### Second-moment Gaussian integral of `I_0` -/

private lemma integrableOn_Ioi_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-c * s ^ 2)) (Set.Ioi 0) := by
  simpa [Real.rpow_two] using
    integrableOn_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2)

private lemma integral_Ioi_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-c * s ^ 2) =
      (Real.sqrt Real.pi / 4) * c ^ (-3 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun s ↦ s ^ 2 * Real.exp (-c * s ^ 2)
  have hf_int : Integrable f := by
    simpa [f, Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hc (by norm_num : (-1 : ℝ) < 2)
  have hIic : ∫ s in Set.Iic (0 : ℝ), f s = ∫ s in Set.Ioi (0 : ℝ), f s := by
    calc ∫ s in Set.Iic (0 : ℝ), f s
        = ∫ s in Set.Ioi (0 : ℝ), f (-s) := by
          simpa [f] using (integral_comp_neg_Ioi 0 f).symm
      _ = ∫ s in Set.Ioi (0 : ℝ), f s :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp [f]
  have htot := MeasureTheory.integral_sq_mul_exp_neg_mul_sq hc
  rw [← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf_int,
    Set.compl_Ioi, hIic, ← two_mul] at htot
  have hsqrt : Real.sqrt (Real.pi / c) = Real.sqrt Real.pi / Real.sqrt c :=
    Real.sqrt_div Real.pi_pos.le c
  have hcrpow : c ^ (-3 / 2 : ℝ) = (c * Real.sqrt c)⁻¹ := by
    have hmul : c * Real.sqrt c = c ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => lhs; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc]
      norm_num
    rw [hmul, ← Real.rpow_neg hc.le]
    congr 1
    norm_num
  rw [hsqrt] at htot
  have hval : ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-c * s ^ 2) =
      Real.sqrt Real.pi / (4 * (c * Real.sqrt c)) := by
    change ∫ s in Set.Ioi (0 : ℝ), f s = _
    calc ∫ s in Set.Ioi (0 : ℝ), f s
        = 2⁻¹ * (2 * ∫ s in Set.Ioi (0 : ℝ), f s) := by ring
      _ = 2⁻¹ * ((1 / (2 * c)) * (Real.sqrt Real.pi / Real.sqrt c)) := by rw [htot]
      _ = Real.sqrt Real.pi / (4 * (c * Real.sqrt c)) := by ring
  rw [hval, hcrpow]
  ring

/-- For `|b| < a`, the second-moment Gaussian Bessel integrand
`s ↦ s² * exp (-a * s²) * I_0(b * s²)` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mul_exp_neg_sq_mul_besselI_zero {a b : ℝ} (hab : |b| < a) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
      (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-(a - |b|) * s ^ 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_sq_mul_exp_neg_mul_sq (sub_pos.mpr hab)
  have hcont : Continuous fun s : ℝ ↦ s ^ 2 * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2) :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).mul
      (continuous_besselI_zero.comp (continuous_const.mul (continuous_pow 2)))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s),
    abs_of_pos (Real.exp_pos _)]
  have hb := Real.abs_besselI_zero_le_exp_abs (b * s ^ 2)
  rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at hb
  calc s ^ 2 * Real.exp (-a * s ^ 2) * |Real.besselI 0 (b * s ^ 2)|
      ≤ s ^ 2 * Real.exp (-a * s ^ 2) * Real.exp (|b| * s ^ 2) := by gcongr
    _ = s ^ 2 * Real.exp (-(a - |b|) * s ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Exact second-moment Gaussian integral of `Real.besselI 0`: for every `|b| < a`,
`∫ s in Ioi 0, s² * exp (-a * s²) * I_0(b * s²) =`
`√π / (2 π (a - b) √(a + b)) * ellipticEParam (2 b / (a + b))`. -/
theorem integral_sq_mul_exp_neg_sq_mul_besselI_zero {a b : ℝ} (hab : |b| < a) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2) =
      Real.sqrt Real.pi / (2 * Real.pi * (a - b) * Real.sqrt (a + b)) *
        TauCeti.Real.ellipticEParam (2 * b / (a + b)) := by
  have hab_lt := abs_lt.mp hab
  have hab_pos : 0 < a + b := by linarith
  have hsub_pos : 0 < a - b := by linarith
  let H : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 * Real.exp (-(a - b * Real.cos p.2) * p.1 ^ 2)
  have hH_int : Integrable H
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 Real.pi))) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Real.exp (-(a - |b|) * p.1 ^ 2) * (1 : ℝ))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 Real.pi))) :=
      (integrableOn_Ioi_sq_mul_exp_neg_mul_sq (sub_pos.mpr hab)).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hH_cont : Continuous H := by fun_prop
    rw [Measure.prod_restrict] at hdom ⊢
    refine hdom.mono' hH_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p _
    rw [mul_one, Real.norm_of_nonneg (mul_nonneg (sq_nonneg p.1) (Real.exp_nonneg _))]
    have hcos : b * Real.cos p.2 ≤ |b| :=
      (le_abs_self _).trans <| by
        simpa only [abs_mul, mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one p.2) (abs_nonneg b)
    have hexp : Real.exp (-(a - b * Real.cos p.2) * p.1 ^ 2) ≤
        Real.exp (-(a - |b|) * p.1 ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg p.1]
    exact mul_le_mul_of_nonneg_left hexp (sq_nonneg p.1)
  have hlhs :
      ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2) =
        (1 / Real.pi) *
          ∫ s in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioc 0 Real.pi, H (s, θ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [Real.besselI_zero_eq_integral, mul_left_comm, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    dsimp only [H]
    rw [mul_assoc (s ^ 2), ← Real.exp_add]
    congr 2
    ring
  have hswap :
      (∫ s in Set.Ioi (0 : ℝ), ∫ θ in Set.Ioc 0 Real.pi, H (s, θ)) =
        ∫ θ in Set.Ioc 0 Real.pi, ∫ s in Set.Ioi (0 : ℝ), H (s, θ) :=
    MeasureTheory.integral_integral_swap hH_int
  have hinner :
      (∫ θ in Set.Ioc 0 Real.pi, ∫ s in Set.Ioi (0 : ℝ), H (s, θ)) =
        (Real.sqrt Real.pi / 4) *
          ∫ θ in (0 : ℝ)..Real.pi, (a - b * Real.cos θ) ^ (-3 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hpos : 0 < a - b * Real.cos θ := by
      have hbc : b * Real.cos θ ≤ |b| :=
        (le_abs_self _).trans <| by
          simpa only [abs_mul, mul_one] using
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg b)
      linarith
    exact integral_Ioi_sq_mul_exp_neg_mul_sq hpos
  rw [hlhs, hswap, hinner, integral_inv_sub_mul_cos_rpow_three_halves hab]
  have hsq : Real.sqrt (a + b) ≠ 0 := (Real.sqrt_pos.mpr hab_pos).ne'
  field_simp [Real.pi_ne_zero, hsub_pos.ne', hsq]
  ring

/-! ### `b = 0` specializations and threshold sharpness witnesses -/

/-- Zero-order Gaussian first-moment specialization (`b = 0`): for `0 < a`,
`∫ s in Ioi 0, s * exp (-a * s²) = (2 * a)⁻¹`. -/
theorem integral_mul_exp_neg_sq_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-a * s ^ 2) = (2 * a)⁻¹ := by
  have h := integral_mul_exp_neg_sq_mul_besselI_zero (a := a) (b := 0) (by simpa using ha)
  simpa [Real.sqrt_sq ha.le] using h

/-- Zero-order Gaussian second-moment specialization (`b = 0`): for `0 < a`,
`∫ s in Ioi 0, s² * exp (-a * s²) = √π / (4 * a * √a)`. -/
theorem integral_sq_mul_exp_neg_sq_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * Real.exp (-a * s ^ 2) =
      Real.sqrt Real.pi / (4 * a * Real.sqrt a) := by
  have h := integral_sq_mul_exp_neg_sq_mul_besselI_zero (a := a) (b := 0) (by simpa using ha)
  simp only [zero_mul, mul_zero, Real.besselI_zero, ↓reduceIte, mul_one, sub_zero, add_zero,
    zero_div, TauCeti.Real.ellipticEParam_zero] at h
  rw [h]
  field_simp [Real.pi_ne_zero, ha.ne', (Real.sqrt_pos.mpr ha).ne']
  ring

private lemma besselI_zero_ge_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-1 / 2) / Real.pi * (Real.exp x / Real.sqrt x) ≤ Real.besselI 0 x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsqx1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  let δ : ℝ := 1 / Real.sqrt x
  have hδpos : 0 < δ := by positivity
  have hδle1 : δ ≤ 1 := div_le_one_of_le₀ hsqx1 (by positivity)
  have hδlepi : δ ≤ Real.pi := hδle1.trans (by linarith [Real.two_le_pi])
  have hcont : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ) := by fun_prop
  have hsub1 :
      ∫ θ in (0 : ℝ)..δ, Real.exp (x * Real.cos θ) ≤
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) :=
    intervalIntegral.integral_mono_interval le_rfl hδpos.le hδlepi
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (hcont.intervalIntegrable 0 Real.pi)
  have hsub2 :
      δ * (Real.exp (-1 / 2) * Real.exp x) ≤
        ∫ θ in (0 : ℝ)..δ, Real.exp (x * Real.cos θ) := by
    have hconst :
        ∫ _ in (0 : ℝ)..δ, Real.exp (-1 / 2) * Real.exp x =
          δ * (Real.exp (-1 / 2) * Real.exp x) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hδpos.le intervalIntegrable_const
      (hcont.intervalIntegrable 0 δ) fun θ hθ ↦ ?_
    have hθ2_nonneg : 0 ≤ θ / 2 := by linarith [hθ.1]
    have hθ2_le_pi : θ / 2 ≤ Real.pi := by linarith [hθ.2, hδlepi]
    have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ2_nonneg hθ2_le_pi
    have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hθ2_nonneg
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 / 4 := by nlinarith
    have hcos_ge : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
      have h2 := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h2
      linarith
    have hθsq : θ ^ 2 ≤ 1 / x := by
      have hle : θ ^ 2 ≤ δ ^ 2 := by nlinarith [hθ.1, hθ.2]
      rwa [show δ ^ 2 = 1 / x by dsimp only [δ]; rw [div_pow, one_pow, Real.sq_sqrt hx0.le]]
        at hle
    have hexp_arg : x - 1 / 2 ≤ x * Real.cos θ := by
      have h1 : x * (1 - (1 / x) / 2) ≤ x * (1 - θ ^ 2 / 2) := by
        nlinarith [hx0]
      have h2 : x * (1 - θ ^ 2 / 2) ≤ x * Real.cos θ := by
        nlinarith [hx0]
      have h3 : x - 1 / 2 = x * (1 - (1 / x) / 2) := by
        field_simp [hx0.ne']
      linarith
    calc Real.exp (-1 / 2) * Real.exp x
        = Real.exp (x - 1 / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (x * Real.cos θ) := Real.exp_le_exp.mpr hexp_arg
  rw [Real.besselI_zero_eq_integral]
  have hpi : 0 < 1 / Real.pi := by positivity
  calc Real.exp (-1 / 2) / Real.pi * (Real.exp x / Real.sqrt x)
      = (1 / Real.pi) * (δ * (Real.exp (-1 / 2) * Real.exp x)) := by
        dsimp only [δ]; ring
    _ ≤ (1 / Real.pi) * ∫ θ in (0 : ℝ)..δ, Real.exp (x * Real.cos θ) :=
        mul_le_mul_of_nonneg_left hsub2 hpi.le
    _ ≤ (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) :=
        mul_le_mul_of_nonneg_left hsub1 hpi.le

/-- Boundary and super-critical non-integrability for the Laplace integrand of `Real.besselI 0`:
whenever `a ≤ |b|`, `u ↦ exp (-a * u) * I_0(b * u)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_Ioi_exp_neg_mul_besselI_zero {a b : ℝ} (hab : a ≤ |b|) :
    ¬ IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.besselI 0 (b * u)) (Set.Ioi 0) := by
  intro hint
  by_cases hb0 : b = 0
  · subst hb0
    rw [abs_zero] at hab
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.besselI 0 (0 * u)) (Set.Ioi 1) :=
      hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hconst : IntegrableOn (fun u : ℝ ↦ u ^ (0 : ℝ)) (Set.Ioi 1) := by
      refine h1.mono' (by fun_prop : Continuous fun u : ℝ ↦ u ^ (0 : ℝ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      rw [Real.rpow_zero, norm_one]
      simp only [zero_mul, Real.besselI_zero, ↓reduceIte, mul_one]
      exact Real.one_le_exp (by nlinarith)
    rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hconst
    norm_num at hconst
  · have hbabs : 0 < |b| := abs_pos.mpr hb0
    let T : ℝ := |b|⁻¹
    have hT : 0 < T := inv_pos.mpr hbabs
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.besselI 0 (b * u)) (Set.Ioi T) :=
      hint.mono_set (Set.Ioi_subset_Ioi hT.le)
    let C : ℝ := Real.exp (-1 / 2) / Real.pi / Real.sqrt |b|
    have hC : 0 < C := by positivity
    have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Set.Ioi T) := by
      have hC_int := h1.const_mul C⁻¹
      refine hC_int.mono'
        ((continuousOn_id.rpow_const fun u hu ↦ Or.inl (hT.trans hu).ne').aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hT.trans hu
      have hbu1 : 1 ≤ |b| * u := by
        calc (1 : ℝ) = |b| * T := by dsimp only [T]; field_simp [hbabs.ne']
          _ ≤ |b| * u := by gcongr; exact hu.le
      have hbes : Real.exp (-1 / 2) / Real.pi * (Real.exp (|b| * u) / Real.sqrt (|b| * u)) ≤
          Real.besselI 0 (b * u) := by
        have h := besselI_zero_ge_of_one_le hbu1
        rcases abs_choice b with hpos | hneg
        · simpa [hpos] using h
        · rw [show b * u = -(|b| * u) by rw [hneg]; ring, besselI_zero_neg_eq]
          exact h
      have hexp : Real.exp (-|b| * u) ≤ Real.exp (-a * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hlow : C * u ^ (-1 / 2 : ℝ) ≤ Real.exp (-a * u) * Real.besselI 0 (b * u) := by
        have hsqrt : Real.sqrt (|b| * u) = Real.sqrt |b| * Real.sqrt u :=
          Real.sqrt_mul hbabs.le u
        have hurpow : u ^ (-1 / 2 : ℝ) = (Real.sqrt u)⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu0.le,
            ← Real.sqrt_eq_rpow]
        have hprod : Real.exp (-|b| * u) * Real.exp (|b| * u) = 1 := by
          rw [← Real.exp_add, show -|b| * u + |b| * u = 0 by ring, Real.exp_zero]
        calc C * u ^ (-1 / 2 : ℝ)
            = (Real.exp (-|b| * u)) *
                (Real.exp (-1 / 2) / Real.pi * (Real.exp (|b| * u) / Real.sqrt (|b| * u))) := by
              dsimp only [C]
              rw [hsqrt, hurpow]
              calc Real.exp (-1 / 2) / Real.pi / Real.sqrt |b| * (Real.sqrt u)⁻¹
                  = (Real.exp (-|b| * u) * Real.exp (|b| * u)) *
                      (Real.exp (-1 / 2) / Real.pi / Real.sqrt |b| * (Real.sqrt u)⁻¹) := by
                    rw [hprod, one_mul]
                _ = _ := by ring
          _ ≤ Real.exp (-a * u) * Real.besselI 0 (b * u) :=
              mul_le_mul hexp hbes (by positivity) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
      exact (le_inv_mul_iff₀ hC).mpr (by linarith)
    rw [integrableOn_Ioi_rpow_iff hT] at hpow
    norm_num at hpow

/-- Sharp integrability equivalence for the Laplace integrand of `Real.besselI 0`:
`u ↦ exp (-a * u) * I_0(b * u)` is integrable on `(0, ∞)` if and only if `|b| < a`. -/
theorem integrableOn_Ioi_exp_neg_mul_besselI_zero_iff (a b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.besselI 0 (b * u)) (Set.Ioi 0) ↔
      |b| < a := by
  constructor
  · intro h
    by_contra hab
    push Not at hab
    exact not_integrableOn_Ioi_exp_neg_mul_besselI_zero hab h
  · exact integrableOn_Ioi_exp_neg_mul_besselI_zero

/-- Explicit diagonal boundary witness (`b = a`): for every `a : ℝ` (including `a = 0` and
`a > 0`), `u ↦ exp (-a * u) * I_0(a * u)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_Ioi_exp_neg_mul_besselI_zero_self (a : ℝ) :
    ¬ IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u) * Real.besselI 0 (a * u)) (Set.Ioi 0) :=
  not_integrableOn_Ioi_exp_neg_mul_besselI_zero (le_abs_self a)

/-- Boundary and super-critical non-integrability for the first-moment Gaussian integrand:
whenever `a ≤ |b|`, `s ↦ s * exp (-a * s²) * I_0(b * s²)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_mul_exp_neg_sq_mul_besselI_zero {a b : ℝ} (hab : a ≤ |b|) :
    ¬ IntegrableOn (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
      (Set.Ioi 0) := by
  rw [integrableOn_mul_exp_neg_sq_mul_besselI_zero_iff_u]
  exact not_integrableOn_Ioi_exp_neg_mul_besselI_zero hab

/-- Sharp integrability equivalence for the first-moment Gaussian integrand of `Real.besselI 0`:
`s ↦ s * exp (-a * s²) * I_0(b * s²)` is integrable on `(0, ∞)` if and only if `|b| < a`. -/
theorem integrableOn_mul_exp_neg_sq_mul_besselI_zero_iff (a b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
        (Set.Ioi 0) ↔
      |b| < a := by
  rw [integrableOn_mul_exp_neg_sq_mul_besselI_zero_iff_u]
  exact integrableOn_Ioi_exp_neg_mul_besselI_zero_iff a b

/-- Boundary and super-critical non-integrability for the second-moment Gaussian integrand:
whenever `a ≤ |b|`, `s ↦ s² * exp (-a * s²) * I_0(b * s²)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_sq_mul_exp_neg_sq_mul_besselI_zero {a b : ℝ} (hab : a ≤ |b|) :
    ¬ IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
      (Set.Ioi 0) := by
  intro hint2
  have htail :
      IntegrableOn (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
        (Set.Ioi 1) := by
    have hcont : Continuous fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2) :=
      (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
        (continuous_besselI_zero.comp (continuous_const.mul (continuous_pow 2)))
    refine (hint2.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : 1 < s := hs
    have hspos : 0 < s := lt_trans zero_lt_one hs1
    have hbes : 0 ≤ Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2) :=
      mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (Real.one_le_besselI_zero_left _))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hspos.le (Real.exp_pos _).le)
        (zero_le_one.trans (Real.one_le_besselI_zero_left _))), mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hbes
  have hhead :
      IntegrableOn (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
        (Set.Ioc 0 1) := by
    have hcont : Continuous fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2) :=
      (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
        (continuous_besselI_zero.comp (continuous_const.mul (continuous_pow 2)))
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint1 :
      IntegrableOn (fun s : ℝ ↦ s * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
        (Set.Ioi 0) :=
    (hhead.union htail).mono_set fun s hs ↦ by
      rcases le_or_gt s 1 with hs1 | hs1
      · exact Or.inl ⟨hs, hs1⟩
      · exact Or.inr hs1
  exact not_integrableOn_mul_exp_neg_sq_mul_besselI_zero hab hint1

/-- Sharp integrability equivalence for the second-moment Gaussian integrand of `Real.besselI 0`:
`s ↦ s² * exp (-a * s²) * I_0(b * s²)` is integrable on `(0, ∞)` if and only if `|b| < a`. -/
theorem integrableOn_sq_mul_exp_neg_sq_mul_besselI_zero_iff (a b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * Real.exp (-a * s ^ 2) * Real.besselI 0 (b * s ^ 2))
        (Set.Ioi 0) ↔
      |b| < a := by
  constructor
  · intro h
    by_contra hab
    push Not at hab
    exact not_integrableOn_sq_mul_exp_neg_sq_mul_besselI_zero hab h
  · exact integrableOn_sq_mul_exp_neg_sq_mul_besselI_zero

/-- Sharpness of `m < 1` in `integral_one_sub_mul_sin_sq_rpow_neg_three_halves`: at `m = 1`, the
integrand `(1 - sin² ψ)^(-3/2)` is not interval integrable on `0..(π / 2)`. -/
theorem not_intervalIntegrable_one_sub_sin_sq_rpow_neg_three_halves :
    ¬ IntervalIntegrable (fun ψ : ℝ ↦ (1 - Real.sin ψ ^ 2) ^ (-3 / 2 : ℝ))
      volume 0 (Real.pi / 2) := by
  intro hint
  have hcomp := hint.comp_sub_left (Real.pi / 2)
  rw [sub_self, sub_zero] at hcomp
  have hhalf_lt : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hioo : IntegrableOn (fun t : ℝ ↦ (1 - Real.sin (Real.pi / 2 - t) ^ 2) ^ (-3 / 2 : ℝ))
      (Set.Ioo 0 (1 / 2)) := by
    have hsub := hcomp.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_comm,
        Set.uIcc_of_le Real.pi_div_two_pos.le]
      exact Set.Icc_subset_Icc le_rfl hhalf_lt.le)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hsub
    exact hsub
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-3 : ℝ)) (Set.Ioo 0 (1 / 2)) := by
    refine hioo.mono'
      (((continuousOn_id (s := Set.Ioo (0 : ℝ) (1 / 2))).rpow_const
        fun t ht ↦ Or.inl ht.1.ne').aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 / 2 := ht.2
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.two_le_pi])
    have hsin_le : Real.sin t ≤ t := Real.sin_le ht0.le
    have hcos_eq : 1 - Real.sin (Real.pi / 2 - t) ^ 2 = Real.sin t ^ 2 := by
      rw [Real.sin_pi_div_two_sub, ← Real.sin_sq]
    have hval : (Real.sin t ^ 2) ^ (-3 / 2 : ℝ) = Real.sin t ^ (-3 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hsin_pos.le]
      norm_num
    rw [hcos_eq, hval, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    exact Real.rpow_le_rpow_of_nonpos hsin_pos hsin_le (by norm_num)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)] at hrpow
  norm_num at hrpow

end Real

end
